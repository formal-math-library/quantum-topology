/-
Almost every handle is good for the polynomial twist fields.
-/
import Canon.Goldman.Ergodicity.Proofs.Compact.AnalyticNull
import Canon.Goldman.Ergodicity.Proofs.Compact.ExpSurjective
import Canon.Goldman.Ergodicity.Proofs.Compact.GoodPair
import Canon.Goldman.Ergodicity.Proofs.Compact.Torus.RegularElement
import Mathlib.LinearAlgebra.Determinant
import Mathlib.LinearAlgebra.BilinearForm.Orthogonal
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Analytic.Linear

/-!
# Almost every handle is good

Let `F k` be fields of vectors fixed by `k` in a compact connected group, analytic in a faithful
representation, that give all fixed vectors at regular points and none at singular ones.  A handle
`(a, b)` is good when only the `h - b h`, `h` fixed by the regular letter `a`, are orthogonal to
the values of the fields at the `b exp x`, `x` fixed by `a`.  Goodness is the non-vanishing of a
determinant analytic in both letters.  As every torus has a good `b`, the good handles form an
open set of full measure.

## Main results

* `Goldman.CompactErgodicity.exists_isOpen_goodHandle`: the open conull set of good handles.
-/

open Function MeasureTheory Module Set LieGroup LieGroup.ChartCalculus
open NormedSpace (exp)
open scoped Manifold ContDiff Topology Matrix.Norms.L2Operator

noncomputable section

namespace Goldman.CompactErgodicity

/-- The determinant of an analytic family of vectors in a basis is analytic. -/
theorem analyticAt_basis_det {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {ι : Type*} [Fintype ι] [DecidableEq ι] (e : Basis ι ℝ E)
    {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] {v : P → ι → E} {p : P}
    (hv : ∀ i, AnalyticAt ℝ (fun q => v q i) p) : AnalyticAt ℝ (fun q => e.det (v q)) p := by
  have hc : ∀ i j, AnalyticAt ℝ (fun q => e.toMatrix (v q) i j) p := fun i j => by
    simpa [Basis.toMatrix_apply, Function.comp_def] using
      ((LinearMap.toContinuousLinearMap (e.coord i)).analyticAt _).comp (hv j)
  simp only [Basis.det_apply, Matrix.det_apply']
  exact Finset.analyticAt_fun_sum _ fun σ _ =>
    analyticAt_const.mul (Finset.analyticAt_fun_prod _ fun i _ => hc (σ i) i)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {G : Type*} [TopologicalSpace G] [T2Space G] [CompactSpace G] [ChartedSpace E G] [Group G]
  [LieGroup 𝓘(ℝ, E) ∞ G] {N : ℕ} {ι : G →* Matrix (Fin N) (Fin N) ℂ}
  {F : Matrix (Fin N) (Fin N) ℂ → E →L[ℝ] E}

/-- The vectors whose span decides whether a handle is good: the values of the fields at the
`b exp v`, `v` a value of the fields at `a`, and the `h - b h`, `h` such a value. -/
def handleVector (ι : G →* Matrix (Fin N) (Fin N) ℂ) (F : Matrix (Fin N) (Fin N) ℂ → E →L[ℝ] E) :
    (E × E) ⊕ E → G × G → E :=
  Sum.elim (fun q p => F (ι p.2 * exp (repDeriv ι (F (ι p.1) q.1))) q.2)
    fun u p => F (ι p.1) u - chartAd 𝓘(ℝ, E) p.2 (F (ι p.1) u)

omit [FiniteDimensional ℝ E] [T2Space G] [CompactSpace G] [LieGroup 𝓘(ℝ, E) ∞ G] in
/-- The translates of a one-parameter subgroup are analytic in the representation. -/
theorem analyticOnNhd_rep_translate {δ : ℝ → G} {v : E}
    (hδ : ∀ s, ι (δ s) = exp (s • repDeriv ι v)) (b : G) :
    AnalyticOnNhd ℝ (fun s => ι (δ s * b)) univ := fun s _ => by
  let +nondep : NormedAlgebra ℚ (Matrix (Fin N) (Fin N) ℂ) := .restrictScalars ℚ ℝ _
  have h : AnalyticAt ℝ (fun s : ℝ => exp (s • repDeriv ι v) * ι b) s :=
    ((NormedSpace.exp_analytic (𝕂 := ℝ) _).comp (analyticAt_id.smul analyticAt_const)).mul
      analyticAt_const
  simpa [map_mul, hδ] using h

/-- The adjoint action along the translates of a one-parameter subgroup is analytic. -/
theorem analyticOnNhd_chartAd_translate (hι : Continuous ι) (hinj : Injective ι) {δ : ℝ → G}
    {v : E} (hδ : ∀ s, ι (δ s) = exp (s • repDeriv ι v)) (b : G) (u : E) :
    AnalyticOnNhd ℝ (fun s => chartAd 𝓘(ℝ, E) (δ s * b) u) univ := fun s _ => by
  let +nondep : NormedAlgebra ℚ (Matrix (Fin N) (Fin N) ℂ) := .restrictScalars ℚ ℝ _
  obtain ⟨L, hL⟩ := (repDeriv (E := E) ι : E →ₗ[ℝ] Matrix (Fin N) (Fin N) ℂ)
    |>.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.2 (repDeriv_injective hι hinj))
  have hinv : ∀ s, ι (δ s * b)⁻¹ = ι b⁻¹ * exp ((-s) • repDeriv ι v) := fun s => by
    have h1 : δ (-s) * δ s = 1 := hinj (by
      rw [map_mul, hδ, hδ, ← NormedSpace.exp_add_of_commute
        (((Commute.refl (repDeriv ι v)).smul_left _).smul_right _), ← add_smul, neg_add_cancel,
        zero_smul, NormedSpace.exp_zero, map_one])
    rw [mul_inv_rev, map_mul, ← eq_inv_of_mul_eq_one_left h1, hδ]
  have hid : ∀ s, chartAd 𝓘(ℝ, E) (δ s * b) u = LinearMap.toContinuousLinearMap L
      (ι (δ s * b) * repDeriv ι u * (ι b⁻¹ * exp ((-s) • repDeriv ι v))) := fun s => by
    rw [← hinv, ← repDeriv_chartAd hι]
    exact (LinearMap.congr_fun hL _).symm
  simp only [hid]
  exact ((LinearMap.toContinuousLinearMap L).analyticAt _).comp
    (((analyticOnNhd_rep_translate hδ b s (mem_univ _)).mul analyticAt_const).mul
      (analyticAt_const.mul
        ((NormedSpace.exp_analytic (𝕂 := ℝ) _).comp (analyticAt_id.neg.smul analyticAt_const))))

/-- The vectors of a handle depend continuously on it. -/
theorem continuous_handleVector (hι : Continuous ι) (hFc : Continuous F) (q : (E × E) ⊕ E) :
    Continuous (handleVector ι F q) := by
  let +nondep : NormedAlgebra ℚ (Matrix (Fin N) (Fin N) ℂ) := .restrictScalars ℚ ℝ _
  rcases q with ⟨v, w⟩ | u
  · exact (hFc.comp ((hι.comp continuous_snd).mul (NormedSpace.exp_continuous.comp
      ((repDeriv (E := E) ι).continuous.comp ((hFc.comp
        (hι.comp continuous_fst)).clm_apply continuous_const))))).clm_apply continuous_const
  · have h : Continuous fun p : G × G => F (ι p.1) u :=
      (hFc.comp (hι.comp continuous_fst)).clm_apply continuous_const
    exact h.sub ((continuous_chartAd.comp continuous_snd).clm_apply h)

/-- Along the translates of a one-parameter subgroup the vectors of a handle are analytic in its
second letter. -/
theorem analyticAt_handleVector (hι : Continuous ι) (hinj : Injective ι)
    (hFan : AnalyticOnNhd ℝ F univ) {δ : ℝ → G} {v : E}
    (hδ : ∀ s, ι (δ s) = exp (s • repDeriv ι v)) (a b : G) (q : (E × E) ⊕ E) (s : ℝ) :
    AnalyticAt ℝ (fun r => handleVector ι F q (a, δ r * b)) s := by
  rcases q with ⟨u, w⟩ | u
  · show AnalyticAt ℝ (fun r => F (ι (δ r * b) * exp (repDeriv ι (F (ι a) u))) w) s
    exact ((ContinuousLinearMap.apply ℝ E w).analyticAt _).comp ((hFan _ (mem_univ _)).comp
      ((analyticOnNhd_rep_translate hδ b s (mem_univ _)).mul analyticAt_const))
  · show AnalyticAt ℝ (fun r => F (ι a) u - chartAd 𝓘(ℝ, E) (δ r * b) (F (ι a) u)) s
    exact analyticAt_const.sub
      (analyticOnNhd_chartAd_translate hι hinj hδ b (F (ι a) u) s (mem_univ _))

variable [ConnectedSpace G] [MeasurableSpace G] [BorelSpace G]

/-- A function that is analytic along the translates of all one-parameter subgroups and does not
vanish identically vanishes only on a null set. -/
theorem measure_zeros_eq_zero_of_analytic (hι : Continuous ι) (hinj : Injective ι)
    (hunit : ∀ k, ι k ∈ Matrix.unitaryGroup (Fin N) ℂ) (μ : Measure G) [IsFiniteMeasure μ]
    [μ.IsMulLeftInvariant] {f : G → ℝ} (hf : Continuous f)
    (hfa : ∀ (δ : ℝ → G) (v : E), (∀ s, ι (δ s) = exp (s • repDeriv ι v)) → ∀ b,
      AnalyticOnNhd ℝ (fun s => f (δ s * b)) univ)
    (hne : ∃ b, f b ≠ 0) : μ {b | f b = 0} = 0 := by
  have : IsTopologicalGroup G := topologicalGroup_of_lieGroup 𝓘(ℝ, E) ∞
  choose γ hγ hγc hγ0 hγadd _ _ using
    fun v : E => exists_oneParameter_of_injective (E := E) hι hinj v
  refine measure_setOf_eq_zero_of_analytic_translates (γ := γ) hγc hγ0 hγadd
    (fun g => subset_closure ?_) hf (fun v => hfa _ v (hγ v)) hne
  obtain ⟨v, hv⟩ := exists_rep_eq_exp (E := E) hι hinj hunit g
  exact Subgroup.subset_closure
    (mem_iUnion.2 ⟨v, 1, hinj (by rw [hγ, one_smul, hv])⟩)

/-- Fields that give the vectors fixed by the regular elements and vanish at the others show
that almost every element is regular. -/
theorem measure_compl_regular_eq_zero (hι : Continuous ι) (hinj : Injective ι)
    (hunit : ∀ k, ι k ∈ Matrix.unitaryGroup (Fin N) ℂ) (Bc : E →L[ℝ] E →L[ℝ] ℝ)
    (hB : ∀ (k : G) (a b : E), Bc (chartAd 𝓘(ℝ, E) k a) (chartAd 𝓘(ℝ, E) k b) = Bc a b)
    (hpos : ∀ a : E, a ≠ 0 → 0 < Bc a a) (hFan : AnalyticOnNhd ℝ F univ)
    (hFspan : ∀ k, (∀ x y, chartAd 𝓘(ℝ, E) k x = x → chartAd 𝓘(ℝ, E) k y = y →
      structureForm 𝓘(ℝ, E) G x y = 0) → ∀ y, chartAd 𝓘(ℝ, E) k y = y → ∃ w, F (ι k) w = y)
    (hFzero : ∀ k, ¬(∀ x y, chartAd 𝓘(ℝ, E) k x = x → chartAd 𝓘(ℝ, E) k y = y →
      structureForm 𝓘(ℝ, E) G x y = 0) → F (ι k) = 0)
    (μ : Measure G) [IsFiniteMeasure μ] [μ.IsMulLeftInvariant] :
    μ {a : G | ∀ x y, chartAd 𝓘(ℝ, E) a x = x → chartAd 𝓘(ℝ, E) a y = y →
      structureForm 𝓘(ℝ, E) G x y = 0}ᶜ = 0 := by
  have hFc : Continuous F := continuous_iff_continuousAt.2 fun m =>
    (hFan m (mem_univ m)).continuousAt
  obtain ⟨t, -, habel, hmax⟩ := exists_maximalAbelian (G := G) (s := (⊥ : Submodule ℝ E))
    fun x hx y _ => by simp [(Submodule.mem_bot ℝ).1 hx]
  by_cases ht : t = ⊥
  · have hE : ∀ y : E, y = 0 := fun y => (Submodule.mem_bot ℝ).1
      (ht ▸ hmax y fun x hx => by simp [(Submodule.mem_bot ℝ).1 (ht ▸ hx)])
    refine measure_mono_null (fun a ha => ha fun x y _ _ => ?_) measure_empty
    rw [hE x, map_zero, zero_apply]
  obtain ⟨x₀, -, δ, -, -, hδ⟩ := exists_regular_oneParameter Bc hB hpos habel hmax
  obtain ⟨y₀, hy₀, hy₀0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot ht
  obtain ⟨w, hw⟩ := hFspan (δ 1) (fun u v hu hv => habel u ((hδ u).1 hu) v ((hδ v).1 hv)) y₀
    ((hδ y₀).2 hy₀)
  refine measure_mono_null (fun a ha => ?_) (measure_zeros_eq_zero_of_analytic (E := E)
    hι hinj hunit μ
    (f := fun a => Bc (F (ι a) w) y₀)
    (((Bc.continuous.comp ((hFc.comp hι).clm_apply continuous_const))).clm_apply continuous_const)
    (fun δ v hδ b s _ => ((Bc.flip y₀).analyticAt _).comp
      (((ContinuousLinearMap.apply ℝ E w).analyticAt _).comp
        ((hFan _ (mem_univ _)).comp (analyticOnNhd_rep_translate hδ b s (mem_univ _)))))
    ⟨δ 1, by rw [hw]; exact (hpos _ hy₀0).ne'⟩)
  simp [hFzero a ha]

omit [MeasurableSpace G] [BorelSpace G] in
/-- At every regular first letter some second letter makes the vectors of the handle span. -/
theorem exists_span_handleVector_eq_top (hι : Continuous ι) (hinj : Injective ι)
    (Bc : E →L[ℝ] E →L[ℝ] ℝ)
    (hB : ∀ (k : G) (a b : E), Bc (chartAd 𝓘(ℝ, E) k a) (chartAd 𝓘(ℝ, E) k b) = Bc a b)
    (hsym : ∀ a b : E, Bc a b = Bc b a) (hpos : ∀ a : E, a ≠ 0 → 0 < Bc a a)
    (hFspan : ∀ k, (∀ x y, chartAd 𝓘(ℝ, E) k x = x → chartAd 𝓘(ℝ, E) k y = y →
      structureForm 𝓘(ℝ, E) G x y = 0) → ∀ y, chartAd 𝓘(ℝ, E) k y = y → ∃ w, F (ι k) w = y)
    {a : G} (ha : ∀ x y, chartAd 𝓘(ℝ, E) a x = x → chartAd 𝓘(ℝ, E) a y = y →
      structureForm 𝓘(ℝ, E) G x y = 0) :
    ∃ b, Submodule.span ℝ (range fun q => handleVector ι F q (a, b)) = ⊤ := by
  let +nondep : NormedAlgebra ℚ (Matrix (Fin N) (Fin N) ℂ) := .restrictScalars ℚ ℝ _
  choose γ hγ _ hγ0 _ _ hγd using
    fun v : E => exists_oneParameter_of_injective (E := E) hι hinj v
  let t : Submodule ℝ E := LinearMap.ker ((chartAd 𝓘(ℝ, E) a).toLinearMap - LinearMap.id)
  have ht : ∀ {x}, x ∈ t ↔ chartAd 𝓘(ℝ, E) a x = x := fun {x} => by simp [t, sub_eq_zero]
  obtain ⟨b, hb⟩ := exists_goodPair Bc hB hsym hpos (t := t)
    (fun x hx y hy => ha x y (ht.1 hx) (ht.1 hy)) fun y hy =>
    ht.2 (chartAd_eq_self_of_commute_fixed Bc hB hpos fun x hx => hy x (ht.2 hx))
  refine ⟨b, ?_⟩
  let Bl : LinearMap.BilinForm ℝ E :=
    LinearMap.mk₂ ℝ (fun a b => Bc a b) (by simp) (by simp) (by simp) (by simp)
  set S := range fun q => handleVector ι F q (a, b)
  have hbot : Bl.orthogonal (Submodule.span ℝ S) = ⊥ := by
    refine (Submodule.eq_bot_iff _).2 fun c hc => by_contra fun hc0 => (hpos c hc0).ne' ?_
    have horth : ∀ q, Bc c (handleVector ι F q (a, b)) = 0 := fun q =>
      (hsym _ _).trans (hc _ (Submodule.subset_span ⟨q, rfl⟩))
    obtain ⟨h, hht, hch⟩ := hb c fun x hx δ hδ0 hδd hreg Y hY => by
      have hAdδ : ∀ w, chartAd 𝓘(ℝ, E) (δ 1) w = chartAd 𝓘(ℝ, E) (γ x 1) w := fun w => by
        refine sub_eq_zero.1 (eq_zero_of_hasDerivAt_skew Bc hpos
          (-structureForm 𝓘(ℝ, E) G x) (fun u v => ?_)
          (f := fun s => chartAd 𝓘(ℝ, E) (δ s) w - chartAd 𝓘(ℝ, E) (γ x s) w)
          (fun r => ((hδd w r).sub (hγd x w r)).congr_deriv (by
            simp only [neg_apply, map_sub])) (by simp [hδ0, hγ0])
          1)
        simp only [neg_apply, map_neg]
        linarith [structureForm_invariant 𝓘(ℝ, E) Bc hB x u v]
      have hAdb : ∀ w, chartAd 𝓘(ℝ, E) (b * δ 1) w = chartAd 𝓘(ℝ, E) (b * γ x 1) w := fun w => by
        rw [chartAd_mul, chartAd_mul, ContinuousLinearMap.comp_apply,
          ContinuousLinearMap.comp_apply, hAdδ]
      simp only [hAdb] at hreg hY
      obtain ⟨w, rfl⟩ := hFspan _ hreg Y hY
      obtain ⟨v, hv⟩ := hFspan a ha x (ht.1 hx)
      have h := horth (Sum.inl (v, w))
      simpa [handleVector, hv, map_mul, hγ] using h
    obtain ⟨u, hu⟩ := hFspan a ha h (ht.1 hht)
    have h := horth (Sum.inr u)
    simp only [handleVector, Sum.elim_inr, hu, ← hch] at h
    exact h
  rw [← LinearMap.BilinForm.orthogonal_orthogonal (B := Bl)
    ⟨fun x hx => by_contra fun h => (hpos x h).ne' (hx x),
      fun x hx => by_contra fun h => (hpos x h).ne' (hx x)⟩
    (fun x y h => (hsym y x).trans h) (Submodule.span ℝ S), hbot]
  exact eq_top_iff.2 fun x _ y hy => by simp [(Submodule.mem_bot ℝ).1 hy]

omit [MeasurableSpace G] [BorelSpace G] [ConnectedSpace G] in
/-- A handle whose vectors span is good. -/
theorem good_of_span_handleVector_eq_top (hι : Continuous ι) (hinj : Injective ι)
    (Bc : E →L[ℝ] E →L[ℝ] ℝ)
    (hB : ∀ (k : G) (a b : E), Bc (chartAd 𝓘(ℝ, E) k a) (chartAd 𝓘(ℝ, E) k b) = Bc a b)
    (hpos : ∀ a : E, a ≠ 0 → 0 < Bc a a)
    (hFfix : ∀ k w, chartAd 𝓘(ℝ, E) k (F (ι k) w) = F (ι k) w) {a b : G}
    (ha : ∀ x y, chartAd 𝓘(ℝ, E) a x = x → chartAd 𝓘(ℝ, E) a y = y →
      structureForm 𝓘(ℝ, E) G x y = 0)
    (htop : Submodule.span ℝ (range fun q => handleVector ι F q (a, b)) = ⊤) {c : E}
    (hc : ∀ x, chartAd 𝓘(ℝ, E) a x = x → ∀ k, ι k = exp (repDeriv ι x) →
      ∀ w, Bc c (F (ι (b * k)) w) = 0) :
    ∃ h, chartAd 𝓘(ℝ, E) a h = h ∧ c = h - chartAd 𝓘(ℝ, E) b h := by
  let +nondep : NormedAlgebra ℚ (Matrix (Fin N) (Fin N) ℂ) := .restrictScalars ℚ ℝ _
  choose γ hγ _ hγ0 _ _ hγd using
    fun v : E => exists_oneParameter_of_injective (E := E) hι hinj v
  let S : Set E := range fun q : E × E => handleVector ι F (Sum.inl q) (a, b)
  let I : Submodule ℝ E := (LinearMap.ker ((chartAd 𝓘(ℝ, E) a).toLinearMap - LinearMap.id)).map
    (LinearMap.id - (chartAd 𝓘(ℝ, E) b).toLinearMap)
  have hk : ∀ v, ι (b * γ (F (ι a) v) 1) = ι b * exp (repDeriv ι (F (ι a) v)) := fun v => by
    rw [map_mul, hγ, one_smul]
  have hcS : ∀ y ∈ Submodule.span ℝ S, Bc c y = 0 := fun y hy => by
    refine Submodule.span_le.2 (?_ : S ⊆ LinearMap.ker (Bc c).toLinearMap) hy
    rintro _ ⟨⟨v, w⟩, rfl⟩
    have h := hc _ (hFfix a v) (γ (F (ι a) v) 1) (by rw [hγ, one_smul]) w
    rwa [hk] at h
  have hSI : ∀ y ∈ Submodule.span ℝ S, ∀ i ∈ I, Bc i y = 0 := by
    rintro y hy _ ⟨h, hh, rfl⟩
    rw [SetLike.mem_coe, LinearMap.mem_ker, LinearMap.sub_apply, sub_eq_zero] at hh
    change chartAd 𝓘(ℝ, E) a h = h at hh
    refine Submodule.span_le.2 (?_ : S ⊆
      LinearMap.ker
        (Bc ((LinearMap.id - (chartAd 𝓘(ℝ, E) b).toLinearMap : E →ₗ[ℝ] E) h)).toLinearMap) hy
    rintro _ ⟨⟨v, w⟩, rfl⟩
    have hfix := chartAd_oneParameter_apply_of_structureForm_eq_zero Bc hB hpos
      (ha _ h (hFfix a v) hh) (hγ0 (F (ι a) v)) (hγd (F (ι a) v)) 1
    set Y := handleVector ι F (Sum.inl (v, w)) (a, b) with hY
    have hY' : chartAd 𝓘(ℝ, E) (b * γ (F (ι a) v) 1) Y = Y := by
      simpa [hY, handleVector, hk] using hFfix (b * γ (F (ι a) v) 1) w
    have h1 : Bc (chartAd 𝓘(ℝ, E) b h) Y = Bc h Y := by
      rw [← hB (b * γ (F (ι a) v) 1) h Y, hY', chartAd_mul, ContinuousLinearMap.comp_apply, hfix]
    change Bc ((LinearMap.id - (chartAd 𝓘(ℝ, E) b).toLinearMap : E →ₗ[ℝ] E) h) Y = 0
    rw [LinearMap.sub_apply, LinearMap.id_apply, map_sub, sub_apply, ContinuousLinearMap.coe_coe,
      h1, sub_self]
  have hsup : c ∈ Submodule.span ℝ S ⊔ I := by
    refine (Submodule.span_le.2 ?_) (htop ▸ Submodule.mem_top :
      c ∈ Submodule.span ℝ (range fun q => handleVector ι F q (a, b)))
    rintro _ ⟨p | u, rfl⟩
    · exact Submodule.mem_sup_left (Submodule.subset_span ⟨p, rfl⟩)
    · exact Submodule.mem_sup_right ⟨F (ι a) u, by simp [hFfix], by simp [handleVector]⟩
  obtain ⟨y, hy, i, hi, rfl⟩ := Submodule.mem_sup.1 hsup
  have h0 : Bc y y = 0 := by
    have h1 := hcS y hy
    rw [map_add, add_apply, hSI y hy i hi, add_zero] at h1
    exact h1
  obtain rfl : y = 0 := by_contra fun hy0 => (hpos y hy0).ne' h0
  obtain ⟨h, hh, rfl⟩ := hi
  exact ⟨h, by simpa [sub_eq_zero] using hh, by simp⟩

/-- **Almost every handle is good.**  Fields analytic in a faithful representation that give the
vectors fixed by regular elements have an open set of full measure of good handles. -/
theorem exists_isOpen_goodHandle (hι : Continuous ι) (hinj : Injective ι)
    (hunit : ∀ k, ι k ∈ Matrix.unitaryGroup (Fin N) ℂ) (Bc : E →L[ℝ] E →L[ℝ] ℝ)
    (hB : ∀ (k : G) (a b : E), Bc (chartAd 𝓘(ℝ, E) k a) (chartAd 𝓘(ℝ, E) k b) = Bc a b)
    (hsym : ∀ a b : E, Bc a b = Bc b a) (hpos : ∀ a : E, a ≠ 0 → 0 < Bc a a)
    (hFan : AnalyticOnNhd ℝ F univ)
    (hFfix : ∀ k w, chartAd 𝓘(ℝ, E) k (F (ι k) w) = F (ι k) w)
    (hFspan : ∀ k, (∀ x y, chartAd 𝓘(ℝ, E) k x = x → chartAd 𝓘(ℝ, E) k y = y →
      structureForm 𝓘(ℝ, E) G x y = 0) → ∀ y, chartAd 𝓘(ℝ, E) k y = y → ∃ w, F (ι k) w = y)
    (hFzero : ∀ k, ¬(∀ x y, chartAd 𝓘(ℝ, E) k x = x → chartAd 𝓘(ℝ, E) k y = y →
      structureForm 𝓘(ℝ, E) G x y = 0) → F (ι k) = 0)
    (μ : Measure G) [IsFiniteMeasure μ] [μ.IsMulLeftInvariant] :
    ∃ O : Set (G × G), IsOpen O ∧ μ.prod μ Oᶜ = 0 ∧ ∀ a b, (a, b) ∈ O →
      (∀ x y, chartAd 𝓘(ℝ, E) a x = x → chartAd 𝓘(ℝ, E) a y = y →
        structureForm 𝓘(ℝ, E) G x y = 0) ∧
      ∀ c, (∀ x, chartAd 𝓘(ℝ, E) a x = x → ∀ k, ι k = exp (repDeriv ι x) →
          ∀ w, Bc c (F (ι (b * k)) w) = 0) →
        ∃ h, chartAd 𝓘(ℝ, E) a h = h ∧ c = h - chartAd 𝓘(ℝ, E) b h := by
  have : IsTopologicalGroup G := topologicalGroup_of_lieGroup 𝓘(ℝ, E) ∞
  have : SecondCountableTopology G := ChartedSpace.secondCountable_of_sigmaCompact E G
  set R := {a : G | ∀ x y, chartAd 𝓘(ℝ, E) a x = x → chartAd 𝓘(ℝ, E) a y = y →
    structureForm 𝓘(ℝ, E) G x y = 0}
  let e := Module.finBasis ℝ E
  let O : Set (G × G) := {p | p.1 ∈ R ∧ ∃ q : Fin (finrank ℝ E) → (E × E) ⊕ E,
    e.det (fun i => handleVector ι F (q i) p) ≠ 0}
  have hFc : Continuous F := continuous_iff_continuousAt.2 fun m =>
    (hFan m (mem_univ m)).continuousAt
  have hdetc : ∀ q : Fin (finrank ℝ E) → (E × E) ⊕ E,
      Continuous fun p => e.det fun i => handleVector ι F (q i) p := fun q => by
    simp only [Basis.det_apply]
    refine Continuous.matrix_det (continuous_matrix fun i j => ?_)
    simpa [Basis.toMatrix_apply, Function.comp_def] using
      ((LinearMap.toContinuousLinearMap (e.coord i)).continuous).comp
        (continuous_handleVector hι hFc (q j))
  have hO : IsOpen O := by
    simp only [O, ofPred_and, ofPred_exists]
    exact ((isOpen_regular Bc hB hpos hsym).preimage continuous_fst).inter
      (isOpen_iUnion fun q => isOpen_ne_fun (hdetc q) continuous_const)
  refine ⟨O, hO, ?_, ?_⟩
  · have hslice : ∀ a ∈ R, μ (Prod.mk a ⁻¹' Oᶜ) = 0 := by
      intro a ha
      obtain ⟨b, hS⟩ := exists_span_handleVector_eq_top hι hinj Bc hB hsym hpos hFspan ha
      set S := range fun q => handleVector ι F q (a, b)
      obtain ⟨f, hfS, hfspan, hfli⟩ := Submodule.exists_fun_fin_finrank_span_eq ℝ S
      have hdim : finrank ℝ (Submodule.span ℝ S) = finrank ℝ E := by rw [hS, finrank_top]
      choose q hq using fun i => hfS (Fin.cast hdim.symm i)
      have hne : e.det (fun i => handleVector ι F (q i) (a, b)) ≠ 0 := by
        rw [show (fun i => handleVector ι F (q i) (a, b)) = f ∘ Fin.cast hdim.symm from funext hq]
        refine ((Basis.is_basis_iff_det e).1 ⟨hfli.comp _ (Fin.cast_injective _), ?_⟩).ne_zero
        rw [show Fin.cast hdim.symm = ⇑(finCongr hdim.symm) from rfl,
          (finCongr hdim.symm).surjective.range_comp, hfspan, hS]
      refine measure_mono_null (fun b' hb' => ?_)
        (measure_zeros_eq_zero_of_analytic (E := E) hι hinj hunit μ
        (f := fun b' => e.det fun i => handleVector ι F (q i) (a, b'))
        ((hdetc q).comp (continuous_const.prodMk continuous_id))
        (fun δ v hδ b' s _ => analyticAt_basis_det e fun i =>
          analyticAt_handleVector hι hinj hFan hδ a b' (q i) s) ⟨b, hne⟩)
      exact not_not.1 fun h => hb' ⟨ha, q, h⟩
    rw [Measure.measure_prod_null hO.measurableSet.compl]
    exact Filter.mem_of_superset (mem_ae_iff.2
      (measure_compl_regular_eq_zero hι hinj hunit Bc hB hpos hFan hFspan hFzero μ)) hslice
  rintro a b ⟨ha, q, hq⟩
  exact ⟨ha, fun c hc => good_of_span_handleVector_eq_top hι hinj Bc hB hpos hFfix ha
    (top_unique (((Basis.is_basis_iff_det e).2 (Ne.isUnit hq)).2.ge.trans
      (Submodule.span_mono (range_comp_subset_range q fun p => handleVector ι F p (a, b))))) hc⟩

end Goldman.CompactErgodicity
