/-
A field which turns the direction of an equivariant function near a regular orbit of directions.
-/
import Canon.Lemmas.CassonGordon.Section.Lift
import Canon.Lemmas.Manifold.RegularValue
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Fields which turn the direction

Let `s` be an equivariant complex function on a compact space which is a manifold off a closed
set on which the direction of `s` is in the image of the character.  Some orbit of directions consists of
regular values of the direction where the norm is at least `1/4`, by Sard's theorem for a real
function.  Over a neighbourhood of this orbit there is a compactly supported field which turns
the direction at unit speed and keeps the norm where the norm is small.

## Main results

* `Manifold.contDiffAt_inv_norm_smul`, `Manifold.fderiv_inv_norm_smul`: the direction.
* `Manifold.exists_regular_direction`: the regular orbit.
* `Manifold.exists_phase_field`: the field.
-/

open scoped Manifold ContDiff Topology ComplexConjugate
open Set Filter Function Metric Topology

noncomputable section

namespace Manifold

/-- The direction of a complex number is smooth off zero. -/
theorem contDiffAt_inv_norm_smul {u : ℂ} (hu : u ≠ 0) :
    ContDiffAt ℝ ∞ (fun w : ℂ => ‖w‖⁻¹ • w) u :=
  ((contDiffAt_norm ℝ hu).inv (norm_ne_zero_iff.2 hu)).smul contDiffAt_id

/-- The direction is constant along rays and turns with a rotation. -/
theorem fderiv_inv_norm_smul {u : ℂ} (hu : u ≠ 0) (q μ : ℝ) :
    fderiv ℝ (fun w : ℂ => ‖w‖⁻¹ • w) u (q • u + μ • (Complex.I * u)) =
      μ • (Complex.I * (‖u‖⁻¹ • u)) := by
  set D := fderiv ℝ (fun w : ℂ => ‖w‖⁻¹ • w) u with hD
  have hd : HasFDerivAt (fun w : ℂ => ‖w‖⁻¹ • w) D u :=
    ((contDiffAt_inv_norm_smul hu).differentiableAt (by simp)).hasFDerivAt
  have h1 : D u = 0 := by
    have hγ : HasDerivAt (fun t : ℝ => (1 + t) • u) u 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).const_add 1).smul_const u
    have hc := hd.comp_hasDerivAt_of_eq (0 : ℝ) hγ (by simp)
    refine hc.unique ((hasDerivAt_const (0 : ℝ) (‖u‖⁻¹ • u)).congr_of_eventuallyEq ?_)
    filter_upwards [eventually_gt_nhds (show (-1 : ℝ) < 0 by norm_num)] with t ht
    have ht0 : 0 < 1 + t := by linarith
    simp only [comp_apply]
    rw [norm_smul, Real.norm_of_nonneg ht0.le, smul_smul]
    congr 1
    field_simp
  have h2 : D (Complex.I * u) = Complex.I * (‖u‖⁻¹ • u) := by
    have he : HasDerivAt (fun t : ℝ => Complex.exp (t * Complex.I)) Complex.I 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).ofReal_comp.mul_const Complex.I).cexp
    have hc := hd.comp_hasDerivAt_of_eq (0 : ℝ) (he.mul_const u) (by simp)
    refine hc.unique ((he.mul_const (‖u‖⁻¹ • u)).congr_of_eventuallyEq ?_)
    filter_upwards with t
    simp only [comp_apply]
    rw [norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul, mul_smul_comm]
  rw [map_add, map_smul, map_smul, h1, h2, smul_zero, zero_add]

/-- A complex number in the frame given by another one and its rotation by a right angle. -/
theorem eq_smul_add_smul_mul_I {u : ℂ} (hu : u ≠ 0) (w : ℂ) :
    w = ((conj u * w).re / ‖u‖ ^ 2) • u +
      ((conj u * w).im / ‖u‖ ^ 2) • (Complex.I * u) := by
  have h : Complex.normSq u ≠ 0 := fun h => hu (Complex.normSq_eq_zero.1 h)
  rw [Complex.sq_norm]
  rw [Complex.normSq_apply] at h ⊢
  have h' : u.re ^ 2 + u.im ^ 2 ≠ 0 := by rwa [sq, sq]
  apply Complex.ext <;>
  · simp only [Complex.add_re, Complex.add_im, Complex.real_smul, Complex.mul_re, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.conj_re, Complex.conj_im, Complex.I_re,
      Complex.I_im]
    field_simp [h']
    ring

/-- A cut-off which vanishes near zero and is one from radius `1/4` on, times a function of the
direction, is smooth. -/
theorem contDiff_smoothTransition_mul_comp_direction {V : Type*} [NormedAddCommGroup V]
    [NormedSpace ℝ V] {k : ℂ → V} (hk : ContDiff ℝ ∞ k) :
    ContDiff ℝ ∞ fun u : ℂ =>
      Real.smoothTransition (64 * ‖u‖ ^ 2 - 1) • k (‖u‖⁻¹ • u) := by
  refine contDiff_iff_contDiffAt.2 fun u => ?_
  by_cases hu : u = 0
  · subst hu
    refine (contDiffAt_const (c := (0 : V))).congr_of_eventuallyEq ?_
    filter_upwards [ball_mem_nhds (0 : ℂ) (show (0 : ℝ) < 1 / 8 by norm_num)] with w hw
    rw [mem_ball_zero_iff] at hw
    rw [Real.smoothTransition.zero_of_nonpos (by nlinarith [norm_nonneg w]), zero_smul]
  · exact (Real.smoothTransition.contDiff.contDiffAt.comp u
      (((contDiff_norm_sq ℝ).const_smul (64 : ℝ)).sub contDiff_const).contDiffAt).smul
        (hk.contDiffAt.comp u (contDiffAt_inv_norm_smul hu))

variable {G : Type*} [CommGroup G] [Fintype G] (χ : G →* Circle)
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {N : Type*} [TopologicalSpace N] [T2Space N] [SigmaCompactSpace N] [ChartedSpace H N]
  [IsManifold I ∞ N] [MulAction G N]

omit [T2Space N] in
/-- **A regular orbit of directions.**  Some orbit of directions avoids the image of the
character and consists of regular values of the direction of `s` where the norm is at least
`1/4`. -/
theorem exists_regular_direction (hsm : ∀ g : G, ContMDiff I I ∞ (g • · : N → N)) {s : N → ℂ}
    (hs : ContMDiff I 𝓘(ℝ, ℂ) ∞ s) (hseq : ∀ (g : G) y, s (g • y) = χ g * s y) :
    ∃ c : Circle, (∀ g g' : G, χ g * c ≠ χ g') ∧
      ∀ y (g : G), 1 / 4 ≤ ‖s y‖ → ‖s y‖⁻¹ • s y = (χ g * c : ℂ) →
        ∃ v : E, (conj (s y) * DFunLike.coe (F := E →L[ℝ] ℂ) (mfderiv I 𝓘(ℝ, ℂ) s y) v).im ≠ 0 := by
  classical
  let k : ℂ → ℝ := fun u => u.im
  let F : ℂ → ℝ := fun u => Real.smoothTransition (64 * ‖u‖ ^ 2 - 1) • k (‖u‖⁻¹ • u)
  have hF : ContDiff ℝ ∞ F :=
    contDiff_smoothTransition_mul_comp_direction Complex.imCLM.contDiff
  have hf : ContMDiff I 𝓘(ℝ, ℝ) ∞ (F ∘ s) := hF.contMDiff.comp hs
  -- an interval free of the imaginary parts of the image of the character
  have hfin : ((fun g : G => (χ g : ℂ).im) '' univ).Finite := toFinite _
  obtain ⟨p, hp, hpn⟩ := (Set.Ioo_infinite (show (-(1 / 2) : ℝ) < 1 / 2 by norm_num)).sdiff hfin
    |>.nonempty
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1
    ((isOpen_Ioo.sdiff hfin.isClosed).mem_nhds ⟨hp, hpn⟩)
  obtain ⟨a, ha, hareg⟩ := exists_mem_Ioo_forall_mfderiv_ne_zero
    (fun _ : N => BoundarylessManifold.isInteriorPoint) hf
    (a := p - ε) (b := p + ε) (by linarith)
  have ha' : a ∈ Ioo (-(1 / 2) : ℝ) (1 / 2) \ ((fun g : G => (χ g : ℂ).im) '' univ) :=
    hball (by rw [Real.ball_eq_Ioo]; exact ha)
  have ha1 : 0 ≤ 1 - a ^ 2 := by nlinarith [ha'.1.1, ha'.1.2]
  let c : Circle := ⟨⟨Real.sqrt (1 - a ^ 2), a⟩, by
    refine mem_sphere_zero_iff_norm.2 ?_
    rw [Complex.norm_def, Complex.normSq_mk, ← sq, Real.sq_sqrt ha1, ← sq, sub_add_cancel,
      Real.sqrt_one]⟩
  refine ⟨c, fun g g' h => ha'.2 ⟨g⁻¹ * g', mem_univ _, ?_⟩, fun y g hy hyc => ?_⟩
  · show (χ (g⁻¹ * g') : ℂ).im = a
    rw [map_mul, map_inv, ← h, inv_mul_cancel_left]
  · set y' := g⁻¹ • y with hy'
    have hys : s y' = (χ g⁻¹ : ℂ) * s y := hseq g⁻¹ y
    have hn : ‖s y'‖ = ‖s y‖ := by rw [hys, norm_mul, Circle.norm_coe, one_mul]
    have hne : s y' ≠ 0 := by
      rw [← norm_ne_zero_iff, hn]; linarith
    have hdir : ‖s y'‖⁻¹ • s y' = (c : ℂ) := by
      rw [hn, hys, ← mul_smul_comm, hyc, ← mul_assoc, ← Circle.coe_mul, ← map_mul, inv_mul_cancel,
        map_one, Circle.coe_one, one_mul]
    have hone : ∀ u : ℂ, 1 / 5 < ‖u‖ → Real.smoothTransition (64 * ‖u‖ ^ 2 - 1) = 1 := fun u hu =>
      Real.smoothTransition.one_of_one_le (by nlinarith [norm_nonneg u])
    have hfy : (F ∘ s) y' = a := by
      show Real.smoothTransition (64 * ‖s y'‖ ^ 2 - 1) • k (‖s y'‖⁻¹ • s y') = a
      rw [hone _ (by rw [hn]; linarith), one_smul, hdir]
    obtain ⟨v, hv⟩ : ∃ v : TangentSpace I y', mfderiv I 𝓘(ℝ, ℝ) (F ∘ s) y' v ≠ 0 := by
      by_contra hcon
      exact hareg y' hfy (ContinuousLinearMap.ext fun v => by_contra fun h => hcon ⟨v, h⟩)
    let w : ℂ := mfderiv I 𝓘(ℝ, ℂ) s y' v
    have hkd : HasFDerivAt F ((Complex.imCLM : ℂ →L[ℝ] ℝ).comp
        (fderiv ℝ (fun u : ℂ => ‖u‖⁻¹ • u) (s y'))) (s y') := by
      refine (Complex.imCLM.hasFDerivAt.comp (s y')
        ((contDiffAt_inv_norm_smul hne).differentiableAt (by simp)).hasFDerivAt).congr_of_eventuallyEq
          ?_
      filter_upwards [continuous_norm.continuousAt.eventually
        (lt_mem_nhds (show 1 / 5 < ‖s y'‖ by rw [hn]; linarith))] with u hu
      show Real.smoothTransition (64 * ‖u‖ ^ 2 - 1) • k (‖u‖⁻¹ • u) = _
      rw [hone u hu, one_smul]
      rfl
    have hwne : (conj (s y') * w).im ≠ 0 := by
      intro h0
      refine hv ?_
      rw [(hkd.hasMFDerivAt.comp y' (hs.mdifferentiableAt (by simp)).hasMFDerivAt).mfderiv]
      show (fderiv ℝ (fun u : ℂ => ‖u‖⁻¹ • u) (s y') w).im = 0
      conv_lhs => rw [eq_smul_add_smul_mul_I hne w]
      rw [fderiv_inv_norm_smul hne, h0, zero_div, zero_smul, Complex.zero_im]
    -- carry the vector to `y`
    have h1 := (hs.mdifferentiableAt (by simp) (x := g • y')).hasMFDerivAt.comp y'
      ((hsm g).mdifferentiableAt (by simp) (x := y')).hasMFDerivAt
    have h2 := (ContinuousLinearMap.mul ℝ ℂ (χ g : ℂ)).hasMFDerivAt.comp y'
      (hs.mdifferentiableAt (by simp) (x := y')).hasMFDerivAt
    rw [show (s ∘ (g • · : N → N)) = (ContinuousLinearMap.mul ℝ ℂ (χ g : ℂ)) ∘ s from
      funext fun z => hseq g z] at h1
    let v' : E := mfderiv I I (g • · : N → N) y' v
    let D : N → E →L[ℝ] ℂ := fun q => mfderiv I 𝓘(ℝ, ℂ) s q
    have h3 : D (g • y') v' = (χ g : ℂ) * w :=
      congrArg (fun A : E →L[ℝ] ℂ => A v) (hasMFDerivAt_unique h1 h2)
    rw [show g • y' = y from smul_inv_smul g y] at h3
    refine ⟨v', ?_⟩
    show (conj (s y) * D y v').im ≠ 0
    have hsy : s y = (χ g : ℂ) * s y' := by rw [← hseq, hy', smul_inv_smul]
    rw [h3, hsy, map_mul, mul_mul_mul_comm, ← Complex.normSq_eq_conj_mul_self,
      Circle.normSq_coe, Complex.ofReal_one, one_mul]
    exact hwne

variable {M : Type*} [TopologicalSpace M] [T2Space M] [CompactSpace M]

omit [T2Space M] in
/-- **The field which turns the direction.**  There are a direction `c` and an open neighbourhood
`O` of its orbit, missing the image of the character, and a compactly supported field whose
multiple `μ` of the unit turn is `1` over `O`, and which keeps the norm up to `3/2`. -/
theorem exists_phase_field (hsm : ∀ g : G, ContMDiff I I ∞ (g • · : N → N)) {e : N → M}
    (he : IsOpenEmbedding e) (s : C(M, ℂ)) (hs : ContMDiff I 𝓘(ℝ, ℂ) ∞ (s ∘ e))
    (hseq : ∀ (g : G) y, s (e (g • y)) = χ g * s (e y))
    (hC : ∀ x ∉ range e, ∃ g : G, ‖s x‖⁻¹ • s x = (χ g : ℂ))
    (hreg : ∀ y, ‖s (e y)‖ ≤ 2 → Surjective (mfderiv I 𝓘(ℝ, ℂ) (s ∘ e) y)) :
    ∃ (c : Circle) (O : Set ℂ) (μ : ℂ → ℝ) (W : (y : N) → TangentSpace I y) (K : Set N),
      IsOpen O ∧ (∀ g : G, (χ g * c : ℂ) ∈ O) ∧ (∀ g : G, (χ g : ℂ) ∉ O) ∧ (∀ θ ∈ O, μ θ = 1) ∧
      IsCompact K ∧ (∀ y ∉ K, W y = 0) ∧
      ContMDiff I I.tangent ∞ (fun y => (⟨y, W y⟩ : TangentBundle I N)) ∧
      (∀ y, 1 / 3 < ‖s (e y)‖ → (conj (s (e y)) * DFunLike.coe (F := E →L[ℝ] ℂ) (mfderiv I 𝓘(ℝ, ℂ) (s ∘ e) y) (W y)).im =
        μ (‖s (e y)‖⁻¹ • s (e y)) * ‖s (e y)‖ ^ 2) ∧
      ∀ y, 1 / 3 < ‖s (e y)‖ → ‖s (e y)‖ < 3 / 2 → (mfderiv I 𝓘(ℝ, ℂ) (s ∘ e) y (W y) : ℂ) =
        μ (‖s (e y)‖⁻¹ • s (e y)) • (Complex.I * s (e y)) := by
  classical
  have : LocallyCompactSpace H := I.locallyCompactSpace
  have : LocallyCompactSpace N := ChartedSpace.locallyCompactSpace H N
  set σ : N → ℂ := s ∘ e with hσ
  obtain ⟨c, hcχ, hcreg⟩ := exists_regular_direction χ hsm hs hseq
  let D : N → E →L[ℝ] ℂ := fun y => mfderiv I 𝓘(ℝ, ℂ) σ y
  let T : N → E → ℝ := fun y v => (conj (σ y) * D y v).im
  have hDs : ∀ y (a : ℝ) (v : TangentSpace I y), D y (a • v) = a • D y v := fun y a v =>
    (D y).map_smul a v
  have hDadd : ∀ y (v w : TangentSpace I y), D y (v + w) = D y v + D y w := fun y v w =>
    (D y).map_add v w
  -- local fields which turn the direction
  have hlocal : ∀ y₀ v₀, T y₀ v₀ ≠ 0 → ∃ U ∈ 𝓝 y₀, ∃ V : (y : N) → TangentSpace I y,
      ContMDiffOn I I.tangent ∞ (fun y => (⟨y, V y⟩ : TangentBundle I N)) U ∧
      ∀ y ∈ U, T y (V y) = ‖σ y‖ ^ 2 ∧ ∃ v, T y v ≠ 0 := by
    intro y₀ v₀ hv₀
    obtain ⟨U, hU, V, hV', hVy⟩ := exists_local_field_eq (I := I) y₀ v₀
    obtain ⟨B, hBU, hBo, hy₀⟩ := mem_nhds_iff.1 hU
    have hV := hV'.mono hBU
    have hd : ContMDiffOn I 𝓘(ℝ, ℂ) ∞ (fun y => D y (V y)) B :=
      contMDiffOn_mfderiv_complex_apply_field hs hV
    have hT : ContMDiffOn I 𝓘(ℝ, ℝ) ∞ (fun y => T y (V y)) B :=
      Complex.imCLM.contMDiff.comp_contMDiffOn ((contDiff_mul (𝕜 := ℝ) (𝔸 := ℂ)).contMDiff.comp_contMDiffOn
        ((Complex.conjCLE.toContinuousLinearMap.contMDiff.comp hs).contMDiffOn.prodMk_space hd))
    have hn : ContMDiff I 𝓘(ℝ, ℝ) ∞ fun y => ‖σ y‖ ^ 2 := (contDiff_norm_sq ℝ).contMDiff.comp hs
    refine ⟨B ∩ {y | T y (V y) ≠ 0}, inter_mem (hBo.mem_nhds hy₀) ?_,
      fun y => (‖σ y‖ ^ 2 / T y (V y)) • V y, ?_, fun y hy => ⟨?_, V y, hy.2⟩⟩
    · exact ((hT.continuousOn y₀ hy₀).continuousAt (hBo.mem_nhds hy₀)).eventually_ne
        (by rw [show (V y₀ : E) = v₀ from hVy]; exact hv₀)
    · exact ((hn.contMDiffOn.div₀ (hT.mono inter_subset_left) fun y hy => hy.2)).smul_section
        (hV.mono inter_subset_left)
    · let q : ℝ := ‖σ y‖ ^ 2 / T y (V y)
      show (conj (σ y) * D y (q • V y)).im = ‖σ y‖ ^ 2
      rw [hDs, mul_smul_comm, Complex.smul_im]
      exact div_mul_cancel₀ _ hy.2
  -- the directions at which the turn may fail
  set U₀ : Set N := {y | ∃ v, T y v ≠ 0} with hU₀
  have hU₀o : IsOpen U₀ := isOpen_iff_mem_nhds.2 fun y₀ ⟨v₀, hv₀⟩ => by
    obtain ⟨U, hU, V, -, hUV⟩ := hlocal y₀ v₀ hv₀
    exact mem_of_superset hU fun y hy => (hUV y hy).2
  have hdirc : ∀ S : Set M, (∀ x ∈ S, 1 / 4 ≤ ‖s x‖) →
      ContinuousOn (fun x => ‖s x‖⁻¹ • s x) S := fun S hS =>
    ((s.continuous.norm.continuousOn).inv₀ fun x hx => by linarith [hS x hx]).smul
      s.continuous.continuousOn
  set Z : Set M := {x | 1 / 4 ≤ ‖s x‖} ∩ (e '' U₀)ᶜ with hZ
  have hZc : IsCompact ((fun x => ‖s x‖⁻¹ • s x) '' Z) :=
    ((isClosed_le continuous_const s.continuous.norm).inter
      (he.isOpenMap U₀ hU₀o).isClosed_compl).isCompact.image_of_continuousOn
        (hdirc _ fun x hx => hx.1)
  have hout : ∀ x ∉ range e, ‖s x‖⁻¹ • s x ∈ (fun g : G => (χ g : ℂ)) '' univ := fun x hx => by
    obtain ⟨g, hg⟩ := hC x hx
    exact ⟨g, mem_univ g, hg.symm⟩
  set Bad : Set ℂ := (fun x => ‖s x‖⁻¹ • s x) '' Z ∪ (fun g : G => (χ g : ℂ)) '' univ with hBad
  have hBadc : IsClosed Bad := hZc.isClosed.union (toFinite _).isClosed
  set orb : Set ℂ := range fun g : G => (χ g * c : ℂ) with horb
  have horbBad : orb ⊆ Badᶜ := by
    rintro _ ⟨g, rfl⟩ (⟨x, ⟨hx, hxU⟩, hxd⟩ | ⟨g', -, hg'⟩)
    · by_cases hxr : x ∈ range e
      · obtain ⟨y, rfl⟩ := hxr
        exact hxU ⟨y, hcreg y g hx hxd, rfl⟩
      · obtain ⟨g', -, hg'⟩ := hout x hxr
        exact hcχ g g' (Circle.coe_injective (by rw [Circle.coe_mul]; exact (hg'.trans hxd).symm))
    · exact hcχ g g' (Circle.coe_injective (by rw [Circle.coe_mul]; exact hg'.symm))
  -- a closed neighbourhood of the orbit and the cut-off
  obtain ⟨J₁, hJ₁o, horbJ, hJ₁⟩ := normal_exists_closure_subset
    (finite_range fun g : G => (χ g * c : ℂ)).isClosed hBadc.isOpen_compl horbBad
  obtain ⟨ν, hν1, hν0, hν01⟩ := exists_contMDiffMap_one_nhds_of_subset_interior 𝓘(ℝ, ℂ)
    (n := (⊤ : ℕ∞)) (s := orb) (t := closure J₁) (finite_range _).isClosed
    (horbJ.trans (interior_maximal subset_closure hJ₁o))
  have hνJ : ∀ θ, ν θ ≠ 0 → θ ∈ closure J₁ := fun θ h => by_contra fun h' => h (hν0 θ h')
  -- the set over which the turn is needed
  set AM : Set M := {x | 1 / 4 ≤ ‖s x‖} ∩ (fun x => ‖s x‖⁻¹ • s x) ⁻¹' closure J₁ with hAM
  have hAMc : IsClosed AM := (hdirc _ fun x hx => hx).preimage_isClosed_of_isClosed
    (isClosed_le continuous_const s.continuous.norm) isClosed_closure
  have hAMr : AM ⊆ range e := fun x hx => by_contra fun hxr => hJ₁ hx.2 (Or.inr (hout x hxr))
  have hAc : IsCompact (e ⁻¹' AM) := he.isInducing.isCompact_preimage' hAMc.isCompact hAMr
  have hAU : e ⁻¹' AM ⊆ U₀ := by
    intro y hy
    by_contra hyU
    refine hJ₁ hy.2 (Or.inl ⟨e y, ⟨hy.1, ?_⟩, rfl⟩)
    rintro ⟨y', hy', he'⟩
    exact hyU (he.injective he' ▸ hy')
  obtain ⟨K, hK, hAK⟩ := exists_compact_superset hAc
  -- glue the local fields
  let t : (y : N) → Set (TangentSpace I y) := fun y =>
    {w | (y ∈ e ⁻¹' AM → T y w = ‖σ y‖ ^ 2) ∧
      (y ∈ e ⁻¹' AM → ‖σ y‖ ≤ 3 / 2 → D y w = Complex.I * σ y) ∧ (y ∉ K → w = 0)}
  have ht : ∀ y, Convex ℝ (t y) := by
    intro y w₁ hw₁ w₂ hw₂ a b _ _ hab
    refine ⟨fun hy => ?_, fun hy hy' => ?_, fun hy => ?_⟩
    · show (conj (σ y) * D y (a • w₁ + b • w₂)).im = _
      rw [hDadd, hDs, hDs, mul_add, mul_smul_comm, mul_smul_comm, Complex.add_im,
        Complex.smul_im, Complex.smul_im]
      show a * T y w₁ + b * T y w₂ = _
      rw [hw₁.1 hy, hw₂.1 hy, ← add_mul, hab, one_mul]
    · show D y (a • w₁ + b • w₂) = _
      rw [hDadd, hDs, hDs]
      show a • D y w₁ + b • D y w₂ = _
      rw [hw₁.2.1 hy hy', hw₂.2.1 hy hy', ← add_smul, hab, one_smul]
    · rw [hw₁.2.2 hy, hw₂.2.2 hy, smul_zero, smul_zero, add_zero]
  have hloc : ∀ y₀ : N, ∃ U ∈ 𝓝 y₀, ∃ V : (y : N) → TangentSpace I y,
      ContMDiffOn I I.tangent ∞ (fun y => (⟨y, V y⟩ : TangentBundle I N)) U ∧
      ∀ y ∈ U, V y ∈ t y := by
    intro y₀
    by_cases hy₀ : y₀ ∈ e ⁻¹' AM
    swap
    · refine ⟨(e ⁻¹' AM)ᶜ, hAc.isClosed.isOpen_compl.mem_nhds hy₀, fun _ => 0,
        (Bundle.contMDiff_zeroSection ℝ (TangentSpace I)).contMDiffOn,
        fun y hy => ⟨fun h => (hy h).elim, fun h => (hy h).elim, fun _ => rfl⟩⟩
    have hKn : interior K ∈ 𝓝 y₀ := isOpen_interior.mem_nhds (hAK hy₀)
    by_cases hband : ‖σ y₀‖ ≤ 3 / 2
    · obtain ⟨U₁, hU₁, Z₁, hZ₁, hZ₁v⟩ :=
        exists_local_field_mfderiv_eq hs (hreg y₀ (by linarith [show ‖s (e y₀)‖ ≤ 3 / 2 from hband])) 1
      obtain ⟨U₂, hU₂, Z₂, hZ₂, hZ₂v⟩ :=
        exists_local_field_mfderiv_eq hs (hreg y₀ (by linarith [show ‖s (e y₀)‖ ≤ 3 / 2 from hband]))
          Complex.I
      refine ⟨U₁ ∩ U₂ ∩ interior K, inter_mem (inter_mem hU₁ hU₂) hKn,
        fun y => (Complex.I * σ y).re • Z₁ y + (Complex.I * σ y).im • Z₂ y, ?_, ?_⟩
      · have hIσ : ContMDiff I 𝓘(ℝ, ℂ) ∞ fun y => Complex.I * σ y :=
          (ContinuousLinearMap.mul ℝ ℂ Complex.I).contMDiff.comp hs
        exact ((Complex.reCLM.contMDiff.comp hIσ).contMDiffOn.smul_section
          (hZ₁.mono fun y hy => hy.1.1)).add_section
          ((Complex.imCLM.contMDiff.comp hIσ).contMDiffOn.smul_section
            (hZ₂.mono fun y hy => hy.1.2))
      · intro y hy
        let V : TangentSpace I y := (Complex.I * σ y).re • Z₁ y + (Complex.I * σ y).im • Z₂ y
        have hD : D y V = Complex.I * σ y := by
          simp only [V]
          rw [hDadd, hDs, hDs, show D y (Z₁ y) = 1 from hZ₁v y hy.1.1,
            show D y (Z₂ y) = Complex.I from hZ₂v y hy.1.2, re_smul_one_add_im_smul_I]
        refine ⟨fun _ => ?_, fun _ _ => hD, fun h => (h (interior_subset hy.2)).elim⟩
        show (conj (σ y) * D y V).im = ‖σ y‖ ^ 2
        rw [hD, mul_left_comm, ← Complex.normSq_eq_conj_mul_self, Complex.I_mul_im,
          Complex.ofReal_re, Complex.normSq_eq_norm_sq]
    · obtain ⟨v₀, hv₀⟩ := hAU hy₀
      obtain ⟨U, hU, V, hV, hUV⟩ := hlocal y₀ v₀ hv₀
      refine ⟨U ∩ interior K ∩ {y | 3 / 2 < ‖σ y‖}, inter_mem (inter_mem hU hKn)
        ((isOpen_lt continuous_const hs.continuous.norm).mem_nhds (not_le.1 hband)), V,
        hV.mono fun y hy => hy.1.1, fun y hy => ⟨fun _ => (hUV y hy.1.1).1,
          fun _ h => absurd h (not_le.2 hy.2), fun h => (h (interior_subset hy.1.2)).elim⟩⟩
  obtain ⟨W', hW'⟩ := exists_contMDiffSection_forall_mem_convex_of_local I (TangentSpace I)
    (n := ⊤) t ht hloc
  have hν : ContDiff ℝ ∞ (ν : ℂ → ℝ) := ν.contMDiff.contDiff
  let m : ℂ → ℝ := fun u => Real.smoothTransition (64 * ‖u‖ ^ 2 - 1) • ν (‖u‖⁻¹ • u)
  have hm1 : ∀ u : ℂ, 1 / 4 ≤ ‖u‖ → m u = ν (‖u‖⁻¹ • u) := fun u hu => by
    simp only [m]
    rw [Real.smoothTransition.one_of_one_le (by nlinarith), one_smul]
  refine ⟨c, interior {θ | ν θ = 1}, ν, fun y => m (σ y) • W' y, K, isOpen_interior,
    fun g => ?_, fun g hg => ?_, fun θ hθ => interior_subset (s := {θ | ν θ = 1}) hθ, hK,
    fun y hy => show m (σ y) • W' y = 0 by rw [(hW' y).2.2 hy, smul_zero],
    ((contDiff_smoothTransition_mul_comp_direction hν).contMDiff.comp hs).smul_section
      W'.contMDiff, fun y hy => ?_, fun y hy hy' => ?_⟩
  · exact mem_interior_iff_mem_nhds.2 ((eventually_nhdsSet_iff_forall.1 hν1) _ (mem_range_self g))
  · refine hJ₁ (hνJ _ ?_) (Or.inr ⟨g, mem_univ g, rfl⟩)
    rw [show ν (χ g : ℂ) = 1 from interior_subset (s := {θ | ν θ = 1}) hg]
    exact one_ne_zero
  · show (conj (σ y) * D y (m (σ y) • W' y)).im = _
    rw [hDs, mul_smul_comm, Complex.smul_im, hm1 (σ y) (show 1 / 4 ≤ ‖s (e y)‖ by linarith)]
    by_cases hν0 : ν (‖σ y‖⁻¹ • σ y) = 0
    · rw [hν0, zero_smul]
      exact (mul_eq_zero_of_left hν0 _).symm
    · show _ * T y (W' y) = _
      rw [(hW' y).1 ⟨show 1 / 4 ≤ ‖s (e y)‖ by linarith, hνJ _ hν0⟩]
      rfl
  · show D y (m (σ y) • W' y) = _
    rw [hDs, hm1 (σ y) (show 1 / 4 ≤ ‖s (e y)‖ by linarith)]
    by_cases hν0 : ν (‖σ y‖⁻¹ • σ y) = 0
    · rw [hν0, zero_smul]
      exact (show ν (‖σ y‖⁻¹ • σ y) • (Complex.I * σ y) = 0 by rw [hν0, zero_smul]).symm
    · show _ • D y (W' y) = _
      rw [(hW' y).2.1 ⟨show 1 / 4 ≤ ‖s (e y)‖ by linarith, hνJ _ hν0⟩ hy'.le]
      rfl

end Manifold
