/-
Small squares of the strips of the nearby structures of a trivialised family carry little energy.
-/
import Canon.Lemmas.FloerAnalysis.CONT.SurfacePullback
import Canon.Lemmas.FloerAnalysis.CONT.TrivialisedDomain
import Canon.Lemmas.FloerAnalysis.CONT.UniformTaming
import Canon.Lemmas.FloerAnalysis.CPT.DiagramEnergy

/-!
# Small squares near a parameter

Let `K i` be paths of almost complex structures that tend to a nearly symmetric path and are, on
`V`, the complex structures of the surfaces `T (τ i)` pulled back by `Φ (τ i)`.  The strips of
their discs, carried by `Φ (τ i)`, are tamed in `Sym^d (T (τ i))` with one constant, and one-forms
pulled back from `S` are primitives of the area forms of the `T (τ i)` with one bound.  So, for
discs that, followed by the comparison map, stay where the primitives live, small squares carry
little energy, uniformly (Ozsváth and Szabó, Holomorphic disks, p.50).

## Main results

* `FloerAnalysis.IsTrivialisedFamily.exists_eventually_inner_le`: the metrics of the surfaces are
  uniformly equivalent near the base.
* `FloerAnalysis.IsTrivialisedFamily.exists_eventually_small_energy`: the bound.
* `FloerAnalysis.AnalyticData.exists_eventually_small_energy_stripForm`: the same for the discs of
  the `w`-free classes of a pointed diagram.
-/

noncomputable section

open scoped Manifold ContDiff Topology ENNReal
open HeegaardFloer HeegaardFloer.PathCoefficients HeegaardFloer.ModuliTransport Set Filter Function
  Metric MeasureTheory SymmetricProductSpace

namespace FloerAnalysis

namespace IsTrivialisedFamily

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
  [CompactSpace S] {d : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {T : E → Type*}
  [∀ a, TopologicalSpace (T a)] [∀ a, ChartedSpace ℂ (T a)] [∀ a, RiemannSurface (T a)]
  [∀ a, Nonempty (T a)]
  {h : ∀ a, S ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ T a}
  {Φ : ∀ a, SymmetricProductSpace S d ≃ₘ^∞⟮𝓘(ℝ, Fin d → ℂ), 𝓘(ℝ, Fin d → ℂ)⟯
    SymmetricProductSpace (T a) d}
  {g : Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, ℂ) ∞ ℂ fun x : S => TangentSpace 𝓘(ℝ, ℂ) x}
  {g' : ∀ a, Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, ℂ) ∞ ℂ
    fun x : T a => TangentSpace 𝓘(ℝ, ℂ) x}
  {U : Set E} {a₀ : E} {V W : Set (SymmetricProductSpace S d)}
  (hF : IsTrivialisedFamily h Φ g g' U a₀ W)

include hF

/-- Near the base parameter the squared lengths at the parameter `t` and those for `g` bound each
other with one constant. -/
theorem exists_eventually_inner_le [NeZero d] (hg : IsInvariantI g) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ t in 𝓝 a₀, ∀ (x : S) (v : ℂ),
      g.inner x v v ≤ C * (g' t).inner (h t x)
        (show ℂ from mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (h t) x v)
        (show ℂ from mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (h t) x v) ∧
      (g' t).inner (h t x) (show ℂ from mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (h t) x v)
        (show ℂ from mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (h t) x v) ≤ C * g.inner x v v := by
  obtain ⟨C, hC0, hC⟩ := hF.exists_eventually_sum_sq_le
  refine ⟨C, hC0, ?_⟩
  filter_upwards [hC, hF.isOpen_params.mem_nhds hF.base_mem] with t ht htU x v
  obtain ⟨w, hw⟩ := ModuliTransport.mfderiv_surjective (h t) x
    (Complex.I * (show ℂ from mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (h t) x v) : ℂ)
  have harea := hF.inner_I_mul_eq_of_mfderiv htU (x := x) (v := v) (w := w) hw
  have hle := ht (fun _ => x) (fun _ => v) (fun _ => w) fun _ => hw
  rw [Finset.sum_const, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    nsmul_eq_mul, mul_left_comm] at hle
  replace hle : g.inner x v v + g.inner x w w ≤ C * g.inner x (Complex.I * v) w :=
    le_of_mul_le_mul_left hle (by exact_mod_cast Nat.pos_of_neZero d)
  rw [← harea]
  refine ⟨by linarith [inner_surface_self_nonneg g x w], ?_⟩
  have key : C * g.inner x (Complex.I * v) w ≤
      (C ^ 2 * g.inner x v v + g.inner x w w) / 2 := by
    have h0 := neg_inner_I_mul_le hg x (-(C : ℂ) * v) w
    have hscale : ∀ B : ℂ →L[ℝ] ℂ →L[ℝ] ℝ,
        -B (Complex.I * (-(C : ℂ) * v)) w ≤ (B (-(C : ℂ) * v) (-(C : ℂ) * v) + B w w) / 2 →
        C * B (Complex.I * v) w ≤ (C ^ 2 * B v v + B w w) / 2 := by
      intro B hB
      have h1 : Complex.I * (-(C : ℂ) * v) = (-C) • (Complex.I * v) := by
        rw [Complex.real_smul, Complex.ofReal_neg]
        ring
      have h2 : -(C : ℂ) * v = (-C) • v := by rw [Complex.real_smul, Complex.ofReal_neg]
      have hlin : ∀ (c : ℝ) (A A' : ℂ), B (c • A) A' = c * B A A' := fun c A A' => by
        rw [map_smul]
        rfl
      have hB1 : B (Complex.I * (-(C : ℂ) * v)) w = -C * B (Complex.I * v) w := by
        rw [h1]
        exact hlin _ _ _
      have hB2 : B (-(C : ℂ) * v) (-(C : ℂ) * v) = C ^ 2 * B v v := by
        erw [h2, hlin, map_smul, smul_eq_mul]
        ring
      rw [hB2] at hB
      linarith
    exact hscale (g.inner x) h0
  nlinarith [inner_surface_self_nonneg g x v]

variable {O : Set S} {lamA lamB : S → ℂ →L[ℝ] ℝ} {a b : Fin d → Set S} {B : Set S}
  {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] {e : SymmetricProductSpace S d → X}

/-- **Small squares near a parameter carry little energy**: the radius serves, eventually, all
discs smooth up to the boundary and all squares about whose centre they, followed by the comparison
map, stay in `O` on the strip in the ball of radius `δ`. -/
theorem exists_eventually_small_energy
    (hV : IsNearlySymmetricData SymmetricProductSpace.mk B (torus a ∪ torus b) V g) (hWV : W ⊆ V)
    {J₀ : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d)}
    (hJ₀ : IsNearlySymmetricPathFor SymmetricProductSpace.mk V g J₀)
    {ι : Type*} {l : Filter ι} {τ : ι → E} (hτ : Tendsto τ l (𝓝 a₀))
    {K : ι → EndomorphismPath 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d)}
    (hK : Tendsto K l (𝓝 J₀))
    (hKac : ∀ᶠ i in l, IsAlmostComplexPath 𝓘(ℝ, Fin d → ℂ) (K i))
    (hKV : ∀ᶠ i in l, ∀ s ∈ Icc (0 : ℝ) 1, ∀ x ∈ V, K i s x =
      pullbackPath (Φ (τ i)) (complexStructurePath (SymmetricProductSpace (T (τ i)) d)) s x)
    (ha : ∀ k, IsClosed (a k)) (hb : ∀ k, IsClosed (b k))
    (had : Pairwise fun i j => Disjoint (a i) (a j))
    (hbd : Pairwise fun i j => Disjoint (b i) (b j))
    (hlA : IsAreaPrimitive g O lamA) (hlB : IsAreaPrimitive g O lamB) {C₀ : ℝ} (hC₀ : 0 < C₀)
    (hbA : ∀ p ∈ O, ∀ ζ, lamA p ζ ^ 2 ≤ C₀ * metricAt g p ζ ζ)
    (hbB : ∀ p ∈ O, ∀ ζ, lamB p ζ ^ 2 ≤ C₀ * metricAt g p ζ ζ)
    (htA : ∀ i, ∀ (p : S) (ζ : ℂ), IsTangentVector (a i) p ζ → lamA p ζ = 0)
    (htB : ∀ i, ∀ (p : S) (ζ : ℂ), IsTangentVector (b i) p ζ → lamB p ζ = 0)
    (he : ContMDiff 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, X) ∞ e) {η : ℝ} (hη : 0 < η) {δ : ℝ} (hδ : 0 < δ) :
    ∃ r > (0 : ℝ), ∀ᶠ i in l, ∀ (x y : SymmetricProductSpace S d)
      (φ : WhitneyClass (torus a) (torus b) x y),
      ∀ u ∈ moduliSpace 𝓘(ℝ, Fin d → ℂ) (K i) (torus a) (torus b) x y φ,
        IsSmoothUpToBoundary 𝓘(ℝ, Fin d → ℂ) u →
        ∀ z ∈ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ),
        (∀ w ∈ ball z δ ∩ Icc (0 : ℝ) 1 ×ˢ univ,
          ∀ p ∈ points (comparisonMap h Φ (τ i) (stripForm u w)), p ∈ O) → ∀ s ≤ r,
          ∫⁻ w in Ioo (0 : ℝ) 1 ×ˢ univ ∩ closedBall z s,
            ENNReal.ofReal (‖fderiv ℝ (fun w => e (stripForm u w)) w‖ ^ 2) ≤
              ENNReal.ofReal η := by
  obtain ⟨hVo, hdiag, -, hT, hg⟩ := hV
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · have : Subsingleton (SymmetricProductSpace S 0) := mk_surjective.subsingleton
    refine ⟨1, one_pos, Eventually.of_forall fun i x y φ u _ _ z _ _ s _ => ?_⟩
    have hconst : (fun w => e (stripForm u w)) = fun _ => e x :=
      funext fun w => congrArg e (Subsingleton.elim _ _)
    simp [hconst]
  have : NeZero d := ⟨hd.ne'⟩
  have : CompactSpace (SymmetricProductSpace S d) :=
    SymmetricProductSpace.mk_surjective.compactSpace SymmetricProductSpace.mk.continuous
  obtain ⟨G⟩ := exists_riemannianMetric (E := Fin d → ℂ) (M := SymmetricProductSpace S d)
  obtain ⟨Ce, hCe0, hCe⟩ := exists_forall_sq_norm_mfderiv_le G he isCompact_univ
  obtain ⟨CG, hCG0, hCG⟩ := exists_eventually_inner_mfderiv_le (g := g) G hF.isOpen_params
    hF.base_mem hF.contMDiffOn_tupleMap
  obtain ⟨C, hC0, hC⟩ := hF.exists_eventually_inner_le hg
  obtain ⟨CP, hCP0, hCP⟩ := exists_eventually_path_sum_sq_le (g := g) hVo hdiag hJ₀
  obtain ⟨r, hr, hmain⟩ := FloerAnalysis.exists_small_energy (W := X) (d := d)
    (C₁ := C * CP + 2) (C₂ := C₀ * C) (C₃ := Ce * CG * C + 1) (by positivity) (by positivity)
    (by positivity) (half_pos hδ) hη
  refine ⟨r, hr, ?_⟩
  filter_upwards [hτ.eventually hCG, hτ.eventually hC, hτ.eventually
    (hF.isOpen_params.mem_nhds hF.base_mem),
    (tendsto_nhdsWithin_iff.2 ⟨hK, hKac⟩).eventually hCP, hKV]
    with i hG hg₂ ht htame hJV x y φ u hu hsm z hz hO s hs
  set t := τ i
  set dh : S → ℂ → ℂ := fun p v => mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (h t) p v with hdh
  set e' : SymmetricProductSpace (T t) d → X := e ∘ (Φ t).symm with he'
  set v : ℝ × ℝ → SymmetricProductSpace (T t) d := fun w => Φ t (stripForm u w) with hv
  obtain ⟨hKi, hW, -, hhol⟩ := hu
  have hsol := isStripSolution_stripForm (T₀ := torus b) (T₁ := torus a) hKi.1 hW hhol hsm
  set D : Set (ℝ × ℝ) := (univ : Set (ℝ × ℝ)) ∩ Ioo (0 : ℝ) 1 ×ˢ univ with hDdef
  have hDo : IsOpen D := isOpen_univ.inter (isOpen_Ioo.prod isOpen_univ)
  have hmd : ∀ w ∈ D, MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, Fin d → ℂ) (stripForm u) w :=
    fun w hw => ((hsol.contMDiffOn.mono (inter_subset_inter_right _
      (prod_mono Ioo_subset_Icc_self Subset.rfl)) w hw).contMDiffAt
        (hDo.mem_nhds hw)).mdifferentiableAt (by simp)
  have hvel : ∀ w ∈ D, ∀ ξ, planeVel v w ξ = (show Fin d → ℂ from
      mfderiv 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin d → ℂ) (Φ t) (stripForm u w)
        (planeVel (stripForm u) w ξ)) := fun w hw ξ =>
    ContinuousLinearMap.ext_iff.1
      (mfderiv_comp w ((Φ t).mdifferentiable (by simp) _) (hmd w hw)) ξ
  have heq : ∀ w ∈ D, planeVel (stripForm u) w (0, 1) =
      K i w.1 (stripForm u w) (planeVel (stripForm u) w (1, 0)) := fun w hw =>
    eq_apply_of_add_apply_eq_zero (K i w.1 (stripForm u w))
      (hKi.1 w.1 (Ioo_subset_Icc_self hw.2.1) _) (hsol.equation w hw)
  have hhol' : ∀ w ∈ D, stripForm u w ∈ V →
      planeVel v w (0, 1) = Complex.I • planeVel v w (1, 0) := fun w hw hwV => by
    rw [hvel w hw, hvel w hw, heq w hw, hJV w.1 (Ioo_subset_Icc_self hw.2.1) _ hwV]
    exact intertwines_pullbackPath (Φ t) _ w.1 (stripForm u w) _
  -- the tuples of `T t`
  have htuple : ∀ q : Fin d → T t, ∃ p : Fin d → S, (fun k => h t (p k)) = q := fun q =>
    ⟨fun k => (h t).symm (q k), funext fun k => (h t).apply_symm_apply (q k)⟩
  have hvec : ∀ (p : Fin d → S) (ξ : Fin d → ℂ), ∃ χ : Fin d → ℂ,
      (fun k => dh (p k) (χ k)) = ξ := fun p ξ => by
    choose χ hχ using fun k => ModuliTransport.mfderiv_surjective (h t) (p k) (ξ k)
    exact ⟨χ, funext hχ⟩
  have hσ : ∀ (p : S) (χ : ℂ), (show ℂ from mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (h t).symm (h t p)
      (dh p χ)) = χ := fun p χ => by
    have h1 := ContinuousLinearMap.ext_iff.1 (mfderiv_comp p
      ((h t).symm.mdifferentiable (by simp) (h t p)) ((h t).mdifferentiable (by simp) p)) χ
    rw [show ((h t).symm ∘ h t) = id from funext (h t).symm_apply_apply, mfderiv_id] at h1
    exact h1.symm
  have hin : ∀ (q : T t) (ζ : ℂ), ∃ (p : S) (χ : ℂ), h t p = q ∧ dh p χ = ζ := fun q ζ =>
    ⟨(h t).symm q, by
      obtain ⟨χ, hχ⟩ := ModuliTransport.mfderiv_surjective (h t) ((h t).symm q) ζ
      exact ⟨χ, (h t).apply_symm_apply q, hχ⟩⟩
  have hbound : ∀ {lam : S → ℂ →L[ℝ] ℝ}, (∀ p ∈ O, ∀ ζ, lam p ζ ^ 2 ≤ C₀ * metricAt g p ζ ζ) →
      ∀ q ∈ (h t).symm ⁻¹' O, ∀ ζ,
        CPT.formComap (h t).symm lam q ζ ^ 2 ≤ C₀ * C * metricAt (g' t) q ζ ζ := by
    intro lam hb q hq ζ
    obtain ⟨p, χ, rfl, rfl⟩ := hin q ζ
    rw [CPT.formComap_apply, mul_assoc]
    erw [(h t).symm_apply_apply]
    erw [congrArg (lam p) (hσ p χ)]
    exact (hb p (by simpa using hq) χ).trans (mul_le_mul_of_nonneg_left (hg₂ p χ).1 hC₀.le)
  have hvanish : ∀ {c : Fin d → Set S} {lam : S → ℂ →L[ℝ] ℝ},
      (∀ i, ∀ (p : S) (ζ : ℂ), IsTangentVector (c i) p ζ → lam p ζ = 0) →
      ∀ k, ∀ (q : T t) (ζ : ℂ), IsTangentVector (h t '' c k) q ζ →
        CPT.formComap (h t).symm lam q ζ = 0 := by
    intro c lam htc k q ζ hζ
    refine htc k _ _ (CPT.isTangentVector_mfderiv (fun q' hq' => ?_)
      ((h t).symm.mdifferentiable (by simp) q) hζ)
    obtain ⟨p, hp, rfl⟩ := hq'
    rwa [(h t).symm_apply_apply]
  have hlam : ∀ {lam : S → ℂ →L[ℝ] ℝ}, IsAreaPrimitive g O lam →
      IsAreaPrimitive (g' t) ((h t).symm ⁻¹' O) (CPT.formComap (h t).symm lam) := fun hl => by
    refine hl.comap hg (hF.invariant t ht) fun q v w => ?_
    obtain ⟨p, χ, rfl, rfl⟩ := hin q v
    obtain ⟨χ', rfl⟩ := ModuliTransport.mfderiv_surjective (h t) p w
    erw [(h t).symm_apply_apply, hσ p χ, hσ p χ']
    exact (hF.area_eq t ht p χ χ').symm
  have hedge : ∀ {c : Fin d → Set S}, Disjoint (torus c) W → ∀ q ∈ torus c,
      Φ t q ∈ torus fun k => h t '' c k := by
    rintro c hc _ ⟨p, hp, rfl⟩
    rw [hF.apply_of_notMem t ht p (disjoint_left.1 hc ⟨p, hp, rfl⟩)]
    exact ⟨fun k => h t (p k), fun k => mem_image_of_mem _ (hp k), rfl⟩
  have hbW : Disjoint (torus b) W :=
    (Disjoint.mono_left hWV (hT.mono_right subset_union_right)).symm
  have haW : Disjoint (torus a) W :=
    (Disjoint.mono_left hWV (hT.mono_right subset_union_left)).symm
  have hdisj : ∀ {c : Fin d → Set S}, (Pairwise fun i j => Disjoint (c i) (c j)) →
      Pairwise fun i j => Disjoint (h t '' c i) (h t '' c j) := fun hc i j hij =>
    (hc hij).image (h t).injective.injOn (subset_univ _) (subset_univ _)
  have hVt : IsOpen (Φ t '' V) := (Φ t).toHomeomorph.isOpenMap V hVo
  have hdiagt : SymmetricProductSpace.mk '' {q : Fin d → T t | ¬ Injective q} ⊆ Φ t '' V := by
    rintro _ ⟨q, hq, rfl⟩
    obtain ⟨p, rfl⟩ := htuple q
    exact hF.mk_comp_mem_image ht hWV (hdiag ⟨p, fun hi => hq ((h t).injective.comp hi), rfl⟩)
  have hebd : ∀ (q : Fin d → T t) (ξ : Fin d → ℂ), Injective q →
      ‖embedDeriv e' (SymmetricProductSpace.mk q) (mkDeriv q ξ)‖ ^ 2 ≤
        (Ce * CG * C + 1) * ∑ k, metricAt (g' t) (q k) (ξ k) (ξ k) := by
    intro q ξ _
    obtain ⟨p, rfl⟩ := htuple q
    obtain ⟨χ, rfl⟩ := hvec p ξ
    set X₀ : Fin d → ℂ := mfderiv (tupleModel d) 𝓘(ℝ, Fin d → ℂ) (tupleMap h Φ t) p χ with hX₀
    have hd' : embedDeriv e' (SymmetricProductSpace.mk fun k => h t (p k))
        (mkDeriv (fun k => h t (p k)) fun k => dh (p k) (χ k)) =
        embedDeriv e (tupleMap h Φ t p) X₀ := by
      have hback : (show Fin d → ℂ from mfderiv 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin d → ℂ) (Φ t).symm
          (SymmetricProductSpace.mk fun k => h t (p k))
          (mkDeriv (fun k => h t (p k)) fun k => dh (p k) (χ k))) = X₀ := by
        have hθ : Φ t (tupleMap h Φ t p) = SymmetricProductSpace.mk fun k => h t (p k) :=
          (Φ t).apply_symm_apply _
        erw [← mfderiv_apply_tupleMap (h := h) (Φ := Φ) t p χ, ← hθ]
        have h1 := ContinuousLinearMap.ext_iff.1 (mfderiv_comp (tupleMap h Φ t p)
          ((Φ t).symm.mdifferentiable (by simp) _)
          ((Φ t).mdifferentiable (by simp) (tupleMap h Φ t p))) X₀
        rw [show ((Φ t).symm ∘ Φ t) = id from funext (Φ t).symm_apply_apply, mfderiv_id] at h1
        exact h1.symm
      have h1 := ContinuousLinearMap.ext_iff.1 (mfderiv_comp
        (SymmetricProductSpace.mk fun k => h t (p k))
        ((he _).mdifferentiableAt (by simp))
        ((Φ t).symm.mdifferentiable (by simp) _))
        (mkDeriv (fun k => h t (p k)) fun k => dh (p k) (χ k))
      refine h1.trans ?_
      exact congrArg (embedDeriv e (tupleMap h Φ t p)) hback
    rw [hd']
    have hs : ∑ k, g.inner (p k) (χ k) (χ k) ≤
        C * ∑ k, metricAt (g' t) (h t (p k)) (dh (p k) (χ k)) (dh (p k) (χ k)) := by
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun k _ => (hg₂ (p k) (χ k)).1
    have hnn : 0 ≤ ∑ k, metricAt (g' t) (h t (p k)) (dh (p k) (χ k)) (dh (p k) (χ k)) :=
      Finset.sum_nonneg fun k _ => inner_surface_self_nonneg _ _ _
    refine (hCe _ (mem_univ _) X₀).trans ((mul_le_mul_of_nonneg_left ((hG p χ).trans
      (mul_le_mul_of_nonneg_left hs hCG0)) hCe0).trans ?_)
    linarith
  have htamev : ∀ w ∈ D, IsTamedAt (g' t) (C * CP + 2) v w := by
    intro w hw q ξ ζ hq hqinj hξ hζ
    obtain ⟨p, rfl⟩ := htuple q
    obtain ⟨χ, rfl⟩ := hvec p ξ
    obtain ⟨χ', rfl⟩ := hvec p ζ
    set N : Fin d → ℂ → ℝ := fun k w => metricAt (g' t) (h t (p k)) (dh (p k) w) (dh (p k) w)
    have hA : ∀ k, metricAt (g' t) (h t (p k)) (Complex.I * dh (p k) (χ k)) (dh (p k) (χ' k)) =
        g.inner (p k) (Complex.I * χ k) (χ' k) := fun k => hF.area_eq t ht _ _ _
    simp only [hA]
    have hnn : 0 ≤ ∑ k, (N k (χ k) + N k (χ' k)) := Finset.sum_nonneg fun k _ =>
      add_nonneg (inner_surface_self_nonneg _ _ _) (inner_surface_self_nonneg _ _ _)
    have hpu : tupleMap h Φ t p = stripForm u w :=
      (congrArg (Φ t).symm hq).trans ((Φ t).symm_apply_apply _)
    by_cases hwV : stripForm u w ∈ V
    · have hI : (fun k => dh (p k) (χ' k)) = Complex.I • fun k => dh (p k) (χ k) :=
        (bijective_mkDeriv hqinj).1 (by
          rw [hζ, hhol' w hw hwV, ← hξ, mkDeriv_smul_I])
      have hsum : ∑ k, (N k (χ k) + N k (χ' k)) =
          2 * ∑ k, g.inner (p k) (Complex.I * χ k) (χ' k) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ => ?_
        have hk : dh (p k) (χ' k) = Complex.I * dh (p k) (χ k) := congrFun hI k
        have hinv : ∀ Y : ℂ, metricAt (g' t) (h t (p k)) (Complex.I * Y) (Complex.I * Y) =
            metricAt (g' t) (h t (p k)) Y Y := fun Y => hF.invariant t ht _ _ _
        simp only [N, ← hA k, hk, hinv]
        ring
      refine hsum.trans_le (mul_le_mul_of_nonneg_right ?_ (by linarith))
      linarith [mul_pos hC0 hCP0]
    · have hp : SymmetricProductSpace.mk p = stripForm u w := by
        rw [← comparisonMap_tupleMap (h := h) (Φ := Φ) t p, hpu]
        exact hF.comparisonMap_of_notMem ht fun h' => hwV (hWV h')
      have hpW : SymmetricProductSpace.mk p ∉ W := fun h' => hwV (hp ▸ hWV h')
      have hθ : ∀ (ξ' : Fin d → ℂ) (c : ℝ × ℝ),
          mkDeriv (fun k => h t (p k)) (fun k => dh (p k) (ξ' k)) = planeVel v w c →
          mkDeriv p ξ' = planeVel (stripForm u) w c := fun ξ' c hc => by
        rw [← hF.mfderiv_tupleMap_of_notMem ht hpW]
        refine ModuliTransport.mfderiv_injective (Φ t) _ ?_
        rw [mfderiv_apply_tupleMap, hpu]
        exact hc.trans (hvel w hw c)
      have hle := htame w.1 (Ioo_subset_Icc_self hw.2.1) p (hp ▸ hwV) χ χ'
        (by rw [hθ χ' _ hζ, hθ χ _ hξ, hp]; exact heq w hw)
      have hY : 0 ≤ ∑ k, g.inner (p k) (Complex.I * χ k) (χ' k) :=
        nonneg_of_mul_nonneg_right ((Finset.sum_nonneg fun k _ => add_nonneg
          (inner_surface_self_nonneg g _ _) (inner_surface_self_nonneg g _ _)).trans hle) hCP0
      refine (Finset.sum_le_sum fun k _ => add_le_add (hg₂ (p k) (χ k)).2
        (hg₂ (p k) (χ' k)).2).trans ?_
      simp only [← mul_add, ← Finset.mul_sum]
      refine (mul_le_mul_of_nonneg_left hle hC0.le).trans ?_
      linarith
  refine le_of_eq_of_le ?_ (hmain (S := T t) (O := (h t).symm ⁻¹' O)
    (lam₀ := CPT.formComap (h t).symm lamB) (lam₁ := CPT.formComap (h t).symm lamA)
    (A₀ := fun k => h t '' b k) (A₁ := fun k => h t '' a k) (D := ball z δ) (v := v) (e := e')
    (hF.invariant t ht) (hlam hlB) (hlam hlA) (hbound hbB) (hbound hbA)
    (fun k => ((h t).toHomeomorph.isClosedMap _ (hb k)))
    (fun k => ((h t).toHomeomorph.isClosedMap _ (ha k))) (hdisj hbd) (hdisj had)
    (hvanish htB) (hvanish htA)
    ((he.comp (Φ t).symm.contMDiff).mdifferentiable (by simp)) hebd isOpen_ball
    (((Φ t).contMDiff.comp_contMDiffOn hsol.contMDiffOn).mono
      (inter_subset_inter_left _ (subset_univ _))) (fun w hw q hq => ?_)
    (fun c _ => hedge hbW _ (hsol.edge_zero c (mem_univ _)))
    (fun c _ => hedge haW _ (hsol.edge_one c (mem_univ _))) (fun w hw => ?_)
    (fun w hw => htamev w ⟨mem_univ w, hw.2⟩) z hz
    (closedBall_subset_ball (half_lt_self hδ)) s hs)
  · simp only [e', v, comp_apply, (Φ t).symm_apply_apply]
  · have hq' : q ∈ points (Φ t (stripForm u w)) := hq
    rw [← map_comparisonMap (h := h) t (stripForm u w), points_map, Multiset.mem_map] at hq'
    obtain ⟨p, hp, rfl⟩ := hq'
    rw [mem_preimage, (h t).symm_apply_apply]
    exact hO w hw p hp
  · exact eventually_nodup_strip hVt hdiagt (hdisj hbd) isOpen_univ
      (by rw [univ_inter]; exact ((convex_Ioo (0 : ℝ) 1).prod convex_univ).isPreconnected)
      ((Φ t).contMDiff.comp_contMDiffOn hsol.contMDiffOn)
      (fun w hw hwV => hhol' w hw (by
        obtain ⟨y', hy', hyw⟩ := hwV
        exact (Φ t).injective hyw ▸ hy'))
      (mem_univ ((0 : ℝ), (0 : ℝ))) (Or.inl rfl)
      (hedge hbW _ (hsol.edge_zero 0 (mem_univ _))) ⟨mem_univ w, hw.2⟩

end IsTrivialisedFamily

/-- **Small squares of the strips of a diagram near a parameter.**  Near the base of a trivialised
family for the data of a diagram the discs of `w`-free classes that are smooth up to the boundary
have little energy on small squares, uniformly. -/
theorem AnalyticData.exists_eventually_small_energy_stripForm {D : PointedDiagram}
    (A : AnalyticData D) {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {T : E → Type*}
    [∀ a, TopologicalSpace (T a)] [∀ a, ChartedSpace ℂ (T a)] [∀ a, RiemannSurface (T a)]
    [∀ a, Nonempty (T a)]
    {h : ∀ a, D.Surface ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ T a}
    {Φ : ∀ a, SymmetricProductSpace D.Surface D.d ≃ₘ^∞⟮𝓘(ℝ, Fin D.d → ℂ),
      𝓘(ℝ, Fin D.d → ℂ)⟯ SymmetricProductSpace (T a) D.d}
    {g' : ∀ a, Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, ℂ) ∞ ℂ
      fun x : T a => TangentSpace 𝓘(ℝ, ℂ) x}
    {U : Set E} {a₀ : E} {W : Set (SymmetricProductSpace D.Surface D.d)}
    (hF : IsTrivialisedFamily h Φ A.metric g' U a₀ W) (hWV : W ⊆ A.nearDiagonal)
    {J₀ : EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)}
    (hJ₀ : A.IsPath J₀) {ι : Type*} {l : Filter ι} {τ : ι → E} (hτ : Tendsto τ l (𝓝 a₀))
    {K : ι → EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)}
    (hK : Tendsto K l (𝓝 J₀))
    (hKac : ∀ᶠ i in l, IsAlmostComplexPath 𝓘(ℝ, Fin D.d → ℂ) (K i))
    (hKV : ∀ᶠ i in l, ∀ s ∈ Icc (0 : ℝ) 1, ∀ x ∈ A.nearDiagonal, K i s x =
      pullbackPath (Φ (τ i)) (complexStructurePath (SymmetricProductSpace (T (τ i)) D.d)) s x)
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {e : SymmetricProductSpace D.Surface D.d → X}
    (he : ContMDiff 𝓘(ℝ, Fin D.d → ℂ) 𝓘(ℝ, X) ∞ e) {η : ℝ} (hη : 0 < η) :
    ∃ r > (0 : ℝ), ∀ᶠ i in l, ∀ (x y : SymmetricProductSpace D.Surface D.d)
      (φ : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) x y),
      IsWFree (range ∘ D.lower) (range ∘ D.upper) D.w φ →
      ∀ u ∈ moduliSpace 𝓘(ℝ, Fin D.d → ℂ) (K i) (torus (range ∘ D.lower))
          (torus (range ∘ D.upper)) x y φ,
        IsSmoothUpToBoundary 𝓘(ℝ, Fin D.d → ℂ) u →
        ∀ z ∈ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ), ∀ s ≤ r,
          ∫⁻ w in Ioo (0 : ℝ) 1 ×ˢ univ ∩ closedBall z s,
            ENNReal.ofReal (‖fderiv ℝ (fun w => e (stripForm u w)) w‖ ^ 2) ≤
              ENNReal.ofReal η := by
  obtain ⟨J', ⟨-, -, hVo, hdiag, hBV, hT, hg⟩, -⟩ := A.exists_isNearlySymmetric
  obtain ⟨r₀, hr₀, hr₀U⟩ := Metric.isOpen_iff.1 hF.isOpen_params a₀ hF.base_mem
  obtain ⟨N, hNo, hwN, hN⟩ := hF.exists_avoid_basepoints hr₀U hg
    (fun k => (D.isClosed_circles k).1) (fun k => (D.isClosed_circles k).2) (w := D.w)
    (fun i h => by
      obtain ⟨j, hj⟩ := mem_iUnion.1 h
      exact hj.elim (D.w_notMem_circle i j).1 (D.w_notMem_circle i j).2)
    hVo hT hWV fun i q ⟨j, hj⟩ => hBV ⟨q, ⟨j, hj ▸ A.w_mem i⟩, rfl⟩
  obtain ⟨O, lamA, lamB, C, hC, hlA, hlB, hbA, hbB, htA, htB, hNO⟩ :=
    A.exists_primitives hNo fun i => ⟨D.w i, mem_connectedComponentIn (D.w_notMem i), hwN i⟩
  obtain ⟨r, hr, hmain⟩ := hF.exists_eventually_small_energy (B := A.marked)
    (a := range ∘ D.lower) (b := range ∘ D.upper) ⟨hVo, hdiag, hBV, hT, hg⟩ hWV hJ₀ hτ hK hKac hKV
    (fun k => (D.isClosed_circles k).1) (fun k => (D.isClosed_circles k).2) D.lower_disjoint
    D.upper_disjoint hlA hlB hC hbA hbB htA htB he hη (δ := 1) one_pos
  refine ⟨r, hr, ?_⟩
  filter_upwards [hmain, hτ.eventually (ball_mem_nhds a₀ hr₀), hKV]
    with i hi hir hJV x y φ hφ u hu hsm
  intro z hz
  refine hi x y φ u hu hsm z hz fun w hw p hp => ?_
  have hball := StripDisc.stripMap_mem_closedBall
    (w := (w.1 : ℂ) + w.2 * Complex.I) (by simpa using hw.2.1)
  rw [show stripForm u w = u ⟨_, hball⟩ from StripDisc.diskExtension_apply hball] at hp
  exact hNO p (hN (τ i) hir (K i) hJV x y φ hφ u hu ⟨_, hball⟩ p hp)

end FloerAnalysis
