/-
The curves in the standard tube are confined.
-/
import Canon.Lemmas.BareCurves.Tube.Area
import Canon.Lemmas.BareCurves.Tube.Covers
import Canon.Lemmas.BareCurves.Tube.Forms
import Canon.Lemmas.BareCurves.Tube.Structures
import Canon.Lemmas.BareCurves.Value.Confined
import Canon.Lemmas.Manifold.DiffeomorphComp
import Canon.Lemmas.Manifold.LocalDiffeomorphCodRestrict

/-!
# The curves in the standard tube are confined

The standard tube is an open part of a longer one, and the holomorphic curves there are covers of
the annulus. So curves for structures near a product structure, with a given area, lie in a compact
part of the tube.

## Main results

* `BareCurves.exists_isOpenPart`: open embeddings give open parts.
* `BareCurves.exists_isConfined_tube`: **the curves are confined**.
-/

open Function Manifold Set SkeinCount TopologicalSpace Topology
open Homfly hiding thickening
open scoped ContDiff

noncomputable section

namespace BareCurves

/-- Three-space. -/
private abbrev R3 : Type := EuclideanSpace ℝ (Fin 3)

section Open

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {X : Type} [TopologicalSpace X]
  [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X] {M : Type} [TopologicalSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
  {E' : Type} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {X' : Type} [TopologicalSpace X']
  [ChartedSpace E' X'] [IsManifold 𝓘(ℝ, E') ∞ X'] {M' : Type} [TopologicalSpace M']
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M'] [IsManifold (𝓡 3) ∞ M']
  {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]

/-- **Open embeddings give open parts** if they carry one threefold to the other one. -/
theorem exists_isOpenPart {i' : M' → X'} {i : M → X} {φ : X' → X} {w : X → V}
    (hw : IsSmoothEmbedding 𝓘(ℝ, E) 𝓘(ℝ, V) ∞ w)
    (hφ : IsLocalDiffeomorph 𝓘(ℝ, E') 𝓘(ℝ, E) ∞ φ) (hφi : Injective φ)
    (hi' : IsEmbeddedSubmanifold (𝓡 3) 𝓘(ℝ, E') i') (hi : IsEmbeddedSubmanifold (𝓡 3) 𝓘(ℝ, E) i)
    (h : ∀ x, φ x ∈ range i ↔ x ∈ range i') (o : Orientation (𝓡 3) M) :
    ∃ (o' : Orientation (𝓡 3) M') (ψ : M' → M), ∀ (σ' : SymplecticForm 𝓘(ℝ, E') X')
      (J' : EndoField E' X') (σ : SymplecticForm 𝓘(ℝ, E) X) (J : EndoField E X),
      (∀ x, ∀ v w : TangentSpace 𝓘(ℝ, E') x, σ'.toFun x ![v, w] =
        σ.toFun (φ x) ![mfderiv 𝓘(ℝ, E') 𝓘(ℝ, E) φ x v, mfderiv 𝓘(ℝ, E') 𝓘(ℝ, E) φ x w]) →
      (∀ x v, mfderiv 𝓘(ℝ, E') 𝓘(ℝ, E) φ x (J' x v) =
        J (φ x) (mfderiv 𝓘(ℝ, E') 𝓘(ℝ, E) φ x v)) →
      IsOpenPart (o' := o') (o := o) (fun _ => True) σ' J' i' (fun _ => True) σ J i φ ψ := by
  have h1 (m : M') : ∃ m', i m' = φ (i' m) := (h _).2 ⟨m, rfl⟩
  choose ψ hψ using h1
  have hφe : IsEmbedding φ :=
    (hφ.isLocalHomeomorph.isOpenEmbedding_of_injective hφi).isEmbedding
  have h2 : i ∘ ψ = φ ∘ i' := funext hψ
  have hψc : Continuous ψ := hi.isEmbedding.continuous_iff.2
    (h2 ▸ hφ.contMDiff.continuous.comp hi'.contMDiff.continuous)
  have hψs : ContMDiff (𝓡 3) (𝓡 3) ∞ ψ := fun m => by
    refine contMDiffAt_of_comp_eq_of_injective_mfderiv (hw.contMDiff.comp hi.contMDiff)
      (hw.contMDiff.comp (hφ.contMDiff.comp hi'.contMDiff)) hψc (fun m => congrArg w (hψ m)) ?_
    rw [mfderiv_comp (ψ m) (hw.contMDiff.mdifferentiableAt (by simp))
      (hi.contMDiff.mdifferentiableAt (by simp))]
    exact (hw.isImmersion.injective_mfderiv (by simp) _).comp (hi.injective_mfderiv _)
  have hψd (m) : Bijective (mfderiv (𝓡 3) (𝓡 3) ψ m) := by
    have h3 := mfderiv_comp m (hi.contMDiff.mdifferentiableAt (by simp) (x := ψ m))
      (hψs.mdifferentiableAt (by simp))
    rw [h2, mfderiv_comp m (hφ.contMDiff.mdifferentiableAt (by simp))
      (hi'.contMDiff.mdifferentiableAt (by simp))] at h3
    have h4 : Injective (mfderiv (𝓡 3) (𝓡 3) ψ m) := fun v w hv =>
      ((hφ (i' m)).mfderivToContinuousLinearEquiv (by simp)).injective.comp
        (hi'.injective_mfderiv m) ((DFunLike.congr_fun h3 v).trans
          ((congrArg (mfderiv (𝓡 3) 𝓘(ℝ, E) i (ψ m)) hv).trans (DFunLike.congr_fun h3 w).symm))
    have : FiniteDimensional ℝ (TangentSpace (𝓡 3) m) :=
      inferInstanceAs (FiniteDimensional ℝ (EuclideanSpace ℝ (Fin 3)))
    have : FiniteDimensional ℝ (TangentSpace (𝓡 3) (ψ m)) :=
      inferInstanceAs (FiniteDimensional ℝ (EuclideanSpace ℝ (Fin 3)))
    exact ⟨h4, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (f := (mfderiv (𝓡 3) (𝓡 3) ψ m).toLinearMap) rfl).1 h4⟩
  exact ⟨o.comap ψ (hψs.of_le (by simp)) hψd, ψ, fun σ' J' σ J h3 h4 => ⟨hφ, hφi, hψs,
    .of_comp hψc hi.contMDiff.continuous (h2 ▸ hφe.comp hi'.isEmbedding),
    Orientation.preserves_comap _ _ _ _, fun _ => Iff.rfl, h3, h4, fun m => (hψ m).symm,
    fun x m hx => by
      obtain ⟨m', rfl⟩ := (h x).1 ⟨m, hx.symm⟩
      exact ⟨m', rfl, hi.isEmbedding.injective ((hψ m').trans hx)⟩⟩⟩

end Open

/-- The standard tube without bounds for the first coordinate. -/
private def longTube : Opens (Fin 3 → ℂ) :=
  ⟨{z | z 0 ≠ 0 ∧ ‖z 1‖ < 1 ∧ ‖z 2‖ < 1},
    (isOpen_ne_fun (continuous_apply 0) continuous_const).inter
      ((isOpen_lt (continuous_apply 1).norm continuous_const).inter
        (isOpen_lt (continuous_apply 2).norm continuous_const))⟩

/-- The two solid tori in the longer tube. -/
private def longBrane (m : thickening tubeRegion) : longTube :=
  ⟨(tubeBrane m).1, tube_apply_zero_ne_zero _, (tubeBrane m).2.2⟩

/-- The second and the third coordinate are divided by two. -/
private def thin : (Fin 3 → ℂ) ≃L[ℝ] Fin 3 → ℂ :=
  .piCongrRight fun k => if k = 0 then .refl ℝ ℂ else .smulLeft (Units.mk0 (2⁻¹ : ℝ) (by norm_num))

private theorem thin_apply (z : Fin 3 → ℂ) : thin z = ![z 0, z 1 / 2, z 2 / 2] := by
  refine funext fun k => ?_
  fin_cases k <;> simp [thin, Units.smul_def, div_eq_inv_mul]

/-- The standard tube as a thinner part of the longer one. -/
private def thinTube (z : tube) : longTube :=
  ⟨thin z, by
    have h := z.2.2
    rw [thin_apply]
    refine ⟨tube_apply_zero_ne_zero z, ?_⟩
    simp only [Matrix.cons_val, norm_div, Complex.norm_ofNat]
    constructor <;> linarith [h.1, h.2, norm_nonneg (z.1 1), norm_nonneg (z.1 2)]⟩

private theorem isLagrangianEmbedding_longBrane {c c' : ℝ}
    {σ : SymplecticForm 𝓘(ℝ, Fin 3 → ℂ) longTube} (hσ : IsProductForm c c' σ) :
    σ.IsLagrangianEmbedding (𝓡 3) longBrane := by
  obtain ⟨σ', hσ'⟩ := exists_isProductForm (U := tube)
    (fun z hz => tube_apply_zero_ne_zero ⟨z, hz⟩) hσ.1 hσ.2.1
  have h0 := (isLagrangianEmbedding_tubeBrane hσ').2
  have hv : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℂ) ∞ fun m => (tubeBrane m).1 :=
    contMDiff_subtype_val.comp contMDiff_tubeBrane
  have hs : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℂ) ∞ longBrane := contMDiff_opens_iff.2 hv
  have h1 (m) (v : R3) : (mfderiv (𝓡 3) 𝓘(ℝ, Fin 3 → ℂ) longBrane m v : Fin 3 → ℂ) =
      mfderiv (𝓡 3) 𝓘(ℝ, Fin 3 → ℂ) tubeBrane m v := by
    have h2 := (hasMFDerivAt_comp_val (A := id) differentiableAt_id
      (hs.mdifferentiableAt (by simp) (x := m))).mfderiv
    have h3 := (hasMFDerivAt_comp_val (A := id) differentiableAt_id
      (contMDiff_tubeBrane.mdifferentiableAt (by simp) (x := m))).mfderiv
    rw [fderiv_id] at h2 h3
    exact DFunLike.congr_fun (h2.symm.trans h3) v
  refine ⟨⟨.of_comp hs.continuous continuous_subtype_val
    (IsEmbedding.subtypeVal.comp h0.1.isEmbedding :), hs, fun m v w hv => ?_⟩, h0.2.1,
      fun m v w => ?_⟩
  · exact h0.1.injective_mfderiv m ((h1 m v).symm.trans (hv.trans (h1 m w)))
  · refine (hσ.2.2 (longBrane m) _ _).trans ?_
    rw [h1 m v, h1 m w]
    exact (hσ'.2.2 (tubeBrane m) _ _).symm.trans (h0.2.2 m v w)

private theorem mem_range_longBrane {z : longTube} : z ∈ range longBrane ↔
    (‖z.1 0‖ = 1 ∧ (z.1 1).im = 0 ∧ (z.1 2).im = 0) ∨
      (‖z.1 0‖ = 2 ∧ (z.1 1).re = 0 ∧ (z.1 2).re = 0) := by
  constructor
  · rintro ⟨m, rfl⟩
    exact mem_range_tubeBrane.1 (mem_range_self m)
  · intro h
    have h1 : z.1 ∈ tube := ⟨by rcases h with h | h <;> rw [h.1] <;> norm_num, z.2.2⟩
    obtain ⟨m, hm⟩ := (mem_range_tubeBrane (z := ⟨z, h1⟩)).2 h
    exact ⟨m, Subtype.ext (congrArg Subtype.val hm :)⟩

private theorem isLocalDiffeomorph_thinTube :
    IsLocalDiffeomorph 𝓘(ℝ, Fin 3 → ℂ) 𝓘(ℝ, Fin 3 → ℂ) ∞ thinTube :=
  isLocalDiffeomorph_codRestrict_opens (thin.toDiffeomorph.isLocalDiffeomorph_diffeomorph_comp_iff.2
    (isLocalDiffeomorph_subtype_val tube)) longTube fun z => (thinTube z).2

private theorem mfderiv_thinTube (z : tube) (v : Fin 3 → ℂ) :
    (mfderiv 𝓘(ℝ, Fin 3 → ℂ) 𝓘(ℝ, Fin 3 → ℂ) thinTube z v : Fin 3 → ℂ) =
      ![v 0, v 1 / 2, v 2 / 2] := by
  have h1 := (hasMFDerivAt_comp_val (A := id) differentiableAt_id
    (isLocalDiffeomorph_thinTube.contMDiff.mdifferentiableAt (by simp) (x := z))).mfderiv
  have h2 := (hasMFDerivAt_comp_val (u := (id : tube → tube)) (A := thin) (p := z)
    thin.differentiableAt mdifferentiableAt_id).mfderiv
  rw [fderiv_id] at h1
  rw [thin.fderiv] at h2
  exact (DFunLike.congr_fun (h1.symm.trans h2) v).trans
    ((congrArg thin (DFunLike.congr_fun mfderiv_id v)).trans (thin_apply v))

/-- The standard tube is an open part of the longer one. -/
private theorem exists_isOpenPart_thinTube : ∃ (o : Orientation (𝓡 3) (thickening tubeRegion))
    (ψ : thickening tubeRegion → thickening tubeRegion), ∀ (c c' l : ℝ)
      (σ : SymplecticForm 𝓘(ℝ, Fin 3 → ℂ) tube) (σ' : SymplecticForm 𝓘(ℝ, Fin 3 → ℂ) longTube),
      IsProductForm c c' σ → IsProductForm c (4 * c') σ' →
        IsOpenPart (o' := o) (o := thickeningOrientation tubeRegion) (fun _ => True) σ
          (productStructure l 1) tubeBrane (fun _ => True) σ' (productStructure l 1) longBrane
            thinTube ψ := by
  obtain ⟨σ₀, h₀⟩ := exists_isProductForm (U := tube)
    (fun z hz => tube_apply_zero_ne_zero ⟨z, hz⟩) one_pos one_pos
  obtain ⟨σ₁, h₁⟩ := exists_isProductForm (U := longTube) (fun z hz => hz.1) one_pos one_pos
  obtain ⟨o, ψ, h⟩ := exists_isOpenPart (V := Fin 3 → ℂ) (IsSmoothEmbedding.of_opens longTube)
    isLocalDiffeomorph_thinTube (fun z w h => Subtype.ext (thin.injective (congrArg Subtype.val h)))
    (isLagrangianEmbedding_tubeBrane h₀).2.1 (isLagrangianEmbedding_longBrane h₁).1 (fun z => by
      rw [mem_range_longBrane, mem_range_tubeBrane]
      simp [thinTube, thin_apply]) (thickeningOrientation tubeRegion)
  refine ⟨o, ψ, fun c c' l σ σ' hσ hσ' => h σ _ σ' _ (fun z v w => ?_) fun z v => ?_⟩
  · refine (hσ.2.2 z v w).trans (Eq.trans ?_ (hσ'.2.2 (thinTube z) _ _).symm)
    rw [mfderiv_thinTube z v, mfderiv_thinTube z w]
    simp only [thinTube, thin_apply, Matrix.cons_val, Complex.mul_im, Complex.conj_re,
      Complex.conj_im, Complex.div_ofNat_re, Complex.div_ofNat_im]
    ring
  · refine (mfderiv_thinTube z _).trans (Eq.trans ?_ ((congrArg
      (productStructure l 1 (thinTube z)) (mfderiv_thinTube z v)).trans
        (productStructure_apply _ _ _ _)).symm)
    have h := congrFun (productStructure_apply l 1 z v)
    rw [h 0, h 1, h 2]
    refine funext fun j => ?_
    fin_cases j <;> refine Complex.ext ?_ ?_ <;>
      simp [thinTube, thin_apply, stretch_apply, neg_div]

/-- **The curves of one winding number in the standard tube are confined.** -/
theorem exists_isConfined_tube {l c c' : ℝ → ℝ} (hl : ContDiff ℝ ∞ l) (hl0 : ∀ t, 0 < l t)
    (hc : Continuous c) (hc' : Continuous c') {σ : ℝ → SymplecticForm 𝓘(ℝ, Fin 3 → ℂ) tube}
    (hσ : ∀ t, IsProductForm (c t) (c' t) (σ t)) (k n : ℤ) : ∃ K, IsCompact K ∧ ∃ a, ∃ ε > 0,
      ∀ t ∈ Icc (0 : ℝ) 1, IsConfined (L := range tubeBrane) (σ t) (productStructure (l t) 1)
        (areaClass (σ t) (k * (2 * Real.pi * Real.log 2 * c t))) n K a ε := by
  have hU (z) (hz : z ∈ longTube) : z 0 ≠ 0 := hz.1
  choose σ' hσ' using fun t => exists_isProductForm hU (hσ t).1 (mul_pos four_pos (hσ t).2.1)
  obtain ⟨o, ψ, h⟩ := exists_isOpenPart_thinTube
  -- the classes do not depend on the time
  have h1 (t) : areaClass (L := range tubeBrane) (σ t) (k * (2 * Real.pi * Real.log 2 * c t)) =
      areaClass (σ 0) (k * (2 * Real.pi * Real.log 2 * c 0)) := by
    refine Set.ext fun A => forall₃_congr fun u hu hA => ?_
    rw [← mul_right_inj' (hσ 0).1.ne', mul_area_eq (hσ t) (hσ 0) hu,
      ← mul_right_inj' (hσ t).1.ne' (b := area u (σ 0))]
    ring_nf
  obtain ⟨a, ha⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Icc (0 : ℝ) 1)
    (f := fun t => k * (2 * Real.pi * Real.log 2 * c t)) (by fun_prop)
  -- the holomorphic curves
  have hn (k : Fin 3) : Continuous fun z : Fin 3 → ℂ => ‖z k‖ := (continuous_apply k).norm
  have hC : IsCompact {z : longTube | ‖z.1 0‖ ∈ Icc (1 / 2) 4 ∧ ‖z.1 1‖ ≤ 1 / 2 ∧
      ‖z.1 2‖ ≤ 1 / 2} := by
    refine IsInducing.subtypeVal.isCompact_preimage' (Metric.isCompact_of_isClosed_isBounded
      (s := {z : Fin 3 → ℂ | ‖z 0‖ ∈ Icc (1 / 2) 4 ∧ ‖z 1‖ ≤ 1 / 2 ∧ ‖z 2‖ ≤ 1 / 2}) ?_ ?_) ?_
    · exact (isClosed_Icc.preimage (hn 0)).inter ((isClosed_le (hn 1) continuous_const).inter
        (isClosed_le (hn 2) continuous_const))
    · refine (Metric.isBounded_closedBall (x := 0) (r := 4)).subset fun z hz => ?_
      rw [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg (by norm_num)]
      intro k
      fin_cases k
      exacts [hz.1.2, hz.2.1.trans (by norm_num), hz.2.2.trans (by norm_num)]
    · rw [Subtype.range_val]
      exact fun z hz => ⟨norm_pos_iff.1 (by linarith [hz.1.1]), by linarith [hz.2.1],
        by linarith [hz.2.2]⟩
  have hK : IsCompact {z : longTube | z.1 1 = 0 ∧ z.1 2 = 0 ∧ ‖z.1 0‖ ∈ Icc 1 2} := by
    have h (k : Fin 3) : Continuous fun z : longTube => z.1 k :=
      (continuous_apply k).comp continuous_subtype_val
    refine hC.of_isClosed_subset ((isClosed_eq (h 1) continuous_const).inter
      ((isClosed_eq (h 2) continuous_const).inter (isClosed_Icc.preimage (h 0).norm)))
        fun z ⟨h5, h6, h7⟩ => ⟨⟨by linarith [h7.1], by linarith [h7.2]⟩, ?_, ?_⟩
    · simp [h5]
    · simp [h6]
  have hJ := isSmoothFamily_productStructure hU hl hl0 (ρ := fun _ => 1) contDiff_const
    fun _ _ => one_pos
  obtain ⟨K, hK, ε, hε, h4⟩ := exists_isConfined_path (fun t => h _ _ (l t) _ _ (hσ t) (hσ' t)) hJ
    (fun t => isTamed_productStructure hU (hl0 t) (fun _ => one_pos) (hσ' t)
      (hJ t).isAlmostComplexStructure)
    (isContinuousFamily_productForm hU hc (continuous_const.mul hc') hl0 (fun _ _ => one_pos) hσ')
    (fun t => isLagrangianEmbedding_longBrane (hσ' t)) (by
      rw [Set.ext fun z => mem_range_longBrane (z := z)]
      exact isClosed_setOf_tori.preimage continuous_subtype_val)
    (IsSmoothEmbedding.of_opens longTube) (hC.closure_of_subset (by
      rintro _ ⟨z, rfl⟩
      have h := z.2
      simp only [mem_ofPred_eq, thinTube, thin_apply, Matrix.cons_val, norm_div, Complex.norm_ofNat]
      exact ⟨⟨h.1.1.le, h.1.2.le⟩, by linarith [h.2.1], by linarith [h.2.2]⟩)) hK (by
      rintro z ⟨h5, h6, h7⟩
      refine ⟨⟨z, ⟨by linarith [h7.1], by linarith [h7.2]⟩, by simp [h5], by simp [h6]⟩,
        Subtype.ext ((thin_apply z).trans (funext fun k => ?_))⟩
      fin_cases k <;> simp [h5, h6])
    (n := n) (fun t ht u hu ⟨A, hA, h⟩ =>
      (((h1 t).symm ▸ hA : A ∈ areaClass (σ t) _) u hu h).trans_le
        ((le_abs_self _).trans (ha t ht)))
    fun t _ u _ hu _ _ _ _ _ p =>
      eq_zero_of_isHolomorphic_of_forall hU (fun _ => mem_range_longBrane.1) (hl0 t) hu p
  exact ⟨K, hK, a, ε, hε, fun t ht => (h1 t).symm ▸ h4 t ht⟩

end BareCurves
