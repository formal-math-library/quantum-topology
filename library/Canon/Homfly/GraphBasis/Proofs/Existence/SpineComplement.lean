/-
The complement of the spine in the handlebody.
-/
import Canon.Homfly.GraphBasis.Proofs.Existence.Curves
import Canon.Homfly.GraphBasis.Proofs.Existence.PlaneSweep

/-!
# The complement of the spine

Off the spine the handlebody is the product of its surface, less the tops of the segments to the
marks, and a half-open interval: collapse the coupons, lower the lifted core to the plane and
use the sweep.

## Main definitions

* `SkeinStructure.GraphBasis.surfaceInSpace`, `spineTops`.

## Main results

* `SkeinStructure.GraphBasis.exists_homeomorph_spine_compl`.
-/

open Set Function Topology

noncomputable section

namespace SkeinStructure.GraphBasis

variable (G n : ℕ)

/-- The handlebody is compact in space. -/
theorem isCompact_solid : IsCompact (Model.solid G) := by
  rw [← Model.range_toSpace]
  exact isCompact_range (Model.contMDiff_toSpace G).continuous

/-- The surface of the handlebody in space. -/
def surfaceInSpace : Set (ℝ × ℝ × ℝ) := {p | p.2.2 ^ 2 = sheetProfile G (p.1, p.2.1)}

/-- The tops of the segments to the marks. -/
def spineTops : Set (ℝ × ℝ × ℝ) := {p | (p.1, p.2.1) ∈ feet n ∧ p.2.2 = sheetHeight G}

/-- The upper sheet over the flat part. -/
theorem sqrt_sheetProfile_of_mem_flat {q : ℝ × ℝ} (hq : q ∈ Model.flat G) :
    √(sheetProfile G q) = sheetHeight G := by
  rw [sheetProfile_of_mem_flat G hq, Real.sqrt_sq (sheetHeight_pos G).le]

/-- The lift carries exactly the core of the solid to the lifted core. -/
theorem lift_mem_liftedCore_iff_coreSet {p : ℝ × ℝ × ℝ} :
    lift G n p ∈ liftedCore G n ↔
      ((p.1, p.2.1), p.2.2) ∈ PlanarSweep.coreSet (sheetProfile G) (core G n) (feet n) := by
  rw [lift_mem_liftedCore_iff]
  refine or_congr Iff.rfl (and_congr_right fun hq => ?_)
  have hH := sheetHeight_pos G
  show _ ↔ 0 ≤ p.2.2 ∧ p.2.2 ^ 2 ≤ sheetProfile G (p.1, p.2.1)
  rw [sheetProfile_of_mem_flat G (core_subset_flat G n (feet_subset_core G n hq)), Set.mem_Icc]
  exact and_congr_right fun h0 => (pow_le_pow_iff_left₀ h0 hH.le two_ne_zero).symm

/-- **Off the spine the handlebody is its surface off the tops times `[0, 1)`.** -/
theorem exists_homeomorph_spine_compl :
    ∃ h : {p : Model.solid G // p.1 ∉ spineSet G n} ≃ₜ
        {p : surfaceInSpace G // p.1 ∉ spineTops G n} × Ico (0 : ℝ) 1,
      ∀ x p, x.1.1 = p.1.1 → h x = (p, ⟨0, le_rfl, zero_lt_one⟩) := by
  have := isCompact_iff_compactSpace.1 (isCompact_solid G)
  let q : Model.solid G → Model.solid G := fun p =>
    ⟨collapse G n p, collapse_mem_solid G n p.2⟩
  let l : Model.solid G → Model.solid G := fun p =>
    ⟨lift G n p, (lift_mem_solid_iff G n).2 p.2⟩
  let A : Set (Model.solid G) := {p | p.1 ∈ liftedCore G n}
  have hqA : ∀ p, p ∈ q ⁻¹' A ↔ p.1 ∈ spineSet G n := fun p => collapse_mem_liftedCore_iff G n
  obtain ⟨e₁, he₁⟩ := exists_homeomorph_compl_preimage (f := q)
    (((continuous_collapse G n).comp continuous_subtype_val).subtype_mk _) A
    (fun a ha b hb h => Subtype.ext (collapse_injOn G n (fun hh => ha ((hqA a).2 hh))
      (fun hh => hb ((hqA b).2 hh)) (congrArg Subtype.val h)))
    fun y _ => by
      obtain ⟨p, hp, e⟩ := exists_collapse_eq G n y.2
      exact ⟨⟨p, hp⟩, Subtype.ext e⟩
  obtain ⟨e₂, he₂⟩ := exists_homeomorph_compl_preimage (f := l)
    (((continuous_lift G n).comp continuous_subtype_val).subtype_mk _) A
    (fun a _ b _ h => Subtype.ext (injective_lift G n (congrArg Subtype.val h)))
    fun y _ => by
      obtain ⟨p, e⟩ := surjective_lift G n y.1
      exact ⟨⟨p, (lift_mem_solid_iff G n).1 (e ▸ y.2)⟩, Subtype.ext e⟩
  let assoc : ℝ × ℝ × ℝ ≃ₜ (ℝ × ℝ) × ℝ := (Homeomorph.prodAssoc ℝ ℝ ℝ).symm
  let D : Set (ℝ × ℝ) := {q | 0 ≤ sheetProfile G q}
  have hsolid : ∀ p, p ∈ Model.solid G ↔ assoc p ∈ PlanarSweep.solid (sheetProfile G) D :=
    fun p => (mem_solid_iff G).trans
      ⟨fun h => ⟨(sq_nonneg p.2.2).trans h, h⟩, fun h => h.2⟩
  have hsurf : ∀ p, p ∈ surfaceInSpace G ↔
      assoc p ∈ PlanarSweep.solidSurface (sheetProfile G) D :=
    fun p => ⟨fun h => ⟨(sq_nonneg p.2.2).trans_eq h, h⟩, fun h => h.2⟩
  have htop : ∀ p, p ∈ spineTops G n ↔ assoc p ∈ PlanarSweep.feetSet (sheetProfile G) (feet n) :=
    fun p => and_congr_right fun hq => by
      rw [← sqrt_sheetProfile_of_mem_flat G (core_subset_flat G n (feet_subset_core G n hq))]
      rfl
  obtain ⟨e₃, he₃⟩ := (planeSweep G n).exists_homeomorph_solid_compl (continuous_sheetProfile G)
    (sheetProfile_planeFlow_zero G n) (sheetProfile_planeFlow_pos G n) (feet_subset_core G n)
  let a₁ : {p : Model.solid G // p.1 ∉ spineSet G n} ≃ₜ ((q ⁻¹' A)ᶜ : Set _) :=
    (Homeomorph.refl _).subtype fun p => not_congr (hqA p).symm
  let a₃ : ((l ⁻¹' A)ᶜ : Set _) ≃ₜ
      {p : PlanarSweep.solid (sheetProfile G) D //
        p.1 ∉ PlanarSweep.coreSet (sheetProfile G) (core G n) (feet n)} :=
    (assoc.subtype hsolid).subtype fun p => not_congr (lift_mem_liftedCore_iff_coreSet G n)
  let a₄ : {p : PlanarSweep.solidSurface (sheetProfile G) D //
        p.1 ∉ PlanarSweep.feetSet (sheetProfile G) (feet n)} ≃ₜ
      {p : surfaceInSpace G // p.1 ∉ spineTops G n} :=
    ((assoc.subtype hsurf).subtype fun p => not_congr (htop p.1)).symm
  refine ⟨a₁.trans <| e₁.trans <| e₂.symm.trans <| a₃.trans <| e₃.trans <|
    a₄.prodCongr (Homeomorph.refl _), fun x p hxp => ?_⟩
  have hp : p.1.1.2.2 ^ 2 = sheetProfile G (p.1.1.1, p.1.1.2.1) := p.1.2
  have h1 : ((e₁ (a₁ x)).1 : ℝ × ℝ × ℝ) = p.1.1 :=
    (congrArg Subtype.val (he₁ (a₁ x))).trans
      ((congrArg (collapse G n) hxp).trans (collapse_of_sq_eq G n hp))
  have h2 : ((e₂.symm (e₁ (a₁ x))).1 : ℝ × ℝ × ℝ) = p.1.1 := by
    refine injective_lift G n ?_
    rw [lift_of_sq_eq G n hp, ← h1]
    exact congrArg Subtype.val
      ((he₂ _).symm.trans (congrArg Subtype.val (e₂.apply_symm_apply _)))
  show Prod.map a₄ id (e₃ (a₃ (e₂.symm (e₁ (a₁ x))))) = _
  rw [he₃ (a₃ (e₂.symm (e₁ (a₁ x)))) (a₄.symm p) (congrArg assoc h2)]
  exact Prod.ext (a₄.apply_symm_apply p) rfl

end SkeinStructure.GraphBasis

end
