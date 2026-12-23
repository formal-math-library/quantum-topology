/-
The value of the two-point function on the round sphere.
-/
import Canon.DefectTQFT.Proofs.FRS.Factorisation.ArcBall.DoubleSurface
import Canon.DefectTQFT.Proofs.FRS.Factorisation.BulkPairing.ClosingValue
import Canon.DefectTQFT.Proofs.FRS.Factorisation.BulkPairing.Pairing
import Canon.DefectTQFT.Proofs.FRS.Factorisation.BulkPairing.TwoSpheres
import Canon.DefectTQFT.Proofs.FRS.Factorisation.SphereSpace
import Canon.DefectTQFT.Proofs.RT.Finite
import Canon.DefectTQFT.Proofs.RT.Handlebody.Closing.Sphere
import Canon.Lemmas.DefectTQFT.FRS.Factorisation.HandleLoop

/-!
# The value on the round two-point sphere

Against the outside of the shell with the copairings of the two handles a correlator of the round
two-point sphere has the value of its fields and two arc balls have the product of the two
dimensions.  The space is a line, so the correlator is that multiple of the balls.

## Main results

* `DefectTQFT.FRS.sphere_value`: the value.
* `DefectTQFT.FRS.exists_bulkPairing`: the pairing of bulk fields.
-/

open CategoryTheory MonoidalCategory MonObj ComonObj BordismB DGGPR RibbonGraphB TensorCat Set
open DefectTQFT.RoundSphere DefectTQFT.RoundSheets DefectTQFT.FrobeniusNetwork

noncomputable section

universe v

namespace DefectTQFT.FRS

variable {k : Type v} [Field k] [IsAlgClosed k] {C : Type (v + 1)} [Category.{v} C]
  [Preadditive C] [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [BraidedCategory C] [RigidCategory C] {θ : 𝟭 C ≅ 𝟭 C} {D : k}

/-- **The value on the round two-point sphere.** -/
theorem sphere_value (hθ : IsModular k θ) (hD : D ^ 2 = premodularDim k θ) (Z : RTTheory k θ D)
    {A : C} [FrobeniusObj A]
    (hW : ∀ (W : WorldSheet k A) (Wd : Double W), ∃! x, IsCorrelator Z Wd x)
    (hμΔ : Δ[A] ≫ μ[A] = 𝟙 A)
    {i j i' j' : C} [Simple i] [Simple j] (e : i ≅ (i'ᘁ : C)) (e' : j ≅ (j'ᘁ : C)) :
    let colour : Fin 2 → Bool → C :=
      ![fun b => bif b then i else i', fun b => bif b then j else j']
    let coupon : ∀ n, colour n true ⟶ (colour n false)ᘁ := fun
      | 0 => e.hom
      | 1 => e'.hom
    letI := handlePairing θ e
    letI := handlePairing θ e'
    ∀ (φ : bulkFields k A i j) (φ' : bulkFields k A i' j')
      (v : Z.obj (sphereDouble (poleFields φ φ') (poleFields_mem φ φ')).surface)
      (B : DecoratedCobordism DecoratedSurface.empty
        (sphereDouble (poleFields φ φ') (poleFields_mem φ φ')).surface) (c : k),
      IsCorrelator Z (sphereDouble (poleFields φ φ') (poleFields_mem φ φ')) v →
      IsArcBalls (Sum.elim (fun q => ((0 : Fin 2), RoundSheets.spacePoint q))
        fun q => (1, RoundSheets.spacePoint q)) colour coupon B →
      copairedValue (bareField A φ.1) (bareField A φ'.1) = c • 𝟙 (𝟙_ C) →
        v = (D * c / (ribbonScalarDim k θ i * ribbonScalarDim k θ j)) •
          fillingVector Z.map Z.unit B := by
  intro colour coupon
  let := handlePairing θ e
  let := handlePairing θ e'
  intro φ φ' v B c hv hB hc
  obtain ⟨_, hR⟩ := hθ.1
  have := hθ.1.1
  obtain ⟨hfin, -⟩ := hθ.2
  let _ : Fintype (TensorCat.SimpleClass C) := Fintype.ofFinite _
  have hC := IsTensor.unit_end (k := k) (C := C)
  have h1 : 𝟙 (𝟙_ C) ≠ 0 := id_ne_zero_of_bijective_algebraMap hC
  obtain ⟨x, hx, hval⟩ := SphereSketch.exists_isCorrelator_closing hθ hD Z hμΔ
    (poleFields φ φ') (poleFields_mem φ φ') (η_ i i') (η_ j j')
  obtain rfl : v = x := (hW _ _).unique hv hx
  obtain ⟨G, hG, -⟩ := (SphereSketch.outerBands (l := fun b => bif b then i else i')
    (r := fun b => bif b then j else j') (η_ i i') (η_ j j')).exists_cobordismGraph
  let w : Z.obj (doubleSurface (fun b => bif b then i else i') fun b => bif b then j else j') :=
    fillingVector Z.map Z.unit B
  let f : Z.obj (doubleSurface (fun b => bif b then i else i') fun b => bif b then j else j') →ₗ[k]
      k := Z.unit.inv.hom ∘ₗ (Z.map ⟨SphereSketch.outerShell, G, 0⟩).hom
  set di := ribbonScalarDim k θ i
  set dj := ribbonScalarDim k θ j
  have hdi : di ≠ 0 := ribbonScalarDim_ne_zero k θ i
  have hdj : dj ≠ 0 := ribbonScalarDim_ne_zero k θ j
  have hD0 : D ≠ 0 := fun h =>
    IsModular.premodularDim_ne_zero k hθ (by rw [← hD, h, zero_pow two_ne_zero])
  have hfw : f w = di * dj * D⁻¹ ^ 2 := by
    refine (SphereSketch.outer_fillingVector_isArcBalls hθ hD Z (l := fun b => bif b then i else i')
      (r := fun b => bif b then j else j') (η_ i i') (η_ j j') e.hom e'.hom hB G hG).trans ?_
    rw [HandlebodyModel.closedValue_plain_sphere hθ hD Z 0,
      show ReshetikhinTuraev.anomalyFactor k θ D 0 = 1 from zpow_zero _, _root_.one_mul]
    show endScalar k (η_ i i' ≫ e.hom ▷ i' ≫ ε_ i' (i'ᘁ : C)) *
      endScalar k (η_ j j' ≫ e'.hom ▷ j' ≫ ε_ j' (j'ᘁ : C)) * _ = _
    rw [handleLoop_eq k hR hC e, handleLoop_eq k hR hC e', endScalar_smul_id k h1,
      endScalar_smul_id k h1]
  have hfv : f v = c * D⁻¹ := by
    refine (hval G hG).trans ?_
    rw [HandlebodyModel.closedValue_plain_sphere hθ hD Z 0,
      show ReshetikhinTuraev.anomalyFactor k θ D 0 = 1 from zpow_zero _, _root_.one_mul]
    show endScalar k (copairedValue (bareField A φ.1) (bareField A φ'.1)) * _ = _
    rw [hc, endScalar_smul_id k h1]
  have hw : w ≠ 0 := fun h => by
    rw [h, map_zero] at hfw
    exact mul_ne_zero (mul_ne_zero hdi hdj) (pow_ne_zero 2 (inv_ne_zero hD0)) hfw.symm
  have : Simple ((fun b => bif b then i else i') true) := ‹Simple i›
  have : Simple ((fun b => bif b then j else j') true) := ‹Simple j›
  have := RT.finite_obj hθ hD Z
    (doubleSurface (fun b => bif b then i else i') fun b => bif b then j else j')
  obtain ⟨t, ht⟩ := exists_smul_eq_of_finrank_eq_one
    (le_antisymm (finrank_obj_doubleSurface_le_one hθ hD Z (l := fun b => bif b then i else i')
      (r := fun b => bif b then j else j') e e') (Module.finrank_pos_iff_exists_ne_zero.2 ⟨w, hw⟩))
    hw v
  subst ht
  refine congrArg (· • w) ?_
  rw [map_smul, hfw, smul_eq_mul] at hfv
  field_simp at hfv ⊢
  linear_combination hfv

/-- **The pairing of bulk fields on the sphere.** -/
theorem exists_bulkPairing (hθ : IsModular k θ) (hD : D ^ 2 = premodularDim k θ)
    (Z : RTTheory k θ D) {A : C} [FrobeniusObj A]
    (hW : ∀ (W : WorldSheet k A) (Wd : Double W), ∃! x, IsCorrelator Z Wd x)
    (hA : IsSpecialSymmetricFrobenius k θ A) (hμΔ : Δ[A] ≫ μ[A] = 𝟙 A)
    {i j i' j' : C} [Simple i] [Simple j] (e : i ≅ (i'ᘁ : C)) (e' : j ≅ (j'ᘁ : C)) :
    ∃ P, IsBulkPairing Z e e' P ∧ P.IsPerfPair ∧
      ∀ (φ : bulkFields k A i j) (φ' : bulkFields k A i' j'),
        @copairedValue C _ _ _ A _ i i' j j' (handlePairing θ e) (handlePairing θ e')
            (bareField A φ.1) (bareField A φ'.1) =
          (ribbonScalarDim k θ i * ribbonScalarDim k θ j / D * P φ φ') • 𝟙 (𝟙_ C) :=
  exists_bulkPairing_of_value Z e e' hθ hD hW hA hμΔ (sphere_value hθ hD Z hW hμΔ e e')

/-- **Every two-point function on the sphere has this value.** -/
theorem copairedValue_of_isBulkPairing (hθ : IsModular k θ) (hD : D ^ 2 = premodularDim k θ)
    (Z : RTTheory k θ D) {A : C} [FrobeniusObj A]
    (hW : ∀ (W : WorldSheet k A) (Wd : Double W), ∃! x, IsCorrelator Z Wd x)
    (hA : IsSpecialSymmetricFrobenius k θ A) (hμΔ : Δ[A] ≫ μ[A] = 𝟙 A)
    {i j i' j' : C} [Simple i] [Simple j] (e : i ≅ (i'ᘁ : C)) (e' : j ≅ (j'ᘁ : C))
    {P : bulkFields k A i j →ₗ[k] bulkFields k A i' j' →ₗ[k] k} (hP : IsBulkPairing Z e e' P)
    (φ : bulkFields k A i j) (φ' : bulkFields k A i' j') :
    letI := handlePairing θ e
    letI := handlePairing θ e'
    copairedValue (bareField A φ.1) (bareField A φ'.1) =
      (ribbonScalarDim k θ i * ribbonScalarDim k θ j / D * P φ φ') • 𝟙 (𝟙_ C) := by
  obtain ⟨Q, hQ, -, h⟩ := exists_bulkPairing hθ hD Z hW hA hμΔ e e'
  rw [hP.ext hQ]
  exact h φ φ'

end DefectTQFT.FRS

end
