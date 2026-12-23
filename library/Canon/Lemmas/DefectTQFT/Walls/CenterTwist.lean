/-
The twist of the centre on its Lagrangian algebra.
-/
import Canon.Lemmas.DrinfeldCenter.FusionPivotal
import Canon.Lemmas.DrinfeldCenter.TwistKink
import Canon.Lemmas.Pivotal.CyclicTrace
import Canon.Lemmas.TensorCat.CenterOfBraided
import Canon.Lemmas.TensorCat.PivotalDim
import Canon.Lemmas.TensorCat.WittGroup.CenterLagrangian
import Canon.TensorCat.SphericalFusion

/-!
# The Lagrangian algebra of the centre of a spherical category has trivial twist

* `DefectTQFT.Walls.forget_map_pivotalTwist_comp_eq`: the twist of the centre of a spherical
  category fixes every morphism from the underlying object to the unit, by naturality of the
  half-braiding and cyclicity of the partial trace.
* `DefectTQFT.Walls.exists_lagrangian_pivotalTwist_eq_id`: so the centre of a spherical fusion
  category has a condensable algebra `L` with trivial twist and `(FPdim L)² = FPdim Z`.
-/

universe w v u

open CategoryTheory MonoidalCategory TensorCat
open CategoryTheory.PivotalCategoryB (pivotalIso pivotalIso_naturality)

namespace DefectTQFT.Walls

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RigidCategory C]
  [PivotalCategoryB C]

attribute [local instance 2000] RightRigidCategory.rightDual in
/-- The twist of the centre is invisible to morphisms of the underlying object to the unit. -/
theorem forget_map_pivotalTwist_comp_eq [IsSpherical C] (Y : DrinfeldCenter C)
    (g : (DrinfeldCenter.forget C).obj Y ⟶ 𝟙_ C) :
    (DrinfeldCenter.forget C).map ((pivotalTwist (DrinfeldCenter C) pivotalIso
      pivotalIso_naturality).hom.app Y) ≫ g = g := by
  rw [DrinfeldCenter.forget_map_pivotalTwist_hom_app]
  let X := (DrinfeldCenter.forget C).obj Y
  let _ := PivotalCategoryB.leftDualPairing X
  let _ := PivotalCategoryB.leftDualPairing (𝟙_ C)
  have hunit : (DrinfeldCenter.halfBraiding Y (𝟙_ C)).hom = (ρ_ X).hom ≫ (λ_ X).inv :=
    halfBraiding_unit_hom _
  change Pivotal.rightPartialTrace X (Xᘁ : C) (DrinfeldCenter.halfBraiding Y X).hom ≫ g = g
  rw [← Pivotal.rightPartialTrace_comp_right, ← DrinfeldCenter.halfBraiding_naturality Y g, hunit,
    Pivotal.rightPartialTrace_cyclic X (Xᘁ : C) (𝟙_ C) ((𝟙_ C)ᘁ : C) g
      (PivotalCategoryB.matesAgree g)]
  have e : ((ρ_ X).hom ≫ (λ_ X).inv) ≫ 𝟙_ C ◁ g = g ▷ 𝟙_ C ≫ 𝟙 (𝟙_ C ⊗ 𝟙_ C) := by
    rw [Category.assoc, ← leftUnitor_inv_naturality, ← Category.assoc,
      ← rightUnitor_naturality, Category.assoc, unitors_inv_equal,
      Iso.hom_inv_id]
  rw [e, Pivotal.rightPartialTrace_comp_left, Pivotal.rightPartialTrace_id_unit,
    ← PivotalCategoryB.rightTrace_eq, ← IsSpherical.leftTrace_eq_rightTrace,
    ← PivotalCategoryB.dim, PivotalCategoryB.dim_unit, Category.comp_id]

variable {k : Type w} [Field k] [IsAlgClosed k] [CharZero k] [Preadditive C] [Linear k C]
  [MonoidalPreadditive C] [MonoidalLinear k C]

omit [CharZero k] in
/-- An object of the centre of a spherical fusion category with as many morphisms from `X` as
there are from the underlying object of `X` to the unit, for every `X`, has trivial twist. -/
theorem pivotalTwist_app_eq_id_of_finrank [IsSphericalFusion k C]
    [IsFusion k (DrinfeldCenter C)] (A : DrinfeldCenter C)
    (hA : ∀ X : DrinfeldCenter C, Module.finrank k (X ⟶ A) =
      Module.finrank k ((DrinfeldCenter.forget C).obj X ⟶ 𝟙_ C)) :
    (pivotalTwist (DrinfeldCenter C) pivotalIso pivotalIso_naturality).hom.app A = 𝟙 A := by
  let θ := pivotalTwist (DrinfeldCenter C) pivotalIso pivotalIso_naturality
  obtain ⟨D⟩ := nonempty_decomposition_out k A
  have h : ∀ j, D.ι j ≫ θ.hom.app A = D.ι j := by
    intro j
    have hn : D.ι j ≫ θ.hom.app A = θ.hom.app (D.idx j).out ≫ D.ι j := θ.hom.naturality (D.ι j)
    rw [hn]
    by_cases h0 : D.ι j = 0
    · rw [h0, Limits.comp_zero]
    have := fun X Y : C => IsLocallyFinite.finite_hom (k := k) X Y
    have := fun X Y : DrinfeldCenter C => IsLocallyFinite.finite_hom (k := k) X Y
    obtain ⟨c, hc⟩ := exists_smul_id_eq
      (IsLocallyFinite.bijective_algebraMap_end k (D.idx j).out) (θ.hom.app (D.idx j).out)
    have hpos : 0 < Module.finrank k ((DrinfeldCenter.forget C).obj (D.idx j).out ⟶ 𝟙_ C) := by
      rw [← hA]
      exact Module.finrank_pos_iff_exists_ne_zero.2 ⟨D.ι j, h0⟩
    obtain ⟨g, hg⟩ := Module.finrank_pos_iff_exists_ne_zero.1 hpos
    have hk := forget_map_pivotalTwist_comp_eq (D.idx j).out g
    rw [← hc, Functor.map_smul, Linear.smul_comp] at hk
    erw [(DrinfeldCenter.forget C).map_id, Category.id_comp] at hk
    rw [← hc, Linear.smul_comp]
    erw [Category.id_comp]
    rw [smul_left_injective k hg (show c • g = (1 : k) • g by rw [hk, one_smul]), one_smul]
  rw [← D.total_comp (θ.hom.app A)]
  simp only [h]
  exact D.total

/-- **The centre of a spherical fusion category has a Lagrangian algebra with trivial twist.** -/
theorem exists_lagrangian_pivotalTwist_eq_id [IsSphericalFusion k C]
    [IsFusion k (DrinfeldCenter C)] :
    ∃ (L : DrinfeldCenter C) (_ : MonObj L), IsCondensable k L ∧
      (pivotalTwist (DrinfeldCenter C) pivotalIso pivotalIso_naturality).hom.app L = 𝟙 L ∧
      FPdim L ^ 2 = FPdimCat k (DrinfeldCenter C) := by
  have := IsMultitensor.monoidalPreadditiveB (k := k) (C := DrinfeldCenter C)
  obtain ⟨L, _, hL, hdim⟩ := exists_condensable_of_central k (𝟭 (DrinfeldCenter C))
  refine ⟨L, inferInstance, hL, pivotalTwist_app_eq_id_of_finrank L hdim, ?_⟩
  have h := FPdimCat_eq_mul_FPdim_of_surjective k (𝟭 _ ⋙ DrinfeldCenter.forget C) L hdim
    fun Y _ => DrinfeldCenter.exists_forget_map_ne_zero k Y
  have h2 : FPdimCat k (DrinfeldCenter C) = FPdimCat k C ^ 2 := DrinfeldCenter.FPdimCat_eq_sq k
  have h1 : (1 : ℝ) ≤ FPdimCat k C := one_le_FPdimCat_of_isFusion k C
  rw [h, sq] at h2
  rw [h, mul_left_cancel₀ (by linarith) h2, sq]

end DefectTQFT.Walls
