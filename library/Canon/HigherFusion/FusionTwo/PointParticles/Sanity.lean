import Canon.CategoryTheory.Monoidal.Fusion.Tannakian.Symmetric.Sanity
import Canon.HigherFusion.BraidedDelooping.Sanity
import Canon.HigherFusion.FusionTwo.PointParticles
import Canon.Lemmas.CategoryTheory.Bicategory.MonoidalSingleObjLinear
import Canon.Lemmas.HigherFusion.FusionTwo.DeloopingSwap
import Canon.Lemmas.HigherFusion.FusionTwo.UnitSymmetry
import Canon.Lemmas.Supplements.FusionTwo.EndUnitBraided.Tannakian

/-!
# Tests for Tannakian point particles

* The identification of the two unitors does not matter.
* The point particles of the delooping of a braided category `B` are `B`: they are Tannakian
  exactly when `B` is, as for the representations of a finite group and not for super vector
  spaces.
* Tannakian point particles braid symmetrically: the semion is not one.
-/

namespace HigherFusion.PointParticlesSanity

universe w w' v u

open CategoryTheory MonoidalCategory DeloopingPoints

section General

variable {k : Type w} [Field k] {M : Type u} [Bicategory.{w', v} M]
  [∀ a b : M, Preadditive (a ⟶ b)] [∀ a b : M, Linear k (a ⟶ b)]
  {MB : Bicategory.MonoidalBicategory M}

/-- Every identification of the two unitors tells in the same way whether the point particles are
Tannakian, by the interchange that it gives, in either direction. -/
theorem iff_isTannakian
    (θ : MB.tensorUnit.lApp MB.tensorUnit.unit ≅ MB.tensorUnit.rApp MB.tensorUnit.unit)
    {c : BraidedCategory (EndMonoidal MB.tensorUnit.unit)}
    (hc : ∀ f g, c.braiding f g = MB.tensorUnit.endSwap θ f g) :
    HasTannakianPointParticles k MB ↔
      @IsTannakian k _ (EndMonoidal MB.tensorUnit.unit) _
        (inferInstanceAs (Preadditive (MB.tensorUnit.unit ⟶ MB.tensorUnit.unit)))
        (inferInstanceAs (Linear k (MB.tensorUnit.unit ⟶ MB.tensorUnit.unit))) _ c := by
  obtain rfl : c = UnitBraiding.endSwapBraided MB.tensorUnit θ := by
    cases c
    obtain rfl := funext fun f => funext fun g => hc f g
    rfl
  exact AdditionalLemmas.EndUnit.hasTannakianPointParticles_iff θ

/-- Exchanging two Tannakian point particles twice does nothing. -/
theorem endSwap_symm (h : HasTannakianPointParticles k MB)
    (θ : MB.tensorUnit.lApp MB.tensorUnit.unit ≅ MB.tensorUnit.rApp MB.tensorUnit.unit)
    (f g : EndMonoidal MB.tensorUnit.unit) :
    (MB.tensorUnit.endSwap θ f g).hom ≫ (MB.tensorUnit.endSwap θ g f).hom = 𝟙 _ :=
  @IsTannakian.braiding_hom_comp_braiding_hom k _ (EndMonoidal MB.tensorUnit.unit) _
    (inferInstanceAs (Preadditive (MB.tensorUnit.unit ⟶ MB.tensorUnit.unit)))
    (inferInstanceAs (Linear k (MB.tensorUnit.unit ⟶ MB.tensorUnit.unit))) _
    (UnitBraiding.endSwapBraided MB.tensorUnit θ) ((iff_isTannakian θ fun _ _ => rfl).1 h) f g

omit [∀ a b : M, Preadditive (a ⟶ b)] in
/-- In a braided monoidal bicategory the interchange of point particles is symmetric, so the
condition asks nothing about which of its two directions is taken. -/
theorem endSwap_symm_of_braiding (β : Bicategory.Braiding MB.toTensorAssociator)
    (θ : MB.tensorUnit.lApp MB.tensorUnit.unit ≅ MB.tensorUnit.rApp MB.tensorUnit.unit)
    (f g : EndMonoidal MB.tensorUnit.unit) :
    (MB.tensorUnit.endSwap θ f g).hom ≫ (MB.tensorUnit.endSwap θ g f).hom = 𝟙 _ :=
  UnitBraiding.endSwap_endSwap MB.tensorUnit β θ f g

end General

section Delooping

attribute [local instance] MonoidalSingleObj.preadditiveHom MonoidalSingleObj.linearHom

variable {k : Type w} [Field k] {B : Type u} [Category.{v} B] [Preadditive B] [Linear k B]
  [MonoidalCategory B] [BraidedCategory B]

omit [BraidedCategory B] in
/-- Whether a category is Tannakian depends only on the isomorphisms of its braiding. -/
theorem isTannakian_of_braiding_eq {c d : BraidedCategory B}
    (h : @IsTannakian k _ B _ _ _ _ c)
    (e : ∀ x y, c.braiding x y = d.braiding x y) : @IsTannakian k _ B _ _ _ _ d := by
  obtain rfl : c = d := by
    cases c
    obtain rfl := funext fun x => funext fun y => e x y
    rfl
  exact h

/-- A Tannakian category is Tannakian with the reversed braiding. -/
theorem isTannakian_reverse (h : IsTannakian k B) :
    @IsTannakian k _ B _ _ _ _ (reverseBraiding B) :=
  isTannakian_of_braiding_eq h fun x y => Iso.ext
    (show (β_ x y).hom = (β_ y x).inv from
      (cancel_mono (β_ y x).hom).1
        ((h.braiding_hom_comp_braiding_hom x y).trans (β_ y x).inv_hom_id.symm))

/-- The interchange category of the delooping. -/
noncomputable local instance swapBraided :
    BraidedCategory (Pts B) :=
  UnitBraiding.endSwapBraided (interchangeDelooping B).tensorUnit deloopTheta

/-- The interchange is the braiding of `B`. -/
noncomputable local instance toBaseBraided : (toBase (B := B)).Braided where
  braided f g := (Category.id_comp _).trans
    ((endSwap_deloop deloopTheta f g).trans (Category.comp_id _).symm)

/-- The braiding of `B` is the interchange. -/
noncomputable local instance ofBaseBraided : (ofBase (B := B)).Braided where
  braided f g := (Category.id_comp _).trans
    ((endSwap_deloop deloopTheta f g).symm.trans (Category.comp_id _).symm)

/-- The point particles of the delooping whose interchange is the braiding of `B` are Tannakian
exactly when `B` is. -/
theorem interchangeDelooping_iff :
    HasTannakianPointParticles k (interchangeDelooping B) ↔ IsTannakian k B := by
  have h := iff_isTannakian (k := k) (MB := interchangeDelooping B) deloopTheta
    (UnitBraiding.endSwapBraided_braiding (interchangeDelooping B).tensorUnit deloopTheta)
  refine h.trans ?_
  change IsTannakian k (Pts B) ↔ IsTannakian k B
  refine ⟨fun h => ?_, fun h => ?_⟩
  · have : (baseEquiv (B := B)).symm.functor.Braided := ofBaseBraided
    have : (baseEquiv (B := B)).symm.functor.Linear k := { map_smul := fun _ _ => rfl }
    exact IsTannakian.of_braidedEquivalence h (baseEquiv (B := B)).symm
  · have : (baseEquiv (B := B)).functor.Braided := toBaseBraided
    have : (baseEquiv (B := B)).functor.Linear k := { map_smul := fun _ _ => rfl }
    exact IsTannakian.of_braidedEquivalence h (baseEquiv (B := B))

/-- The point particles of the delooping of `B` are `B`, with its braiding. -/
theorem delooping_iff :
    HasTannakianPointParticles k (braidedDelooping B) ↔ IsTannakian k B :=
  (@interchangeDelooping_iff k _ B _ _ _ _ (reverseBraiding B)).trans
    ⟨fun h => isTannakian_of_braiding_eq
      (@isTannakian_reverse k _ B _ _ _ _ (reverseBraiding B) h) fun _ _ => Iso.ext rfl,
      fun h => isTannakian_reverse h⟩

/-- If exchanging two objects of `B` twice is not the identity, the point particles of the delooping
of `B` are not Tannakian. -/
theorem not_delooping_of_braiding_ne {x y : B} (hxy : (β_ x y).hom ≫ (β_ y x).hom ≠ 𝟙 (x ⊗ y)) :
    ¬ HasTannakianPointParticles k (braidedDelooping B) :=
  fun h => hxy ((delooping_iff.1 h).braiding_hom_comp_braiding_hom x y)

end Delooping

/-- A delooping of the representations of a finite group has Tannakian point particles. -/
theorem fdRep_delooping (k : Type) [Field k] (G : Type) [Group G] [Finite G] :
    letI := MonoidalSingleObj.preadditiveHom (FDRep k G)
    letI := MonoidalSingleObj.linearHom k (FDRep k G)
    HasTannakianPointParticles k (braidedDelooping (FDRep k G)) :=
  delooping_iff.2 (isTannakian_fdRep G)

/-- A delooping of super vector spaces has not: the odd line is a fermion. -/
theorem not_super_delooping [Fact ((-1 : ℤˣ) ∈ Subgroup.center ℤˣ)]
    [Fact ((-1 : ℤˣ) ^ 2 = 1)] :
    letI := MonoidalSingleObj.preadditiveHom (FDRep.Super ℚ ℤˣ (-1))
    letI := MonoidalSingleObj.linearHom ℚ (FDRep.Super ℚ ℤˣ (-1))
    ¬ HasTannakianPointParticles ℚ (braidedDelooping (FDRep.Super ℚ ℤˣ (-1))) :=
  fun h => TannakianSanity.not_isTannakian_super (delooping_iff.1 h)

open TensorCat TensorCat.AbelianCocycleCategory in
/-- A delooping of the semion category has not: the semion braids with itself by `i`. -/
theorem not_semion_delooping :
    letI := MonoidalSingleObj.preadditiveHom (AbelianCocycleCategory ℂ VecG.semion)
    letI := MonoidalSingleObj.linearHom ℂ (AbelianCocycleCategory ℂ VecG.semion)
    ¬ HasTannakianPointParticles ℂ
        (braidedDelooping (AbelianCocycleCategory ℂ VecG.semion)) := by
  refine @not_delooping_of_braiding_ne ℂ _ (AbelianCocycleCategory ℂ VecG.semion) _ _
    (instLinear VecG.semion) _ _ (delta VecG.semion VecG.genTwo) (delta VecG.semion VecG.genTwo)
    fun hs => ?_
  rw [BraidedDeloopingSanity.braiding_gen, Linear.smul_comp, Linear.comp_smul,
    Category.comp_id, smul_smul] at hs
  have hg := VecG.isGroupOfSimples_single ℂ
    (groupCohomology.mulAbelianCocycles₃.toCocycle VecG.semion)
  have : Simple (delta VecG.semion VecG.genTwo ⊗ delta VecG.semion VecG.genTwo) :=
    hg.simple_tensor (hg.simple VecG.genTwo) (hg.simple VecG.genTwo)
  have h1 := smul_id_injective_of_simple _ (hs.trans (one_smul ℂ _).symm)
  norm_num [Complex.I_mul_I] at h1

end HigherFusion.PointParticlesSanity
