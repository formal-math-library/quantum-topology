/-
The objects whose free bimodule lies in a thick monoidal class of bimodules.
-/
import Canon.Lemmas.Bimod.FPdimCat
import Canon.Lemmas.Bimod.FreeRetract
import Canon.Lemmas.Bimod.FreeUnitTensor
import Canon.Lemmas.Bimod.Frobenius
import Canon.Lemmas.TensorCat.SimpleUnit
import Canon.Lemmas.TensorCat.TensorFactorScalar
import Canon.Lemmas.TensorCat.ThickMonoidal

/-!
# The objects whose free bimodule lies in a class of bimodules

Let `𝔅` be a special Frobenius algebra of a fusion category `𝔇` whose bimodules form a fusion
category, and `P` a thick monoidal class of `𝔅`-`𝔅`-bimodules that contains the free bimodule
`𝔅 ⊗ 𝔅` on the unit object.

* `TensorCat.BimodCatB.freeClass`: the objects `Y` of `𝔇` whose free bimodule `𝔅 ⊗ Y ⊗ 𝔅` lies
  in `P`.
* `TensorCat.BimodCatB.isThickMonoidal_freeClass`: they form a thick monoidal class.
* `TensorCat.BimodCatB.freeClass_X`: the algebra `𝔅` is one of them.
* `TensorCat.BimodCatB.prop_iff_freeClass_X`: a bimodule lies in `P` exactly when its underlying
  object is one of them.
-/

universe w v u

open CategoryTheory CategoryTheory.Limits MonoidalCategory MonObj

namespace TensorCat

variable (k : Type w) [Field k] {𝔇 : Type u} [Category.{v} 𝔇] [Preadditive 𝔇] [Linear k 𝔇]
  [MonoidalCategory 𝔇] [IsFusion k 𝔇] [MonoidalPreadditive 𝔇] [MonoidalLinear k 𝔇]
  [HasCoequalizers 𝔇] [∀ X : 𝔇, PreservesColimitsOfSize.{0, 0} (tensorLeft X)]
  [∀ X : 𝔇, PreservesColimitsOfSize.{0, 0} (tensorRight X)]

omit k [Field k] [Preadditive 𝔇] [Linear k 𝔇] [IsFusion k 𝔇] [MonoidalPreadditive 𝔇]
  [MonoidalLinear k 𝔇] in
/-- The objects of `𝔇` whose free bimodule lies in a class `P` of bimodules. -/
def BimodCatB.freeClass (𝔅 : Mon 𝔇) (P : ObjectProperty (BimodCatB 𝔅)) : ObjectProperty 𝔇 :=
  fun Y => P (Bimod.free 𝔅 𝔅 Y)

/-- The unit of an algebra of a fusion category whose bimodules form a fusion category has a
retraction: it is not zero, since the unit bimodule is not zero, and the unit object is
simple. -/
theorem BimodCatB.exists_unit_retraction (𝔅 : Mon 𝔇) (hfus : IsFusion k (BimodCatB 𝔅)) :
    ∃ r : 𝔅.X ⟶ 𝟙_ 𝔇, η[𝔅.X] ≫ r = 𝟙 (𝟙_ 𝔇) := by
  have : HasKernels 𝔇 := IsLocallyFinite.hasKernels k 𝔇
  have : Simple (𝟙_ 𝔇) := IsFusion.simple_unit k 𝔇
  have hη : η[𝔅.X] ≠ 0 := by
    intro h0
    have hid : 𝟙 𝔅.X = 0 := by
      have h1 : η[𝔅.X] ▷ 𝔅.X ≫ μ[𝔅.X] = (λ_ 𝔅.X).hom := MonObj.one_mul 𝔅.X
      rw [h0, MonoidalPreadditive.zero_whiskerRight, zero_comp] at h1
      rw [← Iso.inv_hom_id (λ_ 𝔅.X), ← h1, comp_zero]
    have hz : IsZero (𝟙_ (BimodCatB 𝔅)) :=
      Bimod.isZero_of_isZero_X (A := 𝔅) (B := 𝔅) (𝟙_ (BimodCatB 𝔅))
        ((IsZero.iff_id_eq_zero _).2 hid)
    have : Simple (𝟙_ (BimodCatB 𝔅)) := IsFusion.simple_unit k (BimodCatB 𝔅)
    exact Simple.not_isZero (𝟙_ (BimodCatB 𝔅)) hz
  exact IsSemisimpleObject.exists_retraction (exists_bicone_simple k 𝔅.X) hη

/-- For a fusion subcategory `P` of the bimodules over an algebra `𝔅` of a fusion category
`𝔇`, the bimodules forming a fusion category, that contains the free bimodule on the unit
object, the objects whose free bimodule lies in `P` form a fusion subcategory: the free bimodule
on `Y ⊗ Y'` is a retract of the free bimodule on `Y ⊗ 𝔅 ⊗ Y'`, the tensor product of the free
bimodules on `Y` and on `Y'`. -/
theorem BimodCatB.isThickMonoidal_freeClass (𝔅 : Mon 𝔇) (_hfrob : IsSpecialFrobenius 𝔅.X)
    (hfus : IsFusion k (BimodCatB 𝔅)) (P : ObjectProperty (BimodCatB 𝔅)) [IsThickMonoidal P]
    (hF : P (Bimod.free 𝔅 𝔅 (𝟙_ 𝔇))) : IsThickMonoidal (BimodCatB.freeClass 𝔅 P) := by
  let F : 𝔇 ⥤ BimodCatB 𝔅 := Bimod.freeFunctor 𝔅 𝔅
  have hadd : F.Additive := Bimod.freeFunctor_additive 𝔅 𝔅
  obtain ⟨r, hr⟩ := BimodCatB.exists_unit_retraction k 𝔅 hfus
  exact
    { prop_unit := hF
      prop_tensor := fun Y Y' hY hY' => by
        obtain ⟨e⟩ := BimodCatB.nonempty_free_tensor_free_iso 𝔅 Y Y'
        have h1 : P (F.obj (Y ⊗ (𝔅.X ⊗ Y'))) :=
          IsThickMonoidal.prop_of_iso P e (P.prop_tensor hY hY')
        let ρ : Retract (Y ⊗ Y') (Y ⊗ (𝔅.X ⊗ Y')) :=
          { i := Y ◁ ((λ_ Y').inv ≫ η[𝔅.X] ▷ Y')
            r := Y ◁ (r ▷ Y' ≫ (λ_ Y').hom)
            retract := by
              rw [← MonoidalCategory.whiskerLeft_comp, Category.assoc,
                ← comp_whiskerRight_assoc, hr, id_whiskerRight, Category.id_comp,
                Iso.inv_hom_id, MonoidalCategory.whiskerLeft_id] }
        exact P.prop_of_retract (ρ.map F) h1
      of_retract := fun ρ h => P.prop_of_retract (ρ.map F) h
      prop_biprod := fun b hb hX hY =>
        IsThickMonoidal.prop_biprod (F.mapBinaryBicone b) (isBinaryBilimitOfTotal _ (by
          have h := congrArg F.map (IsBilimit.binary_total hb)
          rw [F.map_add, F.map_comp, F.map_comp, F.map_id] at h
          exact h)) hX hY }

omit [IsFusion k 𝔇] in
/-- The algebra `𝔅` is an object whose free bimodule lies in `P`: the free bimodule on `𝔅` is
the tensor product of two copies of the free bimodule on the unit object. -/
theorem BimodCatB.freeClass_X (𝔅 : Mon 𝔇) (_hfrob : IsSpecialFrobenius 𝔅.X)
    (_hfus : IsFusion k (BimodCatB 𝔅)) (P : ObjectProperty (BimodCatB 𝔅)) [IsThickMonoidal P]
    (hF : P (Bimod.free 𝔅 𝔅 (𝟙_ 𝔇))) : BimodCatB.freeClass 𝔅 P 𝔅.X := by
  let F : 𝔇 ⥤ BimodCatB 𝔅 := Bimod.freeFunctor 𝔅 𝔅
  obtain ⟨e⟩ := BimodCatB.nonempty_free_tensor_free_iso 𝔅 (𝟙_ 𝔇) (𝟙_ 𝔇)
  have h1 : P (F.obj (𝟙_ 𝔇 ⊗ (𝔅.X ⊗ 𝟙_ 𝔇))) :=
    IsThickMonoidal.prop_of_iso P e (P.prop_tensor hF hF)
  exact IsThickMonoidal.prop_of_iso P (F.mapIso (λ_ (𝔅.X ⊗ 𝟙_ 𝔇) ≪≫ ρ_ 𝔅.X)) h1

omit [IsFusion k 𝔇] in
/-- A bimodule lies in `P` exactly when the free bimodule on its underlying object does: the
bimodule is a retract of this free bimodule, which is the tensor product of the bimodule, on
both sides, with the free bimodule on the unit object. -/
theorem BimodCatB.prop_iff_freeClass_X (𝔅 : Mon 𝔇) (hfrob : IsSpecialFrobenius 𝔅.X)
    (_hfus : IsFusion k (BimodCatB 𝔅)) (P : ObjectProperty (BimodCatB 𝔅)) [IsThickMonoidal P]
    (hF : P (Bimod.free 𝔅 𝔅 (𝟙_ 𝔇))) (N : BimodCatB 𝔅) :
    P N ↔ BimodCatB.freeClass 𝔅 P N.X := by
  constructor
  · intro hN
    obtain ⟨e⟩ := BimodCatB.nonempty_free_unit_tensor_tensor_iso 𝔅 N
    have h1 : P (N ⊗ (show BimodCatB 𝔅 from Bimod.free 𝔅 𝔅 (𝟙_ 𝔇))) := P.prop_tensor hN hF
    have h2 : P ((show BimodCatB 𝔅 from Bimod.free 𝔅 𝔅 (𝟙_ 𝔇)) ⊗ N ⊗
        (show BimodCatB 𝔅 from Bimod.free 𝔅 𝔅 (𝟙_ 𝔇))) := P.prop_tensor hF h1
    exact IsThickMonoidal.prop_of_iso P e h2
  · intro h
    obtain ⟨i, r, hir⟩ := Bimod.exists_retract_free hfrob.isSeparableAlgebra
      hfrob.isSeparableAlgebra (show Bimod 𝔅 𝔅 from N)
    let ρ : Retract N (show BimodCatB 𝔅 from Bimod.free 𝔅 𝔅 N.X) := ⟨i, r, hir⟩
    exact P.prop_of_retract ρ h

end TensorCat

