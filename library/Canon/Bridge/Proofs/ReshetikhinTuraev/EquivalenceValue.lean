/-
Simple objects and dimensions of modular categories along braided equivalences.
-/
import Canon.Lemmas.BraidRep.SimpleMap
import Canon.Other.Proofs.Lemmas.Category.Modular.MapTwist

/-!
# Dimensions along equivalences

A braided linear equivalence of modular categories with positive dimensions matches the classes
of simple objects and keeps the dimension.

## Main results

* `Canon.exists_simpleClassEquiv_of_isEquivalence`: the classes of simple objects.
* `Canon.sphericalDim_eq_of_equivalence`: the dimensions agree.
-/

noncomputable section

open CategoryTheory MonoidalCategory Limits

universe v₁ v₂ u₁ u₂

namespace Canon

/-- An equivalence matches the classes of simple objects, with isomorphic representatives. -/
theorem exists_simpleClassEquiv_of_isEquivalence {C : Type u₁} [Category.{v₁} C] [Preadditive C]
    {D : Type u₂} [Category.{v₂} D] [Preadditive D] (F : C ⥤ D) [F.IsEquivalence]
    [F.PreservesZeroMorphisms] :
    ∃ σ : SimpleClass C ≃ SimpleClass D, ∀ s, Nonempty (F.obj s.rep ≅ (σ s).rep) := by
  have hs : ∀ s : SimpleClass C, Simple (F.obj s.rep) := fun s =>
    (BraidRep.simple_map_iff F s.rep).2 inferInstance
  let φ : SimpleClass C → SimpleClass D := fun s => @SimpleClass.mk _ _ _ (F.obj s.rep) (hs s)
  have hφ : ∀ s, Nonempty (F.obj s.rep ≅ (φ s).rep) := fun s =>
    (Quotient.mk_out (s := simpleObjectSetoid D) ⟨F.obj s.rep, hs s⟩).map Iso.symm
  refine ⟨Equiv.ofBijective φ ⟨fun s t h => ?_, fun b => ?_⟩, hφ⟩
  · obtain ⟨i⟩ := hφ s
    obtain ⟨j⟩ := hφ t
    rw [← Quotient.out_eq (s := simpleObjectSetoid C) s,
      ← Quotient.out_eq (s := simpleObjectSetoid C) t]
    exact Quotient.sound (s := simpleObjectSetoid C)
      ⟨F.preimageIso (i ≪≫ eqToIso (congrArg SimpleClass.rep h) ≪≫ j.symm)⟩
  · have hb : Simple (F.objPreimage b.rep) := (BraidRep.simple_map_iff F _).1
      (Simple.of_iso (F.objObjPreimageIso b.rep))
    refine ⟨@SimpleClass.mk _ _ _ (F.objPreimage b.rep) hb, ?_⟩
    obtain ⟨i⟩ := Quotient.mk_out (s := simpleObjectSetoid C) ⟨F.objPreimage b.rep, hb⟩
    conv_rhs => rw [← Quotient.out_eq (s := simpleObjectSetoid D) b]
    exact Quotient.sound (s := simpleObjectSetoid D)
      ⟨F.mapIso i ≪≫ F.objObjPreimageIso b.rep⟩

variable {U : Type u₁} [Category.{v₁} U] [Abelian U] [Linear ℂ U] [MonoidalCategory U]
  [MonoidalPreadditive U] [MonoidalLinear ℂ U] [RigidCategory U] [BraidedCategory U]
  [RibbonCategory U] [IsModularCategory ℂ U] [Fintype (SimpleClass U)]
  {Q : Type u₂} [Category.{v₂} Q] [Abelian Q] [Linear ℂ Q] [MonoidalCategory Q]
  [MonoidalPreadditive Q] [MonoidalLinear ℂ Q] [RigidCategory Q] [BraidedCategory Q]
  [RibbonCategory Q] [IsModularCategory ℂ Q] [Fintype (SimpleClass Q)]
  (F : U ⥤ Q) [F.Braided] [F.IsEquivalence] [F.Additive]

include F in
/-- The dimension of a braided linear equivalent category with positive dimensions is the same. -/
theorem sphericalDim_eq_of_equivalence (hpU : HasPositiveDimensions U)
    (hpQ : HasPositiveDimensions Q) : sphericalDim ℂ Q = sphericalDim ℂ U := by
  obtain ⟨σ, hσ⟩ := exists_simpleClassEquiv_of_isEquivalence F
  rw [sphericalDim, sphericalDim]
  refine (Finset.sum_bijective σ σ.bijective (by simp) fun s _ => ?_).symm
  rw [← qdim_congr (k := ℂ) (hσ s).some, qdim_map F hpU hpQ s]

end Canon

end
