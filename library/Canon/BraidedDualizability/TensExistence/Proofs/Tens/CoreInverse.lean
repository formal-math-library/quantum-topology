/-
A bimodule category with generators on both sides is invertible.
-/
import Canon.BraidedDualizability.TensExistence.Proofs.Tens.CoreRestrict
import Canon.BraidedDualizability.TensExistence.Proofs.Tens.CoreTwist
import Canon.BraidedDualizability.TensExistence.Proofs.Tens.RestrictIso
import Mathlib.CategoryTheory.Monoidal.NaturalTransformation

/-!
# Invertibility from two-sided generators

* `BraidedDualizability.TensBridge.nonempty_equivalence_restrictLeft_comp`: restriction along
  `F` and then along `G` is trivial when `F ⋙ G` is monoidally the identity.
* `BraidedDualizability.TensBridge.exists_inverse_of_generators`: a bimodule category in which
  one object generates both module categories freely is invertible for composition.
-/

namespace BraidedDualizability.TensBridge

open CategoryTheory MonoidalCategory PrTensor TensorCat

open scoped MonoidalLeftAction MonoidalRightAction

universe u

variable {k : Type u} [Field k] {C D : TensCat k}

/-- If `F ⋙ G` is monoidally isomorphic to the identity, restricting along both functors gives
back the bimodule category. -/
theorem nonempty_equivalence_restrictLeft_comp {E : TensCat k} (M : BimodCatB C E)
    (F : C.carrier ⥤ D.carrier) [F.Monoidal] (hF : IsCocontinuousLinear k F)
    (G : D.carrier ⥤ C.carrier) [G.Monoidal] (hG : IsCocontinuousLinear k G)
    (i : F ⋙ G ≅ 𝟭 C.carrier) [NatTrans.IsMonoidal i.hom] :
    Nonempty (Bicategory.Equivalence (restrictLeft F hF (restrictLeft G hG M)) M) := by
  obtain ⟨e₁⟩ := nonempty_equivalence_restrictLeft_restrictLeft (M := M) (F := G) (G := F)
    (hF := hG) (hG := hF) (hGF := hF.comp k hG)
  obtain ⟨e₂⟩ := nonempty_equivalence_restrictLeft (hF := hF.comp k hG)
    (hF' := isCocontinuousLinear_id k) i ⟨Bicategory.Equivalence.id M⟩
  obtain ⟨e₃⟩ := nonempty_equivalence_restrictLeft_id (M := M) (h := isCocontinuousLinear_id k)
  let T := e₁.inv ≫ e₂.hom ≫ e₃.hom
  have := PrTensorLemmas.isEquivalence_bimodCatB_inv e₁
  have := PrTensorLemmas.isEquivalence_bimodCatB e₂
  have := PrTensorLemmas.isEquivalence_bimodCatB e₃
  have : T.toBimoduleFunctor.toFunctor.IsEquivalence :=
    inferInstanceAs (e₁.inv.toBimoduleFunctor.toFunctor ⋙
      e₂.hom.toBimoduleFunctor.toFunctor ⋙ e₃.hom.toBimoduleFunctor.toFunctor).IsEquivalence
  exact nonempty_equivalence_of_isEquivalence T

/-- The bimodule category of a monoidal equivalence is invertible for composition. -/
theorem exists_inverse_of_equivalence (e : C.carrier ≌ D.carrier) [e.functor.Monoidal]
    (hφ : IsCocontinuousLinear k e.functor) :
    ∃ (N : BimodCatB D C) (Q : BimodCatB C C) (Q' : BimodCatB D D),
      Nonempty (BimodCatB.Composite (restrictLeft e.functor hφ (BimodCatB.regular D)) N Q) ∧
      Nonempty (BimodCatB.Composite N (restrictLeft e.functor hφ (BimodCatB.regular D)) Q') ∧
      Nonempty (Bicategory.Equivalence Q (BimodCatB.regular C)) ∧
      Nonempty (Bicategory.Equivalence Q' (BimodCatB.regular D)) := by
  let := e.inverseMonoidal
  have := hφ.1
  have := hφ.2.1
  have hψ : IsCocontinuousLinear k e.inverse :=
    ⟨inferInstanceAs e.inverse.Additive, inferInstanceAs (e.inverse.Linear k), inferInstance⟩
  have : e.IsMonoidal := ⟨rfl, fun _ _ => rfl⟩
  have : NatTrans.IsMonoidal e.unitIso.hom :=
    inferInstanceAs (NatTrans.IsMonoidal e.toAdjunction.unit)
  have : NatTrans.IsMonoidal e.counitIso.hom :=
    inferInstanceAs (NatTrans.IsMonoidal e.toAdjunction.counit)
  have : NatTrans.IsMonoidal e.unitIso.symm.hom :=
    inferInstanceAs (NatTrans.IsMonoidal e.unitIso.inv)
  exact ⟨restrictLeft e.inverse hψ (BimodCatB.regular C), _, _,
    nonempty_composite_restrictLeft_regular _, nonempty_composite_restrictLeft_regular _,
    nonempty_equivalence_restrictLeft_comp _ _ _ _ _ e.unitIso.symm,
    nonempty_equivalence_restrictLeft_comp _ _ _ _ _ e.counitIso⟩

/-- A bimodule category from `C` to `D` with an object whose right multiples and whose left
multiples both exhaust it freely has, up to equivalence, an inverse from `D` to `C`. -/
theorem exists_inverse_of_generators (M : BimodCatB C D) (g : M.carrier)
    [((MonoidalRightAction.curriedAction D.carrier M.carrier).flip.obj g).IsEquivalence]
    [((MonoidalLeftAction.curriedAction C.carrier M.carrier).flip.obj g).IsEquivalence] :
    ∃ (M' : BimodCatB C D) (N : BimodCatB D C) (Q : BimodCatB C C) (Q' : BimodCatB D D),
      Nonempty (Bicategory.Equivalence M' M) ∧
      Nonempty (BimodCatB.Composite M' N Q) ∧ Nonempty (BimodCatB.Composite N M' Q') ∧
      Nonempty (Bicategory.Equivalence Q (BimodCatB.regular C)) ∧
      Nonempty (Bicategory.Equivalence Q' (BimodCatB.regular D)) := by
  obtain ⟨φ, _, hφ, hM, ⟨i⟩⟩ := exists_equivalence_restrictLeft_regular (M := M) (g := g)
  have := Functor.isEquivalence_of_iso i.symm
  have : φ.IsEquivalence := Functor.isEquivalence_of_comp_right φ
    ((MonoidalRightAction.curriedAction D.carrier M.carrier).flip.obj g)
  obtain ⟨N, Q, Q', h⟩ := @exists_inverse_of_equivalence _ _ C D φ.asEquivalence ‹φ.Monoidal› hφ
  exact ⟨_, N, Q, Q', hM, h⟩

end BraidedDualizability.TensBridge
