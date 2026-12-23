/-
The idempotent completion of a delooped multifusion category is equivalent to `Mod(A)`.
-/
import Canon.CategoryTheory.Bicategory.Biequivalence
import Canon.Lemmas.Bicategory.Whitehead
import Canon.Lemmas.Bimod.TensorPseudofunctor
import Canon.Lemmas.Ostrik.MultifusionRight

/-!
# Tensoring with bimodules is an equivalence of bicategories

For a multifusion category over an algebraically closed field of characteristic zero every
finite semisimple right module category is, by Ostrik's theorem, the category of left modules
of a separable algebra, so the pseudofunctor of tensoring with bimodules is an equivalence.

* `CategoryTheory.Bicategory.SeparableMonad.exists_leftModObj_equivalence`: it is essentially
  surjective on objects.
* `CategoryTheory.Bicategory.SeparableMonad.leftModPseudofunctor_isEquivalence`: it is an
  equivalence of bicategories.
-/

universe w v u

open CategoryTheory Limits MonoidalCategory MonoidalRightAction Functor.LaxRightLinear

namespace CategoryTheory.Bicategory.SeparableMonad

variable (k : Type w) [Field k] [IsAlgClosed k] [CharZero k] {A : Type u} [Category.{v} A]
  [Preadditive A] [Linear k A] [MonoidalCategory A] [MonoidalPreadditive A] [MonoidalLinear k A]
  [TensorCat.IsMultifusion k A] [IsIdempotentComplete A] [HasCoequalizers A]
  [∀ X : A, PreservesColimitsOfSize.{0, 0} (tensorLeft X)]
  [∀ X : A, PreservesColimitsOfSize.{0, 0} (tensorRight X)]

omit [IsIdempotentComplete A] [HasCoequalizers A]
  [∀ X : A, PreservesColimitsOfSize.{0, 0} (tensorLeft X)]
  [∀ X : A, PreservesColimitsOfSize.{0, 0} (tensorRight X)] in
/-- Every finite semisimple right module category is equivalent to left modules over a separable
algebra. -/
theorem exists_leftModObj_equivalence (M : SemisimpleModuleCat.{v, max u v} k A) :
    ∃ P : SeparableMonad (MonoidalDelooping A), Nonempty (leftModObj k P ≌ M) := by
  obtain ⟨R, hR, F, hF, hadd, hlin, heq⟩ :=
    TensorCat.Ostrik.exists_isSeparableAlgebra_leftMod_equivalence k (A := A) (M := M.carrier)
  obtain ⟨P, rfl⟩ := exists_algebra_eq R hR
  let e := F.asEquivalence
  let _ : e.functor.RightLinear A := hF
  let _ := TensorCat.inverseRightLinear (A := A) e
  have hF' : e.functor.Linear k := ⟨fun f r => hlin f r⟩
  have : e.functor.Additive := hadd
  have : e.inverse.Additive := inferInstance
  have : e.inverse.Linear k := inferInstance
  let G₁ : RightModuleFunctor k A (Mod A P.algebra.X) M.carrier :=
    { functor := e.inverse
      isRightExactLinear := ⟨inferInstance, inferInstance, inferInstance⟩ }
  let G₂ : RightModuleFunctor k A M.carrier (Mod A P.algebra.X) :=
    { functor := e.functor
      isRightExactLinear := ⟨inferInstance, inferInstance, inferInstance⟩ }
  let i : SemisimpleModuleCat.compHom (L := leftModObj k P) (M := M)
      (N := leftModObj k P) G₁ G₂ ≅
      SemisimpleModuleCat.idHom (leftModObj k P) :=
    RightModuleFunctor.isoMk e.counitIso fun m a => by
      simp only [Functor.RightLinear.comp_μᵣ, Functor.comp_obj, Category.assoc]
      exact (Category.comp_id _).trans (TensorCat.counit_isRightLinear e m a)
  let j : SemisimpleModuleCat.idHom M ≅
      SemisimpleModuleCat.compHom (L := M) (M := leftModObj k P) (N := M) G₂ G₁ :=
    RightModuleFunctor.isoMk e.unitIso fun x a => by
      simp only [Functor.RightLinear.comp_μᵣ, Functor.comp_obj]
      exact (TensorCat.unit_isRightLinear e x a).trans (Category.id_comp _).symm
  exact ⟨P, ⟨Equivalence.mkOfAdjointifyCounit (a := leftModObj k P) (b := M)
    (f := G₁) (g := G₂) i.symm j.symm⟩⟩

/-- Tensoring with bimodules is an equivalence of bicategories. -/
theorem leftModPseudofunctor_isEquivalence : (leftModPseudofunctor k A).IsEquivalence :=
  Pseudofunctor.IsBiequivalence.isEquivalence _
    ⟨exists_leftModObj_equivalence k, leftModPseudofunctor_mapFunctor_isEquivalence k⟩

end CategoryTheory.Bicategory.SeparableMonad
