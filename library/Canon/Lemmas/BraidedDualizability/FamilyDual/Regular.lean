/-
The regular central functor of families of vector spaces, computed at an index.
-/
import Canon.Lemmas.BraidedDualizability.FamilyDual.Braided
import Canon.Lemmas.PrTensor.RegularFunctorLaws
import Canon.PrTensor.RegularAlgebra

/-!
# The regular central functor of families

* `FamilyDual.regular_μ_f`, `FamilyDual.regular_ε_f`, `FamilyDual.regular_β`: the tensorator,
  unit map and half-braidings of the regular central functor of families, at an index.
-/

namespace BraidedDualizability.FamilyDual

open CategoryTheory MonoidalCategory PrTensor PrTensorLemmas
open Functor.LaxMonoidal Functor.OplaxMonoidal

universe u

attribute [local instance] famPreadditive famLinear

section Symmetric

variable {C : Type*} [Category C] [MonoidalCategory C] [SymmetricCategory C]

/-- The inverse of a symmetry is the symmetry. -/
theorem braiding_inv (x y : C) : (β_ y x).inv = (β_ x y).hom :=
  (cancel_mono (β_ y x).hom).1 ((β_ y x).inv_hom_id.trans (SymmetricCategory.symmetry x y).symm)

/-- The exchange of middle factors for the reversed symmetry is the exchange. -/
theorem tensorμ_reverse (p q r s : C) :
    @tensorμ C _ _ (reverseBraiding C) p q r s = tensorμ p q r s := by
  change (α_ p q (r ⊗ s)).hom ≫ p ◁ (α_ q r s).inv ≫ p ◁ (β_ r q).inv ▷ s ≫
    p ◁ (α_ r q s).hom ≫ (α_ p r (q ⊗ s)).inv = _
  rw [braiding_inv]
  rfl

end Symmetric

variable {k : Type u} [Field k] {S : Type u}

/-- The tensorator of the regular central functor of families, at an index. -/
theorem regular_μ_f (p q : Fam k S × Fam k S) (s : S) :
    (@μ _ _ _ _ _ _ (regularFunctor (Fam k S))
      (regularFunctorMonoidal (Fam k S)).toLaxMonoidal p q).f s =
      tensorμ (p.1 s) (p.2 s) (q.1 s) (q.2 s) :=
  (congrFun (regularFunctor_μ_f (Fam k S) p q) s).trans
    (congrFun (tensorμ_reverse (C := Fam k S) p.1 p.2 q.1 q.2) s)

/-- The unit map of the regular central functor of families, at an index. -/
theorem regular_ε_f (s : S) :
    (@ε _ _ _ _ _ _ (regularFunctor (Fam k S))
      (regularFunctorMonoidal (Fam k S)).toLaxMonoidal).f s = (λ_ (𝟙_ (ModuleCat.{u} k))).inv :=
  congrFun (regularFunctor_ε_f (Fam k S)) s

/-- The half-braiding of the regular central functor of families, at an index. -/
theorem regular_β (p : Fam k S × Fam k S) (c : Fam k S) (s : S) :
    (((CentralAlg.regular (famBr k S)).functor.obj p).2.β c).hom s =
      (β_ (p.1 s ⊗ p.2 s) (c s)).hom := by
  refine (congrFun (regularFunctor_obj_β_hom (Fam k S) p.1 p.2 c) s).trans ?_
  change (α_ _ _ _).hom ≫ p.1 s ◁ (β_ (c s) (p.2 s)).inv ≫ (α_ _ _ _).inv ≫
    (β_ (p.1 s) (c s)).hom ▷ p.2 s ≫ (α_ _ _ _).hom = _
  rw [braiding_inv, BraidedCategory.braiding_tensor_left_hom]

end BraidedDualizability.FamilyDual
