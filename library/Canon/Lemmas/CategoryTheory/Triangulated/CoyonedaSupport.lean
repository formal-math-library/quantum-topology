import Canon.Lemmas.CategoryTheory.Triangulated.CoherentCompletion
import Canon.Lemmas.CategoryTheory.Triangulated.CompactThick
import Mathlib.CategoryTheory.Triangulated.Yoneda

/-!
# Elements on coproducts are finitely supported

If maps out of `E` into coproducts factor through finitely many summands, the elements of
`Hom(E, -)` on a coproduct, also after a coproduct preserving functor, are the sums of their
projections to finitely many summands. With `E` the unit and the functor an evaluation of
quasi-coherent sheaves, this says that homology commutes with coproducts.

## Main results

* `CategoryTheory.Triangulated.exists_eq_sum_coyoneda`;
* `CategoryTheory.Triangulated.exists_eq_sum_coyoneda_comp`;
* `CategoryTheory.Triangulated.coyoneda_comp_map_eq_zero`: finitely many elements test maps.
-/

universe w v v' u u'

namespace CategoryTheory.Triangulated

open Limits Opposite

variable {D : Type u} [Category.{v} D] [Preadditive D] [HasCoproducts.{w} D] {E : D}
  (hE : CompactThick.factorsFiniteSums.{w} D E)

include hE in
/-- Elements of the functor corepresented by a compact object are finitely supported. -/
theorem exists_eq_sum_coyoneda {J : Type w} (Y : J → D)
    (x : (preadditiveCoyoneda.obj (op E)).obj (∐ Y)) :
    ∃ s : Finset J, x = ∑ j ∈ s,
      (preadditiveCoyoneda.obj (op E)).map (CompactLocalizing.proj Y j ≫ Sigma.ι Y j) x := by
  revert x
  change ∀ x : E ⟶ ∐ Y, ∃ s : Finset J, x = ∑ j ∈ s, x ≫ CompactLocalizing.proj Y j ≫ Sigma.ι Y j
  intro x
  obtain ⟨s, hs⟩ := hE Y x
  refine ⟨s, hs.symm.trans ?_⟩
  rw [CompactThick.sigmaRestrict, Preadditive.comp_sum]
  exact Finset.sum_congr rfl fun j _ => rfl

variable {B : Type u'} [Category.{v'} B] [Preadditive B] [HasCoproducts.{w} B]
  (P : B ⥤ D) [P.Additive] [∀ J : Type w, PreservesColimitsOfShape (Discrete J) P]

include hE in
/-- The same after a functor preserving coproducts. -/
theorem exists_eq_sum_coyoneda_comp {J : Type w} (Y : J → B)
    (x : (P ⋙ preadditiveCoyoneda.obj (op E)).obj (∐ Y)) :
    ∃ s : Finset J, x = ∑ j ∈ s, (P ⋙ preadditiveCoyoneda.obj (op E)).map
      (CompactLocalizing.proj Y j ≫ Sigma.ι Y j) x :=
  exists_eq_sum_map_of_preserves P (preadditiveCoyoneda.obj (op E))
    (fun Z => exists_eq_sum_coyoneda hE Z) Y x

omit [HasCoproducts.{w} D] [Preadditive B] [HasCoproducts.{w} B] [P.Additive]
  [∀ J : Type w, PreservesColimitsOfShape (Discrete J) P] in
/-- If some maps out of `E` test the others on maps out of the value at `X`, their elements test
whether the functor corepresented by `E` kills a map out of `X`. -/
theorem coyoneda_comp_map_eq_zero {X : B} {G : Finset (E ⟶ P.obj X)}
    (hG : ∀ (Y : D) (f : P.obj X ⟶ Y), (∀ g ∈ G, g ≫ f = 0) →
      ∀ g : E ⟶ P.obj X, g ≫ f = 0) {Y : B} (f : X ⟶ Y)
    (hf : ∀ g ∈ G, (P ⋙ preadditiveCoyoneda.obj (op E)).map f g = 0) :
    (P ⋙ preadditiveCoyoneda.obj (op E)).map f = 0 :=
  AddCommGrpCat.hom_ext (AddMonoidHom.ext (hG (P.obj Y) (P.map f) hf))

end CategoryTheory.Triangulated
