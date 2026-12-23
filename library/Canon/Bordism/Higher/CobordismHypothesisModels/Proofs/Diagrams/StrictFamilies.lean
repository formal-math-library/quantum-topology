import Canon.Bordism.Higher.CobordismHypothesisModels.Proofs.StrictDiagrams
import Mathlib.CategoryTheory.Functor.Currying

/-!
# Chains of strict diagrams as coherent diagrams

A functor to diagrams of simplicial sets is a coherent functor, and for one on a category with an
initial object the value there maps to the limit, naturally in restrictions.  So a chain of strict
`J`-diagrams gives a coherent diagram on `J × [m]` whose strict diagram receives the first member
of the chain by levelwise weak homotopy equivalences, naturally in the chain.

## Main definitions and results

* `CobordismGeneral.Models.extendStrict`, `CobordismGeneral.Models.extendStrict_limRestrict`.
* `CobordismGeneral.Models.strictFamilies`: chains of strict diagrams as coherent diagrams.
* `CobordismGeneral.Models.firstToRigidifyFamily`: the comparison at the first member.
-/

open CategoryTheory Opposite Simplicial Limits HigherCat
open CobordismGeneral.FirstVertex (firstObject)

universe u

open CobordismGeneral.CoherentLimits

namespace CobordismGeneral.Models

variable {I : Type} [Category.{0} I] {P Q : Type} [Category.{0} P] [Category.{0} Q]

/-- The value at the initial object of a strict diagram, mapped to its limit. -/
def extendStrict (F : P ⥤ I ⥤ SSet.{u}) {o : P} (hI : IsInitial o) :
    F.obj o ⟶ (CoherentFunctor.ofFunctor F).lim :=
  (CoherentFunctor.ofFunctor F).extend hI

/-- Restricting the family of an element is the family of its image at the new initial object. -/
theorem extendStrict_limRestrict (F : P ⥤ I ⥤ SSet.{u}) (g : Q ⥤ P) {o : P} {o' : Q}
    (hI : IsInitial o) (hI' : IsInitial o') :
    extendStrict F hI ≫ (CoherentFunctor.ofFunctor F).limRestrict g =
      F.map (hI.to (g.obj o')) ≫ extendStrict (g ⋙ F) hI' := by
  ext d q a
  refine Subtype.ext (funext fun m => funext fun u => SSet.hom_ext fun l => ?_)
  ext ⟨x, t⟩
  let k : Q := u.obj (Fin.last m)
  change ((F.map (_ : o ⟶ g.obj k)).app d).app l ((SSet.yonedaEquiv.symm a).app l t) =
    ((F.map (g.map (_ : o' ⟶ k))).app d).app l
      ((SSet.yonedaEquiv.symm (((F.map (hI.to (g.obj o'))).app d).app q a)).app l t)
  erw [← SSet.yonedaEquiv_symm_comp]
  exact congrArg (fun τ : F.obj o ⟶ F.obj (g.obj k) =>
      (τ.app d).app l ((SSet.yonedaEquiv.symm a).app l t))
    ((congrArg F.map (hI.hom_ext _ (hI.to (g.obj o') ≫ g.map _))).trans (F.map_comp _ _))

/-- The family at the initial object is a levelwise weak homotopy equivalence. -/
theorem isWeakEquivalence_extendStrict (F : P ⥤ I ⥤ SSet.{u}) {o : P} (hI : IsInitial o) (d : I) :
    IsWeakEquivalence ((extendStrict F hI).app d) := by
  refine ((CoherentFunctor.ofFunctor F).isWeakEquivalence_evalInitial hI d).of_comp_right ?_
  exact (congrArg IsWeakEquivalence
    (congrArg (fun τ => NatTrans.app τ d)
      ((CoherentFunctor.ofFunctor F).extend_evalInitial hI))).mpr
      (isWeakEquivalence_of_isIso (𝟙 _))

variable {A : Type (u + 1)} [Category.{u} A] (V : A ⥤ I ⥤ SSet.{u}) (J : Type) [Category.{0} J]

/-- A chain of diagrams as one diagram on the product with the chain. -/
def chainDiagram {m : ℕ} (c : ComposableArrows (J ⥤ A) m) : J × Fin (m + 1) ⥤ A :=
  CategoryTheory.Prod.swap J (Fin (m + 1)) ⋙ Functor.uncurry.obj c

/-- The map from chains of strict diagrams to coherent diagrams. -/
def strictFamilies : nerve (J ⥤ A) ⟶ coherentDiagrams J I where
  app _ := ↾fun c => CoherentFunctor.ofFunctor (chainDiagram J c ⋙ V)
  naturality _ _ _ := rfl

/-- From the first member of a chain of strict diagrams to the strict diagram of the chain. -/
def firstToRigidifyFamily :
    firstObject (J ⥤ A) ⋙ (Functor.whiskeringRight J A (I ⥤ SSet.{u})).obj V ⟶
      CategoryOfElements.map (strictFamilies V J) ⋙ rigidify J I where
  app x :=
    { app := fun j => extendStrict (underProj J j x.1.unop.len ⋙ chainDiagram J x.2 ⋙ V)
          (underInitial J j x.1.unop.len)
      naturality := fun j j' f => by
        let m := x.1.unop.len
        let H := chainDiagram J x.2 ⋙ V
        change V.map ((x.2.obj 0).map f) ≫
            extendStrict (underProj J j' m ⋙ H) (underInitial J j' m) =
          extendStrict (underProj J j m ⋙ H) (underInitial J j m) ≫
            (CoherentFunctor.ofFunctor (underProj J j m ⋙ H)).limRestrict
              ((Under.map f).prod (𝟭 _))
        refine Eq.trans ?_ (extendStrict_limRestrict (underProj J j m ⋙ H)
          ((Under.map f).prod (𝟭 _)) (underInitial J j m) (underInitial J j' m)).symm
        refine congrArg (fun ψ => V.map ψ ≫ _) ?_
        change (x.2.obj 0).map f =
          (x.2.map (𝟙 _)).app _ ≫ (x.2.obj 0).map (f ≫ 𝟙 j')
        rw [x.2.map_id, NatTrans.id_app, Category.id_comp, Category.comp_id] }
  naturality := by
    rintro ⟨Δ, c⟩ ⟨Δ', c'⟩ ⟨(θ : Δ ⟶ Δ'), h⟩
    change (nerve (J ⥤ A)).map θ c = c' at h
    subst h
    refine NatTrans.ext (funext fun j => ?_)
    let H := chainDiagram J c ⋙ V
    change V.map ((c.map (homOfLE (Fin.zero_le _)) ≫ 𝟙 _).app j) ≫
        extendStrict (prodOp (Under j) θ.unop ⋙ underProj J j Δ.unop.len ⋙ H)
          (underInitial J j Δ'.unop.len) =
      extendStrict (underProj J j Δ.unop.len ⋙ H) (underInitial J j Δ.unop.len) ≫
        ((CoherentFunctor.ofFunctor (underProj J j Δ.unop.len ⋙ H)).limRestrict
          (prodOp (Under j) θ.unop))
    rw [Category.comp_id]
    refine Eq.trans ?_ (extendStrict_limRestrict (underProj J j Δ.unop.len ⋙ H)
      (prodOp (Under j) θ.unop) (underInitial J j Δ.unop.len)
      (underInitial J j Δ'.unop.len)).symm
    refine congrArg (fun ψ => V.map ψ ≫ _) ?_
    change (c.map (homOfLE (Fin.zero_le (θ.unop.toOrderHom 0)))).app j =
      (c.map (homOfLE (Fin.zero_le (θ.unop.toOrderHom 0)))).app j ≫
        (c.obj (θ.unop.toOrderHom 0)).map (𝟙 j)
    simp

/-- The comparison at the first member is a levelwise weak homotopy equivalence. -/
theorem isWeakEquivalence_firstToRigidifyFamily (x : (nerve (J ⥤ A)).Elements) (j : J) (d : I) :
    IsWeakEquivalence ((((firstToRigidifyFamily V J).app x).app j).app d) := by
  exact isWeakEquivalence_extendStrict _ _ d

end CobordismGeneral.Models
