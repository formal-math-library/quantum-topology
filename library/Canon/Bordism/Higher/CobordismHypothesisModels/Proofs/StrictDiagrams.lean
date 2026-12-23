import Canon.Bordism.Higher.CobordismHypothesisModels.Proofs.CoherentDiagrams
import Canon.Bordism.Higher.CobordismHypothesisModels.Proofs.Diagrams.FirstObject
import Mathlib.AlgebraicTopology.SimplicialSet.Nerve

/-!
# Strict diagrams as coherent diagrams

A functor to diagrams of simplicial sets is a coherent functor, every path acting by the arrow
between its ends.  So a functor on a category `A` with such values gives a map from the nerve of
`A` to the coherent diagrams over a point, and the value at the first vertex of a chain maps to
the strict diagram of that chain naturally in the chain.

## Main definitions

* `CobordismGeneral.CoherentLimits.CoherentFunctor.ofFunctor`: the coherent functor of a functor.
* `CobordismGeneral.Models.strictDiagrams`: the coherent diagrams of a category of diagrams.
* `CobordismGeneral.Models.firstToRigidify`: the comparison at the first vertex.
-/

open CategoryTheory Opposite Simplicial Limits HigherCat MonoidalCategory CartesianMonoidalCategory
open CobordismGeneral.FirstVertex (firstObject)

universe u v w

namespace CobordismGeneral.CoherentLimits

variable {I : Type} [Category.{0} I]

/-- The coherent functor of a functor: a path acts by the arrow between its ends. -/
def CoherentFunctor.ofFunctor {P : Type u} [Category.{v} P] (V : P ⥤ I ⥤ SSet.{w}) :
    CoherentFunctor P I where
  obj x := V.obj x
  act c i j d :=
    { app := fun q => ↾fun (pa : (Fin (q.unop.len + 1) →o Paths i j) ×
          ((V.obj (c.obj i)).obj d).obj q) =>
        ((V.map (c.map (homOfLE (pa.1 0).le))).app d).app q pa.2
      naturality := fun q q' f => by
        ext ⟨p, a⟩
        exact NatTrans.naturality_apply ((V.map (c.map (homOfLE _))).app d) f a }
  act_natural {_} c i j {d d'} f := by
    refine SSet.hom_ext fun q => ?_
    ext ⟨(p : Fin (q.unop.len + 1) →o Paths i j), a⟩
    exact congrArg (fun g => g.app q a) ((V.map (c.map (homOfLE (p 0).le))).naturality f)
  act_refl c i d q a := by
    change ((V.map (c.map (homOfLE _))).app d).app q a = a
    rw [show homOfLE (Paths.refl.{w} i).le = 𝟙 i from rfl, c.map_id, V.map_id]
    rfl
  act_comp c i j l d q p p' a := by
    change ((V.map (c.map (homOfLE _))).app d).app q
        (((V.map (c.map (homOfLE _))).app d).app q a) =
      ((V.map (c.map (homOfLE _))).app d).app q a
    rw [show homOfLE ((compChain p p') 0).le = homOfLE (p 0).le ≫ homOfLE (p' 0).le from rfl,
      c.map_comp, V.map_comp]
    rfl
  act_map _ _ _ _ _ _ _ _ := rfl

end CobordismGeneral.CoherentLimits

open CobordismGeneral.CoherentLimits

namespace CobordismGeneral.Models

variable {I : Type} [Category.{0} I] {A : Type (w + 1)} [Category.{w} A] (V : A ⥤ I ⥤ SSet.{w})

/-- The map from the nerve of the source of a functor to diagrams, to coherent diagrams over a
point. -/
def strictDiagrams : nerve A ⟶ coherentDiagrams (Discrete PUnit.{1}) I where
  app q := ↾fun c => (CoherentFunctor.ofFunctor (c ⋙ V)).restrict
    (CategoryTheory.Prod.snd (Discrete PUnit.{1}) (Fin (q.unop.len + 1)))
  naturality _ _ _ := rfl

/-- The value of the strict diagram of a simplex at the only object. -/
def rigidifyPoint : (coherentDiagrams (Discrete PUnit.{1}) I).Elements ⥤ I ⥤ SSet.{w} :=
  rigidify (Discrete PUnit.{1}) I ⋙ (evaluation _ _).obj ⟨PUnit.unit⟩

/-- From the value at the first vertex of a chain to the strict diagram of the chain. -/
def firstToRigidify :
    firstObject A ⋙ V ⟶ CategoryOfElements.map (strictDiagrams V) ⋙ rigidifyPoint where
  app x := (((CoherentFunctor.ofFunctor (x.2 ⋙ V)).restrict (CategoryTheory.Prod.snd
      (Discrete PUnit.{1}) (Fin (x.1.unop.len + 1)))).restrict
    (underProj (Discrete PUnit.{1}) ⟨PUnit.unit⟩ x.1.unop.len)).extend
      (underInitial (Discrete PUnit.{1}) ⟨PUnit.unit⟩ x.1.unop.len)
  naturality := by
    rintro ⟨Δ, c⟩ ⟨Δ', c'⟩ ⟨(θ : Δ ⟶ Δ'), h⟩
    change (nerve A).map θ c = c' at h
    subst h
    ext d q a
    refine Subtype.ext (funext fun m => funext fun u => SSet.hom_ext fun l => ?_)
    ext ⟨x, t⟩
    let g : Fin (Δ'.unop.len + 1) → Fin (Δ.unop.len + 1) := θ.unop.toOrderHom
    let k : Fin (Δ'.unop.len + 1) := (u.obj (Fin.last m)).2
    change ((V.map (c.map (homOfLE (_ : g 0 ≤ g k)))).app d).app l
        ((SSet.yonedaEquiv.symm (((V.map (c.map (homOfLE (_ : 0 ≤ g 0)) ≫ 𝟙 _)).app d).app q a)).app
          l t) =
      ((V.map (c.map (homOfLE (_ : 0 ≤ g k)))).app d).app l ((SSet.yonedaEquiv.symm a).app l t)
    erw [← SSet.yonedaEquiv_symm_comp]
    change ((V.map (c.map _)).app d).app l (((V.map (c.map _ ≫ 𝟙 _)).app d).app l
      ((SSet.yonedaEquiv.symm a).app l t)) = _
    rw [Category.comp_id]
    exact (congrArg (fun τ : V.obj (c.obj 0) ⟶ V.obj (c.obj (g k)) =>
        (τ.app d).app l ((SSet.yonedaEquiv.symm a).app l t))
      ((congrArg V.map (c.map_comp (homOfLE (_ : 0 ≤ g 0)) (homOfLE (_ : g 0 ≤ g k)))).trans
        (V.map_comp _ _))).symm

/-- The comparison at the first vertex is a levelwise weak homotopy equivalence. -/
theorem isWeakEquivalence_firstToRigidify (x : (nerve A).Elements) (d : I) :
    IsWeakEquivalence (((firstToRigidify V).app x).app d) := by
  let D := ((CoherentFunctor.ofFunctor (x.2 ⋙ V)).restrict (CategoryTheory.Prod.snd
    (Discrete PUnit.{1}) (Fin (x.1.unop.len + 1)))).restrict
      (underProj (Discrete PUnit.{1}) ⟨PUnit.unit⟩ x.1.unop.len)
  let h := underInitial (Discrete PUnit.{1}) ⟨PUnit.unit⟩ x.1.unop.len
  refine (D.isWeakEquivalence_evalInitial h d).of_comp_right ?_
  exact (congrArg IsWeakEquivalence
    (congrArg (fun τ => NatTrans.app τ d) (D.extend_evalInitial h))).mpr
      (isWeakEquivalence_of_isIso (𝟙 _))

end CobordismGeneral.Models
