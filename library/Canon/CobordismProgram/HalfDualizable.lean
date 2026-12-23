import Canon.HigherCat.Adjoints
import Canon.HigherCat.Core
import Canon.HigherCat.GammaComplete
import Canon.HigherCat.HoMonoidal
import Canon.HigherCat.Truncation
import Canon.HigherCat.UnderlyingSegal
import Canon.Lemmas.CobordismProgram.TruncationMonoidal
import Mathlib.AlgebraicTopology.SimplicialSet.Subcomplex
import Mathlib.CategoryTheory.Monoidal.Rigid.Basic

/-!
# Half dualizable objects of a symmetric monoidal (∞,2)-category

Let `C` be a symmetric monoidal complete 2-fold Segal space and `x` an object with a dual `y`,
evaluation `ev : x ⊗ y ⟶ 1` and coevaluation `coev`.  The object is half dualizable when `ev` has
a right adjoint `(S ⊗ 1) ∘ coev` for an automorphism `S` of `x`.  Equivalently `ev` has a right
adjoint `f : 1 ⟶ x ⊗ y` whose endomorphism `s f` of `x` under the duality is an equivalence.

Being a right adjoint depends on the ends of the 1-morphisms, not only on their isomorphism
classes as arrows.  It is therefore read in the full sub-(∞,2)-category on the two objects at
the ends, in which an object is one of two labels, a point of `C` and a path to the point with
that label, so that the space of objects has no loops.

## Main definitions

* `CobordismProgram.twoObjects X x`: the full sub-(∞,2)-category on two objects.
* `CobordismProgram.IsRightAdjointArrow X f g`: `g` is right adjoint to `f`, with fixed ends.
* `CobordismProgram.IsRightAdjointHom X f g`: the same for classes of arrows, morphisms of the
  homotopy category of the truncation of `X`.
* `CobordismProgram.IsHalfDualizable hC x`: the object `x` is half dualizable.
* `CobordismProgram.halfDualizableCore hC`: the part of the space of objects on them.
-/

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory HigherCat
open HigherCat.NUpleSimplicialSpace (truncation)

namespace CobordismProgram

noncomputable section

section TwoObjects

variable (X : NUpleSimplicialSpace.{0} 2)

/-- Between multi-indices there is only one morphism to the index of the objects of the
truncation. -/
theorem hom_truncIndex_ext {K : Fin 2 → SimplexCategory}
    (f g : K ⟶ (appendZeroFunctor 1 1).obj (zeroIndex 1)) : f = g :=
  funext <| Fin.forall_fin_two.2
    ⟨Subsingleton.elim (α := K 0 ⟶ ⦋0⦌) _ _, Subsingleton.elim (α := K 1 ⟶ ⦋0⦌) _ _⟩

/-- The structure map of a composite of morphisms of multi-indices. -/
theorem mapOp_comp {K K' K'' : Fin 2 → SimplexCategory} (f : K ⟶ K') (g : K' ⟶ K'') :
    X.map (f ≫ g).op = X.map g.op ≫ X.map f.op :=
  X.map_comp g.op f.op

/-- An object of the truncation as an object. -/
def ofTruncObj (x : ((truncation 1 1).obj X).Obj) : X.Obj :=
  (X.map (Quiver.Hom.op
    (fun _ => SimplexCategory.const ⦋0⦌ _ 0 :
      zeroIndex 2 ⟶ (appendZeroFunctor 1 1).obj (zeroIndex 1)))).app (op ⦋0⦌) x

/-- An object as an object of the truncation: the two levels differ by a relabelling. -/
def toTruncObj (x : X.Obj) : ((truncation 1 1).obj X).Obj :=
  (X.map (toZero ((appendZeroFunctor 1 1).obj (zeroIndex 1))).op).app (op ⦋0⦌) x

/-- Two chosen objects, as a map from the discrete diagram on two labels to the levels of `X`
with first index `0`. -/
def labelPoints (x : Fin 2 → X.Obj) :
    NUpleSimplicialSpace.const 1 ((SimplicialObject.const Type).obj (Fin 2)) ⟶
      ((splitFirst 1).obj X).obj (op ⦋0⦌) where
  app k :=
    { app := fun d => ↾fun i =>
        (X.obj (op ((consFunctor 1).obj (⦋0⦌, k.unop)))).map
          (SimplexCategory.const d.unop ⦋0⦌ 0).op
          ((X.map (toZero ((consFunctor 1).obj (⦋0⦌, k.unop))).op).app (op ⦋0⦌) (x i))
      naturality := fun d d' θ => by
        refine ConcreteCategory.hom_ext _ _ fun i => ?_
        exact Functor.map_comp_apply (X.obj (op ((consFunctor 1).obj (⦋0⦌, k.unop))))
          (SimplexCategory.const d.unop ⦋0⦌ 0).op θ _ }
  naturality k k' φ := by
    refine NatTrans.ext (funext fun d => ConcreteCategory.hom_ext _ _ fun i => ?_)
    have h : toZero ((consFunctor 1).obj (⦋0⦌, k'.unop)) =
        (consFunctor 1).map ((𝟙 ⦋0⦌, φ.unop) :
          ((⦋0⦌, k'.unop) : SimplexCategory × (Fin 1 → SimplexCategory)) ⟶ (⦋0⦌, k.unop)) ≫
        toZero ((consFunctor 1).obj (⦋0⦌, k.unop)) := hom_zeroIndex_ext _ _
    let y := (X.map (toZero ((consFunctor 1).obj (⦋0⦌, k.unop))).op).app (op ⦋0⦌) (x i)
    let ψ := ((consFunctor 1).map ((𝟙 ⦋0⦌, φ.unop) :
        ((⦋0⦌, k'.unop) : SimplexCategory × (Fin 1 → SimplexCategory)) ⟶ (⦋0⦌, k.unop))).op
    show (X.obj (op ((consFunctor 1).obj (⦋0⦌, k'.unop)))).map
        (SimplexCategory.const d.unop ⦋0⦌ 0).op
          ((X.map (toZero ((consFunctor 1).obj (⦋0⦌, k'.unop))).op).app (op ⦋0⦌) (x i)) =
      (X.map ψ).app d ((X.obj (op ((consFunctor 1).obj (⦋0⦌, k.unop)))).map
        (SimplexCategory.const d.unop ⦋0⦌ 0).op y)
    rw [h, op_comp, X.map_comp]
    exact (congrArg (fun t => (ConcreteCategory.hom t) y)
      ((X.map ψ).naturality (SimplexCategory.const d.unop ⦋0⦌ 0).op)).symm

/-- The full sub-(∞,2)-category of `X` on two objects, as a bisimplicial space: in the
bidegree `(a, b)` the homotopy fibre product of the vertex map `X_{a,b} ⟶ (X_{0,b})^{a+1}` with
the `(a+1)`-fold power of the two labels.  A point is a point of `X_{a,b}` with a label for each
vertex and a path from that vertex to the object with this label.

See more: standard textbooks
Convention: the full sub-(∞,2)-category on chosen objects is written as a 2-fold Segal space whose objects are the labels, hence not complete: two labels of equivalent objects stay two objects; the paths are taken in the levels, which are Kan complexes for the source's targets, and for other levels the formula is a default. -/
def twoObjects (x : Fin 2 → X.Obj) : SimplicialObject (SimplicialObject SSet.{0}) :=
  Functor.curry.obj (hoPullbackFunctor
      (Functor.uncurry.map ((vertexMaps 1).app ((splitFirst 1).obj X)))
      (Functor.uncurry.map ((vertexPowers 1).map (labelPoints X x)))) ⋙
    (Functor.whiskeringLeft _ _ _).obj (Functor.pi' fun _ : Fin 1 => 𝟭 SimplexCategory).op

/-- The level of the truncation at `a` and the level `(a, 0)`, as multi-indices. -/
def levelRelabel (a : SimplexCategory) :
    (consFunctor 1).obj (a, zeroIndex 1) ⟶
      (appendZeroFunctor 1 1).obj ((consFunctor 0).obj (a, zeroIndex 0)) :=
  fun j => eqToHom (Fin.forall_fin_two
    (p := fun j => (consFunctor 1).obj (a, zeroIndex 1) j =
      (appendZeroFunctor 1 1).obj ((consFunctor 0).obj (a, zeroIndex 0)) j) |>.2 ⟨rfl, rfl⟩ j)

/-- The objects of the truncation as the level `(0, 0)`, paired: the values at the two vertices
of an arrow. -/
def pairVertices :
    ((((truncation 1 1).obj X).curry.obj (op ⦋0⦌) :
          (Fin 0 → SimplexCategory)ᵒᵖ ⥤ SSet.{0}) ⊗
        ((truncation 1 1).obj X).curry.obj (op ⦋0⦌)).obj (op (zeroIndex 0)) ⟶
      (vertexPower.obj (op ⦋1⦌)).obj (X.obj (op ((consFunctor 1).obj (⦋0⦌, zeroIndex 1)))) where
  app d := ↾fun q v => ![(X.map (levelRelabel ⦋0⦌).op).app d q.1,
    (X.map (levelRelabel ⦋0⦌).op).app d q.2] v
  naturality d d' θ := by
    refine ConcreteCategory.hom_ext _ _ fun q => funext fun v => ?_
    have h := fun z => congrArg (fun t => (ConcreteCategory.hom t) z)
      ((X.map (levelRelabel ⦋0⦌).op).naturality θ)
    revert v
    exact Fin.forall_fin_two.2 ⟨h q.1, h q.2⟩

/-- An arrow of the truncation from the object labelled `i` to the one labelled `j`, as a
1-morphism of the full sub-(∞,2)-category on the two labels: the same arrow with the same
paths. -/
def labelledArrow (x : Fin 2 → ((truncation 1 1).obj X).Obj) (i j : Fin 2)
    (f : (((truncation 1 1).obj X).homSpace (x i) (x j)).Obj) :
    (((twoObjects X fun p => ofTruncObj X (x p)) _⦋1⦌) _⦋0⦌) _⦋0⦌ :=
  (hoPullback.map (X.map (levelRelabel ⦋1⦌).op)
    ({ app := fun d => ↾fun _ v => ![i, j] v
       naturality := fun d d' θ => rfl } :
      (Δ[0] : SSet.{0}) ⟶ (vertexPower.obj (op ⦋1⦌)).obj
        ((SimplicialObject.const Type).obj (Fin 2)))
    (pairVertices X)
    (by
      refine NatTrans.ext (funext fun d => ConcreteCategory.hom_ext _ _ fun z => funext fun v => ?_)
      have h : ∀ w : Fin 2,
          levelRelabel ⦋0⦌ ≫ (appendZeroFunctor 1 1).map ((consFunctor 0).map
            ((SimplexCategory.const ⦋0⦌ ⦋1⦌ w, 𝟙 _) :
              ((⦋0⦌, zeroIndex 0) : SimplexCategory × (Fin 0 → SimplexCategory)) ⟶
                (⦋1⦌, zeroIndex 0))) =
          (consFunctor 1).map ((SimplexCategory.const ⦋0⦌ ⦋1⦌ w, 𝟙 _) :
              ((⦋0⦌, zeroIndex 1) : SimplexCategory × (Fin 1 → SimplexCategory)) ⟶
                (⦋1⦌, zeroIndex 1)) ≫ levelRelabel ⦋1⦌ := fun w =>
        funext (Fin.forall_fin_two.2
          ⟨(show 𝟙 (⦋0⦌ : SimplexCategory) ≫ SimplexCategory.const ⦋0⦌ ⦋1⦌ w =
              SimplexCategory.const ⦋0⦌ ⦋1⦌ w ≫ 𝟙 ⦋1⦌ by simp),
            Subsingleton.elim (α := (⦋0⦌ : SimplexCategory) ⟶ ⦋0⦌) _ _⟩)
      have h' := fun w => congrArg (fun t => (ConcreteCategory.hom (t.app d)) z)
        (((mapOp_comp X _ _).symm.trans (congrArg (fun t => X.map t.op) (h w))).trans
          (mapOp_comp X _ _))
      revert v
      exact Fin.forall_fin_two.2 ⟨h' 0, h' 1⟩)
    (by
      refine NatTrans.ext (funext fun d => ConcreteCategory.hom_ext _ _ fun z => funext fun v => ?_)
      have h := fun p : Fin 2 => congrArg (fun t => (ConcreteCategory.hom (t.app (op ⦋0⦌))) (x p))
        (((mapOp_comp X _ _).symm.trans (congrArg (fun t => X.map t.op) (hom_truncIndex_ext
          (levelRelabel ⦋0⦌ ≫ (appendZeroFunctor 1 1).map
            (toZero ((consFunctor 0).obj (⦋0⦌, zeroIndex 0))))
          (toZero ((consFunctor 1).obj (⦋0⦌, zeroIndex 1)) ≫
            fun j => SimplexCategory.const ⦋0⦌ _ 0)))).trans (mapOp_comp X _ _))
      have h' := fun p : Fin 2 => Eq.trans
        (congrArg (fun t => (ConcreteCategory.hom t)
            ((X.map ((appendZeroFunctor 1 1).map
              (toZero ((consFunctor 0).obj (⦋0⦌, zeroIndex 0)))).op).app (op ⦋0⦌) (x p)))
          ((X.map (levelRelabel ⦋0⦌).op).naturality (SimplexCategory.const d.unop ⦋0⦌ 0).op))
        (congrArg ((X.obj (op ((consFunctor 1).obj (⦋0⦌, zeroIndex 1)))).map
          (SimplexCategory.const d.unop ⦋0⦌ 0).op) (h p))
      revert v
      exact Fin.forall_fin_two.2 ⟨h' i, h' j⟩)).app (op ⦋0⦌) f

/-- For arrows `f` from `a` to `b` and `g` from `b` to `a` of the truncation of `X`, the arrow
`g` is right adjoint to `f` with the ends fixed: the two arrows form an adjoint pair in the full
sub-(∞,2)-category on `a` and `b`, with unit from the identity of `a` to `f` followed by `g` and
counit from `g` followed by `f` to the identity of `b`, 2-morphisms that fix the ends, and the two
triangle identities.

See more: lurie-classification-tft-cobordism-hypothesis p.41
See more: lurie-classification-tft-cobordism-hypothesis p.92
Convention: adjunctions are those of the homotopy 2-category, read by `AdmitsAdjoints.IsAdjointPair` on `twoObjects`, where the space of objects has no loops, so that the 2-morphisms fix the ends; defined for every 2-uple simplicial space, the source's being complete 2-fold Segal spaces. -/
def IsRightAdjointArrow {a b : ((truncation 1 1).obj X).Obj}
    (f : (((truncation 1 1).obj X).homSpace a b).Obj)
    (g : (((truncation 1 1).obj X).homSpace b a).Obj) : Prop :=
  AdmitsAdjoints.IsAdjointPair (twoObjects X fun p => ofTruncObj X (![a, b] p))
    (labelledArrow X ![a, b] 0 1 f) (labelledArrow X ![a, b] 1 0 g)

/-- For morphisms `f : a ⟶ b` and `g : b ⟶ a` of the homotopy category of the truncation of
`X`: some arrow in the class of `g` is right adjoint to some arrow in the class of `f`
(`IsRightAdjointArrow`). -/
def IsRightAdjointHom {a b : hoCat ((truncation 1 1).obj X)} (f : a ⟶ b) (g : b ⟶ a) : Prop :=
  ∃ (l : (((truncation 1 1).obj X).homSpace a.as b.as).Obj)
    (r : (((truncation 1 1).obj X).homSpace b.as a.as).Obj),
    hoCat.homMk l = f ∧ hoCat.homMk r = g ∧ IsRightAdjointArrow X l r

end TwoObjects

variable {C : SegalGamma ⥤ NUpleSimplicialSpace.{0} 2}

/-- An object `x` of a symmetric monoidal (∞,2)-category `C` (a symmetric monoidal complete 2-fold
Segal space) is half dualizable when it is dualizable and its evaluation `x ⊗ y ⟶ 1` has a right
adjoint `(S ⊗ 1) ∘ coev` for an automorphism `S` of `x`: every map `1 ⟶ x ⊗ y` has this form for
exactly one endomorphism `S`.  The duality is in the symmetric monoidal homotopy category, where
by completeness two 1-morphisms agree exactly when an invertible 2-morphism relates them.  Of
the two adjoints of Proposition 4.2.3 (2) only the right one is asked, the invertibility of `S`,
which the left one gives there, being part of the condition.  The counit runs as the disc does
from the circle to the empty 1-manifold.  The monoidal structure of the homotopy category is
chosen up to braided monoidal isomorphism; the condition reads the same in every such.

See more: lurie-classification-tft-cobordism-hypothesis p.93
See more: lurie-classification-tft-cobordism-hypothesis p.94
See more: lurie-classification-tft-cobordism-hypothesis p.92
Convention: a plain auxiliary predicate, the framed hypothesis of the noncompact theorem: dualizable, evR = (S ⊗ 1) ∘ coev as on p.93 with S invertible, no left adjoint asked; by completeness 1-morphisms are taken up to invertible 2-morphisms; Definition 4.2.6 is the oriented case, with S = 1. -/
def IsHalfDualizable (hC : IsSymmetricMonoidalComplete C) (x : (C.obj (1 : ℕ)).Obj) : Prop :=
  let _ := (hoSymmMonoidal (isSymmetricMonoidal_truncationOne hC.1)).1
  let _ := (hoSymmMonoidal (isSymmetricMonoidal_truncationOne hC.1)).2
  let x' : hoCat ((C ⋙ truncation 1 1).obj (1 : ℕ)) := hoCat.mk (toTruncObj (C.obj (1 : ℕ)) x)
  ∃ (y : hoCat ((C ⋙ truncation 1 1).obj (1 : ℕ))) (p : ExactPairing x' y) (S : x' ≅ x'),
    IsRightAdjointHom (C.obj (1 : ℕ)) ((β_ x' y).hom ≫ p.evaluation')
      (p.coevaluation' ≫ S.hom ▷ y)

/-- The space of half dualizable objects of a symmetric monoidal (∞,2)-category `C`, that is,
of a symmetric monoidal complete 2-fold Segal space: the simplices of the space of objects of
`C⟨1⟩` all of whose vertices are half dualizable.  It is the union of the path components of
half dualizable objects in the space of objects.

See more: lurie-classification-tft-cobordism-hypothesis p.94
See more: lurie-classification-tft-cobordism-hypothesis p.93
Convention: (2) of Theorem 4.2.11 in framed form, where the data are properties of the object; the space of objects is the level (0, 0) of C⟨1⟩, by completeness the ∞-groupoid of objects and equivalences; the union of components is written as the full simplicial subset on the half dualizable vertices. -/
def halfDualizableCore (hC : IsSymmetricMonoidalComplete C) :
    (C.obj (1 : ℕ)).core.Subcomplex where
  obj Δ := {s | ∀ v : ⦋0⦌ ⟶ Δ.unop, IsHalfDualizable hC ((C.obj (1 : ℕ)).core.map v.op s)}
  map f s hs v := by
    have h := hs (v ≫ f.unop)
    rwa [op_comp, Functor.map_comp] at h

end

end CobordismProgram
