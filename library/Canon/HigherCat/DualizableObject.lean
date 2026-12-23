import Canon.HigherCat.Duals
import Canon.HigherCat.GammaComplete

/-!
# Dualizable objects of symmetric monoidal 2-categories and 3-categories

An object `x` of a symmetric monoidal higher category is 1-dualizable when it has a dual `x̄`,
with an evaluation from `x ⊗ x̄` to the unit and a coevaluation from the unit to `x̄ ⊗ x` that
satisfy the two zigzag identities up to equivalence. In a symmetric monoidal 3-category it is
2-dualizable when moreover the evaluation and the coevaluation have left adjoints and right
adjoints, which again have adjoints, and so on without end in both directions, and
3-dualizable when moreover the units and the counits of all these adjunctions have adjoints in
the same unending way. In a symmetric monoidal 2-category the first of these conditions makes
the object fully dualizable.

Here a symmetric monoidal n-category is a functor `A` from Segal's category `Γ` to n-uple
simplicial spaces. Everything is read in its bar construction `HigherCat.deloopingSpace A`,
whose 1-morphisms are the objects of `A`, composed by the monoidal product, whose 2-morphisms
are the 1-morphisms of `A` and whose 3-morphisms are the 2-morphisms of `A`: a dual of an
object is an adjoint of it there, and the evaluation and the coevaluation are the counit and
the unit.

## Main definitions

* `HigherCat.IsTwoDualizableObject A x`: the object `x` of a symmetric monoidal 3-category has
  a dual whose evaluation and coevaluation each lie in a chain of adjoints indexed by the
  integers.
* `HigherCat.IsThreeDualizableObject A x`: `A` is a symmetric monoidal complete 3-fold Segal
  space, and moreover the units and the counits of the adjunctions of the two chains each lie in
  such a chain.
* `HigherCat.IsFullyDualizableObject A x`: the object `x` of a symmetric monoidal 2-category
  has a dual whose evaluation and coevaluation each lie in a chain of adjoints indexed by the
  integers.
-/

universe u

open CategoryTheory Simplicial Opposite

namespace HigherCat

namespace IsTwoDualizableObject

section Adjunction

variable (Y : SimplicialObject (SimplicialObject SSet.{u}))

/-- A 4-simplex `ω` of the first direction of a bisimplicial space `Y` presents an adjunction with
the given unit `η` and counit `ε`: the conditions of `AdmitsAdjoints.IsAdjunctionCell`, with the
unit and the counit named instead of merely existing. As there, `l = ω_{12}` is left adjoint to
`r = ω_{23}`, the edges `ω_{01}` and `ω_{34}` are second copies of `r` and of `l`, the unit `η` goes
from the identity `ω_{11}` to the composite `ω_{13}` of `l` followed by `r`, and the counit `ε` goes
from the composite `ω_{02}` of the copy of `r` followed by `l` to the identity `ω_{22}`; the two
triangle identities hold for them. As there, the ends of `η` and `ε` are fixed up to an
identification of the objects of `ω` along paths. As there, too, the whiskerings may be any of
several horizontal composites, so `η` and `ε` are the unit and the counit of an adjunction of the
homotopy 2-category only after one of them is changed by an invertible 2-morphism; lying in a chain
of adjoints does not depend on this (`HigherCat.IsTwoDualizableObject.hasAdjointChain_pinned_iff`).
Where the space of objects has no loops, nothing can move and the whiskerings are unique, and the
condition says exactly that `η` and `ε` satisfy the two triangle identities
(`HigherCat.Bridge.IsPinned.isAdjunctionCellOf_iff`). The full sub-(∞,2)-category on a family of
objects is such a space (`StandardForms.AnySize.isAdjunctionCellOf_onObjects_iff`). -/
def IsAdjunctionCellOf (ω : ((Y _⦋4⦌) _⦋0⦌) _⦋0⦌) (η ε : HoArrow (Y _⦋1⦌)) :
    Prop :=
  ∃ (T T' : HoArrow (Y _⦋2⦌)) (η' ε' lη εl ηr rε : HoArrow (Y _⦋1⦌)),
    T.src = triangleOf Y ω 0 1 2 ∧ T.tgt = triangleOf Y ω 2 3 4 ∧
    HoArrow.IsComposite T T' (HoArrow.id T.src) ∧ HoArrow.IsComposite T' T (HoArrow.id T.tgt) ∧
    η.src = edgeOf Y ω 1 1 ∧ η.tgt = edgeOf Y ω 1 3 ∧
    ε.src = edgeOf Y ω 0 2 ∧ ε.tgt = edgeOf Y ω 2 2 ∧
    HoArrow.IsComposite (((T'.map (Y.δ 0)).map (Y.δ 1)).map (Y.σ 0)) η η' ∧
    HoArrow.IsComposite (T'.map (Y.δ 1)) ε ε' ∧
    AdmitsAdjoints.IsHorizontalComposite Y (triangleOf Y ω 0 1 1) (triangleOf Y ω 0 1 3)
      (HoArrow.id (edgeOf Y ω 0 1)) η ηr ∧
    AdmitsAdjoints.IsHorizontalComposite Y (triangleOf Y ω 0 2 3) (triangleOf Y ω 2 2 3)
      ε (HoArrow.id (edgeOf Y ω 2 3)) rε ∧
    AdmitsAdjoints.IsHorizontalComposite Y (triangleOf Y ω 3 3 4) (triangleOf Y ω 1 3 4)
      η' (HoArrow.id (edgeOf Y ω 3 4)) lη ∧
    AdmitsAdjoints.IsHorizontalComposite Y (triangleOf Y ω 1 2 4) (triangleOf Y ω 1 2 2)
      (HoArrow.id (edgeOf Y ω 1 2)) ε' εl ∧
    (∃ z : HoArrow (Y _⦋1⦌), HoArrow.IsComposite lη εl z ∧
      HoArrow.IsComposite (T.map (Y.δ 0)) z (HoArrow.id (edgeOf Y ω 1 2))) ∧
    ∃ z : HoArrow (Y _⦋1⦌), HoArrow.IsComposite ηr rε z ∧
      HoArrow.IsComposite z (T'.map (Y.δ 2)) (HoArrow.id (edgeOf Y ω 0 1))

/-- The 1-morphism `l` of a bisimplicial space `Y` is left adjoint to `r` by an adjunction with unit
`η` and counit `ε`: some 4-simplex `ω` presents an adjunction with this unit and this counit
(`IsAdjunctionCellOf`), its edge `ω_{12}` is isomorphic to `l` and its edge `ω_{23}` is isomorphic
to `r`, both by invertible 2-morphisms. The unit and the counit are 2-morphisms between the
1-morphisms of `ω`: from an identity to `ω_{12}` followed by `ω_{23}`, and from `ω_{01}` followed by
`ω_{12}` to an identity. As in `AdmitsAdjoints.IsAdjointPair`, the two isomorphisms may move the
ends of `l` and of `r` along paths of objects, each on its own. So the condition does not tell
adjoints apart: in the classifying space of a group any two elements satisfy it, inverse to each
other or not. Lying in a chain of adjoints is the same with fixed ends
(`HigherCat.IsTwoDualizableObject.hasAdjointChain_pinned_iff`), and where the objects have no loops
the adjoint pairs are those of the homotopy 2-category
(`HigherCat.Bridge.IsMarked.isAdjointPair_iff`). -/
def IsAdjointPairOf (l r : ((Y _⦋1⦌) _⦋0⦌) _⦋0⦌) (η ε : HoArrow (Y _⦋1⦌)) :
    Prop :=
  ∃ ω : ((Y _⦋4⦌) _⦋0⦌) _⦋0⦌, IsAdjunctionCellOf Y ω η ε ∧
    (∃ e : HoArrow (Y _⦋1⦌), e.IsIso ∧ e.src = l ∧ e.tgt = edgeOf Y ω 1 2) ∧
    ∃ e : HoArrow (Y _⦋1⦌), e.IsIso ∧ e.src = r ∧ e.tgt = edgeOf Y ω 2 3

/-- The arrows `a` and `b` of a simplicial space are isomorphic as arrows: there are invertible
arrows `p`, between their sources, and `q`, between their targets, such that `a` followed by `q`
and `p` followed by `b` have a common composite. -/
def IsIsoArrow {X : SimplicialObject SSet.{u}} (a b : HoArrow X) : Prop :=
  ∃ p q c : HoArrow X, p.IsIso ∧ q.IsIso ∧ HoArrow.IsComposite a q c ∧ HoArrow.IsComposite p b c

/-- The 1-morphism `l` of a bisimplicial space `Y` is left adjoint to `r` by an adjunction whose
unit and counit are isomorphic, as arrows, to the given 2-morphisms `c` and `e`. So `c` and `e`
need their ends only up to invertible 2-morphisms.

The isomorphisms of `l`, `r`, `c` and `e` with the 1-morphisms, the unit and the counit of the
adjunction are chosen separately, and nothing relates them. So the condition does not say that `c`
and `e` themselves satisfy the triangle identities for `l` and `r`: `c` may be a unit followed by
any automorphism of its target. For example, in the classifying space of a group any two
1-morphisms satisfy the condition, with identities for `c` and `e`. It serves to say that there are
`l`, `c` and `e` with properties that are invariant under isomorphism, such as lying in a chain of
adjoints: the 1-morphisms, the unit and the counit of the adjunction then have these properties
themselves. So the dualizable objects defined below are those of the other formulation, by symmetric
monoidal subcategories (`Checks.DualizableDegrees.isKDualizableObject_two_iff`,
`Checks.DualizableDegrees.isKDualizableObject_three_iff`). -/
def IsDualityOf (l r : ((Y _⦋1⦌) _⦋0⦌) _⦋0⦌) (c e : HoArrow (Y _⦋1⦌)) : Prop :=
  ∃ η ε : HoArrow (Y _⦋1⦌), IsAdjointPairOf Y l r η ε ∧ IsIsoArrow η c ∧ IsIsoArrow ε e

/-- The 1-morphism `f` of a bisimplicial space `Y` lies in a chain of adjoints that does not
end in either direction: there are 1-morphisms `g n`, one for every integer `n`, with
`g 0 = f` and `g n` left adjoint to `g (n + 1)` for every `n`, by an adjunction with some unit
and some counit. So `g (-1)` is a left adjoint of `f`, `g (-2)` a left adjoint of that one, and
`g 1` is a right adjoint of `f`, `g 2` a right adjoint of that one. -/
def HasAdjointChain (f : ((Y _⦋1⦌) _⦋0⦌) _⦋0⦌) : Prop :=
  ∃ g : ℤ → ((Y _⦋1⦌) _⦋0⦌) _⦋0⦌, g 0 = f ∧
    ∀ n : ℤ, ∃ η ε : HoArrow (Y _⦋1⦌), IsAdjointPairOf Y (g n) (g (n + 1)) η ε

/-- The 1-morphism `f` of a bisimplicial space `Y` lies in a chain of adjoints, unending in
both directions, whose units and counits lie in such chains one degree higher. The bisimplicial
space `Y'` holds the morphisms of the next degree and `κ` sends a 1-morphism of `Y'` to the
2-morphism of `Y` that it is. There are 1-morphisms `g n` of `Y` for all integers `n`, with
`g 0 = f`, and 1-morphisms `υ n` and `ν n` of `Y'` such that `g n` is left adjoint to
`g (n + 1)` by an adjunction with unit `κ (υ n)` and counit `κ (ν n)`, both up to isomorphism of
arrows (`IsDualityOf`), and each `υ n` and each `ν n` lies in a chain of adjoints of `Y'`
(`HasAdjointChain`). -/
def HasAdjointChainOf (Y' : SimplicialObject (SimplicialObject SSet.{u}))
    (κ : ((Y' _⦋1⦌) _⦋0⦌) _⦋0⦌ → HoArrow (Y _⦋1⦌)) (f : ((Y _⦋1⦌) _⦋0⦌) _⦋0⦌) : Prop :=
  ∃ (g : ℤ → ((Y _⦋1⦌) _⦋0⦌) _⦋0⦌) (υ ν : ℤ → ((Y' _⦋1⦌) _⦋0⦌) _⦋0⦌), g 0 = f ∧
    ∀ n : ℤ, IsDualityOf Y (g n) (g (n + 1)) (κ (υ n)) (κ (ν n)) ∧
      HasAdjointChain Y' (υ n) ∧ HasAdjointChain Y' (ν n)

end Adjunction

end IsTwoDualizableObject

section Cells

variable {N : ℕ}

/-- The multi-index of an arrow between two `j`-morphisms is the multi-index of a
`(j + 1)`-morphism: both are `(1, …, 1, 0, …, 0)` with `j + 1` entries `1`. -/
theorem cellIndexFunctor_obj_succ (j N : ℕ) :
    (cellIndexFunctor j N).obj (⦋1⦌, ⦋1⦌) = (cellIndexFunctor (j + 1) N).obj (⦋1⦌, ⦋0⦌) := by
  funext i
  simp only [cellIndexFunctor, Functor.pi'_obj]
  split_ifs <;> first | rfl | omega

/-- A `(j + 1)`-morphism `f` of an n-uple simplicial space `X`, a point of the level
`(1, …, 1, 0, …, 0)` with `j + 1` entries `1`, as a 2-morphism of the bisimplicial space of
`j`-morphisms and `(j + 1)`-morphisms: the arrow of the homotopy category of the simplicial
space of `j`-morphisms given by the point `f`, from the source of `f` to its target in the
direction `j + 1`. -/
noncomputable def NUpleSimplicialSpace.cellArrow (j : ℕ) (X : NUpleSimplicialSpace.{u} N)
    (f : (((X.cells (j + 1)) _⦋1⦌) _⦋0⦌) _⦋0⦌) : HoArrow ((X.cells j) _⦋1⦌) :=
  ⟨_, _, SSet.π₀.mk (mapSpace.ofEdge ((X.cells j) _⦋1⦌)
    ((X.map (eqToHom (cellIndexFunctor_obj_succ j N)).op).app (op ⦋0⦌) f))⟩

/-- An object `x` of `A⟨1⟩`, for a functor `A` from Segal's category `Γ` to n-uple simplicial
spaces, as a 1-morphism of the bar construction of `A`: the level `(1, 0, …, 0)` of the bar
construction is the level `(0, …, 0)` of `A⟨1⟩`. -/
def deloopingArrow (A : SegalGamma ⥤ NUpleSimplicialSpace.{u} N) (x : (A.obj (1 : ℕ)).Obj) :
    ((((deloopingSpace A).cells 1) _⦋1⦌) _⦋0⦌) _⦋0⦌ :=
  ((A.obj (1 : ℕ)).map
    (toZero fun i : Fin N => (cellIndexFunctor 1 (N + 1)).obj (⦋1⦌, ⦋0⦌) i.succ).op).app
      (op ⦋0⦌) x

end Cells

open IsTwoDualizableObject (IsDualityOf HasAdjointChain HasAdjointChainOf)

/-- An object `x` of a symmetric monoidal (∞,3)-category `A`, a functor from Segal's category
`Γ` to 3-uple simplicial spaces that is a symmetric monoidal complete 3-fold Segal space, is
2-dualizable when it has a dual whose evaluation and coevaluation both have left adjoints and
right adjoints without end.

The conditions are read in the bar construction of `A`, whose 1-morphisms are the objects of `A`,
composed by the monoidal product with the first of two as the first factor, and whose 2-morphisms
are the 1-morphisms of `A`. There are a 1-morphism `x̄` of the bar construction, the dual, and two
2-morphisms `ev` and `coev` of it, such that `x̄` is left adjoint to `x` by an adjunction with unit
`coev` and counit `ev`, both up to isomorphism of arrows: so `coev` goes from the unit object to
the product of `x̄` and `x`, `ev` goes from the product of `x` and `x̄` to the unit object, and the
two zigzag identities hold up to invertible 2-morphisms of `A`. Moreover `ev` lies in a chain of
adjoints indexed by the integers, `e_n` left adjoint to `e_(n+1)` with `e_0 = ev`, and so does
`coev`; in these adjunctions the units and the counits are 2-morphisms of `A` up to the paths of
their space, and nothing more is asked of them. The ambient `A` must be a symmetric monoidal
complete 3-fold Segal space, so that paths stand for invertible morphisms.

See more: dsps-dualizable-tensor-categories p.21
See more: dsps-dualizable-tensor-categories p.90
See more: dsps-dualizable-tensor-categories p.21
See more: dsps-dualizable-tensor-categories p.90
Convention: false unless `A` is a symmetric monoidal complete 3-fold Segal space; the dual, the evaluation and the coevaluation are an adjunction in the bar construction, with the zigzag identities up to the arrows of its homotopy categories; the evaluation and the coevaluation are points of the space of 1-morphisms, isomorphic as arrows to the counit and the unit. -/
def IsTwoDualizableObject (A : SegalGamma ⥤ NUpleSimplicialSpace.{u} 3)
    (x : (A.obj (1 : ℕ)).Obj) : Prop :=
  IsSymmetricMonoidalComplete A ∧
  ∃ (x' : ((((deloopingSpace A).cells 1) _⦋1⦌) _⦋0⦌) _⦋0⦌)
    (ev coev : ((((deloopingSpace A).cells 2) _⦋1⦌) _⦋0⦌) _⦋0⦌),
    IsDualityOf ((deloopingSpace A).cells 1) x' (deloopingArrow A x)
        ((deloopingSpace A).cellArrow 1 coev) ((deloopingSpace A).cellArrow 1 ev) ∧
      HasAdjointChain ((deloopingSpace A).cells 2) ev ∧
      HasAdjointChain ((deloopingSpace A).cells 2) coev

/-- An object `x` of a symmetric monoidal (∞,3)-category `A`, a functor from Segal's category
`Γ` to 3-uple simplicial spaces that is a symmetric monoidal complete 3-fold Segal space, is
3-dualizable when it is 2-dualizable by a dual, an evaluation, a coevaluation and two chains of
adjoints in which the unit and the counit of every adjunction again have left adjoints and
right adjoints without end.

In the bar construction of `A`, whose 1-morphisms are the objects of `A`, whose 2-morphisms
are the 1-morphisms of `A` and whose 3-morphisms are the 2-morphisms of `A`, there are a
1-morphism `x̄` and 2-morphisms `ev` and `coev` such that `x̄` is left adjoint to `x` with
unit `coev` and counit `ev`, both up to isomorphism of arrows. The evaluation lies in a chain
`e_n`, indexed by the integers, with `e_0 = ev` and `e_n` left adjoint to `e_(n+1)` by an
adjunction whose unit and counit are, up to isomorphism of arrows, 3-morphisms `υ_n` and `ν_n`
of the bar construction, and each `υ_n` and each `ν_n` lies in a chain of adjoints indexed by the integers, among the
3-morphisms, with 4-morphisms up to the paths of their space as units and counits. The same
holds for the coevaluation.

See more: dsps-dualizable-tensor-categories p.21
See more: dsps-dualizable-tensor-categories p.90
See more: dsps-dualizable-tensor-categories p.21
See more: dsps-dualizable-tensor-categories p.90
Convention: false unless `A` is a symmetric monoidal complete 3-fold Segal space; the dual, evaluation and coevaluation are an adjunction in the bar construction; they and the units and counits are cells, isomorphic as arrows to those of the adjunctions; chains are chosen together. -/
def IsThreeDualizableObject (A : SegalGamma ⥤ NUpleSimplicialSpace.{u} 3)
    (x : (A.obj (1 : ℕ)).Obj) : Prop :=
  IsSymmetricMonoidalComplete A ∧
  ∃ (x' : ((((deloopingSpace A).cells 1) _⦋1⦌) _⦋0⦌) _⦋0⦌)
    (ev coev : ((((deloopingSpace A).cells 2) _⦋1⦌) _⦋0⦌) _⦋0⦌),
    IsDualityOf ((deloopingSpace A).cells 1) x' (deloopingArrow A x)
        ((deloopingSpace A).cellArrow 1 coev) ((deloopingSpace A).cellArrow 1 ev) ∧
      HasAdjointChainOf ((deloopingSpace A).cells 2)
        ((deloopingSpace A).cells 3) ((deloopingSpace A).cellArrow 2) ev ∧
      HasAdjointChainOf ((deloopingSpace A).cells 2)
        ((deloopingSpace A).cells 3) ((deloopingSpace A).cellArrow 2) coev

/-- An object `x` of a symmetric monoidal (∞,2)-category `A`, a functor from Segal's category
`Γ` to 2-uple simplicial spaces that is a symmetric monoidal complete 2-fold Segal space, is
fully dualizable when it has a dual whose coevaluation and evaluation, the unit and the trace of
the duality, both have left adjoints and right adjoints without end.

The conditions are read in the bar construction of `A`, whose 1-morphisms are the objects of `A`,
composed by the monoidal product with the first of two as the first factor, and whose 2-morphisms
are the 1-morphisms of `A`. There are a 1-morphism `x^∨` of the bar construction, the dual, and two
2-morphisms `ev` and `coev` of it, such that `x^∨` is left adjoint to `x` by an adjunction with
unit `coev` and counit `ev`, both up to isomorphism of arrows: so `coev` goes from the unit object
to the product of `x^∨` and `x`, `ev` goes from the product of `x` and `x^∨` to the unit object,
and the two zigzag composites are identities up to invertible 2-morphisms of `A`, the paths of the
space of 1-morphisms. Moreover `ev` lies in a chain of adjoints indexed by the integers, `e_n` left
adjoint to `e_(n+1)` with `e_0 = ev`, and so does `coev`: each has a left adjoint and a right
adjoint, these have left and right adjoints, and so on. The units and the counits of these
adjunctions are 2-morphisms of `A` up to the paths of their space, and nothing more is asked of
them. The ambient `A` must be a symmetric monoidal complete 2-fold Segal space, so that these paths
stand for the invertible 2-morphisms.

See more: teleman-five-lectures-tft p.24
See more: teleman-five-lectures-tft p.24
Convention: false unless `A` is a symmetric monoidal complete 2-fold Segal space; the dual, the coevaluation and the evaluation are an adjunction in the bar construction, with the zigzag identities up to the arrows of its homotopy categories; adjoints without end are a family indexed by the integers, each member left adjoint to the next. -/
def IsFullyDualizableObject (A : SegalGamma ⥤ NUpleSimplicialSpace.{u} 2)
    (x : (A.obj (1 : ℕ)).Obj) : Prop :=
  IsSymmetricMonoidalComplete A ∧
  ∃ (x' : ((((deloopingSpace A).cells 1) _⦋1⦌) _⦋0⦌) _⦋0⦌)
    (ev coev : ((((deloopingSpace A).cells 2) _⦋1⦌) _⦋0⦌) _⦋0⦌),
    IsDualityOf ((deloopingSpace A).cells 1) x' (deloopingArrow A x)
        ((deloopingSpace A).cellArrow 1 coev) ((deloopingSpace A).cellArrow 1 ev) ∧
      HasAdjointChain ((deloopingSpace A).cells 2) ev ∧
      HasAdjointChain ((deloopingSpace A).cells 2) coev

end HigherCat
