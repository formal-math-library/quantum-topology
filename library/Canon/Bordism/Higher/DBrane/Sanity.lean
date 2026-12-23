import Canon.Bordism.Higher.DBrane
import Canon.Bordism.Higher.BoundaryTheory.Sanity
import Canon.Bordism.Higher.ColouredBoundary.Sanity
import Canon.Bordism.Higher.FramedPoint
import Canon.HigherCat.DwyerKan.Sanity
import Canon.HigherCat.Gamma.Witnesses.GammaNerve
import Canon.HigherCat.GammaComplete.Sanity
import Canon.HigherCat.MonoidalFun.Sanity
import Canon.HigherCat.NFold.Witnesses.CompleteObjects
import Canon.HigherCat.SymmMonoidalFunctor.Sanity
import Canon.HigherCat.TrivialTheory.Sanity
import Canon.Lemmas.Bordism.Higher.ConstFunctor
import Canon.Lemmas.Bordism.Higher.ConstFunctorSpace
import Canon.Lemmas.Bordism.Higher.FramedPoint
import Canon.Lemmas.Bordism.Higher.HalfCircleClosed
import Canon.Lemmas.Bordism.Higher.NonemptyTheory
import Canon.Lemmas.Bordism.Higher.TrivialFixedPoint
import Canon.Lemmas.HigherCat.CoherentYoneda
import Canon.Lemmas.HigherCat.ConstDiscreteObj
import Canon.Lemmas.HigherCat.DiscreteNerveComplete

/-!
# Tests for boundary conditions of a field theory

* With values in a symmetric monoidal complete fold Segal space, a boundary theory of `Z` in
  the strict sense is a boundary condition for `Z`, the boundary conditions for `Z` are the
  boundary theories of the field theories equivalent to the restriction, and every symmetric
  monoidal functor on the bordisms with coloured boundary is a boundary condition for its
  restriction.
* Values: a boundary condition for `Z` has the values of `Z` on the bordisms without coloured
  boundary, up to equivalence.  For a target whose cells have only constant paths, its value
  at the image of an object `x` is equivalent to the value of `Z` at `x`; with no direction
  the two values lie in one path component, for every target.
* The target is a symmetric monoidal higher category: with values in the discrete space of the
  truth values, which is none, no functor is a boundary condition, not even the functor
  constant at `true` for the field theory constant at `true`, and none with values in a
  preordered commutative monoid that is not complete.
* The relation is up to equivalence: the category with two isomorphic objects `true` and
  `false`, through its classification diagram, is a symmetric monoidal complete Segal space,
  and the functor constant at `true` is a boundary condition for the field theory constant at
  `false`, which is not its restriction.
* Every target of the source's kind has a field theory with a boundary condition, the trivial
  field theory at a unit object with the trivial boundary condition, whose value is the unit
  object also at the objects with coloured boundary.  When the cells of the target have only
  constant paths, a boundary condition for `Z` takes at every object without coloured boundary
  a value in the path component of the value of `Z`.  With values in a commutative monoid, or
  in a partially ordered commutative monoid, the two values are equal, and a boundary condition
  for the trivial field theory takes the value `0` at every object without coloured boundary.

* A boundary condition of the source's kind that is not constant, with no direction and with
  values in a commutative monoid: for an idempotent element `c`, the functor that sends the
  compact manifolds with boundary that are not empty to `c` and the empty one to `0` is a
  boundary condition for the field theory that does the same on the closed manifolds, and for
  no other of these theories, in particular not for the trivial theory; on the framed points
  and on the framed curves, with values in the extended natural numbers and `c = ⊤`, both are
  proved outright, and at the half of the closed framed circle, a curve whose boundary consists
  of two points, the boundary condition has the value `⊤`.  The closed manifolds are included
  on the side of the hyperplane where the manifolds with boundary lie: along the shift by any
  positive amount this boundary condition restricts to its field theory, along a shift to the
  other side it restricts to the trivial theory.

With no direction and in dimension zero, where `BO(0)` is a point, the bordisms are those of
the source, and a boundary condition determines the values of its field theory.

The examples are on the framed points and curves and on the oriented one-dimensional bordisms,
the bordisms with the structure of a point with the line `ℝ`, the classifying space of `SO(1)`
with its tautological bundle.
-/

namespace HigherBord

namespace DBraneSanity

open CategoryTheory Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Bundle
open HigherCat HigherCat.NUpleSimplicialSpace BoundaryTheorySanity

universe u

/-! ### Evaluation into targets with only constant paths -/

section Evaluation

variable {n : ℕ} {A : SegalGamma ⥤ NUpleSimplicialSpace.{u} n}

/-- The evaluation functor at an object `p`, as a map of n-uple simplicial spaces, for
a target `B` whose cells have only constant paths: its components, natural up to homotopy in
general, are then natural. -/
def evalMap (B : SegalGamma ⥤ NUpleSimplicialSpace.{u} n)
    (hB : ∀ k, HasConstantPaths ((B.obj (1 : ℕ)).obj k)) (p : (A.obj (1 : ℕ)).Obj) :
    symmMonoidalFun A B ⟶ B.obj (1 : ℕ) where
  app k := coherentNat.component (symmMonoidalFun.eval B p) k
  naturality k k' f := by
    obtain ⟨H, h0, h1⟩ := MonoidalFunSanity.component_eval_homotopy B p f
    rw [← h0, ← h1]
    have h := (hB k').lift_const_comp_eq ((β_ _ _).hom ≫ H)
      (SSet.stdSimplex.obj₀Equiv.symm 1) (SSet.stdSimplex.obj₀Equiv.symm 0)
    rw [← Category.assoc, ← Category.assoc, lift_braiding_hom, lift_braiding_hom] at h
    exact h

/-- Equivalent symmetric monoidal functors, with values in a target whose cells have only
constant paths, take equivalent values at every object. -/
theorem isEquivalentObj_evalObj_of_hasConstantPaths {B : SegalGamma ⥤ NUpleSimplicialSpace.{u} n}
    (hB : ∀ k, HasConstantPaths ((B.obj (1 : ℕ)).obj k)) {Z Z' : (symmMonoidalFun A B).Obj}
    (h : IsEquivalentObj (symmMonoidalFun A B) Z Z') (p : (A.obj (1 : ℕ)).Obj) :
    IsEquivalentObj (B.obj (1 : ℕ)) ((symmMonoidalFun.evalObj B p).app (op ⦋0⦌) Z)
      ((symmMonoidalFun.evalObj B p).app (op ⦋0⦌) Z') :=
  IsEquivalentObj.map (evalMap B hB p) h

end Evaluation

/-! ### Boundary conditions and boundary theories -/

section Relation

variable {X : Type} [TopologicalSpace X] {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {E : X → Type} [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)]
  [TopologicalSpace (TotalSpace F E)] [∀ x, TopologicalSpace (E x)] [FiberBundle F E]
  [VectorBundle ℝ F E] {n d : ℕ} {B : SegalGamma ⥤ NUpleSimplicialSpace.{0} d}

/-- A boundary theory of `Z` in the strict sense, a symmetric monoidal functor on the bordisms
with coloured boundary whose composite with the inclusion is `Z` itself, is a boundary
condition for `Z`. -/
theorem isDBrane_of_isBoundaryTheory (hB : IsSymmetricMonoidalComplete B)
    {Zb : (symmMonoidalFun (PBordStrBdryGamma F E n d) B).Obj}
    {Z : (symmMonoidalFun (PBordStrGamma F E n d) B).Obj} (h : IsBoundaryTheory Zb Z) :
    IsDBrane Zb Z :=
  ⟨hB, IsBoundaryTheory.isEquivalentObj h⟩

/-- The boundary conditions for `Z` are the boundary theories, in the strict sense, of the
field theories equivalent to `Z`. -/
theorem isDBrane_iff_exists_isBoundaryTheory (hB : IsSymmetricMonoidalComplete B)
    {Zb : (symmMonoidalFun (PBordStrBdryGamma F E n d) B).Obj}
    {Z : (symmMonoidalFun (PBordStrGamma F E n d) B).Obj} :
    IsDBrane Zb Z ↔ ∃ Z' : (symmMonoidalFun (PBordStrGamma F E n d) B).Obj,
      IsBoundaryTheory Zb Z' ∧
        IsEquivalentObj (symmMonoidalFun (PBordStrGamma F E n d) B) Z' Z := by
  constructor
  · intro h
    exact ⟨_, isBoundaryTheory_objMap_precomp Zb, h.2⟩
  · rintro ⟨Z', h1, h2⟩
    obtain rfl : objMap (symmMonoidalFun.precomp (PBordStrBdryGamma.inclusion F E n d) B) Zb =
      Z' := h1
    exact ⟨hB, h2⟩

/-- Every symmetric monoidal functor on the bordisms with coloured boundary is a boundary
condition for its restriction to the bordisms without coloured boundary. -/
theorem isDBrane_objMap_precomp (hB : IsSymmetricMonoidalComplete B)
    (Zb : (symmMonoidalFun (PBordStrBdryGamma F E n d) B).Obj) :
    IsDBrane Zb
      (objMap (symmMonoidalFun.precomp (PBordStrBdryGamma.inclusion F E n d) B) Zb) :=
  ⟨hB, IsEquivalentObj.refl _ _⟩

/-- The functor of a natural transformation `G` on the bordisms with coloured boundary is a
boundary condition for the functor of the composite of the inclusion and `G`. -/
theorem isDBrane_ofNatTrans (hB : IsSymmetricMonoidalComplete B) (G : PBordStrBdryGamma F E n d ⟶ B) :
    IsDBrane (symmMonoidalFun.ofNatTrans G)
      (symmMonoidalFun.ofNatTrans (PBordStrBdryGamma.inclusion F E n d ≫ G)) :=
  isDBrane_of_isBoundaryTheory hB (isBoundaryTheory_ofNatTrans G)

/-- The field theory of a boundary condition is equivalent to the restriction of the boundary
condition: the relation read from the side of the field theory. -/
theorem IsDBrane.isEquivalentObj_objMap_precomp
    {Zb : (symmMonoidalFun (PBordStrBdryGamma F E n d) B).Obj}
    {Z : (symmMonoidalFun (PBordStrGamma F E n d) B).Obj} (h : IsDBrane Zb Z) :
    IsEquivalentObj (symmMonoidalFun (PBordStrGamma F E n d) B) Z
      (objMap (symmMonoidalFun.precomp (PBordStrBdryGamma.inclusion F E n d) B) Zb) :=
  IsEquivalentObj.symm h.2

/-- Values. For a target whose cells have only constant paths, a boundary condition for `Z`
takes at a bordism without coloured boundary, an object `x` of the structured bordisms
regarded as a bordism with coloured boundary, a value equivalent to the value of `Z` at
`x`.  The hypothesis on the target is one of the test, not of the notion: the evaluation at an
object is natural in the functor only up to homotopy, and for such a target it is a map of
d-uple simplicial spaces, which carries equivalent functors to equivalent values. -/
theorem IsDBrane.isEquivalentObj_evalObj
    (hB : ∀ k, HasConstantPaths ((B.obj (1 : ℕ)).obj k))
    {Zb : (symmMonoidalFun (PBordStrBdryGamma F E n d) B).Obj}
    {Z : (symmMonoidalFun (PBordStrGamma F E n d) B).Obj} (h : IsDBrane Zb Z)
    (x : NUpleSimplicialSpace.Obj ((PBordStrGamma F E n d).obj (1 : ℕ))) :
    IsEquivalentObj (B.obj (1 : ℕ))
      ((symmMonoidalFun.evalObj B
        (objMap ((PBordStrBdryGamma.inclusion F E n d).app (1 : ℕ)) x)).app (op ⦋0⦌) Zb)
      ((symmMonoidalFun.evalObj B x).app (op ⦋0⦌) Z) := by
  have h1 := isEquivalentObj_evalObj_of_hasConstantPaths hB h.2 x
  rwa [evalObj_objMap_precomp] at h1

end Relation

section NoDirection

variable {X : Type} [TopologicalSpace X] {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {E : X → Type} [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)]
  [TopologicalSpace (TotalSpace F E)] [∀ x, TopologicalSpace (E x)] [FiberBundle F E]
  [VectorBundle ℝ F E] {n : ℕ} {B : SegalGamma ⥤ NUpleSimplicialSpace.{0} 0}

/-- With no direction, where the symmetric monoidal functors form a space: a boundary condition
for `Z` is a functor on the manifolds with coloured boundary whose restriction lies in the
path component of `Z`. -/
theorem isDBrane_zero_iff (hB : IsSymmetricMonoidalComplete B)
    {Zb : (symmMonoidalFun (PBordStrBdryGamma F E n 0) B).Obj}
    {Z : (symmMonoidalFun (PBordStrGamma F E n 0) B).Obj} :
    IsDBrane Zb Z ↔
      SSet.π₀.mk (X := (symmMonoidalFun (PBordStrGamma F E n 0) B).core)
          (objMap (symmMonoidalFun.precomp (PBordStrBdryGamma.inclusion F E n 0) B) Zb) =
        SSet.π₀.mk Z :=
  and_iff_right hB

/-- Values, with no direction and any target: a boundary condition for `Z` takes at a manifold
without coloured boundary a value in the path component of the value of `Z`. -/
theorem IsDBrane.π₀_mk_evalObj_eq
    {Zb : (symmMonoidalFun (PBordStrBdryGamma F E n 0) B).Obj}
    {Z : (symmMonoidalFun (PBordStrGamma F E n 0) B).Obj} (h : IsDBrane Zb Z)
    (x : NUpleSimplicialSpace.Obj ((PBordStrGamma F E n 0).obj (1 : ℕ))) :
    SSet.π₀.mk (X := (B.obj (1 : ℕ)).core) ((symmMonoidalFun.evalObj B
        (objMap ((PBordStrBdryGamma.inclusion F E n 0).app (1 : ℕ)) x)).app (op ⦋0⦌) Zb) =
      SSet.π₀.mk ((symmMonoidalFun.evalObj B x).app (op ⦋0⦌) Z) := by
  have h1 := congrArg (SSet.mapπ₀ (symmMonoidalFun.evalObj B x)) ((isDBrane_zero_iff h.1).1 h)
  have h2 := (SSet.mapπ₀_mk _ _).symm.trans (h1.trans (SSet.mapπ₀_mk _ _))
  rwa [evalObj_objMap_precomp] at h2

end NoDirection

/-! ### The target is a symmetric monoidal higher category -/

/-- Non-example: the target matters.  For the oriented compact curves and the
discrete space of the truth values, constant in Segal's category and so no symmetric monoidal
category, the functor constant at `true` is no boundary condition for the field theory
constant at `true`, though it restricts to it on the nose. -/
theorem not_isDBrane_constObj_bool :
    ¬ IsDBrane
      (symmMonoidalFun.constObj (PBordStrBdryGamma (EuclideanSpace ℝ (Fin 1))
        (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin 1))) 1 0) (K := discrete.obj Bool) true)
      (symmMonoidalFun.constObj (PBordStrGamma (EuclideanSpace ℝ (Fin 1))
        (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin 1))) 1 0) (K := discrete.obj Bool) true) := by
  intro h
  obtain ⟨u⟩ := (GammaCompleteSanity.isSymmetricMonoidalComplete_const_discrete_iff 0 Bool).1 h.1
  exact Bool.noConfusion ((u.uniq true).trans (u.uniq false).symm)

/-- Non-example: completeness of the target matters.  A commutative monoid whose preorder is not
antisymmetric is a symmetric monoidal Segal space that is not complete.  With values in it no
functor on the oriented compact curves with boundary is a boundary condition. -/
theorem not_isDBrane_orderedGamma (M : Type) [CommMonoid M] [Preorder M] [MulLeftMono M] (x y : M)
    (hxy : x ≤ y) (hyx : y ≤ x) (hne : x ≠ y)
    (Zb : (symmMonoidalFun (PBordStrBdryGamma (EuclideanSpace ℝ (Fin 1))
      (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin 1))) 1 1) (orderedGamma M)).Obj)
    (Z : (symmMonoidalFun (PBordStrGamma (EuclideanSpace ℝ (Fin 1))
      (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin 1))) 1 1) (orderedGamma M)).Obj) :
    ¬ IsDBrane Zb Z := fun h =>
  hne ((GammaCompleteSanity.isSymmetricMonoidalComplete_orderedGamma_iff M).1 h.1 x y hxy hyx)

/-! ### Up to equivalence -/

section Equivalence

/-- The category with two isomorphic objects `true` and `false` and exactly one morphism
between any two of them, constant in the direction of Segal's category, is through its
classification diagram a symmetric monoidal complete Segal space: every power of it is
equivalent to it, as both are equivalent to a point. -/
theorem isSymmetricMonoidalComplete_const_isoNerve_codiscrete :
    IsSymmetricMonoidalComplete ((Functor.const SegalGamma).obj
      (NUpleSimplicialSpace.ofSimplicial.obj (isoNerve (Codiscrete Bool)))) := by
  refine GammaCompleteSanity.isSymmetricMonoidalComplete_gammaNerve
    ((Functor.const SegalGamma).obj (Cat.of (Codiscrete Bool))) fun m => ?_
  refine @Functor.IsEquivalence.mk _ _ _ _ _ ⟨fun {a b} f g _ => ?_⟩
    ⟨fun {a b} f => ?_⟩ ⟨fun Y => ?_⟩
  · exact (@Unique.instSubsingleton _
      (Codiscrete.uniqueHom (show Codiscrete Bool from a) b)).elim f g
  · refine ⟨(Codiscrete.iso (show Codiscrete Bool from a) b).hom, funext fun i => ?_⟩
    exact (@Unique.instSubsingleton _
      (Codiscrete.uniqueHom (A := Bool) _ _)).elim _ _
  · exact ⟨(⟨true⟩ : Codiscrete Bool), ⟨Pi.isoMk fun _ => Codiscrete.iso _ _⟩⟩

/-- Equivalent objects give a boundary condition.  For a 1-uple simplicial space `N` whose
constant `Γ`-object is a symmetric monoidal complete Segal space, the functor on the bordisms
with coloured boundary that is constant at an object `x` is a boundary condition for the field
theory that is constant at `y` as soon as `x` and `y` are equivalent objects of `N`. -/
theorem isDBrane_constObjTrans_of_isEquivalentObj {X : Type} [TopologicalSpace X] {F : Type}
    [NormedAddCommGroup F] [NormedSpace ℝ F] {E : X → Type} [∀ x, AddCommGroup (E x)]
    [∀ x, Module ℝ (E x)] [TopologicalSpace (TotalSpace F E)] [∀ x, TopologicalSpace (E x)]
    [FiberBundle F E] [VectorBundle ℝ F E] {n : ℕ} (N : NUpleSimplicialSpace.{0} 1)
    (hN : IsSymmetricMonoidalComplete ((Functor.const SegalGamma).obj N)) {x y : N.Obj}
    (h : IsEquivalentObj N x y) :
    IsDBrane (symmMonoidalFun.ofNatTrans (constObjTrans (PBordStrBdryGamma F E n 1) N x))
      (symmMonoidalFun.ofNatTrans (constObjTrans (PBordStrGamma F E n 1) N y)) := by
  refine ⟨hN, ?_⟩
  rw [show objMap (symmMonoidalFun.precomp (PBordStrBdryGamma.inclusion F E n 1)
        ((Functor.const SegalGamma).obj N))
      (symmMonoidalFun.ofNatTrans (constObjTrans (PBordStrBdryGamma F E n 1) N x)) =
      symmMonoidalFun.ofNatTrans (constObjTrans (PBordStrGamma F E n 1) N x) from
    objMap_precomp_ofNatTrans _ _,
    ← symmMonoidalFun.objMap_constFunctorMap, ← symmMonoidalFun.objMap_constFunctorMap]
  exact IsEquivalentObj.map _ h

/-- Up to equivalence, with a target of the source's kind.  With values in the category with two
isomorphic objects, a symmetric monoidal complete Segal space, the functor on the oriented
one-dimensional bordisms with coloured boundary that is constant at `true` is a boundary
condition for the field theory that is constant at `false`. -/
theorem isDBrane_constObjTrans_codiscrete :
    IsDBrane
      (symmMonoidalFun.ofNatTrans (constObjTrans (PBordStrBdryGamma (EuclideanSpace ℝ (Fin 1))
        (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin 1))) 1 1)
        (NUpleSimplicialSpace.ofSimplicial.obj (isoNerve (Codiscrete Bool)))
        (isoNervePoint (⟨true⟩ : Codiscrete Bool))))
      (symmMonoidalFun.ofNatTrans (constObjTrans (PBordStrGamma (EuclideanSpace ℝ (Fin 1))
        (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin 1))) 1 1)
        (NUpleSimplicialSpace.ofSimplicial.obj (isoNerve (Codiscrete Bool)))
        (isoNervePoint (⟨false⟩ : Codiscrete Bool)))) := by
  exact isDBrane_constObjTrans_of_isEquivalentObj _
    isSymmetricMonoidalComplete_const_isoNerve_codiscrete
    ((isEquivalentObj_isoNervePoint_iff _ _).2 ⟨Codiscrete.iso _ _⟩)

/-- In this example the boundary condition is no boundary theory in the strict sense: its
restriction takes the value `true` at the empty bordism and the field theory the value
`false`. -/
theorem not_isBoundaryTheory_constObjTrans_codiscrete :
    ¬ IsBoundaryTheory
      (symmMonoidalFun.ofNatTrans (constObjTrans (PBordStrBdryGamma (EuclideanSpace ℝ (Fin 1))
        (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin 1))) 1 1)
        (NUpleSimplicialSpace.ofSimplicial.obj (isoNerve (Codiscrete Bool)))
        (isoNervePoint (⟨true⟩ : Codiscrete Bool))))
      (symmMonoidalFun.ofNatTrans (constObjTrans (PBordStrGamma (EuclideanSpace ℝ (Fin 1))
        (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin 1))) 1 1)
        (NUpleSimplicialSpace.ofSimplicial.obj (isoNerve (Codiscrete Bool)))
        (isoNervePoint (⟨false⟩ : Codiscrete Bool)))) := by
  intro h
  have h1 := (objMap_precomp_ofNatTrans _ _).symm.trans h
  have h2 := (symmMonoidalFun.evalAt_ofNatTrans_constObjTrans _ _ _
      (PBordStrGamma.emptyObj _ _ 1 1)).symm.trans
    ((congrArg (fun Z => (symmMonoidalFun.evalAt _ (op (zeroIndex 1))
      (PBordStrGamma.emptyObj _ _ 1 1)).app (op ⦋0⦌) Z) h1).trans
      (symmMonoidalFun.evalAt_ofNatTrans_constObjTrans _ _ _
        (PBordStrGamma.emptyObj _ _ 1 1)))
  exact Bool.noConfusion (congrArg Codiscrete.as (isoNervePoint_injective h2))

end Equivalence

/-! ### The setting of the source: a symmetric monoidal complete fold Segal space as target -/

section Complete

variable {X : Type} [TopologicalSpace X] {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {E : X → Type} [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)]
  [TopologicalSpace (TotalSpace F E)] [∀ x, TopologicalSpace (E x)] [FiberBundle F E]
  [VectorBundle ℝ F E] {n d : ℕ}

/-- Values, in the setting of the source.  Let the target `B` be a symmetric monoidal complete
d-fold Segal space whose cells have only constant paths, such as a commutative monoid or a
partially ordered commutative monoid.  A boundary condition for `Z` takes at every object `x`
without coloured boundary a value in the path component of the value of `Z` at `x`: the two
values are equivalent objects, and in a complete fold Segal space equivalent objects lie in one
path component of the space of objects.  Of the hypothesis on `B`, the completeness of the
value `B⟨1⟩` is what the proof uses. -/
theorem IsDBrane.π₀_mk_evalObj_eq_of_isSymmetricMonoidalComplete
    {B : SegalGamma ⥤ NUpleSimplicialSpace.{0} d} (hB : IsSymmetricMonoidalComplete B)
    (hc : ∀ k, HasConstantPaths ((B.obj (1 : ℕ)).obj k))
    {Zb : (symmMonoidalFun (PBordStrBdryGamma F E n d) B).Obj}
    {Z : (symmMonoidalFun (PBordStrGamma F E n d) B).Obj} (h : IsDBrane Zb Z)
    (x : NUpleSimplicialSpace.Obj ((PBordStrGamma F E n d).obj (1 : ℕ))) :
    SSet.π₀.mk (X := (B.obj (1 : ℕ)).core) ((symmMonoidalFun.evalObj B
        (objMap ((PBordStrBdryGamma.inclusion F E n d).app (1 : ℕ)) x)).app (op ⦋0⦌) Zb) =
      SSet.π₀.mk ((symmMonoidalFun.evalObj B x).app (op ⦋0⦌) Z) :=
  (isEquivalentObj_iff_of_isCompleteNFoldSegal (hB.2 _) _ _).1
    (IsDBrane.isEquivalentObj_evalObj hc h x)

/-- **The trivial boundary condition of the trivial field theory**, for every target `B` of
the source's kind and every object `u` of `B⟨0⟩`: the functor on the bordisms with coloured boundary that is constant
at the unit cells of `u` is a boundary condition for the field theory that is constant at the
unit cells of `u`. -/
theorem isDBrane_unitObj (B : SegalGamma ⥤ NUpleSimplicialSpace.{0} d)
    (hB : IsSymmetricMonoidalComplete B)
    (u : (B.obj (0 : ℕ)).Obj) :
    IsDBrane (symmMonoidalFun.unitObj (PBordStrBdryGamma F E n d) B u)
      (symmMonoidalFun.unitObj (PBordStrGamma F E n d) B u) := by
  have h := isDBrane_ofNatTrans hB (unitTransFrom (PBordStrBdryGamma F E n d) B u)
  rwa [comp_unitTransFrom] at h

variable (F E n) in
/-- Every symmetric monoidal complete d-fold Segal space `B` is the target of a field theory
with a boundary condition.  The space `B⟨0⟩` is weakly contractible, so that it has an object
`u`, and the trivial field theory and the trivial boundary condition at `u` take at every
object, also at the objects with non-empty coloured boundary, the unit object of `B` that is
the image of `u` in `B⟨1⟩`. -/
theorem exists_isDBrane_of_isSymmetricMonoidalComplete
    {B : SegalGamma ⥤ NUpleSimplicialSpace.{0} d} (hB : IsSymmetricMonoidalComplete B) :
    ∃ (u : (B.obj (0 : ℕ)).Obj) (Zb : (symmMonoidalFun (PBordStrBdryGamma F E n d) B).Obj)
      (Z : (symmMonoidalFun (PBordStrGamma F E n d) B).Obj), IsDBrane Zb Z ∧
        (∀ p, (symmMonoidalFun.evalObj B p).app (op ⦋0⦌) Zb = gammaBase B u (1 : ℕ)) ∧
        ∀ x, (symmMonoidalFun.evalObj B x).app (op ⦋0⦌) Z = gammaBase B u (1 : ℕ) := by
  have hw := GammaCompleteSanity.isWeakEquivalence_obj_zero_to_stdSimplex_zero hB
    (op (zeroIndex d)) (SSet.stdSimplex.isTerminalObj₀.from _)
  obtain ⟨c, -⟩ := hw.bijective_mapπ₀.2 (SSet.π₀.mk (SSet.stdSimplex.obj₀Equiv.symm 0))
  obtain ⟨u, -⟩ := SSet.π₀.mk_surjective c
  exact ⟨u, _, _, isDBrane_unitObj B hB u, TrivialTheorySanity.evalObj_unitObj _ B u,
    TrivialTheorySanity.evalObj_unitObj _ B u⟩

/-- **Example, in the setting of the source.**  A commutative monoid `M`, as a symmetric
monoidal d-fold category with only identity morphisms, is a symmetric monoidal complete d-fold
Segal space.  With values in it the trivial functor on the bordisms with coloured boundary is
a boundary condition for the trivial field theory, and it takes the value `0` at every object,
with or without coloured boundary. -/
theorem isDBrane_unitObj_monoidGamma (M : Type) [AddCommMonoid M] :
    IsSymmetricMonoidalComplete (monoidGamma d M) ∧
      IsDBrane
        (symmMonoidalFun.unitObj (PBordStrBdryGamma F E n d) (monoidGamma d M)
          fun i : Fin 0 => i.elim0)
        (symmMonoidalFun.unitObj (PBordStrGamma F E n d) (monoidGamma d M)
          fun i : Fin 0 => i.elim0) ∧
      ∀ p, (symmMonoidalFun.evalObj (monoidGamma d M) p).app (op ⦋0⦌)
        (symmMonoidalFun.unitObj (PBordStrBdryGamma F E n d) (monoidGamma d M)
          fun i : Fin 0 => i.elim0) = fun _ : Fin 1 => (0 : M) :=
  ⟨GammaCompleteSanity.isSymmetricMonoidalComplete_monoidGamma d M,
    isDBrane_unitObj _ (GammaCompleteSanity.isSymmetricMonoidalComplete_monoidGamma d M) _,
    fun p => TrivialTheorySanity.evalObj_eq_zero_of_isTrivialTheory_monoidGamma M
      (TrivialTheorySanity.isTrivialTheory_unitObj _ _ _) p⟩

/-- With values in a commutative monoid `M`, a boundary condition for `Z` takes at every
object `x` without coloured boundary the value of `Z` at `x`: the two values are equal elements
of `M`.  This rests on the completeness of the target. -/
theorem IsDBrane.evalObj_eq_of_monoidGamma (M : Type) [AddCommMonoid M]
    {Zb : (symmMonoidalFun (PBordStrBdryGamma F E n d) (monoidGamma d M)).Obj}
    {Z : (symmMonoidalFun (PBordStrGamma F E n d) (monoidGamma d M)).Obj} (h : IsDBrane Zb Z)
    (x : NUpleSimplicialSpace.Obj ((PBordStrGamma F E n d).obj (1 : ℕ))) :
    (symmMonoidalFun.evalObj (monoidGamma d M)
        (objMap ((PBordStrBdryGamma.inclusion F E n d).app (1 : ℕ)) x)).app (op ⦋0⦌) Zb =
      (symmMonoidalFun.evalObj (monoidGamma d M) x).app (op ⦋0⦌) Z :=
  (π₀DiscreteEquiv_mk _).symm.trans ((congrArg (π₀DiscreteEquiv (Fin 1 → M))
    (IsDBrane.π₀_mk_evalObj_eq_of_isSymmetricMonoidalComplete
      (GammaCompleteSanity.isSymmetricMonoidalComplete_monoidGamma d M)
      (fun _ => hasConstantPaths_discrete _) h x)).trans (π₀DiscreteEquiv_mk _))

/-- With values in a commutative monoid `M`, a boundary condition for the trivial field theory
takes the value `0` at every object without coloured boundary. -/
theorem IsDBrane.evalObj_eq_zero_of_unitObj (M : Type) [AddCommMonoid M]
    {Zb : (symmMonoidalFun (PBordStrBdryGamma F E n d) (monoidGamma d M)).Obj}
    (h : IsDBrane Zb (symmMonoidalFun.unitObj (PBordStrGamma F E n d) (monoidGamma d M)
      fun i : Fin 0 => i.elim0))
    (x : NUpleSimplicialSpace.Obj ((PBordStrGamma F E n d).obj (1 : ℕ))) :
    (symmMonoidalFun.evalObj (monoidGamma d M)
        (objMap ((PBordStrBdryGamma.inclusion F E n d).app (1 : ℕ)) x)).app (op ⦋0⦌) Zb =
      fun _ : Fin 1 => (0 : M) :=
  (IsDBrane.evalObj_eq_of_monoidGamma M h x).trans
    (TrivialTheorySanity.evalObj_eq_zero_of_isTrivialTheory_monoidGamma M
      (TrivialTheorySanity.isTrivialTheory_unitObj _ _ _) x)

/-- A target of the source's kind whose morphisms need not be identities.  A partially ordered
commutative monoid `M`, as a symmetric monoidal category with a morphism from `a` to `b`
exactly when `a ≤ b`, is a symmetric monoidal complete Segal space: the antisymmetry of the
order is its completeness.  With values in it, a boundary condition for `Z` takes at every
object `x` without coloured boundary the value of `Z` at `x`.  An instance is the monoid of
natural numbers under addition with its usual order. -/
theorem isSymmetricMonoidalComplete_orderedGamma_and_evalObj_eq (M : Type) [CommMonoid M]
    [PartialOrder M] [MulLeftMono M] :
    IsSymmetricMonoidalComplete (orderedGamma M) ∧
      ∀ (Zb : (symmMonoidalFun (PBordStrBdryGamma F E n 1) (orderedGamma M)).Obj)
        (Z : (symmMonoidalFun (PBordStrGamma F E n 1) (orderedGamma M)).Obj),
        IsDBrane Zb Z → ∀ x,
          (symmMonoidalFun.evalObj (orderedGamma M)
              (objMap ((PBordStrBdryGamma.inclusion F E n 1).app (1 : ℕ)) x)).app (op ⦋0⦌) Zb =
            (symmMonoidalFun.evalObj (orderedGamma M) x).app (op ⦋0⦌) Z := by
  have hB : IsSymmetricMonoidalComplete (orderedGamma M) :=
    (GammaCompleteSanity.isSymmetricMonoidalComplete_orderedGamma_iff M).2 fun _ _ => le_antisymm
  exact ⟨hB, fun _ _ h x => (π₀DiscreteEquiv_mk _).symm.trans ((congrArg (π₀DiscreteEquiv _)
    (IsDBrane.π₀_mk_evalObj_eq_of_isSymmetricMonoidalComplete hB
      (fun _ => hasConstantPaths_discrete _) h x)).trans (π₀DiscreteEquiv_mk _))⟩

/-- The functor that is constant at an object `x` of a 1-uple simplicial space takes the value
`x` at every object. -/
theorem evalObj_ofNatTrans_constObjTrans (A : SegalGamma ⥤ NUpleSimplicialSpace.{0} 1)
    (N : NUpleSimplicialSpace.{0} 1) (x : N.Obj) (p : (A.obj (1 : ℕ)).Obj) :
    (symmMonoidalFun.evalObj ((Functor.const SegalGamma).obj N) p).app (op ⦋0⦌)
      (symmMonoidalFun.ofNatTrans (constObjTrans A N x)) = x := by
  rw [MonoidalFunSanity.evalObj_eq_evalAt]
  exact symmMonoidalFun.evalAt_ofNatTrans_constObjTrans A N x p

end Complete

/-! ### The setting of the source: the theory that tells whether a manifold is empty -/

section Nonempty

variable {X : Type} [TopologicalSpace X] {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {E : X → Type} [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)]
  [TopologicalSpace (TotalSpace F E)] [∀ x, TopologicalSpace (E x)] [FiberBundle F E]
  [VectorBundle ℝ F E] {n : ℕ} {M : Type} [AddCommMonoid M]

open Classical in
/-- **A boundary condition in the setting of the source that is not constant.**  With no
direction the bordisms are the closed manifolds of dimension `n` with an `(X, E)`-structure and
the bordisms with coloured boundary are the compact manifolds with boundary.  The target is a
commutative monoid `M`, the symmetric monoidal complete Segal space `monoidGamma 0 M` of the
tests above, and `c` is an idempotent element of `M`.  The functor that sends a manifold with
boundary to `c` when it is not empty and to `0` when it is empty, whether its boundary is empty
or not, is a boundary condition for the field theory given by `c` on the closed manifolds. -/
theorem isDBrane_nonemptyTrans (c : M) (hc : c + c = c) :
    (gammaConst 0).obj (AddCommMonCat.of M) = monoidGamma 0 M ∧
      IsSymmetricMonoidalComplete ((gammaConst 0).obj (AddCommMonCat.of M)) ∧
      IsDBrane (symmMonoidalFun.ofNatTrans (PBordStrBdryGamma.nonemptyTrans F E n c hc))
        (symmMonoidalFun.ofNatTrans (PBordStrGamma.nonemptyTrans F E n c hc)) ∧
      ∀ p : NUpleSimplicialSpace.Obj ((PBordStrBdryGamma F E n 0).obj (1 : ℕ)),
        (symmMonoidalFun.evalObj _ p).app (op ⦋0⦌)
            (symmMonoidalFun.ofNatTrans (PBordStrBdryGamma.nonemptyTrans F E n c hc)) =
          fun _ : Fin 1 => if (p.1.2 0).Nonempty then c else 0 := by
  refine ⟨rfl, SymmMonoidalFunctorSanity.isSymmetricMonoidalComplete_gammaConst 0 M, ?_,
    fun p => ?_⟩
  · rw [← PBordStrBdryGamma.inclusion_comp_nonemptyTrans]
    exact isDBrane_ofNatTrans (SymmMonoidalFunctorSanity.isSymmetricMonoidalComplete_gammaConst 0 M) _
  · refine (MonoidalFunSanity.evalObj_ofNatTrans _ p).trans (funext fun j => ?_)
    rw [Subsingleton.elim j 0]
    rfl

open Classical in
/-- **The field theory of this boundary condition** sends a closed manifold to `c` when it is
not empty and to `0` when it is empty. -/
theorem isDBrane_nonemptyTrans_evalObj (c : M) (hc : c + c = c) :
    IsDBrane (symmMonoidalFun.ofNatTrans (PBordStrBdryGamma.nonemptyTrans F E n c hc))
        (symmMonoidalFun.ofNatTrans (PBordStrGamma.nonemptyTrans F E n c hc)) ∧
      ∀ x : NUpleSimplicialSpace.Obj ((PBordStrGamma F E n 0).obj (1 : ℕ)),
        (symmMonoidalFun.evalObj _ x).app (op ⦋0⦌)
            (symmMonoidalFun.ofNatTrans (PBordStrGamma.nonemptyTrans F E n c hc)) =
          fun _ : Fin 1 => if (x.1.2 0).Nonempty then c else 0 := by
  refine ⟨(isDBrane_nonemptyTrans c hc).2.2.1, fun x => ?_⟩
  refine (MonoidalFunSanity.evalObj_ofNatTrans _ x).trans (funext fun j => ?_)
  rw [Subsingleton.elim j 0]
  rfl

/-- **The boundary condition determines the field theory.**  For idempotent elements `c` and
`c'` of a commutative monoid and a closed manifold `x` that is not empty, the functor on the
manifolds with boundary given by `c` is a boundary condition for the field theory given by `c'`
exactly when `c = c'`: the values at `x` tell the two apart. -/
theorem isDBrane_nonemptyTrans_iff (c c' : M) (hc : c + c = c) (hc' : c' + c' = c')
    (x : NUpleSimplicialSpace.Obj ((PBordStrGamma F E n 0).obj (1 : ℕ)))
    (hx : (x.1.2 0).Nonempty) :
    IsDBrane (symmMonoidalFun.ofNatTrans (PBordStrBdryGamma.nonemptyTrans F E n c hc))
        (symmMonoidalFun.ofNatTrans (PBordStrGamma.nonemptyTrans F E n c' hc')) ↔ c = c' := by
  constructor
  · intro h
    have h0 : IsEquivalentObj (symmMonoidalFun (PBordStrGamma F E n 0) _)
        (symmMonoidalFun.ofNatTrans (PBordStrBdryGamma.inclusion F E n 0 ≫
          PBordStrBdryGamma.nonemptyTrans F E n c hc))
        (symmMonoidalFun.ofNatTrans (PBordStrGamma.nonemptyTrans F E n c' hc')) := by
      rw [← symmMonoidalFun.objMap_precomp_ofNatTrans]
      exact h.2
    have h1 := congrFun (symmMonoidalFun.app_eq_of_isEquivalentObj_ofNatTrans h0 x) 0
    have h4 : nonemptyTuple c (StableStrTuple.toBdry x).1.2 0 = c :=
      if_pos (Set.image_nonempty.2 hx)
    have h5 : nonemptyTuple c' x.1.2 0 = c' := if_pos hx
    exact h4.symm.trans (h1.trans h5)
  · rintro rfl
    exact (isDBrane_nonemptyTrans c hc).2.2.1

/-- **A boundary condition of one theory is none of the trivial theory.**  With values in a
commutative monoid the functor of the zero map is the trivial field theory, constant at the
unit object `0`.  For an idempotent element `c ≠ 0` and a closed manifold `x` that is not
empty, the functor on the manifolds with boundary given by `c` is no boundary condition for
the trivial field theory. -/
theorem not_isDBrane_nonemptyTrans_zeroTrans (c : M) (hc : c + c = c) (hc0 : c ≠ 0)
    (x : NUpleSimplicialSpace.Obj ((PBordStrGamma F E n 0).obj (1 : ℕ)))
    (hx : (x.1.2 0).Nonempty) :
    symmMonoidalFun.ofNatTrans (gammaMonoid.zeroTrans (PBordStrGamma F E n 0)
          ((Functor.const _).obj (AddCommMonCat.of M))) =
        symmMonoidalFun.unitObj (PBordStrGamma F E n 0) (monoidGamma 0 M)
          (fun i : Fin 0 => i.elim0) ∧
      ¬ IsDBrane (symmMonoidalFun.ofNatTrans (PBordStrBdryGamma.nonemptyTrans F E n c hc))
        (symmMonoidalFun.ofNatTrans (gammaMonoid.zeroTrans (PBordStrGamma F E n 0)
          ((Functor.const _).obj (AddCommMonCat.of M)))) := by
  refine ⟨(TrivialTheorySanity.existsUnique_isTrivialTheory_monoidGamma _ M).unique
    (TrivialTheorySanity.isTrivialTheory_zeroTrans _ _)
    (TrivialTheorySanity.isTrivialTheory_unitObj _ _ _), ?_⟩
  rw [← PBordStrGamma.nonemptyTrans_zero]
  exact fun h => hc0 ((isDBrane_nonemptyTrans_iff c 0 hc (add_zero 0) x hx).1 h)

/-- **The side of the hyperplane matters, the amount of the shift does not.**  For an idempotent
element `c ≠ 0` and a closed manifold `x` that is not empty, the boundary condition given by `c`
is a boundary condition for its restriction along the map that shifts the closed manifolds by
`a ≠ 0` exactly when `a` is positive: along every positive shift, not only the shift by `1` of
the inclusion, it restricts to the field theory given by `c`, and along a negative shift, which
moves the closed manifolds out of the half-space, it restricts to the trivial theory. -/
theorem isDBrane_objMap_precomp_inclusionAt_iff (c : M) (hc : c + c = c) (hc0 : c ≠ 0)
    (x : NUpleSimplicialSpace.Obj ((PBordStrGamma F E n 0).obj (1 : ℕ)))
    (hx : (x.1.2 0).Nonempty) {a : ℝ} (ha : a ≠ 0) :
    IsDBrane (symmMonoidalFun.ofNatTrans (PBordStrBdryGamma.nonemptyTrans F E n c hc))
        (objMap (symmMonoidalFun.precomp (PBordStrBdryGamma.inclusionAt F E n 0 a ha) _)
          (symmMonoidalFun.ofNatTrans (PBordStrBdryGamma.nonemptyTrans F E n c hc))) ↔
      0 < a := by
  rw [symmMonoidalFun.objMap_precomp_ofNatTrans]
  constructor
  · intro h
    by_contra hneg
    have ha' : a < 0 := lt_of_le_of_ne (not_lt.1 hneg) ha
    rw [PBordStrBdryGamma.inclusionAt_comp_nonemptyTrans_of_neg F E n c hc ha'] at h
    exact (not_isDBrane_nonemptyTrans_zeroTrans c hc hc0 x hx).2 h
  · intro hpos
    rw [PBordStrBdryGamma.inclusionAt_comp_nonemptyTrans_of_pos F E n c hc hpos]
    exact (isDBrane_nonemptyTrans c hc).2.2.1

end Nonempty

/-- The framed point, a closed framed manifold of dimension zero, is not empty. -/
theorem nonempty_point_zero : ((PBordFrGamma.point 0).1.2 0).Nonempty :=
  ⟨(((0, 0, ExtSimplex.vertex 0), (0, 0)), ⟨PUnit.unit, WithLp.toLp 2 0⟩),
    (PBordFrGamma.mem_point_graph 0 _).2 ⟨rfl, fun i => i.elim0, rfl, rfl⟩⟩

/-- **Example: framed points and the extended natural numbers.**  On the framed manifolds of
dimension zero, the finite sets of framed points, with values in the extended natural numbers
under addition, a symmetric monoidal complete Segal space, the functor on the manifolds with
coloured boundary that sends a set of points to `⊤` when it is not empty and to `0` when it is
empty is a boundary condition for the field theory that does the same, whose value at the
point is `⊤`. -/
theorem isDBrane_nonemptyTrans_top :
    IsSymmetricMonoidalComplete ((gammaConst 0).obj (AddCommMonCat.of ℕ∞)) ∧
      IsDBrane
        (symmMonoidalFun.ofNatTrans (PBordStrBdryGamma.nonemptyTrans (EuclideanSpace ℝ (Fin 0))
          (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin 0))) 0 (⊤ : ℕ∞) (top_add ⊤)))
        (symmMonoidalFun.ofNatTrans (PBordStrGamma.nonemptyTrans (EuclideanSpace ℝ (Fin 0))
          (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin 0))) 0 (⊤ : ℕ∞) (top_add ⊤))) ∧
      (symmMonoidalFun.evalObj _ (PBordFrGamma.point 0)).app (op ⦋0⦌)
          (symmMonoidalFun.ofNatTrans (PBordStrGamma.nonemptyTrans (EuclideanSpace ℝ (Fin 0))
            (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin 0))) 0 (⊤ : ℕ∞) (top_add ⊤))) =
        fun _ : Fin 1 => (⊤ : ℕ∞) :=
  ⟨SymmMonoidalFunctorSanity.isSymmetricMonoidalComplete_gammaConst 0 ℕ∞,
    (isDBrane_nonemptyTrans ⊤ (top_add ⊤)).2.2.1,
    ((isDBrane_nonemptyTrans_evalObj ⊤ (top_add ⊤)).2 (PBordFrGamma.point 0)).trans
      (funext fun _ => if_pos nonempty_point_zero)⟩

/-- **The case of the source in dimension zero.**  For `d = n = 0` the classifying space
`BO(0)` is a point and its tautological bundle has rank zero, so a structure is no datum and
the bordisms are the finite sets of points.  With values in a commutative monoid, a symmetric
monoidal `(∞, 0)`-category, every symmetric monoidal functor on them with coloured boundary is
a boundary condition for a field theory, the value at every closed manifold is that of the
boundary condition, and so two theories with one boundary condition have the same values. -/
theorem isDBrane_source_dim_zero (M : Type) [AddCommMonoid M]
    (Zb : (symmMonoidalFun (PBordStrBdryGamma (EuclideanSpace ℝ (Fin 0))
      (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin 0))) 0 0) (monoidGamma 0 M)).Obj) :
    (∃ Z, IsDBrane Zb Z) ∧
      ∀ Z Z', IsDBrane Zb Z → IsDBrane Zb Z' → ∀ x,
        (symmMonoidalFun.evalObj (monoidGamma 0 M) x).app (op ⦋0⦌) Z =
          (symmMonoidalFun.evalObj (monoidGamma 0 M) x).app (op ⦋0⦌) Z' :=
  ⟨⟨_, isDBrane_objMap_precomp
      (GammaCompleteSanity.isSymmetricMonoidalComplete_monoidGamma 0 M) Zb⟩,
    fun _ _ h h' x => (IsDBrane.evalObj_eq_of_monoidGamma M h x).symm.trans
      (IsDBrane.evalObj_eq_of_monoidGamma M h' x)⟩

/-- **Non-example: framed points and the trivial theory.**  With values in the extended natural
numbers, the functor on the framed manifolds of dimension zero with coloured boundary that
sends a set of points to `⊤` when it is not empty is no boundary condition for the trivial
theory, the functor of the zero map: at the point the one has the value `⊤` and the other the
value `0`. -/
theorem not_isDBrane_nonemptyTrans_top_zeroTrans :
    ¬ IsDBrane
        (symmMonoidalFun.ofNatTrans (PBordStrBdryGamma.nonemptyTrans (EuclideanSpace ℝ (Fin 0))
          (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin 0))) 0 (⊤ : ℕ∞) (top_add ⊤)))
        (symmMonoidalFun.ofNatTrans (gammaMonoid.zeroTrans
          (PBordStrGamma (EuclideanSpace ℝ (Fin 0))
            (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin 0))) 0 0)
          ((Functor.const _).obj (AddCommMonCat.of ℕ∞)))) :=
  (not_isDBrane_nonemptyTrans_zeroTrans ⊤ (top_add ⊤) ENat.top_ne_zero (PBordFrGamma.point 0)
    nonempty_point_zero).2

/-- **Example: the half of the framed circle.**  On the framed manifolds of dimension one, with
values in the extended natural numbers, the functor that sends a compact curve with coloured
boundary to `⊤` when it is not empty is a boundary condition for the field theory that does the
same on the closed curves.  It assigns an invariant to a manifold with non-empty boundary: at
the half of the closed framed circle, whose coloured boundary consists of the two points
`(0, 1)` and `(0, -1)`, its value is `⊤`. -/
theorem isDBrane_nonemptyTrans_half_circle :
    IsDBrane
        (symmMonoidalFun.ofNatTrans (PBordStrBdryGamma.nonemptyTrans (EuclideanSpace ℝ (Fin 1))
          (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin 1))) 1 (⊤ : ℕ∞) (top_add ⊤)))
        (symmMonoidalFun.ofNatTrans (PBordStrGamma.nonemptyTrans (EuclideanSpace ℝ (Fin 1))
          (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin 1))) 1 (⊤ : ℕ∞) (top_add ⊤))) ∧
      GraphInf.support (EuclideanSpace ℝ (Fin 1))
          (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin 1)))
          (StableBdryTuple.colouredBoundary PBordStrBdryGamma.halfClosedCircle 0) =
        {(closedPlanePoint 0 1).toInf, (closedPlanePoint 0 (-1)).toInf} ∧
      (symmMonoidalFun.evalObj _ PBordStrBdryGamma.halfClosedCircle).app (op ⦋0⦌)
          (symmMonoidalFun.ofNatTrans (PBordStrBdryGamma.nonemptyTrans
            (EuclideanSpace ℝ (Fin 1)) (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin 1))) 1
            (⊤ : ℕ∞) (top_add ⊤))) =
        fun _ : Fin 1 => (⊤ : ℕ∞) :=
  ⟨(isDBrane_nonemptyTrans ⊤ (top_add ⊤)).2.2.1,
    PBordStrBdryGamma.support_colouredBoundary_halfClosedCircle,
    ((isDBrane_nonemptyTrans ⊤ (top_add ⊤)).2.2.2 PBordStrBdryGamma.halfClosedCircle).trans
      (funext fun _ => if_pos PBordStrBdryGamma.halfClosedCircle_nonempty)⟩

/-- **Non-example: framed curves and the trivial theory.**  With values in the extended natural
numbers, the functor on the compact framed curves with coloured boundary that sends a curve to
`⊤` when it is not empty is no boundary condition for the trivial theory, the functor of the
zero map: at the closed framed circle the one has the value `⊤` and the other the value `0`. -/
theorem not_isDBrane_nonemptyTrans_top_zeroTrans_circle :
    ¬ IsDBrane
        (symmMonoidalFun.ofNatTrans (PBordStrBdryGamma.nonemptyTrans (EuclideanSpace ℝ (Fin 1))
          (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin 1))) 1 (⊤ : ℕ∞) (top_add ⊤)))
        (symmMonoidalFun.ofNatTrans (gammaMonoid.zeroTrans
          (PBordStrGamma (EuclideanSpace ℝ (Fin 1))
            (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin 1))) 1 0)
          ((Functor.const _).obj (AddCommMonCat.of ℕ∞)))) :=
  (not_isDBrane_nonemptyTrans_zeroTrans ⊤ (top_add ⊤) ENat.top_ne_zero PBordFrGamma.closedCircle
    PBordFrGamma.closedCircle_nonempty).2

end DBraneSanity

end HigherBord
