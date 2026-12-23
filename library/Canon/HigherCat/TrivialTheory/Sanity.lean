import Canon.HigherCat.TrivialTheory
import Canon.Bordism.Higher.PointEvaluation.Sanity
import Canon.CobordismLurie.FunctorMaps.Sanity
import Canon.HigherCat.InvertibleTheory
import Canon.HigherCat.JLoop
import Canon.Lemmas.Bordism.Higher.PointCountTheory
import Canon.Lemmas.Checks.FunctorSpace.Complete
import Canon.Lemmas.CobordismLurie.FullyDualizableAction.Indiscrete
import Canon.Lemmas.HigherCat.DiscreteNerveComplete
import Canon.Lemmas.HigherCat.InvertibleComponent
import Canon.Lemmas.HigherCat.UnitCell

/-!
# Tests for trivial field theories

The point is the terminal functor from Segal's category to n-uple simplicial spaces and it is
symmetric monoidal.  A natural transformation from the point to `C` is the same as an object `u`
of `C⟨0⟩`, so that the trivial functors from `A` to `C` are exactly the functors equivalent to
`symmMonoidalFun.unitObj A C u`, constant at the unit cells of such a `u`.

The functor `symmMonoidalFun.unitObj A C u` sends every object of `A⟨1⟩` to one and the same unit
object of `C`, the image of an object of `C⟨0⟩` under `⟨0⟩ ⟶ ⟨1⟩`, and every cell of multi-index
`k` to the degenerate cell on that unit object; in particular every `i`-morphism goes to the
identity of dimension `i` of the unit.  When the values of `C` are complete, a functor is trivial
exactly when it lies in the path component of such a constant functor, and its values lie in the
path components of these cells.  Trivial functors are stable under composition with natural
transformations on either side.

The choice of the unit does not matter: objects of `C⟨0⟩` joined by an edge give trivial functors
joined by an edge, and for a symmetric monoidal complete `C`, where `C⟨0⟩` is weakly contractible,
the trivial functors are the functors of one path component of the space of symmetric monoidal
functors, and that component is not empty.

A trivial functor is an invertible theory: the unit object is its own inverse for the monoidal
product and the identities of the unit are invertible morphisms.

Examples.  With values in a commutative monoid there is exactly one trivial functor, and it
sends every object to `0`; it is the zero map.  Every functor with values in the point is
trivial, among them the framed field theory with values in the point.  For framed bordisms a
trivial field theory takes a unit object as its value at the point, and with values in the
structured bordisms themselves the trivial field theory at the empty family sends every object to
the empty bordism.  The constant functors to a constant target are trivial.  With values in an
indiscrete category every functor is trivial, and so is its identity functor, which is equivalent
to a constant functor though it equals none.

Non-examples.  The identity functor is not trivial for the commutative monoid of natural numbers,
for the constant functor at a discrete space with two points, for the framed points, and for the
constant functor at the nerve of the monoid of natural numbers with discrete levels, which has
only one object, so that its identity functor does send every object to a unit object.
-/

namespace HigherCat

namespace TrivialTheorySanity

universe u

open CategoryTheory Simplicial Opposite Limits MonoidalCategory CartesianMonoidalCategory
  NUpleSimplicialSpace TensorCat

variable {n : ℕ}

/-! ### The point -/

/-- Any two natural transformations to the point are equal. -/
theorem hom_pointGamma_ext {A : SegalGamma ⥤ NUpleSimplicialSpace.{u} n}
    (f g : A ⟶ pointGamma n) : f = g := by
  ext m k : 4
  exact SSet.stdSimplex.isTerminalObj₀.hom_ext _ _

/-- The point is a terminal object of the category of functors from Segal's category to n-uple
simplicial spaces. -/
theorem nonempty_isTerminal_pointGamma (n : ℕ) : Nonempty (IsTerminal (pointGamma.{u} n)) :=
  ⟨IsTerminal.ofUniqueHom (fun A => toPointGamma A) fun _ _ => hom_pointGamma_ext _ _⟩

/-- The point is a symmetric monoidal n-fold Segal space. -/
theorem isSymmetricMonoidal_pointGamma (n : ℕ) : IsSymmetricMonoidal (pointGamma.{u} n) := by
  have hK : SSet.KanComplex (Δ[0] : SSet.{u}) := kanComplex_stdSimplex_zero
  refine ⟨fun m => isNFoldSegal_const n _, fun m k => ?_⟩
  have : IsIso (Pi.lift fun β : Fin m =>
      ((pointGamma.{u} n).map (SegalGamma.segalMorphism m β)).app k) :=
    ⟨SSet.stdSimplex.isTerminalObj₀.from _, SSet.stdSimplex.isTerminalObj₀.hom_ext _ _,
      Pi.hom_ext _ _ fun β => SSet.stdSimplex.isTerminalObj₀.hom_ext _ _⟩
  exact isWeakEquivalence_of_isIso _

/-- The natural transformation to the point absorbs every natural transformation before it. -/
theorem comp_toPointGamma {A A' : SegalGamma ⥤ NUpleSimplicialSpace.{u} n} (H : A' ⟶ A) :
    H ≫ toPointGamma A = toPointGamma A' :=
  hom_pointGamma_ext _ _

/-! ### Natural transformations from the point are units -/

/-- A natural transformation from the point to `C` is the one that is constant at the unit
cells of an object of `C⟨0⟩`: the value of the transformation at `⟨0⟩`. -/
theorem exists_eq_unitTransFrom {C : SegalGamma ⥤ NUpleSimplicialSpace.{u} n}
    (F : pointGamma n ⟶ C) : ∃ u : (C.obj (0 : ℕ)).Obj, F = unitTransFrom (pointGamma n) C u :=
  ⟨objMap (F.app (0 : ℕ)) (SSet.yonedaEquiv (𝟙 Δ[0])), by
    have h : 𝟙 (pointGamma.{u} n) =
        unitTransFrom (pointGamma n) (pointGamma n) (SSet.yonedaEquiv (𝟙 Δ[0])) :=
      hom_pointGamma_ext _ _
    rw [← unitTransFrom_comp, ← h, Category.id_comp]⟩

/-- The composite of the transformation to the point with one from the point to `C` gives the
functor that is constant at the unit cells of some object of `C⟨0⟩`. -/
theorem exists_ofNatTrans_eq_unitObj (A : SegalGamma ⥤ NUpleSimplicialSpace.{u} n)
    {C : SegalGamma ⥤ NUpleSimplicialSpace.{u} n} (F : pointGamma n ⟶ C) :
    ∃ u : (C.obj (0 : ℕ)).Obj,
      symmMonoidalFun.ofNatTrans (toPointGamma A ≫ F) = symmMonoidalFun.unitObj A C u := by
  obtain ⟨u, rfl⟩ := exists_eq_unitTransFrom F
  exact ⟨u, congrArg symmMonoidalFun.ofNatTrans (comp_unitTransFrom _ C u)⟩

/-- The symmetric monoidal functor `Z` is trivial exactly when it is equivalent to the functor
that is constant at the unit cells of some object of `C⟨0⟩`. -/
theorem isTrivialTheory_iff {A C : SegalGamma ⥤ NUpleSimplicialSpace.{u} n}
    (Z : (symmMonoidalFun A C).Obj) :
    symmMonoidalFun.IsTrivialTheory Z ↔
      ∃ u : (C.obj (0 : ℕ)).Obj,
        IsEquivalentObj (symmMonoidalFun A C) Z (symmMonoidalFun.unitObj A C u) := by
  constructor
  · rintro ⟨F, h⟩
    obtain ⟨u, hu⟩ := exists_ofNatTrans_eq_unitObj A F
    exact ⟨u, hu ▸ h⟩
  · rintro ⟨u, h⟩
    exact ⟨unitTransFrom (pointGamma n) C u,
      congrArg symmMonoidalFun.ofNatTrans (comp_unitTransFrom (toPointGamma A) C u) ▸ h⟩

/-- The functor that is constant at the unit cells of an object of `C⟨0⟩` is trivial. -/
theorem isTrivialTheory_unitObj (A C : SegalGamma ⥤ NUpleSimplicialSpace.{u} n)
    (u : (C.obj (0 : ℕ)).Obj) :
    symmMonoidalFun.IsTrivialTheory (symmMonoidalFun.unitObj A C u) :=
  (isTrivialTheory_iff _).2 ⟨u, IsEquivalentObj.refl _ _⟩

/-- A functor joined by an edge to the functor that is constant at the unit cells of an object of
`C⟨0⟩` is trivial, whatever `C` is. -/
theorem isTrivialTheory_of_edge {A C : SegalGamma ⥤ NUpleSimplicialSpace.{u} n}
    {Z : (symmMonoidalFun A C).Obj} {u : (C.obj (0 : ℕ)).Obj}
    (e : SSet.Edge (X := (symmMonoidalFun A C).core) Z (symmMonoidalFun.unitObj A C u)) :
    symmMonoidalFun.IsTrivialTheory Z :=
  (isTrivialTheory_iff _).2 ⟨u, isEquivalentObj_of_edge _ e⟩

/-- When the values of the target are complete n-fold Segal spaces, a functor is trivial exactly
when it lies in the path component of a functor that is constant at the unit cells of an object of
`C⟨0⟩`. -/
theorem isTrivialTheory_iff_π₀ {A C : SegalGamma ⥤ NUpleSimplicialSpace.{u} n}
    (hC : ∀ m, IsCompleteNFoldSegal (C.obj m)) (Z : (symmMonoidalFun A C).Obj) :
    symmMonoidalFun.IsTrivialTheory Z ↔
      ∃ u : (C.obj (0 : ℕ)).Obj, SSet.π₀.mk (X := (symmMonoidalFun A C).core) Z =
        SSet.π₀.mk (symmMonoidalFun.unitObj A C u) :=
  (isTrivialTheory_iff Z).trans (exists_congr fun _ =>
    isEquivalentObj_iff_of_isCompleteNFoldSegal
      (Checks.FunctorSpace.isCompleteNFoldSegal_symmMonoidalFun A hC) _ _)

/-! ### The values of a trivial functor -/

/-- The morphism `⟨0⟩ ⟶ ⟨1⟩` that includes the unit object is the morphism out of `⟨0⟩`. -/
theorem unitMorphism_eq : unitMorphism = SegalGamma.unitHom (1 : ℕ) :=
  SegalGamma.hom_zero_ext _ _

/-- The functor that is constant at the unit cells of `u` sends every cell of `A⟨1⟩`, of any
multi-index `k`, to the degenerate cell of multi-index `k` on one and the same unit object of `C`,
the image of `u` under the morphism `⟨0⟩ ⟶ ⟨1⟩`. -/
theorem evalAt_unitObj_eq (A C : SegalGamma ⥤ NUpleSimplicialSpace.{u} n)
    (u : (C.obj (0 : ℕ)).Obj) (k : (Fin n → SimplexCategory)ᵒᵖ)
    (p : ((A.obj (1 : ℕ)).obj k) _⦋0⦌) :
    (symmMonoidalFun.evalAt C k p).app (op ⦋0⦌) (symmMonoidalFun.unitObj A C u) =
      ((C.obj (1 : ℕ)).map (toZero k.unop).op).app (op ⦋0⦌) (objMap (C.map unitMorphism) u) := by
  rw [symmMonoidalFun.evalAt_unitObj, unitCell_eq_map_toZero, unitCell_zeroIndex, unitMorphism_eq]

/-- The functor that is constant at the unit cells of `u` sends every object of `A⟨1⟩` to the
image of `u` in `C⟨1⟩`. -/
theorem evalObj_unitObj (A C : SegalGamma ⥤ NUpleSimplicialSpace.{u} n)
    (u : (C.obj (0 : ℕ)).Obj) (p : (A.obj (1 : ℕ)).Obj) :
    (symmMonoidalFun.evalObj C p).app (op ⦋0⦌) (symmMonoidalFun.unitObj A C u) =
      gammaBase C u (1 : ℕ) :=
  (MonoidalFunSanity.evalObj_ofNatTrans (unitTransFrom A C u) p).trans
    ((unitTransFrom_app_app A C u (1 : ℕ) (op (zeroIndex n)) p).trans
      (unitCell_zeroIndex C u (1 : ℕ)))

/-- With values in a complete target, a trivial functor sends every cell of `A⟨1⟩`, of any
multi-index `k`, into the path component of the degenerate cell of multi-index `k` on one and the
same unit object of `C`, the image of an object of `C⟨0⟩` under the morphism `⟨0⟩ ⟶ ⟨1⟩`. -/
theorem exists_π₀_mk_evalAt_eq_of_isTrivialTheory {A C : SegalGamma ⥤ NUpleSimplicialSpace.{u} n}
    (hC : ∀ m, IsCompleteNFoldSegal (C.obj m))
    {Z : (symmMonoidalFun A C).Obj} (hZ : symmMonoidalFun.IsTrivialTheory Z) :
    ∃ u : (C.obj (0 : ℕ)).Obj, ∀ (k : (Fin n → SimplexCategory)ᵒᵖ)
      (p : ((A.obj (1 : ℕ)).obj k) _⦋0⦌),
      SSet.π₀.mk ((symmMonoidalFun.evalAt C k p).app (op ⦋0⦌) Z) =
        SSet.π₀.mk (((C.obj (1 : ℕ)).map (toZero k.unop).op).app (op ⦋0⦌)
          (objMap (C.map unitMorphism) u)) := by
  obtain ⟨u, hu⟩ := (isTrivialTheory_iff_π₀ hC Z).1 hZ
  exact ⟨u, fun k p => (congrArg (SSet.mapπ₀ (symmMonoidalFun.evalAt C k p)) hu).trans
    (congrArg SSet.π₀.mk (evalAt_unitObj_eq A C u k p))⟩

/-- With values in a complete target, a trivial functor sends every object of `A⟨1⟩` to an object
equivalent to one and the same unit object of `C`. -/
theorem exists_isEquivalentObj_evalObj_of_isTrivialTheory
    {A C : SegalGamma ⥤ NUpleSimplicialSpace.{u} n} (hC : ∀ m, IsCompleteNFoldSegal (C.obj m))
    {Z : (symmMonoidalFun A C).Obj} (hZ : symmMonoidalFun.IsTrivialTheory Z) :
    ∃ u : (C.obj (0 : ℕ)).Obj, ∀ p : (A.obj (1 : ℕ)).Obj,
      IsEquivalentObj (C.obj (1 : ℕ)) ((symmMonoidalFun.evalObj C p).app (op ⦋0⦌) Z)
        (objMap (C.map unitMorphism) u) := by
  obtain ⟨u, hu⟩ := (isTrivialTheory_iff_π₀ hC Z).1 hZ
  refine ⟨u, fun p => (isEquivalentObj_iff_of_isCompleteNFoldSegal (hC _) _ _).2
    ((congrArg (SSet.mapπ₀ (symmMonoidalFun.evalObj C p)) hu).trans (congrArg SSet.π₀.mk ?_))⟩
  rw [evalObj_unitObj, unitMorphism_eq]

/-- With values in a complete target, a trivial functor sends every `i`-morphism of `A⟨1⟩`, a cell
of the multi-index `(1, …, 1, 0, …, 0)` with `i` ones, into the path component of the identity of
dimension `i` of a unit object. -/
theorem exists_π₀_mk_evalAt_eq_identityCell_of_isTrivialTheory
    {A C : SegalGamma ⥤ NUpleSimplicialSpace.{u} n} (hC : ∀ m, IsCompleteNFoldSegal (C.obj m))
    {Z : (symmMonoidalFun A C).Obj} (hZ : symmMonoidalFun.IsTrivialTheory Z) :
    ∃ u : (C.obj (0 : ℕ)).Obj, ∀ (i : Fin n)
      (p : ((A.obj (1 : ℕ)).obj (op ((sliceFunctor i (cellIndex n i)).obj ⦋0⦌))) _⦋0⦌),
      SSet.π₀.mk ((symmMonoidalFun.evalAt C (op ((sliceFunctor i (cellIndex n i)).obj ⦋0⦌)) p).app
        (op ⦋0⦌) Z) =
          SSet.π₀.mk (identityCell (C.obj (1 : ℕ)) i (objMap (C.map unitMorphism) u)) := by
  obtain ⟨u, hu⟩ := exists_π₀_mk_evalAt_eq_of_isTrivialTheory hC hZ
  exact ⟨u, fun i p => hu _ p⟩

/-- With values in a complete target, a trivial functor takes values in one path component at any
two cells of one multi-index. -/
theorem π₀_mk_evalAt_eq_of_isTrivialTheory {A C : SegalGamma ⥤ NUpleSimplicialSpace.{u} n}
    (hC : ∀ m, IsCompleteNFoldSegal (C.obj m))
    {Z : (symmMonoidalFun A C).Obj} (hZ : symmMonoidalFun.IsTrivialTheory Z)
    (k : (Fin n → SimplexCategory)ᵒᵖ) (p q : ((A.obj (1 : ℕ)).obj k) _⦋0⦌) :
    SSet.π₀.mk ((symmMonoidalFun.evalAt C k p).app (op ⦋0⦌) Z) =
      SSet.π₀.mk ((symmMonoidalFun.evalAt C k q).app (op ⦋0⦌) Z) := by
  obtain ⟨u, hu⟩ := exists_π₀_mk_evalAt_eq_of_isTrivialTheory hC hZ
  rw [hu, hu]

/-- If the identity functor of a complete `A` is trivial, then `A⟨1⟩` has at most one path
component of cells of each multi-index. -/
theorem π₀_mk_eq_of_isTrivialTheory_ofNatTrans_id {A : SegalGamma ⥤ NUpleSimplicialSpace.{u} n}
    (hC : ∀ m, IsCompleteNFoldSegal (A.obj m))
    (hA : symmMonoidalFun.IsTrivialTheory (symmMonoidalFun.ofNatTrans (𝟙 A)))
    (k : (Fin n → SimplexCategory)ᵒᵖ) (p q : ((A.obj (1 : ℕ)).obj k) _⦋0⦌) :
    SSet.π₀.mk p = SSet.π₀.mk q := by
  have h := π₀_mk_evalAt_eq_of_isTrivialTheory hC hA k p q
  rwa [MonoidalFunSanity.evalAt_ofNatTrans, MonoidalFunSanity.evalAt_ofNatTrans] at h

/-! ### Composition -/

/-- Composing a trivial functor with a natural transformation `G` out of its target gives a
trivial functor. -/
theorem isTrivialTheory_funPostcomp {A C C' : SegalGamma ⥤ NUpleSimplicialSpace.{u} n}
    (G : C ⟶ C') {Z : (symmMonoidalFun A C).Obj} (hZ : symmMonoidalFun.IsTrivialTheory Z) :
    symmMonoidalFun.IsTrivialTheory (objMap (CobordismLurie.funPostcomp A G) Z) := by
  obtain ⟨F, h⟩ := hZ
  refine ⟨F ≫ G, ?_⟩
  rw [← Category.assoc, ← CobordismLurie.FunctorMapsSanity.objMap_funPostcomp_ofNatTrans]
  exact IsEquivalentObj.map (CobordismLurie.funPostcomp A G) h

/-- Restricting a trivial functor along a natural transformation `H` into its source gives a
trivial functor. -/
theorem isTrivialTheory_funPrecomp {A A' C : SegalGamma ⥤ NUpleSimplicialSpace.{u} n}
    (H : A' ⟶ A) {Z : (symmMonoidalFun A C).Obj} (hZ : symmMonoidalFun.IsTrivialTheory Z) :
    symmMonoidalFun.IsTrivialTheory (objMap (CobordismLurie.funPrecomp H C) Z) := by
  obtain ⟨F, h⟩ := hZ
  refine ⟨F, ?_⟩
  rw [← comp_toPointGamma H, Category.assoc,
    ← CobordismLurie.FunctorMapsSanity.objMap_funPrecomp_ofNatTrans]
  exact IsEquivalentObj.map (CobordismLurie.funPrecomp H C) h

/-! ### The choice of the unit -/

/-- An edge between two objects of `C⟨0⟩` gives an edge between the functors that are constant
at their unit cells, in the space of symmetric monoidal functors. -/
theorem nonempty_edge_unitObj (A : SegalGamma ⥤ NUpleSimplicialSpace.{u} n)
    {C : SegalGamma ⥤ NUpleSimplicialSpace.{u} n} {u u' : (C.obj (0 : ℕ)).Obj}
    (e : SSet.Edge (X := (C.obj (0 : ℕ)).core) u u') :
    Nonempty (SSet.Edge (X := (symmMonoidalFun A C).core) (symmMonoidalFun.unitObj A C u)
      (symmMonoidalFun.unitObj A C u')) :=
  ⟨symmMonoidalFun.unitEdge A e⟩

/-- The point has only one path component. -/
theorem subsingleton_π₀_stdSimplex_zero : Subsingleton (SSet.π₀ (Δ[0] : SSet.{u})) :=
  ⟨fun a b => by
    induction a with | mk x => ?_
    induction b with | mk y => ?_
    exact congrArg SSet.π₀.mk
      (SSet.stdSimplex.obj₀Equiv.injective (Subsingleton.elim (α := Fin 1) _ _))⟩

/-- With values in a symmetric monoidal `C`, any two functors that are constant at unit cells lie
in one path component, because the space `C⟨0⟩` of units is weakly contractible. -/
theorem π₀_mk_unitObj_eq_unitObj (A : SegalGamma ⥤ NUpleSimplicialSpace.{u} n)
    {C : SegalGamma ⥤ NUpleSimplicialSpace.{u} n} (hC : IsSymmetricMonoidal C)
    (u u' : (C.obj (0 : ℕ)).Obj) :
    SSet.π₀.mk (X := (symmMonoidalFun A C).core) (symmMonoidalFun.unitObj A C u) =
      SSet.π₀.mk (symmMonoidalFun.unitObj A C u') := by
  refine symmMonoidalFun.π₀_mk_unitObj_eq A ?_
  have hw := isWeakEquivalence_obj_zero_to_stdSimplex_zero hC (op (zeroIndex n))
    (SSet.stdSimplex.isTerminalObj₀.from _)
  have := subsingleton_π₀_stdSimplex_zero.{u}
  exact hw.bijective_mapπ₀.1 (Subsingleton.elim _ _)

/-- With values in a symmetric monoidal complete `C`, the trivial functors are the functors in the
path component of any one that is constant at unit cells: the trivial functor is determined up to
equivalence. -/
theorem isTrivialTheory_iff_π₀_mk_eq_unitObj {A C : SegalGamma ⥤ NUpleSimplicialSpace.{u} n}
    (hC : IsSymmetricMonoidalComplete C) (u : (C.obj (0 : ℕ)).Obj)
    (Z : (symmMonoidalFun A C).Obj) :
    symmMonoidalFun.IsTrivialTheory Z ↔ SSet.π₀.mk (X := (symmMonoidalFun A C).core) Z =
      SSet.π₀.mk (symmMonoidalFun.unitObj A C u) := by
  rw [isTrivialTheory_iff_π₀ hC.2]
  exact ⟨fun ⟨u', h⟩ => h.trans (π₀_mk_unitObj_eq_unitObj A hC.1 u' u), fun h => ⟨u, h⟩⟩

/-- With values in a symmetric monoidal complete `C`, any two trivial functors lie in one path
component of the space of symmetric monoidal functors: the trivial functor is determined up to
equivalence, because the space `C⟨0⟩` of units is weakly contractible. -/
theorem π₀_mk_eq_of_isTrivialTheory {A C : SegalGamma ⥤ NUpleSimplicialSpace.{u} n}
    (hC : IsSymmetricMonoidalComplete C) {Z Z' : (symmMonoidalFun A C).Obj}
    (hZ : symmMonoidalFun.IsTrivialTheory Z) (hZ' : symmMonoidalFun.IsTrivialTheory Z') :
    SSet.π₀.mk (X := (symmMonoidalFun A C).core) Z = SSet.π₀.mk Z' := by
  obtain ⟨u, hu⟩ := (isTrivialTheory_iff_π₀ hC.2 Z).1 hZ
  exact hu.trans ((isTrivialTheory_iff_π₀_mk_eq_unitObj hC u Z').1 hZ').symm

/-- With values in a symmetric monoidal complete `C`, a functor equivalent to a trivial one is
trivial. -/
theorem isTrivialTheory_of_isEquivalentObj {A C : SegalGamma ⥤ NUpleSimplicialSpace.{u} n}
    (hC : IsSymmetricMonoidalComplete C) {Z Z' : (symmMonoidalFun A C).Obj}
    (h : IsEquivalentObj (symmMonoidalFun A C) Z Z') (hZ : symmMonoidalFun.IsTrivialTheory Z) :
    symmMonoidalFun.IsTrivialTheory Z' := by
  obtain ⟨u, hu⟩ := (isTrivialTheory_iff_π₀ hC.2 Z).1 hZ
  exact (isTrivialTheory_iff_π₀ hC.2 Z').2 ⟨u, Eq.trans
    ((isEquivalentObj_iff_of_isCompleteNFoldSegal
      (Checks.FunctorSpace.isCompleteNFoldSegal_symmMonoidalFun A hC.2) _ _).1 h).symm hu⟩

/-! ### Invertibility -/

/-- The image in `C⟨1⟩` of an object of `C⟨0⟩`, a unit object, is an invertible object: it is
its own inverse for the monoidal product. -/
theorem isInvertibleObj_gammaBase (C : SegalGamma ⥤ NUpleSimplicialSpace.{u} n)
    (u : (C.obj (0 : ℕ)).Obj) : IsInvertibleObj C (gammaBase C u (1 : ℕ)) := by
  refine ⟨gammaBase C u (1 : ℕ), gammaBase C u (2 : ℕ), u, ?_, ?_, ?_⟩
  · rw [objMap_map_gammaBase]
    exact IsEquivalentObj.refl _ _
  · rw [objMap_map_gammaBase]
    exact IsEquivalentObj.refl _ _
  · rw [objMap_map_gammaBase, unitMorphism_eq]
    exact IsEquivalentObj.refl _ _

/-- A trivial functor with values in a complete target is an invertible theory: it sends every
object to a unit object, which is its own inverse, and every `j`-morphism to an identity, which is
an invertible `j`-morphism, up to equivalence. -/
theorem isInvertibleTheory_of_isTrivialTheory {A C : SegalGamma ⥤ NUpleSimplicialSpace.{u} n}
    (hC : ∀ m, IsCompleteNFoldSegal (C.obj m))
    {Z : (symmMonoidalFun A C).Obj} (hZ : symmMonoidalFun.IsTrivialTheory Z) :
    symmMonoidalFun.IsInvertibleTheory Z := by
  obtain ⟨u, hu⟩ := (isTrivialTheory_iff_π₀ hC Z).1 hZ
  have hv : ∀ (k : (Fin n → SimplexCategory)ᵒᵖ) (p : ((A.obj (1 : ℕ)).obj k) _⦋0⦌),
      SSet.π₀.mk ((symmMonoidalFun.evalAt C k p).app (op ⦋0⦌) Z) =
        SSet.π₀.mk (unitCell C u (1 : ℕ) k) := fun k p =>
    (congrArg (SSet.mapπ₀ (symmMonoidalFun.evalAt C k p)) hu).trans
      (congrArg SSet.π₀.mk (symmMonoidalFun.evalAt_unitObj A C u k p))
  refine ⟨fun x => ?_, fun j _ _ f => ?_⟩
  · obtain ⟨y, p, e, h₀, h₁, h₂⟩ := isInvertibleObj_gammaBase C u
    have hx : SSet.π₀.mk (gammaBase C u (1 : ℕ)) =
        SSet.π₀.mk ((symmMonoidalFun.evalAt C (op (zeroIndex n)) x).app (op ⦋0⦌) Z) :=
      (congrArg SSet.π₀.mk (unitCell_zeroIndex C u (1 : ℕ)).symm).trans (hv _ x).symm
    exact ⟨y, p, e, (isEquivalentObj_iff_of_isCompleteNFoldSegal (hC _) _ _).2
      (((isEquivalentObj_iff_of_isCompleteNFoldSegal (hC _) _ _).1 h₀).trans hx), h₁, h₂⟩
  · have h := isInvertible_degenerate ((C.obj (1 : ℕ)).cellLine j)
      (unitCell C u (1 : ℕ) (op ((cellIndexFunctor j n).obj (⦋0⦌, ⦋0⦌))))
    have h₂ : (((C.obj (1 : ℕ)).cellLine j).σ 0).app (op ⦋0⦌)
        (unitCell C u (1 : ℕ) (op ((cellIndexFunctor j n).obj (⦋0⦌, ⦋0⦌)))) =
        unitCell C u (1 : ℕ) (op ((cellIndexFunctor j n).obj (⦋1⦌, ⦋0⦌))) :=
      unitCell_map_level C u (1 : ℕ) _
    rw [h₂] at h
    exact (isInvertible_congr_of_π₀_mk_eq (fun _ => (hC _).2.1 _) (hv _ f)).2 h

/-! ### Values in a commutative monoid -/

/-- In the space of homotopy coherent transformations to a diagram of simplicial sets with only
constant paths, different vertices lie in different path components. -/
theorem coherentNat_eq_of_π₀_mk_eq {D : Type} [SmallCategory D] {F G : D ⥤ SSet.{u}}
    (hG : ∀ d, HasConstantPaths (G.obj d)) {x y : (coherentNat F G) _⦋0⦌}
    (h : SSet.π₀.mk x = SSet.π₀.mk y) : x = y := by
  rw [SSet.π₀.mk_eq_mk_iff] at h
  induction h with
  | rel x y hxy =>
    obtain ⟨φ, rfl, rfl⟩ := hxy.some
    refine Subtype.ext (funext fun m => funext fun σ => ?_)
    have key : ∀ q a t c, (φ.1 m σ).app q (a, t, c) = (φ.1 m σ).app q (a, t,
        (SSet.const (X := Δ[0]) (SSet.stdSimplex.obj₀Equiv.symm (0 : Fin 2))).app q
          (SSet.stdSimplex.objEquiv.symm (SimplexCategory.const _ _ 0))) := fun q a t c =>
      congrArg (fun f => f.app q (c, (a, t))) (hG σ.right _
        (lift (snd Δ[1] (F.obj σ.left ⊗ Δ[m]) ≫ fst _ _)
          (lift (snd _ _ ≫ snd _ _) (fst _ _)) ≫ φ.1 m σ))
    ext q ⟨a, t, s⟩
    exact (key q a t _).trans (key q a t _).symm
  | refl => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂

/-- The zero map to the `Γ`-object of a diagram of commutative monoids, which sends every cell
to the zero tuple, is the functor that is constant at some unit cells. -/
theorem exists_ofNatTrans_zeroTrans_eq_unitObj (A : SegalGamma ⥤ NUpleSimplicialSpace.{u} n)
    (𝓜 : (Fin n → SimplexCategory)ᵒᵖ ⥤ AddCommMonCat.{u}) :
    ∃ u, symmMonoidalFun.ofNatTrans (gammaMonoid.zeroTrans A 𝓜) =
      symmMonoidalFun.unitObj A (gammaMonoid.obj 𝓜) u := by
  obtain ⟨u, hu⟩ := exists_ofNatTrans_eq_unitObj A (gammaMonoid.zeroTrans (pointGamma n) 𝓜)
  refine ⟨u, Eq.trans (congrArg symmMonoidalFun.ofNatTrans ?_) hu⟩
  ext m l : 4
  exact (SSet.comp_const _ _).symm

/-- The zero map to the `Γ`-object of a diagram of commutative monoids is a trivial functor. -/
theorem isTrivialTheory_zeroTrans (A : SegalGamma ⥤ NUpleSimplicialSpace.{u} n)
    (𝓜 : (Fin n → SimplexCategory)ᵒᵖ ⥤ AddCommMonCat.{u}) :
    symmMonoidalFun.IsTrivialTheory (symmMonoidalFun.ofNatTrans (gammaMonoid.zeroTrans A 𝓜)) := by
  obtain ⟨u, hu⟩ := exists_ofNatTrans_zeroTrans_eq_unitObj A 𝓜
  exact hu ▸ isTrivialTheory_unitObj A _ u

/-- With values in a commutative monoid `M` there is exactly one trivial functor. -/
theorem existsUnique_isTrivialTheory_monoidGamma (A : SegalGamma ⥤ NUpleSimplicialSpace.{u} n)
    (M : Type u) [AddCommMonoid M] :
    ∃! Z : (symmMonoidalFun A (monoidGamma n M)).Obj, symmMonoidalFun.IsTrivialTheory Z :=
  ⟨symmMonoidalFun.unitObj A (monoidGamma n M) (fun i : Fin 0 => i.elim0),
    isTrivialTheory_unitObj _ _ _, fun _ hZ =>
      coherentNat_eq_of_π₀_mk_eq (fun _ => hasConstantPaths_discrete _)
        (π₀_mk_eq_of_isTrivialTheory (isSymmetricMonoidalComplete_gammaConst n M) hZ
          (isTrivialTheory_unitObj _ _ _))⟩

/-- With values in a commutative monoid `M`, a trivial functor sends every object to `0`. -/
theorem evalObj_eq_zero_of_isTrivialTheory_monoidGamma
    {A : SegalGamma ⥤ NUpleSimplicialSpace.{u} n} (M : Type u) [AddCommMonoid M]
    {Z : (symmMonoidalFun A (monoidGamma n M)).Obj} (hZ : symmMonoidalFun.IsTrivialTheory Z)
    (p : (A.obj (1 : ℕ)).Obj) :
    (symmMonoidalFun.evalObj (monoidGamma n M) p).app (op ⦋0⦌) Z = fun _ : Fin 1 => (0 : M) := by
  obtain rfl := (existsUnique_isTrivialTheory_monoidGamma A M).unique hZ
    (isTrivialTheory_unitObj A (monoidGamma n M) fun i : Fin 0 => i.elim0)
  refine (evalObj_unitObj A (monoidGamma n M) _ p).trans (funext fun j => ?_)
  change (∑ i : Fin 0, if (SegalGamma.unitHom (1 : ℕ)).hom.toFun i.succ = j.succ then
    (i.elim0 : M) else 0) = 0
  exact Fin.sum_univ_zero _

/-- The identity functor of the commutative monoid of natural numbers is not trivial. -/
theorem not_isTrivialTheory_ofNatTrans_id_monoidGamma (n : ℕ) :
    ¬ symmMonoidalFun.IsTrivialTheory
      (symmMonoidalFun.ofNatTrans (𝟙 (monoidGamma.{0} n ℕ))) := fun h =>
  one_ne_zero (α := ℕ) (congrFun
    ((MonoidalFunSanity.evalObj_ofNatTrans (𝟙 (monoidGamma.{0} n ℕ)) _).symm.trans
      (evalObj_eq_zero_of_isTrivialTheory_monoidGamma ℕ h (fun _ : Fin 1 => (1 : ℕ)))) 0)

/-! ### Constant targets -/

/-- The constant functor at a vertex `v` of a simplicial set `K`, with values in the constant
functor at `K`, is trivial. -/
theorem isTrivialTheory_constObj (n : ℕ) (A : SegalGamma ⥤ NUpleSimplicialSpace.{u} n)
    (K : SSet.{u}) (v : K _⦋0⦌) :
    symmMonoidalFun.IsTrivialTheory (symmMonoidalFun.constObj A v) :=
  ⟨constSSetGammaTrans (pointGamma n) v, IsEquivalentObj.refl _ _⟩

/-- With values in the indiscrete category on a nonempty type, a symmetric monoidal complete n-fold
Segal space all of whose objects are equivalent, every functor is trivial. -/
theorem isTrivialTheory_indiscrete (n : ℕ) (T : Type) [Nonempty T]
    {A : SegalGamma ⥤ NUpleSimplicialSpace.{0} n}
    (Z : (symmMonoidalFun A (constSSetGamma n (nerve (Codiscrete T)))).Obj) :
    symmMonoidalFun.IsTrivialTheory Z := by
  refine (isTrivialTheory_iff_π₀_mk_eq_unitObj
    (CobordismLurie.isSymmetricMonoidalComplete_indiscrete n T)
    (nerveEquiv.symm (Codiscrete.mk (Classical.arbitrary T))) Z).2 ?_
  exact (CobordismLurie.isWeakEquivalence_toUnit_indiscreteTheories n T A).bijective_mapπ₀.1
    (congrArg SSet.π₀.mk (Subsingleton.elim (α := PUnit) _ _))

/-- In particular the identity functor of the indiscrete category with two objects is trivial,
though it is not constant at the unit cells of any object: it is equivalent to the trivial functor
and not equal to it. -/
theorem isTrivialTheory_ofNatTrans_id_indiscrete (n : ℕ) :
    symmMonoidalFun.IsTrivialTheory
        (symmMonoidalFun.ofNatTrans (𝟙 (constSSetGamma n (nerve (Codiscrete Bool))))) ∧
      ∀ u, symmMonoidalFun.ofNatTrans (𝟙 (constSSetGamma n (nerve (Codiscrete Bool)))) ≠
        symmMonoidalFun.unitObj _ _ u := by
  refine ⟨isTrivialTheory_indiscrete n Bool _, fun u h => ?_⟩
  have hv : ∀ b : Bool, nerveEquiv.symm (Codiscrete.mk b) =
      gammaBase (constSSetGamma n (nerve (Codiscrete Bool))) u (1 : ℕ) := fun b => by
    refine Eq.trans ?_ (evalObj_unitObj (constSSetGamma n (nerve (Codiscrete Bool))) _ u
      (nerveEquiv.symm (Codiscrete.mk b)))
    rw [← h]
    exact (MonoidalFunSanity.evalObj_ofNatTrans
      (𝟙 (constSSetGamma n (nerve (Codiscrete Bool)))) _).symm
  exact Bool.noConfusion (congrArg Codiscrete.as
    (nerveEquiv.symm.injective ((hv true).trans (hv false).symm)))

/-- The identity functor of the constant functor at a discrete space with two points is not
trivial. -/
theorem not_isTrivialTheory_ofNatTrans_id_constSSetGamma (n : ℕ) :
    ¬ symmMonoidalFun.IsTrivialTheory
      (symmMonoidalFun.ofNatTrans (𝟙 (constSSetGamma.{0} n (discrete.obj Bool)))) := fun h =>
  Bool.noConfusion (congrArg (π₀DiscreteEquiv Bool) (π₀_mk_eq_of_isTrivialTheory_ofNatTrans_id
    (fun _ => isCompleteNFoldSegal_const_discrete n Bool) h (op (zeroIndex n)) true false))

/-! ### A source with one object -/

/-- The nerve of the monoid of natural numbers, with discrete levels, has only one object. -/
theorem subsingleton_obj_discreteSpace_nerve_singleObj :
    Subsingleton (discreteSpace.obj (nerve (SingleObj ℕ))).Obj :=
  ⟨fun _ _ => nerveEquiv.injective (Subsingleton.elim (α := SingleObj ℕ) _ _)⟩

/-- The identity functor of the constant functor at the nerve of the monoid of natural numbers
is not trivial, although it sends every object to one object: it does not send the arrows `0`
and `1` to equivalent arrows. -/
theorem not_isTrivialTheory_ofNatTrans_id_const_nerve :
    ¬ symmMonoidalFun.IsTrivialTheory (symmMonoidalFun.ofNatTrans
      (𝟙 ((Functor.const SegalGamma).obj (discreteSpace.obj (nerve (SingleObj ℕ)))))) := fun h =>
  absurd (congrArg ComposableArrows.hom ((π₀DiscreteEquiv _).symm.injective
    (π₀_mk_eq_of_isTrivialTheory_ofNatTrans_id
      (fun _ => discreteSpace.isCompleteNFoldSegal_nerve_singleObj_nat) h (op fun _ : Fin 1 => ⦋1⦌)
      (ComposableArrows.mk₁ (X₀ := SingleObj.star ℕ) (X₁ := SingleObj.star ℕ) (0 : ℕ))
      (ComposableArrows.mk₁ (X₀ := SingleObj.star ℕ) (X₁ := SingleObj.star ℕ) (1 : ℕ)))))
    (by decide)

end TrivialTheorySanity

end HigherCat

namespace HigherBord

namespace TrivialTheorySanity

open CategoryTheory Simplicial Opposite Bundle HigherCat HigherCat.NUpleSimplicialSpace TensorCat
  HigherCat.TrivialTheorySanity

/-! ### Field theories -/

/-- A trivial framed field theory with values in a complete target takes a unit object of its
target as its value at the point, up to equivalence. -/
theorem exists_isEquivalentObj_evalPoint_of_isTrivialTheory (n : ℕ)
    {C : SegalGamma ⥤ NUpleSimplicialSpace.{0} n} (hC : ∀ m, IsCompleteNFoldSegal (C.obj m))
    {Z : (symmMonoidalFun (PBordFrGamma n n) C).Obj} (hZ : symmMonoidalFun.IsTrivialTheory Z) :
    ∃ u : (C.obj (0 : ℕ)).Obj, IsEquivalentObj (C.obj (1 : ℕ))
      ((PBordFrGamma.evalPoint n C).app (op ⦋0⦌) Z) (objMap (C.map unitMorphism) u) := by
  obtain ⟨u, hu⟩ := exists_isEquivalentObj_evalObj_of_isTrivialTheory hC hZ
  exact ⟨u, by rw [PointEvaluationSanity.evalPoint_eq_evalObj]; exact hu _⟩

/-- Every symmetric monoidal functor with values in the point is trivial. -/
theorem isTrivialTheory_of_pointGamma {n : ℕ} {A : SegalGamma ⥤ NUpleSimplicialSpace.{0} n}
    (Z : (symmMonoidalFun A (pointGamma n)).Obj) : symmMonoidalFun.IsTrivialTheory Z :=
  ⟨𝟙 _, (subsingleton_symmMonoidalFun_core_point A (op ⦋0⦌)).elim _ Z ▸ IsEquivalentObj.refl _ _⟩

/-- The framed field theory with values in the point, which sends every bordism to the only
cell, is trivial. -/
theorem isTrivialTheory_trivialTheory (n : ℕ) :
    symmMonoidalFun.IsTrivialTheory (C := pointGamma n) (PBordFrGamma.trivialTheory n) :=
  isTrivialTheory_of_pointGamma _

variable {X : Type} [TopologicalSpace X] (F : Type) [NormedAddCommGroup F] [NormedSpace ℝ F]
  (E : X → Type) [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)]
  [TopologicalSpace (TotalSpace F E)] [∀ x, TopologicalSpace (E x)] [FiberBundle F E]
  [VectorBundle ℝ F E]

/-- With values in the bordisms with an `(X, E)`-structure themselves, the trivial field theory
at the empty family over the unit intervals sends every object of its source to the empty
bordism: the unit for the disjoint union. -/
theorem evalObj_unitObj_empty (n d : ℕ) (A : SegalGamma ⥤ NUpleSimplicialSpace.{0} d)
    (p : (A.obj (1 : ℕ)).Obj) :
    (symmMonoidalFun.evalObj (PBordStrGamma F E n d) p).app (op ⦋0⦌)
      (symmMonoidalFun.unitObj A (PBordStrGamma F E n d)
        (StableStrTuple.empty F E n 0 fun _ => IntSimplex.unitFamily 0 0)) =
      PBordStrGamma.emptyObj F E n d := by
  refine (evalObj_unitObj A (PBordStrGamma F E n d) _ p).trans ?_
  exact StableStrTuple.empty_gamma n _ _

/-- The theory that counts framed points is not trivial: it sends the point to `1`. -/
theorem not_isTrivialTheory_countTrans :
    ¬ symmMonoidalFun.IsTrivialTheory (A := PBordFrGamma 0 0)
      (symmMonoidalFun.ofNatTrans (PBordStrGamma.countTrans (EuclideanSpace ℝ (Fin 0))
        (Trivial PUnit (EuclideanSpace ℝ (Fin 0))) (1 : ℕ))) := fun h => by
  have h₁ := evalObj_eq_zero_of_isTrivialTheory_monoidGamma ℕ h (PBordFrGamma.point 0)
  have h₂ := (MonoidalFunSanity.evalObj_ofNatTrans (A := PBordFrGamma 0 0)
    (PBordStrGamma.countTrans (EuclideanSpace ℝ (Fin 0))
        (Trivial PUnit (EuclideanSpace ℝ (Fin 0))) (1 : ℕ)) (PBordFrGamma.point 0)).symm.trans h₁
  exact one_ne_zero ((PBordStrGamma.countTrans_framed_point (1 : ℕ)).symm.trans
    (congrArg gammaConst.toElement h₂))

/-- The identity field theory of the framed points is not trivial: counting points would carry it
to the theory that sends the point to `1`. -/
theorem not_isTrivialTheory_ofNatTrans_id_pBordFrGamma :
    ¬ symmMonoidalFun.IsTrivialTheory (symmMonoidalFun.ofNatTrans (𝟙 (PBordFrGamma 0 0))) :=
  fun h => by
    let G : PBordFrGamma 0 0 ⟶ (gammaConst 0).obj (AddCommMonCat.of ℕ) :=
      PBordStrGamma.countTrans (EuclideanSpace ℝ (Fin 0))
        (Trivial PUnit (EuclideanSpace ℝ (Fin 0))) (1 : ℕ)
    have h₁ := isTrivialTheory_funPostcomp G h
    rw [CobordismLurie.FunctorMapsSanity.objMap_funPostcomp_ofNatTrans, Category.id_comp] at h₁
    exact not_isTrivialTheory_countTrans h₁

end TrivialTheorySanity

end HigherBord
