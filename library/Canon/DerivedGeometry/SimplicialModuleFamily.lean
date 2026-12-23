import Canon.DerivedGeometry.DG.Homology
import Canon.DerivedGeometry.DG.SemifreeModule
import Canon.InfinityCat.RelativeLocalization
import Mathlib.Algebra.Category.CommAlgCat.Basic
import Mathlib.AlgebraicTopology.SimplicialObject.Basic

/-!
# The family of modules over simplicial commutative algebras

Let `k` be any commutative ring.  A simplicial commutative `k`-algebra `A` with finitely many
simplicial dg modules over it gives, at every level `p`, an algebra `Aₚ` in degree zero with a
tuple of complexes of modules over it, taken semifree.  Multilinear maps of such tuples form a
category over simplicial algebras and pointed finite sets.  Its localisation relative to this
base at the maps whose total complexes are quasi-isomorphic is the family of symmetric monoidal
infinity-categories of all modules, not only the connective ones, over simplicial algebras.

## Main definitions

* `DerivedGeometry.SimplicialModuleTuple k`: the category of tuples.
* `DerivedGeometry.SimplicialModuleTuple.IsTotalQuasiIso`: the maps to be inverted.
* `DerivedGeometry.simplicialModuleFamily k`, with `DerivedGeometry.simplicialModuleFamilyProj k`.
-/

universe u

open CategoryTheory Opposite Simplicial MonoidalCategory CartesianMonoidalCategory InfinityCat

namespace DerivedGeometry

variable {k : Type u} [CommRing k]

/-- A simplicial object of the operator category of dg modules is a *simplicial module tuple*
when its algebras are concentrated in degree zero, its set of positions is constant and its
modules are semifree at every level. -/
def IsSimplicialModuleTuple : ObjectProperty (SimplicialObject (ModuleTuple.{u} k)) := fun X =>
  (∀ (n : SimplexCategoryᵒᵖ) (i : ℤ), i ≠ 0 → (X.obj n).alg.obj.deg i = ⊥) ∧
    (∀ {n m : SimplexCategoryᵒᵖ} (f : n ⟶ m),
      ∃ h : (X.obj n).index = (X.obj m).index, (X.map f).indexHom = eqToHom h) ∧
    ∀ (n : SimplexCategoryᵒᵖ) (a : Fin (X.obj n).index.card),
      ∃ P : SemifreeModule (X.obj n).alg.obj, (X.obj n).obj a = P.toDGModule

variable (k) in
/-- The category of simplicial commutative `k`-algebras with finite tuples of levelwise semifree
simplicial dg modules over them, a map being a natural family of multilinear maps. -/
abbrev SimplicialModuleTuple : Type (u + 1) :=
  ObjectProperty.FullSubcategory (IsSimplicialModuleTuple (k := k))

namespace SimplicialModuleTuple

variable (X : SimplicialModuleTuple k)

/-- The number of positions at the level `p` is that at level zero. -/
theorem card_eq (p : ℕ) :
    (X.obj.obj (op ⦋0⦌)).index.card = (X.obj.obj (op ⦋p⦌)).index.card :=
  congrArg FinPtd.card (X.property.2.1 (SimplexCategory.const ⦋p⦌ ⦋0⦌ 0).op).choose

/-- The position `a` at the level `p`. -/
def position (a : Fin (X.obj.obj (op ⦋0⦌)).index.card) (p : ℕ) :
    Fin (X.obj.obj (op ⦋p⦌)).index.card :=
  Fin.cast (X.card_eq p) a

variable (a : Fin (X.obj.obj (op ⦋0⦌)).index.card)

/-- The complex of modules at the position `a` and the level `p`. -/
abbrev levelModule (p : ℕ) : DGModule (X.obj.obj (op ⦋p⦌)).alg.obj :=
  (X.obj.obj (op ⦋p⦌)).obj (X.position a p)

/-- The chains of degree `n` of the total complex at the position `a`: families with a member of
degree `n - p` at each level `p`, almost all zero. -/
def TotalChain (n : ℤ) : Type u :=
  {x : ∀ p, (X.levelModule a p).carrier //
    (∀ p, x p ∈ (X.levelModule a p).deg (n - p)) ∧ ∃ N, ∀ p, N ≤ p → x p = 0}

variable {X a}

/-- The component at the level `p` of the differential of the total complex: the alternating sum
of the faces, plus the differential of the modules with the sign `(-1)^p`. -/
noncomputable def TotalChain.boundary {n : ℤ} (x : X.TotalChain a n) (p : ℕ) :
    (X.levelModule a p).carrier :=
  (∑ i : Fin (p + 2), ((-1 : ℤ) ^ (i : ℕ)) •
      ((X.obj.map (SimplexCategory.δ i).op).maps (X.position a p)).single (X.position a (p + 1))
        (n - (p + 1 : ℕ)) (x.1 (p + 1)) (x.2.1 (p + 1))) +
    ((-1 : ℤ) ^ p) • (X.levelModule a p).d (x.1 p)

/-- The image at the level `p` of a chain of the total complex at the position `a` under the part
of a map with values at the position `b`. -/
noncomputable def TotalChain.image {Y : SimplicialModuleTuple k} (f : X ⟶ Y)
    (b : Fin (Y.obj.obj (op ⦋0⦌)).index.card) {n : ℤ} (x : X.TotalChain a n) (p : ℕ) :
    (Y.levelModule b p).carrier :=
  ((f.hom.app (op ⦋p⦌)).maps (Y.position b p)).single (X.position a p) (n - p) (x.1 p) (x.2.1 p)

/-- A map of tuples is a *total quasi-isomorphism* if it relabels the positions bijectively and,
at every position, induces isomorphisms on the homology of the total complexes. -/
def IsTotalQuasiIso {X Y : SimplicialModuleTuple k} (f : X ⟶ Y) : Prop :=
  IsIso (f.hom.app (op ⦋0⦌)).indexHom ∧
    ∀ (a : Fin (X.obj.obj (op ⦋0⦌)).index.card) (b : Fin (Y.obj.obj (op ⦋0⦌)).index.card),
      (f.hom.app (op ⦋0⦌)).indexHom a = some b → ∀ n : ℤ,
        (∀ y : Y.TotalChain b n, (∀ p, y.boundary p = 0) →
          ∃ x : X.TotalChain a n, (∀ p, x.boundary p = 0) ∧
            ∃ z : Y.TotalChain b (n + 1), ∀ p, z.boundary p = x.image f b p - y.1 p) ∧
        ∀ x : X.TotalChain a n, (∀ p, x.boundary p = 0) →
          (∃ z : Y.TotalChain b (n + 1), ∀ p, z.boundary p = x.image f b p) →
            ∃ w : X.TotalChain a (n + 1), ∀ p, w.boundary p = x.1 p

/-- Every element of the algebra of a tuple at any level has degree zero. -/
theorem mem_deg_zero (n : SimplexCategoryᵒᵖ) (x : (X.obj.obj n).alg.obj.carrier) :
    x ∈ (X.obj.obj n).alg.obj.deg 0 := by
  classical
  suffices h : (X.obj.obj n).alg.obj.deg 0 = ⊤ by rw [h]; trivial
  rw [eq_top_iff, ← (DirectSum.Decomposition.isInternal (X.obj.obj n).alg.obj.deg).submodule_iSup_eq_top,
    iSup_le_iff]
  intro i
  by_cases hi : i = 0
  · rw [hi]
  · rw [X.property.1 n i hi]
    exact bot_le

/-- The algebra of a tuple at each level, being in degree zero, is commutative. -/
noncomputable instance levelCommRing (X : SimplicialModuleTuple k) (n : SimplexCategoryᵒᵖ) :
    CommRing (X.obj.obj n).alg.obj.carrier :=
  { (inferInstance : Ring (X.obj.obj n).alg.obj.carrier) with
    mul_comm := fun x y => by
      simpa using (X.obj.obj n).alg.property (X.mem_deg_zero n x) (X.mem_deg_zero n y) }

variable (k)

/-- The functor to the simplicial algebra of a tuple: at every level the algebra itself. -/
noncomputable def toSimplicialAlgebra :
    SimplicialModuleTuple k ⥤ SimplicialObject (CommAlgCat.{u} k) where
  obj X :=
    { obj := fun n => CommAlgCat.of k (X.obj.obj n).alg.obj.carrier
      map := fun f => CommAlgCat.ofHom (X.obj.map f).algHom.hom.toAlgHom
      map_id := fun n => by rw [X.obj.map_id]; rfl
      map_comp := fun f g => by rw [X.obj.map_comp]; rfl }
  map φ :=
    { app := fun n => CommAlgCat.ofHom (φ.hom.app n).algHom.hom.toAlgHom
      naturality := fun _ _ f => congrArg (fun h => CommAlgCat.ofHom h.algHom.hom.toAlgHom)
        (φ.hom.naturality f) }
  map_id _ := rfl
  map_comp _ _ := rfl

/-- The functor to the pointed finite set of positions. -/
def toPositions : SimplicialModuleTuple k ⥤ FinPtd.{u + 1} where
  obj X := FinPtd.of (X.obj.obj (op ⦋0⦌)).index.card
  map f := (f.hom.app (op ⦋0⦌)).indexHom
  map_id _ := rfl
  map_comp _ _ := rfl

/-- The map of the nerve of the category of tuples to pointed finite sets. -/
def toNFin : (nerve (SimplicialModuleTuple k) : SSet.{u + 1}) ⟶ NFin.{u + 1} where
  app d := ↾fun (x : ComposableArrows (SimplicialModuleTuple k) d.unop.len) => x ⋙ toPositions k
  naturality _ _ _ := rfl

/-- The map of the nerve of the category of tuples to simplicial algebras and pointed finite
sets. -/
noncomputable def proj : (nerve (SimplicialModuleTuple k) : SSet.{u + 1}) ⟶
    (nerve (SimplicialObject (CommAlgCat.{u} k)) : SSet.{u + 1}) ⊗ NFin.{u + 1} :=
  lift (nerveMap (toSimplicialAlgebra k)) (toNFin k)

/-- The edges of the nerve that are total quasi-isomorphisms. -/
def quasiIsoEdges : Set ((nerve (SimplicialModuleTuple k) : SSet.{u + 1}) _⦋1⦌) :=
  {e | IsTotalQuasiIso (ComposableArrows.hom e)}

end SimplicialModuleTuple

variable (k)

/-- The family of the symmetric monoidal infinity-categories of modules over simplicial
commutative `k`-algebras: the localisation, relative to simplicial algebras and pointed finite
sets, of the category of simplicial module tuples at the total quasi-isomorphisms.  Over an
algebra `A` and the set with one element it presents the infinity-category of all `A`-modules,
with the derived tensor product.  Weak equivalences of algebras act on it as equivalences, so it
is the pullback of the family over the infinity-category of derived commutative algebras.

Over `k` it is the derived infinity-category of `k` with its tensor product, the symmetric monoidal
localisation of the K-flat complexes of `k`-modules at the quasi-isomorphisms
(`RefinedNotions.ConstantModules.exists_isSymMonFunctor_kFlat`). Over all algebras, with tensor
products and base changes, it is the pullback of the family of modules over commutative algebras in
that category (`RefinedNotions.exists_isEquivalenceOver_commutativeModules`).

See more: lurie-ha p.601 ; ben-zvi-francis-nadler-integral-transforms p.16
Convention: the base is the category of simplicial k-algebras itself, so the family is the pullback of the one over derived algebras, base change along weak equivalences being an equivalence; k is any commutative ring; modules are simplicial complexes, semifree levelwise, inverting total quasi-isomorphisms. -/
noncomputable def simplicialModuleFamily : SSet.{u + 1} :=
  relativeLocalization (SimplicialModuleTuple.proj k) (SimplicialModuleTuple.quasiIsoEdges k)

/-- The map of the family of modules to simplicial algebras and pointed finite sets. -/
noncomputable def simplicialModuleFamilyProj : simplicialModuleFamily k ⟶
    (nerve (SimplicialObject (CommAlgCat.{u} k)) : SSet.{u + 1}) ⊗ NFin.{u + 1} :=
  relativeLocalization.toBase _ _

end DerivedGeometry
