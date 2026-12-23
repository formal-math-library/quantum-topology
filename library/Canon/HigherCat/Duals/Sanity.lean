import Canon.HigherCat.Duals
import Canon.Bordism.PositivePoint
import Canon.HigherCat.Adjoints.Sanity
import Canon.HigherCat.Duals.Witnesses.PicardDuals
import Canon.HigherCat.Duals.Witnesses.VectDuals
import Canon.HigherCat.DwyerKan.Sanity
import Canon.HigherCat.Gamma.Sanity
import Canon.HigherCat.NFold.Sanity
import Canon.HigherCat.Extension
import Canon.HigherCat.KMonoidal
import Canon.Lemmas.AdditionalLemmas.FramedCurves.Duality
import Canon.Lemmas.HigherCat.GammaSmashPair
import Canon.Lemmas.HigherCat.LoopDelooping
import Canon.Lemmas.HigherCat.LoopGammaMonoidal
import Canon.Lemmas.HigherCat.LoopingCell
import Canon.Lemmas.HigherCat.SegalVertexLift
import Canon.Lemmas.HigherCat.SparseGamma
import Canon.Lemmas.HigherCat.TwoMonoid
import Canon.Models.FurtherNotions.RigidDuals
import Mathlib.Algebra.Group.Submonoid.Operations

/-!
# Tests of the bar construction, the delooping, duals and fully dualizable objects

The bar construction of a functor `A` from Segal's category is computed on its levels and on the
faces and the degeneracy of its new direction: the inner face is the monoidal product, the outer
faces are the two projections and the degeneracy is the unit. For a symmetric monoidal `A` with Kan
levels the looping of the bar construction at its object gives `A⟨1⟩` back, level by level. Adjoints
in the bar construction above dimension one are adjoints in `A⟨1⟩`, so that having duals means that
the bar construction has adjoints.

The smash product of pointed maps is computed on pairs. The delooping `B A` is the functor out
of Segal's category whose value at `⟨m⟩` is the bar construction of `⟨j⟩ ↦ A(⟨j⟩ ∧ ⟨m⟩)`: its
levels and maps are computed, its value at `⟨1⟩` is the bar construction of `A`, and the
iterated deloopings are unfolded. For a symmetric monoidal n-fold Segal space `A` with Kan
levels, `B A` is a symmetric monoidal (n+1)-fold Segal space whose values are connected, whose
monoidal product and unit on 1-morphisms are those of `A`; the looping of `B A` maps to `A` by
a map of functors out of Segal's category that is a weak homotopy equivalence in every level,
and the `k`-fold looping of the `k`-fold delooping gives `A` back, level by level. The monoid
with two elements ordered by equality, which has two objects that are not equivalent, is not a
delooping. The delooping of a functor that is not symmetric monoidal need not be symmetric
monoidal.

Regarded one dimension higher, `A` has duals exactly when it has duals and `A⟨1⟩` admits
adjoints for its morphisms of the highest dimension; for functors to spaces, symmetric monoidal
`∞`-groupoids, having duals does not depend on the dimension and makes every object
invertible. The simplicial abelian groups give Picard `∞`-groupoids with duals, among them the
even and the odd line with their signs as paths; a commutative monoid with only identity
morphisms has duals, in every dimension, exactly when it is a group. A simplicial commutative
monoid that is a Kan complex has duals, in every dimension, exactly when every vertex has an
inverse up to a path, and its fully dualizable objects are the vertices with such an inverse;
in the nerve of the contractible groupoid on the natural numbers the duals are not inverses.

The test objects are the preordered commutative monoids `M`, symmetric monoidal categories with
at most one morphism between two objects: the bar construction of `HigherCat.orderedGamma M` is the
double nerve of `M`, and `M` has duals exactly when every element `x` has a `y` with
`1 ≤ x * y` and `x * y ≤ 1`. The integers under addition have duals and the natural numbers do
not. The fully dualizable objects are the essential image of a universal object with duals
whenever one is given. The fully dualizable objects of `M` are exactly the elements with a
dual: natural transformations of functors from Segal's category preserve duals, and the
elements with a dual form a submonoid that has duals. So every integer is fully dualizable, and
the natural number `1` is not.

A test object that is not thin is the symmetric monoidal category of the line and the zero
space over the field with two elements, `HigherCat.zeroLineGamma`: the zero space is its own
dual, by zero maps, without being invertible. It has duals, so the zero space is fully
dualizable; regarded as a symmetric monoidal 2-category with only identity 2-morphisms, the
same category has the zero space as an object that is not fully dualizable, since the
coevaluation of a dual would need an adjoint, while the line stays fully dualizable: it comes
from the trivial symmetric monoidal category, which has duals in every dimension. For this,
equivalent objects of a category regarded as a 2-category with only identity 2-morphisms are
shown to be equivalent in the category.

The vector spaces over a field under the tensor product, `HigherCat.vectGamma`, do not have
duals, the finite-dimensional ones, `HigherCat.fdVectGamma`, have duals, and a vector space is
fully dualizable exactly when it is finite-dimensional.

The source of the natural transformation has to be symmetric monoidal: the tuples of bits with at
most four entries `1`, `HigherCat.sparseGamma`, have duals without being symmetric monoidal, and
the bit `1` is not fully dualizable.

A symmetric monoidal category, regarded as a symmetric monoidal `(∞, 1)`-category, has duals exactly
when each of its objects has a right dual. So the oriented bordisms between closed manifolds of one
dimension, up to diffeomorphism, have duals, and the positive point is fully dualizable.

The framed bordisms of dimension one have duals too, and the positive point is fully dualizable
among them. The same holds for the symmetric monoidal `(∞, n)`-category of framed bordisms for every
`n ≥ 1`: this is the theorem `FurtherNotions.exists_framedBord` of
`Canon.Bridge.Proofs.HigherBord.BordismCategories`.
-/

namespace HigherCat

universe u

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory

open NUpleSimplicialSpace (extensionFunctor)

/-- The morphism from `⟨2⟩` to `⟨1⟩` of Segal's category sending both `1` and `2` to `1`; a
functor out of Segal's category sends it to the monoidal product. -/
def foldTwo : @Quiver.Hom SegalGamma _ (2 : ℕ) (1 : ℕ) :=
  InducedCategory.homMk
    { toFun := ![0, 1, 1]
      map_point := rfl }

/-- The morphism from `⟨0⟩` to `⟨1⟩` of Segal's category; a functor out of Segal's category
sends it to the inclusion of the unit object. -/
def unitZero : @Quiver.Hom SegalGamma _ (0 : ℕ) (1 : ℕ) :=
  InducedCategory.homMk
    { toFun := fun _ => 0
      map_point := rfl }

/-- Segal's functor sends the inner face of the 2-simplex to the fold map. -/
theorem ofSimplex_map_δ_one :
    SegalGamma.ofSimplex.map (SimplexCategory.δ (1 : Fin 3)).op = foldTwo := by
  apply InducedCategory.hom_ext
  apply Pointed.Hom.ext
  funext j
  fin_cases j <;> decide

/-- Segal's functor sends the face of the 2-simplex opposite to the vertex `0` to the Segal
morphism keeping the second element. -/
theorem ofSimplex_map_δ_zero :
    SegalGamma.ofSimplex.map (SimplexCategory.δ (0 : Fin 3)).op = SegalGamma.segalMorphism 2 1 := by
  apply InducedCategory.hom_ext
  apply Pointed.Hom.ext
  funext j
  fin_cases j <;> decide

/-- Segal's functor sends the face of the 2-simplex opposite to the vertex `2` to the Segal
morphism keeping the first element. -/
theorem ofSimplex_map_δ_two :
    SegalGamma.ofSimplex.map (SimplexCategory.δ (2 : Fin 3)).op = SegalGamma.segalMorphism 2 0 := by
  apply InducedCategory.hom_ext
  apply Pointed.Hom.ext
  funext j
  fin_cases j <;> decide

/-- Segal's functor sends the degeneracy of the 1-simplex to the map from `⟨0⟩` to `⟨1⟩`. -/
theorem ofSimplex_map_σ_zero :
    SegalGamma.ofSimplex.map (SimplexCategory.σ (0 : Fin 1)).op = unitZero := by
  apply InducedCategory.hom_ext
  apply Pointed.Hom.ext
  funext j
  fin_cases j
  decide

section Delooping

variable {n : ℕ} (A : SegalGamma ⥤ NUpleSimplicialSpace.{u} n)

/-- The level `(m, k_1, …, k_n)` of the bar construction is the level `(k_1, …, k_n)` of `A⟨m⟩`. -/
theorem deloopingSpace_obj (m : SimplexCategory) (k : Fin n → SimplexCategory) :
    (deloopingSpace A).obj (op ((consFunctor n).obj (m, k))) = (A.obj (m.len : ℕ)).obj (op k) :=
  rfl

/-- The space of objects of the bar construction of a symmetric monoidal n-fold Segal space is
weakly contractible: the bar construction has essentially a single object. -/
theorem isWeakEquivalence_deloopingSpace_obj_zero (hA : IsSymmetricMonoidal A)
    (f : (deloopingSpace A).obj (op (zeroIndex n.succ)) ⟶ Δ[0]) : IsWeakEquivalence f :=
  isWeakEquivalence_obj_zero_to_stdSimplex_zero hA (op (zeroIndex n)) f

/-- A multi-index of length `n + 1` is its first entry put in front of the others. -/
theorem consFunctor_obj_zero_succ (L : Fin (n + 1) → SimplexCategory) :
    (consFunctor n).obj (L 0, fun j => L j.succ) = L :=
  funext (Fin.cases rfl fun _ => rfl)

/-- The arrows of the bar construction are the objects of `A`: the level `(1, k)` of the bar
construction, the target of the cell map of its looping, is the level `k` of `A⟨1⟩`. -/
theorem deloopingSpace_obj_loopIndex_one (k : Fin n → SimplexCategory) :
    (deloopingSpace A).obj (op (NUpleSimplicialSpace.loopIndex 1 k)) = (A.obj (1 : ℕ)).obj (op k) :=
  rfl

/-- The looping of the bar construction is `A`: for a symmetric monoidal n-fold Segal space `A`
whose levels are Kan complexes, the cell map from each level of the looping of the bar construction
at an object to the same level of `A⟨1⟩`, which forgets the paths of the homotopy fibre, is a weak
homotopy equivalence. The 1-morphisms from the object of the bar construction to itself are the
objects of `A`, in every dimension. -/
theorem isWeakEquivalence_toCell_looping_deloopingSpace (hA : IsSymmetricMonoidal A)
    (hK : ∀ (m : SegalGamma) (k : Fin n → SimplexCategory),
      SSet.KanComplex ((A.obj m).obj (op k)))
    (x : (deloopingSpace A).Obj) (k : Fin n → SimplexCategory) :
    IsWeakEquivalence (NUpleSimplicialSpace.iteratedLooping.toCell 1 (deloopingSpace A) x k) := by
  refine NUpleSimplicialSpace.isWeakEquivalence_toCell 1 (deloopingSpace A) x (fun M => ?_)
    (fun L i hi h0 _ => ?_) k
  · obtain ⟨L⟩ := M
    rw [← consFunctor_obj_zero_succ L]
    exact hK _ _
  · obtain rfl : i = 0 := Fin.ext (Nat.lt_one_iff.1 hi)
    rw [← consFunctor_obj_zero_succ L, h0]
    have e : (Δ[0] : SSet.{u}) ≅ MonoidalCategory.tensorUnit SSet.{u} :=
      SSet.stdSimplex.isTerminalObj₀.uniqueUpToIso CartesianMonoidalCategory.isTerminalTensorUnit
    have h := isWeakEquivalence_obj_zero_to_stdSimplex_zero hA (op fun j => L j.succ)
      (CartesianMonoidalCategory.toUnit _ ≫ e.inv)
    have h' := h.comp (isWeakEquivalence_of_isIso e.hom)
    rwa [Category.assoc, e.inv_hom_id, Category.comp_id] at h'

/-- The maps of the bar construction in its first direction are the maps of `A` along Segal's
functor: a monotone map `θ` from `⦋m'⦌` to `⦋m⦌` acts by the map from `A⟨m⟩` to `A⟨m'⟩` induced by
the pointed map from `⟨m⟩` to `⟨m'⟩` sending `j` to the least `i` with `j ≤ θ i`. -/
theorem deloopingSpace_map_cons {m m' : SimplexCategory} (θ : m' ⟶ m)
    (k : Fin n → SimplexCategory) :
    (deloopingSpace A).map ((consFunctor n).map ((θ, 𝟙 k) : (m', k) ⟶ (m, k))).op =
      (A.map (SegalGamma.ofSimplex.map θ.op)).app (op k) := by
  change ((SegalGamma.ofSimplex ⋙ A).map θ.op).app (op k) ≫
    ((SegalGamma.ofSimplex ⋙ A).obj (op m')).map (𝟙 (op k)) = _
  rw [CategoryTheory.Functor.map_id, Category.comp_id]
  rfl

/-- The inner face of the first direction of the bar construction is the map induced by the fold map
from `⟨2⟩` to `⟨1⟩`: the monoidal product composes the 1-morphisms of the bar construction. -/
theorem deloopingSpace_map_inner_face (k : Fin n → SimplexCategory) :
    (deloopingSpace A).map ((consFunctor n).map
        ((SimplexCategory.δ (1 : Fin 3), 𝟙 k) : ((⦋1⦌ : SimplexCategory), k) ⟶ (⦋2⦌, k))).op =
      (A.map foldTwo).app (op k) := by
  rw [deloopingSpace_map_cons, ofSimplex_map_δ_one]
  rfl

/-- The two outer faces of the first direction of the bar construction are the maps induced by the
two Segal morphisms from `⟨2⟩` to `⟨1⟩`: they give the two factors of a composable pair. -/
theorem deloopingSpace_map_outer_faces (k : Fin n → SimplexCategory) :
    (deloopingSpace A).map ((consFunctor n).map
        ((SimplexCategory.δ (0 : Fin 3), 𝟙 k) : ((⦋1⦌ : SimplexCategory), k) ⟶ (⦋2⦌, k))).op =
      (A.map (SegalGamma.segalMorphism 2 1)).app (op k) ∧
    (deloopingSpace A).map ((consFunctor n).map
        ((SimplexCategory.δ (2 : Fin 3), 𝟙 k) : ((⦋1⦌ : SimplexCategory), k) ⟶ (⦋2⦌, k))).op =
      (A.map (SegalGamma.segalMorphism 2 0)).app (op k) := by
  constructor
  · rw [deloopingSpace_map_cons, ofSimplex_map_δ_zero]
    rfl
  · rw [deloopingSpace_map_cons, ofSimplex_map_δ_two]
    rfl

/-- The degeneracy of the first direction of the bar construction is the map induced by the map from
`⟨0⟩` to `⟨1⟩`: the identity 1-morphism of the bar construction is the unit object. -/
theorem deloopingSpace_map_degeneracy (k : Fin n → SimplexCategory) :
    (deloopingSpace A).map ((consFunctor n).map
        ((SimplexCategory.σ (0 : Fin 1), 𝟙 k) : ((⦋1⦌ : SimplexCategory), k) ⟶ (⦋0⦌, k))).op =
      (A.map unitZero).app (op k) := by
  rw [deloopingSpace_map_cons, ofSimplex_map_σ_zero]
  rfl

end Delooping

/-! ### The smash product on Segal's category -/

section Smash

open InfinityCat

variable {a a' b b' : ℕ} (f : @Quiver.Hom SegalGamma _ a a') (g : @Quiver.Hom SegalGamma _ b b')

/-- The smash product of two pointed maps `f` and `g` sends the pair `(x, y)` to the pair
`(f x, g y)` when neither `f x` nor `g y` is the base point. -/
theorem smash_map_pair (x : Fin a) (y : Fin b) (x' : Fin a') (y' : Fin b')
    (hx : f.hom.toFun x.succ = x'.succ) (hy : g.hom.toFun y.succ = y'.succ) :
    (SegalGamma.smash.map (X := ((a : ℕ), (b : ℕ))) (Y := ((a' : ℕ), (b' : ℕ)))
        (f, g)).hom.toFun (finProdFinEquiv (x, y)).succ = (finProdFinEquiv (x', y')).succ := by
  rw [SegalGamma.smash_map_hom_toFun_succ, FinPtd.ofGamma_map_apply_of_eq_succ f x x' hx,
    FinPtd.ofGamma_map_apply_of_eq_succ g y y' hy]
  rfl

/-- The smash product of two pointed maps `f` and `g` sends the pair `(x, y)` to the base point
when `f x` is the base point. -/
theorem smash_map_pair_of_left (x : Fin a) (y : Fin b) (hx : f.hom.toFun x.succ = 0) :
    (SegalGamma.smash.map (X := ((a : ℕ), (b : ℕ))) (Y := ((a' : ℕ), (b' : ℕ)))
        (f, g)).hom.toFun (finProdFinEquiv (x, y)).succ = 0 := by
  rw [SegalGamma.smash_map_hom_toFun_succ, FinPtd.ofGamma_map_apply_of_eq_zero f x hx]
  rfl

/-- The smash product of two pointed maps `f` and `g` sends the pair `(x, y)` to the base point
when `g y` is the base point. -/
theorem smash_map_pair_of_right (x : Fin a) (y : Fin b) (hy : g.hom.toFun y.succ = 0) :
    (SegalGamma.smash.map (X := ((a : ℕ), (b : ℕ))) (Y := ((a' : ℕ), (b' : ℕ)))
        (f, g)).hom.toFun (finProdFinEquiv (x, y)).succ = 0 := by
  rw [SegalGamma.smash_map_hom_toFun_succ, FinPtd.ofGamma_map_apply_of_eq_zero g y hy]
  cases FinPtd.ofGamma.{0}.map f x <;> rfl

/-- The map `⟨j⟩ ∧ g`, through which a pointed map `g` acts on the levels of the delooping,
sends the pair `(x, y)` to the pair `(x, g y)` when `g y` is not the base point. -/
theorem smashRight_map_app_pair (j : ℕ) (x : Fin j) (y : Fin b) (y' : Fin b')
    (hy : g.hom.toFun y.succ = y'.succ) :
    ((SegalGamma.smashRight.map g).app (j : ℕ)).hom.toFun (finProdFinEquiv (x, y)).succ =
      (finProdFinEquiv (x, y')).succ :=
  smash_map_pair (CategoryStruct.id (obj := SegalGamma) j) g x y x y' rfl hy

/-- The map `⟨j⟩ ∧ g` sends the pair `(x, y)` to the base point when `g y` is the base
point. -/
theorem smashRight_map_app_pair_of_eq_zero (j : ℕ) (x : Fin j) (y : Fin b)
    (hy : g.hom.toFun y.succ = 0) :
    ((SegalGamma.smashRight.map g).app (j : ℕ)).hom.toFun (finProdFinEquiv (x, y)).succ = 0 :=
  smash_map_pair_of_right (CategoryStruct.id (obj := SegalGamma) j) g x y hy

/-- The map `f ∧ ⟨m⟩`, the structure map of the bar construction of `⟨j⟩ ↦ A(⟨j⟩ ∧ ⟨m⟩)`, sends
the pair `(x, y)` to the pair `(f x, y)` when `f x` is not the base point. -/
theorem smashRight_obj_map_pair (m : ℕ) (x : Fin a) (y : Fin m) (x' : Fin a')
    (hx : f.hom.toFun x.succ = x'.succ) :
    ((SegalGamma.smashRight.obj (m : ℕ)).map f).hom.toFun (finProdFinEquiv (x, y)).succ =
      (finProdFinEquiv (x', y)).succ :=
  smash_map_pair f (CategoryStruct.id (obj := SegalGamma) m) x y x' y hx rfl

end Smash

/-! ### The delooping as a functor out of Segal's category -/

section DeloopingGamma

variable {n : ℕ} (A : SegalGamma ⥤ NUpleSimplicialSpace.{u} n)

/-- The value at `⟨m⟩` of the delooping of `A` is the bar construction of the functor
`⟨j⟩ ↦ A(⟨j⟩ ∧ ⟨m⟩)`. -/
theorem delooping_obj (m : SegalGamma) :
    (delooping A).obj m = deloopingSpace (SegalGamma.smashRight.obj m ⋙ A) :=
  rfl

/-- The level `(l, k_1, …, k_n)` of the value at `⟨m⟩` of the delooping of `A` is the level
`(k_1, …, k_n)` of `A⟨l m⟩`, the value of `A` at the smash product of `⟨l⟩` and `⟨m⟩`. -/
theorem delooping_obj_obj (m l : ℕ) (k : Fin n → SimplexCategory) :
    ((delooping A).obj (m : SegalGamma)).obj (op ((consFunctor n).obj (⦋l⦌, k))) =
      (A.obj ((l * m : ℕ) : SegalGamma)).obj (op k) :=
  rfl

/-- A pointed map `g` from `⟨m⟩` to `⟨m'⟩` acts on the level `(l, k_1, …, k_n)` of the delooping
of `A` by the map that `A` assigns to the smash product of `⟨l⟩` with `g`. -/
theorem delooping_map_app {m m' : SegalGamma} (g : m ⟶ m') (l : ℕ)
    (k : Fin n → SimplexCategory) :
    ((delooping A).map g).app (op ((consFunctor n).obj (⦋l⦌, k))) =
      (A.map ((SegalGamma.smashRight.map g).app (l : ℕ))).app (op k) :=
  rfl

/-- The maps of the delooping, computed on a test object. For the functor that sends `⟨m⟩` to the
constant space on the set `⟨m⟩`, the level `(l, k_1, …, k_n)` of the value at `⟨m⟩` of the
delooping is the set `⟨l⟩ ∧ ⟨m⟩` of pairs, and a pointed map `g` from `⟨m⟩` to `⟨m'⟩` acts on
the second entries: it sends the pair `(x, y)` to the pair `(x, g y)` when `g y` is not the
base point. -/
theorem delooping_constSetGamma_map_app_pair {m m' : ℕ} (g : @Quiver.Hom SegalGamma _ m m')
    (l : ℕ) (k : Fin n → SimplexCategory) (c : SimplexCategoryᵒᵖ) (x : Fin l) (y : Fin m)
    (y' : Fin m') (hy : g.hom.toFun y.succ = y'.succ) :
    (((delooping (constSetGamma.{u} n)).map g).app (op ((consFunctor n).obj (⦋l⦌, k)))).app c
        (ULift.up (finProdFinEquiv (x, y)).succ) =
      ULift.up (finProdFinEquiv (x, y')).succ :=
  congrArg ULift.up (smashRight_map_app_pair g l x y y' hy)

/-- On the same test object, a pointed map `g` sends the pair `(x, y)` to the base point when
`g y` is the base point. -/
theorem delooping_constSetGamma_map_app_pair_of_eq_zero {m m' : ℕ}
    (g : @Quiver.Hom SegalGamma _ m m') (l : ℕ) (k : Fin n → SimplexCategory)
    (c : SimplexCategoryᵒᵖ) (x : Fin l) (y : Fin m) (hy : g.hom.toFun y.succ = 0) :
    (((delooping (constSetGamma.{u} n)).map g).app (op ((consFunctor n).obj (⦋l⦌, k)))).app c
        (ULift.up (finProdFinEquiv (x, y)).succ) =
      ULift.up 0 :=
  congrArg ULift.up (smashRight_map_app_pair_of_eq_zero g l x y hy)

/-- On the same test object, the structure maps of the new direction act on the first entries
of the pairs: the map of the level `(l, k_1, …, k_n)` of the value at `⟨m⟩` given by a monotone
map `θ` from `⦋l'⦌` to `⦋l⦌` sends the pair `(x, y)` to the pair `(x', y)` when the pointed map
that Segal's functor assigns to `θ` sends `x` to `x'`. -/
theorem delooping_constSetGamma_obj_map_pair (m : ℕ) {l l' : ℕ} (θ : ⦋l'⦌ ⟶ ⦋l⦌)
    (k : Fin n → SimplexCategory) (c : SimplexCategoryᵒᵖ) (x : Fin l) (y : Fin m) (x' : Fin l')
    (hx : (SegalGamma.ofSimplex.map θ.op).hom.toFun x.succ = x'.succ) :
    (((delooping (constSetGamma.{u} n)).obj (m : ℕ)).map ((consFunctor n).map
        ((θ, 𝟙 k) : ((⦋l'⦌ : SimplexCategory), k) ⟶ (⦋l⦌, k))).op).app c
        (ULift.up (finProdFinEquiv (x, y)).succ) =
      ULift.up (finProdFinEquiv (x', y)).succ := by
  have h := deloopingSpace_map_cons
    (SegalGamma.smashRight.obj (m : ℕ) ⋙ constSetGamma.{u} n) θ k
  refine (congrArg (fun t => t.app c (ULift.up (finProdFinEquiv (x, y)).succ)) h).trans ?_
  exact congrArg ULift.up (smashRight_obj_map_pair (SegalGamma.ofSimplex.map θ.op) m x y x' hx)

/-- The underlying (n+1)-uple simplicial space of the delooping of `A`, its value at `⟨1⟩`, is
the bar construction of `A`: smashing with `⟨1⟩` changes nothing. -/
def deloopingObjOneIso : (delooping A).obj (1 : ℕ) ≅ deloopingSpace A :=
  (deloopingSpaceFunctor n).mapIso
    (Functor.isoWhiskerRight SegalGamma.smashRightOneIso A ≪≫ A.leftUnitor)

/-- The delooping taken no times is `A` itself. -/
theorem iteratedDelooping_zero : iteratedDelooping 0 A = A :=
  rfl

/-- One more delooping is the delooping of the iterated delooping. -/
theorem iteratedDelooping_succ (k : ℕ) :
    iteratedDelooping (k + 1) A = delooping (iteratedDelooping k A) :=
  rfl

/-- The delooping taken once is the delooping. -/
theorem iteratedDelooping_one : iteratedDelooping 1 A = delooping A :=
  rfl

/-- The level `(l₂, l₁, k_1, …, k_n)` of the value at `⟨m⟩` of the twofold delooping of `A` is the
level `(k_1, …, k_n)` of `A⟨l₁ (l₂ m)⟩`, the value of `A` at the smash product of `⟨l₁⟩`, `⟨l₂⟩`
and `⟨m⟩`. -/
theorem iteratedDelooping_two_obj_obj (m l₁ l₂ : ℕ) (k : Fin n → SimplexCategory) :
    ((iteratedDelooping 2 A).obj (m : SegalGamma)).obj
        (op ((consFunctor (n + 1)).obj (⦋l₂⦌, (consFunctor n).obj (⦋l₁⦌, k)))) =
      (A.obj ((l₁ * (l₂ * m) : ℕ) : SegalGamma)).obj (op k) :=
  rfl

/-- The bar construction, as a functor of the `Γ`-object, is the restriction along Segal's
functor followed by the functor that puts the simplicial index of a simplicial object in n-uple
simplicial spaces in front of the others. -/
theorem deloopingSpaceFunctor_eq_joinFirst :
    deloopingSpaceFunctor.{u} n =
      (Functor.whiskeringLeft _ _ _).obj SegalGamma.ofSimplex ⋙ joinFirst n :=
  rfl

variable {A}

/-- The delooping of a symmetric monoidal n-fold Segal space has a single object up to
equivalence, with a single identity in every dimension: in each value of the delooping, every
level whose first index is `0` is weakly contractible. -/
theorem isWeakEquivalence_toUnit_delooping_obj_obj_of_zero (hA : IsSymmetricMonoidal A)
    (m : SegalGamma) (L : Fin (n + 1) → SimplexCategory) (hL : L 0 = ⦋0⦌) :
    IsWeakEquivalence (toUnit (((delooping A).obj m).obj (op L))) :=
  hA.isWeakEquivalence_toUnit_delooping_obj_obj m L hL

/-- The value at `⟨0⟩` of the delooping of a symmetric monoidal n-fold Segal space is weakly
contractible in every level, as the value at `⟨0⟩` of every symmetric monoidal object is: it is
not the bar construction of `A`, whose 1-morphisms are the objects of `A`. -/
theorem isWeakEquivalence_toUnit_delooping_obj_zero_obj (hA : IsSymmetricMonoidal A)
    (L : Fin (n + 1) → SimplexCategory) :
    IsWeakEquivalence (toUnit (((delooping A).obj (0 : ℕ)).obj (op L))) :=
  hA.isWeakEquivalence_toUnit_obj_zero _

/-- Each value of the delooping of a symmetric monoidal n-fold Segal space is connected: its
levels with first index `0`, among them its space of objects, are weakly contractible. -/
theorem isJConnected_zero_delooping_obj (hA : IsSymmetricMonoidal A) (m : SegalGamma) :
    IsJConnected 0 ((delooping A).obj m) := by
  intro i hi k
  refine isWeakEquivalence_toUnit_delooping_obj_obj_of_zero hA m _ ?_
  obtain rfl : i = 0 := Fin.ext hi
  rw [freezeFunctor_obj_apply, if_neg (lt_irrefl _), if_pos rfl]

/-- The delooping of a symmetric monoidal n-fold Segal space whose levels are Kan complexes is a
symmetric monoidal (n+1)-fold Segal space. -/
theorem isSymmetricMonoidal_delooping (hA : IsSymmetricMonoidal A)
    (kA : ∀ (m : SegalGamma) K, SSet.KanComplex ((A.obj m).obj K)) :
    IsSymmetricMonoidal (delooping A) :=
  hA.delooping kA

/-- The delooping is defined for every functor out of Segal's category, and the hypothesis that
`A` is symmetric monoidal is needed for the delooping to be so. For the functor that sends `⟨m⟩`
to the constant space on the set `⟨m⟩`, which is not symmetric monoidal, the level `1` of the
new direction of the value at `⟨2⟩` of the delooping is the set `⟨2⟩` of three elements, while
that of the product of the value at `⟨1⟩` with itself has four: the delooping is not symmetric
monoidal. -/
theorem not_isSymmetricMonoidal_delooping_constSetGamma (n : ℕ) :
    ¬ IsSymmetricMonoidal (delooping (constSetGamma.{u} n)) := by
  intro h
  have h2 := h.2 2 (op ((consFunctor n).obj (⦋1⦌, zeroIndex n)))
  have hb := (isWeakEquivalence_pi_lift_discrete_map_iff (fun β : Fin 2 =>
    ULift.map.{0, 0, u, u} ((SegalGamma.smashRight.map
      (SegalGamma.segalMorphism 2 β)).app (1 : ℕ)).hom.toFun)).1 h2
  have hc : Fintype.card (ULift.{u} (Fin (1 * 2 + 1))) =
      Fintype.card (Fin 2 → ULift.{u} (Fin (1 * 1 + 1))) :=
    Fintype.card_congr (Equiv.ofBijective _ hb)
  simp at hc

/-- The underlying (n+1)-uple simplicial space of the delooping of a symmetric monoidal n-fold
Segal space whose levels are Kan complexes is an (n+1)-fold Segal space. -/
theorem isNFoldSegal_delooping_obj_one (hA : IsSymmetricMonoidal A)
    (kA : ∀ (m : SegalGamma) K, SSet.KanComplex ((A.obj m).obj K)) :
    IsNFoldSegal ((delooping A).obj (1 : ℕ)) :=
  (hA.delooping kA).1 _

/-- Smashing the fold map from `⟨2⟩` to `⟨1⟩` with `⟨1⟩` on the left gives the fold map. -/
theorem smashRight_map_foldTwo_app_one :
    (SegalGamma.smashRight.map foldTwo).app (1 : ℕ) = foldTwo := by
  apply InducedCategory.hom_ext
  apply Pointed.Hom.ext
  funext j
  fin_cases j <;> decide

/-- Smashing the map from `⟨0⟩` to `⟨1⟩` with `⟨1⟩` on the left gives that map again. -/
theorem smashRight_map_unitZero_app_one :
    (SegalGamma.smashRight.map unitZero).app (1 : ℕ) = unitZero := by
  apply InducedCategory.hom_ext
  apply Pointed.Hom.ext
  funext j
  fin_cases j
  decide

/-- The looping of the delooping is `A`, as symmetric monoidal objects. For a symmetric monoidal
n-fold Segal space `A` whose levels are Kan complexes and any object `e` of the value at `⟨0⟩`
of its delooping, the map from the looping of the delooping at `e` to `A` that sends a loop to
the 1-morphism under it, a point of `A(⟨1⟩ ∧ ⟨m⟩) = A⟨m⟩`, is a map of functors out of Segal's
category, and it is a weak homotopy equivalence in every level of every value. -/
theorem isWeakEquivalence_loopDeloopingHom_app_app (hA : IsSymmetricMonoidal A)
    (kA : ∀ (m : SegalGamma) K, SSet.KanComplex ((A.obj m).obj K))
    (e : ((delooping A).obj (0 : ℕ)).Obj) (m : SegalGamma) (K : (Fin n → SimplexCategory)ᵒᵖ) :
    IsWeakEquivalence (((loopDeloopingHom A e).app m).app K) :=
  hA.isWeakEquivalence_loopDeloopingHom_app_app kA e m K

/-- The looping of the delooping of a symmetric monoidal n-fold Segal space whose levels are
Kan complexes is again a symmetric monoidal n-fold Segal space, levelwise weakly equivalent to
the given one as a functor out of Segal's category. -/
theorem isSymmetricMonoidal_loopGamma_delooping (hA : IsSymmetricMonoidal A)
    (kA : ∀ (m : SegalGamma) K, SSet.KanComplex ((A.obj m).obj K))
    (e : ((delooping A).obj (0 : ℕ)).Obj) :
    IsSymmetricMonoidal (loopGamma 1 (delooping A) e) ∧
      ∃ Z : loopGamma 1 (delooping A) e ⟶ A, ∀ m K, IsWeakEquivalence ((Z.app m).app K) :=
  ⟨IsSymmetricMonoidal.loopGamma (k := 1) (hA.delooping kA) e,
    loopDeloopingHom A e, hA.isWeakEquivalence_loopDeloopingHom_app_app kA e⟩

variable (A)

/-- The monoidal product that the delooping inherits is that of `A`: on the 1-morphisms of the
delooping, the levels `(1, k_1, …, k_n)`, which are the levels `(k_1, …, k_n)` of `A⟨2⟩` and of
`A⟨1⟩`, the fold map from `⟨2⟩` to `⟨1⟩` acts as it does on `A`. By
`deloopingSpace_map_inner_face` the same map composes these 1-morphisms. -/
theorem delooping_map_foldTwo_app (k : Fin n → SimplexCategory) :
    ((delooping A).map foldTwo).app (op ((consFunctor n).obj (⦋1⦌, k))) =
      (A.map foldTwo).app (op k) := by
  rw [delooping_map_app, smashRight_map_foldTwo_app_one]
  rfl

/-- The unit of the monoidal product that the delooping inherits is that of `A`: on the levels
`(1, k_1, …, k_n)` the map from `⟨0⟩` to `⟨1⟩` acts as it does on `A`. -/
theorem delooping_map_unitZero_app (k : Fin n → SimplexCategory) :
    ((delooping A).map unitZero).app (op ((consFunctor n).obj (⦋1⦌, k))) =
      (A.map unitZero).app (op k) := by
  rw [delooping_map_app, smashRight_map_unitZero_app_one]
  rfl

end DeloopingGamma

/-! ### Levels of the iterated deloopings -/

section Iterated

/-- The number `l_1 ⋯ l_k m` for a multi-index `(l_k, …, l_1, k_1, …, k_n)`: the number of
elements other than the base point of the smash product of `⟨l_1⟩, …, ⟨l_k⟩` and `⟨m⟩`. -/
def iteratedSmashIndex : (k : ℕ) → {n : ℕ} → (Fin (n + k) → SimplexCategory) → ℕ → ℕ :=
  @fun k n L m => match k, n, L, m with
  | 0, _, _, m => m
  | k + 1, _, L, m => iteratedSmashIndex k (fun j => L j.succ) ((L 0).len * m)

/-- The multi-index `(k_1, …, k_n)` of the last `n` entries of a multi-index
`(l_k, …, l_1, k_1, …, k_n)`. -/
def dropIndex : (k : ℕ) → {n : ℕ} → (Fin (n + k) → SimplexCategory) → Fin n → SimplexCategory :=
  @fun k n L => match k, n, L with
  | 0, _, L => L
  | k + 1, _, L => dropIndex k fun j => L j.succ

/-- The level `(l_k, …, l_1, k_1, …, k_n)` of the value at `⟨m⟩` of the `k`-fold delooping of
`A` is the level `(k_1, …, k_n)` of `A⟨l_1 ⋯ l_k m⟩`, the value of `A` at the smash product of
`⟨l_1⟩, …, ⟨l_k⟩` and `⟨m⟩`. -/
theorem iteratedDelooping_obj_obj :
    ∀ (k : ℕ) {n : ℕ} (A : SegalGamma ⥤ NUpleSimplicialSpace.{u} n) (m : ℕ)
      (L : Fin (n + k) → SimplexCategory),
      ((iteratedDelooping k A).obj (m : SegalGamma)).obj (op L) =
        (A.obj ((iteratedSmashIndex k L m : ℕ) : SegalGamma)).obj (op (dropIndex k L)) :=
  @fun k n A m L => match k, n, A, m, L with
  | 0, _, _, _, _ => rfl
  | k + 1, _, A, m, L => iteratedDelooping_obj_obj k A ((L 0).len * m) fun j => L j.succ

/-- The smash product of `⟨l_1⟩, …, ⟨l_k⟩` and `⟨0⟩` is `⟨0⟩`. -/
theorem iteratedSmashIndex_zero :
    ∀ (k : ℕ) {n : ℕ} (L : Fin (n + k) → SimplexCategory), iteratedSmashIndex k L 0 = 0 :=
  @fun k n L => match k, n, L with
  | 0, _, _ => rfl
  | k + 1, _, L => iteratedSmashIndex_zero k fun j => L j.succ

/-- The smash product of `⟨l_1⟩, …, ⟨l_k⟩` and `⟨m⟩` is `⟨0⟩` as soon as one of the `l_i` is
`0`. -/
theorem iteratedSmashIndex_eq_zero :
    ∀ (k : ℕ) {n : ℕ} (L : Fin (n + k) → SimplexCategory) (m : ℕ) (i : Fin (n + k)),
      (i : ℕ) < k → L i = ⦋0⦌ → iteratedSmashIndex k L m = 0 :=
  @fun k n L m i hi hL => match k, n, L, m, i, hi, hL with
  | 0, _, _, _, _, hi, _ => absurd hi (Nat.not_lt_zero _)
  | k + 1, _, L, m, i, hi, hL => by
    induction i using Fin.cases with
    | zero =>
      show iteratedSmashIndex k (fun j => L j.succ) ((L 0).len * m) = 0
      rw [hL]
      show iteratedSmashIndex k (fun j => L j.succ) (0 * m) = 0
      rw [Nat.zero_mul]
      exact iteratedSmashIndex_zero k _
    | succ i =>
      exact iteratedSmashIndex_eq_zero k (fun j => L j.succ) _ i (Nat.lt_of_succ_lt_succ hi) hL

/-- The smash product of `k` copies of `⟨1⟩` and `⟨m⟩` is `⟨m⟩`. -/
theorem iteratedSmashIndex_loopIndex :
    ∀ (k : ℕ) {n : ℕ} (K : Fin n → SimplexCategory) (m : ℕ),
      iteratedSmashIndex k (NUpleSimplicialSpace.loopIndex k K) m = m :=
  @fun k n K m => match k, n, K, m with
  | 0, _, _, _ => rfl
  | k + 1, _, K, m =>
    (iteratedSmashIndex_loopIndex k K (1 * m)).trans (Nat.one_mul m)

/-- The last entries of the multi-index `(1, …, 1, K)` are those of `K`. -/
theorem dropIndex_loopIndex :
    ∀ (k : ℕ) {n : ℕ} (K : Fin n → SimplexCategory),
      dropIndex k (NUpleSimplicialSpace.loopIndex k K) = K :=
  @fun k n K => match k, n, K with
  | 0, _, _ => rfl
  | k + 1, _, K => dropIndex_loopIndex k K

variable {n : ℕ} {A : SegalGamma ⥤ NUpleSimplicialSpace.{u} n}

/-- The `k`-fold delooping of a symmetric monoidal n-fold Segal space has a single object, a
single 1-morphism, and so on up to a single `(k - 1)`-morphism, up to equivalence: in each of
its values, every level with a `0` at one of the first `k` places is weakly contractible. -/
theorem isWeakEquivalence_toUnit_iteratedDelooping_obj_obj_of_zero (hA : IsSymmetricMonoidal A)
    (k m : ℕ) (L : Fin (n + k) → SimplexCategory) (i : Fin (n + k)) (hi : (i : ℕ) < k)
    (hL : L i = ⦋0⦌) :
    IsWeakEquivalence (toUnit (((iteratedDelooping k A).obj (m : SegalGamma)).obj (op L))) := by
  have h : ∀ (X : SSet.{u}), X = (A.obj (0 : ℕ)).obj (op (dropIndex k L)) →
      IsWeakEquivalence (toUnit X) := by
    rintro X rfl
    exact hA.isWeakEquivalence_toUnit_obj_zero _
  refine h _ ?_
  rw [iteratedDelooping_obj_obj, iteratedSmashIndex_eq_zero k L m i hi hL]

/-- The `k`-fold looping of the `k`-fold delooping is `A`: for a symmetric monoidal n-fold Segal
space `A` whose levels are Kan complexes, the cell map from each level of the `k`-fold looping
of a value of the `k`-fold delooping, at any object, to the level `(1, …, 1, K)` of that value
is a weak homotopy equivalence. That level of the value at `⟨m⟩` is the level `K` of `A⟨m⟩`. -/
theorem isWeakEquivalence_toCell_iteratedLooping_iteratedDelooping (hA : IsSymmetricMonoidal A)
    (kA : ∀ (m : SegalGamma) K, SSet.KanComplex ((A.obj m).obj K)) (k m : ℕ)
    (x : ((iteratedDelooping k A).obj (m : SegalGamma)).Obj) (K : Fin n → SimplexCategory) :
    IsWeakEquivalence (NUpleSimplicialSpace.iteratedLooping.toCell k
      ((iteratedDelooping k A).obj (m : SegalGamma)) x K) :=
  NUpleSimplicialSpace.isWeakEquivalence_toCell k _ x
    (kanComplex_iteratedDelooping_obj_obj k kA _)
    (fun L i hi hL _ => isWeakEquivalence_toUnit_iteratedDelooping_obj_obj_of_zero hA k m L i hi hL)
    K

/-- The level `(1, …, 1, K)` of the value at `⟨m⟩` of the `k`-fold delooping of `A`, the target
of the cell map of its `k`-fold looping, is the level `K` of `A⟨m⟩`. -/
theorem iteratedDelooping_obj_obj_loopIndex (A : SegalGamma ⥤ NUpleSimplicialSpace.{u} n)
    (k m : ℕ) (K : Fin n → SimplexCategory) :
    ((iteratedDelooping k A).obj (m : SegalGamma)).obj
        (op (NUpleSimplicialSpace.loopIndex k K)) =
      (A.obj (m : SegalGamma)).obj (op K) := by
  rw [iteratedDelooping_obj_obj, iteratedSmashIndex_loopIndex, dropIndex_loopIndex]

/-- The `k`-fold delooping of a symmetric monoidal n-fold Segal space whose levels are Kan
complexes is a symmetric monoidal (n+k)-fold Segal space. -/
theorem isSymmetricMonoidal_iteratedDelooping (hA : IsSymmetricMonoidal A)
    (kA : ∀ (m : SegalGamma) K, SSet.KanComplex ((A.obj m).obj K)) (k : ℕ) :
    IsSymmetricMonoidal (iteratedDelooping k A) :=
  IsSymmetricMonoidal.iteratedDelooping k hA kA

/-- In positive dimension the levels of a fold Segal space are Kan complexes: the `k`-fold
delooping of a symmetric monoidal (n+1)-fold Segal space is a symmetric monoidal
(n+1+k)-fold Segal space. -/
theorem isSymmetricMonoidal_iteratedDelooping_succ
    {A : SegalGamma ⥤ NUpleSimplicialSpace.{u} (n + 1)} (hA : IsSymmetricMonoidal A) (k : ℕ) :
    IsSymmetricMonoidal (iteratedDelooping k A) :=
  IsSymmetricMonoidal.iteratedDelooping k hA
    fun m M => (hA.1 m).1.kanComplex_obj (Fin.last _) M.unop

end Iterated

/-! ### Duals and adjoints in the bar construction -/

section Remark

variable {n : ℕ} (A : SegalGamma ⥤ NUpleSimplicialSpace.{u} n)

/-- For `0 < j`, the multi-index of `(j + 1)`-morphisms of the bar construction splits into the
entry `1` of the new direction and the multi-index of `j`-morphisms. -/
theorem cellIndexFunctor_succ_comp_unconsFunctor (j : ℕ) (hj : 0 < j) :
    cellIndexFunctor (j + 1) (n + 1) ⋙ unconsFunctor n =
      Functor.prod' ((Functor.const _).obj ⦋1⦌) (cellIndexFunctor j n) := by
  change Functor.prod' (if ((0 : Fin (n + 1)) : ℕ) + 1 < j + 1 then (Functor.const _).obj ⦋1⦌
      else if ((0 : Fin (n + 1)) : ℕ) + 1 = j + 1 then CategoryTheory.Prod.fst _ _
      else if ((0 : Fin (n + 1)) : ℕ) = j + 1 then CategoryTheory.Prod.snd _ _
      else (Functor.const _).obj ⦋0⦌)
    (Functor.pi' fun i : Fin n => if ((i.succ : Fin (n + 1)) : ℕ) + 1 < j + 1 then
        (Functor.const _).obj ⦋1⦌
      else if ((i.succ : Fin (n + 1)) : ℕ) + 1 = j + 1 then CategoryTheory.Prod.fst _ _
      else if ((i.succ : Fin (n + 1)) : ℕ) = j + 1 then CategoryTheory.Prod.snd _ _
      else (Functor.const _).obj ⦋0⦌) = _
  congr 1
  · rw [if_pos (by simpa using hj)]
  · congr 1
    funext i
    simp only [Fin.val_succ, Nat.add_lt_add_iff_right, Nat.add_right_cancel_iff]

/-- For `0 < j`, the bisimplicial space of `(j + 1)`-morphisms and `(j + 2)`-morphisms of the
bar construction of `A` is the bisimplicial space of `j`-morphisms and `(j + 1)`-morphisms of the
underlying n-uple simplicial space `A⟨1⟩`. -/
noncomputable def cellsDeloopingIso (j : ℕ) (hj : 0 < j) :
    (deloopingSpace A).cells (j + 1) ≅ (A.obj (1 : ℕ)).cells j :=
  Functor.curry.mapIso (Functor.isoWhiskerLeft (prodOpEquiv SimplexCategory).inverse
    (Functor.isoWhiskerRight
        (NatIso.op (eqToIso (cellIndexFunctor_succ_comp_unconsFunctor (n := n) j hj))).symm
        ((prodOpEquiv SimplexCategory).functor ⋙ Functor.uncurry.obj (SegalGamma.ofSimplex ⋙ A)) ≪≫
      NatIso.ofComponents (fun _ => Iso.refl _) (by
        intro x y f
        change (((SegalGamma.ofSimplex ⋙ A).map (𝟙 (op ⦋1⦌))).app _ ≫
          ((SegalGamma.ofSimplex ⋙ A).obj (op ⦋1⦌)).map ((cellIndexFunctor j n).map f.unop).op) ≫
            𝟙 _ = 𝟙 _ ≫ (A.obj (1 : ℕ)).map ((cellIndexFunctor j n).map f.unop).op
        rw [CategoryTheory.Functor.map_id, NatTrans.id_app, Category.id_comp, Category.comp_id,
          Category.id_comp]
        rfl)))

/-- For `0 < j`, the bar construction of `A` admits adjoints for `(j + 1)`-morphisms exactly when
`A⟨1⟩` admits adjoints for `j`-morphisms. -/
theorem admitsAdjoints_succ_deloopingSpace_iff (j : ℕ) (hj : 0 < j) :
    AdmitsAdjoints (j + 1) (deloopingSpace A) ↔ AdmitsAdjoints j (A.obj (1 : ℕ)) :=
  (admitsAdjoints_iff_of_iso (cellsDeloopingIso A j hj)).trans
    (admitsAdjoints_iff_of_iso (Iso.refl _)).symm

/-- For `0 < n`, a functor `A` from Segal's category to n-uple simplicial spaces has duals
exactly when its bar construction has adjoints: duals for objects are adjoints for the 1-morphisms
of the bar construction, and adjoints for the `j`-morphisms of `A⟨1⟩` are adjoints for the
`(j + 1)`-morphisms of the bar construction. -/
theorem hasDuals_iff_hasAdjoints_deloopingSpace (hn : 0 < n) :
    HasDuals A ↔ HasAdjoints (deloopingSpace A) := by
  constructor
  · rintro ⟨h1, h2⟩ j hj0 hjn
    obtain rfl | hj1 := Nat.eq_or_lt_of_le (Nat.succ_le_of_lt hj0)
    · exact h1
    · obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
      exact (admitsAdjoints_succ_deloopingSpace_iff A i (by omega)).2 (h2 i (by omega) (by omega))
  · intro h
    exact ⟨h 1 Nat.one_pos (Nat.succ_lt_succ hn), fun j hj0 hjn =>
      (admitsAdjoints_succ_deloopingSpace_iff A j hj0).1
        (h (j + 1) (Nat.succ_pos j) (Nat.succ_lt_succ hjn))⟩

/-- For `n = 0` the bar construction has a single direction, so it has adjoints for an empty reason,
while duals for objects are still asked. -/
theorem hasAdjoints_deloopingSpace_zero (A : SegalGamma ⥤ NUpleSimplicialSpace.{u} 0) :
    HasAdjoints (deloopingSpace A) :=
  hasAdjoints_of_le_one _ le_rfl

/-- With at most one index, having duals means that the bar construction admits adjoints for
1-morphisms: there are no higher morphisms with non-invertible morphisms between them. -/
theorem hasDuals_iff_of_le_one (hn : n ≤ 1) : HasDuals A ↔ AdmitsAdjoints 1 (deloopingSpace A) :=
  ⟨fun h => h.1, fun h => ⟨h, hasAdjoints_of_le_one _ hn⟩⟩

end Remark

/-! ### Preordered commutative monoids -/

section Ordered

variable (M : Type u) [CommMonoid M] [Preorder M] [MulLeftMono M]

/-- Along Segal's functor, the maps of the functor of a preordered commutative monoid are the
maps of its double nerve. -/
theorem ofSimplex_comp_orderedGamma_map {x y : SimplexCategoryᵒᵖ} (g : x ⟶ y) :
    (SegalGamma.ofSimplex ⋙ orderedGamma M).map g =
      (monoidNerve M ⋙ NUpleSimplicialSpace.ofSimplicial).map g := by
  have h := (ofSimplexCompOrderedGammaIso M).hom.naturality g
  exact (Category.comp_id _).symm.trans (h.trans (Category.id_comp _))

/-- The bar construction of the functor of a preordered commutative monoid `M` is the double nerve
of `M`: the 2-category with one object whose 1-morphisms are the elements of `M`, composed by
multiplication, with a 2-morphism from `x` to `y` exactly when `x ≤ y`. -/
def deloopingSpaceOrderedGammaIso :
    deloopingSpace (orderedGamma M) ≅
      NUpleSimplicialSpace.ofBisimplicial (0 : Fin 2) 1 (monoidNerve M) :=
  NatIso.ofComponents (fun _ => Iso.refl _) (by
    intro k k' f
    have hL : (deloopingSpace (orderedGamma M)).map f =
        ((SegalGamma.ofSimplex ⋙ orderedGamma M).map (f.unop 0).op).app
            (op fun j : Fin 1 => k.unop j.succ) ≫
          ((SegalGamma.ofSimplex ⋙ orderedGamma M).obj (op (k'.unop 0))).map
            (Quiver.Hom.op fun j : Fin 1 => f.unop j.succ) := rfl
    refine (Category.comp_id _).trans (Eq.trans ?_ (Category.id_comp _).symm)
    rw [hL, ofSimplex_comp_orderedGamma_map]
    rfl)

/-- The underlying 2-uple simplicial space of the delooping of a preordered commutative monoid
`M` is the double nerve of `M`. -/
def deloopingOrderedGammaObjOneIso :
    (delooping (orderedGamma M)).obj (1 : ℕ) ≅
      NUpleSimplicialSpace.ofBisimplicial (0 : Fin 2) 1 (monoidNerve M) :=
  deloopingObjOneIso (orderedGamma M) ≪≫ deloopingSpaceOrderedGammaIso M

/-- The iterated deloopings of a preordered commutative monoid, a symmetric monoidal category
with at most one morphism between two objects, are symmetric monoidal fold Segal spaces: the
`k`-fold delooping is a symmetric monoidal (1+k)-fold Segal space. -/
theorem isSymmetricMonoidal_iteratedDelooping_orderedGamma (k : ℕ) :
    IsSymmetricMonoidal (iteratedDelooping k (orderedGamma M)) :=
  isSymmetricMonoidal_iteratedDelooping_succ (isSymmetricMonoidal_orderedGamma M) k

/-- Not every symmetric monoidal fold Segal space is a delooping. The symmetric monoidal category
of the monoid with two elements ordered by equality has two objects that are not equivalent,
while a delooping has a single object up to equivalence: no map from the underlying 1-uple
simplicial space of the delooping of a symmetric monoidal 0-fold Segal space to that of this
category is a weak homotopy equivalence in every level. -/
theorem not_exists_delooping_obj_one_hom_orderedGamma_twoMonoid :
    ¬ ∃ (A : SegalGamma ⥤ NUpleSimplicialSpace.{u} 0)
      (f : (delooping A).obj (1 : ℕ) ⟶ (orderedGamma TwoMonoid.{u}).obj (1 : ℕ)),
      IsSymmetricMonoidal A ∧ ∀ K, IsWeakEquivalence (f.app K) := by
  rintro ⟨A, f, hA, hf⟩
  have h₀ := isWeakEquivalence_toUnit_delooping_obj_obj_of_zero hA (1 : ℕ) (zeroIndex 1) rfl
  have h₁ : f.app (op (zeroIndex 1)) ≫ toUnit _ = toUnit _ := toUnit_unique _ _
  rw [← h₁] at h₀
  exact not_isWeakEquivalence_orderedGamma_twoMonoid
    (subsingleton_π₀_of_isTerminal isTerminalTensorUnit) _ ((hf _).of_comp_left h₀)

/-- The bar construction of the functor of a preordered commutative monoid admits adjoints for
1-morphisms exactly when every element `x` has an element `y` with `1 ≤ x * y` and
`x * y ≤ 1`: the unit and the counit of a duality between `x` and `y`. -/
theorem admitsAdjoints_deloopingSpace_orderedGamma_iff :
    AdmitsAdjoints 1 (deloopingSpace (orderedGamma M)) ↔ ∀ x : M, ∃ y, 1 ≤ x * y ∧ x * y ≤ 1 := by
  rw [admitsAdjoints_iff_of_nupleIso (deloopingSpaceOrderedGammaIso M),
    admitsAdjoints_monoidNerve_iff]
  constructor
  · intro h x
    obtain ⟨y, h1, h2⟩ := (h x).2
    exact ⟨y, h1, (mul_comm x y).le.trans h2⟩
  · intro h x
    obtain ⟨y, h1, h2⟩ := h x
    exact ⟨⟨y, h1.trans (mul_comm x y).le, h2⟩, ⟨y, h1, (mul_comm y x).le.trans h2⟩⟩

/-- The bar construction of the natural numbers under addition does not admit adjoints for
1-morphisms: its 1-morphisms are the natural numbers, composed by addition, and `1` has no
adjoint. -/
theorem not_admitsAdjoints_deloopingSpace_orderedGamma_nat :
    ¬ AdmitsAdjoints 1 (deloopingSpace (orderedGamma (Multiplicative ℕ))) := by
  rw [admitsAdjoints_deloopingSpace_orderedGamma_iff]
  intro h
  obtain ⟨y, h1, h2⟩ := h (Multiplicative.ofAdd 1)
  have h3 := congrArg Multiplicative.toAdd (le_antisymm h2 h1)
  rw [toAdd_mul, toAdd_ofAdd, toAdd_one] at h3
  omega

/-- The functor of a preordered commutative monoid has duals exactly when every element `x` has
a dual: an element `y` with `1 ≤ x * y` and `x * y ≤ 1`. -/
theorem hasDuals_orderedGamma_iff :
    HasDuals (orderedGamma M) ↔ ∀ x : M, ∃ y, 1 ≤ x * y ∧ x * y ≤ 1 :=
  (hasDuals_iff_of_le_one (orderedGamma M) le_rfl).trans
    (admitsAdjoints_deloopingSpace_orderedGamma_iff M)

/-- For a partially ordered commutative monoid, a symmetric monoidal poset, having duals means
that every element is invertible. -/
theorem hasDuals_orderedGamma_iff_forall_isUnit (M : Type u) [CommMonoid M] [PartialOrder M]
    [MulLeftMono M] : HasDuals (orderedGamma M) ↔ ∀ x : M, IsUnit x := by
  rw [hasDuals_orderedGamma_iff]
  constructor
  · intro h x
    obtain ⟨y, h1, h2⟩ := h x
    exact IsUnit.of_mul_eq_one y (le_antisymm h2 h1)
  · intro h x
    obtain ⟨u, rfl⟩ := h x
    exact ⟨(u⁻¹ : Mˣ), (Units.mul_inv u).symm.le, (Units.mul_inv u).le⟩

/-- A preordered commutative group has duals: the dual of `x` is its inverse. -/
theorem hasDuals_orderedGamma_of_group (G : Type u) [CommGroup G] [Preorder G] [MulLeftMono G] :
    HasDuals (orderedGamma G) :=
  (hasDuals_orderedGamma_iff G).2 fun x => ⟨x⁻¹, (mul_inv_cancel x).symm.le, (mul_inv_cancel x).le⟩

/-- The ordered group of integers under addition has duals: the dual of `x` is `-x`. -/
theorem hasDuals_orderedGamma_int : HasDuals (orderedGamma (Multiplicative ℤ)) :=
  hasDuals_orderedGamma_of_group _

/-- The ordered monoid of natural numbers under addition does not have duals: the element `1`
has no dual. -/
theorem not_hasDuals_orderedGamma_nat : ¬ HasDuals (orderedGamma (Multiplicative ℕ)) := by
  rw [hasDuals_orderedGamma_iff_forall_isUnit]
  intro h
  have h1 := h (Multiplicative.ofAdd 1)
  rw [isUnit_iff_eq_one] at h1
  exact absurd (congrArg Multiplicative.toAdd h1) (by decide)

/-- The integers under addition are a symmetric monoidal 1-fold Segal space that has duals. -/
theorem isSymmetricMonoidal_and_hasDuals_orderedGamma_int :
    IsSymmetricMonoidal (orderedGamma (Multiplicative ℤ)) ∧
      HasDuals (orderedGamma (Multiplicative ℤ)) :=
  ⟨isSymmetricMonoidal_orderedGamma _, hasDuals_orderedGamma_int⟩

/-- The natural numbers under addition are a symmetric monoidal 1-fold Segal space that does not
have duals. -/
theorem isSymmetricMonoidal_and_not_hasDuals_orderedGamma_nat :
    IsSymmetricMonoidal (orderedGamma (Multiplicative ℕ)) ∧
      ¬ HasDuals (orderedGamma (Multiplicative ℕ)) :=
  ⟨isSymmetricMonoidal_orderedGamma _, not_hasDuals_orderedGamma_nat⟩

end Ordered

/-! ### Duals one dimension up -/

section ExtensionDuals

variable (M : Type u) [CommMonoid M] [Preorder M] [MulLeftMono M]

/-- A preordered commutative monoid that has duals when it is regarded as a symmetric monoidal
2-category with only identity 2-morphisms has a symmetric order: all its morphisms are
invertible. -/
theorem le_of_hasDuals_orderedGamma_extension
    (h : HasDuals (orderedGamma M ⋙ extensionFunctor 1)) {x y : M} (hxy : x ≤ y) : y ≤ x := by
  have h1 : AdmitsAdjoints 1
      (NUpleSimplicialSpace.ofSimplicial.obj (orderSpace (MonoidChain M 1))).extension :=
    h.2 1 Nat.one_pos (by decide)
  have hle : MonoidChain.ofList [x] 1 ≤ MonoidChain.ofList [y] 1 := by
    rw [MonoidChain.le_iff_one, MonoidChain.ofList_one_entry, MonoidChain.ofList_one_entry]
    exact hxy
  have h2 := le_of_admitsAdjoints_extension_orderSpace h1 hle
  rwa [MonoidChain.le_iff_one, MonoidChain.ofList_one_entry, MonoidChain.ofList_one_entry] at h2

/-- The ordered group of integers has duals as a symmetric monoidal category, but not when it
is regarded as a symmetric monoidal 2-category with only identity 2-morphisms: there the
morphism `0 ≤ 1` has no adjoint. -/
theorem not_hasDuals_orderedGamma_int_extension :
    ¬ HasDuals (orderedGamma (Multiplicative ℤ) ⋙ extensionFunctor 1) := fun h =>
  absurd (Multiplicative.ofAdd_le.1 (le_of_hasDuals_orderedGamma_extension _ h
    (Multiplicative.ofAdd_le.2 (zero_le_one : (0 : ℤ) ≤ 1)))) (by decide)

end ExtensionDuals

/-! ### Duals in a higher dimension and invertible objects -/

section Picard

variable {n : ℕ} (A : SegalGamma ⥤ NUpleSimplicialSpace.{u} n)

/-- Regarded one dimension higher, with only identities as (n+1)-morphisms, `A` has duals
exactly when `A` has duals and `A⟨1⟩` admits adjoints for its `n`-morphisms, with paths as
units and counits. -/
theorem hasDuals_extension_iff :
    HasDuals (A ⋙ extensionFunctor n) ↔ HasDuals A ∧ AdmitsAdjoints n (A.obj (1 : ℕ)) :=
  hasDuals_comp_extensionFunctor_iff A

/-- Whether `A` has duals when it is regarded in a higher dimension does not depend on that
dimension: regarded `k + 1` dimensions higher it has duals exactly when it has duals regarded
one dimension higher. -/
theorem hasDuals_iteratedExtension_succ_iff (k : ℕ) :
    HasDuals (A ⋙ NUpleSimplicialSpace.iteratedExtensionFunctor n (k + 1)) ↔
      HasDuals (A ⋙ extensionFunctor n) :=
  hasDuals_comp_iteratedExtensionFunctor_succ_iff A k

variable (G : SegalGamma ⥤ NUpleSimplicialSpace.{u} 0)

/-- Every object of a functor from Segal's category to spaces that has duals is invertible: in a
symmetric monoidal `∞`-groupoid a dual of an object is an inverse, so that one with duals is
a Picard `∞`-groupoid. -/
theorem HasDuals.isInvertibleObj {G : SegalGamma ⥤ NUpleSimplicialSpace.{u} 0} (h : HasDuals G)
    (x : (G.obj (1 : ℕ)).Obj) : IsInvertibleObj G x :=
  isInvertibleObj_of_hasDuals G h x

/-- A functor from Segal's category to spaces has duals, or not, in every dimension in which it
is regarded: a symmetric monoidal `∞`-groupoid has duals as an `(∞, k)`-category for one `k`
exactly when it has duals as an `(∞, k)`-category for every `k`. -/
theorem hasDuals_iteratedExtension_zero_iff (k : ℕ) :
    HasDuals (G ⋙ NUpleSimplicialSpace.iteratedExtensionFunctor 0 k) ↔ HasDuals G :=
  hasDuals_comp_iteratedExtensionFunctor_zero_iff G k

/-- A symmetric monoidal `∞`-groupoid that has duals when it is regarded as an
`(∞, 1)`-category has only invertible objects. -/
theorem isInvertibleObj_of_hasDuals_extension (h : HasDuals (G ⋙ extensionFunctor 0))
    (x : (G.obj (1 : ℕ)).Obj) : IsInvertibleObj G x :=
  isInvertibleObj_of_hasDuals_comp_extensionFunctor G h x

variable (N : SimplexCategoryᵒᵖ ⥤ AddCommMonCat.{u})

/-- A simplicial abelian group, a simplicial commutative monoid `N` whose vertices have
inverses, gives a symmetric monoidal `∞`-groupoid with duals: its `Γ`-space, whose objects
are the vertices of `N`, whose paths are the edges of `N` and whose monoidal product is the
addition. The dual of a vertex is its inverse. -/
theorem isSymmetricMonoidal_and_hasDuals_gammaSpace
    (h : ∀ x : N.obj (op ⦋0⦌), ∃ y : N.obj (op ⦋0⦌), x + y = 0) :
    IsSymmetricMonoidal (gammaSpace N) ∧ HasDuals (gammaSpace N) :=
  ⟨isSymmetricMonoidal_gammaSpace N, hasDuals_gammaSpace_of_forall_exists_add_eq_zero N h⟩

/-- If the `Γ`-space of a simplicial commutative monoid `N` has duals then every vertex `x` of
`N` has an inverse up to a path: a vertex `y` with `x + y` in the path component of `0`. The
path components of `N` then form a group. -/
theorem HasDuals.exists_π₀_mk_add_eq (h : HasDuals (gammaSpace N)) (x : N.obj (op ⦋0⦌)) :
    ∃ y : N.obj (op ⦋0⦌),
      SSet.π₀.mk (X := N ⋙ forget AddCommMonCat.{u}) (x + y) = SSet.π₀.mk 0 :=
  exists_π₀_mk_add_eq_of_hasDuals_gammaSpace N h x

/-- A symmetric monoidal `∞`-groupoid, the `Γ`-space of a simplicial commutative monoid `N`
whose underlying simplicial set is a Kan complex, has duals when it is regarded as an
`(∞, k)`-category, for any `k`, exactly when it is a Picard `∞`-groupoid: when every vertex `x`
of `N` has an inverse up to a path, a vertex `y` with `x + y` in the path component of `0`.
The unit and the counit of the adjunction are then that path. -/
theorem hasDuals_gammaSpace_iteratedExtension_iff_forall_exists
    [SSet.KanComplex (N ⋙ forget AddCommMonCat.{u})] (k : ℕ) :
    HasDuals (gammaSpace N ⋙ NUpleSimplicialSpace.iteratedExtensionFunctor 0 k) ↔
      ∀ x : N.obj (op ⦋0⦌), ∃ y : N.obj (op ⦋0⦌),
        SSet.π₀.mk (X := N ⋙ forget AddCommMonCat.{u}) (x + y) = SSet.π₀.mk 0 :=
  (hasDuals_comp_iteratedExtensionFunctor_zero_iff _ k).trans (hasDuals_gammaSpace_iff N)

/-- In the `Γ`-space of a simplicial commutative monoid `N` whose underlying simplicial set is
a Kan complex, the object of a vertex `x` is fully dualizable exactly when `x` has an inverse
up to a path: the fully dualizable objects of a symmetric monoidal `∞`-groupoid are its
invertible objects. -/
theorem isFullyDualizable_gammaSpace_object_iff
    [SSet.KanComplex (N ⋙ forget AddCommMonCat.{u})] (x : N.obj (op ⦋0⦌)) :
    IsFullyDualizable (gammaSpace N) (gammaSpace.object N x) ↔
      ∃ y : N.obj (op ⦋0⦌),
        SSet.π₀.mk (X := N ⋙ forget AddCommMonCat.{u}) (x + y) = SSet.π₀.mk 0 :=
  (isFullyDualizable_gammaSpace_iff N _).trans (isInvertibleObj_gammaSpace_iff N x)

/-- Duals need not be inverses. The tuples of natural numbers, the nerve of the groupoid on the
natural numbers with exactly one isomorphism between any two of them, are symmetric monoidal
under addition and have duals, any two numbers being joined by a path, while no vertex `y`
satisfies `1 + y = 0`. -/
theorem isSymmetricMonoidal_and_hasDuals_gammaSpace_natTuples :
    (IsSymmetricMonoidal (gammaSpace natTuples) ∧ HasDuals (gammaSpace natTuples)) ∧
      ∀ y : natTuples.obj (op ⦋0⦌), (show natTuples.obj (op ⦋0⦌) from fun _ => 1) + y ≠ 0 :=
  ⟨⟨isSymmetricMonoidal_gammaSpace natTuples, hasDuals_gammaSpace_natTuples⟩,
    natTuples_add_ne_zero⟩

/-- The Picard `∞`-groupoid of the even and the odd line, in which the sign `1` is a path from
each line to itself other than the constant one, is symmetric monoidal and has duals in every
dimension in which it is regarded: a test object whose paths are not all constant. -/
theorem isSymmetricMonoidal_and_hasDuals_lineChains_iteratedExtension :
    IsSymmetricMonoidal (gammaSpace lineChains) ∧
      ∀ k : ℕ, HasDuals (gammaSpace lineChains ⋙
        NUpleSimplicialSpace.iteratedExtensionFunctor 0 k) :=
  ⟨isSymmetricMonoidal_gammaSpace lineChains,
    hasDuals_gammaSpace_lineChains_comp_iteratedExtensionFunctor⟩

/-- A commutative monoid `M`, as a symmetric monoidal `(∞, n)`-category with the elements of `M`
as objects and only identity morphisms, has duals exactly when every element of `M` has an
inverse, whatever `n` is. -/
theorem hasDuals_monoidGamma_iff_forall_isAddUnit (M : Type u) [AddCommMonoid M] (n : ℕ) :
    HasDuals (monoidGamma n M) ↔ ∀ x : M, IsAddUnit x :=
  hasDuals_monoidGamma_iff M n

/-- The integers under addition with only identity morphisms are symmetric monoidal and have
duals, in every dimension: an abelian group is a Picard `∞`-groupoid. -/
theorem isSymmetricMonoidal_and_hasDuals_monoidGamma_int (n : ℕ) :
    IsSymmetricMonoidal (monoidGamma n ℤ) ∧ HasDuals (monoidGamma n ℤ) :=
  ⟨isSymmetricMonoidal_monoidGamma n ℤ, hasDuals_monoidGamma_int n⟩

/-- The natural numbers under addition with only identity morphisms are symmetric monoidal and
do not have duals, in any dimension: the object `1` has no dual. -/
theorem isSymmetricMonoidal_and_not_hasDuals_monoidGamma_nat (n : ℕ) :
    IsSymmetricMonoidal (monoidGamma n ℕ) ∧ ¬ HasDuals (monoidGamma n ℕ) :=
  ⟨isSymmetricMonoidal_monoidGamma n ℕ, not_hasDuals_monoidGamma_nat n⟩

end Picard

/-! ### Fully dualizable objects -/

section FullyDualizable

variable {n : ℕ}

/-- In a symmetric monoidal n-fold Segal space with duals every object is fully dualizable. -/
theorem isFullyDualizable_of_hasDuals (A : SegalGamma ⥤ NUpleSimplicialSpace.{u} n)
    (hA : IsSymmetricMonoidal A) (h : HasDuals A) (x : (A.obj (1 : ℕ)).Obj) :
    IsFullyDualizable A x :=
  ⟨A, 𝟙 A, x, hA, h, IsEquivalentObj.refl _ _⟩

/-- The fully dualizable objects are the essential image of a universal object with duals, when
there is one: if every natural transformation into `A` from a symmetric monoidal object with
duals factors through a natural transformation `i` from one such object `D₀`, then an object of
`A` is fully dualizable exactly when it is equivalent to the image under `i` of an object of
`D₀`. -/
theorem isFullyDualizable_iff_of_factor {A D₀ : SegalGamma ⥤ NUpleSimplicialSpace.{u} n}
    (i : D₀ ⟶ A) (h₀ : IsSymmetricMonoidal D₀) (hd : HasDuals D₀)
    (huniv : ∀ (D : SegalGamma ⥤ NUpleSimplicialSpace.{u} n) (F : D ⟶ A),
      IsSymmetricMonoidal D → HasDuals D → ∃ G : D ⟶ D₀, G ≫ i = F)
    (x : (A.obj (1 : ℕ)).Obj) :
    IsFullyDualizable A x ↔ ∃ d₀ : (D₀.obj (1 : ℕ)).Obj,
      IsEquivalentObj (A.obj (1 : ℕ))
        (((i.app (1 : ℕ)).app (op (zeroIndex n))).app (op ⦋0⦌) d₀) x := by
  constructor
  · rintro ⟨D, F, d, hD, hDd, he⟩
    obtain ⟨G, rfl⟩ := huniv D F hD hDd
    exact ⟨((G.app (1 : ℕ)).app (op (zeroIndex n))).app (op ⦋0⦌) d, he⟩
  · rintro ⟨d₀, he⟩
    exact ⟨D₀, i, d₀, h₀, hd, he⟩

/-- A natural transformation of functors out of Segal's category induces a map of their bar
constructions. -/
def deloopingSpaceMap {A B : SegalGamma ⥤ NUpleSimplicialSpace.{u} n} (F : A ⟶ B) :
    deloopingSpace A ⟶ deloopingSpace B :=
  (deloopingSpaceFunctor n).map F

/-- The map of bar constructions has the components of the natural transformation. -/
theorem deloopingSpaceMap_app {A B : SegalGamma ⥤ NUpleSimplicialSpace.{u} n} (F : A ⟶ B)
    (m : SimplexCategory) (k : Fin n → SimplexCategory) :
    (deloopingSpaceMap F).app (op ((consFunctor n).obj (m, k))) = (F.app (m.len : ℕ)).app (op k) :=
  rfl

/-- A map of a 1-uple simplicial space induced by an equality of multi-indices is the identity
up to that equality. -/
theorem ofSimplicial_map_eqToHom_heq (X : SimplicialObject SSet.{u})
    {K K' : Fin 1 → SimplexCategory} (h : K = K')
    (z : ((NUpleSimplicialSpace.ofSimplicial.obj X).obj (op K)) _⦋0⦌) :
    HEq (((NUpleSimplicialSpace.ofSimplicial.obj X).map (eqToHom (congrArg op h))).app (op ⦋0⦌) z)
      z := by
  subst h
  rw [eqToHom_refl, CategoryTheory.Functor.map_id]
  rfl

variable (M : Type u) [CommMonoid M] [Preorder M] [MulLeftMono M]

/-- A natural transformation into the functor of a preordered commutative monoid sends every
object of a functor with duals to an element with a dual: monoidal functors preserve duals. -/
theorem exists_dual_element_of_hasDuals {D : SegalGamma ⥤ NUpleSimplicialSpace.{u} 1}
    (hD : HasDuals D) (F : D ⟶ orderedGamma M) (d : (D.obj (1 : ℕ)).Obj) :
    ∃ y : M,
      1 ≤ orderedGamma.element (((F.app (1 : ℕ)).app (op (zeroIndex 1))).app (op ⦋0⦌) d) * y ∧
        orderedGamma.element (((F.app (1 : ℕ)).app (op (zeroIndex 1))).app (op ⦋0⦌) d) * y ≤ 1 := by
  have hK : (fun j : Fin 1 => (cellIndexFunctor 1 2).obj (⦋1⦌, ⦋0⦌) j.succ) = zeroIndex 1 := by
    funext j
    fin_cases j
    rfl
  let p : op (zeroIndex 1) ⟶ op (fun j : Fin 1 => (cellIndexFunctor 1 2).obj (⦋1⦌, ⦋0⦌) j.succ) :=
    eqToHom (congrArg op hK.symm)
  let f : ((((deloopingSpace D).cells 1) _⦋1⦌) _⦋0⦌) _⦋0⦌ := ((D.obj (1 : ℕ)).map p).app (op ⦋0⦌) d
  obtain ⟨g, hg⟩ := (hD.1 f).2
  let Ψ : (deloopingSpace D).cells 1 ⟶ monoidNerve M :=
    cellsMap 1 (deloopingSpaceMap F) ≫ (cellsMapIso 1 (deloopingSpaceOrderedGammaIso M)).hom ≫
      (cellsOneIso (monoidNerve M)).hom
  have h := (isAdjointPair_monoidNerve_iff _ _).1 (hg.map Ψ)
  have h1 : ((Ψ.app (op ⦋1⦌)).app (op ⦋0⦌)).app (op ⦋0⦌) f =
      ((F.app (1 : ℕ)).app
        (op fun j : Fin 1 => (cellIndexFunctor 1 2).obj (⦋1⦌, ⦋0⦌) j.succ)).app (op ⦋0⦌) f := rfl
  have h2 := congrArg (fun t => t.app (op ⦋0⦌) d) ((F.app (1 : ℕ)).naturality p)
  have h3 : (((orderedGamma M).obj (1 : ℕ)).map p).app (op ⦋0⦌)
        (((F.app (1 : ℕ)).app (op (zeroIndex 1))).app (op ⦋0⦌) d) =
      ((F.app (1 : ℕ)).app (op (zeroIndex 1))).app (op ⦋0⦌) d :=
    eq_of_heq (ofSimplicial_map_eqToHom_heq (orderSpace (MonoidChain M 1)) hK.symm _)
  have h4 : ((Ψ.app (op ⦋1⦌)).app (op ⦋0⦌)).app (op ⦋0⦌) f =
      ((F.app (1 : ℕ)).app (op (zeroIndex 1))).app (op ⦋0⦌) d :=
    h1.trans (h2.trans h3)
  rw [h4] at h
  exact ⟨_, h.1, (mul_comm _ _).le.trans h.2⟩

/-- An edge of the nerve of a preorder from `x` to `y` gives the inequality between the
underlying elements. -/
theorem orderNerve.pt_le_pt_of_edge {P : Type u} [Preorder P] {x y : (orderNerve P) _⦋0⦌}
    (e : SSet.Edge x y) : orderNerve.pt x ≤ orderNerve.pt y := by
  have h0 : (show Fin 2 →o P from e.edge) 0 = orderNerve.pt x :=
    congrArg orderNerve.pt e.src_eq
  have h1 : (show Fin 2 →o P from e.edge) 1 = orderNerve.pt y :=
    congrArg orderNerve.pt e.tgt_eq
  rw [← h0, ← h1]
  exact (show Fin 2 →o P from e.edge).monotone (Fin.zero_le _)

/-- Equivalent objects of the functor of a preordered commutative monoid have elements related
in both directions. -/
theorem IsEquivalentObj.element_le_element {c c' : ((orderedGamma M).obj (1 : ℕ)).Obj}
    (h : IsEquivalentObj ((orderedGamma M).obj (1 : ℕ)) c c') :
    orderedGamma.element c ≤ orderedGamma.element c' ∧
      orderedGamma.element c' ≤ orderedGamma.element c := by
  obtain ⟨f, g, -, -⟩ :=
    (isEquivalentObj_discreteSpace_iff (orderNerve (MonoidChain M 1)) c c').1 h
  exact ⟨orderNerve.pt_le_pt_of_edge f 0 1, orderNerve.pt_le_pt_of_edge g 0 1⟩

/-- A fully dualizable object of the functor of a preordered commutative monoid is an element
`x` with a dual: there is `y` with `1 ≤ x * y` and `x * y ≤ 1`. -/
theorem IsFullyDualizable.exists_dual {c : ((orderedGamma M).obj (1 : ℕ)).Obj}
    (h : IsFullyDualizable (orderedGamma M) c) :
    ∃ y : M, 1 ≤ orderedGamma.element c * y ∧ orderedGamma.element c * y ≤ 1 := by
  obtain ⟨D, F, d, -, hD, he⟩ := h
  obtain ⟨y, h1, h2⟩ := exists_dual_element_of_hasDuals M hD F d
  obtain ⟨h3, h4⟩ := he.element_le_element
  exact ⟨y, h1.trans (mul_le_mul_left h3 y), (mul_le_mul_left h4 y).trans h2⟩

/-- In a preordered commutative group every object is fully dualizable. -/
theorem isFullyDualizable_orderedGamma_of_group (G : Type u) [CommGroup G] [Preorder G]
    [MulLeftMono G] (c : ((orderedGamma G).obj (1 : ℕ)).Obj) :
    IsFullyDualizable (orderedGamma G) c :=
  isFullyDualizable_of_hasDuals _ (isSymmetricMonoidal_orderedGamma G)
    (hasDuals_orderedGamma_of_group G) c

/-- Every integer is a fully dualizable object of the ordered group of integers under
addition. -/
theorem isFullyDualizable_orderedGamma_int (x : Multiplicative ℤ) :
    IsFullyDualizable (orderedGamma (Multiplicative ℤ)) (orderedGamma.object x) :=
  isFullyDualizable_orderedGamma_of_group _ _

/-- The natural number `1` is not a fully dualizable object of the ordered monoid of natural
numbers under addition, although this monoid is a symmetric monoidal category: `1` has no
dual. -/
theorem not_isFullyDualizable_orderedGamma_nat :
    ¬ IsFullyDualizable (orderedGamma (Multiplicative ℕ))
      (orderedGamma.object (Multiplicative.ofAdd 1)) := by
  intro h
  obtain ⟨y, h1, h2⟩ := h.exists_dual
  rw [orderedGamma.element_object] at h1 h2
  have h3 := congrArg Multiplicative.toAdd (le_antisymm h2 h1)
  rw [toAdd_mul, toAdd_ofAdd, toAdd_one] at h3
  omega

end FullyDualizable

/-! ### The fully dualizable objects of a preordered commutative monoid -/

section Dualizable

variable (M : Type u) [CommMonoid M] [Preorder M] [MulLeftMono M]

/-- The elements of a preordered commutative monoid that have a dual form a submonoid. -/
def dualizableSubmonoid : Submonoid M where
  carrier := {x | ∃ y, 1 ≤ x * y ∧ x * y ≤ 1}
  one_mem' := ⟨1, (mul_one 1).symm.le, (mul_one 1).le⟩
  mul_mem' := by
    rintro x x' ⟨y, h1, h2⟩ ⟨y', h1', h2'⟩
    refine ⟨y * y', ?_, ?_⟩
    · calc 1 = 1 * 1 := (mul_one 1).symm
        _ ≤ (x * y) * (x' * y') := mul_le_mul' h1 h1'
        _ = x * x' * (y * y') := mul_mul_mul_comm x y x' y'
    · calc x * x' * (y * y') = (x * y) * (x' * y') := mul_mul_mul_comm x x' y y'
        _ ≤ 1 * 1 := mul_le_mul' h2 h2'
        _ = 1 := mul_one 1

instance dualizableSubmonoid.instMulLeftMono : MulLeftMono (dualizableSubmonoid M) :=
  ⟨fun a _ _ h => mul_le_mul_right (α := M) h a⟩

/-- In a preordered commutative monoid, a symmetric monoidal category with at most one morphism
between two objects, the fully dualizable objects are the elements with a dual: they are the
image of the submonoid of the elements with a dual, which has duals. -/
theorem isFullyDualizable_orderedGamma_iff (x : M) :
    IsFullyDualizable (orderedGamma M) (orderedGamma.object x) ↔
      ∃ y, 1 ≤ x * y ∧ x * y ≤ 1 := by
  constructor
  · intro h
    obtain ⟨y, h1, h2⟩ := h.exists_dual
    rw [orderedGamma.element_object] at h1 h2
    exact ⟨y, h1, h2⟩
  · intro hx
    have hmono : Monotone ⇑(dualizableSubmonoid M).subtype := fun _ _ h => h
    refine ⟨orderedGamma (dualizableSubmonoid M),
      orderedGamma.map (dualizableSubmonoid M).subtype hmono,
      orderedGamma.object ⟨x, hx⟩, isSymmetricMonoidal_orderedGamma _, ?_, ?_⟩
    · rw [hasDuals_orderedGamma_iff]
      rintro ⟨a, b, h1, h2⟩
      exact ⟨⟨b, a, h1.trans (mul_comm a b).le, (mul_comm b a).le.trans h2⟩, h1, h2⟩
    · have h := orderedGamma.map_object (dualizableSubmonoid M).subtype hmono ⟨x, hx⟩
      rw [h]
      exact IsEquivalentObj.refl _ _

end Dualizable

/-! ### Equivalent objects one dimension up -/

section ExtensionEquivalent

open NUpleSimplicialSpace

variable {n : ℕ} (X : NUpleSimplicialSpace.{u} (n + 1))

/-- The points of a space of arrows given by equal arrows are equal. -/
theorem mapSpace.point_congr (X : SimplicialObject SSet.{u}) {x y : (X _⦋0⦌) _⦋0⦌}
    {e e' : (X _⦋1⦌) _⦋0⦌} (h : e = e') (hx : edgeSource X e = x) (hy : edgeTarget X e = y)
    (hx' : edgeSource X e' = x) (hy' : edgeTarget X e' = y) :
    mapSpace.point X e hx hy = mapSpace.point X e' hx' hy' := by
  subst h
  rfl

/-- Equivalent objects of an (n+1)-uple simplicial space `X` are equivalent in the simplicial
space of its levels `X_{m, 0, …, 0}`, provided that the space of objects has only constant
paths and that the 1-morphisms between two objects are told apart by an invariant that takes
the same value on equivalent 1-morphisms. -/
theorem IsEquivalentObj.zeroSlice_of_invariant (hc : HasConstantPaths (X.zeroSlice _⦋0⦌))
    {S : Type u} (inv : ∀ a b : X.Obj, (X.homSpace a b).Obj → S)
    (hinv : ∀ (a b : X.Obj) (p q : (X.homSpace a b).Obj),
      Quot.mk (IsEquivalentObj (X.homSpace a b)) p = Quot.mk _ q → inv a b p = inv a b q)
    (hpoint : ∀ (a b : X.Obj) (e e' : (X.zeroSlice _⦋1⦌) _⦋0⦌)
      (hx : edgeSource X.zeroSlice e = X.objZero a) (hy : edgeTarget X.zeroSlice e = X.objZero b)
      (hx' : edgeSource X.zeroSlice e' = X.objZero a)
      (hy' : edgeTarget X.zeroSlice e' = X.objZero b),
      inv a b (mapSpace.point X.zeroSlice (x := X.objZero a) (y := X.objZero b) e hx hy) =
        inv a b (mapSpace.point X.zeroSlice (x := X.objZero a) (y := X.objZero b) e' hx' hy') →
          e = e')
    {x y : X.Obj} (h : IsEquivalentObj X x y) :
    IsEquivalentObj (ofSimplicial.obj X.zeroSlice) (X.objZero x) (X.objZero y) := by
  rw [isEquivalentObj_ofSimplicial_iff]
  obtain ⟨u, v, ⟨t, h1, h2, h3⟩, ⟨t', h1', h2', h3'⟩⟩ := h
  obtain ⟨τ, hx, hy, hz, rfl⟩ := compSpace.exists_eq_point X.zeroSlice hc
    (x := X.objZero x) (y := X.objZero y) (z := X.objZero x) t
  obtain ⟨τ', hx', hy', hz', rfl⟩ := compSpace.exists_eq_point X.zeroSlice hc
    (x := X.objZero y) (y := X.objZero x) (z := X.objZero y) t'
  have f1 := compSpace.first_point X.zeroSlice τ hx hy hz
  have f2 := compSpace.second_point X.zeroSlice τ hx hy hz
  have f3 := compSpace.composite_point X.zeroSlice τ hx hy hz
  have f1' := compSpace.first_point X.zeroSlice τ' hx' hy' hz'
  have f2' := compSpace.second_point X.zeroSlice τ' hx' hy' hz'
  have f3' := compSpace.composite_point X.zeroSlice τ' hx' hy' hz'
  have k1 : (X.zeroSlice.δ 2).app (op ⦋0⦌) τ = (X.zeroSlice.δ 0).app (op ⦋0⦌) τ' :=
    hpoint x y _ _ _ _ _ _ ((congrArg (inv x y) f1).symm.trans
      ((hinv _ _ _ _ (h1.trans h2'.symm)).trans (congrArg (inv x y) f2')))
  have k2 : (X.zeroSlice.δ 0).app (op ⦋0⦌) τ = (X.zeroSlice.δ 2).app (op ⦋0⦌) τ' :=
    hpoint y x _ _ _ _ _ _ ((congrArg (inv y x) f2).symm.trans
      ((hinv _ _ _ _ (h2.trans h1'.symm)).trans (congrArg (inv y x) f1')))
  have k3 : (X.zeroSlice.δ 1).app (op ⦋0⦌) τ = (X.zeroSlice.σ 0).app (op ⦋0⦌) (X.objZero x) :=
    hpoint x x _ _ _ _ (mapSpace.edgeSource_σ _ _) (mapSpace.edgeTarget_σ _ _)
      ((congrArg (inv x x) f3).symm.trans ((hinv _ _ _ _ h3).trans (congrArg (inv x x)
        ((X.idHom_eq_idPoint x).trans (mapSpace.idPoint_eq_point _ _)))))
  have k3' : (X.zeroSlice.δ 1).app (op ⦋0⦌) τ' = (X.zeroSlice.σ 0).app (op ⦋0⦌) (X.objZero y) :=
    hpoint y y _ _ _ _ (mapSpace.edgeSource_σ _ _) (mapSpace.edgeTarget_σ _ _)
      ((congrArg (inv y y) f3').symm.trans ((hinv _ _ _ _ h3').trans (congrArg (inv y y)
        ((X.idHom_eq_idPoint y).trans (mapSpace.idPoint_eq_point _ _)))))
  refine ⟨_, _, ⟨compSpace.point X.zeroSlice τ hx hy hz, congrArg SSet.π₀.mk f1,
    congrArg SSet.π₀.mk f2, ?_⟩, ⟨compSpace.point X.zeroSlice τ' hx' hy' hz', ?_, ?_, ?_⟩⟩
  · exact congrArg SSet.π₀.mk (f3.trans ((mapSpace.point_congr _ k3 _ _ _ _).trans
      (mapSpace.idPoint_eq_point _ _).symm))
  · exact congrArg SSet.π₀.mk (f1'.trans (mapSpace.point_congr _ k2.symm _ _ _ _))
  · exact congrArg SSet.π₀.mk (f2'.trans (mapSpace.point_congr _ k1.symm _ _ _ _))
  · exact congrArg SSet.π₀.mk (f3'.trans ((mapSpace.point_congr _ k3' _ _ _ _).trans
      (mapSpace.idPoint_eq_point _ _).symm))

variable (N : SSet.{u})

/-- The map sending a 1-morphism of a simplicial set `N`, regarded as a 2-uple simplicial space
with only identity 2-morphisms, to its underlying edge: from the space of arrows between two
vertices to the constant space on the set of edges of `N`. -/
noncomputable def extensionHomEdge (x y : N _⦋0⦌) :
    ((discreteSpace.obj N).extension).homSpace x y ⟶
      NUpleSimplicialSpace.const 1 (discrete.obj (N _⦋1⦌)) where
  app k := hoPullback.fst _ _
  naturality k k' φ := by
    have h : ((discreteSpace.obj N).extension.curry.obj (op ⦋1⦌)).map φ = 𝟙 _ := by
      change (N ⋙ discrete).map (𝟙 (op ⦋1⦌)) = 𝟙 _
      rw [CategoryTheory.Functor.map_id]
    have h1 : ((discreteSpace.obj N).extension.homSpace x y).map φ ≫ hoPullback.fst _ _ =
        hoPullback.fst _ _ ≫ ((discreteSpace.obj N).extension.curry.obj (op ⦋1⦌)).map φ := by
      dsimp only [homSpace, hoPullbackFunctor]
      exact hoPullback.map_fst _ _ _ _ _
    rw [h] at h1
    exact h1

/-- A vertex of a simplicial set, as an object of the 2-uple simplicial space with only
identity 2-morphisms and as a point of its level `(0, 0)`, is the same vertex. -/
theorem extension_discreteSpace_objZero (x : N _⦋0⦌) :
    ((discreteSpace.obj N).extension).objZero x = x := by
  change N.map (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0).op x = x
  rw [SimplexCategory.const_eq_id]
  simp

/-- The underlying edge of the 1-morphism given by an edge is that edge. -/
theorem objMap_extensionHomEdge_point {x y : N _⦋0⦌} (e : ((N ⋙ discrete) _⦋1⦌) _⦋0⦌)
    (hx : edgeSource (N ⋙ discrete) e = ((discreteSpace.obj N).extension).objZero x)
    (hy : edgeTarget (N ⋙ discrete) e = ((discreteSpace.obj N).extension).objZero y) :
    objMap (extensionHomEdge N x y) (mapSpace.point (N ⋙ discrete) e hx hy) = e :=
  (SSet.yonedaEquiv_comp _ _).symm.trans
    ((congrArg SSet.yonedaEquiv (hoPullback.lift_fst _)).trans (SSet.yonedaEquiv_const e))

/-- Equivalent 1-morphisms of a simplicial set regarded as a 2-uple simplicial space with only
identity 2-morphisms have the same underlying edge. -/
theorem objMap_extensionHomEdge_eq {x y : N _⦋0⦌}
    {p q : ((discreteSpace.obj N).extension.homSpace x y).Obj}
    (h : Quot.mk (IsEquivalentObj ((discreteSpace.obj N).extension.homSpace x y)) p =
      Quot.mk _ q) :
    objMap (extensionHomEdge N x y) p = objMap (extensionHomEdge N x y) q :=
  congrArg (Quot.lift (fun p => objMap (extensionHomEdge N x y) p) (fun _ _ hab =>
    (isEquivalentObj_const_discrete_iff 1 _ _ _).1 (hab.map (extensionHomEdge N x y)))) h

/-- A category regarded as a 2-category with only identity 2-morphisms has no new equivalences:
vertices of a simplicial set `N` that are equivalent objects of the 2-uple simplicial space
constant in the second index are equivalent objects of `N`. -/
theorem IsEquivalentObj.of_extension_discreteSpace {x y : N _⦋0⦌}
    (h : IsEquivalentObj (discreteSpace.obj N).extension x y) :
    IsEquivalentObj (discreteSpace.obj N) x y := by
  have h1 := IsEquivalentObj.zeroSlice_of_invariant (discreteSpace.obj N).extension
    (hasConstantPaths_discrete (N _⦋0⦌)) (fun a b => objMap (extensionHomEdge N a b))
    (fun a b p q hpq => objMap_extensionHomEdge_eq N hpq)
    (fun a b e e' hx hy hx' hy' he =>
      (objMap_extensionHomEdge_point N e hx hy).symm.trans
        (he.trans (objMap_extensionHomEdge_point N e' hx' hy'))) h
  rw [extension_discreteSpace_objZero, extension_discreteSpace_objZero] at h1
  exact h1

end ExtensionEquivalent

/-! ### The trivial symmetric monoidal category -/

section Point

/-- In a bisimplicial space with at most one 1-morphism, any two 1-morphisms form an adjoint
pair: they are the identity of an object. -/
theorem isAdjointPair_of_subsingleton (Y : SimplicialObject (SimplicialObject SSet.{u}))
    (hY : Subsingleton (((Y _⦋1⦌) _⦋0⦌) _⦋0⦌)) (x : ((Y _⦋0⦌) _⦋0⦌) _⦋0⦌)
    (f g : ((Y _⦋1⦌) _⦋0⦌) _⦋0⦌) : AdmitsAdjoints.IsAdjointPair Y f g := by
  rw [hY.elim f (degenerateSimplex Y 1 x), hY.elim g (degenerateSimplex Y 1 x)]
  exact isAdjointPair_degenerateSimplex x

variable (n : ℕ)

/-- The constant functor on a point is a symmetric monoidal n-fold Segal space: the trivial
symmetric monoidal category. -/
theorem isSymmetricMonoidal_const_point :
    IsSymmetricMonoidal ((Functor.const SegalGamma).obj
      (NUpleSimplicialSpace.const n (discrete.obj PUnit.{u + 1}))) :=
  ⟨fun _ => isNFoldSegal_const n _, fun m _ =>
    (isWeakEquivalence_pi_lift_discrete_map_iff (fun (_ : Fin m) (c : PUnit.{u + 1}) => c)).2
      ⟨fun _ _ _ => rfl, fun _ => ⟨PUnit.unit, rfl⟩⟩⟩

/-- The trivial symmetric monoidal category has duals, in every dimension: its only object is
the unit, and all its morphisms are identities. -/
theorem hasDuals_const_point :
    HasDuals ((Functor.const SegalGamma).obj
      (NUpleSimplicialSpace.const n (discrete.obj PUnit.{u + 1}))) :=
  ⟨fun f => ⟨⟨f, isAdjointPair_of_subsingleton _
      (inferInstance : Subsingleton PUnit.{u + 1}) PUnit.unit _ _⟩,
    ⟨f, isAdjointPair_of_subsingleton _
      (inferInstance : Subsingleton PUnit.{u + 1}) PUnit.unit _ _⟩⟩,
    fun _ _ _ f => ⟨⟨f, isAdjointPair_of_subsingleton _
      (inferInstance : Subsingleton PUnit.{u + 1}) PUnit.unit _ _⟩,
    ⟨f, isAdjointPair_of_subsingleton _
      (inferInstance : Subsingleton PUnit.{u + 1}) PUnit.unit _ _⟩⟩⟩

end Point

/-! ### The line and the zero space: a dual without an inverse -/

section ZeroLine

/-- Along Segal's functor, the maps of the functor of the line and the zero space are the maps
of their double nerve. -/
theorem ofSimplex_comp_zeroLineGamma_map {x y : SimplexCategoryᵒᵖ} (g : x ⟶ y) :
    (SegalGamma.ofSimplex ⋙ zeroLineGamma).map g =
      (zeroLineNerve ⋙ NUpleSimplicialSpace.ofSimplicial).map g := by
  have h := ofSimplexCompZeroLineGammaIso.hom.naturality g
  exact (Category.comp_id _).symm.trans (h.trans (Category.id_comp _))

/-- The bar construction of the symmetric monoidal category of the line and the zero space is the
double nerve of the 2-category with one object whose 1-morphisms are these two spaces, composed
by the tensor product, and whose 2-morphisms are the linear maps. -/
def deloopingSpaceZeroLineGammaIso :
    deloopingSpace zeroLineGamma ≅
      NUpleSimplicialSpace.ofBisimplicial (0 : Fin 2) 1 zeroLineNerve :=
  NatIso.ofComponents (fun _ => Iso.refl _) (by
    intro k k' f
    have hL : (deloopingSpace zeroLineGamma).map f =
        ((SegalGamma.ofSimplex ⋙ zeroLineGamma).map (f.unop 0).op).app
            (op fun j : Fin 1 => k.unop j.succ) ≫
          ((SegalGamma.ofSimplex ⋙ zeroLineGamma).obj (op (k'.unop 0))).map
            (Quiver.Hom.op fun j : Fin 1 => f.unop j.succ) := rfl
    refine (Category.comp_id _).trans (Eq.trans ?_ (Category.id_comp _).symm)
    rw [hL, ofSimplex_comp_zeroLineGamma_map]
    rfl)

/-- The symmetric monoidal category of the line and the zero space has duals: the line is the
unit, and the zero space is its own dual, with zero maps as evaluation and coevaluation. -/
theorem hasDuals_zeroLineGamma : HasDuals zeroLineGamma :=
  (hasDuals_iff_of_le_one _ le_rfl).2
    ((admitsAdjoints_iff_of_nupleIso deloopingSpaceZeroLineGammaIso).2 admitsAdjoints_zeroLineNerve)

/-- Every object of the symmetric monoidal category of the line and the zero space is fully
dualizable; in particular the zero space is, although it is not invertible. -/
theorem isFullyDualizable_zeroLineGamma (x : (zeroLineGamma.obj (1 : ℕ)).Obj) :
    IsFullyDualizable zeroLineGamma x :=
  isFullyDualizable_of_hasDuals _ isSymmetricMonoidal_zeroLineGamma hasDuals_zeroLineGamma x

/-- The symmetric monoidal category of the line and the zero space, regarded as a 2-category
with only identity 2-morphisms, is a symmetric monoidal 2-fold Segal space. -/
theorem isSymmetricMonoidal_zeroLineGamma_extension :
    IsSymmetricMonoidal (zeroLineGamma ⋙ extensionFunctor 1) :=
  ⟨fun m => (isNFoldSegal_firstDirection_iff (zeroLineRow m ⋙ discrete)).2
      ((NUpleSimplicialSpace.isNFoldSegal_ofSimplicial_iff _).1
        (isNFoldSegal_ofSimplicial_zeroLineRow m)),
    fun m k => isSymmetricMonoidal_zeroLineGamma.2 m ((initFunctor 1).op.obj k)⟩

/-- Regarded as a 2-category with only identity 2-morphisms, the category of the line and the
zero space still has duals for objects: the objects and their dualities are the same. -/
theorem admitsAdjoints_deloopingSpace_zeroLineGamma_extension :
    AdmitsAdjoints 1 (deloopingSpace (zeroLineGamma ⋙ extensionFunctor 1)) :=
  hasDuals_zeroLineGamma.1

/-- If the identity of a space `c` of dimension at most one factors through a space `x` and `c`
is the line, then `x` is the line. -/
theorem zeroLineRow.isLine_of_compStruct_id {c x : (zeroLineRow 1) _⦋0⦌}
    {f : (zeroLineRow 1).Edge c x} {g : (zeroLineRow 1).Edge x c}
    (τ : SSet.Edge.CompStruct f g (SSet.Edge.id c))
    (hc : ((show MonoidChain (ZeroLineChain 0) 1 from c).1 0 1).val 0 0 = true) :
    ((show MonoidChain (ZeroLineChain 0) 1 from x).1 0 1).val 0 0 = true := by
  have h02 : ((show MonoidChain (ZeroLineChain 2) 1 from τ.simplex).1 0 1).val 0 2 =
      ((show MonoidChain (ZeroLineChain 0) 1 from c).1 0 1).val 0 0 :=
    congrArg (fun e => ((show MonoidChain (ZeroLineChain 1) 1 from e).1 0 1).val 0 1) τ.d₁
  have h11 : ((show MonoidChain (ZeroLineChain 2) 1 from τ.simplex).1 0 1).val 1 1 =
      ((show MonoidChain (ZeroLineChain 0) 1 from x).1 0 1).val 0 0 :=
    (congrArg (fun e => ((show MonoidChain (ZeroLineChain 1) 1 from e).1 0 1).val 1 1) τ.d₂).trans
      (congrArg (fun v => ((show MonoidChain (ZeroLineChain 0) 1 from v).1 0 1).val 0 0) f.tgt_eq)
  rw [← h11]
  exact ((show MonoidChain (ZeroLineChain 2) 1 from τ.simplex).1 0 1).val_self_of_val (a := 0)
    (b := 1) (c := 2) (by decide) (by decide) (h02.trans hc)

/-- Equivalent objects of the category of the line and the zero space are both the line or both
the zero space: the zero space is not isomorphic to the line. -/
theorem isLine_eq_of_isEquivalentObj_zeroLineGamma {c x : (zeroLineGamma.obj (1 : ℕ)).Obj}
    (h : IsEquivalentObj (zeroLineGamma.obj (1 : ℕ)) c x) :
    zeroLineNerve.isLine c 0 1 = zeroLineNerve.isLine x 0 1 := by
  obtain ⟨f, g, ⟨τ⟩, ⟨τ'⟩⟩ := (isEquivalentObj_discreteSpace_iff (zeroLineRow 1) c x).1 h
  rw [Bool.eq_iff_iff]
  exact ⟨zeroLineRow.isLine_of_compStruct_id τ, zeroLineRow.isLine_of_compStruct_id τ'⟩

/-- A map of an n-uple simplicial space induced by an equality of multi-indices is the identity
up to that equality. -/
theorem NUpleSimplicialSpace.map_eqToHom_heq {n : ℕ} (X : NUpleSimplicialSpace.{u} n)
    {K K' : Fin n → SimplexCategory} (h : K = K') (z : (X.obj (op K)) _⦋0⦌) :
    HEq ((X.map (eqToHom (congrArg op h))).app (op ⦋0⦌) z) z := by
  subst h
  rw [eqToHom_refl, CategoryTheory.Functor.map_id]
  rfl

/-- The zero space is not a fully dualizable object of the symmetric monoidal category of the
line and the zero space regarded as a symmetric monoidal 2-category with only identity
2-morphisms. A symmetric monoidal functor from an object with duals reaches the zero space, up
to equivalence, only from an object whose coevaluation is sent to a map from the line to the
zero space; the coevaluation has an adjoint, and so would that map, which is impossible when
the only 2-morphisms are identities. -/
theorem not_isFullyDualizable_extension_zeroLineGamma_zeroPoint :
    ¬ IsFullyDualizable (zeroLineGamma ⋙ extensionFunctor 1) (zeroLineNerve.zeroPoint 1) := by
  rintro ⟨D, F, d, -, hD, he⟩
  have hz : zeroLineNerve.isLine
      (((F.app (1 : ℕ)).app (op (zeroIndex 2))).app (op ⦋0⦌) d) 0 1 = false :=
    isLine_eq_of_isEquivalentObj_zeroLineGamma
      (IsEquivalentObj.of_extension_discreteSpace (zeroLineRow 1) he)
  have hK : (fun j : Fin 2 => (cellIndexFunctor 1 3).obj (⦋1⦌, ⦋0⦌) j.succ) = zeroIndex 2 := by
    funext j
    fin_cases j <;> rfl
  let p : op (zeroIndex 2) ⟶ op (fun j : Fin 2 => (cellIndexFunctor 1 3).obj (⦋1⦌, ⦋0⦌) j.succ) :=
    eqToHom (congrArg op hK.symm)
  let f : ((((deloopingSpace D).cells 1) _⦋1⦌) _⦋0⦌) _⦋0⦌ := ((D.obj (1 : ℕ)).map p).app (op ⦋0⦌) d
  obtain ⟨g, ω, hω, ⟨e, he1, hes, het⟩, -⟩ := (hD.1 f).2
  obtain ⟨A, -, -, -, -, -, hAs, hAt, -⟩ := (unitCounitCell_iff_adjunctionArrows ω).1 hω
  let Ψ : (deloopingSpace D).cells 1 ⟶ zeroLineNerve :=
    cellsMap 1 (deloopingSpaceMap F) ≫ (cellsMapIso 1 deloopingSpaceZeroLineGammaIso).hom ≫
      (cellsOneIso zeroLineNerve).hom
  obtain ⟨a, ha0, ha1⟩ := zeroLineNerve.exists_unit_of_adjunctionArrow Ψ ω A hAs hAt
  have hK2 : (fun j : Fin 2 => (cellIndexFunctor 1 3).obj (⦋1⦌, ⦋1⦌) j.succ) =
      (cellIndexFunctor 1 2).obj (⦋1⦌, ⦋0⦌) := by
    funext j
    fin_cases j <;> rfl
  let q : op (fun j : Fin 2 => (cellIndexFunctor 1 3).obj (⦋1⦌, ⦋1⦌) j.succ) ⟶
      op ((cellIndexFunctor 1 2).obj (⦋1⦌, ⦋0⦌)) := eqToHom (congrArg op hK2)
  let a' : ((((D.obj (1 : ℕ)).cells 1) _⦋1⦌) _⦋0⦌) _⦋0⦌ := ((D.obj (1 : ℕ)).map q).app (op ⦋0⦌) a
  obtain ⟨r, hr⟩ := (hD.2 1 Nat.one_pos (by decide) a').2
  let Φ : (D.obj (1 : ℕ)).cells 1 ⟶
      (zeroLineRow 1 ⋙ discrete) ⋙ Functor.const SimplexCategoryᵒᵖ :=
    cellsMap 1 (F.app (1 : ℕ)) ≫ (cellsExtensionIso (zeroLineRow 1 ⋙ discrete)).hom
  have h5 := (hr.map Φ).isLine_of_const_zeroLineRow
  have h6 : ((Φ.app (op ⦋1⦌)).app (op ⦋0⦌)).app (op ⦋0⦌) a' =
      ((Ψ.app (op ⦋1⦌)).app (op ⦋1⦌)).app (op ⦋0⦌) a :=
    (congrArg (fun t => t.app (op ⦋0⦌) a) ((F.app (1 : ℕ)).naturality q)).trans
      (eq_of_heq (NUpleSimplicialSpace.map_eqToHom_heq
        ((zeroLineGamma ⋙ extensionFunctor 1).obj (1 : ℕ)) hK2 _))
  rw [h6] at h5
  have h7 : zeroLineNerve.isLine (((Ψ.app (op ⦋4⦌)).app (op ⦋0⦌)).app (op ⦋0⦌) ω) 1 3 = true :=
    ha1.symm.trans (h5 ha0)
  have h8 : zeroLineNerve.isLine (((Ψ.app (op ⦋4⦌)).app (op ⦋0⦌)).app (op ⦋0⦌) ω) 1 2 = true := by
    rw [← zeroLineNerve.isLine_and_isLine _ (p := 1) (q := 2) (r := 3) (by decide) (by decide),
      Bool.and_eq_true] at h7
    exact h7.1
  have h4 : ((Ψ.app (op ⦋1⦌)).app (op ⦋0⦌)).app (op ⦋0⦌) f =
      ((F.app (1 : ℕ)).app (op (zeroIndex 2))).app (op ⦋0⦌) d :=
    (congrArg (fun t => t.app (op ⦋0⦌) d) ((F.app (1 : ℕ)).naturality p)).trans
      (eq_of_heq (NUpleSimplicialSpace.map_eqToHom_heq
        ((zeroLineGamma ⋙ extensionFunctor 1).obj (1 : ℕ)) hK.symm _))
  have h9 := zeroLineNerve.isLine_eq_of_isIso (he1.map (Ψ.app (op ⦋1⦌))) 0 1
  rw [HoArrow.src_map, HoArrow.tgt_map, hes, het, h4, ← edgeOf_map,
    zeroLineNerve.isLine_edgeOf _ (by decide), h8, hz] at h9
  exact absurd h9 (by decide)

/-- Full dualizability depends on the dimension in which a higher category is regarded: the
zero space is a fully dualizable object of the symmetric monoidal category of the line and the
zero space, but not of the same category regarded as a symmetric monoidal 2-category with only
identity 2-morphisms. -/
theorem isFullyDualizable_zeroPoint_and_not_isFullyDualizable_extension :
    IsFullyDualizable zeroLineGamma (zeroLineNerve.zeroPoint 1) ∧
      ¬ IsFullyDualizable (zeroLineGamma ⋙ extensionFunctor 1) (zeroLineNerve.zeroPoint 1) :=
  ⟨isFullyDualizable_zeroLineGamma _, not_isFullyDualizable_extension_zeroLineGamma_zeroPoint⟩

/-- A dual is not enough for full dualizability. Regarded as a 2-category with only identity
2-morphisms, the category of the line and the zero space is a symmetric monoidal 2-fold Segal
space in which every object has a dual; but it does not have duals, because its 1-morphisms
lack adjoints, and its object the zero space is not fully dualizable. -/
theorem admitsAdjoints_deloopingSpace_and_not_isFullyDualizable_zeroLineGamma_extension :
    IsSymmetricMonoidal (zeroLineGamma ⋙ extensionFunctor 1) ∧
      AdmitsAdjoints 1 (deloopingSpace (zeroLineGamma ⋙ extensionFunctor 1)) ∧
      ¬ HasDuals (zeroLineGamma ⋙ extensionFunctor 1) ∧
      ¬ IsFullyDualizable (zeroLineGamma ⋙ extensionFunctor 1) (zeroLineNerve.zeroPoint 1) :=
  ⟨isSymmetricMonoidal_zeroLineGamma_extension,
    admitsAdjoints_deloopingSpace_zeroLineGamma_extension,
    fun h => not_isFullyDualizable_extension_zeroLineGamma_zeroPoint
      (isFullyDualizable_of_hasDuals _ isSymmetricMonoidal_zeroLineGamma_extension h _),
    not_isFullyDualizable_extension_zeroLineGamma_zeroPoint⟩

/-- The line stays fully dualizable when the category of the line and the zero space is
regarded as a symmetric monoidal 2-category with only identity 2-morphisms: it is the image of
the unit of the trivial symmetric monoidal category, which has duals. -/
theorem isFullyDualizable_extension_zeroLineGamma_of_isLine
    {x : ((zeroLineNerve _⦋1⦌) _⦋0⦌) _⦋0⦌} (hx : zeroLineNerve.isLine x 0 1 = true) :
    IsFullyDualizable (zeroLineGamma ⋙ extensionFunctor 1) x := by
  have h : ((zeroLineGamma.unitMap.app (1 : ℕ)).app (op (zeroIndex 2))).app (op ⦋0⦌)
      PUnit.unit = x := zeroLineNerve.ext_one hx.symm
  exact ⟨_, zeroLineGamma.unitMap, PUnit.unit, isSymmetricMonoidal_const_point 2,
    hasDuals_const_point 2, h ▸ IsEquivalentObj.refl _ _⟩

/-- Regarded as a symmetric monoidal 2-category with only identity 2-morphisms, the category of
the line and the zero space has exactly one fully dualizable object up to equality, the line:
one dimension up the fully dualizable objects are the invertible ones. -/
theorem isFullyDualizable_extension_zeroLineGamma_iff (x : ((zeroLineNerve _⦋1⦌) _⦋0⦌) _⦋0⦌) :
    IsFullyDualizable (zeroLineGamma ⋙ extensionFunctor 1) x ↔
      zeroLineNerve.isLine x 0 1 = true := by
  refine ⟨fun h => ?_, isFullyDualizable_extension_zeroLineGamma_of_isLine⟩
  by_contra hx
  have hx' : x = zeroLineNerve.zeroPoint 1 := zeroLineNerve.ext_one (Bool.eq_false_iff.2 hx)
  rw [hx'] at h
  exact not_isFullyDualizable_extension_zeroLineGamma_zeroPoint h

end ZeroLine

/-! ### Vector spaces: the fully dualizable objects are the finite-dimensional ones -/

section Vect

universe v

variable (K : Type v) [Field K]

/-- The category of all vector spaces over a field under the tensor product is a symmetric
monoidal 1-fold Segal space that does not have duals: a vector space of infinite dimension has
no dual. -/
theorem isSymmetricMonoidal_and_not_hasDuals_vectGamma :
    IsSymmetricMonoidal (vectGamma K) ∧ ¬ HasDuals (vectGamma K) :=
  ⟨isSymmetricMonoidal_vectGamma K, not_hasDuals_vectGamma K⟩

/-- The category of finite-dimensional vector spaces over a field under the tensor product is
a symmetric monoidal 1-fold Segal space that has duals: a finite-dimensional vector space is
dual to itself, by the dot product in coordinates. -/
theorem isSymmetricMonoidal_and_hasDuals_fdVectGamma :
    IsSymmetricMonoidal (fdVectGamma K) ∧ HasDuals (fdVectGamma K) :=
  ⟨isSymmetricMonoidal_fdVectGamma K, hasDuals_fdVectGamma K⟩

/-- A vector space `V` is a fully dualizable object of the symmetric monoidal category of all
vector spaces exactly when it is finite-dimensional. -/
theorem isFullyDualizable_vectGamma_object_iff (V : ModuleCat.{v} K) :
    IsFullyDualizable (vectGamma K) (vectGamma.object K V) ↔ Module.Finite K V :=
  (isFullyDualizable_vectGamma_iff K _).trans
    ⟨fun _ => Module.Finite.equiv (vectGamma.spaceObjectEquiv K V),
      fun _ => Module.Finite.equiv (vectGamma.spaceObjectEquiv K V).symm⟩

/-- The spaces of coordinate vectors are fully dualizable objects of the symmetric monoidal
category of vector spaces. -/
theorem isFullyDualizable_vectGamma_object_pi (n : ℕ) :
    IsFullyDualizable (vectGamma K) (vectGamma.object K (ModuleCat.of K (Fin n → K))) :=
  (isFullyDualizable_vectGamma_object_iff K _).2 inferInstance

/-- The space of finitely supported functions on the natural numbers, a vector space of
infinite dimension, is not a fully dualizable object of the symmetric monoidal category of
vector spaces. -/
theorem not_isFullyDualizable_vectGamma_object_finsupp :
    ¬ IsFullyDualizable (vectGamma K)
      (vectGamma.object K (ModuleCat.of K (ULift.{v} ℕ →₀ K))) := fun h => by
  have := (isFullyDualizable_vectGamma_object_iff K _).1 h
  have hfin : Finite (ULift.{v} ℕ) :=
    Module.Finite.finite_basis (Finsupp.basisSingleOne (R := K) (ι := ULift.{v} ℕ))
  exact not_finite (ULift.{v} ℕ)

end Vect

/-! ### Duals on the source are not enough -/

section SparseTuples

/-- A sparse tuple, as a simplex of the first direction of the bar construction. -/
def sparseGamma.simplex {a : ℕ} (ω : sparseTuples.obj a) :
    ((((deloopingSpace sparseGamma).cells 1) _⦋a⦌) _⦋0⦌) _⦋0⦌ :=
  ω

/-- The triangles of a sparse tuple are push-forwards of the tuple. -/
theorem sparseGamma.triangleOf_simplex {n : ℕ} (ω : sparseTuples.obj n) (a b c : Fin (n + 1)) :
    triangleOf ((deloopingSpace sparseGamma).cells 1) (sparseGamma.simplex ω) a b c =
      sparseGamma.simplex (a := 2) ⟨gammaPush (cutIndex (SimplexCategory.mkOfLeComp a (a ⊔ b)
        (a ⊔ b ⊔ c) le_sup_left le_sup_left).toOrderHom) ω.1, ω.2.gammaPush _⟩ :=
  rfl

/-- The edges of a sparse tuple are push-forwards of the tuple. -/
theorem sparseGamma.edgeOf_simplex {n : ℕ} (ω : sparseTuples.obj n) (a b : Fin (n + 1)) :
    edgeOf ((deloopingSpace sparseGamma).cells 1) (sparseGamma.simplex ω) a b =
      sparseGamma.simplex (a := 1) ⟨gammaPush (cutIndex (SimplexCategory.mkOfLe a (a ⊔ b)
        le_sup_left).toOrderHom) ω.1, ω.2.gammaPush _⟩ :=
  rfl

/-- Two triangles of a sparse tuple with equal push-forwards are equal. -/
theorem sparseGamma.triangleOf_eq {n : ℕ} (ω : sparseTuples.obj n) {a b c a' b' c' : Fin (n + 1)}
    (h : gammaPush (cutIndex (SimplexCategory.mkOfLeComp a (a ⊔ b) (a ⊔ b ⊔ c) le_sup_left
        le_sup_left).toOrderHom) ω.1 =
      gammaPush (cutIndex (SimplexCategory.mkOfLeComp a' (a' ⊔ b') (a' ⊔ b' ⊔ c') le_sup_left
        le_sup_left).toOrderHom) ω.1) :
    triangleOf ((deloopingSpace sparseGamma).cells 1) (sparseGamma.simplex ω) a b c =
      triangleOf ((deloopingSpace sparseGamma).cells 1) (sparseGamma.simplex ω) a' b' c' :=
  (sparseGamma.triangleOf_simplex ω a b c).trans ((congrArg sparseGamma.simplex
    (Subtype.ext h)).trans (sparseGamma.triangleOf_simplex ω a' b' c').symm)

/-- The `Γ`-space of sparse tuples has duals: a bit `x` is its own dual, by the quadruple
`(x, x, x, x)`. -/
theorem hasDuals_sparseGamma : HasDuals sparseGamma := by
  refine ⟨fun f => ?_, hasAdjoints_of_le_one _ (Nat.zero_le 1)⟩
  suffices h : AdmitsAdjoints.IsAdjointPair ((deloopingSpace sparseGamma).cells 1) f f from
    ⟨⟨f, h⟩, ⟨f, h⟩⟩
  obtain ⟨v, hv, hf⟩ : ∃ (v : Fin 1 → ZMod 2) (hv : IsSparseTuple v),
      sparseGamma.simplex (a := 1) ⟨v, hv⟩ = f :=
    ⟨(show sparseTuples.obj (1 : ℕ) from f).1, (show sparseTuples.obj (1 : ℕ) from f).2, rfl⟩
  subst hf
  obtain ⟨x, rfl⟩ : ∃ x, v = ![x] := ⟨v 0, funext fun j => by fin_cases j; rfl⟩
  have h : x + x = 0 := CharTwo.add_self_eq_zero x
  have h4 : IsSparseTuple ![x, x, x, x] :=
    (Finset.card_filter_le _ _).trans_eq (Finset.card_fin 4)
  have key := isAdjointPair_of_triangleOf_eq (Y := (deloopingSpace sparseGamma).cells 1)
    (sparseGamma.simplex (a := 4) ⟨![x, x, x, x], h4⟩)
    (by
      refine sparseGamma.triangleOf_eq _ (funext fun j => ?_)
      simp only [gammaPush_cutIndex]
      fin_cases j <;> simp [Fin.sum_univ_four, SimplexCategory.mkOfLeComp])
    (by
      refine sparseGamma.triangleOf_eq _ (funext fun j => ?_)
      simp only [gammaPush_cutIndex]
      fin_cases j <;> simp [Fin.sum_univ_four, SimplexCategory.mkOfLeComp, h])
    (by
      refine sparseGamma.triangleOf_eq _ (funext fun j => ?_)
      simp only [gammaPush_cutIndex]
      fin_cases j <;> simp [Fin.sum_univ_four, SimplexCategory.mkOfLeComp, h])
    (by
      refine sparseGamma.triangleOf_eq _ (funext fun j => ?_)
      simp only [gammaPush_cutIndex]
      fin_cases j <;> simp [Fin.sum_univ_four, SimplexCategory.mkOfLeComp, h])
    (by
      refine sparseGamma.triangleOf_eq _ (funext fun j => ?_)
      simp only [gammaPush_cutIndex]
      fin_cases j <;> simp [Fin.sum_univ_four, SimplexCategory.mkOfLeComp, h])
  have e : ∀ a b : Fin 5, gammaPush (cutIndex (SimplexCategory.mkOfLe a (a ⊔ b)
      le_sup_left).toOrderHom) ![x, x, x, x] = ![x] →
      edgeOf ((deloopingSpace sparseGamma).cells 1) (sparseGamma.simplex (a := 4)
        ⟨![x, x, x, x], h4⟩) a b = sparseGamma.simplex (a := 1) ⟨![x], hv⟩ :=
    fun a b hab => (sparseGamma.edgeOf_simplex (n := 4) _ a b).trans
      (congrArg (sparseGamma.simplex (a := 1)) (Subtype.ext hab))
  have edge : ∀ j : Fin 1, gammaPush (cutIndex (SimplexCategory.mkOfLe (1 : Fin 5) (1 ⊔ 2)
      le_sup_left).toOrderHom) ![x, x, x, x] j = ![x] j ∧
      gammaPush (cutIndex (SimplexCategory.mkOfLe (2 : Fin 5) (2 ⊔ 3)
      le_sup_left).toOrderHom) ![x, x, x, x] j = ![x] j := fun j => by
    simp only [gammaPush_cutIndex]
    fin_cases j
    simp [Fin.sum_univ_four, SimplexCategory.mkOfLe]
  rwa [e 1 2 (funext fun j => (edge j).1), e 2 3 (funext fun j => (edge j).2)] at key

/-- Two vertices of a discrete simplicial set in one connected component are equal. -/
theorem discrete_eq_of_π₀_mk_eq {S : Type} {x y : (discrete.obj S) _⦋0⦌}
    (h : SSet.π₀.mk x = SSet.π₀.mk y) : x = y :=
  congrArg (SSet.π₀.lift (fun z => z) fun _ _ e => discrete_app_edge (𝟙 (discrete.obj S)) e) h

/-- **Duals without full dualizability.**  In the `Γ`-space of the tuples of bits with at most
four entries `1`, which has duals and is not symmetric monoidal, the bit `1` is not fully
dualizable: a natural transformation from a symmetric monoidal object hitting it would send a
quintuple of copies of its object to the missing quintuple with five entries `1`. -/
theorem hasDuals_and_not_isFullyDualizable_sparseGamma :
    HasDuals sparseGamma ∧ ¬ IsFullyDualizable sparseGamma sparseGamma.one := by
  refine ⟨hasDuals_sparseGamma, ?_⟩
  rintro ⟨D, F, d, hD, -, he⟩
  obtain ⟨t, ht⟩ := hD.exists_vertex_segal 5 (op (zeroIndex 0)) fun _ => d
  obtain ⟨y, hy⟩ : ∃ y : sparseTuples.obj (5 : ℕ),
      y = ((F.app (5 : ℕ)).app (op (zeroIndex 0))).app (op ⦋0⦌) t := ⟨_, rfl⟩
  have h : ∀ β : Fin 5, y.1 β = 1 := by
    intro β
    have h1 := congrArg (SSet.mapπ₀ ((F.app (1 : ℕ)).app (op (zeroIndex 0)))) (ht β)
    rw [SSet.mapπ₀_mk, SSet.mapπ₀_mk] at h1
    have h2 : (sparseTuples.map (SegalGamma.segalMorphism 5 β)) y = sparseGamma.one := by
      refine Eq.trans ?_ (discrete_eq_of_π₀_mk_eq (S := sparseTuples.obj (1 : ℕ)) (h1.trans he))
      rw [hy]
      exact (congrArg (fun φ => (φ.app (op (zeroIndex 0))).app (op ⦋0⦌) t)
        (F.naturality (SegalGamma.segalMorphism 5 β))).symm
    have h3 := congrFun (congrArg Subtype.val h2) 0
    exact (gammaPush_segalMorphism 5 β y.1 0).symm.trans h3
  have h5 := y.2
  simp [IsSparseTuple, h] at h5

end SparseTuples

end HigherCat

/-! ### Ordinary categories and bordisms -/

namespace AdditionalLemmas

open CategoryTheory MonoidalCategory HigherBord HigherCat Published2.SumDiagram BordismB

universe u

/-- A symmetric monoidal category, regarded as a symmetric monoidal `(∞, 1)`-category with the
objects `c` as its objects, has duals exactly when each of its objects has a right dual. -/
theorem isSymmetricMonoidal_and_hasDuals_iff_of_category (C : Type u) [Category.{u} C]
    [MonoidalCategory C] [SymmetricCategory C] :
    IsSymmetricMonoidal (gammaNerve (gammaCategory C)) ∧
      (HasDuals (gammaNerve (gammaCategory C)) ↔ ∀ c : C, Nonempty (HasRightDual c)) :=
  ⟨isSymmetricMonoidal_gammaNerve _ (segalDiagram_gammaCategory C), hasDuals_gammaCategory_iff C⟩

/-- **Oriented bordisms have duals.**  The closed oriented manifolds of dimension `m`, with the
oriented bordisms up to diffeomorphism as morphisms and disjoint union as product, form a symmetric
monoidal `(∞, 1)`-category with duals: the dual of a manifold is the manifold with the opposite
orientation, by the cylinder read as a bordism to or from the empty manifold. -/
theorem isSymmetricMonoidal_and_hasDuals_bordisms (m : ℕ) :
    IsSymmetricMonoidal (gammaNerve (gammaCategory (ClosedOrientedManifold m))) ∧
      HasDuals (gammaNerve (gammaCategory (ClosedOrientedManifold m))) :=
  ⟨isSymmetricMonoidal_gammaNerve _ (segalDiagram_gammaCategory _), hasDuals_bordisms m⟩

/-- **The positive point is fully dualizable**, in the symmetric monoidal `(∞, 1)`-category of the
closed oriented manifolds of dimension zero and the oriented bordisms between them. -/
theorem isFullyDualizable_positivePoint :
    IsFullyDualizable (gammaNerve (gammaCategory (ClosedOrientedManifold 0)))
      (isoNervePoint ((underlying (ClosedOrientedManifold 0)).strictInv.obj point)) :=
  isFullyDualizable_of_hasDuals _ (isSymmetricMonoidal_and_hasDuals_bordisms 0).1
    (isSymmetricMonoidal_and_hasDuals_bordisms 0).2 _

section FramedBordisms

variable {B : SegalGamma ⥤ NUpleSimplicialSpace.{0} 1}
  {k : PBordFrGamma 1 1 ⋙ (Functor.whiskeringRight _ _ _).obj SSet.uliftFunctor.{0, 0} ⟶ B}

/-- **Framed bordisms have duals.**  In a symmetric monoidal `(∞, 1)`-category of framed bordisms of
dimension one every framed manifold has a dual, by curves that turn back. -/
theorem hasDuals_of_isFramedBordismCategory (hk : IsFramedBordismCategory k)
    (hB : IsSymmetricMonoidal B) : HasDuals B :=
  FramedCurves.hasDuals hk hB

/-- **The point is fully dualizable**, with its standard framing, among the framed bordisms of
dimension one. -/
theorem isFullyDualizable_framedPoint (hk : IsFramedBordismCategory k)
    (hB : IsSymmetricMonoidal B) :
    IsFullyDualizable B
      (NUpleSimplicialSpace.objMap (k.app (1 : ℕ)) (ULift.up (PBordFrGamma.point 1))) :=
  isFullyDualizable_of_hasDuals _ hB (hasDuals_of_isFramedBordismCategory hk hB) _

end FramedBordisms

end AdditionalLemmas
