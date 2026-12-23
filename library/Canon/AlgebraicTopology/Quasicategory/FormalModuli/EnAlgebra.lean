import Canon.AlgebraicTopology.Quasicategory.FormalModuli.Basic
import Canon.InfinityCat.AlgebraObjects
import Canon.InfinityCat.DerivedCategory
import Canon.InfinityCat.Equivalence
import Canon.InfinityCat.UnitVertex
import Canon.Lemmas.ComplementaryLemmas.EnAlgebra.Restriction
import Canon.Lemmas.DerivedGeometry.SimplicialModules.StableVertical
import Canon.Published2.InfinityCat.RestrictAlgebras
import Mathlib.Algebra.Category.AlgCat.Basic

/-!
# Small `E_n`-algebras over a field and formal `E_n` moduli problems

An `E_n`-algebra over a field `k` is an algebra over the little `n`-cubes in the symmetric monoidal
∞-category `Mod_k^⊗` of modules over `k`, with the derived tensor product.  Its homotopy groups are
the homology of the complex of vector spaces that underlies it.  A formal `E_n` moduli problem is a
functor on the small `E_n`-algebras that keeps the pullbacks along maps surjective on `π₀`.

## Main definitions

* `ComplementaryLemmas.EnAlgebra.modules k`: the symmetric monoidal ∞-category `Mod_k^⊗`.
* `ComplementaryLemmas.EnAlgebra.IsComplexFunctor k T`: `T` takes modules to their complexes.
* `ComplementaryLemmas.EnAlgebra.algebras k n`: the ∞-category of `E_n`-algebras over `k`.
* `ComplementaryLemmas.EnAlgebra.IsPiZero A R`: the `k`-algebra `R` is `π₀ A`.
* `ComplementaryLemmas.EnAlgebra.IsSmallE1`, `ComplementaryLemmas.EnAlgebra.IsSmall`: small algebras.
* `ComplementaryLemmas.EnAlgebra.augmented k n`, `ComplementaryLemmas.EnAlgebra.AugmentationIdeal k n`.
* `ComplementaryLemmas.EnAlgebra.small k n`, `ComplementaryLemmas.EnAlgebra.FormalModuliProblem k n`,
  `ComplementaryLemmas.EnAlgebra.moduli k n`.
-/

universe u

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonoidalClosed Simplicial SSet
  Opposite InfinityCat DerivedGeometry

noncomputable section

namespace ComplementaryLemmas.EnAlgebra

section Products

variable {C : SSet.{u}}

/-- The square with the sides `f`, `g` and the sides `f'`, `g'` *commutes*: the composites of the
edges `f`, `g` and of the edges `f'`, `g'` agree. -/
def IsCommutativeSquare (f g f' g' : C _⦋1⦌) : Prop :=
  ∃ s s' : C _⦋2⦌, C.δ 1 s = C.δ 1 s' ∧
    (C.δ 2 s = f ∧ C.δ 0 s = g) ∧ C.δ 2 s' = f' ∧ C.δ 0 s' = g'

/-- A configuration of two little intervals in one interval is *ordered* if the first lies to the
left of the second. -/
def IsLeftToRight (m : CubeFam.Hom 1 2 1) : Prop :=
  ∃ c c' : RectEmb 1, m.1 0 = Sum.inr ⟨0, c⟩ ∧ m.1 1 = Sum.inr ⟨0, c'⟩ ∧
    ∀ x ∈ c.image, ∀ y ∈ c'.image, x 0 < y 0

/-- Let `A` be an algebra over the little intervals in a symmetric monoidal ∞-category `C^⊗` and
`h` the edge from the empty family to the unit `1`.  The map `c : 1 ⟶ A` *is the product* of the
maps `a, b : 1 ⟶ A` if it is the composite `1 ≃ 1 ⊗ 1 ⟶ A ⊗ A ⟶ A`.  In `C^⊗` this says: some edge
`w` from the empty family to the pair `(A, A)` has the components `a` and `b`, and followed by the
multiplication of `A` it is `c`. -/
def IsProduct (A : LittleCubesOperad.lift.{u} 1 ⟶ C) (h a b c : C _⦋1⦌) : Prop :=
  ∃ (f₀ f₁ m : CubeFam.Hom 1 2 1) (w : C _⦋1⦌),
    f₀.index = ![some 0, none] ∧ f₁.index = ![none, some 0] ∧ IsLeftToRight m ∧
      IsCommutativeSquare h a w (A.app _ ⟨LittleCubesOperad.edge f₀⟩) ∧
      IsCommutativeSquare h b w (A.app _ ⟨LittleCubesOperad.edge f₁⟩) ∧
      IsCommutativeSquare h c w (A.app _ ⟨LittleCubesOperad.edge m⟩)

end Products

variable (k : Type u) [Field k]

/-- The symmetric monoidal ∞-category `Mod_k^⊗` of modules over the field `k`, with the derived
tensor product: the member over `k` of the family of modules over simplicial algebras.

See more: lurie-dag-x p.8
Convention: a module spectrum over `k` is given by a complex of vector spaces, as on the same page. -/
def modules : SymmetricMonoidalInfinityCategory.{u + 1} where
  total := InfinityCat.fibre (simplicialModuleFamilyProj k ≫ fst _ _)
    (nerveEquiv.symm ((Functor.const SimplexCategoryᵒᵖ).obj (CommAlgCat.of k k)))
  proj := familyFibreProj (simplicialModuleFamilyProj k) _
  isSymmetricMonoidal := (isCoCartesianFamily_simplicialModuleFamilyProj k).2 _

/-- The stable ∞-category `Mod_k` of modules over `k`. -/
abbrev mod : SSet.{u + 1} := InfinityCat.underlying (modules k).proj

/-- A functor `T` from `Mod_k` to the derived ∞-category of vector spaces *takes a module to its
complex of vector spaces* if it is an equivalence and takes the unit of `Mod_k` to `k` in degree
zero.  Such a functor exists, and it is determined up to the action of an automorphism of the field
`k`, which changes no dimension and no surjectivity. -/
def IsComplexFunctor (T : mod k ⟶ derivedInfinityCategory (ModuleCat.{u} k)) : Prop :=
  InfinityCat.IsEquivalence T ∧ ∀ x : (mod k) _⦋0⦌, IsUnitVertex (modules k).proj x.1 →
    T.app _ x ∈ derivedGE (ModuleCat.{u} k) 0 ∩ derivedLE (ModuleCat.{u} k) 0 ∧
      Nonempty ((derivedUnderlying _ (T.app _ x)).homology 0 ≅ ModuleCat.of k k)

variable {k}

/-- A module `M` is *connective with finite-dimensional homotopy* if `πᵢ M` vanishes for negative
`i` and for all large `i`, and every `πᵢ M` is a finite-dimensional vector space. -/
def IsConnectiveFinite (M : (mod k) _⦋0⦌) : Prop :=
  ∃ T, IsComplexFunctor k T ∧ T.app _ M ∈ derivedGE (ModuleCat.{u} k) 0 ∧
    (∃ N, T.app _ M ∈ derivedLE (ModuleCat.{u} k) N) ∧
      ∀ i, FiniteDimensional k ((derivedUnderlying _ (T.app _ M)).homology i)

/-- The vector space `π₀ M`, computed by a functor `T` to complexes. -/
def piZero (T : mod k ⟶ derivedInfinityCategory (ModuleCat.{u} k)) (M : (mod k) _⦋0⦌) :
    ModuleCat.{u} k :=
  nerveEquiv (C := ModuleCat.{u} k) ((derivedHomologyZero _).app _ (T.app _ M))

/-- The map `π₀ M ⟶ π₀ N` of a map of modules. -/
def piZeroMap (T : mod k ⟶ derivedInfinityCategory (ModuleCat.{u} k)) {M N : (mod k) _⦋0⦌}
    (f : Edge M N) : piZero T M ⟶ piZero T N :=
  nerve.homEquiv ((f.map T).map (derivedHomologyZero _))

/-- A map of modules is *surjective on `π₀`*. -/
def IsPiZeroSurjective {M N : (mod k) _⦋0⦌} (f : Edge M N) : Prop :=
  ∃ T, IsComplexFunctor k T ∧ Function.Surjective (piZeroMap T f)

variable (k)

/-- The ∞-category of `E_n`-algebras over `k`.

See more: lurie-dag-x p.8 ; lurie-dag-x p.90
Convention: `n` is a natural number, as in the definition of formal `E_n` moduli problems on p.90; for `n = ∞`, which p.8 allows too, the algebras are the commutative ones. -/
abbrev algebras (n : ℕ) : SSet.{u + 1} := littleCubesAlgebras n (modules k)

/-- The module that underlies an `E_n`-algebra: its value at one cube. -/
def forget (n : ℕ) : algebras k n ⟶ mod k :=
  Subcomplex.lift ((littleCubesAlgebras n (modules k)).ι ≫
    evalVertex _ (LittleCubesTower.vertex n 1))
      ((range_evalVertex_le _ _ _ inf_le_left).trans_eq (congrArg _ (liftProj_vertex 1)))

/-- The `E_1`-algebra that underlies an `E_n`-algebra, for `n ≥ 1`: restriction along the inclusion
of the little intervals in the little `n`-cubes. -/
def toE1 {n : ℕ} (hn : 1 ≤ n) : algebras k n ⟶ algebras k 1 :=
  Published2.restrictAlgebras (isOperadMap_incl hn) (modules k).proj

variable {k}

/-- The `k`-algebra `R` *is `π₀ A`* for an `E_1`-algebra `A`: it is identified with the vector space
`π₀ A`, and its product is the one that the multiplication of `A` gives on the maps from the unit
`u` of `Mod_k` to `A`.  A map `a : u ⟶ A` is read as the image in `π₀ A` of a fixed element `e ≠ 0`
of the line `π₀ u`; another choice of `e` rescales the identification. -/
def IsPiZero (A : (algebras k 1) _⦋0⦌) (R : AlgCat.{u} k) : Prop :=
  ∃ (T : mod k ⟶ derivedInfinityCategory (ModuleCat.{u} k)) (u : (mod k) _⦋0⦌)
    (h : (modules k).total _⦋1⦌) (e : piZero T u) (φ : piZero T ((forget k 1).app _ A) ≃ₗ[k] R),
    IsComplexFunctor k T ∧ e ≠ 0 ∧
    ((modules k).proj.app _ h = (NFin.fold 0).edge ∧ IsCoCartesianEdge (modules k).proj h ∧
      (modules k).total.δ 0 h = u.1) ∧
    ∀ a b c : Edge u ((forget k 1).app _ A),
      IsProduct ((homVertexEquiv _ _).symm A.1) h a.edge.1 b.edge.1 c.edge.1 →
        φ (piZeroMap T a e) * φ (piZeroMap T b e) = φ (piZeroMap T c e)

/-- For a `k`-algebra `R` with radical `𝔫` the map from `k` to `R/𝔫` is bijective: the radical does
not contain `1`, and every element of `R` differs from a scalar by an element of the radical. -/
def IsResidueFieldBase (R : AlgCat.{u} k) : Prop :=
  (1 : R) ∉ Ring.jacobson R ∧ ∀ a : R, ∃ c : k, a - algebraMap k R c ∈ Ring.jacobson R

/-- An `E_1`-algebra `A` over `k` is *small* if its homotopy groups are finite-dimensional and
vanish in negative and in large degrees, and `k` is the quotient of the ring `π₀ A` by its radical.

See more: lurie-dag-x p.59 -/
def IsSmallE1 (A : (algebras k 1) _⦋0⦌) : Prop :=
  IsConnectiveFinite ((forget k 1).app _ A) ∧ ∃ R, IsPiZero A R ∧ IsResidueFieldBase R

/-- An `E_n`-algebra over `k`, for `n ≥ 1`, is *small* if the `E_1`-algebra that underlies it is.

See more: lurie-dag-x p.90 -/
def IsSmall {n : ℕ} (hn : 1 ≤ n) (A : (algebras k n) _⦋0⦌) : Prop :=
  IsSmallE1 ((toE1 k hn).app _ A)

variable (k) (n : ℕ)

/-- The ∞-category of augmented `E_n`-algebras over `k`, the maps of `E_n`-algebras from any algebra
to `k`.

See more: lurie-dag-x p.90
Convention: the target of an augmentation is any initial `E_n`-algebra, the algebra `k` being one. -/
def augmented : ((ihom Δ[1]).obj (algebras k n)).Subcomplex :=
  InfinityCat.fullSubcomplex _
    {ε | IsHomInitial (algebras k n) ((evalVertex _ (stdSimplex.obj₀Equiv.symm 1)).app _ ε)}

/-- The functor that forgets the augmentation. -/
def augmented.source : (augmented k n : SSet.{u + 1}) ⟶ algebras k n :=
  (augmented k n).ι ≫ evalVertex _ (stdSimplex.obj₀Equiv.symm 0)

/-- The fibres of the augmentations, as modules: squares of modules, functorial in the augmented
algebra `ε : A ⟶ k`, that exhibit their first corner as the fibre of `ε`.  This corner is the
augmentation ideal of `A`.

See more: lurie-dag-x p.90
Convention: the functor of augmentation ideals is `SSet.FiberSquares.fiber`; fibres are determined up to equivalence, so the squares are data. -/
abbrev AugmentationIdeal : Type (u + 1) :=
  FiberSquares ((augmented k n).ι ≫ (ihom Δ[1]).map (forget k n))

/-- The ∞-category of small `E_n`-algebras over `k`, with its functor to all `E_n`-algebras.  For
`n = 0` these are the augmented algebras whose underlying module is connective with
finite-dimensional homotopy.

See more: lurie-dag-x p.90
Convention: for positive `n` a small algebra is given without its augmentation, which is unique. -/
def small : Σ S : SSet.{u + 1}, S ⟶ algebras k n :=
  match n with
  | 0 => ⟨InfinityCat.fullSubcomplex (augmented k 0)
      {B | IsConnectiveFinite ((forget k 0).app _ ((augmented.source k 0).app _ B))},
        Subcomplex.ι _ ≫ augmented.source k 0⟩
  | m + 1 => ⟨InfinityCat.fullSubcomplex (algebras k (m + 1)) {A | IsSmall (Nat.succ_pos m) A},
      Subcomplex.ι _⟩

/-- A *formal `E_n` moduli problem* over `k`: a functor from the small `E_n`-algebras to spaces that
takes `k` to a contractible space and keeps every pullback square of small algebras in which the two
maps to the last corner are surjective on `π₀`.

See more: lurie-dag-x p.90
Convention: `k` is any small algebra that is initial among all `E_n`-algebras, and a space is contractible when it is final in the ∞-category of spaces. -/
structure FormalModuliProblem where
  /-- The functor. -/
  toFun : (small k n).1 ⟶ infinityCategoryOfSpaces.{u}
  /-- The value at `k` is contractible. -/
  map_unit (A : (small k n).1 _⦋0⦌) : IsHomInitial (algebras k n) ((small k n).2.app _ A) →
    IsHomTerminal infinityCategoryOfSpaces.{u} (toFun.app _ A)
  /-- The functor keeps the pullbacks along maps that are surjective on `π₀`. -/
  map_isPullback {R R₀ R₁ R₀₁ : (small k n).1 _⦋0⦌} {f' : Edge R R₀} {g : Edge R₀ R₀₁}
    {g' : Edge R R₁} {f : Edge R₁ R₀₁} {h : Edge R R₀₁} (τ₁ : Edge.CompStruct f' g h)
    (τ₂ : Edge.CompStruct g' f h) :
    IsPiZeroSurjective ((g.map (small k n).2).map (forget k n)) →
      IsPiZeroSurjective ((f.map (small k n).2).map (forget k n)) →
        IsPullbackSquare τ₁ τ₂ → IsPullbackSquare (τ₁.map toFun) (τ₂.map toFun)

/-- The ∞-category of formal `E_n` moduli problems over `k`, full in all functors from the small
`E_n`-algebras to spaces.

See more: lurie-dag-x p.90 -/
def moduli : ((ihom (small k n).1).obj infinityCategoryOfSpaces.{u}).Subcomplex :=
  InfinityCat.fullSubcomplex _
    {X | ∃ F : FormalModuliProblem k n, F.toFun = (homVertexEquiv _ _).symm X}

end ComplementaryLemmas.EnAlgebra

end
