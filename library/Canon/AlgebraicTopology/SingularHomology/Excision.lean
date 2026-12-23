import Canon.AlgebraicTopology.SingularHomology.Basic
import Mathlib.AlgebraicTopology.SimplicialSet.Subcomplex
import Mathlib.Analysis.InnerProductSpace.PiL2

universe u

noncomputable section

open CategoryTheory Limits AlgebraicTopology Simplicial Set

/-- The `n`-sphere `Sⁿ ⊆ ℝⁿ⁺¹` as an object of `TopCat`. -/
local notation "𝕊" n => TopCat.of (Metric.sphere (0 : EuclideanSpace ℝ (Fin ((n : ℕ) + 1))) 1)

namespace TopCat

variable (R : Type u) [CommRing R]

/-- The simplicial subset of singular simplices of `X` small with respect to the family `U`: those
`σ : Δⁿ → X` whose image lies in a single `U j`. It is closed under faces and degeneracies.
See more: Miller, Lectures on Algebraic Topology, Definition 11.3; Manning and Wang, Cohomology and
the Bowditch boundary, arXiv:1806.07074, Lemma A.6.
Catalogue: ht-def-singular-chains-homology-relative-to-a-cover. -/
def smallSimplices (X : TopCat.{u}) {ι : Type*} (U : ι → Set X) : (toSSet.obj X).Subcomplex where
  obj n := {σ | ∃ j, range (X.toSSetObjEquiv n σ) ⊆ U j}
  map i σ := by
    rintro ⟨j, h⟩
    exact ⟨j, range_subset_iff.2 fun z ↦ h ⟨_, rfl⟩⟩

/-- The complex `C^U_*(X; R)` of singular chains subordinate to the family `U`: the free
`R`-modules on the `U`-small singular simplices, with the restricted boundary
`∂σ = Σᵢ (-1)ⁱ σ ∘ δⁱ`.
See more: Miller, Lectures on Algebraic Topology, Definition 11.3; Manning and Wang, Cohomology and
the Bowditch boundary, arXiv:1806.07074, Lemma A.6.
Catalogue: ht-def-singular-chains-homology-relative-to-a-cover. -/
abbrev smallChainComplex (X : TopCat.{u}) {ι : Type*} (U : ι → Set X) :
    ChainComplex (ModuleCat.{u} R) ℕ :=
  (smallSimplices X U : SSet.{u}).chainComplex (ModuleCat.of R R)

/-- The inclusion of chain complexes `C^U_*(X; R) ⟶ C_*(X; R)`, with `C_*(X; R)` written in the
unfolded form `(toSSet.obj X).chainComplex R` of `(singularChainComplex R).obj X` (the same term).
See more: Miller, Lectures on Algebraic Topology, Definition 11.3; Manning and Wang, Cohomology and
the Bowditch boundary, arXiv:1806.07074, Lemma A.6.
Catalogue: ht-def-singular-chains-homology-relative-to-a-cover. -/
def smallChainComplexι (X : TopCat.{u}) {ι : Type*} (U : ι → Set X) :
    smallChainComplex R X U ⟶ (toSSet.obj X).chainComplex (ModuleCat.of R R) :=
  SSet.chainComplexMap (smallSimplices X U).ι (ModuleCat.of R R)

/-- The homology `H^U_n(X; R)` of the complex of `U`-small chains.
See more: Miller, Lectures on Algebraic Topology, Definition 11.3; Manning and Wang, Cohomology and
the Bowditch boundary, arXiv:1806.07074, Lemma A.6.
Catalogue: ht-def-singular-chains-homology-relative-to-a-cover. -/
abbrev smallSingularHomology (X : TopCat.{u}) {ι : Type*} (U : ι → Set X) (n : ℕ) :
    ModuleCat.{u} R :=
  (smallChainComplex R X U).homology n

/-- The complex `C_*(A+B; R)` of chains in `X` that are sums of a chain in `A` and a chain in
`B`, for arbitrary subsets `A, B ⊆ X`: the small chains for the family `{A, B}`.
See more: Møller, From singular chains to Alexander Duality, proofs of Theorem 1.20 and Corollary
1.39; Sossinsky, Topology-2; Powell, Algebraic Topology IV lecture notes, Theorem 6.1.
Catalogue: ht-def-chain-group-cn-a-b. -/
abbrev smallChainComplexPair (X : TopCat.{u}) (A B : Set X) : ChainComplex (ModuleCat.{u} R) ℕ :=
  smallChainComplex R X ![A, B]

/-- The chain map `C_*(A; R) ⟶ C_*(A+B; R)`: the map induced by `A ↪ X`, lifted through the
small simplices (a singular simplex of `A` has image in `A`).
See more: Møller, From singular chains to Alexander Duality, proofs of Theorem 1.20 and Corollary
1.39; Sossinsky, Topology-2; Powell, Algebraic Topology IV lecture notes, Theorem 6.1.
Catalogue: ht-def-chain-group-cn-a-b. -/
def smallChainComplexPairInl (X : TopCat.{u}) (A B : Set X) :
    (toSSet.obj (TopCat.of A)).chainComplex (ModuleCat.of R R) ⟶ smallChainComplexPair R X A B :=
  SSet.chainComplexMap
    (SSet.Subcomplex.lift (toSSet.map (ofHom ⟨Subtype.val, continuous_subtype_val⟩)) (by
      rintro n _ ⟨σ, rfl⟩
      exact ⟨0, by rintro _ ⟨t, rfl⟩; exact ((TopCat.of A).toSSetObjEquiv n σ t).2⟩))
    (ModuleCat.of R R)

/-- The chain map `C_*(B; R) ⟶ C_*(A+B; R)`: the map induced by `B ↪ X`, lifted through the
small simplices (a singular simplex of `B` has image in `B`).
See more: Møller, From singular chains to Alexander Duality, proofs of Theorem 1.20 and Corollary
1.39; Sossinsky, Topology-2; Powell, Algebraic Topology IV lecture notes, Theorem 6.1.
Catalogue: ht-def-chain-group-cn-a-b. -/
def smallChainComplexPairInr (X : TopCat.{u}) (A B : Set X) :
    (toSSet.obj (TopCat.of B)).chainComplex (ModuleCat.of R R) ⟶ smallChainComplexPair R X A B :=
  SSet.chainComplexMap
    (SSet.Subcomplex.lift (toSSet.map (ofHom ⟨Subtype.val, continuous_subtype_val⟩)) (by
      rintro n _ ⟨σ, rfl⟩
      exact ⟨1, by rintro _ ⟨t, rfl⟩; exact ((TopCat.of B).toSSetObjEquiv n σ t).2⟩))
    (ModuleCat.of R R)

/-- `ψ : C_*(A; R) ⊕ C_*(B; R) ⟶ C_*(A+B; R)`, `ψ(x, y) = x + y`.
See more: Møller, From singular chains to Alexander Duality, proofs of Theorem 1.20 and Corollary
1.39; Sossinsky, Topology-2; Powell, Algebraic Topology IV lecture notes, Theorem 6.1.
Catalogue: ht-def-chain-group-cn-a-b. -/
def smallChainComplexPairψ (X : TopCat.{u}) (A B : Set X) :
    (toSSet.obj (TopCat.of A)).chainComplex (ModuleCat.of R R) ⊞
      (toSSet.obj (TopCat.of B)).chainComplex (ModuleCat.of R R) ⟶
        smallChainComplexPair R X A B :=
  biprod.desc (smallChainComplexPairInl R X A B) (smallChainComplexPairInr R X A B)

/-- `φ : C_*(A ∩ B; R) ⟶ C_*(A; R) ⊕ C_*(B; R)`, `φ(x) = (x, -x)`, with components the maps
induced by the inclusions `A ∩ B ↪ A` and `A ∩ B ↪ B`.
See more: Møller, From singular chains to Alexander Duality, proofs of Theorem 1.20 and Corollary
1.39; Sossinsky, Topology-2; Powell, Algebraic Topology IV lecture notes, Theorem 6.1.
Catalogue: ht-def-chain-group-cn-a-b. -/
def smallChainComplexPairφ (X : TopCat.{u}) (A B : Set X) :
    (toSSet.obj (TopCat.of ↥(A ∩ B))).chainComplex (ModuleCat.of R R) ⟶
      (toSSet.obj (TopCat.of A)).chainComplex (ModuleCat.of R R) ⊞
        (toSSet.obj (TopCat.of B)).chainComplex (ModuleCat.of R R) :=
  biprod.lift
    (SSet.chainComplexMap (toSSet.map (ofHom ⟨inclusion inter_subset_left, continuous_inclusion _⟩))
      (ModuleCat.of R R))
    (-SSet.chainComplexMap
      (toSSet.map (ofHom ⟨inclusion inter_subset_right, continuous_inclusion _⟩))
      (ModuleCat.of R R))

/-- `f : Sⁿ → Sⁿ` has degree `d`: `f_* : Hₙ(Sⁿ; ℤ) → Hₙ(Sⁿ; ℤ)` is multiplication by `d`.
See more: Friedl, Algebraic Topology I–VI, §45.4, first two Definitions; Ranicki, Algebraic and
Geometric Surgery, Definition 6.11; Møller, From singular chains to Alexander Duality.
See more: May, A concise course in algebraic topology, §2, unnumbered, prose (p. 97).
Catalogue: ht-def-degree-of-a-map-between-spheres. -/
def IsSphereDegree {n : ℕ} (f : (𝕊 n) ⟶ 𝕊 n) (d : ℤ) : Prop :=
  (singularHomology ℤ n).map f = d • 𝟙 _

open Classical in
/-- The degree `deg f` of `f : Sⁿ → Sⁿ`: the unique `d` with `f_* = d • 𝟙` on `Hₙ(Sⁿ; ℤ)`, and
`0` if there is no unique one.
See more: Friedl, Algebraic Topology I–VI, §45.4, first two Definitions; Ranicki, Algebraic and
Geometric Surgery, Definition 6.11; Møller, From singular chains to Alexander Duality.
See more: May, A concise course in algebraic topology, §2, unnumbered, prose (p. 97).
Catalogue: ht-def-degree-of-a-map-between-spheres. -/
def sphereDegree {n : ℕ} (f : (𝕊 n) ⟶ 𝕊 n) : ℤ :=
  if h : ∃! d, IsSphereDegree f d then h.exists.choose else 0

end TopCat

namespace TopPair

variable (R : Type u) [CommRing R]

/-- The map `g_* : Hₙ(X, A; R) → Hₙ(Y, B; R)` induced by a map of pairs `g : (X, A) → (Y, B)`.
See more: Sossinsky, Topology-2; Powell, Algebraic Topology IV.
Catalogue: ht-def-local-degree. -/
def singularHomologyMap {P Q : TopPair.{u}} (g : P ⟶ Q) (n : ℕ) :
    P.singularHomology R n ⟶ Q.singularHomology R n :=
  HomologicalComplex.homologyMap (cokernel.map _ _ ((TopCat.singularChainComplex R).map g.hom.left)
    ((TopCat.singularChainComplex R).map g.hom.right)
    (by rw [← Functor.map_comp, ← Functor.map_comp, Hom.w])) n

end TopPair

namespace TopCat

/-- Data for the local degree of `f : Sⁿ → Sⁿ` at `x`: open sets `U ∋ x` and `V` with
`f(U) ⊆ V` and `U ∩ f⁻¹(f x) = {x}`.
Original citation: Hatcher, Algebraic Topology, p. 135–136.
See more: Møller, From singular chains to Alexander Duality, 1.57 (Local degree); Ranganathan, Eight
Weeks of Algebraic Geometry, 1.57 (Local degree).
Catalogue: ht-def-local-degree. -/
structure LocalDegreeData {n : ℕ} (f : (𝕊 n) ⟶ 𝕊 n) (x : 𝕊 n) where
  /-- The neighbourhood `U` of `x`. -/
  U : Set (𝕊 n)
  /-- The neighbourhood `V` of `f x`. -/
  V : Set (𝕊 n)
  /-- `U` is open. -/
  isOpen_U : IsOpen U
  /-- `V` is open. -/
  isOpen_V : IsOpen V
  /-- `x ∈ U`. -/
  mem_U : x ∈ U
  /-- `f(U) ⊆ V`. -/
  mapsTo : MapsTo f U V
  /-- `x` is the only point of `U` over `f x`. -/
  eq_of_mem : ∀ x' ∈ U, f x' = f x → x' = x

namespace LocalDegreeData

variable {n : ℕ} {f : (𝕊 n) ⟶ 𝕊 n} {x : 𝕊 n} (D : LocalDegreeData f x)

/-- The pair `(Sⁿ, Sⁿ - z)`.
Original citation: Hatcher, Algebraic Topology, p. 135–136.
See more: Møller, From singular chains to Alexander Duality, 1.57 (Local degree); Ranganathan, Eight
Weeks of Algebraic Geometry, 1.57 (Local degree).
Catalogue: ht-def-local-degree. -/
abbrev spherePair (z : 𝕊 n) : TopPair.{0} := TopPair.ofSubset ({z}ᶜ : Set (𝕊 n))

/-- The excision inclusion `(U, U - x) → (Sⁿ, Sⁿ - x)`.
Original citation: Hatcher, Algebraic Topology, p. 135–136.
See more: Møller, From singular chains to Alexander Duality, 1.57 (Local degree); Ranganathan, Eight
Weeks of Algebraic Geometry, 1.57 (Local degree).
Catalogue: ht-def-local-degree. -/
def inclU : TopPair.ofSubset (X := TopCat.of D.U) {u | u.1 ≠ x} ⟶ spherePair x :=
  TopPair.ofHom (ofHom ⟨Subtype.val, by fun_prop⟩) (ofHom ⟨fun u ↦ ⟨u.1.1, u.2⟩, by fun_prop⟩)

/-- The excision inclusion `(V, V - f x) → (Sⁿ, Sⁿ - f x)`.
Original citation: Hatcher, Algebraic Topology, p. 135–136.
See more: Møller, From singular chains to Alexander Duality, 1.57 (Local degree); Ranganathan, Eight
Weeks of Algebraic Geometry, 1.57 (Local degree).
Catalogue: ht-def-local-degree. -/
def inclV : TopPair.ofSubset (X := TopCat.of D.V) {v | v.1 ≠ f x} ⟶ spherePair (f x) :=
  TopPair.ofHom (ofHom ⟨Subtype.val, by fun_prop⟩) (ofHom ⟨fun v ↦ ⟨v.1.1, v.2⟩, by fun_prop⟩)

/-- The restriction `f : (U, U - x) → (V, V - f x)`.
Original citation: Hatcher, Algebraic Topology, p. 135–136.
See more: Møller, From singular chains to Alexander Duality, 1.57 (Local degree); Ranganathan, Eight
Weeks of Algebraic Geometry, 1.57 (Local degree).
Catalogue: ht-def-local-degree. -/
def restrict : TopPair.ofSubset (X := TopCat.of D.U) {u | u.1 ≠ x} ⟶
    TopPair.ofSubset (X := TopCat.of D.V) {v | v.1 ≠ f x} :=
  TopPair.ofHom (ofHom ⟨fun u ↦ ⟨f u.1, D.mapsTo u.2⟩, by fun_prop⟩)
    (ofHom ⟨fun u ↦ ⟨⟨f u.1.1, D.mapsTo u.1.2⟩, fun h ↦ u.2 (D.eq_of_mem _ u.1.2 h)⟩, by fun_prop⟩)

/-- `j : Hₙ(Sⁿ; ℤ) → Hₙ(Sⁿ, Sⁿ - z; ℤ)`: the map induced on homology by the projection of the
singular chains of `Sⁿ` onto the relative chains (the cokernel of the inclusion of chains).
Original citation: Hatcher, Algebraic Topology, p. 135–136.
See more: Møller, From singular chains to Alexander Duality, 1.57 (Local degree); Ranganathan, Eight
Weeks of Algebraic Geometry, 1.57 (Local degree).
Catalogue: ht-def-local-degree. -/
def toRel (z : 𝕊 n) : (singularHomology ℤ n).obj (𝕊 n) ⟶ (spherePair z).singularHomology ℤ n :=
  HomologicalComplex.homologyMap (cokernel.π _) n

/-- `f` has local degree `d` at `x` (computed with `D`): under the identifications of
`Hₙ(U, U - x)` and `Hₙ(V, V - f x)` with `Hₙ(Sⁿ)`, `f_*` is multiplication by `d`.
Original citation: Hatcher, Algebraic Topology, p. 135–136.
See more: Møller, From singular chains to Alexander Duality, 1.57 (Local degree); Ranganathan, Eight
Weeks of Algebraic Geometry, 1.57 (Local degree).
Catalogue: ht-def-local-degree. -/
def HasLocalDegree (d : ℤ) : Prop :=
  ∀ a b, (TopPair.singularHomologyMap ℤ D.inclU n).hom a = (toRel x).hom b →
    (TopPair.singularHomologyMap ℤ D.inclV n).hom
      ((TopPair.singularHomologyMap ℤ D.restrict n).hom a) = (toRel (f x)).hom (d • b)

open Classical in
/-- The local degree `deg f|x`: the unique `d` with `HasLocalDegree D d`, `0` if none is unique.
Original citation: Hatcher, Algebraic Topology, p. 135–136.
See more: Møller, From singular chains to Alexander Duality, 1.57 (Local degree); Ranganathan, Eight
Weeks of Algebraic Geometry, 1.57 (Local degree).
Catalogue: ht-def-local-degree. -/
def localDegree : ℤ :=
  if h : ∃! d, D.HasLocalDegree d then h.exists.choose else 0

end LocalDegreeData

end TopCat
