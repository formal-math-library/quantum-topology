import Canon.ClassicalLanglands.ClosedSubfunctor
import Canon.LanglandsStatement.CompactSupportDeRham
import Canon.LanglandsStatement.Satake.SchubertVariety
import Canon.Lemmas.LanglandsStatement.LatticeAmbientSmooth

/-!
# Semi-infinite orbits in the lattice ambient varieties and the weight functors

The affine Grassmannian is the increasing union of its pieces `Gr^(N)`, the lattices between
`tᴺΛ₀` and `t⁻ᴺΛ₀`, closed in the lattice ambient varieties. For a Borel subgroup with a maximal
torus and a cocharacter `l`, the semi-infinite orbit `S_l = N(k((t))) t^l` and its closure are
given by their parts in all these pieces. The weight functor `F_l` is the compactly supported
de Rham cohomology on `S_l` in degree `⟨2ρ, l⟩`; it maps to the one of the closure of `S_l`, which
receives the restriction of de Rham cohomology.

## Main definitions

* `MatrixRealisation.semiInfiniteCell`, `MatrixRealisation.semiInfiniteClosure`.
* `MatrixRealisation.weightFunctor`: `F_l`.
* `MatrixRealisation.weightFunctorToClosure`: the map to the cohomology of the closure.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry DerivedGeometry

namespace LanglandsStatement.MatrixRealisation

attribute [local instance] smooth_latticeAmbient isProper_latticeAmbient

variable {k : Type u} [Field k] [IsAlgClosed k] {H : Type u} [CommRing H] [HopfAlgebra k H]
  {X : Type u} [AddCommGroup X] [Module.Free ℤ X] [Module.Finite ℤ X]
  (ρ : MatrixRealisation k H) (P : HopfAlgebra.BorelTorus k H X)

/-- The `k`-points of level `N` of a set of `k`-points of the affine Grassmannian, as points of
the ambient variety of level `N`. -/
def levelPoints (N : ℕ) (s : Set ((loopQuotient k H).obj (CommAlgCat.of k k))) :
    Set (ρ.latticeAmbient N k).left :=
  ρ.loopClosedPoint N '' {g : LoopGroup k H k | ρ.IsBounded N g ∧
    loopQuotientPoint k H (CommAlgCat.of k k) g ∈ s}

/-- The closure `S̄_l` of a semi-infinite orbit in the affine Grassmannian `Gr`, given by its part
in each piece `Gr^(N)` as a closed subset of the ambient variety of level `N`: the closed set
spanned by the `k`-points of level `N` in the closure. For a connected reductive group in
characteristic zero it is the union of the cells of the `m ≤ l`, as `S̄_l` is that of the orbits
`S_m`.

See more: zhu-intro-affine-grassmannians p.64
Convention: `S̄_l`, closed in the Zariski topology, as the family, over all `N`, of its parts in the pieces `Gr^(N)` of `Gr = ⋃ Gr^(N)`, closed in the lattice model, an equivalent form; each part is the closed set spanned by its `k`-points and can be larger than the closure of the cell of level `N`. -/
def semiInfiniteClosure (N : ℕ) (l : X →+ ℤ) : Set (ρ.latticeAmbient N k).left :=
  letI := zariskiTopologyPoints (F := loopQuotient k H)
  closure (ρ.levelPoints N (closure (P.semiInfiniteOrbit l)))

/-- The part of level `N` of the boundary of `S_l`, as a closed subset of the ambient variety. -/
def semiInfiniteBoundary (N : ℕ) (l : X →+ ℤ) : Set (ρ.latticeAmbient N k).left :=
  letI := zariskiTopologyPoints (F := loopQuotient k H)
  closure (ρ.levelPoints N (closure (P.semiInfiniteOrbit l) \ P.semiInfiniteOrbit l))

/-- The **semi-infinite orbit** `S_l = N(k((t))) t^l` in the affine Grassmannian `Gr`, given by
its part in each piece `Gr^(N)` as a locally closed subset of the ambient variety of level `N`: the
closure of the orbit without its boundary. For a connected reductive group in characteristic zero a
loop of level `N` gives a point of it exactly when its class is in `S_l`, and the part of level `N`
is the preimage of that of level `N + 1`.

See more: zhu-intro-affine-grassmannians p.64
Convention: `S_l` as the family, over all `N`, of its parts in the pieces `Gr^(N)` of `Gr = ⋃ Gr^(N)`, closed in the lattice model, an equivalent form; each part is the set of points of the intersection with the lattices between `tᴺΛ₀` and `t⁻ᴺΛ₀`; for groups `G` that are not reductive the formula is a default; as the orbit is locally closed, the closed points of the part are those of the orbit of that level. -/
def semiInfiniteCell (N : ℕ) (l : X →+ ℤ) : Set (ρ.latticeAmbient N k).left :=
  ρ.semiInfiniteClosure P N l \ ρ.semiInfiniteBoundary P N l

theorem isClosed_semiInfiniteClosure (N : ℕ) (l : X →+ ℤ) :
    IsClosed (ρ.semiInfiniteClosure P N l) :=
  isClosed_closure

theorem isLocallyClosed_semiInfiniteCell (N : ℕ) (l : X →+ ℤ) :
    IsLocallyClosed (ρ.semiInfiniteCell P N l) :=
  isClosed_closure.isLocallyClosed.inter isClosed_closure.isOpen_compl.isLocallyClosed

theorem isClosed_semiInfiniteClosure_diff_cell (N : ℕ) (l : X →+ ℤ) :
    IsClosed (ρ.semiInfiniteClosure P N l \ ρ.semiInfiniteCell P N l) := by
  rw [semiInfiniteCell, Set.sdiff_sdiff_right_self]
  exact isClosed_closure.inter isClosed_closure

variable [CharZero k]

/-- The **weight functor** `F_l = H_c^{⟨2ρ, l⟩}(S_l, -)`: compactly supported de Rham cohomology of
the restriction to the semi-infinite orbit, given by its values on the D-modules of each level `N`.
For a connected reductive group these are the values of one functor on the Satake category.

See more: zhu-intro-affine-grassmannians p.66
Convention: `F_l = H_c^*(S_l, -)` on `Sat_G`, which is in degree `⟨2ρ, l⟩` alone, as the family, over all `N`, of its values on modules of level `N`, which agree, an equivalent form: these live on `Gr^(N)`, where only `S_l ∩ Gr^(N)` counts; D-modules stand for constructible sheaves; others get a default value: the functor takes all D-modules on the ambient variety of level `N`, in which `Gr^(N)` is closed. -/
def weightFunctor (N : ℕ) (l : X →+ ℤ) :
    SheafOfModules.{u} (differentialOperatorSheaf (ρ.latticeAmbient N k)) ⥤ ModuleCat.{u} k :=
  compactDeRham (ρ.latticeAmbient N k) (ρ.isLocallyClosed_semiInfiniteCell P N l) (l P.twoRho)

/-- The natural map `H_c^{⟨2ρ, l⟩}(S_l, -) ⟶ H_c^{⟨2ρ, l⟩}(S̄_l, -)`, extension by zero from
`S_l`, which is open in its closure with complement the boundary `S_{<l}`: the map of the
stratification by semi-infinite orbits that compares `F_l` with cohomology of the closure.

See more: zhu-intro-affine-grassmannians p.66, zhu-intro-affine-grassmannians p.67
Convention: the map of the open inclusion `S_l ⊆ S̄_l` alone, given like `F_l` at each level `N`; the filtration of `H^*` by the kernels of restriction to `S_{<l}`, which the stratification gives, is not part of it. -/
def weightFunctorToClosure (N : ℕ) (l : X →+ ℤ) :
    ρ.weightFunctor P N l ⟶ compactDeRham (ρ.latticeAmbient N k)
      (ρ.isClosed_semiInfiniteClosure P N l).isLocallyClosed (l P.twoRho) :=
  compactDeRhamMap (ρ.latticeAmbient N k) (ρ.isLocallyClosed_semiInfiniteCell P N l)
    (ρ.isClosed_semiInfiniteClosure P N l) (ρ.isClosed_semiInfiniteClosure_diff_cell P N l)
    (l P.twoRho)

end LanglandsStatement.MatrixRealisation

end
