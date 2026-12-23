import Mathlib.Algebra.Category.ModuleCat.Adjunctions
import Mathlib.Algebra.Category.ModuleCat.FilteredColimits
import Mathlib.Algebra.Homology.DerivedCategory.Ext.Basic
import Mathlib.Algebra.Homology.DerivedCategory.HomologySequence
import Mathlib.Algebra.Homology.DerivedCategory.TStructure
import Mathlib.AlgebraicTopology.SimplicialComplex.Basic
import Mathlib.CategoryTheory.Abelian.Subcategory
import Mathlib.CategoryTheory.Sites.ConstantSheaf
import Mathlib.CategoryTheory.Sites.LeftExact
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.Sheaves.Abelian
import Mathlib.Topology.Sheaves.Functors

universe w

open CategoryTheory TopologicalSpace

namespace AbstractSimplicialComplex

variable {ι κ : Type}

/-- The open simplex `|σ| ⊆ ℝ^ι` of a finite set `σ` of vertices: the functions vanishing off `σ`,
strictly positive on `σ`, with sum `1`. The open simplices of distinct faces are disjoint.
See more: Kashiwara, *The Riemann–Hilbert problem for holonomic systems*, §1.1, unnumbered
(formulas (1.1.5)–(1.1.6)), p. 322.
Catalogue: rt-con-geometric-realization-simplicial-complex. -/
def openSimplex (σ : Finset ι) : Set (ι → ℝ) :=
  {x | (∀ p ∉ σ, x p = 0) ∧ (∀ p ∈ σ, 0 < x p) ∧ ∑ p ∈ σ, x p = 1}

/-- The geometric realization `|S|` of a simplicial complex: the union of the open simplices of
its faces (equivalently, of its closed simplices), with the topology induced by the product
topology of `ℝ^ι`.
See more: Kashiwara, *The Riemann–Hilbert problem for holonomic systems*, §1.1, unnumbered
(formulas (1.1.5)–(1.1.6)), p. 322.
Catalogue: rt-con-geometric-realization-simplicial-complex. -/
abbrev polyhedron (K : AbstractSimplicialComplex ι) : TopCat :=
  TopCat.of {x : ι → ℝ // ∃ σ ∈ K, x ∈ openSimplex σ}

/-- A morphism of simplicial complexes `g : K → L`: a map of vertices carrying every face of `K`
onto a face of `L` (the image may have fewer vertices).
See more: Kashiwara, *The Riemann–Hilbert problem for holonomic systems*, §1.5, unnumbered, p. 329.
Catalogue: rt-con-simplicial-map-geometric-realization. -/
structure SimplicialMap [DecidableEq κ] (K : AbstractSimplicialComplex ι)
    (L : AbstractSimplicialComplex κ) where
  /-- The map on vertices. -/
  toFun : ι → κ
  /-- The image of a face is a face. -/
  image_mem : ∀ σ ∈ K, σ.image toFun ∈ L

/-- The realization `|g| : |K| → |L|` of a simplicial map, `|g|(x)(q) = ∑_{p ∈ g⁻¹(q)} x(p)`, as a
continuous map; it carries `|σ|` into `|g(σ)|`. Continuity holds without local finiteness: near
`x ∈ |σ|`, `|g|(y)(q)` is squeezed between `∑_{σ ∩ g⁻¹(q)} y` and `1 - ∑_{σ ∖ g⁻¹(q)} y`.
See more: Kashiwara, *The Riemann–Hilbert problem for holonomic systems*, §1.5, unnumbered, p. 329.
Catalogue: rt-con-simplicial-map-geometric-realization. -/
noncomputable def SimplicialMap.realize [DecidableEq κ] {K : AbstractSimplicialComplex ι}
    {L : AbstractSimplicialComplex κ} (g : SimplicialMap K L) : C(K.polyhedron, L.polyhedron) where
  toFun x := ⟨fun q => ∑ᶠ p ∈ g.toFun ⁻¹' {q}, x.1 p, by
    obtain ⟨σ, hσ, h0, hpos, hsum⟩ := x.2
    have key (q : κ) : ∑ᶠ p ∈ g.toFun ⁻¹' {q}, x.1 p = ∑ p ∈ σ with g.toFun p = q, x.1 p := by
      refine finsum_mem_eq_sum_of_inter_support_eq _ ?_
      ext p
      by_cases hp : p ∈ σ
      · simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_singleton_iff,
          Function.mem_support, ne_eq, Finset.coe_filter, hp, true_and, Set.mem_ofPred_eq]
      · simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_singleton_iff,
          Function.mem_support, h0 p hp, ne_eq, not_true_eq_false, and_false]
    refine ⟨σ.image g.toFun, g.image_mem σ hσ, fun q hq => ?_, fun q hq => ?_, ?_⟩
    · dsimp only
      rw [key, Finset.sum_eq_zero]
      intro p hp
      rw [Finset.mem_filter] at hp
      exact absurd (hp.2 ▸ Finset.mem_image_of_mem g.toFun hp.1) hq
    · dsimp only
      rw [key]
      obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hq
      exact Finset.sum_pos (fun i hi => hpos i (Finset.mem_filter.mp hi).1)
        ⟨p, Finset.mem_filter.mpr ⟨hp, rfl⟩⟩
    · simp_rw [key]
      rw [Finset.sum_fiberwise_of_maps_to fun p hp => Finset.mem_image_of_mem g.toFun hp]
      exact hsum⟩
  continuous_toFun := by
    classical
    refine Continuous.subtype_mk (continuous_pi fun q => ?_) _
    refine continuous_iff_continuousAt.2 fun x => ?_
    obtain ⟨σ, -, h0, -, hsum⟩ := x.2
    have key (y : ι → ℝ) (U : Finset ι) (hU : ∀ p ∉ U, y p = 0) :
        ∑ᶠ p ∈ g.toFun ⁻¹' {q}, y p = ∑ p ∈ U with g.toFun p = q, y p := by
      refine finsum_mem_eq_sum_of_inter_support_eq _ ?_
      ext p
      by_cases hp : p ∈ U
      · simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_singleton_iff,
          Finset.coe_filter, Set.mem_ofPred_eq, hp, true_and]
      · simp only [Set.mem_inter_iff, Function.mem_support, hU p hp, ne_eq, not_true_eq_false,
          and_false]
    have hc (s : Finset ι) : Continuous fun y : K.polyhedron => ∑ p ∈ s, y.1 p :=
      continuous_finsetSum _ fun p _ => (continuous_apply p).comp continuous_subtype_val
    have hx : ∑ᶠ p ∈ g.toFun ⁻¹' {q}, x.1 p = ∑ p ∈ σ with g.toFun p = q, x.1 p := key _ σ h0
    have hx' : ∑ᶠ p ∈ g.toFun ⁻¹' {q}, x.1 p = 1 - ∑ p ∈ σ with g.toFun p ≠ q, x.1 p := by
      rw [hx, eq_sub_iff_add_eq, Finset.sum_filter_add_sum_filter_not, hsum]
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le (g := fun y : K.polyhedron =>
      ∑ p ∈ σ with g.toFun p = q, y.1 p) (h := fun y : K.polyhedron =>
      1 - ∑ p ∈ σ with g.toFun p ≠ q, y.1 p) ?_ ?_ (fun y => ?_) (fun y => ?_)
    · change Filter.Tendsto _ _ (nhds (∑ᶠ p ∈ g.toFun ⁻¹' {q}, x.1 p))
      rw [hx]
      exact (hc _).continuousAt
    · change Filter.Tendsto _ _ (nhds (∑ᶠ p ∈ g.toFun ⁻¹' {q}, x.1 p))
      rw [hx']
      exact (continuous_const.sub (hc _)).continuousAt
    all_goals
      obtain ⟨τ, -, h0', hpos', hsum'⟩ := y.2
      have hnn (p : ι) : 0 ≤ y.1 p := by
        by_cases hp : p ∈ τ
        · exact (hpos' p hp).le
        · exact (h0' p hp).ge
      have hU : ∑ p ∈ σ ∪ τ, y.1 p = 1 := by
        rw [← hsum']
        exact (Finset.sum_subset Finset.subset_union_right fun p _ hp => h0' p hp).symm
      have hy := key y.1 (σ ∪ τ) fun p hp => h0' p fun h => hp (Finset.mem_union_right σ h)
      dsimp only
      rw [hy]
    · exact Finset.sum_le_sum_of_subset_of_nonneg
        (Finset.filter_subset_filter _ Finset.subset_union_left) fun p _ _ => hnn p
    · rw [le_sub_iff_add_le, ← hU, ← Finset.sum_filter_add_sum_filter_not (σ ∪ τ)
        (fun p => g.toFun p = q)]
      exact add_le_add_right (Finset.sum_le_sum_of_subset_of_nonneg
        (Finset.filter_subset_filter (g.toFun · ≠ q) Finset.subset_union_left)
        fun p _ _ => hnn p) _

variable (K : AbstractSimplicialComplex ι) (k : Type) [Field k]

/-- The open star `U(σ) = ⋃_{τ ⊇ σ} |τ|` of a face: the points of `|S|` positive on every vertex
of `σ`; an open subset of `|S|`.
See more: Kashiwara, *The Riemann–Hilbert problem for holonomic systems*, Definition 1.5, p. 322.
Catalogue: rt-def-s-acyclic-sheaf. -/
def openStar (σ : Finset ι) : Opens K.polyhedron where
  carrier := {x | ∀ p ∈ σ, 0 < x.1 p}
  is_open' := by
    have : {x : K.polyhedron | ∀ p ∈ σ, 0 < x.1 p} = ⋂ p ∈ σ, {x | 0 < x.1 p} := by
      ext; simp only [Set.mem_ofPred_eq, Set.mem_iInter]
    rw [this]
    exact isOpen_biInter_finset fun p _ => isOpen_lt continuous_const
      ((continuous_apply p).comp continuous_subtype_val)

/-- The inclusion of the open simplex `|σ|` (with the subspace topology) into `|S|`.
See more: Kashiwara, *The Riemann–Hilbert problem for holonomic systems*, Definition 1.1, p. 322.
Catalogue: rt-def-constructible-sheaf-3. -/
def simplexIncl (σ : Finset ι) :
    TopCat.of {x : K.polyhedron // x.1 ∈ openSimplex σ} ⟶ K.polyhedron :=
  TopCat.ofHom ⟨Subtype.val, continuous_subtype_val⟩

/-- `Mod(S)`: the category of sheaves of `k`-vector spaces on `|S|`, for any field `k` (in the
source `k = ℂ`).
See more: Kashiwara, *The Riemann–Hilbert problem for holonomic systems*, §1.2, unnumbered, p. 322.
Catalogue: rt-def-category-sheaves-realization-simplicial-complex. -/
abbrev Sheaves : Type 1 :=
  TopCat.Sheaf (ModuleCat.{0} k) K.polyhedron

/-- A sheaf `F` on `|S|` is S-constructible if for every face `σ` the restriction `F||σ|` (the
inverse image along `|σ| ↪ |S|`) is a constant sheaf.
See more: Kashiwara, *The Riemann–Hilbert problem for holonomic systems*, Definition 1.1, p. 322.
Catalogue: rt-def-constructible-sheaf-3. -/
def sConstructible : ObjectProperty (K.Sheaves k) := fun F =>
  ∀ σ ∈ K, Sheaf.IsConstant (Opens.grothendieckTopology _)
    ((TopCat.Sheaf.pullback (ModuleCat.{0} k) (K.simplexIncl σ)).obj F)

/-- `S-Const(S)`: the full subcategory of `Mod(S)` on the S-constructible sheaves.
See more: Kashiwara, *The Riemann–Hilbert problem for holonomic systems*, Definition 1.1, p. 322.
Catalogue: rt-def-constructible-sheaf-3. -/
abbrev SConst : Type 1 := (K.sConstructible k).FullSubcategory

/-- A sheaf `F` on `|S|` is S-acyclic if `H^n(U(σ); F) = 0` for all faces `σ` and all `n ≠ 0`;
here `H^n(U; F) = Ext^n_{Mod(S)}(k_U, F)`, with `k_U` the sheaf of `k`-modules freely generated
by `U` (so `Hom(k_U, F) = F(U)`).
See more: Kashiwara, *The Riemann–Hilbert problem for holonomic systems*, Definition 1.5, p. 322.
Catalogue: rt-def-s-acyclic-sheaf. -/
def IsSAcyclic [HasExt.{w} (K.Sheaves k)] (F : K.Sheaves k) : Prop :=
  ∀ σ ∈ K, ∀ n : ℕ, Subsingleton (Abelian.Ext.{w} (C := K.Sheaves k)
    ((presheafToSheaf _ _).obj (yoneda.obj (K.openStar σ) ⋙ ModuleCat.free k)) F (n + 1))

section Derived

variable [(K.sConstructible k).ContainsZero] [(K.sConstructible k).IsClosedUnderKernels]
  [(K.sConstructible k).IsClosedUnderCokernels] [(K.sConstructible k).IsClosedUnderFiniteProducts]
  [HasDerivedCategory.{w} (K.SConst k)]

/-- `D(S-Const(S))`: the derived category of `S-Const(S)`, which is abelian because S-constructible
sheaves contain `0` and are closed under kernels, cokernels and finite products. These closure
properties are hypotheses here; `Canon.Lemmas.ComplementaryLemmas.SConstructible.Abelian` proves them for
every simplicial complex.
See more: Kashiwara, *The Riemann–Hilbert problem for holonomic systems*, §1.3, unnumbered
(immediately before Theorem 1.10), p. 324.
Catalogue: rt-def-derived-category-s-const-constructible-cohomology-counterpar. -/
abbrev DerivedSConst : Type _ := DerivedCategory (K.SConst k)

/-- `D⁺(S-Const(S))`: the objects of `D(S-Const(S))` that are bounded below, so that their
cohomology vanishes in all degrees below some integer; the integer may depend on the object. The
full subcategory is Mathlib's `DerivedCategory.Plus` of `S-Const(S)`.
See more: Kashiwara, *The Riemann–Hilbert problem for holonomic systems*, §1.3, unnumbered
(immediately before Theorem 1.10), p. 324.
Catalogue: rt-def-derived-category-s-const-constructible-cohomology-counterpar. -/
abbrev plusSConst : ObjectProperty (K.DerivedSConst k) := DerivedCategory.TStructure.t.plus

end Derived

/-- `D⁺_{S-const}(S)`: the objects `F` of `D(Mod(S))` that are bounded below (their cohomology
vanishes in all degrees below some integer, which may depend on `F`) and all of whose cohomology
sheaves `H^n(F)` are S-constructible.
See more: Kashiwara, *The Riemann–Hilbert problem for holonomic systems*, §1.3, unnumbered
(immediately before Theorem 1.10), p. 324.
Catalogue: rt-def-derived-category-s-const-constructible-cohomology-counterpar. -/
def plusSConstructible [HasDerivedCategory.{w} (K.Sheaves k)] :
    ObjectProperty (DerivedCategory (K.Sheaves k)) :=
  DerivedCategory.TStructure.t.plus ⊓ fun F =>
    ∀ n : ℤ, K.sConstructible k ((DerivedCategory.homologyFunctor _ n).obj F)

end AbstractSimplicialComplex
