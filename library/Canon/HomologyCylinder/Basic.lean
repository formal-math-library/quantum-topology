/-
Homology cylinders over a surface with one boundary circle.
-/
import Canon.HomologyCylinder.Surface
import Canon.TopManifold.Basic

/-!
# Homology cylinders

A homology cylinder over `Σ = Σ_{g,1}` is a compact oriented 3-manifold `M` with two embeddings
`i₊`, `i₋` of `Σ` in `∂M`, the first preserving and the second reversing the orientation, which
cover `∂M`, meet exactly in their common values on `∂Σ` and induce isomorphisms in integral
homology.  The product of `M` and `N` glues the bottom of the first factor `M` to the top of
the second factor `N`.

## Main definitions

* `HomologyCylinder S`: the homology cylinders over `S`.
* `HomologyCylinder.IsProduct M N P`: `P` is the product of `M` and `N`, `M` on top.
* `HomologyCylinder.IsMappingCylinder φ M`: `M` is the mapping cylinder of `φ`.
-/

open CategoryTheory AlgebraicTopology TopManifold Set

noncomputable section

namespace HomologyCylinder

variable {g : ℕ} (S : Surface.OneBoundary g) {M : Type} [TopologicalSpace M]

/-- For a manifold `M` with fundamental class `z` and a part `B` of its boundary, the image of
`∂z` in `H₂(∂M, B; ℤ)`. -/
def boundaryPartClass
    (z : relativeHomology ℤ (univ : Set M) (manifoldBoundary 3 M) (subset_univ _) 3)
    (B : Set M) (hB : B ⊆ manifoldBoundary 3 M) :
    relativeHomology ℤ (manifoldBoundary 3 M) B hB 2 :=
  (relativeHomology.fromAbsolute ℤ (manifoldBoundary 3 M) B hB 2).hom
    ((relativeHomology.boundary ℤ univ (manifoldBoundary 3 M) (subset_univ _) 2).hom z)

/-- The image of the fundamental class of `Σ` in `H₂(∂M, B; ℤ)` under a map of `Σ` into `∂M`
which sends `∂Σ` into `B`. -/
def embeddedClass (f : C(S.carrier, M)) (B : Set M) (hB : B ⊆ manifoldBoundary 3 M)
    (hf : MapsTo f univ (manifoldBoundary 3 M)) (hfB : MapsTo f S.boundary B) :
    relativeHomology ℤ (manifoldBoundary 3 M) B hB 2 :=
  (relativeHomology.map ℤ f (subset_univ S.boundary) hB hf hfB 2).hom S.fundamentalClass

omit [TopologicalSpace M] in
theorem subset_left_of_union_eq {A B C : Set M} (h : A ∪ B = C) : A ⊆ C :=
  h ▸ subset_union_left

omit [TopologicalSpace M] in
theorem subset_right_of_union_eq {A B C : Set M} (h : A ∪ B = C) : B ⊆ C :=
  h ▸ subset_union_right

theorem mapsTo_range_of_eqOn {A : Set S.carrier} {f f' : C(S.carrier, M)}
    (h : ∀ x ∈ A, f x = f' x) : MapsTo f A (range f') :=
  fun x hx => ⟨x, (h x hx).symm⟩

theorem mapsTo_univ_of_range_subset {B : Set M} {f : C(S.carrier, M)} (h : range f ⊆ B) :
    MapsTo f univ B :=
  fun x _ => h ⟨x, rfl⟩

end HomologyCylinder

open HomologyCylinder in
/-- A **homology cylinder** `(M, i₊, i₋)` over the surface `Σ = Σ_{g,1}`: a compact oriented
3-manifold `M` with embeddings `i₊, i₋ : Σ → ∂M` such that `∂M = i₊(Σ) ∪ i₋(Σ)`,
`i₊(Σ) ∩ i₋(Σ) = i₊(∂Σ)` and `i₊ = i₋` on `∂Σ`, with `i₊` orientation preserving and `i₋`
orientation reversing, both inducing isomorphisms `H_*(Σ; ℤ) → H_*(M; ℤ)`.  The orientation is
the fundamental class in `H₃(M, ∂M; ℤ)`, and `∂M` gets its boundary by the connecting map.

See more: garoufalidis-levine-tree-level-invariants p.6
See more: habiro-claspers p.79
Convention: a topological manifold; the boundary orientation is the connecting image of the fundamental class, read in H₂(∂M, other half) against that of Σ; connectedness follows from the isomorphism on H₀; the boundary is pinched along ∂Σ as printed, unlike the vertical one of `HomologyCobordism.Cylinder`. -/
structure HomologyCylinder {g : ℕ} (S : Surface.OneBoundary g) where
  /-- The underlying space. -/
  carrier : Type
  [topologicalSpace : TopologicalSpace carrier]
  /-- It is a 3-manifold. -/
  isTopologicalManifold : IsTopologicalManifold 3 carrier
  /-- It is compact. -/
  compactSpace : CompactSpace carrier
  /-- The fundamental class in `H₃(M, ∂M; ℤ)`. -/
  fundamentalClass :
    relativeHomology ℤ (univ : Set carrier) (manifoldBoundary 3 carrier) (subset_univ _) 3
  /-- It is the fundamental class of an orientation. -/
  exists_orientation : ∃ μ, IsRelativeFundamentalClass μ fundamentalClass
  /-- The top embedding `i₊`. -/
  plus : C(S.carrier, carrier)
  /-- The bottom embedding `i₋`. -/
  minus : C(S.carrier, carrier)
  /-- `i₊` is an embedding. -/
  isEmbedding_plus : Topology.IsEmbedding plus
  /-- `i₋` is an embedding. -/
  isEmbedding_minus : Topology.IsEmbedding minus
  /-- The two images cover the boundary. -/
  range_union_range : range plus ∪ range minus = manifoldBoundary 3 carrier
  /-- The two images meet exactly in the image of `∂Σ`. -/
  range_inter_range : range plus ∩ range minus = plus '' S.boundary
  /-- The two embeddings agree on `∂Σ`. -/
  eq_on_boundary : ∀ x ∈ S.boundary, plus x = minus x
  /-- `i₊` preserves the orientation. -/
  orientation_plus :
    boundaryPartClass fundamentalClass (range minus) (subset_right_of_union_eq range_union_range) =
      embeddedClass S plus (range minus) (subset_right_of_union_eq range_union_range)
        (mapsTo_univ_of_range_subset S (subset_left_of_union_eq range_union_range))
        (mapsTo_range_of_eqOn S eq_on_boundary)
  /-- `i₋` reverses the orientation. -/
  orientation_minus :
    boundaryPartClass fundamentalClass (range plus) (subset_left_of_union_eq range_union_range) =
      -embeddedClass S minus (range plus) (subset_left_of_union_eq range_union_range)
        (mapsTo_univ_of_range_subset S (subset_right_of_union_eq range_union_range))
        (mapsTo_range_of_eqOn S fun x hx => (eq_on_boundary x hx).symm)
  /-- `i₊` induces isomorphisms in integral homology. -/
  isIso_plus : ∀ n, IsIso (((singularHomologyFunctor (ModuleCat.{0} ℤ) n).obj
    (ModuleCat.of ℤ (ULift.{0} ℤ))).map (TopCat.ofHom plus))
  /-- `i₋` induces isomorphisms in integral homology. -/
  isIso_minus : ∀ n, IsIso (((singularHomologyFunctor (ModuleCat.{0} ℤ) n).obj
    (ModuleCat.of ℤ (ULift.{0} ℤ))).map (TopCat.ofHom minus))

instance {g : ℕ} {S : Surface.OneBoundary g} (M : HomologyCylinder S) :
    TopologicalSpace M.carrier :=
  M.topologicalSpace

namespace HomologyCylinder

variable {g : ℕ} {S : Surface.OneBoundary g}

/-- A homeomorphism intertwining the embeddings maps the boundary into the boundary. -/
theorem mapsTo_manifoldBoundary {M N : HomologyCylinder S} (h : M.carrier ≃ₜ N.carrier)
    (hp : ∀ x, h (M.plus x) = N.plus x) (hm : ∀ x, h (M.minus x) = N.minus x) :
    MapsTo (h : C(M.carrier, N.carrier)) (manifoldBoundary 3 M.carrier)
      (manifoldBoundary 3 N.carrier) := by
  rw [← M.range_union_range, ← N.range_union_range]
  rintro _ (⟨x, rfl⟩ | ⟨x, rfl⟩)
  · exact Or.inl ⟨x, (hp x).symm⟩
  · exact Or.inr ⟨x, (hm x).symm⟩

/-- `P` is the **product** of the homology cylinders `M` and `N`, the first factor on top: the
result of gluing `i₋^M(x)` to `i₊^N(x)` for every `x ∈ Σ`.  So `P` is the union of embedded
copies of `M` and `N` which meet exactly in these identified points, its top embedding is that of
`M` and its bottom embedding that of `N`.

See more: garoufalidis-levine-tree-level-invariants p.6
See more: habiro-claspers p.77
Convention: a relation, with the printed order; the product M · N of the extension theorem's text, M below N, is this relation at (N, M), and in that order φ ↦ mapping cylinder respects composition; the orientation of P is the one that its own embeddings fix. -/
def IsProduct (M N P : HomologyCylinder S) : Prop :=
  ∃ (jN : C(N.carrier, P.carrier)) (jM : C(M.carrier, P.carrier)),
    Topology.IsEmbedding jN ∧ Topology.IsEmbedding jM ∧ range jN ∪ range jM = univ ∧
    (∀ x, jN (N.plus x) = jM (M.minus x)) ∧
    (∀ b a, jN b = jM a → ∃ x, b = N.plus x ∧ a = M.minus x) ∧
    (∀ x, P.minus x = jN (N.minus x)) ∧ (∀ x, P.plus x = jM (M.plus x))

/-- `M` is the **mapping cylinder** `c(φ)` of `φ`: the image of `Σ × [0, 1]` under a surjection
which identifies exactly the segments over the points of `∂Σ` to points, with
`i₊(x) = [φ(x), 1]` and `i₋(x) = [x, 0]`.  For `φ` the identity it is the trivial cylinder.

See more: garoufalidis-levine-tree-level-invariants p.7
Convention: a relation; φ acts at the top end; as M is Hausdorff and Σ × [0,1] compact, M then has the quotient topology. -/
def IsMappingCylinder (φ : S.homeoGroup) (M : HomologyCylinder S) : Prop :=
  ∃ q : C(S.carrier × unitInterval, M.carrier),
    Function.Surjective q ∧
    (∀ x y s t, q (x, s) = q (y, t) ↔ x = y ∧ (s = t ∨ x ∈ S.boundary)) ∧
    (∀ x, M.plus x = q ((φ : S.carrier ≃ₜ S.carrier) x, 1)) ∧ (∀ x, M.minus x = q (x, 0))

end HomologyCylinder

end
