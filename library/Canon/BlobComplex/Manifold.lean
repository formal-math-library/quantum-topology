/-
Compact manifolds, their boundaries and gluings, as used by the blob complex.
-/
import Canon.TopManifold.Basic
import Canon.TopManifold.Boundary
import Canon.Lemmas.TopManifold.Double

/-!
# Compact manifolds and gluing

The manifolds on which fields live are compact topological manifolds, possibly with boundary.
A gluing identifies two copies of a manifold of codimension one in the boundary; a sequence of
gluings that starts at a manifold `M₀` and ends at `M` is a gluing decomposition of `M`.

## Main definitions

* `BlobComplex.Manifold k`: the compact `k`-manifolds.
* `BlobComplex.Gluing X W`: the manifold `W` is `X` glued to itself along two copies of a
  manifold in the boundary.
* `BlobComplex.GluingSequence X W`: gluing decompositions.
-/

open Set Topology

noncomputable section

namespace BlobComplex

/-- A **compact `k`-manifold**, possibly with boundary: an object of the category of
`k`-manifolds and homeomorphisms on which fields live.

See more: morrison-walker-blob-complex p.14
Convention: generalises p.14's PL manifolds (p.14 also allows oriented, smooth, spin etc.): compact (p.13) topological manifolds, plain homeomorphisms; compact PL ones are such, with the same boundary; p.50 calls adapting the techniques to topological manifolds an open question; lowest universe. -/
structure Manifold (k : ℕ) : Type 1 where
  /-- The points. -/
  carrier : Type
  [topology : TopologicalSpace carrier]
  [compactSpace : CompactSpace carrier]
  isTopologicalManifold : TopManifold.IsTopologicalManifold k carrier

namespace Manifold

variable {k : ℕ}

instance : CoeSort (Manifold k) Type := ⟨carrier⟩
instance (X : Manifold k) : TopologicalSpace X := X.topology
instance (X : Manifold k) : CompactSpace X := X.compactSpace

instance (X : Manifold k) : T2Space X := X.isTopologicalManifold.2.1
instance (X : Manifold k) : SecondCountableTopology X := X.isTopologicalManifold.1

/-- The boundary points of a compact `(k+1)`-manifold. -/
abbrev boundarySet (X : Manifold (k + 1)) : Set X := TopManifold.boundary (k + 1) X

/-- The boundary points form a closed set. -/
theorem isClosed_boundarySet (X : Manifold (k + 1)) : IsClosed X.boundarySet :=
  TopManifold.isClosed_boundary_of_forall_exists_chart
    X.isTopologicalManifold.exists_halfSpace_chart

/-- The boundary points form a manifold of one dimension less. -/
theorem isTopologicalManifold_boundarySet (X : Manifold (k + 1)) :
    TopManifold.IsTopologicalManifold k ↥X.boundarySet :=
  X.isTopologicalManifold.isTopologicalManifold_boundary

/-- Homeomorphisms preserve the boundary points. -/
theorem image_boundarySet {X Y : Manifold (k + 1)} (e : X ≃ₜ Y) :
    e '' X.boundarySet = Y.boundarySet :=
  TopManifold.image_boundary e

/-- The **boundary** of a compact `(k+1)`-manifold, a compact `k`-manifold: the points with a
chart onto the bounding hyperplane of a half-space.

See more: morrison-walker-blob-complex p.14 -/
def boundary (X : Manifold (k + 1)) : Manifold k where
  carrier := ↥X.boundarySet
  compactSpace := isCompact_iff_compactSpace.1 X.isClosed_boundarySet.isCompact
  isTopologicalManifold := X.isTopologicalManifold_boundarySet

/-- The inclusion of the boundary. -/
def boundaryIncl (X : Manifold (k + 1)) : C(X.boundary, X) := ⟨Subtype.val, continuous_subtype_val⟩

/-- The homeomorphism of boundaries induced by a homeomorphism. -/
def boundaryMap {X Y : Manifold (k + 1)} (e : X ≃ₜ Y) : X.boundary ≃ₜ Y.boundary :=
  (e.image X.boundarySet).trans (Homeomorph.setCongr (image_boundarySet e))

/-- The disjoint union of two manifolds is a manifold. -/
theorem isTopologicalManifold_sum (X Y : Manifold k) :
    TopManifold.IsTopologicalManifold k (X ⊕ Y) := by
  refine ⟨inferInstance, inferInstance, fun x => ?_⟩
  rcases x with x | x
  · rcases X.isTopologicalManifold.2.2 x with ⟨Φ, hΦ⟩ | ⟨h, Φ, hΦ, h0⟩
    · exact Or.inl ⟨Φ.lift_openEmbedding IsOpenEmbedding.inl, x, hΦ, rfl⟩
    · exact Or.inr ⟨h, Φ.lift_openEmbedding IsOpenEmbedding.inl, ⟨x, hΦ, rfl⟩, by
        rw [OpenPartialHomeomorph.lift_openEmbedding_apply]; exact h0⟩
  · rcases Y.isTopologicalManifold.2.2 x with ⟨Φ, hΦ⟩ | ⟨h, Φ, hΦ, h0⟩
    · exact Or.inl ⟨Φ.lift_openEmbedding IsOpenEmbedding.inr, x, hΦ, rfl⟩
    · exact Or.inr ⟨h, Φ.lift_openEmbedding IsOpenEmbedding.inr, ⟨x, hΦ, rfl⟩, by
        rw [OpenPartialHomeomorph.lift_openEmbedding_apply]; exact h0⟩

/-- The disjoint union. -/
def sum (X Y : Manifold k) : Manifold k where
  carrier := X ⊕ Y
  isTopologicalManifold := isTopologicalManifold_sum X Y

/-- The boundary points of a disjoint union that lie in the first part. -/
theorem inl_mem_boundarySet {X Y : Manifold (k + 1)} (x : X) :
    (Sum.inl x : X.sum Y) ∈ (X.sum Y).boundarySet ↔ x ∈ X.boundarySet :=
  TopManifold.mem_boundary_iff_of_isOpenEmbedding IsOpenEmbedding.inl x

/-- The boundary points of a disjoint union that lie in the second part. -/
theorem inr_mem_boundarySet {X Y : Manifold (k + 1)} (y : Y) :
    (Sum.inr y : X.sum Y) ∈ (X.sum Y).boundarySet ↔ y ∈ Y.boundarySet :=
  TopManifold.mem_boundary_iff_of_isOpenEmbedding IsOpenEmbedding.inr y

/-- The boundary of a disjoint union is the disjoint union of the boundaries. -/
def boundarySum (X Y : Manifold (k + 1)) :
    X.boundary.sum Y.boundary ≃ₜ (X.sum Y).boundary :=
  Continuous.homeoOfEquivCompactToT2
    (f := Equiv.ofBijective
      (Sum.elim
        (fun x : X.boundary => (⟨Sum.inl x.1,
          (inl_mem_boundarySet x.1).2 x.2⟩ :
            (X.sum Y).boundary))
        fun y : Y.boundary => ⟨Sum.inr y.1,
          (inr_mem_boundarySet y.1).2 y.2⟩)
      ⟨by
        rintro (x | x) (y | y) h <;> have h' := congrArg Subtype.val h
        · exact congrArg Sum.inl (Subtype.ext (Sum.inl.inj h'))
        · exact (Sum.inl_ne_inr h').elim
        · exact (Sum.inr_ne_inl h').elim
        · exact congrArg Sum.inr (Subtype.ext (Sum.inr.inj h')),
      by
        rintro ⟨x | x, hx⟩
        · exact ⟨Sum.inl ⟨x, (inl_mem_boundarySet x).1 hx⟩, rfl⟩
        · exact ⟨Sum.inr ⟨x, (inr_mem_boundarySet x).1 hx⟩, rfl⟩⟩)
    (continuous_sumElim.2
      ⟨(continuous_inl.comp continuous_subtype_val).subtype_mk _,
        (continuous_inr.comp continuous_subtype_val).subtype_mk _⟩)

/-- The product of a manifold with the unit interval is a manifold. -/
theorem isTopologicalManifold_prodInterval (Y : Manifold k) :
    TopManifold.IsTopologicalManifold (k + 1) (Y × unitInterval) := by
  rcases k with _ | k
  · have := Y.isTopologicalManifold.discreteTopology
    refine TopManifold.isTopologicalManifold_of_forall_exists_chart fun p => ?_
    obtain ⟨Φ, hΦ⟩ :=
      TopManifold.isTopologicalManifold_unitInterval.exists_halfSpace_chart p.2
    have he : IsOpenEmbedding (fun t : unitInterval => (p.1, t)) :=
      ⟨Topology.IsEmbedding.of_leftInverse (fun t => rfl) continuous_snd (by fun_prop), by
        rw [show range (fun t : unitInterval => (p.1, t)) = Prod.fst ⁻¹' {p.1} by
          ext ⟨y, t⟩; simp [eq_comm]]
        exact (isOpen_discrete _).preimage continuous_fst⟩
    exact ⟨Φ.lift_openEmbedding he, p.2, hΦ, rfl⟩
  · exact Y.isTopologicalManifold.prod_one TopManifold.isTopologicalManifold_unitInterval

/-- The product with the unit interval. -/
def prodInterval (Y : Manifold k) : Manifold (k + 1) where
  carrier := Y × unitInterval
  isTopologicalManifold := isTopologicalManifold_prodInterval Y

/-- A manifold is a ball if it is homeomorphic to the standard ball. -/
def IsBall (X : Manifold k) : Prop :=
  Nonempty (X ≃ₜ Metric.closedBall (0 : EuclideanSpace ℝ (Fin k)) 1)

end Manifold

variable {k : ℕ}

/-- A **gluing**: `W` is obtained from `X` by gluing two disjoint copies of a manifold `seam` in
the boundary of `X` to each other.

See more: morrison-walker-blob-complex p.22
Convention: a step of p.22's gluing decompositions, by a continuous surjection pairing only the two copies, which are embedded compact manifolds of codimension 0 in the boundary; wider than PL: their rims need not be flat, so the rest of the boundary need be no manifold; only the glued space is asked to be one. -/
structure Gluing (X W : Manifold (k + 1)) where
  /-- The manifold along which is glued. -/
  seam : Manifold k
  /-- The first copy. -/
  fst : C(seam, X.boundary)
  /-- The second copy. -/
  snd : C(seam, X.boundary)
  fst_injective : Function.Injective fst
  snd_injective : Function.Injective snd
  disjoint_range : Disjoint (range fst) (range snd)
  /-- The identification map. -/
  proj : C(X, W)
  proj_surjective : Function.Surjective proj
  proj_eq_iff : ∀ x y, proj x = proj y ↔ x = y ∨ ∃ p,
    (x = (fst p).1 ∧ y = (snd p).1) ∨ (x = (snd p).1 ∧ y = (fst p).1)

namespace Gluing

variable {X W : Manifold (k + 1)}

/-- A gluing of a manifold homeomorphic to `X`. -/
def precomp {X' : Manifold (k + 1)} (g : Gluing X W) (e : X' ≃ₜ X) : Gluing X' W where
  seam := g.seam
  fst := (⟨(Manifold.boundaryMap e).symm, (Manifold.boundaryMap e).symm.continuous⟩ :
    C(X.boundary, X'.boundary)).comp g.fst
  snd := (⟨(Manifold.boundaryMap e).symm, (Manifold.boundaryMap e).symm.continuous⟩ :
    C(X.boundary, X'.boundary)).comp g.snd
  fst_injective := (Manifold.boundaryMap e).symm.injective.comp g.fst_injective
  snd_injective := (Manifold.boundaryMap e).symm.injective.comp g.snd_injective
  disjoint_range := by
    show Disjoint (range ((Manifold.boundaryMap e).symm ∘ g.fst))
      (range ((Manifold.boundaryMap e).symm ∘ g.snd))
    rw [range_comp, range_comp]
    exact (disjoint_image_iff (Manifold.boundaryMap e).symm.injective).2 g.disjoint_range
  proj := g.proj.comp ⟨e, e.continuous⟩
  proj_surjective := g.proj_surjective.comp e.surjective
  proj_eq_iff x y := by
    have key : ∀ (z : X') (p : X.boundary),
        z = ((Manifold.boundaryMap e).symm p).1 ↔ e z = p.1 := fun z p => by
      constructor
      · rintro rfl; exact e.apply_symm_apply _
      · intro h; exact e.injective (h.trans (e.apply_symm_apply _).symm)
    show g.proj (e x) = g.proj (e y) ↔ _
    rw [g.proj_eq_iff, e.injective.eq_iff]
    simp only [ContinuousMap.comp_apply, ContinuousMap.coe_mk, key]

/-- Both copies of the seam, as a part of the boundary. -/
def seams (g : Gluing X W) : C(g.seam.sum g.seam, X.boundary) :=
  ⟨Sum.elim g.fst g.snd, continuous_sumElim.2 ⟨g.fst.continuous, g.snd.continuous⟩⟩

end Gluing

/-- A **gluing decomposition** of `W` starting at `X`: a sequence of gluings from `X` to a
manifold homeomorphic to `W`.  In dimension `0`, where nothing can be glued, it is a
homeomorphism.

See more: morrison-walker-blob-complex p.22
Convention: the last manifold of the sequence is identified with `W` by a given homeomorphism; a sequence without gluings is a homeomorphism. -/
inductive GluingSequence : ∀ {k : ℕ}, Manifold k → Manifold k → Type 1
  | homeo {k : ℕ} {X W : Manifold k} (e : X ≃ₜ W) : GluingSequence X W
  | glue {k : ℕ} {X Z W : Manifold (k + 1)} (g : Gluing X Z) (h : GluingSequence Z W) :
      GluingSequence X W

namespace GluingSequence

/-- The composite map of a gluing decomposition. -/
def proj : ∀ {k : ℕ} {X W : Manifold k}, GluingSequence X W → C(X, W)
  | _, _, _, .homeo e => ⟨e, e.continuous⟩
  | _, _, _, .glue g h => h.proj.comp g.proj

theorem proj_surjective : ∀ {k : ℕ} {X W : Manifold k} (h : GluingSequence X W),
    Function.Surjective h.proj
  | _, _, _, .homeo e => e.surjective
  | _, _, _, .glue g h => h.proj_surjective.comp g.proj_surjective

/-- Following a gluing decomposition by another. -/
def append : ∀ {k : ℕ} {X Z W : Manifold k},
    GluingSequence X Z → GluingSequence Z W → GluingSequence X W
  | _, _, _, _, .homeo e, .homeo e' => .homeo (e.trans e')
  | _, _, _, _, .homeo e, .glue g h => .glue (g.precomp e) h
  | _, _, _, _, .glue g h, h' => .glue g (h.append h')

end GluingSequence

end BlobComplex

end
