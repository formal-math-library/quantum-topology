/-
Tests for componentwise bounding manifolds and the cells of the componentwise-signature bordism
bicategory.
-/
import Canon.Bordism.Signature
import Canon.Bordism.Bend
import Canon.Bordism.Glue
import Canon.Bordism.TwoDim
import Canon.Lemmas.Bordism.Boundary
import Canon.Lemmas.Bordism.BoundingPrecomp
import Canon.Lemmas.Bordism.CapDecomposition
import Canon.Lemmas.Bordism.CircleProduct
import Canon.Lemmas.Bordism.ClosedBordism
import Canon.Lemmas.Bordism.Cylinder
import Canon.Lemmas.Bordism.CylinderCollar
import Canon.Lemmas.Bordism.CylinderOrientation
import Canon.Lemmas.Bordism.GluingCongr
import Canon.Lemmas.Bordism.GluingUnique
import Canon.Lemmas.Bordism.SignatureInvariance
import Canon.Lemmas.Bordism.SignatureQuadric
import Canon.Lemmas.Bordism.SignatureSum
import Canon.Lemmas.Bordism.SolidTorus
import Canon.Lemmas.Bordism.TwoClosed
import Canon.Lemmas.Bordism.TwoCylinderUnit
import Canon.Bordism.TwoClass
import Canon.Bordism.TwoGluing.Sanity
import Canon.Lemmas.Bordism.TwoDim
import Canon.Lemmas.BordismPresentation.Signature.ReachedSplit
import Canon.Lemmas.BordismPresentation.Signature.WeightShift
import Canon.Lemmas.Manifold.ElimCollar
import Canon.Lemmas.Manifold.Orientation.Neg
import Canon.Lemmas.Manifold.Orientation.OpensTop
import Canon.Lemmas.Manifold.Orientation.PreservesAt
import Canon.Lemmas.Manifold.Orientation.Prod
import Canon.Lemmas.Manifold.SignatureDiffeomorph
import Canon.Lemmas.Manifold.SignatureEmpty
import Canon.Lemmas.Topology.SumComponent
import Canon.Lemmas.FurtherTheory.SignatureCircle.SignatureDetermines
import Canon.Lemmas.Manifold.Orientation.OpensSummand

/-!
# Tests for `Canon.Bordism.Signature`

Componentwise maps: a continuous map is componentwise exactly when it is a bijection on connected
components; maps between connected spaces and disjoint unions of componentwise maps are
componentwise; a space folded onto itself and the inclusion of a summand are not.

Bounding manifolds: the collar is an open embedding and is not onto; the boundary is a closed
copy of the bounded manifold, which is therefore compact and has no boundary; the orientation
convention of the collar cannot be exchanged.  The cylinder `[0, 1] × X` over a compact oriented
manifold `X` without boundary is a bounding manifold of two copies of `X`, one of them with the
opposite orientation, so an annulus bounds two circles; the real line bounds nothing.  Cobordant
bounding manifolds bound the same manifold, through a bijection.

Objects: the circle with the disc is an object; two circles with the annulus are not; the
bounding surface of a connected 1-manifold is connected, that of the empty 1-manifold is empty.

Closed-up surfaces: they exist and are covered by their three pieces; two closed-up surfaces of
the same surface are related by exactly one diffeomorphism compatible with the three inclusions,
which preserves orientation, so they are equivalent bordisms; the cylinder over the circle
between two discs closes up to the sphere made of two discs; a closed surface between empty
1-manifolds closes up to itself.

1-morphisms: the torus with the solid torus `S¹ × D²` is a 1-morphism from the empty object to
itself, and a surface whose boundary is one circle, closed up to the torus by the disc, is a
1-morphism from the empty object to the circle with the disc; the cylinder over the circle is
a 1-morphism from the circle with such a surface to the circle with the disc, closed up to the
torus by the two; the bounding 3-manifold of a
1-morphism is a bounding manifold of its closed-up surface, with one component for each
component of that surface, so a closed 3-manifold with points is not the bounding 3-manifold of
the empty surface.

2-morphisms: the five pieces cover a closed-up 3-manifold and are included injectively, the
bounding 3-manifold of the target with the opposite orientation, the bordism meets the bounding
3-manifolds of its two surfaces along these surfaces, and the two cylinders meet them along the
bounding surfaces of the two objects; two closed-up 3-manifolds of the same bordism are related
by exactly one diffeomorphism compatible with the five inclusions, which preserves orientation;
a closed 3-manifold between 1-morphisms without points
closes up to itself, and only to itself; the 3-torus with `S¹ × (S¹ × D²)` represents a
2-morphism, different from the empty one; a 3-manifold whose boundary is a torus, from the empty
surface to the torus with the solid torus, closes up to the 3-torus and represents a 2-morphism
with `S¹ × (S¹ × D²)`; a solid torus with the opposite orientation, from the torus with the
solid torus to the empty surface, closes up to `S¹ × S²`, made of the two solid tori; between two
objects with points, the circle with a surface `W` and the circle with the disc, the cylinder
over the cylinder over the circle, between two 1-morphisms with the bounding 3-manifolds
`S¹ × W` and `S¹ × D²`, closes up to the 3-torus, all five pieces having points, and represents
a 2-morphism with `S¹ × (S¹ × D²)`;
representatives without points are equivalent; the 3-torus with
`S¹ × (S¹ × W)`, for a surface `W` making the torus with the disc, and the 3-torus with
`S¹ × (S¹ × D²)` are equivalent representatives, their 4-manifolds making the 4-torus, which
bounds; equivalent representatives have equivalent bordisms and cobordant bounding 4-manifolds,
so a 2-morphism has a class of bordisms under it; the diffeomorphism of an equivalence need not
be the identity, and the 3-torus with `S¹ × (S¹ × D²)`, its boundary identified with the
3-torus in two ways which differ by a half turn, gives two representatives with the same
bordism and different bounding 4-manifolds which are the same 2-morphism; the signature of the
bounding 4-manifold depends only on the 2-morphism, so the 3-torus with two 4-manifolds of
different signatures gives two different 2-morphisms; signatures are compared component by
component, so on a closed-up 3-manifold with two components two 4-manifolds of the same signature
can give different 2-morphisms.
-/

noncomputable section

namespace BordismB.SignatureSanity

open scoped Manifold ContDiff Topology
open Set Function

/-! ### Componentwise maps -/

section Componentwise

variable {P W : Type*} [TopologicalSpace P] [TopologicalSpace W]

/-- A continuous map is componentwise exactly when it induces a bijection between the sets of
connected components. -/
theorem isComponentwise_iff_bijective_connectedComponentsMap {i : P → W} (hi : Continuous i) :
    IsComponentwise i ↔ Bijective hi.connectedComponentsMap := by
  constructor
  · rintro ⟨h₁, h₂⟩
    refine ⟨fun a b hab => ?_, fun c => ?_⟩
    · obtain ⟨x, rfl⟩ := ConnectedComponents.surjective_coe a
      obtain ⟨y, rfl⟩ := ConnectedComponents.surjective_coe b
      have h : (ConnectedComponents.mk (i y) : ConnectedComponents W) = .mk (i x) := hab.symm
      exact (ConnectedComponents.coe_eq_coe'.2 (h₂ x y (ConnectedComponents.coe_eq_coe'.1 h))).symm
    · obtain ⟨w, rfl⟩ := ConnectedComponents.surjective_coe c
      obtain ⟨x, hx⟩ := h₁ w
      exact ⟨.mk x, ConnectedComponents.coe_eq_coe'.2 hx⟩
  · rintro ⟨hinj, hsurj⟩
    refine ⟨fun w => ?_, fun x y hxy => ?_⟩
    · obtain ⟨a, ha⟩ := hsurj (.mk w)
      obtain ⟨x, rfl⟩ := ConnectedComponents.surjective_coe a
      exact ⟨x, ConnectedComponents.coe_eq_coe'.1 ha⟩
    · have h : hi.connectedComponentsMap (.mk y) = hi.connectedComponentsMap (.mk x) :=
        ConnectedComponents.coe_eq_coe'.2 hxy
      exact ConnectedComponents.coe_eq_coe'.1 (hinj h)

/-- A map from a connected space to a connected space is componentwise. -/
theorem isComponentwise_of_connectedSpace [ConnectedSpace P] [PreconnectedSpace W] (i : P → W) :
    IsComponentwise i :=
  ⟨fun w => ⟨Classical.arbitrary P, by rw [PreconnectedSpace.connectedComponent_eq_univ]; trivial⟩,
    fun x y _ => by rw [PreconnectedSpace.connectedComponent_eq_univ]; trivial⟩

/-- The target of a continuous componentwise map from a connected space is connected. -/
theorem connectedSpace_of_isComponentwise [ConnectedSpace P] {i : P → W} (hi : Continuous i)
    (h : IsComponentwise i) : ConnectedSpace W := by
  obtain ⟨x₀⟩ := (inferInstance : Nonempty P)
  have hsub : range i ⊆ connectedComponent (i x₀) :=
    (isPreconnected_range hi).subset_connectedComponent (mem_range_self x₀)
  have huniv : connectedComponent (i x₀) = univ := by
    refine eq_univ_of_forall fun w => ?_
    obtain ⟨x, hx⟩ := h.1 w
    have h1 : connectedComponent w = connectedComponent (i x) := connectedComponent_eq hx
    have h2 : connectedComponent (i x) = connectedComponent (i x₀) :=
      (connectedComponent_eq (hsub (mem_range_self x))).symm
    rw [← h2, ← h1]
    exact mem_connectedComponent
  have : PreconnectedSpace W := ⟨huniv ▸ isPreconnected_connectedComponent⟩
  exact ⟨⟨i x₀⟩⟩

/-- A homeomorphism is componentwise. -/
theorem isComponentwise_homeomorph (e : P ≃ₜ W) : IsComponentwise e := by
  refine ⟨fun w => ⟨e.symm w, by rw [e.apply_symm_apply]; exact mem_connectedComponent⟩,
    fun x y h => ?_⟩
  have := (e.symm.continuous.image_connectedComponent_subset (e x)) (mem_image_of_mem _ h)
  simpa using this

/-- A componentwise map from the empty space has an empty target: a component without a point
of the source is not allowed. -/
theorem isEmpty_of_isComponentwise [IsEmpty P] {i : P → W} (h : IsComponentwise i) : IsEmpty W :=
  ⟨fun w => isEmptyElim (h.1 w).choose⟩

/-- A map to the empty space is componentwise. -/
theorem isComponentwise_of_isEmpty [IsEmpty W] (i : P → W) : IsComponentwise i :=
  ⟨fun w => isEmptyElim w, fun x => isEmptyElim (i x)⟩

/-- Two copies of a space folded onto it are not componentwise: a component of the target
contains two components of the source. -/
theorem not_isComponentwise_sumElim_id [Nonempty W] :
    ¬ IsComponentwise (Sum.elim id id : W ⊕ W → W) := by
  rintro ⟨-, h⟩
  obtain ⟨w⟩ := ‹Nonempty W›
  have h1 : (Sum.inr w : W ⊕ W) ∈ connectedComponent (Sum.inl w) :=
    h (Sum.inl w) (Sum.inr w) mem_connectedComponent
  rw [connectedComponent_sumInl] at h1
  obtain ⟨x, -, hx⟩ := h1
  exact Sum.inl_ne_inr hx

/-- A map from a disjoint union of two spaces with points to a connected space is not
componentwise. -/
theorem not_isComponentwise_sum_of_preconnectedSpace {P' : Type*} [TopologicalSpace P']
    [Nonempty P] [Nonempty P'] [PreconnectedSpace W] (i : P ⊕ P' → W) : ¬ IsComponentwise i := by
  rintro ⟨-, h⟩
  obtain ⟨x⟩ := ‹Nonempty P›
  obtain ⟨y⟩ := ‹Nonempty P'›
  have h1 : (Sum.inr y : P ⊕ P') ∈ connectedComponent (Sum.inl x) :=
    h (Sum.inl x) (Sum.inr y) (by rw [PreconnectedSpace.connectedComponent_eq_univ]; trivial)
  rw [connectedComponent_sumInl] at h1
  obtain ⟨z, -, hz⟩ := h1
  exact Sum.inl_ne_inr hz

/-- The inclusion of a summand is not componentwise when the other summand has a point: the
components of the other summand contain no point of the source. -/
theorem not_isComponentwise_inl {W' : Type*} [TopologicalSpace W'] [Nonempty W'] :
    ¬ IsComponentwise (Sum.inl : W → W ⊕ W') := by
  rintro ⟨h, -⟩
  obtain ⟨w'⟩ := ‹Nonempty W'›
  obtain ⟨x, hx⟩ := h (Sum.inr w')
  rw [connectedComponent_sumInr] at hx
  obtain ⟨y, -, hy⟩ := hx
  exact Sum.inr_ne_inl hy

/-- The disjoint union of two componentwise maps is componentwise. -/
theorem isComponentwise_sumMap {P' W' : Type*} [TopologicalSpace P'] [TopologicalSpace W']
    {i : P → W} {i' : P' → W'} (h : IsComponentwise i) (h' : IsComponentwise i') :
    IsComponentwise (Sum.map i i') := by
  refine ⟨?_, ?_⟩
  · rintro (w | w)
    · obtain ⟨x, hx⟩ := h.1 w
      exact ⟨Sum.inl x, by rw [connectedComponent_sumInl]; exact mem_image_of_mem _ hx⟩
    · obtain ⟨x, hx⟩ := h'.1 w
      exact ⟨Sum.inr x, by rw [connectedComponent_sumInr]; exact mem_image_of_mem _ hx⟩
  · rintro (x | x) (y | y) hxy
    · rw [Sum.map_inl, Sum.map_inl, connectedComponent_sumInl] at hxy
      obtain ⟨z, hz, hzy⟩ := hxy
      rw [connectedComponent_sumInl]
      exact mem_image_of_mem _ (h.2 x y (Sum.inl_injective hzy ▸ hz))
    · rw [Sum.map_inl, Sum.map_inr, connectedComponent_sumInl] at hxy
      obtain ⟨z, -, hzy⟩ := hxy
      exact absurd hzy Sum.inl_ne_inr
    · rw [Sum.map_inr, Sum.map_inl, connectedComponent_sumInr] at hxy
      obtain ⟨z, -, hzy⟩ := hxy
      exact absurd hzy Sum.inr_ne_inl
    · rw [Sum.map_inr, Sum.map_inr, connectedComponent_sumInr] at hxy
      obtain ⟨z, hz, hzy⟩ := hxy
      rw [connectedComponent_sumInr]
      exact mem_image_of_mem _ (h'.2 x y (Sum.inr_injective hzy ▸ hz))

end Componentwise

/-! ### Bounding manifolds -/

section Bounding

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {P : Type} [TopologicalSpace P] [ChartedSpace H P] [IsManifold I ∞ P]
  {o : Manifold.Orientation I P} (W : Bounding I P o)

/-- The collar of a bounding manifold is an open embedding of `[0, ∞) × P`. -/
theorem isOpenEmbedding_collar : Topology.IsOpenEmbedding W.collar :=
  Topology.IsOpenEmbedding.of_continuous_injective_isOpenMap
    W.isLocalDiffeomorph_collar.contMDiff.continuous W.injective_collar
    W.isLocalDiffeomorph_collar.isOpenMap

/-- A point of the collar lies on the boundary exactly when its half-line coordinate is `0`. -/
theorem collar_mem_boundary_iff (p : EuclideanHalfSpace 1 × P) :
    W.collar p ∈ ((𝓡∂ 1).prod I).boundary W.carrier ↔ p.1.1 0 = 0 := by
  rw [W.boundary_eq]
  constructor
  · rintro ⟨q, hq, hqp⟩
    rw [← W.injective_collar hqp]
    exact hq
  · exact fun h => ⟨p, h, rfl⟩

/-- The boundary of a bounding manifold of `P` is a copy of `P`: the map `x ↦ collar (0, x)` is
a closed embedding of `P` whose image is the boundary. -/
theorem isClosedEmbedding_collar_zero :
    Topology.IsClosedEmbedding (fun x : P => W.collar (Manifold.halfLineMk 0, x)) ∧
      range (fun x : P => W.collar (Manifold.halfLineMk 0, x)) =
        ((𝓡∂ 1).prod I).boundary W.carrier := by
  have hrange : range (fun x : P => W.collar (Manifold.halfLineMk 0, x)) =
      ((𝓡∂ 1).prod I).boundary W.carrier := by
    rw [W.boundary_eq]
    ext w
    constructor
    · rintro ⟨x, rfl⟩
      exact ⟨_, (halfLine_coord_eq_zero_iff _).2 rfl, rfl⟩
    · rintro ⟨⟨t, x⟩, ht, rfl⟩
      obtain rfl : t = Manifold.halfLineMk 0 := (halfLine_coord_eq_zero_iff _).1 ht
      exact ⟨x, rfl⟩
  refine ⟨⟨(isOpenEmbedding_collar W).isEmbedding.comp (isEmbedding_prodMkRight _), ?_⟩, hrange⟩
  rw [hrange]
  exact ModelWithCorners.isClosed_boundary (n := ∞) (by simp)

/-- A manifold with a bounding manifold is compact. -/
theorem compactSpace_of_bounding (W : Bounding I P o) : CompactSpace P :=
  (isClosedEmbedding_collar_zero W).1.compactSpace

/-- A manifold with a bounding manifold has no boundary. -/
theorem boundary_eq_empty_of_bounding (W : Bounding I P o) : I.boundary P = ∅ := by
  have hpre := IsLocalDiffeomorph.preimage_boundary (n := ∞) (by simp) W.isLocalDiffeomorph_collar
  refine eq_empty_of_forall_notMem fun x hx => ?_
  have hmem : (Manifold.halfLineMk 1, x) ∈
      ((𝓡∂ 1).prod I).boundary (EuclideanHalfSpace 1 × P) := by
    rw [ModelWithCorners.boundary_prod]
    exact Or.inl ⟨mem_univ _, hx⟩
  rw [← hpre] at hmem
  have := (collar_mem_boundary_iff W _).1 hmem
  simp [Manifold.halfLineMk] at this

/-- The orientation convention of the collar cannot be exchanged: the collar of a bounding
manifold of a manifold with a point does not preserve the product orientation. -/
theorem not_preserves_collar [Nonempty P] :
    ¬ (BordismB.halfLine.prod o).Preserves W.orientation W.collar := by
  obtain ⟨x⟩ := ‹Nonempty P›
  intro h
  exact (h (Manifold.halfLineMk 0, x)).not_neg (W.reverses_collar (Manifold.halfLineMk 0, x))

/-- The collar of a bounding manifold of a manifold with a point is not onto: the bounding
manifold is compact and `[0, ∞) × P` is not. -/
theorem not_surjective_collar [Nonempty P] : ¬ Surjective W.collar := by
  intro hsurj
  obtain ⟨x⟩ := ‹Nonempty P›
  have e : EuclideanHalfSpace 1 × P ≃ₜ W.carrier :=
    (isOpenEmbedding_collar W).isEmbedding.toHomeomorphOfSurjective hsurj
  have hc : CompactSpace (EuclideanHalfSpace 1 × P) := e.symm.compactSpace
  have hc' : IsCompact (range fun p : EuclideanHalfSpace 1 × P => p.1.1 0) :=
    isCompact_range (by fun_prop)
  obtain ⟨b, hb⟩ := hc'.bddAbove
  have hmem : (max b 0 + 1) ∈ range fun p : EuclideanHalfSpace 1 × P => p.1.1 0 :=
    ⟨(Manifold.halfLineMk (max b 0 + 1), x),
      Manifold.halfLineCoord_mk_of_nonneg (t := max b 0 + 1) (by positivity)⟩
  have := hb hmem
  have := le_max_left b 0
  linarith

/-- The real line has no bounding manifold: it is not compact. -/
theorem isEmpty_bounding_real (o : Manifold.Orientation 𝓘(ℝ, ℝ) ℝ) :
    IsEmpty (Bounding 𝓘(ℝ, ℝ) ℝ o) :=
  ⟨fun W => not_compactSpace_iff.2 inferInstance (compactSpace_of_bounding W)⟩

/-- The empty manifold, as a bounding manifold of a manifold without points. -/
def emptyBounding [IsEmpty P] (o : Manifold.Orientation I P) : Bounding I P o :=
  letI : ChartedSpace (ModelProd (EuclideanHalfSpace 1) H) Empty := ChartedSpace.empty _ _
  { carrier := Empty
    orientation := Manifold.Orientation.ofIsEmpty
    collar := fun p => isEmptyElim p.2
    isLocalDiffeomorph_collar := fun p => isEmptyElim p.2
    injective_collar := fun p => isEmptyElim p.2
    reverses_collar := fun p => isEmptyElim p.2
    boundary_eq := Subsingleton.elim _ _ }

/-- The empty manifold is a bounding manifold of a manifold without points. -/
theorem exists_bounding_of_isEmpty [IsEmpty P] (o : Manifold.Orientation I P) :
    ∃ W : Bounding I P o, IsEmpty W.carrier :=
  ⟨emptyBounding o, inferInstanceAs (IsEmpty Empty)⟩

end Bounding

section Cylinder

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  (X : Type) [TopologicalSpace X] [T2Space X] [CompactSpace X] [ChartedSpace H X]
  [IsManifold I ∞ X] [BoundarylessManifold I X] (o : Manifold.Orientation I X)

/-- The cylinder `[0, 1] × X` over a compact oriented manifold `X` without boundary is a bounding
manifold of two copies of `X`, the first with the opposite orientation: it carries the product
orientation, and its collar is made of the collar `(t, x) ↦ (t / (1 + 2 t), x)` of the end
`{0} × X` and the collar `(t, x) ↦ (1 - t / (1 + 2 t), x)` of the end `{1} × X`. -/
theorem exists_bounding_cylinder :
    ∃ (B : Bounding I (X ⊕ X) ((-o).sum o))
      (h : B.carrier ≃ₘ^∞⟮(𝓡∂ 1).prod I, (𝓡∂ 1).prod I⟯ (Icc (0 : ℝ) 1 × X)),
      B.orientation.Preserves ((Manifold.Orientation.icc 0 1).prod o) h ∧
        (∀ p : EuclideanHalfSpace 1 × X, h (B.collar (p.1, Sum.inl p.2)) = cylinderInCollar X p) ∧
        ∀ p : EuclideanHalfSpace 1 × X, h (B.collar (p.1, Sum.inr p.2)) = cylinderOutCollar X p :=
  ⟨{ carrier := Icc (0 : ℝ) 1 × X
     orientation := (Manifold.Orientation.icc 0 1).prod o
     collar := Manifold.elimCollar (cylinderInCollar X) (cylinderOutCollar X)
     isLocalDiffeomorph_collar :=
       Manifold.isLocalDiffeomorph_elimCollar isLocalDiffeomorph_cylinderInCollar
         isLocalDiffeomorph_cylinderOutCollar
     injective_collar :=
       Manifold.injective_elimCollar injective_cylinderInCollar injective_cylinderOutCollar
         disjoint_range_cylinderCollars
     reverses_collar :=
       Manifold.Orientation.reverses_elimCollar
         (by
           rw [Manifold.Orientation.prod_neg]
           exact Manifold.Orientation.neg_reverses_iff.2 (preserves_cylinderInCollar o))
         (reverses_cylinderOutCollar o)
     boundary_eq :=
       boundary_cylinder.trans
         (Manifold.image_elimCollar (cylinderInCollar X) (cylinderOutCollar X)
           {t | t.1 0 = 0}).symm },
    Diffeomorph.refl _ _ _, fun x => Manifold.Orientation.preservesAt_id _ x, fun _ => rfl,
    fun _ => rfl⟩

/-- An annulus bounds two circles with opposite orientations. -/
theorem nonempty_bounding_circle_sum_circle :
    Nonempty (Bounding (𝓡 1) (circle.carrier ⊕ circle.carrier)
      ((-circle.orientation).sum circle.orientation)) :=
  (exists_bounding_cylinder circle.carrier circle.orientation).nonempty

end Cylinder

/-! ### Cobordant bounding manifolds -/

section Cobordant

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {P : Type} [TopologicalSpace P] [ChartedSpace H P] [IsManifold I ∞ P]
  {o : Manifold.Orientation I P}
  {P' : Type} [TopologicalSpace P'] [ChartedSpace H P'] [IsManifold I ∞ P']
  {o' : Manifold.Orientation I P'}

/-- Two bounding manifolds can only be cobordant along a bijection of the manifolds that they
bound: the two boundaries are glued to each other point by point, and no boundary is left. -/
theorem bijective_of_isCobordant {W : Bounding I P o} {W' : Bounding I P' o'} {φ : P → P'}
    (h : W.IsCobordant W' φ) : Bijective φ := by
  obtain ⟨V, _, _, _, oV, k, k', ⟨-, ⟨hk, hk'⟩, ⟨-, heq⟩, -, hloc', -⟩, Z, -⟩ := h
  refine ⟨fun y₁ y₂ hy => ?_, fun y' => ?_⟩
  · have h1 : k (W.collar (Manifold.halfLineMk 0, y₁)) =
        k' (W'.collar (Manifold.halfLineMk 0, φ y₁)) := (heq _ _).2 ⟨y₁, rfl, rfl⟩
    have h2 : k (W.collar (Manifold.halfLineMk 0, y₂)) =
        k' (W'.collar (Manifold.halfLineMk 0, φ y₂)) := (heq _ _).2 ⟨y₂, rfl, rfl⟩
    rw [hy, ← h2] at h1
    exact (Prod.mk.inj (W.injective_collar (hk h1))).2
  · by_contra hy'
    have hnot : W'.collar (Manifold.halfLineMk 0, y') ∉
        (W'.collar ∘ Prod.map id φ) '' {p | p.1.1 0 = 0} := by
      rintro ⟨⟨t, y⟩, -, hp⟩
      exact hy' ⟨y, (Prod.mk.inj (W'.injective_collar hp)).2⟩
    have hb : ((𝓡∂ 1).prod I).IsBoundaryPoint (W'.collar (Manifold.halfLineMk 0, y')) :=
      (collar_mem_boundary_iff W' _).2 ((halfLine_coord_eq_zero_iff _).2 rfl)
    have hb' : k' (W'.collar (Manifold.halfLineMk 0, y')) ∈ ((𝓡∂ 1).prod I).boundary V :=
      ((hloc' _ hnot).1.isBoundaryPoint_iff (by simp)).1 hb
    rw [boundary_eq_empty_of_bounding Z] at hb'
    exact hb'

/-- Two bounding manifolds without points are cobordant: the empty manifold bounds the empty
manifold. -/
theorem isCobordant_of_isEmpty (W : Bounding I P o) (W' : Bounding I P' o') [IsEmpty W.carrier]
    [IsEmpty W'.carrier] (φ : P → P') : W.IsCobordant W' φ := by
  let _ : ChartedSpace (ModelProd (EuclideanHalfSpace 1) H) Empty := ChartedSpace.empty _ _
  obtain ⟨Z, hZ⟩ := exists_bounding_of_isEmpty (I := (𝓡∂ 1).prod I) (P := Empty)
    Manifold.Orientation.ofIsEmpty
  refine ⟨Empty, inferInstance, inferInstance, inferInstance, Manifold.Orientation.ofIsEmpty,
    fun w => isEmptyElim w, fun w => isEmptyElim w, ?_, Z, fun w => isEmptyElim w,
    fun v => isEmptyElim v⟩
  exact ⟨⟨continuous_of_const fun w => isEmptyElim w, continuous_of_const fun w => isEmptyElim w⟩,
    ⟨fun w => isEmptyElim w, fun w => isEmptyElim w⟩,
    ⟨Subsingleton.elim _ _, fun w => isEmptyElim w⟩, fun w => isEmptyElim w,
    fun w => isEmptyElim w, fun y => isEmptyElim (W.collar (Manifold.halfLineMk 0, y)),
    haveI : IsEmpty P := ⟨fun y => isEmptyElim (W.collar (Manifold.halfLineMk 0, y))⟩
    ⟨isFaceCollar_of_isEmpty _, isFaceCollar_of_isEmpty _⟩⟩

end Cobordant

/-! ### Objects -/

section Obj

open ClosedOrientedManifold (empty)

/-- The disc is a componentwise bounding surface of the circle. -/
theorem isComponentwise_disc_outEnd : IsComponentwise disc.outEnd :=
  have := connectedSpace_circle
  have := connectedSpace_disc
  isComponentwise_of_connectedSpace _

/-- The circle with the disc as its bounding surface is an object. -/
theorem exists_obj_circle_disc :
    ∃ A : CSig.Obj, (⟨A.manifold, A.bounding⟩ : Σ Y, BordismB (empty 1) Y) = ⟨circle, disc⟩ :=
  ⟨⟨circle, disc, isComponentwise_disc_outEnd⟩, rfl⟩

/-- The annulus, read as a surface with boundary two circles, is not a componentwise bounding
surface: it is connected and its boundary is not. -/
theorem not_isComponentwise_bendIn_cylinder_circle :
    ¬ IsComponentwise (bendIn (cylinder circle)).outEnd := by
  have hcirc : ConnectedSpace circle.carrier := connectedSpace_circle
  have hcyl : ConnectedSpace (cylinder circle).carrier :=
    (cylinderDiffeomorph circle).toHomeomorph.symm.surjective.connectedSpace
      (cylinderDiffeomorph circle).toHomeomorph.symm.continuous
  have : PreconnectedSpace (bendIn (cylinder circle)).carrier := hcyl.toPreconnectedSpace
  have : Nonempty circle.reverse.carrier := hcirc.toNonempty
  exact not_isComponentwise_sum_of_preconnectedSpace _

/-- There is no object whose 1-manifold is two circles and whose bounding surface is the
annulus. -/
theorem not_exists_obj_annulus :
    ¬ ∃ A : CSig.Obj, (⟨A.manifold, A.bounding⟩ : Σ Y, BordismB (empty 1) Y) =
      ⟨circle.sum circle.reverse, bendIn (cylinder circle)⟩ := by
  rintro ⟨⟨Y, F, hF⟩, h⟩
  obtain ⟨rfl, h'⟩ := Sigma.mk.inj_iff.1 h
  obtain rfl := eq_of_heq h'
  exact not_isComponentwise_bendIn_cylinder_circle hF

/-- The bounding surface of an object with the empty 1-manifold is empty. -/
theorem isEmpty_bounding_of_isEmpty (A : CSig.Obj) [IsEmpty A.manifold.carrier] :
    IsEmpty A.bounding.carrier :=
  isEmpty_of_isComponentwise A.componentwise

/-- The bounding surface of an object with a connected 1-manifold is connected. -/
theorem connectedSpace_bounding (A : CSig.Obj) [ConnectedSpace A.manifold.carrier] :
    ConnectedSpace A.bounding.carrier :=
  connectedSpace_of_isComponentwise A.bounding.outEnd.continuous A.componentwise

/-- The bounding surface of an object has exactly one connected component for each connected
component of its 1-manifold. -/
theorem bijective_connectedComponentsMap_outEnd (A : CSig.Obj) :
    ∃ hc : Continuous fun y : A.manifold.carrier =>
        A.bounding.outCollar (Manifold.halfLineMk 0, y),
      Bijective hc.connectedComponentsMap :=
  ⟨A.bounding.outEnd.continuous,
    (isComponentwise_iff_bijective_connectedComponentsMap _).1 A.componentwise⟩

end Obj

/-! ### Closed-up surfaces -/

section ClosedUpSurface

open ClosedOrientedManifold (empty)

variable {Y₀ Y₁ : ClosedOrientedManifold 1} {F₀ : BordismB (empty 1) Y₀} {S : BordismB Y₀ Y₁}
  {F₁ : BordismB (empty 1) Y₁} {C : BordismB (empty 1) (empty 1)} {iIn : F₀.carrier → C.carrier}
  {iS : S.carrier → C.carrier} {iOut : F₁.reverse.carrier → C.carrier}

/-- Every surface between two 1-manifolds with bounding surfaces has a closed-up surface: the
surface glued to the bounding surface of its source and then to the reversed bounding surface of
its target. -/
theorem isClosedUpSurface_glue (F₀ : BordismB (empty 1) Y₀) (S : BordismB Y₀ Y₁)
    (F₁ : BordismB (empty 1) Y₁) :
    CSig.IsClosedUpSurface F₀ S F₁ (glue (glue F₀ S) F₁.reverse)
      (glueInl (glue F₀ S) F₁.reverse ∘ glueInl F₀ S)
      (glueInl (glue F₀ S) F₁.reverse ∘ glueInr F₀ S) (glueInr (glue F₀ S) F₁.reverse) :=
  ⟨glue F₀ S, _, _, _, isGluing_glue F₀ S, isGluing_glue (glue F₀ S) F₁.reverse, rfl, rfl⟩

/-- The three pieces cover the closed-up surface. -/
theorem range_union_of_isClosedUpSurface (h : CSig.IsClosedUpSurface F₀ S F₁ C iIn iS iOut) :
    range iIn ∪ range iS ∪ range iOut = univ := by
  obtain ⟨G, a₁, a₂, c, h₁, h₂, rfl, rfl⟩ := h
  rw [range_comp, range_comp, ← image_union, h₁.range_union, image_univ]
  exact h₂.range_union

/-- The three inclusions into the closed-up surface are injective. -/
theorem injective_of_isClosedUpSurface (h : CSig.IsClosedUpSurface F₀ S F₁ C iIn iS iOut) :
    Injective iIn ∧ Injective iS ∧ Injective iOut := by
  obtain ⟨G, a₁, a₂, c, h₁, h₂, rfl, rfl⟩ := h
  exact ⟨h₂.injective_left.comp h₁.injective_left, h₂.injective_left.comp h₁.injective_right,
    h₂.injective_right⟩

/-- The closed-up surface is determined up to equivalence: two closed-up surfaces of the same
surface with the same bounding surfaces are equivalent bordisms. -/
theorem equiv_of_isClosedUpSurface {C' : BordismB (empty 1) (empty 1)}
    {iIn' : F₀.carrier → C'.carrier} {iS' : S.carrier → C'.carrier}
    {iOut' : F₁.reverse.carrier → C'.carrier}
    (h : CSig.IsClosedUpSurface F₀ S F₁ C iIn iS iOut)
    (h' : CSig.IsClosedUpSurface F₀ S F₁ C' iIn' iS' iOut') : C.Equiv C' := by
  obtain ⟨G, a₁, a₂, c, h₁, h₂, -, -⟩ := h
  obtain ⟨G', a₁', a₂', c', h₁', h₂', -, -⟩ := h'
  exact h₂.equiv_of_equiv h₂' (h₁.equiv h₁') (Equiv.refl _)

/-- The closed-up surface is unique: two closed-up surfaces of the same surface with the same
bounding surfaces are related by exactly one diffeomorphism compatible with the three
inclusions, and it preserves orientation. -/
theorem existsUnique_diffeomorph_of_isClosedUpSurface {C' : BordismB (empty 1) (empty 1)}
    {iIn' : F₀.carrier → C'.carrier} {iS' : S.carrier → C'.carrier}
    {iOut' : F₁.reverse.carrier → C'.carrier}
    (h : CSig.IsClosedUpSurface F₀ S F₁ C iIn iS iOut)
    (h' : CSig.IsClosedUpSurface F₀ S F₁ C' iIn' iS' iOut') :
    ∃! φ : C.carrier ≃ₘ^∞⟮𝓡∂ (1 + 1), 𝓡∂ (1 + 1)⟯ C'.carrier,
      ⇑φ ∘ iIn = iIn' ∧ ⇑φ ∘ iS = iS' ∧ ⇑φ ∘ iOut = iOut' ∧
        C.orientation.Preserves C'.orientation φ := by
  have hcov := range_union_of_isClosedUpSurface h
  obtain ⟨G, a₁, a₂, c, h₁, h₂, rfl, rfl⟩ := h
  obtain ⟨G', a₁', a₂', c', h₁', h₂', rfl, rfl⟩ := h'
  -- the two gluings of `F₀` and `S` are compared by a diffeomorphism which respects the collars
  obtain ⟨ψ, hψ₁, hψ₂⟩ := h₁.exists_comparison h₁'
  have hG := h₂.of_equiv_source
    ((h₁.isLocalDiffeomorph_comparison h₁' hψ₁ hψ₂).diffeomorphOfBijective
      (h₁.bijective_comparison h₁' hψ₁ hψ₂))
    (h₁.preserves_comparison h₁' hψ₁ hψ₂)
    (by
      obtain ⟨ε, hε, hc⟩ := h₁.exists_inCollar
      obtain ⟨ε', hε', hc'⟩ := h₁'.exists_inCollar
      refine ⟨min ε ε', lt_min hε hε', fun p hp => ?_⟩
      change ψ (G.inCollar p) = G'.inCollar p
      rw [← hc p (lt_of_lt_of_le hp (min_le_left _ _)), hψ₁,
        hc' p (lt_of_lt_of_le hp (min_le_right _ _))])
    (by
      obtain ⟨ε, hε, hc⟩ := h₁.exists_outCollar
      obtain ⟨ε', hε', hc'⟩ := h₁'.exists_outCollar
      refine ⟨min ε ε', lt_min hε hε', fun p hp => ?_⟩
      change ψ (G.outCollar p) = G'.outCollar p
      rw [← hc p (lt_of_lt_of_le hp (min_le_left _ _)), hψ₂,
        hc' p (lt_of_lt_of_le hp (min_le_right _ _))])
    (Diffeomorph.refl _ _ _) (Manifold.Orientation.Preserves.id _) ⟨1, one_pos, fun _ _ => rfl⟩
    ⟨1, one_pos, fun _ _ => rfl⟩
  -- so `C` and `C'` are two gluings of the same pair of bordisms
  obtain ⟨Ψ, hΨ₁, hΨ₂⟩ := hG.exists_comparison h₂'
  have hc : ∀ w, Ψ (c w) = c' (ψ w) := fun w => by
    have h := hΨ₁ (ψ w)
    rwa [Function.comp_apply, show ((h₁.isLocalDiffeomorph_comparison h₁' hψ₁
      hψ₂).diffeomorphOfBijective (h₁.bijective_comparison h₁' hψ₁ hψ₂)).symm (ψ w) = w from
      Diffeomorph.symm_apply_apply _ w] at h
  have hIn : ∀ p, Ψ (c (a₁ p)) = c' (a₁' p) := fun p => by rw [hc, hψ₁]
  have hS : ∀ p, Ψ (c (a₂ p)) = c' (a₂' p) := fun p => by rw [hc, hψ₂]
  refine ⟨(hG.isLocalDiffeomorph_comparison h₂' hΨ₁ hΨ₂).diffeomorphOfBijective
    (hG.bijective_comparison h₂' hΨ₁ hΨ₂),
    ⟨funext hIn, funext hS, funext hΨ₂, hG.preserves_comparison h₂' hΨ₁ hΨ₂⟩,
    fun φ hφ => Diffeomorph.ext fun y => ?_⟩
  change φ y = Ψ y
  rcases (hcov ▸ mem_univ y : y ∈ range (c ∘ a₁) ∪ range (c ∘ a₂) ∪ range iOut) with
    (⟨p, rfl⟩ | ⟨p, rfl⟩) | ⟨p, rfl⟩
  · exact (congrFun hφ.1 p).trans (hIn p).symm
  · exact (congrFun hφ.2.1 p).trans (hS p).symm
  · exact (congrFun hφ.2.2.1 p).trans (hΨ₂ p).symm

/-- The closed-up surface of the cylinder over the circle, for the disc as the bounding surface
of both ends, is the sphere made of two discs: it is equivalent to the gluing of the disc and
the reversed disc along the circle. -/
theorem equiv_glue_disc_of_isClosedUpSurface {C : BordismB (empty 1) (empty 1)}
    {iIn : disc.carrier → C.carrier} {iS : (cylinder circle).carrier → C.carrier}
    {iOut : disc.reverse.carrier → C.carrier}
    (h : CSig.IsClosedUpSurface disc (cylinder circle) disc C iIn iS iOut) :
    C.Equiv (glue disc disc.reverse) := by
  obtain ⟨G, a₁, a₂, c, h₁, h₂, -, -⟩ := h
  exact h₂.equiv_of_equiv (isGluing_glue disc disc.reverse) h₁.equiv_of_cylinder_right
    (Equiv.refl _)

/-- A bordism glued along the empty manifold to a bordism without points is the bordism
itself. -/
theorem isGluing_of_isEmpty_left {m : ℕ} {P : ClosedOrientedManifold m}
    (W₁ : BordismB (empty m) (empty m)) [IsEmpty W₁.carrier] (W₂ : BordismB (empty m) P) :
    IsGluing W₁ W₂ W₂ (fun w => isEmptyElim w) id :=
  IsGluing.mk (continuous_of_const fun w => isEmptyElim w) continuous_id
    (fun w => isEmptyElim w) injective_id (by simp)
    (fun w => isEmptyElim w) (fun w => isEmptyElim w) (fun w => isEmptyElim w)
    (fun w _ => (Diffeomorph.refl _ _ _).isLocalDiffeomorph w)
    (fun w _ => W₂.orientation.preservesAt_id w) (fun y => isEmptyElim y)
    ⟨1, one_pos, fun p _ => isEmptyElim p.2⟩ ⟨1, one_pos, fun _ _ => rfl⟩

/-- A bordism glued along the empty manifold to a bordism without points is the bordism
itself. -/
theorem isGluing_of_isEmpty_right {m : ℕ} {M : ClosedOrientedManifold m}
    (W₁ : BordismB M (empty m)) (W₂ : BordismB (empty m) (empty m)) [IsEmpty W₂.carrier] :
    IsGluing W₁ W₂ W₁ id (fun w => isEmptyElim w) :=
  IsGluing.mk continuous_id (continuous_of_const fun w => isEmptyElim w) injective_id
    (fun w => isEmptyElim w) (by simp)
    (fun _ w => isEmptyElim w)
    (fun w _ => (Diffeomorph.refl _ _ _).isLocalDiffeomorph w)
    (fun w _ => W₁.orientation.preservesAt_id w) (fun w => isEmptyElim w)
    (fun w => isEmptyElim w) (fun y => isEmptyElim y)
    ⟨1, one_pos, fun _ _ => rfl⟩ ⟨1, one_pos, fun p _ => isEmptyElim p.2⟩

/-- Between empty 1-manifolds with empty bounding surfaces, the closed-up surface of a closed
surface is the surface itself. -/
theorem isClosedUpSurface_of_isEmpty (F₀ F₁ S : BordismB (empty 1) (empty 1))
    [IsEmpty F₀.carrier] [IsEmpty F₁.carrier] :
    CSig.IsClosedUpSurface F₀ S F₁ S (fun w => isEmptyElim w) id
      (fun w => isEmptyElim (α := F₁.carrier) w) :=
  ⟨S, _, _, _, isGluing_of_isEmpty_left F₀ S,
    @isGluing_of_isEmpty_right 1 _ S F₁.reverse ‹IsEmpty F₁.carrier›, rfl, rfl⟩

end ClosedUpSurface

/-! ### 1-morphisms -/

section Hom

open ClosedOrientedManifold (empty)

/-- A bordism with corners from the empty surface to a closed surface `T` is a bounding manifold
of `T`: the two forms of a null-bordism agree.  The bounding manifold has the same oriented
manifold, and its collar is the collar of the target. -/
theorem exists_bounding_of_twoBordism {m : ℕ} {T : BordismB (empty m) (empty m)}
    (W : TwoBordism (emptyBordism (empty m) (empty m)) T) :
    ∃ (B : Bounding (𝓡∂ (m + 1)) T.carrier T.orientation)
      (h : B.carrier ≃ₘ^∞⟮(𝓡∂ 1).prod (𝓡∂ (m + 1)), (𝓡∂ 1).prod (𝓡∂ (m + 1))⟯ W.carrier),
      B.orientation.Preserves W.orientation h ∧ ∀ p, h (B.collar p) = W.targetCollar p := by
  have h0 := isEmpty_cylinder_empty m
  refine ⟨{ carrier := W.carrier
            orientation := W.orientation
            collar := W.targetCollar
            isLocalDiffeomorph_collar := W.isLocalDiffeomorph_targetCollar
            injective_collar := W.injective_targetCollar
            reverses_collar := W.reverses_targetCollar
            boundary_eq := ?_ },
    Diffeomorph.refl _ _ _, fun x => W.orientation.preservesAt_id x, fun _ => rfl⟩
  rw [W.boundary_eq]
  have h1 : W.sourceCollar '' {p | p.1.1 0 = 0} = ∅ :=
    image_eq_empty.2 (eq_empty_of_forall_notMem fun p => isEmptyElim p.2)
  have h2 : W.inCollar '' {p | p.1.1 0 = 0} = ∅ :=
    image_eq_empty.2 (eq_empty_of_forall_notMem fun p => isEmptyElim p.2)
  have h3 : W.outCollar '' {p | p.1.1 0 = 0} = ∅ :=
    image_eq_empty.2 (eq_empty_of_forall_notMem fun p => isEmptyElim p.2)
  rw [h1, h2, h3, empty_union, union_empty, union_empty]

variable {A B : CSig.Obj} (f : CSig.Hom A B)

/-- The bounding 3-manifold of a 1-morphism is a bounding manifold of its closed-up surface. -/
theorem exists_bounding_of_hom :
    ∃ (W : Bounding (𝓡∂ (1 + 1)) f.closed.carrier f.closed.orientation)
      (h : W.carrier ≃ₘ^∞⟮(𝓡∂ 1).prod (𝓡∂ (1 + 1)), (𝓡∂ 1).prod (𝓡∂ (1 + 1))⟯
        f.bounding.carrier),
      W.orientation.Preserves f.bounding.orientation h ∧
        ∀ p, h (W.collar p) = f.bounding.targetCollar p :=
  exists_bounding_of_twoBordism f.bounding

/-- The closed-up surface of a 1-morphism is covered by the bounding surfaces of its two objects
and its surface, and it is equivalent to the surface glued to these bounding surfaces. -/
theorem closed_equiv_glue :
    range f.inclIn ∪ range f.inclBordism ∪ range f.inclOut = univ ∧
      f.closed.Equiv (glue (glue A.bounding f.bordism) B.bounding.reverse) :=
  ⟨range_union_of_isClosedUpSurface f.isClosedUp,
    equiv_of_isClosedUpSurface f.isClosedUp (isClosedUpSurface_glue _ _ _)⟩

/-- The bounding 3-manifold of a 1-morphism has exactly one connected component for each
connected component of the closed-up surface. -/
theorem bijective_connectedComponentsMap_targetCollar :
    ∃ hc : Continuous fun p : f.closed.carrier =>
        f.bounding.targetCollar (Manifold.halfLineMk 0, p),
      Bijective hc.connectedComponentsMap :=
  ⟨f.bounding.isLocalDiffeomorph_targetCollar.contMDiff.continuous.comp (by fun_prop),
    (isComponentwise_iff_bijective_connectedComponentsMap _).1 f.componentwise⟩

/-- A 1-morphism whose surface has a point has a bounding 3-manifold with a point. -/
theorem nonempty_bounding_of_nonempty [Nonempty f.bordism.carrier] :
    Nonempty f.bounding.carrier :=
  (‹Nonempty f.bordism.carrier›).map fun p =>
    f.bounding.targetCollar (Manifold.halfLineMk 0, f.inclBordism p)

/-- A 1-morphism whose closed-up surface has no points has a bounding 3-manifold without
points: a closed 3-manifold with points is a null-bordism of the empty surface, but not a
componentwise one. -/
theorem isEmpty_bounding_of_isEmpty_closed [IsEmpty f.closed.carrier] :
    IsEmpty f.bounding.carrier :=
  isEmpty_of_isComponentwise f.componentwise

/-- The bounding 3-manifold of a 1-morphism whose closed-up surface is connected is
connected. -/
theorem connectedSpace_bounding_of_connectedSpace_closed [ConnectedSpace f.closed.carrier] :
    ConnectedSpace f.bounding.carrier :=
  connectedSpace_of_isComponentwise
    (f.bounding.isLocalDiffeomorph_targetCollar.contMDiff.continuous.comp (by fun_prop))
    f.componentwise

/-- A connected 3-manifold is not the bounding 3-manifold of a 1-morphism whose closed-up surface
has two pieces with points: each piece has a bounding 3-manifold of its own. -/
theorem not_preconnectedSpace_bounding_of_sum {P P' : Type*} [TopologicalSpace P]
    [TopologicalSpace P'] [Nonempty P] [Nonempty P'] (e : P ⊕ P' ≃ₜ f.closed.carrier) :
    ¬ PreconnectedSpace f.bounding.carrier := by
  intro hc
  refine not_isComponentwise_sum_of_preconnectedSpace
    (fun p => f.bounding.targetCollar (Manifold.halfLineMk 0, e p)) ⟨fun w => ?_, fun x y _ => ?_⟩
  · obtain ⟨x, hx⟩ := f.componentwise.1 w
    refine ⟨e.symm x, ?_⟩
    change f.bounding.targetCollar (Manifold.halfLineMk 0, e (e.symm x)) ∈ _
    rw [e.apply_symm_apply]
    exact hx
  · have h1 : e y ∈ connectedComponent (e x) := f.componentwise.2 (e x) (e y) (by
      rw [PreconnectedSpace.connectedComponent_eq_univ]
      exact mem_univ _)
    have h2 := e.symm.continuous.image_connectedComponent_subset (e x) (mem_image_of_mem _ h1)
    simp only [Homeomorph.symm_apply_apply] at h2
    exact h2

/-- The object without points: the empty 1-manifold with the empty bounding surface. -/
abbrev emptyObj : CSig.Obj :=
  ⟨empty 1, emptyBordism (empty 1) (empty 1), isComponentwise_of_isEmpty _⟩

section Closed

variable (X : Type) [TopologicalSpace X] [T2Space X] [CompactSpace X]
  [ChartedSpace (EuclideanHalfSpace (1 + 1)) X] [IsManifold (𝓡∂ (1 + 1)) ∞ X]
  [BoundarylessManifold (𝓡∂ (1 + 1)) X] (o : Manifold.Orientation (𝓡∂ (1 + 1)) X)

/-- A closed oriented surface `X` with a componentwise bounding 3-manifold `V`, as a 1-morphism
from the object without points to itself: its closed-up surface is `X`. -/
def closedHom (V : TwoBordism (emptyBordism (empty 1) (empty 1)) (BordismB.ofClosed X o))
    (hV : IsComponentwise fun p : X => V.targetCollar (Manifold.halfLineMk 0, p)) :
    CSig.Hom emptyObj emptyObj where
  bordism := BordismB.ofClosed X o
  closed := BordismB.ofClosed X o
  inclIn := fun w => isEmptyElim (α := Empty) w
  inclBordism := id
  inclOut := fun w => isEmptyElim (α := Empty) w
  isClosedUp := ⟨BordismB.ofClosed X o, _, _, _,
    isGluing_ofClosed_right X o (emptyBordism (empty 1) (empty 1)),
    @isGluing_ofClosed_left 1 _ _ _ X _ _ _ _ _ _ o _ _ _
      (emptyBordism (empty 1) (empty 1)).reverse (inferInstanceAs (IsEmpty Empty)), rfl, rfl⟩
  bounding := V
  componentwise := hV

end Closed

/-- The torus `S¹ × S¹` with the solid torus `S¹ × D²` as its bounding 3-manifold: a 1-morphism
from the object without points to itself. -/
def torusHom : CSig.Hom emptyObj emptyObj :=
  closedHom Manifold.TorusOverHalfSpace Manifold.TorusOverHalfSpace.orientation
    SolidTorus.solidTorus (isComponentwise_of_connectedSpace _)

/-- The surface of the 1-morphism `torusHom` is the torus `S¹ × S¹`, which is its own closed-up
surface, and its bounding 3-manifold is the solid torus `S¹ × D²`. -/
theorem torusHom_spec :
    Nonempty (torusHom.bordism.carrier ≃ₜ Circle × Circle) ∧ torusHom.closed = torusHom.bordism ∧
      Nonempty (torusHom.bounding.carrier ≃ₜ Circle × Metric.closedBall (0 : ℂ) 1) := by
  obtain ⟨ι, h⟩ := disc_spec
  exact ⟨⟨Manifold.TorusOverHalfSpace.ofProd.toHomeomorph.symm⟩, rfl,
    ⟨(Manifold.OverHalfSpace.diffeomorph 1 Circle ∞).toHomeomorph.symm.prodCongr
      (h.1.isEmbedding.toHomeomorph.trans (Homeomorph.setCongr h.2.1))⟩⟩

/-- The object which is the circle with the disc as its bounding surface. -/
abbrev circleObj : CSig.Obj :=
  ⟨circle, disc, isComponentwise_disc_outEnd⟩

/-- A 1-morphism whose surface has boundary.  There is a 1-morphism from the object without
points to the circle with the disc whose surface is connected with non-empty boundary, so a
surface whose boundary is one circle: its closed-up surface, made of the surface and of the
disc, is the torus `S¹ × S¹`, covered by the two, and its bounding 3-manifold is the solid torus
`S¹ × D²`. -/
theorem exists_hom_emptyObj_circleObj :
    ∃ f : CSig.Hom emptyObj circleObj, ConnectedSpace f.bordism.carrier ∧
      ((𝓡∂ (1 + 1)).boundary f.bordism.carrier).Nonempty ∧
      Nonempty (f.closed.carrier ≃ₜ Circle × Circle) ∧
      range f.inclBordism ∪ range f.inclOut = univ ∧
      Nonempty (f.bounding.carrier ≃ₜ Circle × Metric.closedBall (0 : ℂ) 1) := by
  have : ConnectedSpace SolidTorus.torus.carrier := Manifold.TorusOverHalfSpace.connectedSpace
  obtain ⟨W, j₁, j₂, hW, -, h⟩ := exists_isGluing_cap SolidTorus.torus
  let f : CSig.Hom emptyObj circleObj :=
    { bordism := W
      closed := SolidTorus.torus
      inclIn := j₁ ∘ fun w => isEmptyElim w
      inclBordism := j₁
      inclOut := j₂
      isClosedUp := ⟨W, fun w => isEmptyElim w, id, j₁,
        isGluing_of_isEmpty_left (emptyBordism (empty 1) (empty 1)) W, h, rfl, rfl⟩
      bounding := SolidTorus.solidTorus
      componentwise := isComponentwise_of_connectedSpace _ }
  refine ⟨f, hW, ?_, torusHom_spec.1, h.range_union, torusHom_spec.2.2⟩
  have h0 : (Manifold.halfLineMk 0).1 0 = 0 := by
    have := Manifold.halfLineCoord_mk 0
    simpa [Manifold.halfLineCoord] using this
  change ((𝓡∂ (1 + 1)).boundary W.carrier).Nonempty
  rw [W.boundary_eq]
  exact ⟨_, Or.inr ⟨(Manifold.halfLineMk 0, (1 : Circle)), h0, rfl⟩⟩

/-- A 1-morphism between two objects with points, whose surface is a cylinder.  There is a
connected surface `W` whose boundary is one circle such that the cylinder over the circle is the
surface of a 1-morphism from the circle with `W` to the circle with the disc: its closed-up
surface, made of `W`, of the cylinder and of the disc, is the torus `S¹ × S¹`, covered by the
three, and its bounding 3-manifold is the solid torus `S¹ × D²`. -/
theorem exists_hom_cylinder_circle :
    ∃ (W : BordismB (empty 1) circle) (hW : IsComponentwise W.outEnd)
      (f : CSig.Hom ⟨circle, W, hW⟩ circleObj),
      ConnectedSpace W.carrier ∧ f.bordism = cylinder circle ∧
      Nonempty (f.closed.carrier ≃ₜ Circle × Circle) ∧
      range f.inclIn ∪ range f.inclBordism ∪ range f.inclOut = univ ∧
      Nonempty (f.bounding.carrier ≃ₜ Circle × Metric.closedBall (0 : ℂ) 1) := by
  have : ConnectedSpace SolidTorus.torus.carrier := Manifold.TorusOverHalfSpace.connectedSpace
  obtain ⟨W, j₁, j₂, hW, -, h⟩ := exists_isGluing_cap SolidTorus.torus
  obtain ⟨a₁, a₂, ha⟩ := exists_isGluing_self_cylinder W
  have hc : IsComponentwise W.outEnd :=
    have := connectedSpace_circle
    isComponentwise_of_connectedSpace _
  let f : CSig.Hom ⟨circle, W, hc⟩ circleObj :=
    { bordism := cylinder circle
      closed := SolidTorus.torus
      inclIn := j₁ ∘ a₁
      inclBordism := j₁ ∘ a₂
      inclOut := j₂
      isClosedUp := ⟨W, a₁, a₂, j₁, ha, h, rfl, rfl⟩
      bounding := SolidTorus.solidTorus
      componentwise := isComponentwise_of_connectedSpace _ }
  exact ⟨W, hc, f, hW, rfl, torusHom_spec.1, range_union_of_isClosedUpSurface f.isClosedUp,
    torusHom_spec.2.2⟩

/-- The 1-morphism without points from the object without points to itself: the empty surface
with the empty bounding 3-manifold. -/
def emptyHom : CSig.Hom emptyObj emptyObj :=
  letI : ChartedSpace (EuclideanHalfSpace (1 + 1)) Empty := ChartedSpace.empty _ _
  letI : ChartedSpace (ModelProd (EuclideanHalfSpace 1) (EuclideanHalfSpace (1 + 1))) Empty :=
    ChartedSpace.empty _ _
  haveI : BoundarylessManifold (𝓡∂ (1 + 1)) Empty := ⟨fun x => isEmptyElim x⟩
  haveI : BoundarylessManifold ((𝓡∂ 1).prod (𝓡∂ (1 + 1))) Empty := ⟨fun x => isEmptyElim x⟩
  haveI : IsEmpty (BordismB.ofClosed (m := 1) Empty Manifold.Orientation.ofIsEmpty :
      BordismB (empty 1) (empty 1)).carrier := inferInstanceAs (IsEmpty Empty)
  closedHom Empty Manifold.Orientation.ofIsEmpty
    (TwoBordism.ofClosed _ _ Empty Manifold.Orientation.ofIsEmpty)
    (isComponentwise_of_isEmpty (W := Empty) _)

instance : IsEmpty emptyHom.bordism.carrier := inferInstanceAs (IsEmpty Empty)

instance : IsEmpty emptyHom.closed.carrier := inferInstanceAs (IsEmpty Empty)

instance : IsEmpty emptyHom.bounding.carrier := inferInstanceAs (IsEmpty Empty)

end Hom

/-! ### 2-morphisms -/

section TwoHom

variable {A B : CSig.Obj} {f g : CSig.Hom A B}

/-- The five pieces cover the closed-up 3-manifold. -/
theorem range_union_of_isClosedUpBordism {X : TwoBordism f.bordism g.bordism}
    {C : TwoBordism
      (emptyBordism (ClosedOrientedManifold.empty 1) (ClosedOrientedManifold.empty 1))
      (emptyBordism (ClosedOrientedManifold.empty 1) (ClosedOrientedManifold.empty 1))}
    {iS : f.bounding.carrier → C.carrier}
    {iIn : (TwoBordism.cylinder A.bounding).carrier → C.carrier} {iX : X.carrier → C.carrier}
    {iOut : (TwoBordism.cylinder B.bounding.reverse).carrier → C.carrier}
    {iT : g.bounding.carrier → C.carrier} (h : CSig.IsClosedUpBordism X C iS iIn iX iOut iT) :
    range iS ∪ range iIn ∪ range iX ∪ range iOut ∪ range iT = univ := by
  obtain ⟨G, G', P, Q, R, a₁, a₂, b₁, b₂, c, d, j₁, j₂, k₁, k₂, l₁, l₂, n, hP, hQ, -, hR, hC,
    rfl, rfl, rfl, rfl⟩ := h
  have hj : range j₁ ∪ range j₂ = univ := hP.2.2.1.2.2.1.1
  have hk : range k₁ ∪ range k₂ = univ := hQ.2.2.1.2.2.1.1
  have hl : range l₁ ∪ range l₂ = univ := hR.1.2.2.1.1
  have hn : range n ∪ range iT = univ := hC.2.2.1.1
  refine eq_univ_of_forall fun x => ?_
  rcases (hn ▸ mem_univ x : x ∈ range n ∪ range iT) with ⟨r, rfl⟩ | hx
  · rcases (hl ▸ mem_univ r : r ∈ range l₁ ∪ range l₂) with ⟨s, rfl⟩ | ⟨q, rfl⟩
    · exact Or.inl (Or.inl (Or.inl (Or.inl ⟨s, rfl⟩)))
    · rcases (hk ▸ mem_univ q : q ∈ range k₁ ∪ range k₂) with ⟨p, rfl⟩ | ⟨s, rfl⟩
      · rcases (hj ▸ mem_univ p : p ∈ range j₁ ∪ range j₂) with ⟨s, rfl⟩ | ⟨s, rfl⟩
        · exact Or.inl (Or.inl (Or.inl (Or.inr ⟨s, rfl⟩)))
        · exact Or.inl (Or.inl (Or.inr ⟨s, rfl⟩))
      · exact Or.inl (Or.inr ⟨s, rfl⟩)
  · exact Or.inr hx

/-- The five inclusions of the pieces of a closed-up 3-manifold are injective. -/
theorem injective_of_isClosedUpBordism {X : TwoBordism f.bordism g.bordism}
    {C : TwoBordism
      (emptyBordism (ClosedOrientedManifold.empty 1) (ClosedOrientedManifold.empty 1))
      (emptyBordism (ClosedOrientedManifold.empty 1) (ClosedOrientedManifold.empty 1))}
    {iS : f.bounding.carrier → C.carrier}
    {iIn : (TwoBordism.cylinder A.bounding).carrier → C.carrier} {iX : X.carrier → C.carrier}
    {iOut : (TwoBordism.cylinder B.bounding.reverse).carrier → C.carrier}
    {iT : g.bounding.carrier → C.carrier} (h : CSig.IsClosedUpBordism X C iS iIn iX iOut iT) :
    Injective iS ∧ Injective iIn ∧ Injective iX ∧ Injective iOut ∧ Injective iT := by
  obtain ⟨G, G', P, Q, R, a₁, a₂, b₁, b₂, c, d, j₁, j₂, k₁, k₂, l₁, l₂, n, hP, hQ, -, hR, hC,
    rfl, rfl, rfl, rfl⟩ := h
  have hj := hP.2.2.1.2.1
  have hk := hQ.2.2.1.2.1
  have hl := hR.1.2.1
  have hn := hC.2.1
  exact ⟨hn.1.comp hl.1, hn.1.comp (hl.2.comp (hk.1.comp hj.1)),
    hn.1.comp (hl.2.comp (hk.1.comp hj.2)), hn.1.comp (hl.2.comp hk.2), hn.2⟩

/-- In a closed-up 3-manifold, the bordism `X` is glued to the bounding 3-manifolds of its two
surfaces along these surfaces: a point of the source face of `X` is the point of the boundary
of the bounding 3-manifold of `f` over the same point of the surface of `f`, and a point of the
target face of `X` is the point of the boundary of the bounding 3-manifold of `g` over the same
point of the surface of `g`. -/
theorem incl_face_of_isClosedUpBordism {X : TwoBordism f.bordism g.bordism}
    {C : TwoBordism
      (emptyBordism (ClosedOrientedManifold.empty 1) (ClosedOrientedManifold.empty 1))
      (emptyBordism (ClosedOrientedManifold.empty 1) (ClosedOrientedManifold.empty 1))}
    {iS : f.bounding.carrier → C.carrier}
    {iIn : (TwoBordism.cylinder A.bounding).carrier → C.carrier} {iX : X.carrier → C.carrier}
    {iOut : (TwoBordism.cylinder B.bounding.reverse).carrier → C.carrier}
    {iT : g.bounding.carrier → C.carrier} (h : CSig.IsClosedUpBordism X C iS iIn iX iOut iT) :
    (∀ p : f.bordism.carrier, iX (X.sourceCollar (Manifold.halfLineMk 0, p)) =
        iS (f.bounding.targetCollar (Manifold.halfLineMk 0, f.inclBordism p))) ∧
      ∀ p : g.bordism.carrier, iX (X.targetCollar (Manifold.halfLineMk 0, p)) =
        iT (g.bounding.targetCollar (Manifold.halfLineMk 0, g.inclBordism p)) := by
  obtain ⟨G, G', P, Q, R, a₁, a₂, b₁, b₂, c, d, j₁, j₂, k₁, k₂, l₁, l₂, n, hP, hQ,
    ⟨-, hc, -, hd⟩, hR, hC, rfl, rfl, rfl, rfl⟩ := h
  have h0 : (Manifold.halfLineMk 0).1 0 = 0 := by
    have := Manifold.halfLineCoord_mk 0
    simpa [Manifold.halfLineCoord] using this
  obtain ⟨ε₁, hε₁, hPs⟩ := hP.2.2.2.2.2.1
  obtain ⟨ε₂, hε₂, hPt⟩ := hP.2.2.2.2.2.2
  obtain ⟨ε₃, hε₃, hQs⟩ := hQ.2.2.2.2.2.1
  obtain ⟨ε₄, hε₄, hQt⟩ := hQ.2.2.2.2.2.2
  obtain ⟨ε₅, hε₅, hRt⟩ := hR.2.2.1
  constructor
  · intro p
    change n (l₂ (k₁ (j₂ (X.sourceCollar (Manifold.halfLineMk 0, p))))) = n (l₁ _)
    rw [(hPs _ (h0.trans_lt hε₁)).2 p, (hQs _ (h0.trans_lt hε₃)).1 (a₂ p), ← congrFun hc p]
    exact congrArg n ((hR.1.2.2.1.2 _ _).2 ⟨_, rfl, rfl⟩).symm
  · intro p
    change n (l₂ (k₁ (j₂ (X.targetCollar (Manifold.halfLineMk 0, p))))) = _
    rw [(hPt _ (h0.trans_lt hε₂)).2 p, (hQt _ (h0.trans_lt hε₄)).1 (b₂ p),
      hRt _ (h0.trans_lt hε₅), ← congrFun hd p]
    exact (hC.2.2.1.2 _ _).2 ⟨_, rfl, rfl⟩

/-- In a closed-up 3-manifold, the bounding 3-manifolds of the two surfaces are glued to each
other along the bounding surface of `A`, through the cylinder over it: a point of the bottom of
the cylinder is the point of the boundary of the bounding 3-manifold of `f` over the same point
of the bounding surface, and a point of the top of the cylinder is the point of the boundary of
the bounding 3-manifold of `g` over it. -/
theorem inclIn_face_of_isClosedUpBordism {X : TwoBordism f.bordism g.bordism}
    {C : TwoBordism
      (emptyBordism (ClosedOrientedManifold.empty 1) (ClosedOrientedManifold.empty 1))
      (emptyBordism (ClosedOrientedManifold.empty 1) (ClosedOrientedManifold.empty 1))}
    {iS : f.bounding.carrier → C.carrier}
    {iIn : (TwoBordism.cylinder A.bounding).carrier → C.carrier} {iX : X.carrier → C.carrier}
    {iOut : (TwoBordism.cylinder B.bounding.reverse).carrier → C.carrier}
    {iT : g.bounding.carrier → C.carrier} (h : CSig.IsClosedUpBordism X C iS iIn iX iOut iT) :
    (∀ p : A.bounding.carrier,
        iIn ((TwoBordism.cylinder A.bounding).sourceCollar (Manifold.halfLineMk 0, p)) =
          iS (f.bounding.targetCollar (Manifold.halfLineMk 0, f.inclIn p))) ∧
      ∀ p : A.bounding.carrier,
        iIn ((TwoBordism.cylinder A.bounding).targetCollar (Manifold.halfLineMk 0, p)) =
          iT (g.bounding.targetCollar (Manifold.halfLineMk 0, g.inclIn p)) := by
  obtain ⟨G, G', P, Q, R, a₁, a₂, b₁, b₂, c, d, j₁, j₂, k₁, k₂, l₁, l₂, n, hP, hQ,
    ⟨hc, -, hd, -⟩, hR, hC, rfl, rfl, rfl, rfl⟩ := h
  have h0 : (Manifold.halfLineMk 0).1 0 = 0 := by
    have := Manifold.halfLineCoord_mk 0
    simpa [Manifold.halfLineCoord] using this
  obtain ⟨ε₁, hε₁, hPs⟩ := hP.2.2.2.2.2.1
  obtain ⟨ε₂, hε₂, hPt⟩ := hP.2.2.2.2.2.2
  obtain ⟨ε₃, hε₃, hQs⟩ := hQ.2.2.2.2.2.1
  obtain ⟨ε₄, hε₄, hQt⟩ := hQ.2.2.2.2.2.2
  obtain ⟨ε₅, hε₅, hRt⟩ := hR.2.2.1
  constructor
  · intro p
    change n (l₂ (k₁ (j₁ ((TwoBordism.cylinder A.bounding).sourceCollar
      (Manifold.halfLineMk 0, p))))) = n (l₁ _)
    rw [(hPs _ (h0.trans_lt hε₁)).1 p, (hQs _ (h0.trans_lt hε₃)).1 (a₁ p), ← congrFun hc p]
    exact congrArg n ((hR.1.2.2.1.2 _ _).2 ⟨_, rfl, rfl⟩).symm
  · intro p
    change n (l₂ (k₁ (j₁ ((TwoBordism.cylinder A.bounding).targetCollar
      (Manifold.halfLineMk 0, p))))) = _
    rw [(hPt _ (h0.trans_lt hε₂)).1 p, (hQt _ (h0.trans_lt hε₄)).1 (b₁ p),
      hRt _ (h0.trans_lt hε₅), ← congrFun hd p]
    exact (hC.2.2.1.2 _ _).2 ⟨_, rfl, rfl⟩

/-- In a closed-up 3-manifold, the bounding 3-manifolds of the two surfaces are glued to each
other along the bounding surface of `B`, through the cylinder over it: a point of the bottom of
the cylinder is the point of the boundary of the bounding 3-manifold of `f` over the same point
of the bounding surface, and a point of the top of the cylinder is the point of the boundary of
the bounding 3-manifold of `g` over it. -/
theorem inclOut_face_of_isClosedUpBordism {X : TwoBordism f.bordism g.bordism}
    {C : TwoBordism
      (emptyBordism (ClosedOrientedManifold.empty 1) (ClosedOrientedManifold.empty 1))
      (emptyBordism (ClosedOrientedManifold.empty 1) (ClosedOrientedManifold.empty 1))}
    {iS : f.bounding.carrier → C.carrier}
    {iIn : (TwoBordism.cylinder A.bounding).carrier → C.carrier} {iX : X.carrier → C.carrier}
    {iOut : (TwoBordism.cylinder B.bounding.reverse).carrier → C.carrier}
    {iT : g.bounding.carrier → C.carrier} (h : CSig.IsClosedUpBordism X C iS iIn iX iOut iT) :
    (∀ p : B.bounding.reverse.carrier,
        iOut ((TwoBordism.cylinder B.bounding.reverse).sourceCollar (Manifold.halfLineMk 0, p)) =
          iS (f.bounding.targetCollar (Manifold.halfLineMk 0, f.inclOut p))) ∧
      ∀ p : B.bounding.reverse.carrier,
        iOut ((TwoBordism.cylinder B.bounding.reverse).targetCollar (Manifold.halfLineMk 0, p)) =
          iT (g.bounding.targetCollar (Manifold.halfLineMk 0, g.inclOut p)) := by
  obtain ⟨G, G', P, Q, R, a₁, a₂, b₁, b₂, c, d, j₁, j₂, k₁, k₂, l₁, l₂, n, hP, hQ, -, hR, hC,
    rfl, rfl, rfl, rfl⟩ := h
  have h0 : (Manifold.halfLineMk 0).1 0 = 0 := by
    have := Manifold.halfLineCoord_mk 0
    simpa [Manifold.halfLineCoord] using this
  obtain ⟨ε₃, hε₃, hQs⟩ := hQ.2.2.2.2.2.1
  obtain ⟨ε₄, hε₄, hQt⟩ := hQ.2.2.2.2.2.2
  obtain ⟨ε₅, hε₅, hRt⟩ := hR.2.2.1
  constructor
  · intro p
    change n (l₂ (k₂ ((TwoBordism.cylinder B.bounding.reverse).sourceCollar
      (Manifold.halfLineMk 0, p)))) = n (l₁ _)
    rw [(hQs _ (h0.trans_lt hε₃)).2 p]
    exact congrArg n ((hR.1.2.2.1.2 _ _).2 ⟨_, rfl, rfl⟩).symm
  · intro p
    change n (l₂ (k₂ ((TwoBordism.cylinder B.bounding.reverse).targetCollar
      (Manifold.halfLineMk 0, p)))) = _
    rw [(hQt _ (h0.trans_lt hε₄)).2 p, hRt _ (h0.trans_lt hε₅)]
    exact (hC.2.2.1.2 _ _).2 ⟨_, rfl, rfl⟩

/-- If the four bounding manifolds of the lower cells have no points, the closed-up 3-manifold
of a bordism `X` is `X` itself: the inclusion of `X` is a bijective local diffeomorphism which
preserves orientation. -/
theorem bijective_of_isClosedUpBordism_of_isEmpty {X : TwoBordism f.bordism g.bordism}
    {C : TwoBordism
      (emptyBordism (ClosedOrientedManifold.empty 1) (ClosedOrientedManifold.empty 1))
      (emptyBordism (ClosedOrientedManifold.empty 1) (ClosedOrientedManifold.empty 1))}
    {iS : f.bounding.carrier → C.carrier}
    {iIn : (TwoBordism.cylinder A.bounding).carrier → C.carrier} {iX : X.carrier → C.carrier}
    {iOut : (TwoBordism.cylinder B.bounding.reverse).carrier → C.carrier}
    {iT : g.bounding.carrier → C.carrier} (h : CSig.IsClosedUpBordism X C iS iIn iX iOut iT)
    [IsEmpty A.bounding.carrier] [IsEmpty B.bounding.carrier] [IsEmpty f.bounding.carrier]
    [IsEmpty g.bounding.carrier] :
    Bijective iX ∧ ∀ p,
      IsLocalDiffeomorphAt ((𝓡∂ 1).prod (𝓡∂ (1 + 1))) ((𝓡∂ 1).prod (𝓡∂ (1 + 1))) ∞ iX p ∧
        X.orientation.PreservesAt C.orientation iX p := by
  have hcov := range_union_of_isClosedUpBordism h
  have hinj := (injective_of_isClosedUpBordism h).2.2.1
  have hA : IsEmpty (TwoBordism.cylinder A.bounding).carrier :=
    inferInstanceAs (IsEmpty (Icc (0 : ℝ) 1 × A.bounding.carrier))
  have hB : IsEmpty (TwoBordism.cylinder B.bounding.reverse).carrier :=
    inferInstanceAs (IsEmpty (Icc (0 : ℝ) 1 × B.bounding.carrier))
  have hA' : IsEmpty A.manifold.carrier :=
    ⟨fun x => isEmptyElim (A.bounding.outCollar (Manifold.halfLineMk 0, x))⟩
  have hB' : IsEmpty B.manifold.carrier :=
    ⟨fun x => isEmptyElim (B.bounding.outCollar (Manifold.halfLineMk 0, x))⟩
  have hf : IsEmpty f.closed.carrier :=
    ⟨fun x => isEmptyElim (f.bounding.targetCollar (Manifold.halfLineMk 0, x))⟩
  have hg : IsEmpty g.closed.carrier :=
    ⟨fun x => isEmptyElim (g.bounding.targetCollar (Manifold.halfLineMk 0, x))⟩
  have hcA := isEmpty_cylinder_carrier A.manifold
  have hcB := isEmpty_cylinder_carrier B.manifold
  refine ⟨⟨hinj, fun y => ?_⟩, fun p => ?_⟩
  · rcases (hcov ▸ mem_univ y : y ∈ range iS ∪ range iIn ∪ range iX ∪ range iOut ∪ range iT)
      with (((⟨q, -⟩ | ⟨q, -⟩) | hy) | ⟨q, -⟩) | ⟨q, -⟩
    · exact isEmptyElim q
    · exact isEmptyElim q
    · exact hy
    · exact isEmptyElim q
    · exact isEmptyElim q
  · obtain ⟨G, G', P, Q, R, a₁, a₂, b₁, b₂, c, d, j₁, j₂, k₁, k₂, l₁, l₂, n, hP, hQ, -, hR, hC,
      rfl, rfl, rfl, rfl⟩ := h
    have h1 := hP.2.2.1.2.2.2.2.1 p (by rintro ⟨q, -, -⟩; exact isEmptyElim q.2)
    have h2 := hQ.2.2.1.2.2.2.1 (j₂ p) (by rintro ⟨q, -, -⟩; exact isEmptyElim q.2)
    have h3 := hR.1.2.2.2.2.1 (k₁ (j₂ p)) (by rintro ⟨q, -, -⟩; exact isEmptyElim q.2)
    have h4 := hC.2.2.2.1 (l₂ (k₁ (j₂ p))) (by rintro ⟨q, -, -⟩; exact isEmptyElim q.2)
    have h12 : IsLocalDiffeomorphAt ((𝓡∂ 1).prod (𝓡∂ (1 + 1))) ((𝓡∂ 1).prod (𝓡∂ (1 + 1))) ∞
        (k₁ ∘ j₂) p ∧ X.orientation.PreservesAt Q.orientation (k₁ ∘ j₂) p :=
      ⟨h1.1.comp _ _ h2.1, h2.2.comp h1.2 (h2.1.mdifferentiableAt (by simp))
        (h1.1.mdifferentiableAt (by simp))⟩
    have h123 : IsLocalDiffeomorphAt ((𝓡∂ 1).prod (𝓡∂ (1 + 1))) ((𝓡∂ 1).prod (𝓡∂ (1 + 1))) ∞
        (l₂ ∘ k₁ ∘ j₂) p ∧ X.orientation.PreservesAt R.orientation (l₂ ∘ k₁ ∘ j₂) p :=
      ⟨h12.1.comp _ _ h3.1, Manifold.Orientation.PreservesAt.comp (f := k₁ ∘ j₂) (x := p) h3.2
        h12.2 (h3.1.mdifferentiableAt (by simp)) (h12.1.mdifferentiableAt (by simp))⟩
    exact ⟨h123.1.comp _ _ h4.1, Manifold.Orientation.PreservesAt.comp (f := l₂ ∘ k₁ ∘ j₂)
      (x := p) h4.2 h123.2 (h4.1.mdifferentiableAt (by simp))
      (h123.1.mdifferentiableAt (by simp))⟩

/-- In a closed-up 3-manifold, the bounding 3-manifold of the target carries the opposite
orientation: off its boundary, its inclusion is a local diffeomorphism which preserves
orientation for the opposite of the orientation of the bounding 3-manifold. -/
theorem reverses_inclTarget (x : CSig.TwoHom f g) (b : g.bounding.carrier)
    (hb : b ∉ g.bounding.targetCollar '' {p | p.1.1 0 = 0}) :
    IsLocalDiffeomorphAt ((𝓡∂ 1).prod (𝓡∂ (1 + 1))) ((𝓡∂ 1).prod (𝓡∂ (1 + 1))) ∞ x.inclTarget b ∧
      (-g.bounding.orientation).PreservesAt x.closed.orientation x.inclTarget b := by
  obtain ⟨G, G', P, Q, R, a₁, a₂, b₁, b₂, c, d, j₁, j₂, k₁, k₂, l₁, l₂, n, hP, hQ, -, hR, hC,
    -, -, -, -⟩ := x.isClosedUp
  exact hC.2.2.2.2.1 b hb

/-- The bounding 4-manifold of a representative of a 2-morphism has exactly one connected
component for each connected component of the closed-up 3-manifold, which is compact and has no
boundary. -/
theorem bijective_connectedComponentsMap_collar (x : CSig.TwoHom f g) :
    ∃ hc : Continuous fun p : x.closed.carrier => x.bounding.collar (Manifold.halfLineMk 0, p),
      Bijective hc.connectedComponentsMap :=
  ⟨x.bounding.isLocalDiffeomorph_collar.contMDiff.continuous.comp (by fun_prop),
    (isComponentwise_iff_bijective_connectedComponentsMap _).1 x.componentwise⟩

/-- Equivalent representatives have equivalent 3-dimensional bordisms, so a 2-morphism has a
class of bordisms under it. -/
theorem exists_twoClass_lift :
    ∃ F : CSig.TwoClass f g → TwoBordism.Class f.bordism g.bordism,
      ∀ x : CSig.TwoHom f g, F (CSig.TwoClass.mk x) = TwoBordism.Class.mk x.bordism :=
  ⟨Quot.lift (fun x : CSig.TwoHom f g => TwoBordism.Class.mk x.bordism)
    (fun _ _ ⟨ψ, _, ⟨hψ, ε, hε, hc⟩, _, _⟩ =>
      TwoBordism.Class.mk_eq_mk_iff.2 ⟨ψ, hψ, ε, hε, hc⟩), fun _ => rfl⟩

/-- Representatives with inequivalent bordisms are different 2-morphisms. -/
theorem mk_ne_mk_of_not_equiv {x y : CSig.TwoHom f g} (h : ¬ x.bordism.Equiv y.bordism) :
    CSig.TwoClass.mk x ≠ CSig.TwoClass.mk y := by
  obtain ⟨F, hF⟩ := exists_twoClass_lift (f := f) (g := g)
  intro hxy
  have := congrArg F hxy
  rw [hF, hF] at this
  exact h (TwoBordism.Class.mk_eq_mk_iff.1 this)

/-- Equivalent representatives have the same class, and every 2-morphism has a
representative. -/
theorem mk_eq_mk_of_equiv {x y : CSig.TwoHom f g} (h : x.Equiv y) :
    CSig.TwoClass.mk x = CSig.TwoClass.mk y ∧
      Surjective (CSig.TwoClass.mk : CSig.TwoHom f g → CSig.TwoClass f g) :=
  ⟨Quot.sound h, Quot.mk_surjective⟩

/-- Equivalent representatives have bounding 4-manifolds which are cobordant along a
diffeomorphism of their closed-up 3-manifolds which preserves orientation. -/
theorem exists_isCobordant_of_equiv {x y : CSig.TwoHom f g} (h : x.Equiv y) :
    ∃ φ : x.closed.carrier ≃ₘ^∞⟮(𝓡∂ 1).prod (𝓡∂ (1 + 1)), (𝓡∂ 1).prod (𝓡∂ (1 + 1))⟯
        y.closed.carrier,
      x.closed.orientation.Preserves y.closed.orientation φ ∧
        x.bounding.IsCobordant y.bounding φ := by
  obtain ⟨ψ, φ, -, ⟨hφ, -⟩, hc⟩ := h
  exact ⟨φ, hφ, hc⟩

/-- The signature of the bounding 4-manifold is its weight over the whole closed-up 3-manifold. -/
theorem isSignature_iff_eq_weight (x : CSig.TwoHom f g) {s : ℤ} :
    Manifold.IsSignature 1 x.bounding.orientation s ↔ s = x.weight ⊤ := by
  have hp := x.bounding.orientation.preserves_diffeomorphOpensTop
  have h : ∀ {s : ℤ}, Manifold.IsSignature 1 (x.bounding.orientation.restrictOpens ⊤) s →
      s = x.weight ⊤ := fun hs => (x.weight_eq (U := ⊤) isClosed_univ (fun _ => Iff.rfl) hs).symm
  obtain ⟨t, ht⟩ := x.bounding.exists_isSignature_restrictOpens CSig.finrank_closedModel ⊤
    isClosed_univ
  refine ⟨fun hs => h (hs.map_diffeomorph _ hp rfl), ?_⟩
  rintro rfl
  exact h ht ▸ ht.map_diffeomorph _ hp.diffeomorph_symm rfl

/-- The signature of the bounding 4-manifold depends only on the 2-morphism. -/
theorem exists_twoClass_signature :
    ∃ σ : CSig.TwoClass f g → ℤ, ∀ (x : CSig.TwoHom f g) (s : ℤ),
      Manifold.IsSignature 1 x.bounding.orientation s ↔ s = σ (CSig.TwoClass.mk x) :=
  ⟨Quot.lift (fun x : CSig.TwoHom f g => x.weight ⊤) fun x _ ⟨_, φ, _, _, h⟩ =>
    x.weight_eq_of_isCobordant φ.toHomeomorph h ⊤, fun x _ => isSignature_iff_eq_weight x⟩

open TopologicalSpace in
/-- Equivalent representatives have the same signature over each open and closed part of their
closed-up 3-manifolds. -/
theorem exists_weight_eq_of_equiv {x y : CSig.TwoHom f g} (h : x.Equiv y) :
    ∃ φ : x.closed.carrier ≃ₜ y.closed.carrier, ∀ D : Clopens y.closed.carrier,
      x.weight ⟨φ ⁻¹' D, D.isClopen.preimage φ.continuous⟩ = y.weight D := by
  obtain ⟨φ, -, hc⟩ := exists_isCobordant_of_equiv h
  exact ⟨φ.toHomeomorph, x.weight_eq_of_isCobordant φ.toHomeomorph hc⟩

open TopologicalSpace in
open scoped Classical in
/-- The signatures are compared component by component, not in total: if the closed-up 3-manifold
of `x` has two components, then another bounding 4-manifold of the same signature makes it a
different 2-morphism. -/
theorem exists_mk_ne_mk_of_signature_eq (x : CSig.TwoHom f g) {p q : x.closed.carrier}
    (hpq : q ∉ connectedComponent p) :
    ∃ y : CSig.TwoHom f g, y.bordism = x.bordism ∧ y.closed = x.closed ∧
      (∀ s, Manifold.IsSignature 1 y.bounding.orientation s ↔
        Manifold.IsSignature 1 x.bounding.orientation s) ∧
      CSig.TwoClass.mk y ≠ CSig.TwoClass.mk x := by
  have hy (N : ℕ) : ∃ (W : Bounding ((𝓡∂ 1).prod (𝓡∂ (1 + 1))) x.closed.carrier
        x.closed.orientation) (h : IsComponentwise fun q => W.collar (Manifold.halfLineMk 0, q)),
      ∀ D, ({ x with bounding := W, componentwise := h } : CSig.TwoHom f g).weight D =
        x.weight D + (if p ∈ D then (N : ℤ) else 0) - if q ∈ D then (N : ℤ) else 0 := by
    induction N with
    | zero => exact ⟨x.bounding, x.componentwise, fun D => by simp⟩
    | succ N ih =>
      obtain ⟨W, h, hW⟩ := ih
      obtain ⟨W₁, h₁, hW₁⟩ := ({ x with bounding := W, componentwise := h } :
        CSig.TwoHom f g).exists_weight_shift p (.inl rfl)
      obtain ⟨W₂, h₂, hW₂⟩ := ({ x with bounding := W₁, componentwise := h₁ } :
        CSig.TwoHom f g).exists_weight_shift q (.inr rfl)
      refine ⟨W₂, h₂, fun D => (hW₂ D).trans ?_⟩
      rw [hW₁ D, hW D]
      push_cast
      split_ifs <;> ring
  let S (z : CSig.TwoHom f g) : Set ℤ := range z.weight
  have hS : ∀ {z z' : CSig.TwoHom f g}, CSig.TwoClass.mk z = CSig.TwoClass.mk z' → S z = S z' :=
    fun {z z'} h => congrArg (Quot.lift S fun a b hab => by
      obtain ⟨φ, hφ⟩ := exists_weight_eq_of_equiv hab
      refine Subset.antisymm ?_ (range_subset_iff.2 fun D => ⟨_, hφ D⟩)
      refine range_subset_iff.2 fun D => ⟨⟨φ.symm ⁻¹' D, D.isClopen.preimage φ.symm.continuous⟩, ?_⟩
      rw [← hφ]
      exact congrArg a.weight (SetLike.coe_injective (by ext; simp))) h
  have hfin : (S x).Finite := by
    have : CompactSpace (ConnectedComponents x.closed.carrier) := Quotient.compactSpace
    have : Finite (ConnectedComponents x.closed.carrier) := finite_of_compact_of_discrete
    have : Finite (Clopens x.closed.carrier) :=
      Finite.of_injective (fun D : Clopens x.closed.carrier => ConnectedComponents.mk '' D.1)
        fun D D' h => SetLike.coe_injective (by
          have key (D : Clopens x.closed.carrier) :
              ConnectedComponents.mk ⁻¹' (ConnectedComponents.mk '' D.1) = D.1 := by
            refine Subset.antisymm ?_ (subset_preimage_image _ _)
            rintro z ⟨w, hw, h⟩
            exact D.isClopen.connectedComponent_subset hw
              (ConnectedComponents.coe_eq_coe'.1 h.symm)
          exact (key D).symm.trans ((congrArg _ h).trans (key D')))
    exact finite_range _
  by_contra! hcon
  let D₀ : Clopens x.closed.carrier :=
    ⟨connectedComponent p, isClosed_connectedComponent, isOpen_connectedComponent⟩
  refine infinite_of_injective_forall_mem (f := fun N : ℕ => x.weight D₀ + N)
    (fun _ _ h => by simpa using h) (fun N => ?_) hfin
  obtain ⟨W, h, hW⟩ := hy N
  have ht : ({ x with bounding := W, componentwise := h } : CSig.TwoHom f g).weight ⊤ =
      x.weight ⊤ := (hW ⊤).trans (by
    rw [if_pos (show p ∈ (⊤ : Clopens _) from trivial),
      if_pos (show q ∈ (⊤ : Clopens _) from trivial), add_sub_cancel_right])
  rw [← hS (hcon { x with bounding := W, componentwise := h } rfl rfl fun s => by
    rw [isSignature_iff_eq_weight, isSignature_iff_eq_weight, ht])]
  exact ⟨D₀, (hW D₀).trans (by
    rw [if_pos (show p ∈ D₀ from mem_connectedComponent), if_neg (show q ∉ D₀ from hpq), sub_zero])⟩

/-- A representative of a 2-morphism whose closed-up 3-manifold has no points has a bounding
4-manifold without points: a closed 4-manifold with points is a null-bordism of the empty
3-manifold, but not a componentwise one. -/
theorem isEmpty_bounding_of_isEmpty_closed' (x : CSig.TwoHom f g) [IsEmpty x.closed.carrier] :
    IsEmpty x.bounding.carrier :=
  isEmpty_of_isComponentwise x.componentwise

/-- Two representatives whose bounding 4-manifolds have no points are equivalent: the empty
4-manifold is cobordant to itself. -/
theorem equiv_of_isEmpty (x y : CSig.TwoHom f g) [IsEmpty x.bounding.carrier]
    [IsEmpty y.bounding.carrier] : x.Equiv y := by
  have hxc : IsEmpty x.closed.carrier :=
    ⟨fun p => isEmptyElim (x.bounding.collar (Manifold.halfLineMk 0, p))⟩
  have hyc : IsEmpty y.closed.carrier :=
    ⟨fun p => isEmptyElim (y.bounding.collar (Manifold.halfLineMk 0, p))⟩
  have hxb : IsEmpty x.bordism.carrier := ⟨fun p => isEmptyElim (x.inclBordism p)⟩
  have hyb : IsEmpty y.bordism.carrier := ⟨fun p => isEmptyElim (y.inclBordism p)⟩
  exact ⟨{ toEquiv := Equiv.equivOfIsEmpty _ _
           contMDiff_toFun := fun p => isEmptyElim p
           contMDiff_invFun := fun p => isEmptyElim p },
    { toEquiv := Equiv.equivOfIsEmpty _ _
      contMDiff_toFun := fun p => isEmptyElim p
      contMDiff_invFun := fun p => isEmptyElim p },
    ⟨fun p => isEmptyElim p, 1, one_pos, fun p _ => isEmptyElim (x.bordism.sourceCollar p),
      fun p _ => isEmptyElim (x.bordism.targetCollar p),
      fun p _ => isEmptyElim (x.bordism.inCollar p),
      fun p _ => isEmptyElim (x.bordism.outCollar p)⟩,
    ⟨fun p => isEmptyElim p, fun p => isEmptyElim p, fun p => isEmptyElim (x.inclSource p),
      fun p => isEmptyElim (x.inclIn p), fun p => isEmptyElim (x.inclOut p),
      fun p => isEmptyElim (x.inclTarget p)⟩, isCobordant_of_isEmpty _ _ _⟩

/-- A representative whose bordism has no points and a representative whose bordism has a point
are not equivalent. -/
theorem not_equiv_of_isEmpty_of_nonempty (x y : CSig.TwoHom f g) [IsEmpty x.bordism.carrier]
    [Nonempty y.bordism.carrier] : ¬ x.Equiv y ∧ ¬ y.Equiv x :=
  ⟨fun ⟨ψ, _⟩ => (‹Nonempty y.bordism.carrier›).elim fun p => isEmptyElim (ψ.symm p),
    fun ⟨ψ, _⟩ => (‹Nonempty y.bordism.carrier›).elim fun p => isEmptyElim (ψ p)⟩

/-- Two representatives whose bounding 4-manifolds have no points are the same 2-morphism. -/
theorem mk_eq_mk_of_isEmpty (x y : CSig.TwoHom f g) [IsEmpty x.bounding.carrier]
    [IsEmpty y.bounding.carrier] : CSig.TwoClass.mk x = CSig.TwoClass.mk y :=
  Quot.sound (equiv_of_isEmpty x y)

/-- A representative whose bordism has no points and a representative whose bordism has a point
are different 2-morphisms. -/
theorem mk_ne_mk_of_isEmpty_of_nonempty (x y : CSig.TwoHom f g) [IsEmpty x.bordism.carrier]
    [Nonempty y.bordism.carrier] : CSig.TwoClass.mk x ≠ CSig.TwoClass.mk y :=
  mk_ne_mk_of_not_equiv fun ⟨ψ, _⟩ =>
    (‹Nonempty y.bordism.carrier›).elim fun p => isEmptyElim (ψ.symm p)

/-- The type of the closed-up 3-manifolds: the bordisms from the empty surface to itself. -/
abbrev ClosedThree : Type 1 :=
  TwoBordism (emptyBordism (ClosedOrientedManifold.empty 1) (ClosedOrientedManifold.empty 1))
    (emptyBordism (ClosedOrientedManifold.empty 1) (ClosedOrientedManifold.empty 1))

/-- The closed-up 3-manifold is unique: every closed-up 3-manifold of the bordism of a
representative `x` is related to that of `x` by exactly one diffeomorphism compatible with the
five inclusions, and it preserves orientation. -/
theorem existsUnique_diffeomorph_of_isClosedUpBordism (x : CSig.TwoHom f g) {C : ClosedThree}
    {iS : f.bounding.carrier → C.carrier}
    {iIn : (TwoBordism.cylinder A.bounding).carrier → C.carrier}
    {iX : x.bordism.carrier → C.carrier}
    {iOut : (TwoBordism.cylinder B.bounding.reverse).carrier → C.carrier}
    {iT : g.bounding.carrier → C.carrier}
    (h : CSig.IsClosedUpBordism x.bordism C iS iIn iX iOut iT) :
    ∃! φ : x.closed.carrier ≃ₘ^∞⟮(𝓡∂ 1).prod (𝓡∂ (1 + 1)), (𝓡∂ 1).prod (𝓡∂ (1 + 1))⟯
        C.carrier,
      ⇑φ ∘ x.inclSource = iS ∧ ⇑φ ∘ x.inclIn = iIn ∧ ⇑φ ∘ x.inclBordism = iX ∧
        ⇑φ ∘ x.inclOut = iOut ∧ ⇑φ ∘ x.inclTarget = iT ∧
        x.closed.orientation.Preserves C.orientation φ := by
  have hcov := range_union_of_isClosedUpBordism x.isClosedUp
  obtain ⟨G, G', P, Q, R, a₁, a₂, b₁, b₂, c, d, j₁, j₂, k₁, k₂, l₁, l₂, n, hP, hQ, hE, hR, hC,
    eS, eIn, eX, eOut⟩ := x.isClosedUp
  obtain ⟨G₀, G₀', P₀, Q₀, R₀, a₁₀, a₂₀, b₁₀, b₂₀, c₀, d₀, j₁₀, j₂₀, k₁₀, k₂₀, l₁₀, l₂₀, n₀, hP₀,
    hQ₀, hE₀, hR₀, hC₀, rfl, rfl, rfl, rfl⟩ := h
  obtain ⟨hGa, hGb, hsP, -, ⟨ε₂, hε₂, houtP⟩, ⟨ε₃, hε₃, hsrcP⟩, ⟨ε₄, hε₄, htgtP⟩⟩ := hP
  obtain ⟨-, -, hsP₀, -, ⟨δ₂, hδ₂, houtP₀⟩, ⟨δ₃, hδ₃, hsrcP₀⟩, ⟨δ₄, hδ₄, htgtP₀⟩⟩ := hP₀
  obtain ⟨hFa, hFb, hsQ, -, -, ⟨ε₅, hε₅, hsrcQ⟩, ⟨ε₆, hε₆, htgtQ⟩⟩ := hQ
  obtain ⟨-, -, hsQ₀, -, -, ⟨δ₅, hδ₅, hsrcQ₀⟩, ⟨δ₆, hδ₆, htgtQ₀⟩⟩ := hQ₀
  obtain ⟨hsR, -, ⟨ε₇, hε₇, htgtR⟩, -⟩ := hR
  obtain ⟨hsR₀, -, ⟨δ₇, hδ₇, htgtR₀⟩, -⟩ := hR₀
  -- the cylinder over the bounding surface of `A` glued to the bordism
  obtain ⟨ΦP, hΦP, hP₁, hP₂⟩ := TwoGluingSanity.exists_diffeomorph_of_isSeamGluing hsP hsP₀
    (TwoBordism.cylinder A.bounding).injective_outCollar
  -- the cylinder over the bounding surface of `B` glued to the result
  obtain ⟨ΦQ, hΦQ, hQ₁, hQ₂⟩ := TwoGluingSanity.exists_diffeomorph_of_isSeamGluing hsQ
    (TwoGluingSanity.isSeamGluing_comp_of_collar_eq hsQ₀ ΦP (Diffeomorph.refl _ _ _) hΦP
      (Manifold.Orientation.Preserves.id _) (lt_min hε₂ hδ₂)
      (fun p hp => by
        rw [← houtP p (hp.trans_le (min_le_left _ _)), hP₂,
          houtP₀ p (hp.trans_le (min_le_right _ _))])
      (fun p _ => rfl)) P.injective_outCollar
  -- the comparison respects the collars of the closed-up surfaces of `f` and of `g`
  have hQsrc : ∀ p : EuclideanHalfSpace 1 × f.closed.carrier,
      p.1.1 0 < min (min ε₃ δ₃) (min ε₅ δ₅) → ΦQ (Q.sourceCollar p) = Q₀.sourceCollar p := by
    rintro ⟨t, q⟩ hp
    have t₃ : t.1 0 < ε₃ := hp.trans_le ((min_le_left _ _).trans (min_le_left _ _))
    have s₃ : t.1 0 < δ₃ := hp.trans_le ((min_le_left _ _).trans (min_le_right _ _))
    have t₅ : t.1 0 < ε₅ := hp.trans_le ((min_le_right _ _).trans (min_le_left _ _))
    have s₅ : t.1 0 < δ₅ := hp.trans_le ((min_le_right _ _).trans (min_le_right _ _))
    rcases hFa.exists_eq q with ⟨w, rfl⟩ | ⟨w, rfl⟩
    · rcases hGa.exists_eq w with ⟨u, rfl⟩ | ⟨u, rfl⟩
      · rw [← (hsrcQ t t₅).1 (a₁ u), hQ₁, Function.comp_apply, ← (hsrcP t t₃).1 u, hP₁,
          (hsrcP₀ t s₃).1 u, (hsrcQ₀ t s₅).1 (a₁₀ u),
          show c₀ (a₁₀ u) = c (a₁ u) from (congrFun hE₀.1 u).trans (congrFun hE.1 u).symm]
      · rw [← (hsrcQ t t₅).1 (a₂ u), hQ₁, Function.comp_apply, ← (hsrcP t t₃).2 u, hP₂,
          (hsrcP₀ t s₃).2 u, (hsrcQ₀ t s₅).1 (a₂₀ u),
          show c₀ (a₂₀ u) = c (a₂ u) from (congrFun hE₀.2.1 u).trans (congrFun hE.2.1 u).symm]
    · rw [← (hsrcQ t t₅).2 w, hQ₂]
      exact (hsrcQ₀ t s₅).2 w
  have hQtgt : ∀ p : EuclideanHalfSpace 1 × g.closed.carrier,
      p.1.1 0 < min (min ε₄ δ₄) (min ε₆ δ₆) → ΦQ (Q.targetCollar p) = Q₀.targetCollar p := by
    rintro ⟨t, q⟩ hp
    have t₄ : t.1 0 < ε₄ := hp.trans_le ((min_le_left _ _).trans (min_le_left _ _))
    have s₄ : t.1 0 < δ₄ := hp.trans_le ((min_le_left _ _).trans (min_le_right _ _))
    have t₆ : t.1 0 < ε₆ := hp.trans_le ((min_le_right _ _).trans (min_le_left _ _))
    have s₆ : t.1 0 < δ₆ := hp.trans_le ((min_le_right _ _).trans (min_le_right _ _))
    rcases hFb.exists_eq q with ⟨w, rfl⟩ | ⟨w, rfl⟩
    · rcases hGb.exists_eq w with ⟨u, rfl⟩ | ⟨u, rfl⟩
      · rw [← (htgtQ t t₆).1 (b₁ u), hQ₁, Function.comp_apply, ← (htgtP t t₄).1 u, hP₁,
          (htgtP₀ t s₄).1 u, (htgtQ₀ t s₆).1 (b₁₀ u),
          show d₀ (b₁₀ u) = d (b₁ u) from
            (congrFun hE₀.2.2.1 u).trans (congrFun hE.2.2.1 u).symm]
      · rw [← (htgtQ t t₆).1 (b₂ u), hQ₁, Function.comp_apply, ← (htgtP t t₄).2 u, hP₂,
          (htgtP₀ t s₄).2 u, (htgtQ₀ t s₆).1 (b₂₀ u),
          show d₀ (b₂₀ u) = d (b₂ u) from
            (congrFun hE₀.2.2.2 u).trans (congrFun hE.2.2.2 u).symm]
    · rw [← (htgtQ t t₆).2 w, hQ₂]
      exact (htgtQ₀ t s₆).2 w
  -- the bounding 3-manifold of `f` glued along the closed-up surface of `f`
  obtain ⟨ΦR, hΦR, hR₁, hR₂⟩ := TwoGluingSanity.exists_diffeomorph_of_isSeamGluing hsR
    (TwoGluingSanity.isSeamGluing_comp_of_collar_eq hsR₀ (Diffeomorph.refl _ _ _) ΦQ
      (Manifold.Orientation.Preserves.id _) hΦQ
      (lt_min (lt_min hε₃ hδ₃) (lt_min hε₅ hδ₅)) (fun p _ => rfl) hQsrc)
    f.bounding.injective_targetCollar
  -- the bounding 3-manifold of `g` glued along the closed-up surface of `g`
  obtain ⟨Φ, hΦ, hC₁, hC₂⟩ := TwoGluingSanity.exists_diffeomorph_of_isSeamGluing hC
    (TwoGluingSanity.isSeamGluing_comp_of_collar_eq hC₀ ΦR (Diffeomorph.refl _ _ _) hΦR
      (Manifold.Orientation.Preserves.id _)
      (lt_min (lt_min (lt_min hε₄ hδ₄) (lt_min hε₆ hδ₆)) (lt_min hε₇ hδ₇))
      (fun p hp => by
        rw [← htgtR p (hp.trans_le ((min_le_right _ _).trans (min_le_left _ _))), hR₂,
          Function.comp_apply, hQtgt p (hp.trans_le (min_le_left _ _)),
          htgtR₀ p (hp.trans_le ((min_le_right _ _).trans (min_le_right _ _)))])
      (fun p _ => rfl)) R.injective_targetCollar
  have hS : ∀ p, Φ (x.inclSource p) = n₀ (l₁₀ p) := fun p => by
    rw [eS, Function.comp_apply, hC₁, Function.comp_apply, hR₁]
    rfl
  have hIn : ∀ p, Φ (x.inclIn p) = n₀ (l₂₀ (k₁₀ (j₁₀ p))) := fun p => by
    rw [eIn]
    simp only [Function.comp_apply]
    rw [hC₁, Function.comp_apply, hR₂, Function.comp_apply, hQ₁, Function.comp_apply, hP₁]
  have hX : ∀ p, Φ (x.inclBordism p) = n₀ (l₂₀ (k₁₀ (j₂₀ p))) := fun p => by
    rw [eX]
    simp only [Function.comp_apply]
    rw [hC₁, Function.comp_apply, hR₂, Function.comp_apply, hQ₁, Function.comp_apply, hP₂]
  have hOut : ∀ p, Φ (x.inclOut p) = n₀ (l₂₀ (k₂₀ p)) := fun p => by
    rw [eOut]
    simp only [Function.comp_apply]
    rw [hC₁, Function.comp_apply, hR₂, Function.comp_apply, hQ₂]
    rfl
  refine ⟨Φ, ⟨funext hS, funext hIn, funext hX, funext hOut, funext hC₂, hΦ⟩,
    fun φ hφ => Diffeomorph.ext fun y => ?_⟩
  rcases (hcov ▸ mem_univ y : y ∈ range x.inclSource ∪ range x.inclIn ∪ range x.inclBordism ∪
    range x.inclOut ∪ range x.inclTarget) with
    (((⟨p, rfl⟩ | ⟨p, rfl⟩) | ⟨p, rfl⟩) | ⟨p, rfl⟩) | ⟨p, rfl⟩
  · exact (congrFun hφ.1 p).trans (hS p).symm
  · exact (congrFun hφ.2.1 p).trans (hIn p).symm
  · exact (congrFun hφ.2.2.1 p).trans (hX p).symm
  · exact (congrFun hφ.2.2.2.1 p).trans (hOut p).symm
  · exact (congrFun hφ.2.2.2.2.1 p).trans (hC₂ p).symm

end TwoHom

/-! ### Closed 3-manifolds as 2-morphisms -/

section Closed

open ClosedOrientedManifold (empty)

section

variable (X : Type) [TopologicalSpace X] [T2Space X] [CompactSpace X]
  [ChartedSpace (ModelProd (EuclideanHalfSpace 1) (EuclideanHalfSpace (1 + 1))) X]
  [IsManifold ((𝓡∂ 1).prod (𝓡∂ (1 + 1))) ∞ X]
  [BoundarylessManifold ((𝓡∂ 1).prod (𝓡∂ (1 + 1))) X]
  (o : Manifold.Orientation ((𝓡∂ 1).prod (𝓡∂ (1 + 1))) X)

/-- Between two copies of the 1-morphism without points, the closed-up 3-manifold of a closed
oriented 3-manifold `X` is `X` itself: the four other pieces have no points. -/
theorem isClosedUpBordism_ofClosed :
    CSig.IsClosedUpBordism (f := emptyHom) (g := emptyHom)
      (TwoBordism.ofClosed emptyHom.bordism emptyHom.bordism X o)
      (TwoBordism.ofClosed (emptyBordism (empty 1) (empty 1)) (emptyBordism (empty 1) (empty 1))
        X o) (fun w => isEmptyElim w) (fun w => isEmptyElim (α := Empty) w.2) id
      (fun w => isEmptyElim (α := Empty) w.2) (fun w => isEmptyElim w) := by
  have h5 : IsEmpty (TwoBordism.cylinder emptyObj.bounding).carrier :=
    inferInstanceAs (IsEmpty (Icc (0 : ℝ) 1 × Empty))
  have h6 : IsEmpty (TwoBordism.cylinder emptyObj.bounding.reverse).carrier :=
    inferInstanceAs (IsEmpty (Icc (0 : ℝ) 1 × Empty))
  obtain ⟨G, a₁, a₂, c, h₁, h₂, hi, hs⟩ := emptyHom.isClosedUp
  have hG : IsEmpty G.carrier :=
    ⟨fun p => (h₁.2.2.1.1 ▸ mem_univ p : p ∈ range a₁ ∪ range a₂).elim
      (fun ⟨q, _⟩ => isEmptyElim q) fun ⟨q, _⟩ => isEmptyElim q⟩
  exact ⟨G, G, TwoBordism.ofClosed G G X o, TwoBordism.ofClosed emptyHom.closed emptyHom.closed X o,
    TwoBordism.ofClosed (emptyBordism (empty 1) (empty 1)) emptyHom.closed X o, a₁, a₂, a₁, a₂, c,
    c, fun w => isEmptyElim w, id, id, fun w => isEmptyElim w, fun w => isEmptyElim w, id, id,
    TwoBordism.isHorizontalGluing_ofClosed_right X o h₁ h₁
      (TwoBordism.cylinder emptyObj.bounding),
    TwoBordism.isHorizontalGluing_ofClosed_left X o h₂ h₂
      (TwoBordism.cylinder emptyObj.bounding.reverse),
    ⟨hi.symm, hs.symm, hi.symm, hs.symm⟩,
    TwoBordism.isVerticalGluing_ofClosed_right X o emptyHom.bounding,
    isSeamGluing_of_isEmpty_right _ _ _ _ _ _, funext fun w => isEmptyElim w,
    funext fun w => isEmptyElim w, rfl, funext fun w => isEmptyElim w⟩

/-- A closed oriented 3-manifold `X` with a componentwise bounding 4-manifold `W`, as a
representative of a 2-morphism from the 1-morphism without points to itself: its closed-up
3-manifold is `X`. -/
def closedTwoHom (W : Bounding ((𝓡∂ 1).prod (𝓡∂ (1 + 1))) X o)
    (hW : IsComponentwise fun p : X => W.collar (Manifold.halfLineMk 0, p)) :
    CSig.TwoHom emptyHom emptyHom where
  bordism := TwoBordism.ofClosed emptyHom.bordism emptyHom.bordism X o
  closed := TwoBordism.ofClosed (emptyBordism (empty 1) (empty 1))
    (emptyBordism (empty 1) (empty 1)) X o
  inclSource := fun w => isEmptyElim w
  inclIn := fun w => isEmptyElim (α := Empty) w.2
  inclBordism := id
  inclOut := fun w => isEmptyElim (α := Empty) w.2
  inclTarget := fun w => isEmptyElim w
  isClosedUp := isClosedUpBordism_ofClosed X o
  bounding := W
  componentwise := hW

end

/-- The 4-manifold `S¹ × (S¹ × D²)`, the product of the circle with the solid torus, as a
bounding manifold of the 3-torus `S¹ × (S¹ × S¹)`. -/
def circleSolidTorusBounding :
    Bounding ((𝓡∂ 1).prod (𝓡∂ (1 + 1))) SolidTorus.ThreeTorus SolidTorus.threeTorusOrientation where
  carrier := SolidTorus.CircleSolidTorus
  orientation := SolidTorus.circleSolidTorusOrientation
  collar := SolidTorus.circleCollar
  isLocalDiffeomorph_collar := SolidTorus.isLocalDiffeomorph_circleCollar
  injective_collar := SolidTorus.injective_circleCollar
  reverses_collar := SolidTorus.reverses_circleCollar
  boundary_eq := SolidTorus.boundary_circleSolidTorus

/-- The 3-torus with the 4-manifold `S¹ × (S¹ × D²)` as its bounding 4-manifold: a
representative of a 2-morphism from the 1-morphism without points to itself. -/
def threeTorusTwoHom : CSig.TwoHom emptyHom emptyHom :=
  closedTwoHom SolidTorus.ThreeTorus SolidTorus.threeTorusOrientation circleSolidTorusBounding
    (@isComponentwise_of_connectedSpace _ _ _ _ _
      (inferInstanceAs (PreconnectedSpace SolidTorus.CircleSolidTorus)) _)

/-- The bordism of the representative `threeTorusTwoHom` is the 3-torus `S¹ × (S¹ × S¹)`, which
is its own closed-up 3-manifold, and its bounding 4-manifold is `S¹ × (S¹ × D²)`. -/
theorem threeTorusTwoHom_spec :
    Nonempty (threeTorusTwoHom.bordism.carrier ≃ₜ Circle × (Circle × Circle)) ∧
      Bijective threeTorusTwoHom.inclBordism ∧
      Nonempty (threeTorusTwoHom.bounding.carrier ≃ₜ
        Circle × (Circle × Metric.closedBall (0 : ℂ) 1)) := by
  obtain ⟨ι, h⟩ := disc_spec
  have e : SolidTorus.Core ≃ₜ Circle :=
    (Manifold.OverHalfSpace.diffeomorph 1 Circle ∞).toHomeomorph.symm
  exact ⟨⟨e.prodCongr Manifold.TorusOverHalfSpace.ofProd.toHomeomorph.symm⟩, bijective_id,
    ⟨e.prodCongr (e.prodCongr
      (h.1.isEmbedding.toHomeomorph.trans (Homeomorph.setCongr h.2.1)))⟩⟩

/-- The representative without points of a 2-morphism from the 1-morphism without points to
itself: the empty 3-manifold with the empty bounding 4-manifold. -/
def emptyTwoHom : CSig.TwoHom emptyHom emptyHom :=
  letI : ChartedSpace (ModelProd (EuclideanHalfSpace 1) (EuclideanHalfSpace (1 + 1))) Empty :=
    ChartedSpace.empty _ _
  haveI : BoundarylessManifold ((𝓡∂ 1).prod (𝓡∂ (1 + 1))) Empty := ⟨fun x => isEmptyElim x⟩
  closedTwoHom Empty Manifold.Orientation.ofIsEmpty (emptyBounding Manifold.Orientation.ofIsEmpty)
    (isComponentwise_of_isEmpty (W := Empty) _)

/-- The 3-torus with `S¹ × (S¹ × D²)` and the empty 3-manifold are different 2-morphisms from
the 1-morphism without points to itself. -/
theorem mk_emptyTwoHom_ne_mk_threeTorusTwoHom :
    CSig.TwoClass.mk emptyTwoHom ≠ CSig.TwoClass.mk threeTorusTwoHom :=
  @mk_ne_mk_of_isEmpty_of_nonempty _ _ _ _ emptyTwoHom threeTorusTwoHom
    (inferInstanceAs (IsEmpty Empty)) (inferInstanceAs (Nonempty SolidTorus.ThreeTorus))

/-- The oriented boundary of the bounding 4-manifold, outward normal first, is the closed-up
3-manifold and not the closed-up 3-manifold reversed: the collar, whose first coordinate points
into the 4-manifold, reverses the product orientation. -/
theorem reverses_bounding_collar {A B : CSig.Obj} {f g : CSig.Hom A B} (x : CSig.TwoHom f g) :
    (BordismB.halfLine.prod x.closed.orientation).Reverses x.bounding.orientation
      x.bounding.collar :=
  x.bounding.reverses_collar

/-- The bounding 4-manifold tells 2-morphisms apart: the 3-torus with `S¹ × (S¹ × D²)` and the
3-torus with the sum of this 4-manifold and the complex projective plane, whose signature is
larger by one, are different 2-morphisms. -/
theorem exists_mk_ne_mk_bounding :
    ∃ (A B : CSig.Obj) (f g : CSig.Hom A B) (x : CSig.TwoHom f g)
      (W : Bounding ((𝓡∂ 1).prod (𝓡∂ (1 + 1))) x.closed.carrier x.closed.orientation)
      (h : IsComponentwise fun p : x.closed.carrier => W.collar (Manifold.halfLineMk 0, p)) (s : ℤ),
      Manifold.IsSignature 1 x.bounding.orientation s ∧
        Manifold.IsSignature 1 W.orientation (s + 1) ∧
        CSig.TwoClass.mk x ≠ CSig.TwoClass.mk { x with bounding := W, componentwise := h } := by
  obtain ⟨W, h, hW⟩ := threeTorusTwoHom.exists_weight_shift
    (Classical.arbitrary SolidTorus.ThreeTorus) (.inl rfl)
  have hs := (isSignature_iff_eq_weight threeTorusTwoHom).2 rfl
  have hs' := (isSignature_iff_eq_weight
    { threeTorusTwoHom with bounding := W, componentwise := h }).2
      ((hW ⊤).trans (congrArg (_ + ·) (if_pos trivial))).symm
  obtain ⟨σ, hσ⟩ := exists_twoClass_signature (f := emptyHom) (g := emptyHom)
  refine ⟨_, _, _, _, threeTorusTwoHom, W, h, _, hs, hs', fun he => ?_⟩
  have h1 := ((hσ _ _).1 hs).trans ((congrArg σ he).trans ((hσ _ _).1 hs').symm)
  omega

/-- The 4-manifold `S¹ × (S¹ × W)`, for a surface `W` whose boundary is one circle, as a
bounding manifold of the 3-torus `S¹ × (S¹ × S¹)`. -/
def circleProdBounding (W : BordismB (empty 1) circle) :
    Bounding ((𝓡∂ 1).prod (𝓡∂ (1 + 1))) SolidTorus.ThreeTorus SolidTorus.threeTorusOrientation where
  carrier := SolidTorus.Core × (SolidTorus.Core × W.carrier)
  orientation :=
    -(SolidTorus.coreOrientation.prod (SolidTorus.coreOrientation.prod W.orientation))
  collar := CircleProduct.circleCollar' W
  isLocalDiffeomorph_collar := CircleProduct.isLocalDiffeomorph_circleCollar' W
  injective_collar := CircleProduct.injective_circleCollar' W
  reverses_collar := CircleProduct.reverses_circleCollar' W
  boundary_eq := CircleProduct.boundary_circleProd W

/-- The 5-manifold `S¹ × (S¹ × (S¹ × D²))` as a bounding manifold of the 4-torus
`S¹ × (S¹ × (S¹ × S¹))`, which carries the opposite of its product orientation. -/
def fourTorusBounding :
    Bounding ((𝓡∂ 1).prod ((𝓡∂ 1).prod (𝓡∂ (1 + 1)))) (SolidTorus.Core × SolidTorus.ThreeTorus)
      (-(SolidTorus.coreOrientation.prod SolidTorus.threeTorusOrientation)) where
  carrier := SolidTorus.Core × SolidTorus.CircleSolidTorus
  orientation := SolidTorus.coreOrientation.prod SolidTorus.circleSolidTorusOrientation
  collar := CircleProduct.fourTorusCollar
  isLocalDiffeomorph_collar := CircleProduct.isLocalDiffeomorph_fourTorusCollar
  injective_collar := CircleProduct.injective_fourTorusCollar
  reverses_collar := CircleProduct.reverses_fourTorusCollar
  boundary_eq := CircleProduct.boundary_circleCircleSolidTorus

/-- Two bounding manifolds of the 3-torus with points which are cobordant.  If a surface `W`
whose boundary is one circle and the disc make the torus, then `S¹ × (S¹ × W)` and
`S¹ × (S¹ × D²)` are cobordant along the identity of the 3-torus: the closed 4-manifold made of
the first and of the second reversed is the 4-torus, which bounds `S¹ × (S¹ × (S¹ × D²))`. -/
theorem isCobordant_circleProdBounding {W : BordismB (empty 1) circle}
    {j₁ : W.carrier → SolidTorus.torus.carrier} {j₂ : cap.carrier → SolidTorus.torus.carrier}
    (h : IsGluing W cap SolidTorus.torus j₁ j₂) :
    (circleProdBounding W).IsCobordant circleSolidTorusBounding id :=
  ⟨SolidTorus.Core × SolidTorus.ThreeTorus, inferInstance, inferInstance, inferInstance,
    -(SolidTorus.coreOrientation.prod SolidTorus.threeTorusOrientation),
    Prod.map id (Prod.map id j₁), Prod.map id (Prod.map id j₂),
    CircleProduct.isSeamGluing_circleCollar h, fourTorusBounding,
    @isComponentwise_of_connectedSpace _ _ _ _
      (inferInstanceAs (ConnectedSpace (SolidTorus.Core × SolidTorus.ThreeTorus)))
      (inferInstanceAs (PreconnectedSpace (SolidTorus.Core × SolidTorus.CircleSolidTorus))) _⟩

section

variable (X : Type) [TopologicalSpace X] [T2Space X] [CompactSpace X]
  [ChartedSpace (ModelProd (EuclideanHalfSpace 1) (EuclideanHalfSpace (1 + 1))) X]
  [IsManifold ((𝓡∂ 1).prod (𝓡∂ (1 + 1))) ∞ X]
  [BoundarylessManifold ((𝓡∂ 1).prod (𝓡∂ (1 + 1))) X]
  (o : Manifold.Orientation ((𝓡∂ 1).prod (𝓡∂ (1 + 1))) X)

/-- Only the bordism class of the bounding 4-manifold counts: a closed 3-manifold with two
bounding 4-manifolds which are cobordant along the identity gives two equivalent
representatives, so the same 2-morphism. -/
theorem closedTwoHom_equiv {W W' : Bounding ((𝓡∂ 1).prod (𝓡∂ (1 + 1))) X o}
    (hW : IsComponentwise fun p : X => W.collar (Manifold.halfLineMk 0, p))
    (hW' : IsComponentwise fun p : X => W'.collar (Manifold.halfLineMk 0, p))
    (h : W.IsCobordant W' id) :
    (closedTwoHom X o W hW).Equiv (closedTwoHom X o W' hW') ∧
      CSig.TwoClass.mk (closedTwoHom X o W hW) = CSig.TwoClass.mk (closedTwoHom X o W' hW') := by
  have hc := isEmpty_cylinder_carrier emptyObj.manifold
  have he : (closedTwoHom X o W hW).Equiv (closedTwoHom X o W' hW') :=
    ⟨Diffeomorph.refl _ _ _, Diffeomorph.refl _ _ _,
      ⟨fun p => o.preservesAt_id p, 1, one_pos, fun p _ => isEmptyElim p.2,
        fun p _ => isEmptyElim p.2, fun p _ => isEmptyElim p.2, fun p _ => isEmptyElim p.2⟩,
      ⟨fun p => o.preservesAt_id p, fun _ => rfl, fun p => isEmptyElim p,
        fun p => isEmptyElim (α := Empty) p.2, fun p => isEmptyElim (α := Empty) p.2,
        fun p => isEmptyElim p⟩, h⟩
  exact ⟨he, Quot.sound he⟩

end

/-- A pair of equivalent representatives whose bounding 4-manifolds have points and are not the
same.  There is a connected surface `W` whose boundary is one circle, making the torus with the
disc, such that the 3-torus with the bounding 4-manifold `S¹ × (S¹ × W)` is equivalent to the
3-torus with the bounding 4-manifold `S¹ × (S¹ × D²)`: the two 4-manifolds are cobordant, and
the two representatives are the same 2-morphism. -/
theorem exists_equiv_threeTorusTwoHom :
    ∃ (W : BordismB (empty 1) circle) (j₁ : W.carrier → SolidTorus.torus.carrier)
      (j₂ : cap.carrier → SolidTorus.torus.carrier) (x : CSig.TwoHom emptyHom emptyHom),
      ConnectedSpace W.carrier ∧ IsGluing W cap SolidTorus.torus j₁ j₂ ∧
        Nonempty (x.bounding.carrier ≃ₜ Circle × (Circle × W.carrier)) ∧
        x.Equiv threeTorusTwoHom ∧
        CSig.TwoClass.mk x = CSig.TwoClass.mk threeTorusTwoHom := by
  have : ConnectedSpace SolidTorus.torus.carrier := Manifold.TorusOverHalfSpace.connectedSpace
  obtain ⟨W, j₁, j₂, hW, -, h⟩ := exists_isGluing_cap SolidTorus.torus
  have hc : IsComponentwise fun p : SolidTorus.ThreeTorus =>
      (circleProdBounding W).collar (Manifold.halfLineMk 0, p) :=
    @isComponentwise_of_connectedSpace _ _ _ _
      (inferInstanceAs (ConnectedSpace SolidTorus.ThreeTorus))
      (inferInstanceAs (PreconnectedSpace (SolidTorus.Core × (SolidTorus.Core × W.carrier)))) _
  obtain ⟨h1, h2⟩ := closedTwoHom_equiv SolidTorus.ThreeTorus SolidTorus.threeTorusOrientation hc
    (@isComponentwise_of_connectedSpace _ _ _ _ _
      (inferInstanceAs (PreconnectedSpace SolidTorus.CircleSolidTorus)) _)
    (isCobordant_circleProdBounding h)
  have e : SolidTorus.Core ≃ₜ Circle :=
    (Manifold.OverHalfSpace.diffeomorph 1 Circle ∞).toHomeomorph.symm
  exact ⟨W, j₁, j₂, _, hW, h, ⟨e.prodCongr (e.prodCongr (Homeomorph.refl _))⟩, h1, h2⟩

/-- Between the empty surface and the torus bounded by the solid torus `S¹ × D²`, a closed
3-manifold made of the product `S¹ × W` of the circle with a surface `W` whose boundary is one
circle and of the solid torus with the opposite orientation, glued along the torus, is a
closed-up 3-manifold of the bordism `S¹ × W`: the three other pieces have no points. -/
theorem isClosedUpBordism_circleProd (W : BordismB (empty 1) circle)
    (C : TwoBordism (emptyBordism (empty 1) (empty 1)) (emptyBordism (empty 1) (empty 1)))
    (n : (CircleProduct.circleProd W emptyHom.bordism).carrier → C.carrier)
    (iT : torusHom.bounding.carrier → C.carrier)
    (hs : IsSeamGluing ((𝓡∂ 1).prod (𝓡∂ (1 + 1))) (𝓡∂ (1 + 1)) (CircleProduct.collar W)
      SolidTorus.collar (SolidTorus.coreOrientation.prod W.orientation)
      (-(SolidTorus.coreOrientation.prod disc.orientation)) C.orientation n iT) :
    CSig.IsClosedUpBordism (f := emptyHom) (g := torusHom)
      (CircleProduct.circleProd W emptyHom.bordism) C (fun w => isEmptyElim w)
      (fun w => isEmptyElim (α := Empty) w.2) n (fun w => isEmptyElim (α := Empty) w.2) iT := by
  have h5 : IsEmpty (TwoBordism.cylinder emptyObj.bounding).carrier :=
    inferInstanceAs (IsEmpty (Icc (0 : ℝ) 1 × Empty))
  have h6 : IsEmpty (TwoBordism.cylinder emptyObj.bounding.reverse).carrier :=
    inferInstanceAs (IsEmpty (Icc (0 : ℝ) 1 × Empty))
  have h7 := isEmpty_cylinder_empty 1
  have h8 : IsEmpty (emptyBordism (empty 1) (empty 1)).reverse.carrier :=
    inferInstanceAs (IsEmpty (emptyBordism (empty 1) (empty 1)).carrier)
  refine ⟨emptyHom.bordism, SolidTorus.torus, CircleProduct.circleProd W emptyHom.bordism,
    CircleProduct.circleProd W emptyHom.bordism,
    CircleProduct.circleProd W (emptyBordism (empty 1) (empty 1)),
    fun w => isEmptyElim w, id, fun w => isEmptyElim w, id, id, id, fun w => isEmptyElim w, id,
    id, fun w => isEmptyElim w, fun w => isEmptyElim w, id, n, ?_, ?_, ?_, ?_, hs, ?_, ?_, rfl,
    ?_⟩
  · exact ⟨isGluing_of_isEmpty_left (emptyBordism (empty 1) (empty 1)) emptyHom.bordism,
      isGluing_of_isEmpty_left (emptyBordism (empty 1) (empty 1)) SolidTorus.torus,
      isSeamGluing_of_isEmpty_left _ _ _ _ _ _,
      ⟨1, one_pos, fun p _ => isEmptyElim p.2⟩, ⟨1, one_pos, fun p _ => isEmptyElim p.2⟩,
      ⟨1, one_pos, fun _ _ => ⟨fun p => isEmptyElim p, fun p => isEmptyElim p⟩⟩,
      ⟨1, one_pos, fun _ _ => ⟨fun p => isEmptyElim p, fun _ => rfl⟩⟩⟩
  · exact ⟨isGluing_of_isEmpty_right emptyHom.bordism
        (emptyBordism (empty 1) (empty 1)).reverse,
      isGluing_of_isEmpty_right SolidTorus.torus (emptyBordism (empty 1) (empty 1)).reverse,
      isSeamGluing_of_isEmpty_right _ _ _ _ _ _,
      ⟨1, one_pos, fun p _ => isEmptyElim p.2⟩, ⟨1, one_pos, fun p _ => isEmptyElim p.2⟩,
      ⟨1, one_pos, fun _ _ => ⟨fun p => isEmptyElim p, fun p => isEmptyElim p⟩⟩,
      ⟨1, one_pos, fun _ _ => ⟨fun _ => rfl, fun p => isEmptyElim p⟩⟩⟩
  · exact ⟨funext fun w => isEmptyElim w, rfl, funext fun w => isEmptyElim w, rfl⟩
  · exact ⟨isSeamGluing_of_isEmpty_left _ _ _ _ _ _, ⟨1, one_pos, fun p _ => isEmptyElim p.2⟩,
      ⟨1, one_pos, fun _ _ => rfl⟩, id, id, 1, one_pos, fun _ _ x => isEmptyElim x,
      fun _ _ y => isEmptyElim y⟩
  · exact funext fun w => isEmptyElim w
  · exact funext fun w => isEmptyElim w
  · exact funext fun w => isEmptyElim w

/-- A representative of a 2-morphism whose bordism has a boundary, from the 1-morphism without
points to the torus with the solid torus.  Its bordism is connected with non-empty boundary, so
a compact oriented 3-manifold whose boundary is a torus; its closed-up 3-manifold is the
3-torus `S¹ × (S¹ × S¹)`, covered by the bordism and the solid torus and by neither of them
alone; and its bounding 4-manifold is `S¹ × (S¹ × D²)`. -/
theorem exists_twoHom_emptyHom_torusHom :
    ∃ x : CSig.TwoHom emptyHom torusHom, ConnectedSpace x.bordism.carrier ∧
      (((𝓡∂ 1).prod (𝓡∂ (1 + 1))).boundary x.bordism.carrier).Nonempty ∧
      Nonempty (x.closed.carrier ≃ₜ Circle × (Circle × Circle)) ∧
      range x.inclBordism ∪ range x.inclTarget = univ ∧ ¬ Surjective x.inclBordism ∧
      ¬ Surjective x.inclTarget ∧
      Nonempty (x.bounding.carrier ≃ₜ Circle × (Circle × Metric.closedBall (0 : ℂ) 1)) := by
  have : ConnectedSpace SolidTorus.torus.carrier := Manifold.TorusOverHalfSpace.connectedSpace
  obtain ⟨W, j₁, j₂, hW, -, h⟩ := exists_isGluing_cap SolidTorus.torus
  have hs := CircleProduct.isSeamGluing_prodMap h
  let x : CSig.TwoHom emptyHom torusHom :=
    { bordism := CircleProduct.circleProd W emptyHom.bordism
      closed := TwoBordism.ofClosed (emptyBordism (empty 1) (empty 1))
        (emptyBordism (empty 1) (empty 1)) SolidTorus.ThreeTorus
        SolidTorus.threeTorusOrientation
      inclSource := fun w => isEmptyElim w
      inclIn := fun w => isEmptyElim (α := Empty) w.2
      inclBordism := Prod.map id j₁
      inclOut := fun w => isEmptyElim (α := Empty) w.2
      inclTarget := Prod.map id j₂
      isClosedUp := isClosedUpBordism_circleProd W _ _ _ hs
      bounding := circleSolidTorusBounding
      componentwise := @isComponentwise_of_connectedSpace _ _ _ _
        (inferInstanceAs (ConnectedSpace SolidTorus.ThreeTorus))
        (inferInstanceAs (PreconnectedSpace SolidTorus.CircleSolidTorus)) _ }
  have h0 : (Manifold.halfLineMk 0).1 0 = 0 := by
    have := Manifold.halfLineCoord_mk 0
    simpa [Manifold.halfLineCoord] using this
  refine ⟨x, CircleProduct.connectedSpace_circleProd W _, ?_, threeTorusTwoHom_spec.1,
    hs.2.2.1.1, fun hsurj => ?_, fun hsurj => ?_, threeTorusTwoHom_spec.2.2⟩
  · change (((𝓡∂ 1).prod (𝓡∂ (1 + 1))).boundary (SolidTorus.Core × W.carrier)).Nonempty
    rw [CircleProduct.boundary_eq]
    exact ⟨_, (Manifold.halfLineMk 0, Manifold.TorusOverHalfSpace.mk 1 1), h0, rfl⟩
  · obtain ⟨a, ha⟩ := hsurj (Prod.map id j₂
      (SolidTorus.collar (Manifold.halfLineMk 1, Manifold.TorusOverHalfSpace.mk 1 1)))
    obtain ⟨y, -, hy⟩ := (hs.2.2.1.2 a _).1 ha
    have h1 := congrArg (fun p => Manifold.halfLineCoord p.1) (SolidTorus.injective_collar hy)
    simp at h1
  · obtain ⟨b, hb⟩ := hsurj (Prod.map id j₁
      (CircleProduct.collar W (Manifold.halfLineMk 1, Manifold.TorusOverHalfSpace.mk 1 1)))
    obtain ⟨y, hy, -⟩ := (hs.2.2.1.2 _ b).1 hb.symm
    have h1 := congrArg (fun p => Manifold.halfLineCoord p.1) (CircleProduct.injective_collar W hy)
    simp at h1

/-- The solid torus `S¹ × D²` with the opposite orientation, as a bordism with corners from the
torus to a surface `S` without points: a compact oriented 3-manifold whose boundary is the
torus, its source face. -/
def reversedSolidTorus (S : BordismB (empty 1) (empty 1)) [IsEmpty S.carrier] :
    TwoBordism SolidTorus.torus S :=
  haveI := isEmpty_cylinder_empty 1
  { carrier := SolidTorus.Core × disc.carrier
    orientation := -(SolidTorus.coreOrientation.prod disc.orientation)
    sourceCollar := SolidTorus.collar
    targetCollar := fun p => isEmptyElim p.2
    inCollar := fun p => isEmptyElim p.2
    outCollar := fun p => isEmptyElim p.2
    isLocalDiffeomorph_sourceCollar := SolidTorus.isLocalDiffeomorph_collar
    injective_sourceCollar := SolidTorus.injective_collar
    preserves_sourceCollar := SolidTorus.reverses_collar
    isLocalDiffeomorph_targetCollar := fun p => isEmptyElim p.2
    injective_targetCollar := fun p => isEmptyElim p.2
    reverses_targetCollar := fun p => isEmptyElim p.2
    isLocalDiffeomorph_inCollar := fun p => isEmptyElim p.2
    injective_inCollar := fun p => isEmptyElim p.2
    isLocalDiffeomorph_outCollar := fun p => isEmptyElim p.2
    injective_outCollar := fun p => isEmptyElim p.2
    disjoint_range_sourceCollar_targetCollar := by
      rw [Set.disjoint_right]
      rintro _ ⟨p, -⟩
      exact isEmptyElim p.2
    disjoint_range_inCollar_outCollar := by
      rw [Set.disjoint_left]
      rintro _ ⟨p, -⟩
      exact isEmptyElim p.2
    exists_sourceCollar_inCollar := ⟨1, one_pos, fun _ _ x => isEmptyElim x⟩
    exists_sourceCollar_outCollar := ⟨1, one_pos, fun _ _ y => isEmptyElim y⟩
    exists_targetCollar_inCollar := ⟨1, one_pos, fun _ _ x => isEmptyElim x⟩
    exists_targetCollar_outCollar := ⟨1, one_pos, fun _ _ y => isEmptyElim y⟩
    boundary_eq := by
      rw [SolidTorus.boundary_eq]
      have h1 : (fun p : EuclideanHalfSpace 1 × S.carrier =>
          (isEmptyElim p.2 : SolidTorus.Core × disc.carrier)) '' {p | p.1.1 0 = 0} = ∅ :=
        image_eq_empty.2 (eq_empty_of_forall_notMem fun p => isEmptyElim p.2)
      have h2 : (fun p : EuclideanHalfSpace 1 × (cylinder (empty 1)).carrier =>
          (isEmptyElim p.2 : SolidTorus.Core × disc.carrier)) '' {p | p.1.1 0 = 0} = ∅ :=
        image_eq_empty.2 (eq_empty_of_forall_notMem fun p => isEmptyElim p.2)
      rw [h1, h2, union_empty, union_empty, union_empty]
      rfl }

/-- The closed 3-manifold `S¹ × S²`, the product of the circle with the sphere made of the disc
and the reversed disc, as a bordism between two surfaces `S` and `T` without points. -/
def circleSphere (S T : BordismB (empty 1) (empty 1)) [IsEmpty S.carrier] [IsEmpty T.carrier] :
    TwoBordism S T :=
  haveI : BoundarylessManifold (𝓡∂ (1 + 1)) (glue disc cap).carrier := by
    refine ModelWithCorners.Boundaryless.iff_boundary_eq_empty.1 ?_
    rw [(glue disc cap).boundary_eq]
    have h1 : (glue disc cap).inCollar '' {p | p.1.1 0 = 0} = ∅ :=
      image_eq_empty.2 (eq_empty_of_forall_notMem fun p => isEmptyElim p.2)
    have h2 : (glue disc cap).outCollar '' {p | p.1.1 0 = 0} = ∅ :=
      image_eq_empty.2 (eq_empty_of_forall_notMem fun p => isEmptyElim p.2)
    rw [h1, h2, union_empty]
  TwoBordism.ofClosed S T (SolidTorus.Core × (glue disc cap).carrier)
    (SolidTorus.coreOrientation.prod (glue disc cap).orientation)

/-- A closed-up 3-manifold whose source piece has points.  Between the torus bounded by the
solid torus `S¹ × D²` and the empty surface, the closed-up 3-manifold of a second solid torus
with the opposite orientation, a bordism from the torus to the empty surface, is `S¹ × S²`: the
bounding solid torus of the torus and the bordism, glued along the torus.  The three other
pieces have no points. -/
theorem isClosedUpBordism_reversedSolidTorus :
    CSig.IsClosedUpBordism (f := torusHom) (g := emptyHom) (reversedSolidTorus emptyHom.bordism)
      (circleSphere (emptyBordism (empty 1) (empty 1)) (emptyBordism (empty 1) (empty 1)))
      (Prod.map id (glueInl disc cap)) (fun w => isEmptyElim (α := Empty) w.2)
      (Prod.map id (glueInr disc cap)) (fun w => isEmptyElim (α := Empty) w.2)
      (fun w => isEmptyElim w) := by
  have h5 : IsEmpty (TwoBordism.cylinder emptyObj.bounding).carrier :=
    inferInstanceAs (IsEmpty (Icc (0 : ℝ) 1 × Empty))
  have h6 : IsEmpty (TwoBordism.cylinder emptyObj.bounding.reverse).carrier :=
    inferInstanceAs (IsEmpty (Icc (0 : ℝ) 1 × Empty))
  have h7 := isEmpty_cylinder_empty 1
  have h8 : IsEmpty (emptyBordism (empty 1) (empty 1)).reverse.carrier :=
    inferInstanceAs (IsEmpty (emptyBordism (empty 1) (empty 1)).carrier)
  refine ⟨SolidTorus.torus, emptyHom.bordism, reversedSolidTorus emptyHom.bordism,
    reversedSolidTorus emptyHom.bordism,
    circleSphere (emptyBordism (empty 1) (empty 1)) emptyHom.closed,
    fun w => isEmptyElim w, id, fun w => isEmptyElim w, id, id, id, fun w => isEmptyElim w, id,
    id, fun w => isEmptyElim w, Prod.map id (glueInl disc cap), Prod.map id (glueInr disc cap),
    id, ?_, ?_, ?_, ?_, ?_, rfl, ?_, rfl, ?_⟩
  · exact ⟨isGluing_of_isEmpty_left (emptyBordism (empty 1) (empty 1)) SolidTorus.torus,
      isGluing_of_isEmpty_left (emptyBordism (empty 1) (empty 1)) emptyHom.bordism,
      isSeamGluing_of_isEmpty_left _ _ _ _ _ _,
      ⟨1, one_pos, fun p _ => isEmptyElim p.2⟩, ⟨1, one_pos, fun p _ => isEmptyElim p.2⟩,
      ⟨1, one_pos, fun _ _ => ⟨fun p => isEmptyElim p, fun _ => rfl⟩⟩,
      ⟨1, one_pos, fun _ _ => ⟨fun p => isEmptyElim p, fun p => isEmptyElim p⟩⟩⟩
  · exact ⟨isGluing_of_isEmpty_right SolidTorus.torus
        (emptyBordism (empty 1) (empty 1)).reverse,
      isGluing_of_isEmpty_right emptyHom.bordism (emptyBordism (empty 1) (empty 1)).reverse,
      isSeamGluing_of_isEmpty_right _ _ _ _ _ _,
      ⟨1, one_pos, fun p _ => isEmptyElim p.2⟩, ⟨1, one_pos, fun p _ => isEmptyElim p.2⟩,
      ⟨1, one_pos, fun _ _ => ⟨fun _ => rfl, fun p => isEmptyElim p⟩⟩,
      ⟨1, one_pos, fun _ _ => ⟨fun p => isEmptyElim p, fun p => isEmptyElim p⟩⟩⟩
  · exact ⟨funext fun w => isEmptyElim w, rfl, funext fun w => isEmptyElim w, rfl⟩
  · exact ⟨CircleProduct.isSeamGluing_prodMap (isGluing_glue disc cap),
      ⟨1, one_pos, fun p _ => isEmptyElim p.2⟩, ⟨1, one_pos, fun p _ => isEmptyElim p.2⟩, id, id,
      1, one_pos, fun _ _ x => isEmptyElim x, fun _ _ y => isEmptyElim y⟩
  · exact isSeamGluing_of_isEmpty_right _ _ _ _ _ _
  · exact funext fun w => isEmptyElim w
  · exact funext fun w => isEmptyElim w

/-- A representative of a 2-morphism between two objects with points, all of whose five pieces
have points.  There are a connected surface `W` whose boundary is one circle, two 1-morphisms
`f`, `g` from the circle with `W` to the circle with the disc whose surface is the cylinder over
the circle, closed up to the torus by `W` and the disc, `f` with the bounding 3-manifold
`S¹ × W` and `g` with the solid torus `S¹ × D²`, and a representative `x` of a 2-morphism from
`f` to `g` whose bordism is the cylinder over that cylinder.  Its closed-up 3-manifold, made of
the two bounding 3-manifolds, the bordism and the cylinders over `W` and over the disc, is the
3-torus `S¹ × (S¹ × S¹)`, and its bounding 4-manifold is `S¹ × (S¹ × D²)`. -/
theorem exists_twoHom_cylinder_cylinder_circle :
    ∃ (W : BordismB (empty 1) circle) (hW : IsComponentwise W.outEnd)
      (f g : CSig.Hom ⟨circle, W, hW⟩ circleObj) (x : CSig.TwoHom f g),
      ConnectedSpace W.carrier ∧ f.bordism = cylinder circle ∧ f.bordism = g.bordism ∧
      HEq x.bordism (TwoBordism.cylinder f.bordism) ∧
      Nonempty (f.closed.carrier ≃ₜ Circle × Circle) ∧ f.closed = g.closed ∧
      Nonempty (f.bounding.carrier ≃ₜ Circle × W.carrier) ∧
      Nonempty (g.bounding.carrier ≃ₜ Circle × Metric.closedBall (0 : ℂ) 1) ∧
      CSig.IsClosedUpBordism x.bordism x.closed x.inclSource x.inclIn x.inclBordism x.inclOut
        x.inclTarget ∧
      Nonempty (x.closed.carrier ≃ₜ Circle × (Circle × Circle)) ∧
      (range x.inclIn).Nonempty ∧ (range x.inclOut).Nonempty ∧
      Nonempty (x.bounding.carrier ≃ₜ Circle × (Circle × Metric.closedBall (0 : ℂ) 1)) := by
  have : ConnectedSpace SolidTorus.torus.carrier := Manifold.TorusOverHalfSpace.connectedSpace
  obtain ⟨W, j₁, j₂, hW, -, h⟩ := exists_isGluing_cap SolidTorus.torus
  obtain ⟨a₁, a₂, ha⟩ := exists_isGluing_self_cylinder W
  have hc : IsComponentwise W.outEnd :=
    have := connectedSpace_circle
    isComponentwise_of_connectedSpace _
  have := CircleProduct.connectedSpace_circleProd W (emptyBordism (empty 1) (empty 1))
  let f : CSig.Hom ⟨circle, W, hc⟩ circleObj :=
    { bordism := cylinder circle
      closed := SolidTorus.torus
      inclIn := j₁ ∘ a₁
      inclBordism := j₁ ∘ a₂
      inclOut := j₂
      isClosedUp := ⟨W, a₁, a₂, j₁, ha, h, rfl, rfl⟩
      bounding := CircleProduct.circleProd W (emptyBordism (empty 1) (empty 1))
      componentwise := isComponentwise_of_connectedSpace _ }
  let g : CSig.Hom ⟨circle, W, hc⟩ circleObj :=
    { bordism := cylinder circle
      closed := SolidTorus.torus
      inclIn := j₁ ∘ a₁
      inclBordism := j₁ ∘ a₂
      inclOut := j₂
      isClosedUp := ⟨W, a₁, a₂, j₁, ha, h, rfl, rfl⟩
      bounding := SolidTorus.solidTorus
      componentwise := isComponentwise_of_connectedSpace _ }
  obtain ⟨l₁, l₂, hl⟩ := TwoBordism.exists_isVerticalGluing_cylinder_right f.bounding
  have hcl : CSig.IsClosedUpBordism (f := f) (g := g) (TwoBordism.cylinder (cylinder circle))
      (TwoBordism.ofClosed (emptyBordism (empty 1) (empty 1))
        (emptyBordism (empty 1) (empty 1)) SolidTorus.ThreeTorus
        SolidTorus.threeTorusOrientation)
      (Prod.map id j₁ ∘ l₁) (Prod.map id j₁ ∘ l₂ ∘ Prod.map id j₁ ∘ Prod.map id a₁)
      (Prod.map id j₁ ∘ l₂ ∘ Prod.map id j₁ ∘ Prod.map id a₂)
      (Prod.map id j₁ ∘ l₂ ∘ Prod.map id j₂) (Prod.map id j₂) :=
    ⟨W, W, TwoBordism.cylinder W, TwoBordism.cylinder SolidTorus.torus, f.bounding,
      a₁, a₂, a₁, a₂, j₁, j₁, Prod.map id a₁, Prod.map id a₂, Prod.map id j₁, Prod.map id j₂,
      l₁, l₂, Prod.map id j₁, TwoGluingSanity.isHorizontalGluing_cylinder ha,
      TwoGluingSanity.isHorizontalGluing_cylinder h, ⟨rfl, rfl, rfl, rfl⟩, hl,
      CircleProduct.isSeamGluing_prodMap h, rfl, rfl, rfl, rfl⟩
  let x : CSig.TwoHom f g :=
    { bordism := TwoBordism.cylinder (cylinder circle)
      closed := TwoBordism.ofClosed (emptyBordism (empty 1) (empty 1))
        (emptyBordism (empty 1) (empty 1)) SolidTorus.ThreeTorus
        SolidTorus.threeTorusOrientation
      inclSource := Prod.map id j₁ ∘ l₁
      inclIn := Prod.map id j₁ ∘ l₂ ∘ Prod.map id j₁ ∘ Prod.map id a₁
      inclBordism := Prod.map id j₁ ∘ l₂ ∘ Prod.map id j₁ ∘ Prod.map id a₂
      inclOut := Prod.map id j₁ ∘ l₂ ∘ Prod.map id j₂
      inclTarget := Prod.map id j₂
      isClosedUp := hcl
      bounding := circleSolidTorusBounding
      componentwise := @isComponentwise_of_connectedSpace _ _ _ _
        (inferInstanceAs (ConnectedSpace SolidTorus.ThreeTorus))
        (inferInstanceAs (PreconnectedSpace SolidTorus.CircleSolidTorus)) _ }
  have e : SolidTorus.Core ≃ₜ Circle :=
    (Manifold.OverHalfSpace.diffeomorph 1 Circle ∞).toHomeomorph.symm
  have hne : Nonempty (TwoBordism.cylinder circleObj.bounding.reverse).carrier :=
    ⟨((⟨0, by simp⟩ : Icc (0 : ℝ) 1), disc.outCollar (Manifold.halfLineMk 0, (1 : Circle)))⟩
  have hne' : Nonempty (TwoBordism.cylinder W).carrier :=
    ⟨((⟨0, by simp⟩ : Icc (0 : ℝ) 1), W.outCollar (Manifold.halfLineMk 0, (1 : Circle)))⟩
  exact ⟨W, hc, f, g, x, hW, rfl, rfl, HEq.rfl, torusHom_spec.1, rfl,
    ⟨e.prodCongr (Homeomorph.refl _)⟩, torusHom_spec.2.2, hcl, threeTorusTwoHom_spec.1,
    range_nonempty _, range_nonempty _, threeTorusTwoHom_spec.2.2⟩

section

variable (X : Type) [TopologicalSpace X] [T2Space X] [CompactSpace X]
  [ChartedSpace (ModelProd (EuclideanHalfSpace 1) (EuclideanHalfSpace (1 + 1))) X]
  [IsManifold ((𝓡∂ 1).prod (𝓡∂ (1 + 1))) ∞ X]
  [BoundarylessManifold ((𝓡∂ 1).prod (𝓡∂ (1 + 1))) X]
  (o : Manifold.Orientation ((𝓡∂ 1).prod (𝓡∂ (1 + 1))) X)

/-- The diffeomorphism of an equivalence need not be the identity: a closed 3-manifold with two
bounding 4-manifolds which are cobordant along an orientation-preserving diffeomorphism `e` of
the 3-manifold gives two equivalent representatives, so the same 2-morphism. -/
theorem closedTwoHom_equiv_of_diffeomorph {W W' : Bounding ((𝓡∂ 1).prod (𝓡∂ (1 + 1))) X o}
    (hW : IsComponentwise fun p : X => W.collar (Manifold.halfLineMk 0, p))
    (hW' : IsComponentwise fun p : X => W'.collar (Manifold.halfLineMk 0, p))
    (e : X ≃ₘ^∞⟮(𝓡∂ 1).prod (𝓡∂ (1 + 1)), (𝓡∂ 1).prod (𝓡∂ (1 + 1))⟯ X) (he : o.Preserves o e)
    (h : W.IsCobordant W' e) :
    (closedTwoHom X o W hW).Equiv (closedTwoHom X o W' hW') :=
  have := isEmpty_cylinder_carrier emptyObj.manifold
  ⟨e, e, ⟨he, 1, one_pos, fun p _ => isEmptyElim p.2, fun p _ => isEmptyElim p.2,
      fun p _ => isEmptyElim p.2, fun p _ => isEmptyElim p.2⟩,
    ⟨he, fun _ => rfl, fun p => isEmptyElim p, fun p => isEmptyElim (α := Empty) p.2,
      fun p => isEmptyElim (α := Empty) p.2, fun p => isEmptyElim p⟩, h⟩

end

/-- The bounding 4-manifold of a 2-morphism counts only up to bordism, and not as it is: there
are two representatives of one 2-morphism with the same bordism, the same closed-up 3-manifold
and bounding 4-manifolds which are not the same.  They are the 3-torus with the 4-manifold
`S¹ × (S¹ × D²)`, whose boundary is identified with the 3-torus in two ways which differ by
the half turn of the first circle.  Both are equivalent to the 3-torus with `S¹ × (S¹ × W)`,
for a surface `W` making the torus with the disc: the first by the identity and the second by
the half turn. -/
theorem exists_mk_eq_mk_of_not_heq_bounding :
    ∃ (A B : CSig.Obj) (f g : CSig.Hom A B) (x y : CSig.TwoHom f g),
      x.bordism = y.bordism ∧ x.closed = y.closed ∧ ¬ HEq x.bounding y.bounding ∧
        CSig.TwoClass.mk x = CSig.TwoClass.mk y := by
  have : ConnectedSpace SolidTorus.torus.carrier := Manifold.TorusOverHalfSpace.connectedSpace
  obtain ⟨W, j₁, j₂, hW, -, h⟩ := exists_isGluing_cap SolidTorus.torus
  have hc₁ : IsComponentwise fun p : SolidTorus.ThreeTorus =>
      (circleProdBounding W).collar (Manifold.halfLineMk 0, p) :=
    @isComponentwise_of_connectedSpace _ _ _ _
      (inferInstanceAs (ConnectedSpace SolidTorus.ThreeTorus))
      (inferInstanceAs (PreconnectedSpace (SolidTorus.Core × (SolidTorus.Core × W.carrier)))) _
  have hc : IsComponentwise fun p : SolidTorus.ThreeTorus =>
      circleSolidTorusBounding.collar (Manifold.halfLineMk 0, p) :=
    @isComponentwise_of_connectedSpace _ _ _ _ _
      (inferInstanceAs (PreconnectedSpace SolidTorus.CircleSolidTorus)) _
  have he := SolidTorus.preserves_threeTorusRotation (-1)
  have hc' : IsComponentwise fun p : SolidTorus.ThreeTorus =>
      (circleSolidTorusBounding.precomp (SolidTorus.threeTorusRotation (-1)) he).collar
        (Manifold.halfLineMk 0, p) :=
    @isComponentwise_of_connectedSpace _ _ _ _ _
      (inferInstanceAs (PreconnectedSpace SolidTorus.CircleSolidTorus)) _
  have h1 := (closedTwoHom_equiv SolidTorus.ThreeTorus SolidTorus.threeTorusOrientation hc₁ hc
    (isCobordant_circleProdBounding h)).2
  have h2 := (mk_eq_mk_of_equiv (closedTwoHom_equiv_of_diffeomorph SolidTorus.ThreeTorus
    SolidTorus.threeTorusOrientation hc₁ hc' (SolidTorus.threeTorusRotation (-1)).symm
    he.diffeomorph_symm ((isCobordant_circleProdBounding h).precomp _ he))).1
  have hne : (-1 : Circle) ≠ 1 := fun h0 => by
    have h3 := congrArg (fun z : Circle => (z : ℂ)) h0
    norm_num at h3
  exact ⟨emptyObj, emptyObj, emptyHom, emptyHom,
    closedTwoHom SolidTorus.ThreeTorus SolidTorus.threeTorusOrientation circleSolidTorusBounding hc,
    closedTwoHom SolidTorus.ThreeTorus SolidTorus.threeTorusOrientation
      (circleSolidTorusBounding.precomp (SolidTorus.threeTorusRotation (-1)) he) hc', rfl, rfl,
    fun hh => circleSolidTorusBounding.precomp_ne he
      (SolidTorus.threeTorusRotation_ne hne (Classical.arbitrary _)) (eq_of_heq hh).symm,
    h1.symm.trans h2⟩

end Closed

/-! ### The signature of the bounding 4-manifold -/

section OpensInl

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  (M N : Type) [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [TopologicalSpace N] [ChartedSpace H N] [IsManifold I ∞ N]

/-- The first summand of a disjoint union, as an open subset. -/
private def opensInl (M N : Type) [TopologicalSpace M] [TopologicalSpace N] :
    TopologicalSpace.Opens (M ⊕ N) :=
  ⟨range Sum.inl, isOpen_range_inl⟩

/-- The bijection from a manifold to the first summand of a disjoint union. -/
private def opensInlEquiv (M N : Type) [TopologicalSpace M] [TopologicalSpace N] :
    M ≃ opensInl M N :=
  Equiv.ofBijective (fun v => (⟨Sum.inl v, mem_range_self v⟩ : opensInl M N))
    ⟨fun _ _ h => Sum.inl_injective (congrArg Subtype.val h), by
      rintro ⟨_, v, rfl⟩
      exact ⟨v, rfl⟩⟩

/-- The inverse of `opensInlEquiv` is the restriction of a map of the disjoint union. -/
private theorem opensInlEquiv_symm_eq (v : M) :
    ⇑(opensInlEquiv M N).symm =
      fun x : opensInl M N => (Sum.elim id (fun _ => v) : M ⊕ N → M) x.1 := by
  funext x
  obtain ⟨_, w, rfl⟩ := x
  exact (opensInlEquiv M N).symm_apply_apply w

/-- The diffeomorphism from a manifold to the first summand of a disjoint union. -/
private def diffeomorphOpensInl : M ≃ₘ^∞⟮I, I⟯ opensInl M N where
  toEquiv := opensInlEquiv M N
  contMDiff_toFun := fun v => by
    let F : M ⊕ N → opensInl M N :=
      Sum.elim (fun w => ⟨Sum.inl w, mem_range_self w⟩) fun _ => ⟨Sum.inl v, mem_range_self v⟩
    have h0 : (fun x : opensInl M N => F x.1) = id := by
      funext x
      obtain ⟨_, w, rfl⟩ := x
      rfl
    have h1 : ContMDiffAt I I ∞ (fun x : opensInl M N => F x.1)
        ⟨Sum.inl v, mem_range_self v⟩ := by
      rw [h0]
      exact contMDiffAt_id
    have h2 : ContMDiffAt I I ∞ F (Sum.inl v) :=
      (contMDiffAt_subtype_iff (U := opensInl M N) (f := F)
        (x := ⟨Sum.inl v, mem_range_self v⟩)).1 h1
    have h3 : ContMDiff I I ∞ (Sum.inl : M → M ⊕ N) := ContMDiff.inl
    have h4 : ContMDiffAt I I ∞ (F ∘ (Sum.inl : M → M ⊕ N)) v :=
      ContMDiffAt.comp v h2 (h3 v)
    exact h4
  contMDiff_invFun := fun x => by
    obtain ⟨_, v, rfl⟩ := x
    have h1 : ContMDiff I I ∞ (Sum.elim id (fun _ => v) : M ⊕ N → M) :=
      ContMDiff.sumElim contMDiff_id contMDiff_const
    have h2 : ContMDiffAt I I ∞ (⇑(opensInlEquiv M N).symm) ⟨Sum.inl v, mem_range_self v⟩ := by
      rw [opensInlEquiv_symm_eq M N v]
      exact (contMDiffAt_subtype_iff (U := opensInl M N)
        (f := (Sum.elim id (fun _ => v) : M ⊕ N → M))
        (x := ⟨Sum.inl v, mem_range_self v⟩)).2 (h1 (Sum.inl v))
    exact h2

variable {I M N}

set_option maxHeartbeats 2000000 in
/-- The map of a disjoint union which is the identity on the first summand preserves orientation
there. -/
private theorem preservesAt_sumElim_id (a : Manifold.Orientation I M)
    (b : Manifold.Orientation I N) (v : M) :
    (a.sum b).PreservesAt a (Sum.elim id (fun _ => v) : M ⊕ N → M) (Sum.inl v) := by
  have h0 : a.PreservesAt a ((Sum.elim id (fun _ => v) : M ⊕ N → M) ∘ Sum.inl) v :=
    a.preservesAt_id v
  exact (Manifold.Orientation.preservesAt_comp_inl_iff a b a (Sum.elim id fun _ => v) v).mp h0

/-- The diffeomorphism from the first summand of a disjoint union preserves orientation. -/
private theorem preserves_diffeomorphOpensInl_symm (a : Manifold.Orientation I M)
    (b : Manifold.Orientation I N) :
    ((a.sum b).restrictOpens (opensInl M N)).Preserves a (diffeomorphOpensInl I M N).symm := by
  intro x
  obtain ⟨_, v, rfl⟩ := x
  have h1 : ContMDiff I I ∞ (Sum.elim id (fun _ => v) : M ⊕ N → M) :=
    ContMDiff.sumElim contMDiff_id contMDiff_const
  have h2 : ContMDiff I I ∞ (Subtype.val : opensInl M N → M ⊕ N) := contMDiff_subtype_val
  have h3 : ⇑(diffeomorphOpensInl I M N).symm =
      (Sum.elim id (fun _ => v) : M ⊕ N → M) ∘ (Subtype.val : opensInl M N → M ⊕ N) :=
    opensInlEquiv_symm_eq M N v
  rw [h3]
  exact Manifold.Orientation.PreservesAt.comp (f := (Subtype.val : opensInl M N → M ⊕ N))
    (x := ⟨Sum.inl v, mem_range_self v⟩) (preservesAt_sumElim_id a b v)
    ((a.sum b).restrictOpens_preserves (opensInl M N) ⟨Sum.inl v, mem_range_self v⟩)
    (h1.mdifferentiable (by simp) _) (h2.mdifferentiable (by simp) _)

end OpensInl

section Weight

variable {A B : CSig.Obj} {f g : CSig.Hom A B}

/-- **The signature of the bounding 4-manifold is an invariant** of the 2-morphism. -/
theorem isSignature_iff_of_mk_eq_mk {x y : CSig.TwoHom f g}
    (h : CSig.TwoClass.mk x = CSig.TwoClass.mk y) (s : ℤ) :
    Manifold.IsSignature 1 x.bounding.orientation s ↔
      Manifold.IsSignature 1 y.bounding.orientation s := by
  have key : ∀ z : CSig.TwoHom f g, Manifold.IsSignature 1 z.bounding.orientation s ↔
      Manifold.IsSignature 1 (z.bounding.orientation.restrictOpens ⊤) s := fun z =>
    ⟨fun hz => hz.map_diffeomorph _ z.bounding.orientation.preserves_diffeomorphOpensTop rfl,
      fun hz => hz.map_diffeomorph (Manifold.diffeomorphOpensTop
        ((𝓡∂ 1).prod ((𝓡∂ 1).prod (𝓡∂ (1 + 1)))) z.bounding.carrier ∞).symm
        (z.bounding.orientation.restrictOpens_preserves ⊤) rfl⟩
  rw [key, key]
  exact CSig.TwoClass.isSignature_iff_of_mk_eq_mk h

/-- **The bounding 4-manifold counts.**  There are a representative and another bounding 4-manifold
for it with which it is a different 2-morphism, over the same bordism: real projective three-space
bounds connected 4-manifolds of signatures `1` and `-1`. -/
theorem exists_mk_ne_mk_of_bounding :
    ∃ (A B : CSig.Obj) (f g : CSig.Hom A B) (x : CSig.TwoHom f g)
      (W : Bounding ((𝓡∂ 1).prod (𝓡∂ (1 + 1))) x.closed.carrier x.closed.orientation)
      (hW : IsComponentwise fun p : x.closed.carrier => W.collar (Manifold.halfLineMk 0, p)),
      CSig.TwoClass.mk { x with bounding := W, componentwise := hW } ≠ CSig.TwoClass.mk x := by
  obtain ⟨o, W, W', hW, hW', hs, hs'⟩ := SignatureQuadric.exists_bounding
  have hP : ConnectedSpace SignatureQuadric.Projective :=
    inferInstanceAs (ConnectedSpace Skein.RP3.Space)
  refine ⟨_, _, emptyHom, emptyHom, closedTwoHom _ o W (isComponentwise_of_connectedSpace _), W',
    @isComponentwise_of_connectedSpace _ _ _ _ hP _ _, fun h => ?_⟩
  have h1 := (isSignature_iff_of_mk_eq_mk h 1).2 ((hs 1).2 rfl)
  exact absurd ((hs' 1).1 h1) (by decide)

/-- **The signature determines the bounding 4-manifold**, over a bordism whose closed-up 3-manifold
is connected: two bounding 4-manifolds of the same signature give the same 2-morphism.  The
hypothesis `h₄` is Rokhlin's theorem that the signature determines oriented 4-manifolds up to
bordism, assumed in its relative form and not in the form for closed 4-manifolds: two connected
bounding 4-manifolds of one connected 3-manifold which have the same signature are cobordant along
the identity. -/
theorem mk_eq_mk_of_isSignature
    (h₄ : ∀ (P : Type) [TopologicalSpace P]
      [ChartedSpace (ModelProd (EuclideanHalfSpace 1) (EuclideanHalfSpace (1 + 1))) P]
      [IsManifold ((𝓡∂ 1).prod (𝓡∂ (1 + 1))) ∞ P] [ConnectedSpace P]
      (o : Manifold.Orientation ((𝓡∂ 1).prod (𝓡∂ (1 + 1))) P)
      (V V' : Bounding ((𝓡∂ 1).prod (𝓡∂ (1 + 1))) P o) (s : ℤ),
      (IsComponentwise fun p : P => V.collar (Manifold.halfLineMk 0, p)) →
      (IsComponentwise fun p : P => V'.collar (Manifold.halfLineMk 0, p)) →
      Manifold.IsSignature 1 V.orientation s → Manifold.IsSignature 1 V'.orientation s →
      V.IsCobordant V' id)
    (x : CSig.TwoHom f g)
    [ConnectedSpace x.closed.carrier]
    (W : Bounding ((𝓡∂ 1).prod (𝓡∂ (1 + 1))) x.closed.carrier x.closed.orientation)
    (hW : IsComponentwise fun p : x.closed.carrier => W.collar (Manifold.halfLineMk 0, p)) {s : ℤ}
    (hs : Manifold.IsSignature 1 W.orientation s)
    (hx : Manifold.IsSignature 1 x.bounding.orientation s) :
    CSig.TwoClass.mk { x with bounding := W, componentwise := hW } = CSig.TwoClass.mk x := by
  have hc : W.IsCobordant x.bounding id :=
    h₄ x.closed.carrier x.closed.orientation W x.bounding s hW x.componentwise hs hx
  have he : ({ x with bounding := W, componentwise := hW } : CSig.TwoHom f g).Equiv x :=
    ⟨Diffeomorph.refl _ _ _, Diffeomorph.refl _ _ _,
      ⟨fun p => x.bordism.orientation.preservesAt_id p, 1, one_pos,
        fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl⟩,
      ⟨fun p => x.closed.orientation.preservesAt_id p, fun _ => rfl, fun _ => rfl, fun _ => rfl,
        fun _ => rfl, fun _ => rfl⟩, hc⟩
  exact Quot.sound he

/-- **Component by component.**  There are bounding manifolds `W` and `W'` of one 3-manifold such
that `W ⊔ W'` is not cobordant to `W' ⊔ W` along the identity of the two copies of the 3-manifold,
although the two are the same 4-manifold: over each copy the signatures differ. -/
theorem exists_not_isCobordant_sum_sum :
    ∃ (P : Type) (_ : TopologicalSpace P)
      (_ : ChartedSpace (ModelProd (EuclideanHalfSpace 1) (EuclideanHalfSpace (1 + 1))) P)
      (_ : IsManifold ((𝓡∂ 1).prod (𝓡∂ (1 + 1))) ∞ P)
      (o : Manifold.Orientation ((𝓡∂ 1).prod (𝓡∂ (1 + 1))) P)
      (W W' : Bounding ((𝓡∂ 1).prod (𝓡∂ (1 + 1))) P o),
      ¬ (W.sum W').IsCobordant (W'.sum W) id := by
  obtain ⟨o, W, W', -, -, hs, hs'⟩ := SignatureQuadric.exists_bounding
  have key : ∀ (V V' : Bounding ((𝓡∂ 1).prod (𝓡∂ (1 + 1))) SignatureQuadric.Projective o) (s : ℤ),
      Manifold.IsSignature 1 ((V.orientation.sum V'.orientation).restrictOpens
        (opensInl V.carrier V'.carrier)) s ↔
        Manifold.IsSignature 1 V.orientation s := fun V V' s =>
    ⟨fun h => h.map_diffeomorph (diffeomorphOpensInl _ V.carrier V'.carrier).symm
      (preserves_diffeomorphOpensInl_symm V.orientation V'.orientation) rfl,
      fun h => h.map_diffeomorph (diffeomorphOpensInl _ V.carrier V'.carrier).symm.symm
        (preserves_diffeomorphOpensInl_symm V.orientation V'.orientation).diffeomorph_symm rfl⟩
  refine ⟨_, _, _, inferInstance, o, W, W', fun h => ?_⟩
  have h1 := (h.isSignature_iff (by simp) (Homeomorph.refl _)
    (U := opensInl W.carrier W'.carrier)
    (U' := opensInl W'.carrier W.carrier) (s := 1)
    isClosed_range_inl isClosed_range_inl ?_).1 ((key W W' 1).2 ((hs 1).2 rfl))
  · exact absurd ((hs' 1).1 ((key W' W 1).1 h1)) (by decide)
  · rintro (x | x)
    · exact ⟨fun _ => ⟨_, rfl⟩, fun _ => ⟨_, rfl⟩⟩
    · exact ⟨fun ⟨_, h⟩ => absurd h Sum.inl_ne_inr, fun ⟨_, h⟩ => absurd h Sum.inl_ne_inr⟩

end Weight

end BordismB.SignatureSanity

end
