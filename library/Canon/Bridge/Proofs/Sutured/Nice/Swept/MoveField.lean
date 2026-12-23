/-
The diagram of a changed field, and normal position over it.
-/
import Canon.Bridge.Proofs.Sutured.Nice.Swept.Congr
import Canon.Lemmas.Sutured.Decomposition.Adapted
import Canon.Lemmas.Sutured.Moves.IsotopedDiagram

/-!
# The diagram of a changed field

A gradient-like field with a height that agrees with that of a diagram near its surface, whose
traces are given crossed families of circles, is the field of a diagram with the same surface.  A
decomposing surface in normal position over the old diagram is in normal position over the new one
when the two fields have the same trajectory points and the same curves on it and the new circles
miss the same edges.  In particular the old circles may be moved by two diffeomorphisms of compact
support, with the height kept.

## Main definitions

* `Sutured.Nice.CircleChange D`: such a field, height and circles.
* `Sutured.Nice.CircleChange.diagram`: the diagram.
* `Sutured.Nice.FieldMove D`: a field with two diffeomorphisms that move the circles.

## Main results

* `Sutured.Nice.CircleChange.isAdaptedTo`.
-/

open scoped Manifold ContDiff Topology
open Set Filter Function
open Manifold3 (circleSet)

noncomputable section

namespace Sutured.Nice

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M] [T2Space M] {o : Manifold.Orientation (𝓡∂ 3) M}
  {γ : SuturedManifold o}

/-- A field and a height with the middle level of a diagram whose traces are given crossed
families of circles of its surface. -/
structure CircleChange (D : BalancedDiagram γ) where
  /-- The field. -/
  field : ∀ q : M, TangentSpace (𝓡∂ 3) q
  /-- The height. -/
  height : M → ℝ
  /-- The circles: the lower for `false`, the upper for `true`. -/
  circles : Bool → Fin D.size → Circle → D.Surface
  /-- They are smoothly embedded. -/
  isSmoothEmbedding : ∀ c i, Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ (circles c i)
  /-- The field is gradient-like. -/
  isGradientLike : IsGradientLike γ field height D.lowerZero D.upperZero
  /-- Near the level zero the height is that of the diagram. -/
  height_eventuallyEq : ∀ q, D.height q = 0 → height =ᶠ[𝓝 q] D.height
  /-- There are no other zeros of the height. -/
  height_eq_zero : ∀ q, height q = 0 → D.height q = 0
  /-- The field is that of the diagram on the surface. -/
  field_inclusion : ∀ z, field (D.inclusion z) = D.field (D.inclusion z)
  /-- The traces of the zeros of index one are the lower circles. -/
  trace_lower : ∀ i, D.inclusion '' range (circles false i) =
    ascendingTrace field height (D.lowerZero i)
  /-- The traces of the zeros of index two are the upper circles. -/
  trace_upper : ∀ j, D.inclusion '' range (circles true j) =
    ascendingTrace (fun q => -field q) (fun q => -height q) (D.upperZero j)
  /-- The families cross. -/
  crosses : HeegaardFloer.CurveFamily.Crosses (circles false) (circles true)
  /-- The regions left by a family reach the boundary. -/
  reaches : ∀ c, ∀ p ∉ circleSet (circles c),
    (closure (D.inclusion '' connectedComponentIn (circleSet (circles c))ᶜ p) ∩
      (𝓡∂ 3).boundary M).Nonempty

namespace CircleChange

variable {D : BalancedDiagram γ} (m : CircleChange D)

/-- The level of the new height is that of the diagram. -/
theorem height_eq_zero_iff (q : M) : m.height q = 0 ↔ D.height q = 0 :=
  ⟨m.height_eq_zero q, fun h => (m.height_eventuallyEq q h).self_of_nhds.trans h⟩

/-- The diagram of the change. -/
@[reducible]
def diagram : BalancedDiagram γ :=
  { D with
    lower := m.circles false
    upper := m.circles true
    field := m.field
    height := m.height
    isGradientLike := m.isGradientLike
    range_inclusion := D.range_inclusion.trans
      (Set.ext fun q => and_congr_right fun _ => (m.height_eq_zero_iff q).symm)
    positive := fun z => by rw [m.field_inclusion]; exact D.positive z
    lower_isSmoothEmbedding := m.isSmoothEmbedding false
    upper_isSmoothEmbedding := m.isSmoothEmbedding true
    range_lower := fun i => by
      rw [m.trace_lower i, D.range_inclusion]
      exact Set.ext fun q => by
        simp only [ascendingTrace, mem_ofPred_eq, m.height_eq_zero_iff, and_assoc]
    range_upper := fun j => by
      rw [m.trace_upper j, D.range_inclusion]
      exact Set.ext fun q => mem_ascendingTrace_neg.trans (by
        simp only [mem_ofPred_eq, m.height_eq_zero_iff, and_assoc])
    transverse := fun i j s t hst => m.crosses i j s t hst
    lower_reaches := m.reaches false
    upper_reaches := m.reaches true }

variable {C : SurfaceCut D.Surface} {S : DecomposingSurface γ}

/-- **Normal position over the new diagram.** -/
theorem isAdaptedTo (ha : D.IsAdaptedTo C S)
    (hpath : ∀ (p : D.Surface) (t : ℝ) (q : M), q ∈ S.carrier →
      ((t, q) ∈ m.diagram.trajectory p ↔ (t, q) ∈ D.trajectory p))
    (hcurve : ∀ (c : ℝ → M) (a b : ℝ), c a ∈ S.carrier → c b ∈ S.carrier →
      (IsMIntegralCurveOn c m.field (Icc a b) ↔ IsMIntegralCurveOn c D.field (Icc a b)))
    (hfield : ∀ q ∈ S.carrier, m.field q = D.field q)
    (hlower : ∀ k, Disjoint (range (m.circles false k)) C.edgeB)
    (hupper : ∀ k, Disjoint (range (m.circles true k)) C.edgeA) :
    m.diagram.IsAdaptedTo C S where
  frontier_eq := ha.frontier_eq
  closure_interior := ha.closure_interior
  disjoint_lower := hlower
  disjoint_upper := hupper
  nonempty_boundary := ha.nonempty_boundary
  exists_trajectory q hq := by
    obtain ⟨p, hp, t, ht⟩ := ha.exists_trajectory q hq
    exact ⟨p, hp, t, (hpath p t q hq.1).2 ht⟩
  existsUnique_crossing p hp := by
    obtain ⟨⟨t, q⟩, ⟨ht, hq⟩, hu⟩ := ha.existsUnique_crossing p hp
    refine ⟨(t, q), ⟨(hpath p t q hq.1).2 ht, hq⟩, ?_⟩
    rintro ⟨t', q'⟩ ⟨ht', hq'⟩
    exact hu (t', q') ⟨(hpath p t' q' hq'.1).1 ht', hq'⟩
  positive x p hp t ht hx := by
    have hmem : S.tube (x, 0) ∈ S.carrier := ⟨(x, 0), rfl, rfl⟩
    obtain ⟨a, ha0, hav⟩ := ha.positive x p hp t ((hpath p t _ hmem).1 ht) hx
    exact ⟨a, ha0, hav.trans (hfield _ hmem).symm⟩
  ends_edgeA p hp := by
    obtain ⟨⟨t, q⟩, hat, hpos, hq⟩ := ha.ends_edgeA p hp
    exact ⟨(t, q), (hpath p t q hq.1).2 hat, hpos, hq⟩
  begins_edgeB p hp := by
    obtain ⟨⟨t, q⟩, hat, hneg, hq⟩ := ha.begins_edgeB p hp
    exact ⟨(t, q), (hpath p t q hq.1).2 hat, hneg, hq⟩
  eq_of_mem_carrier c a b hab hc hca hcb :=
    ha.eq_of_mem_carrier c a b hab ((hcurve c a b hca hcb).1 hc) hca hcb
  edge_reaches := ha.edge_reaches
  edge_smooth E hE q hq := by
    obtain ⟨O, φ, v, hO, hqO, hφ, hiff, hv, hb, hpos⟩ := ha.edge_smooth E hE q hq
    refine ⟨O, φ, v, hO, hqO, hφ, hiff, ?_, hb, hpos⟩
    have hq0 : D.height q = 0 := closure_minimal
      (by rintro _ ⟨p, -, rfl⟩; exact (D.range_inclusion.subset (mem_range_self p)).2)
      (isClosed_eq D.isGradientLike.2.1.continuous continuous_const) hq
    rw [show m.diagram.height = m.height from rfl, (m.height_eventuallyEq q hq0).mfderiv_eq]
    exact hv

end CircleChange

/-- A field that follows two diffeomorphisms of compact support of the surface of a diagram, one
for each family of circles, leaving the families crossed. -/
structure FieldMove (D : BalancedDiagram γ) where
  /-- The field. -/
  field : ∀ q : M, TangentSpace (𝓡∂ 3) q
  /-- How each family moves: the lower for `false`, the upper for `true`. -/
  move : Bool → D.Surface ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ D.Surface
  /-- A compact set that carries the moves. -/
  support : Set D.Surface
  /-- It is compact. -/
  isCompact_support : IsCompact support
  /-- Outside it nothing moves. -/
  move_eq : ∀ c, ∀ y ∉ support, move c y = y
  /-- The field is gradient-like. -/
  isGradientLike : IsGradientLike γ field D.height D.lowerZero D.upperZero
  /-- It is the field of the diagram on the surface. -/
  field_inclusion : ∀ z, field (D.inclusion z) = D.field (D.inclusion z)
  /-- The traces of the zeros of index one are moved. -/
  trace_lower : ∀ i, ascendingTrace field D.height (D.lowerZero i) =
    D.inclusion '' (move false '' (D.inclusion ⁻¹'
      ascendingTrace D.field D.height (D.lowerZero i)))
  /-- The traces of the zeros of index two are moved. -/
  trace_upper : ∀ j, ascendingTrace (fun q => -field q) (fun q => -D.height q) (D.upperZero j) =
    D.inclusion '' (move true '' (D.inclusion ⁻¹'
      ascendingTrace (fun q => -D.field q) (fun q => -D.height q) (D.upperZero j)))
  /-- The moved families cross. -/
  crosses : HeegaardFloer.CurveFamily.Crosses (fun i => move false ∘ D.lower i)
    (fun j => move true ∘ D.upper j)

namespace FieldMove

variable {D : BalancedDiagram γ} (m : FieldMove D)

/-- The change of circles of a move. -/
@[reducible]
def toCircleChange : CircleChange D where
  field := m.field
  height := D.height
  circles b i := m.move b ∘ (bif b then D.upper else D.lower) i
  isSmoothEmbedding b i := by
    cases b
    exacts [(D.lower_isSmoothEmbedding i).diffeomorph_comp (m.move false),
      (D.upper_isSmoothEmbedding i).diffeomorph_comp (m.move true)]
  isGradientLike := m.isGradientLike
  height_eventuallyEq _ _ := EventuallyEq.rfl
  height_eq_zero _ h := h
  field_inclusion := m.field_inclusion
  trace_lower i := by
    have h : D.inclusion '' range (D.lower i) =
        ascendingTrace D.field D.height (D.lowerZero i) := by
      rw [D.range_lower, D.range_inclusion]
      exact Set.ext fun q => and_assoc
    rw [m.trace_lower, ← h, preimage_image_eq _ D.isEmbedding.injective]
    simp only [cond_false, range_comp]
  trace_upper j := by
    have h : D.inclusion '' range (D.upper j) =
        ascendingTrace (fun q => -D.field q) (fun q => -D.height q) (D.upperZero j) := by
      rw [D.range_upper, D.range_inclusion]
      exact Set.ext fun q => and_assoc.trans mem_ascendingTrace_neg.symm
    rw [m.trace_upper, ← h, preimage_image_eq _ D.isEmbedding.injective]
    simp only [cond_true, range_comp]
  crosses := m.crosses
  reaches b p hp := by
    cases b
    exacts [D.reaches_diffeomorph D.lower D.lower_reaches m.isCompact_support (m.move false)
      (m.move_eq false) hp, D.reaches_diffeomorph D.upper D.upper_reaches m.isCompact_support
      (m.move true) (m.move_eq true) hp]

/-- The diagram of the field. -/
@[reducible]
def diagram : BalancedDiagram γ := m.toCircleChange.diagram

end FieldMove

end Sutured.Nice
