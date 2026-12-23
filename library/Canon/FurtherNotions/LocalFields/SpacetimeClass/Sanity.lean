/-
Tests for classes of spacetimes.
-/
import Canon.Lemmas.LocalFields.SpacetimeClass
import Canon.Lemmas.LocalFields.SpacetimeExamples
import Canon.Lemmas.Manifold.LocalHomeomorph
import Canon.Lemmas.Manifold.SeamDiffeomorph
import Canon.FurtherNotions.LocalFields.SpacetimeClass

/-!
# Tests for classes of spacetimes

* In every class, the spacetime of a bordism from `Y₀` to `Y₁` is compact, and its boundary is the
  disjoint union of `Y₀` and `Y₁`.
* The two pieces of a glued bordism cover it and meet in the closed manifold between them, and three
  bordisms in a row can be glued.
* Examples: all oriented manifolds, among them ones that are not compact; and manifolds with a
  volume, where the volumes of the pieces of a glued bordism add up.
* What fails: a spacetime that is not compact, such as a half-space, is not that of a bordism.
-/

namespace FurtherNotions.SpacetimeClassSanity

open Set SpacetimeClass
open scoped Manifold

universe w

section General

variable {m : ℕ} {𝒢 : SpacetimeClass.{w} m} {Y₀ Y₁ Y₂ Y₃ : 𝒢.Boundary} {X : 𝒢.Bordism Y₀ Y₁}
  {X' : 𝒢.Bordism Y₁ Y₂} {Z : 𝒢.Bordism Y₀ Y₂}

/-- Property. The spacetime of a bordism is compact. -/
theorem compactSpace_spacetime (X : 𝒢.Bordism Y₀ Y₁) :
    CompactSpace (𝒢.carrier (𝒢.spacetime X)) :=
  inferInstance

/-- Fails. A spacetime that is not compact is not that of a bordism. -/
theorem not_exists_bordism (S : 𝒢.Spacetime) [NoncompactSpace (𝒢.carrier S)] :
    ¬ ∃ (Y₀ Y₁ : 𝒢.Boundary) (X : 𝒢.Bordism Y₀ Y₁), 𝒢.spacetime X = S := by
  rintro ⟨Y₀, Y₁, X, rfl⟩
  exact not_compactSpace_iff.2 ‹_› (compactSpace_spacetime X)

/-- Property. The boundary of the spacetime of a bordism from `Y₀` to `Y₁` is the disjoint union of
`Y₀` and `Y₁`: the two inclusions are injective, their images do not meet, and together they are the
boundary. -/
theorem boundary_spacetime (X : 𝒢.Bordism Y₀ Y₁) :
    (𝓡∂ (m + 1)).boundary (𝒢.carrier (𝒢.spacetime X)) = range (inEnd X) ∪ range (outEnd X) ∧
      Disjoint (range (inEnd X)) (range (outEnd X)) ∧
      Function.Injective (inEnd X) ∧ Function.Injective (outEnd X) := by
  let W := 𝒢.bordism X
  let φ := 𝒢.diffeomorph X
  have hi : range (inEnd X) = φ '' range W.inEnd := range_comp φ W.inEnd
  have ho : range (outEnd X) = φ '' range W.outEnd := range_comp φ W.outEnd
  refine ⟨?_, ?_, φ.injective.comp fun x y h => ?_, φ.injective.comp fun x y h => ?_⟩
  · have hb : (𝓡∂ (m + 1)).boundary W.carrier = range W.inEnd ∪ range W.outEnd := by
      rw [W.boundary_eq]
      congr 1 <;> ext w <;> constructor
      · rintro ⟨p, hp, rfl⟩
        exact ⟨p.2, by rw [Manifold.eq_halfLineMk_zero_prod hp]; rfl⟩
      · rintro ⟨y, rfl⟩
        exact ⟨(Manifold.halfLineMk 0, y), by simp [Manifold.halfLineMk], rfl⟩
      · rintro ⟨p, hp, rfl⟩
        exact ⟨p.2, by rw [Manifold.eq_halfLineMk_zero_prod hp]; rfl⟩
      · rintro ⟨y, rfl⟩
        exact ⟨(Manifold.halfLineMk 0, y), by simp [Manifold.halfLineMk], rfl⟩
    rw [hi, ho, ← image_union, ← hb]
    exact (φ.isLocalDiffeomorph.image_boundary (by simp) φ.surjective).symm
  · have h₁ : range W.inEnd ⊆ range W.inCollar := fun _ ⟨x, hx⟩ => ⟨_, hx⟩
    have h₂ : range W.outEnd ⊆ range W.outCollar := fun _ ⟨x, hx⟩ => ⟨_, hx⟩
    rw [hi, ho]
    exact (disjoint_image_iff φ.injective).2 (W.disjoint_range.mono h₁ h₂)
  · exact congrArg Prod.snd (W.injective_inCollar h)
  · exact congrArg Prod.snd (W.injective_outCollar h)

/-- Property. The two pieces of a glued bordism meet exactly in the closed manifold between
them. -/
theorem left_eq_right_iff (g : 𝒢.Gluing X X' Z) (w₁ : (𝒢.bordism X).carrier)
    (w₂ : (𝒢.bordism X').carrier) :
    𝒢.left g w₁ = 𝒢.right g w₂ ↔
      ∃ y, w₁ = (𝒢.bordism X).outEnd y ∧ w₂ = (𝒢.bordism X').inEnd y :=
  (𝒢.isGluing g).eq_iff w₁ w₂

/-- Property. Three bordisms in a row can be glued to one. -/
theorem exists_gluing_gluing (X : 𝒢.Bordism Y₀ Y₁) (X' : 𝒢.Bordism Y₁ Y₂) (X'' : 𝒢.Bordism Y₂ Y₃) :
    ∃ (Z : 𝒢.Bordism Y₀ Y₂) (W : 𝒢.Bordism Y₀ Y₃),
      Nonempty (𝒢.Gluing X X' Z) ∧ Nonempty (𝒢.Gluing Z X'' W) := by
  obtain ⟨Z, hZ⟩ := 𝒢.exists_gluing X X'
  obtain ⟨W, hW⟩ := 𝒢.exists_gluing Z X''
  exact ⟨Z, W, hZ, hW⟩

end General

section Examples

variable (m : ℕ)

/-- Example. All oriented manifolds of dimension `m + 1` with boundary are the spacetimes of a
class, whose boundaries are the closed oriented manifolds and whose bordisms are the oriented
ones. -/
theorem oriented_eq (Y₀ Y₁ : BordismB.ClosedOrientedManifold m) :
    (oriented m).Spacetime = Manifold.OrientedManifold (𝓡∂ (m + 1)) ∧
      (oriented m).Boundary = BordismB.ClosedOrientedManifold m ∧
      (oriented m).Bordism Y₀ Y₁ = BordismB Y₀ Y₁ :=
  ⟨rfl, rfl, rfl⟩

/-- Example. A spacetime need not be compact: the half-space is one in the class of all oriented
manifolds. -/
theorem exists_noncompact_spacetime :
    ∃ X : (oriented m).Spacetime, NoncompactSpace ((oriented m).carrier X) := by
  have : SecondCountableTopology (EuclideanHalfSpace (m + 1)) :=
    inferInstanceAs (SecondCountableTopology {x : EuclideanSpace ℝ (Fin (m + 1)) // 0 ≤ x 0})
  have : T2Space (EuclideanHalfSpace (m + 1)) :=
    inferInstanceAs (T2Space {x : EuclideanSpace ℝ (Fin (m + 1)) // 0 ≤ x 0})
  refine ⟨⟨EuclideanHalfSpace (m + 1),
    .ofModel _ (Module.finBasis ℝ (EuclideanSpace ℝ (Fin (m + 1)))).orientation⟩, ⟨fun h => ?_⟩⟩
  obtain ⟨r, hr⟩ := (Metric.isBounded_iff_subset_closedBall 0).1
    (h.image continuous_subtype_val).isBounded
  let x : EuclideanSpace ℝ (Fin (m + 1)) := (|r| + 1) • EuclideanSpace.single 0 1
  have hx : x ∈ Subtype.val '' (Set.univ : Set (EuclideanHalfSpace (m + 1))) :=
    ⟨⟨x, by simp [x]; positivity⟩, trivial, rfl⟩
  have := mem_closedBall_zero_iff.1 (hr hx)
  simp only [x, norm_smul, PiLp.norm_single, norm_one, mul_one, Real.norm_eq_abs] at this
  rw [abs_of_pos (by positivity)] at this
  linarith [le_abs_self r]

variable {m}

/-- Example. Spacetimes can carry structure, which is part of a gluing: in the class of the
manifolds with a volume, the volume of a glued bordism is the sum of the volumes of its two
pieces. -/
theorem weighted_volume_univ {Y₀ Y₁ Y₂ : Unoriented.BordismB.ClosedManifold m}
    {X : WeightedBordism Y₀ Y₁} {X' : WeightedBordism Y₁ Y₂} {Z : WeightedBordism Y₀ Y₂}
    (g : (weighted m).Gluing X X' Z) :
    Z.volume Set.univ = X.volume Set.univ + X'.volume Set.univ := by
  have h := g.2.2
  rw [h, MeasureTheory.Measure.add_apply,
    MeasureTheory.Measure.map_apply g.2.1.continuous_left.measurable .univ,
    MeasureTheory.Measure.map_apply g.2.1.continuous_right.measurable .univ]
  simp

end Examples

end FurtherNotions.SpacetimeClassSanity
