/-
Small surfaces on which the standard values of the generators are tested.
-/
import Canon.Bordism.Glue
import Canon.Bordism.Monoidal
import Canon.Bordism.TwoDim
import Canon.Lemmas.Bordism.Oriented.TwoClassAssoc
import Canon.Lemmas.Manifold.InteriorInfinite

/-!
# Small surfaces

* `closedSphere`: two discs glued along their circle, a closed surface.
* `twoDiscs`, `swapDiscs`: two discs, and their exchange as a map from the two reversed discs.
* `emptySurface`: the cylinder over the empty manifold.
* `bend`, `bendDouble`: the product of the disc with a segment, bent so that only the two ends of
  each segment over the circle meet, and the two copies of the disc at its ends.
-/

open BordismB

open scoped Manifold ContDiff

noncomputable section

namespace BordismPresentation.GeneratorsWitnesses

/-- The closed surface made of a disc and the disc read backwards. -/
def closedSphere : BordismB (ClosedOrientedManifold.empty 1) (ClosedOrientedManifold.empty 1) :=
  glue disc cap

instance : Nonempty closedSphere.carrier :=
  ⟨glueL disc cap (disc.outCollar (Manifold.halfLineMk 0, (1 : Circle)))⟩

/-- Two discs, from the empty manifold to two circles. -/
def twoDiscs : BordismB ((ClosedOrientedManifold.empty 1).sum (ClosedOrientedManifold.empty 1))
    (circle.sum circle) :=
  BordismB.sum disc disc

instance :
    IsEmpty ((ClosedOrientedManifold.empty 1).sum (ClosedOrientedManifold.empty 1)).carrier :=
  inferInstanceAs (IsEmpty ((ClosedOrientedManifold.empty 1).carrier ⊕
    (ClosedOrientedManifold.empty 1).carrier))

/-- The exchange of two discs, from the two reversed discs to the two discs. -/
def swapDiscs :
    twoDiscs.reverse.carrier ≃ₘ^∞⟮𝓡∂ (1 + 1), 𝓡∂ (1 + 1)⟯ twoDiscs.carrier :=
  Diffeomorph.sumComm (𝓡∂ (1 + 1)) disc.carrier ∞ disc.carrier

/-- The cylinder over the empty manifold. -/
def emptySurface : BordismB (ClosedOrientedManifold.empty 1) (ClosedOrientedManifold.empty 1) :=
  cylinder (ClosedOrientedManifold.empty 1)

instance : IsEmpty emptySurface.carrier :=
  ⟨fun p => (cylinderDiffeomorph (ClosedOrientedManifold.empty 1) p).2.elim⟩

/-- A standard model of the disc. -/
def discModel : disc.carrier → ℂ :=
  Classical.choose (Classical.choose_spec exists_isStandardDisc)

/-- The model `discModel` is standard. -/
theorem isStandardDisc_discModel : IsStandardDisc disc discModel :=
  Classical.choose_spec (Classical.choose_spec exists_isStandardDisc)

/-- The points of the model of the disc on the unit circle are the points of the outgoing end. -/
theorem exists_outCollar_of_norm_discModel {p : disc.carrier} (hp : ‖discModel p‖ = 1) :
    ∃ y, p = disc.outCollar (Manifold.halfLineMk 0, y) := by
  obtain ⟨he, -, hc⟩ := isStandardDisc_discModel
  let w : Circle := ⟨discModel p, mem_sphere_zero_iff_norm.2 hp⟩
  refine ⟨w, he.1 ?_⟩
  refine Eq.trans ?_ (hc (Manifold.halfLineMk 0, w)).symm
  simp [Manifold.halfLineMk, w]

/-- The outgoing end of the disc lies on the unit circle of its model. -/
theorem norm_discModel_outCollar (y : circle.carrier) :
    ‖discModel (disc.outCollar (Manifold.halfLineMk 0, y))‖ = 1 := by
  refine (congrArg norm (isStandardDisc_discModel.2.2 (Manifold.halfLineMk 0, y))).trans ?_
  simp [Manifold.halfLineMk]
  exact Circle.norm_coe (y : Circle)

/-- The distance of a point of the disc from the boundary in the model. -/
def depth (p : disc.carrier) : ℝ := 1 - ‖discModel p‖

/-- The product of the disc with the segment `[-1, 2]`, bent: over the circle the segments are
folded in half, and nowhere else do two points meet. -/
def bend (z : ℝ × disc.carrier) : (ℝ × ℝ) × disc.carrier :=
  ((depth z.2 * (z.1 - 1 / 2), (z.1 - 1 / 2) ^ 2), z.2)

/-- The bend is continuous. -/
theorem continuous_bend : Continuous bend := by
  have h : Continuous depth :=
    continuous_const.sub isStandardDisc_discModel.1.2.1.continuous.norm
  unfold bend
  fun_prop

/-- Inside the disc the bend is injective. -/
theorem injOn_bend :
    Set.InjOn bend (Set.Ioo (-1) 2 ×ˢ (𝓡∂ (1 + 1)).interior disc.carrier) := by
  rintro ⟨u, p⟩ ⟨-, hp⟩ ⟨v, q⟩ - h
  obtain ⟨h, hpq⟩ := Prod.mk.injEq .. ▸ h
  have h₁ := congrArg Prod.fst h
  simp only at hpq h₁
  subst hpq
  have hd : depth p ≠ 0 := fun hd => by
    obtain ⟨y, rfl⟩ := exists_outCollar_of_norm_discModel (p := p) (by
      unfold depth at hd; linarith)
    have hb : disc.outCollar (Manifold.halfLineMk 0, y) ∈ (𝓡∂ (1 + 1)).boundary disc.carrier := by
      rw [disc.boundary_eq]
      exact Or.inr ⟨_, by simp [Manifold.halfLineMk], rfl⟩
    exact ((𝓡∂ (1 + 1)).isBoundaryPoint_iff_not_isInteriorPoint _).1 hb hp
  exact Prod.ext (sub_left_inj.1 (mul_left_cancel₀ hd h₁)) rfl

open scoped Classical in
/-- The two copies of the disc at the ends of the bent product, as one map of the closed surface
made of the disc and its reverse. -/
def bendDouble (x : (glue disc disc.reverse).carrier) : (ℝ × ℝ) × disc.carrier :=
  if h : ∃ p, glueL disc disc.reverse p = x then bend (-1, h.choose)
  else if h : ∃ q, glueR disc disc.reverse q = x then bend (2, h.choose)
  else bend (0, Classical.choice ⟨disc.outCollar (Manifold.halfLineMk 0, (1 : Circle))⟩)

/-- On the disc the double is the copy at `-1`. -/
theorem bendDouble_glueL (p : disc.carrier) :
    bendDouble (glueL disc disc.reverse p) = bend (-1, p) := by
  have h : ∃ p', glueL disc disc.reverse p' = glueL disc disc.reverse p := ⟨p, rfl⟩
  rw [bendDouble, dif_pos h, (isGluing_glueL_glueR disc disc.reverse).2.1.1 h.choose_spec]

/-- On the reversed disc the double is the copy at `2`. -/
theorem bendDouble_glueR (q : disc.carrier) :
    bendDouble (glueR disc disc.reverse q) = bend (2, q) := by
  have hg := isGluing_glueL_glueR disc disc.reverse
  by_cases h : ∃ p, glueL disc disc.reverse p = glueR disc disc.reverse q
  · rw [bendDouble, dif_pos h]
    obtain ⟨y, hy, hy'⟩ := (hg.2.2.1.2 _ _).1 h.choose_spec
    rw [hy, hy']
    have hd : depth (disc.outCollar (Manifold.halfLineMk 0, y)) = 0 := by
      exact (congrArg (fun t => 1 - t) (norm_discModel_outCollar y)).trans (sub_self 1)
    change bend (-1, disc.outCollar (Manifold.halfLineMk 0, y)) =
      bend (2, disc.outCollar (Manifold.halfLineMk 0, y))
    simp only [bend, hd]
    norm_num
  · have h' : ∃ q', glueR disc disc.reverse q' = glueR disc disc.reverse q := ⟨q, rfl⟩
    rw [bendDouble, dif_neg h, dif_pos h', hg.2.1.2 h'.choose_spec]

end BordismPresentation.GeneratorsWitnesses
