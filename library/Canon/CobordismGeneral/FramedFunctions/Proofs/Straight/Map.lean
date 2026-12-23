import Canon.CobordismGeneral.Generation.Proofs.Classes.Labelled
import Canon.CobordismLow.Structured.Proofs.Generic.MoveFamily
import Canon.CobordismLow.Structured.Proofs.Opens.Fields
import Canon.Other.Proofs.Lemmas.HigherCategory.Bordism.FibrewiseInverse
import Canon.Other.Proofs.Lemmas.HigherCategory.Bordism.GraphSubmanifold
import Canon.Other.Proofs.Lemmas.HigherCategory.Bordism.InclChart

/-!
# Straight maps of families with frames

A map of the coordinates of a family over the parameters is straight on an open set when, along the
members there, its differential takes the frame to the coordinate vectors.  So on each member it is
a local chart in which the frame is the coordinate frame.

## Main definitions

* `CobordismGeneral.FramedFunctions.FrameReading`: a frame read off the values of a kind of field.
* `CobordismGeneral.FramedFunctions.labelReading`: the frame of a labelled frame.
* `CobordismGeneral.FramedFunctions.frameVector`: its vectors in coordinates.
* `CobordismGeneral.FramedFunctions.IsStraightMap`: the straight maps.

## Main results

* `CobordismGeneral.FramedFunctions.span_frameVector`: the vectors span the tangent spaces.
* `CobordismGeneral.FramedFunctions.IsStraightMap.eq_frameVector`: a tangent vector is determined
  by its image.
-/

open CategoryTheory Set Filter Canon.Bordism
open CobordismLow.Generic (IsChartBound)
open CobordismLow.Opens (value)
open scoped Topology ContDiff

noncomputable section

namespace CobordismGeneral.FramedFunctions

variable {n m N : ℕ} {k : Fin n → ℕ} {b : SimplexCategory} {D : FieldType n}

/-- The first `N` coordinates and the `n` times. -/
abbrev Coords (n N : ℕ) : Type := (Fin N → ℝ) × (Fin n → ℝ)

/-- A frame read continuously off the values of a kind of field, and moved with them. -/
structure FrameReading (D : FieldType n) where
  /-- The frame of a value. -/
  frame : D.Value → Fin n → Ambient n
  /-- It depends continuously on the value. -/
  continuous_frame : Continuous frame
  /-- It frames the subspace at which the value is admissible. -/
  isAdmissible : ∀ {W v}, D.IsAdmissible W v → (frameType n n).IsAdmissible W (frame v)
  /-- It moves with the value. -/
  frame_map : ∀ L v, frame (D.map L v) = L ∘ frame v

/-- The frame of a labelled frame. -/
def labelReading (L : Type) [TopologicalSpace L] : FrameReading (labelType n L) where
  frame v := v.1
  continuous_frame := continuous_fst
  isAdmissible h := h
  frame_map _ _ := rfl

variable (R : FrameReading D) (x : StructuredFamily (fieldStructure D) m k b)

/-- A vector of the frame at a point, in the first coordinates. -/
def frameVector (N : ℕ) (p : x.family.total) (i : Fin n) : Coords n N :=
  projLinear n N (R.frame (value x p) i)

variable {R x}

/-- The vectors of the frame depend continuously on the point. -/
theorem continuous_frameVector (i : Fin n) : Continuous fun p ↦ frameVector R x N p i :=
  (projLinear n N).continuous.comp ((continuous_apply i).comp
    (R.continuous_frame.comp (x.str : TangentField D x.family.total).continuous_value))

variable (hN : IsChartBound x.family N) {q : Coords n N × Canon.TopologicalSimplex b.len}
  (hq : inclPoint N q ∈ x.family.total)

include hN

/-- The coordinates of a vector of the frame include as the vector. -/
theorem inclLinear_frameVector (i : Fin n) :
    inclLinear n N (frameVector R x N ⟨_, hq⟩ i) = R.frame (value x ⟨_, hq⟩) i := by
  have h := (R.isAdmissible
    ((x.str : TangentField D x.family.total).isAdmissible ⟨_, hq⟩)).2 i
  rw [verticalTangent_inclPoint hN.zero] at h
  obtain ⟨u, -, hu⟩ := h
  change inclLinear n N u = _ at hu
  rw [frameVector, ← hu, projLinear_inclLinear]

/-- The vectors of the frame are independent in coordinates. -/
theorem linearIndependent_frameVector :
    LinearIndependent ℝ (frameVector R x N ⟨_, hq⟩) := by
  refine LinearIndependent.of_comp (inclLinear n N).toLinearMap ?_
  rw [show (inclLinear n N).toLinearMap ∘ frameVector R x N ⟨_, hq⟩ = R.frame (value x ⟨_, hq⟩) from
    funext fun i ↦ inclLinear_frameVector hN hq i]
  exact (R.isAdmissible ((x.str : TangentField D x.family.total).isAdmissible ⟨_, hq⟩)).1

/-- **The frame spans the tangent space of the member**, in coordinates. -/
theorem span_frameVector :
    Submodule.span ℝ (range (frameVector R x N ⟨_, hq⟩)) =
      Submodule.span ℝ (tangentConeAt ℝ {v | (v, q.2) ∈ inclPoint N ⁻¹' x.family.total} q.1) := by
  have hinj : Function.Injective (inclLinear n N).toLinearMap :=
    Function.LeftInverse.injective projLinear_inclLinear
  refine Submodule.map_injective_of_injective hinj ?_
  rw [← verticalTangent_inclPoint hN.zero, Submodule.map_span, ← range_comp,
    show (inclLinear n N).toLinearMap ∘ frameVector R x N ⟨_, hq⟩ = R.frame (value x ⟨_, hq⟩) from
      funext fun i ↦ inclLinear_frameVector hN hq i]
  obtain ⟨h₁, h₂⟩ :=
    R.isAdmissible ((x.str : TangentField D x.family.total).isAdmissible ⟨_, hq⟩)
  obtain ⟨hd, hfin⟩ := x.family.finrank_verticalTangent_total hq
  exact Submodule.eq_of_le_of_finrank_eq (Submodule.span_le.2 (range_subset_iff.2 h₂))
    ((finrank_span_eq_card h₁).trans ((Fintype.card_fin n).trans hd.symm))

omit hN

variable (R x) in
/-- On an open set of coordinates a map is straight when, along the members, its differential
takes the frame to the coordinate vectors. -/
structure IsStraightMap (W : Set (Coords n N × Canon.TopologicalSimplex b.len))
    (ξ : Coords n N × Canon.TopologicalSimplex b.len → Fin n → ℝ) : Prop where
  /-- The domain is open. -/
  isOpen : IsOpen W
  /-- The map is smooth along fibres. -/
  smooth : IsSmoothAlongFibres ξ W
  /-- The frame goes to the coordinate vectors. -/
  fibreDeriv_frame : ∀ q ∈ W, ∀ (h : inclPoint N q ∈ x.family.total) (i : Fin n),
    fibreDeriv ξ q (frameVector R x N ⟨_, h⟩ i) = Pi.single i 1

variable {W : Set (Coords n N × Canon.TopologicalSimplex b.len)}
  {ξ : Coords n N × Canon.TopologicalSimplex b.len → Fin n → ℝ}

/-- The differential of a straight map on a combination of the frame gives its coefficients. -/
theorem IsStraightMap.fibreDeriv_sum (hξ : IsStraightMap R x W ξ) (hqW : q ∈ W) (a : Fin n → ℝ) :
    fibreDeriv ξ q (∑ i, a i • frameVector R x N ⟨_, hq⟩ i) = a := by
  simp only [map_sum, map_smul, hξ.fibreDeriv_frame q hqW hq]
  funext j
  simp [Finset.sum_apply, Pi.single_apply]

include hN

/-- **A tangent vector is determined by its image** under a straight map. -/
theorem IsStraightMap.eq_frameVector (hξ : IsStraightMap R x W ξ) (hqW : q ∈ W) {v : Coords n N}
    (hv : v ∈ Submodule.span ℝ
      (tangentConeAt ℝ {v | (v, q.2) ∈ inclPoint N ⁻¹' x.family.total} q.1)) :
    v = ∑ i, fibreDeriv ξ q v i • frameVector R x N ⟨_, hq⟩ i := by
  rw [← span_frameVector hN hq (R := R), Submodule.mem_span_range_iff_exists_fun] at hv
  obtain ⟨a, rfl⟩ := hv
  rw [hξ.fibreDeriv_sum hq hqW]

end CobordismGeneral.FramedFunctions
