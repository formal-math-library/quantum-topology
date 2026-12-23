/-
The marking given by curves with points and by one chart for each piece between them.
-/
import Canon.Surface.Marking
import Canon.Lemmas.Surface.HalfTwistModel
import Canon.Lemmas.Surface.PantsModel

/-!
# Markings given by charts

Disjoint curves in the interior with one point on each, and for each piece of the surface cut
along them one chart by the standard pair of pants, determine a standard marking: its seams are
the images of the standard seams under the charts.

## Main definitions

* `BordismPresentation.PantsChartData`: the curves, their points and the charts.
* `BordismPresentation.PantsChartData.marking`: the standard marking they determine.
-/

open scoped Manifold ContDiff
open Set Metric

noncomputable section

namespace BordismPresentation

open Surface

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {S : Type*} [TopologicalSpace S] [ChartedSpace H S]
  [IsManifold I ∞ S] {X : ESurface I S}

/-- Disjoint curves in the interior, a point on each, and a set of charts by the standard pair of
pants, one for each piece of the surface cut along the curves. -/
structure PantsChartData (X : ESurface I S) where
  /-- The curves. -/
  curves : Set (Set S)
  /-- The points of the curves. -/
  points : Set S
  /-- The charts. -/
  charts : Set (ℂ → S)
  finite_curves : curves.Finite
  isSimpleClosedCurve : ∀ c ∈ curves, IsSimpleClosedCurve c
  pairwise_disjoint : curves.Pairwise Disjoint
  disjoint_boundary : ∀ c ∈ curves, Disjoint c (I.boundary S)
  points_subset : points ⊆ ⋃₀ curves
  existsUnique_point : ∀ c ∈ curves, ∃! p, p ∈ points ∧ p ∈ c
  isPieceChart : ∀ φ ∈ charts,
    IsPieceChart X curves (points ∪ X.markedPoints) 2 Planar.pantsHoles φ
  eq_of_inter_nonempty : ∀ φ ∈ charts, ∀ φ' ∈ charts,
    ((φ '' Planar.openHoledDisc 2 Planar.pantsHoles) ∩
      φ' '' Planar.openHoledDisc 2 Planar.pantsHoles).Nonempty → φ = φ'
  cover : ∀ x ∈ (I.boundary S ∪ ⋃₀ curves)ᶜ, ∃ φ ∈ charts,
    x ∈ φ '' Planar.openHoledDisc 2 Planar.pantsHoles

/-- A chart of a piece maps the closed model into the piece, the curves and the boundary. -/
theorem isPieceChart_mapsTo {D : Set (Set S)} {V : Set S} {R : ℝ} {a : Finset ℂ} {φ : ℂ → S}
    (h : IsPieceChart X D V R a φ) {z : ℂ} (hz : z ∈ Planar.holedDisc R a) :
    φ z ∈ φ '' Planar.openHoledDisc R a ∪ (I.boundary S ∪ ⋃₀ D) := by
  by_cases hzo : z ∈ Planar.openHoledDisc R a
  · exact Or.inl (mem_image_of_mem _ hzo)
  obtain ⟨C, hC, hzC⟩ : ∃ C ∈ Planar.circles R a, z ∈ C := by
    simp only [Planar.holedDisc, mem_sdiff, mem_closedBall, mem_iUnion, mem_ball, not_exists,
      not_lt] at hz
    simp only [Planar.openHoledDisc, mem_sdiff, mem_ball, mem_iUnion, mem_closedBall,
      not_and, not_not] at hzo
    rcases hz.1.eq_or_lt with e | e
    · exact ⟨_, mem_insert _ _, e⟩
    obtain ⟨c, hc, hzc⟩ := hzo e
    exact ⟨_, mem_insert_of_mem _ (mem_image_of_mem _ hc), le_antisymm hzc (hz.2 c hc)⟩
  refine Or.inr ((h.2.2.2.2.1 C hC).2.elim (fun e => Or.inr ⟨_, e, mem_image_of_mem φ hzC⟩) ?_)
  rintro ⟨x, hx, e⟩
  exact Or.inl (connectedComponentIn_subset _ _ (e ▸ mem_image_of_mem φ hzC))

namespace PantsChartData

variable (P : PantsChartData X)

/-- The image of a standard seam under a chart meets the piece of that chart and no other. -/
theorem seam_inter {φ φ' : ℂ → S} (hφ : φ ∈ P.charts) (hφ' : φ' ∈ P.charts) {s : Set ℂ}
    (hs : s ∈ Planar.standardSeams) :
    (φ '' s ∩ φ' '' Planar.openHoledDisc 2 Planar.pantsHoles).Nonempty ↔ φ = φ' := by
  obtain ⟨hsub, z, hzs, hz⟩ := PantsModel.seams_subset Planar.isPantsSeams_standardSeams hs
  constructor
  · rintro ⟨_, ⟨w, hw, rfl⟩, hw'⟩
    refine P.eq_of_inter_nonempty φ hφ φ' hφ' ⟨φ w, ?_, hw'⟩
    refine (isPieceChart_mapsTo (P.isPieceChart φ hφ)
      (PantsModel.carrier_eq ▸ hsub hw)).resolve_right ?_
    obtain ⟨x, -, e⟩ := (P.isPieceChart φ' hφ').2.2.1
    exact connectedComponentIn_subset _ _ (e.subset hw')
  · rintro rfl
    exact ⟨φ z, mem_image_of_mem _ hzs, mem_image_of_mem _ (PantsModel.inner_eq ▸ hz)⟩

/-- The seams of the marking of the data: the images of the standard seams under the charts. -/
def seams : Set (Set S) :=
  ⋃ φ ∈ P.charts, (fun s => φ '' s) '' Planar.standardSeams

/-- The seams which meet the piece of a chart are the images of the standard ones under it. -/
theorem seamsIn_seams {φ : ℂ → S} (hφ : φ ∈ P.charts) :
    seamsIn P.seams (φ '' Planar.openHoledDisc 2 Planar.pantsHoles) =
      (fun s => φ '' s) '' Planar.standardSeams := by
  ext A
  simp only [seamsIn, seams, mem_ofPred_eq, mem_iUnion, mem_image, exists_prop]
  constructor
  · rintro ⟨⟨φ', hφ', s, hs, rfl⟩, hne⟩
    obtain rfl := (P.seam_inter hφ' hφ hs).1 hne
    exact ⟨s, hs, rfl⟩
  · rintro ⟨s, hs, rfl⟩
    exact ⟨⟨φ, hφ, s, hs, rfl⟩, (P.seam_inter hφ hφ hs).2 rfl⟩

/-- The marking of the data. -/
def marking : Marking X where
  curves := P.curves
  points := P.points
  seams := P.seams
  finite_curves := P.finite_curves
  isSimpleClosedCurve := P.isSimpleClosedCurve
  pairwise_disjoint := P.pairwise_disjoint
  disjoint_boundary := P.disjoint_boundary
  points_subset := P.points_subset
  existsUnique_point := P.existsUnique_point
  exists_pants x hx := by
    obtain ⟨φ, hφ, hxφ⟩ := P.cover x hx
    exact ⟨φ, Planar.standardSeams, P.isPieceChart φ hφ, hxφ, Planar.isPantsSeams_standardSeams,
      P.seamsIn_seams hφ⟩
  seam_meets A hA := by
    simp only [seams, mem_iUnion, mem_image, exists_prop] at hA
    obtain ⟨φ, hφ, s, hs, rfl⟩ := hA
    obtain ⟨q, hq, hq'⟩ := (P.seam_inter hφ hφ hs).2 rfl
    obtain ⟨x, -, e⟩ := (P.isPieceChart φ hφ).2.2.1
    exact ⟨q, hq, connectedComponentIn_subset _ _ (e.subset hq')⟩

/-- Every chart of the data is a standard chart of the marking. -/
theorem isStandardChart {φ : ℂ → S} (hφ : φ ∈ P.charts) : P.marking.IsStandardChart φ :=
  ⟨P.isPieceChart φ hφ, P.seamsIn_seams hφ⟩

/-- The marking of the data is standard. -/
theorem isStandard : P.marking.IsStandard := fun x hx => by
  obtain ⟨φ, hφ, hxφ⟩ := P.cover x hx
  exact ⟨φ, P.isStandardChart hφ, hxφ⟩

end PantsChartData

end BordismPresentation
