/-
The curves, points and seams of a marking read in the model disc.
-/
import Canon.Lemmas.BordismPresentation.GenusZero.ModelBoundary
import Canon.Lemmas.Surface.Curve

/-!
# Markings read in the model

In a parametrisation of a surface by the model disc, the curves of a marking together with the
outer circle, the circles of the holes, the distinguished points and the seams are subsets of the
plane.

## Main definitions

* `BordismPresentation.GenusZero.pullSet`, `nodeCurves`, `holeCircles`, `distinguished`.
* `BordismPresentation.GenusZero.IsPieceMap`: a homeomorphism of the plane which carries the
  standard pair of pants onto the piece of a marking just inside a curve.
-/

open scoped Manifold ContDiff
open Metric Set Surface

noncomputable section

namespace BordismPresentation.GenusZero

/-- The circles of the holes of the model. -/
def holeCircles (k : ℕ) : Set (Set ℂ) :=
  (fun i => sphere (holeCentre k i) (1 / 2)) '' Iio k

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S]
  {X : ESurface I S} {k : ℕ} {Φ : ℂ → S} {M : Marking X} {K : Set ℂ}

/-- The points of the model over a set of the surface. -/
def pullSet (k : ℕ) (Φ : ℂ → S) (A : Set S) : Set ℂ :=
  modelDisc k ∩ Φ ⁻¹' A

/-- The curves of the marking read in the model, and the outer circle. -/
def nodeCurves (k : ℕ) (Φ : ℂ → S) (M : Marking X) : Set (Set ℂ) :=
  insert (sphere 0 (nodeRadius k)) (pullSet k Φ '' M.curves)

/-- The distinguished points of the marking and of the boundary, read in the model. -/
def distinguished (k : ℕ) (Φ : ℂ → S) (M : Marking X) : Set ℂ :=
  pullSet k Φ (M.points ∪ X.markedPoints)

/-- The homeomorphism `T` of the plane carries the standard pair of pants onto the piece of the
marking just inside `J`: circles to circles, lowest points to distinguished points, seams to
seams, and everything else inside `J` lies in one of the discs bounded by the two small
circles. -/
structure IsPieceMap (k : ℕ) (Φ : ℂ → S) (M : Marking X) (J : Set ℂ) (T : ℂ ≃ₜ ℂ) : Prop where
  /-- It preserves orientation. -/
  preserves : ∀ z, IsOrientationPreservingAt T z
  /-- The outer circle goes onto `J`. -/
  image_outer : T '' sphere 0 2 = J
  /-- The small circles go onto curves or circles of holes. -/
  image_inner : ∀ c ∈ Planar.pantsHoles,
    T '' sphere c (1 / 2) ∈ nodeCurves k Φ M ∪ holeCircles k
  /-- The lowest points go to distinguished points. -/
  mapsTo_vertices : MapsTo T (Planar.vertices 2 Planar.pantsHoles) (distinguished k Φ M)
  /-- The standard seams go to seams. -/
  image_seam : ∀ A ∈ Planar.standardSeams, T '' A ∈ pullSet k Φ '' M.seams
  /-- The other circles inside `J` lie in the two small discs. -/
  circle_cases : ∀ K ∈ nodeCurves k Φ M ∪ holeCircles k, K ⊆ T '' closedBall 0 2 →
    K = J ∨ ∃ c ∈ Planar.pantsHoles, K ⊆ T '' closedBall c (1 / 2)
  /-- The other seams inside `J` lie in the two small discs. -/
  seam_cases : ∀ A ∈ pullSet k Φ '' M.seams, A ⊆ T '' closedBall 0 2 →
    (∃ A' ∈ Planar.standardSeams, A = T '' A') ∨
      ∃ c ∈ Planar.pantsHoles, A ⊆ T '' closedBall c (1 / 2)

variable [FiniteDimensional ℝ E] (hΦ : IsParam X k Φ) (hk : 2 ≤ k)
include hΦ

omit [FiniteDimensional ℝ E] in
/-- The points over a set of the surface map onto it. -/
theorem image_pullSet (A : Set S) : Φ '' pullSet k Φ A = A := by
  rw [pullSet, image_inter_preimage, hΦ.image_eq, univ_inter]

omit [FiniteDimensional ℝ E] in
/-- The points over the image of a part of the model are that part. -/
theorem pullSet_image {C : Set ℂ} (hC : C ⊆ modelDisc k) : pullSet k Φ (Φ '' C) = C := by
  refine subset_antisymm ?_ fun z hz => ⟨hC hz, mem_image_of_mem Φ hz⟩
  rintro z ⟨hz, w, hw, e⟩
  rwa [← hΦ.injOn (hC hw) hz e]

include hk

omit [FiniteDimensional ℝ E] in
/-- The curves lie in the open model. -/
theorem pullSet_curve_subset {c : Set S} (hc : c ∈ M.curves) : pullSet k Φ c ⊆ modelRegion k :=
  fun _ hz => by_contra fun h => disjoint_left.1 (M.disjoint_boundary c hc) hz.2
    ((hΦ.apply_mem_boundary_iff hk hz.1).2 h)

omit [FiniteDimensional ℝ E] in
/-- A seam meets the open model. -/
theorem seam_inter_modelRegion {A : Set ℂ} (hA : A ∈ pullSet k Φ '' M.seams) :
    (A ∩ modelRegion k).Nonempty := by
  obtain ⟨A', hA', rfl⟩ := hA
  obtain ⟨y, hy, hy'⟩ := M.seam_meets A' hA'
  obtain ⟨z, hz, rfl⟩ := (image_pullSet hΦ A').symm.subset hy
  exact ⟨z, hz, by_contra fun h => hy' (.inl ((hΦ.apply_mem_boundary_iff hk hz.1).2 h))⟩

omit [FiniteDimensional ℝ E] in
/-- The lowest points of the model are distinguished. -/
theorem modelVertices_subset_distinguished : modelVertices k ⊆ distinguished k Φ M := by
  intro z hz
  refine ⟨?_, .inr (hΦ.mapsTo_vertices hz)⟩
  rcases hz with rfl | ⟨a, ha, rfl⟩
  · refine circle_subset_modelDisc hk (mem_modelCircles.2 (.inl rfl))
      (mem_sphere_zero_iff_norm.2 ?_)
    simp [abs_of_pos (nodeRadius_pos (m := k) (by omega))]
  · obtain ⟨i, hi, rfl⟩ := mem_holeCentres.1 ha
    refine circle_subset_modelDisc hk (holeCircle_mem_modelCircles hi) (mem_sphere_iff_norm.2 ?_)
    simp

omit [FiniteDimensional ℝ E] in
/-- A circle holds at most one distinguished point. -/
theorem subsingleton_distinguished_inter [T2Space S]
    (hK : K ∈ nodeCurves k Φ M ∪ holeCircles k) :
    (distinguished k Φ M ∩ K).Subsingleton := by
  rintro z ⟨⟨hz, hzp⟩, hzK⟩ w ⟨⟨hw, hwp⟩, hwK⟩
  refine hΦ.injOn hz hw ?_
  have hcirc : (∃ c ∈ M.curves, K = pullSet k Φ c) ∨ K ∈ modelCircles k := by
    rcases hK with (rfl | ⟨c, hc, rfl⟩) | ⟨i, hi, rfl⟩
    exacts [.inr (mem_modelCircles.2 (.inl rfl)), .inl ⟨c, hc, rfl⟩,
      .inr (holeCircle_mem_modelCircles hi)]
  rcases hcirc with ⟨c, hc, rfl⟩ | hC
  · have key : ∀ u : ℂ, Φ u ∈ M.points ∪ X.markedPoints → u ∈ pullSet k Φ c →
        Φ u ∈ M.points ∧ Φ u ∈ c := fun u hu huK =>
      ⟨hu.resolve_right fun h => disjoint_left.1 (M.disjoint_boundary c hc) huK.2
        (X.markedPoints_subset h), huK.2⟩
    exact (M.existsUnique_point c hc).unique (key z hzp hzK) (key w hwp hwK)
  · obtain ⟨x, hx, he⟩ := hΦ.isBoundaryCircle hk hC
    have key : ∀ u : ℂ, Φ u ∈ M.points ∪ X.markedPoints → u ∈ K →
        Φ u ∈ X.markedPoints ∧ Φ u ∈ connectedComponentIn (I.boundary S) x := by
      intro u hu huK
      have hu' := mem_image_of_mem Φ huK
      rw [he] at hu'
      refine ⟨hu.resolve_left fun h => ?_, hu'⟩
      obtain ⟨c, hc, hcu⟩ := M.points_subset h
      exact disjoint_left.1 (M.disjoint_boundary c hc) hcu (connectedComponentIn_subset _ _ hu')
    exact (X.existsUnique_markedPoint x hx).unique (key z hzp hzK) (key w hwp hwK)

omit [FiniteDimensional ℝ E] in
/-- A curve of the model is no circle of a hole. -/
theorem notMem_holeCircles (hK : K ∈ nodeCurves k Φ M) : K ∉ holeCircles k := by
  rintro ⟨i, hi, rfl⟩
  have hz : holeCentre k i - Complex.I / 2 ∈ sphere (holeCentre k i) (1 / 2) := by
    rw [mem_sphere_iff_norm]
    simp
  rcases hK with (e : sphere _ _ = sphere _ _) | ⟨c, hc, (e : pullSet k Φ c = sphere _ _)⟩
  · have h1 := mem_sphere_zero_iff_norm.1 (e ▸ hz)
    have h2 := norm_le_norm_sub_add (holeCentre k i - Complex.I / 2) (holeCentre k i)
    rw [mem_sphere_iff_norm.1 hz] at h2
    linarith [norm_holeCentre_add_lt hk hi]
  · exact disjoint_left.1 (modelDisc_eq k hk).2 (pullSet_curve_subset hΦ hk hc (e ▸ hz))
      ⟨_, holeCircle_mem_modelCircles hi, hz⟩

end BordismPresentation.GenusZero
