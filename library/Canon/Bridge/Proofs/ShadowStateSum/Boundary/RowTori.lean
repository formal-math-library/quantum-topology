/-
The framings of the tori in the turned pictures of a row.
-/
import Canon.Bridge.Proofs.ShadowStateSum.Boundary.EdgeSymmetry
import Canon.Bridge.Proofs.ShadowStateSum.Boundary.RowSpace
import Canon.Bridge.Proofs.ShadowStateSum.Boundary.RowTori.Charts

/-!
# The tori of a row

In the pictures turned at the edges the boundary torus of each triangle is seen along the segments
of its bands.  The angle round the arcs is that of the corner pictures, which a band turns by its
halves, turned further by the isotopies at the edges.  Its turns along the rim are the framings of
the row.

## Main results

* `Canon.ShadowRow.IsCornerPictures.exists_rowTori`: the turned pictures with one chart at each
  pair, the framings and the boundary tori, with the formula for their angles.
-/

open Set Metric Function Geometry Geometry.SimplicialComplex Topology
open Canon Canon.Ends Canon.GluingSpines Canon.CraneYetter
open scoped Manifold Real

noncomputable section

namespace Canon.ShadowRow

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [DecidableEq E]
  [FiniteDimensional ℝ E] {K : SimplicialComplex ℝ E} {X : Set E}
  [Nonempty (Triangle (restrict K X))] {ε : (restrict K X).RegionOrientation}
  {F : (restrict K X).GermFrame} {A : E → Bool → Set E}
  {ends : ∀ v, facesAt K X v 3 → Bool → facesAt K X v 2} {reg : RowBlock ε F → Set E}
  {face : RowJoint ε F → Set E} {coord : RowBlock ε F → Fin 5 → E → ℂ × ℝ}
  {rim : RowBlock ε F → Fin 10 → Set E} {angle : RowBlock ε F → Fin 10 → E → Circle}
  {P : ∀ ξ, UsedPicture (blockPattern ε F ξ).arcs (blockFingers ε F ξ) (blockArcSet ε F ξ)
    (reg ξ) (fun k => face (blockSide ε F ξ k).1) (coord ξ) (rim ξ) (angle ξ)}
  (h : IsCornerPictures K X ε F A ends reg face coord rim angle P)
  (hK : IsSpineComplex (restrict K X)) (hKfin : K.faces.Finite)

include h hK hKfin

/-- **The tori of a row.** The pictures turned at the edges have one chart at each pair.  For the
turns of their angles along the rims as framings the boundary tori lie in them as they should;
along the segment of a band the angle is that of the corner picture turned by the isotopies at the
fingers. -/
theorem IsCornerPictures.exists_rowTori
    (hends : ∀ v t, (ends v t false : Finset E) ∪ ends v t true = t)
    {Y : ClosedOrientedManifold 3} (e : Y.carrier ≃ₜ levelSet K X)
    (hpos : ∀ ξ, ∀ y ∈ interior ((fun y => (e y : E)) ⁻¹' reg ξ),
      IsTopologicallyOrientationPreservingAt Y.orientation orientedSphereThree.orientation
        (fun y => (P ξ).picture (e y)) y)
    {φ : Triangle (restrict K X) → Circle → E} (hφ : ∀ Δ, Continuous (φ Δ))
    (hφ' : ∀ Δ, BijOn (φ Δ) univ (levelFibre K X Δ.1)) :
    ∃ (H H' : RowBlock ε F → Fin 5 → ℝ → ℂ × ℝ → ℂ × ℝ)
      (chart : Triangle (restrict K X) → ℂ × Circle → E) (lo hi : RowBlock ε F → Fin 10 → ℝ)
      (place turn : RowBlock ε F → Fin 10 → ℝ → ℝ) (base : RowBlock ε F → Fin 10 → E → Circle)
      (n : Triangle (restrict K X) → ℤ) (coord₁ : RowJoint ε F → E → ℂ × ℝ)
      (angle₁ : RowBlock ε F → Fin 10 → E → Circle)
      (Q : ∀ ξ, UsedPicture ((rowData ε F hK n).pattern ξ).arcs ((rowData ε F hK n).fingers ξ)
        ((rowData ε F hK n).usedArcs ξ) (reg ξ) (fun k => face ((rowData ε F hK n).side ξ k).1)
        (fun k => faceChart coord₁ ((rowData ε F hK n).side ξ k)) (rim ξ) (angle₁ ξ))
      (Ang : Triangle (restrict K X) → Circle × Circle → Circle),
      (∀ ξ k, IsFaceIsotopy (blockPattern ε F ξ).arcs (blockArcSet ε F ξ) k (H ξ k) (H' ξ k)) ∧
      (∀ ξ k t, IsSlotSymmetry (trueSlots K X ε F ξ k) (H ξ k t) (H' ξ k t)) ∧
      (∀ ξ k, (∀ v y, k ∈ blockFingers ε F ξ → fingerKey ε F ξ k = .inr (v, y) →
        ¬WellOrderingRel v y) → H ξ k = fun _ => id) ∧
      (∀ ξ, ∀ k ∈ blockFingers ε F ξ, ∀ z ∈ face (blockSide ε F ξ k).1,
        faceChart coord₁ (blockSide ε F ξ k) z = H ξ k 1 (coord ξ k z)) ∧
      IsRowCharts P A φ chart lo hi place turn base ∧
      (rowData ε F hK n).IsTorusBoundary (fun ξ => (Q ξ).picture) reg rim angle₁ chart lo hi
        place Ang ∧
      (∀ ξ, ∀ a ∈ blockArcSet ε F ξ, ∀ t ∈ Icc (lo ξ a) (hi ξ a), ∀ w : Circle,
        (Ang (arcStrand ε F ξ a).1 (Circle.exp (2 * π * t), w) : ℂ) =
          blockTurn (blockPattern ε F ξ).arcs (H ξ) a (place ξ a t)
            ((Circle.exp (2 * π * turn ξ a t) * base ξ a (φ (arcStrand ε F ξ a).1 w) : Circle) :
              ℂ)) ∧
      ∀ ξ, ∀ y ∈ interior ((fun y => (e y : E)) ⁻¹' reg ξ),
        IsTopologicallyOrientationPreservingAt Y.orientation orientedSphereThree.orientation
          (fun y => (Q ξ).picture (e y)) y := by
  classical
  have := finite_rowBlock ε F hK
  obtain ⟨chart, lo, hi, place, turn, base, hC⟩ :=
    h.exists_isRowCharts hKfin hK.card_le hK hends hφ hφ'
  obtain ⟨H, H', hiso, hsym, hid, angle₁, P₁, hmirror, hturn, hpos₁⟩ :=
    h.exists_edgePictures hK hKfin e hpos
  set R := rowData ε F hK fun _ => 0 with hR
  have hJ : ∀ ξ, R.usedArcs ξ = blockArcSet ε F ξ := fun ξ =>
    usedArcs_rowData_eq_blockArcSet ε F ξ hK _
  have hlab : ∀ ξ, ∀ a ∈ blockArcSet ε F ξ, R.arcLabel ξ a = (arcStrand ε F ξ a).1 :=
    fun ξ a ha => arcLabel_rowData ε F hK _ ξ ((mem_blockArcSet ε F ξ).1 ha)
  obtain ⟨coord₁, Q, hQ⟩ := R.exists_jointPictures hJ P₁ hmirror
  -- the pictures along the segments
  have hseg : ∀ ξ, ∀ a ∈ blockArcSet ε F ξ, ∀ t ∈ Icc (lo ξ a) (hi ξ a), ∀ (w : Circle) (y : E),
      y = chart (arcStrand ε F ξ a).1 ((Circle.exp (2 * π * t) : ℂ), w) →
        y ∈ reg ξ ∧ y ∈ rim ξ a ∧
        (angle₁ ξ a y : ℂ) =
          blockTurn (blockPattern ε F ξ).arcs (H ξ) a (place ξ a t) (angle ξ a y : ℂ) ∧
        (Q ξ).picture y = toSphereThree (ribbonTube ((blockPattern ε F ξ).arcs.arc a)
          (place ξ a t, (angle₁ ξ a y : ℂ))) := by
    intro ξ a ha t ht w y hy
    obtain ⟨hreg, hrim, hpic⟩ := hC.mem_rim ξ a ha t ht w y hy
    obtain ⟨h1, h2⟩ := hturn ξ a ha y ⟨hreg, hrim⟩ _ hpic
    exact ⟨hreg, hrim, h1, (congrFun (hQ ξ) y).trans h2⟩
  obtain ⟨Ang, n, htor⟩ := R.exists_isTorusBoundary Q (chart := chart) (lo := lo) (hi := hi)
    (place := place)
    (fun ξ η hne y hy => h.exists_face_of_mem_inter hK hne hy) hC.continuousOn_chart
    hC.chart_eq_imp hC.exists_region (fun ξ a ha => hC.segment ξ a (hJ ξ ▸ ha))
    (fun ξ a ha t ht w y hy => by
      rw [hJ] at ha
      rw [hlab ξ a ha] at hy
      obtain ⟨h1, h2, -, h3⟩ := hseg ξ a ha t ht w y hy
      exact ⟨h1, h2, h3⟩)
    (fun ξ a ha η b hb hl => by
      rw [hJ] at ha hb
      rw [hlab ξ a ha, hlab η b hb] at hl
      exact hC.segment_disjoint ξ a ha η b hb hl)
    (fun ξ Δ z w hz hy => by
      obtain ⟨a, ha, hl, ht⟩ := hC.chart_region ξ Δ z w hz hy
      exact ⟨a, (hJ ξ).symm ▸ ha, (hlab ξ a ha).trans hl, ht⟩)
  refine ⟨H, H', chart, lo, hi, place, turn, base, n, coord₁, angle₁, Q, Ang, hiso, hsym, hid,
    fun ξ k hk z hz => ?_, hC, htor, fun ξ a ha t ht w => ?_, fun ξ => ?_⟩
  · have hzr := h.face_subset ξ k hk hz
    refine fingerPoint_injective k (toSphereThree_injective ?_)
    exact ((Q ξ).picture_face k hk z ⟨hzr, hz⟩).symm.trans
      ((congrFun (hQ ξ) z).trans ((P₁ ξ).picture_face k hk z ⟨hzr, hz⟩))
  · obtain ⟨hreg, hrim, hang, -⟩ := hseg ξ a ha t ht w _ rfl
    obtain ⟨a', ha', -, hrim', t', -, hz, hAng, -⟩ :=
      htor.chart_region ξ _ _ w (Circle.norm_coe _).le hreg
    obtain rfl : a = a' :=
      (Q ξ).eq_of_mem_rim ((hJ ξ).symm ▸ ha) ha' hreg hrim hrim'
    rw [Subtype.ext hz, ← hAng, hang, hC.angle_eq ξ a ha t ht w]
  · rw [show (Q ξ).picture = (P₁ ξ).picture from hQ ξ]
    exact hpos₁ ξ

end Canon.ShadowRow

end
