/-
The sense of the bases of the bands in the charts of a row.
-/
import Canon.Bridge.Proofs.ShadowStateSum.Boundary.CornerPictures.AngleSense
import Canon.Bridge.Proofs.ShadowStateSum.Boundary.RowGleam.CornerBands
import Canon.Bridge.Proofs.ShadowStateSum.Rows.VertexTree

/-!
# The sense in the charts

With positive pictures the base of each band in the chart of a triangle turns once round the fibre
the way the normal coordinate does in a frame at a corner: at the start of the band its angle is
that of the segment of the band, whose places do not depend on the point of the fibre.

## Main results

* `Canon.ShadowRow.IsRowCharts.exists_isCornerRim`: each corner has its third of the rim.
* `Canon.ShadowRow.IsRowCharts.exists_eq_direction_mul`: the bases turn with the directions.
-/

open Set Function Geometry Geometry.SimplicialComplex Canon Canon.Ends
open Canon.GluingSpines Canon.CraneYetter
open Geometry.SimplicialComplex.Orientation (simplexPoint)
open scoped Real Manifold

noncomputable section

namespace Canon.ShadowRow

private abbrev R3 := EuclideanSpace ℝ (Fin 3)

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [DecidableEq E]
  {K : SimplicialComplex ℝ E} {X : Set E} [Nonempty (Triangle (restrict K X))]
  {ε : (restrict K X).RegionOrientation} {F : (restrict K X).GermFrame} {A : E → Bool → Set E}
  {ends : ∀ v, facesAt K X v 3 → Bool → facesAt K X v 2} {reg : RowBlock ε F → Set E}
  {face : RowJoint ε F → Set E} {coord : RowBlock ε F → Fin 5 → E → ℂ × ℝ}
  {rim : RowBlock ε F → Fin 10 → Set E} {angle : RowBlock ε F → Fin 10 → E → Circle}
  {P : ∀ ξ, UsedPicture (blockPattern ε F ξ).arcs (blockFingers ε F ξ) (blockArcSet ε F ξ)
    (reg ξ) (fun k => face (blockSide ε F ξ k).1) (coord ξ) (rim ξ) (angle ξ)}
  {chart : Triangle (restrict K X) → ℂ × Circle → E}
  {φ : Triangle (restrict K X) → Circle → E} {lo hi : RowBlock ε F → Fin 10 → ℝ}
  {place turn : RowBlock ε F → Fin 10 → ℝ → ℝ} {base : RowBlock ε F → Fin 10 → E → Circle}
  (hC : IsRowCharts P A φ chart lo hi place turn base)
include hC

/-- Each corner of a triangle has a third of the rim, run from the side before it in the listing
against the orientation. -/
theorem IsRowCharts.exists_isCornerRim {Δ : Triangle (restrict K X)} {v : E} (hv : v ∈ Δ.1) :
    ∃ a c τ, ε.toFun ![v, a, c] = 1 ∧ IsCornerRim chart φ Δ a v c τ := by
  obtain ⟨p, q, r, hpq, hpr, hqr, hΔ, hε, hchart⟩ := hC.listing Δ
  obtain ⟨a, c, τ, e, -, n₁, n₂, n₃, h1, hrot⟩ :=
    exists_corner_listing ε hpq hpr hqr hε (hΔ ▸ hv)
  exact ⟨a, c, τ, h1, n₁, n₂, n₃, e.trans hΔ.symm, fun s w => by rw [hchart, hrot]⟩

/-- **The bases of the bands turn with the normal directions.** -/
theorem IsRowCharts.exists_eq_direction_mul [FiniteDimensional ℝ E]
    (hP : IsCornerPictures K X ε F A ends reg face coord rim angle P)
    (hT : IsSpineComplex (restrict K X))
    (hends : ∀ v t, (ends v t false : Finset E) ∪ ends v t true = t)
    (hφ : ∀ Δ, Continuous (φ Δ)) (hφ' : ∀ Δ, BijOn (φ Δ) univ (levelFibre K X Δ.1))
    {W : SimplicialComplex ℝ E} {oW : W.Orientation 4} {T : SimplicialComplex ℝ E}
    {g : E → (Fin 4 → ℝ) → E} (h : IsSetting oW X T K g)
    (hW : W.IsCombinatorialManifoldWithBoundary 4) {Y : ClosedOrientedManifold 3}
    {Φ : levelSet K X ≃ₜ Y.carrier}
    (hflat : ∀ σ ∈ K.faces, ∀ (q : Fin 5 → E) (c : ℝ), (∀ i, q i ∈ convexHull ℝ (σ : Set E)) →
        oW.HasSignedVolume q c → 0 < c → (∀ i : Fin 4, q i.succ ∈ levelSet K X) →
        1 / 2 < weightIn K X (q 0) → ∀ f : R3 → Y.carrier,
          (∀ v ∈ openCoords, ∀ z : levelSet K X,
            (z : E) = simplexPoint (fun i : Fin 4 => q i.succ) v → f v = Φ z) →
          ∀ v ∈ openCoords,
            IsTopologicallyOrientationPreservingAt (standardOrientation 3) Y.orientation f v)
    (hpos : ∀ ξ, ∀ y ∈ interior ((fun y => (Φ.symm y : E)) ⁻¹' reg ξ),
      IsTopologicallyOrientationPreservingAt Y.orientation orientedSphereThree.orientation
        ((P ξ).picture ∘ fun y => (Φ.symm y : E)) y)
    {Δ : Triangle (restrict K X)} {κ : Fin 3} {L : (Fin 4 → ℝ) →ₗ[ℝ] Fin 4 → ℝ} {p : Fin 3 → E}
    {u : E} (hA : IsCornerFrame X (g u) κ L p) (hu : u ∈ range p)
    (hp : Finset.univ.image p = Δ.1) (hεp : ε.toFun p = 1) {ξ : RowBlock ε F} {j : Fin 10}
    (hj : j ∈ blockArcSet ε F ξ) (hΔ : (arcStrand ε F ξ j).1 = Δ) :
    ∃ f : E → ℝ, ContinuousOn f (levelFibre K X Δ.1) ∧
      ∀ z ∈ levelFibre K X Δ.1, base ξ j z = cornerDirection L (g u) z * Circle.exp (f z) := by
  obtain ⟨y₀, hy₀⟩ := exists_isNode_blockVertex ε F ξ
  obtain ⟨tree⟩ := exists_vertexTree ε F hT hy₀
  have hv : blockVertex ε F ξ ∈ Δ.1 :=
    hΔ ▸ tree.mem_bandTriangle hT ⟨ξ, rfl⟩ ⟨j, (mem_blockArcSet ε F ξ).1 hj⟩
  obtain ⟨a, c, τ, hε, hr⟩ := hC.exists_isCornerRim hv
  obtain ⟨x₀, x₁, pl, tu, b, hs, hlt⟩ := hP.exists_bandSegment hT.card_le hT hends (hφ Δ)
    (hr.eq.symm ▸ hφ' Δ) hr.mem_facesAt hε rfl ⟨j, (mem_blockArcSet ε F ξ).1 hj⟩
    ((congrArg Subtype.val hΔ).trans hr.eq.symm)
  obtain ⟨f, hf, hfe⟩ := hs.exists_eq_direction_mul hlt hP hT rfl hr.mem_facesAt hε h hW hflat
    (hpos ξ) hA hu (hp.trans hr.eq.symm) hεp
  obtain ⟨k, -, hk, -⟩ := hr.exists_shift hT.card_le (hφ' Δ) hC hP rfl hj hΔ
  set s₀ := lo ξ j - τ - k
  have hfe' : ∀ z ∈ levelFibre K X Δ.1,
      b z = cornerDirection L (g u) z * Circle.exp (f z) := hr.eq ▸ hfe
  refine ⟨fun z => f z + 2 * π * (tu (3 * s₀ - 1 / 2) - turn ξ j (lo ξ j)),
    (hr.eq ▸ hf).add continuousOn_const, fun z hz => ?_⟩
  obtain ⟨w, -, rfl⟩ := (hφ' Δ).surjOn hz
  obtain ⟨-, hpl, hfib⟩ := hr.point_spec hT.card_le (hφ' Δ) hk w
  rw [show Circle.exp (2 * π * (s₀ + τ)) = Circle.exp (2 * π * lo ξ j) from
    Circle.exp_eq_exp.2 ⟨-k, by simp only [s₀]; push_cast; ring⟩] at hpl hfib
  have hlo := left_mem_Icc.2 (hC.segment ξ j hj).1
  obtain ⟨-, hrim, -⟩ := hC.mem_rim ξ j hj _ hlo w _ rfl
  rw [hΔ] at hrim
  have e := hC.angle_eq ξ j hj _ hlo w
  rw [hΔ, hs.angle_eq _ hrim, hpl, hfib, hfe' _ hz] at e
  beta_reduce
  rw [eq_inv_mul_iff_mul_eq.2 e.symm,
    show f (φ Δ w) + 2 * π * (tu (3 * s₀ - 1 / 2) - turn ξ j (lo ξ j)) =
      -(2 * π * turn ξ j (lo ξ j)) + (2 * π * tu (3 * s₀ - 1 / 2) + f (φ Δ w)) by ring,
    Circle.exp_add, Circle.exp_add, Circle.exp_neg]
  ac_rfl

end Canon.ShadowRow

end
