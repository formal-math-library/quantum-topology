/-
Networks in open rings around insertions.
-/
import Canon.Lemmas.DefectTQFT.FRS.Realisation.Mark.Arc
import Canon.Lemmas.DefectTQFT.FRS.Realisation.Mark.Level
import Canon.Lemmas.DefectTQFT.FRS.Realisation.Mark.Straight

/-!
# Networks in open rings

The points of an open ring of an interior disc in polar coordinates, the trace of networks which
agree in one, and the pieces along a radius.

## Main results

* `DefectTQFT.Net.Disc.exists_polar_eq_of_mem_openRing`: polar coordinates in a ring.
* `DefectTQFT.FRS.Network.AgreeOn.mem_trace_iff`: one trace where planar networks agree.
* `DefectTQFT.Net.Disc.isPreconnected_radial`: segments of radii are connected.
-/

open CategoryTheory MonoidalCategory Set Filter Metric
open scoped ContDiff Manifold Topology

noncomputable section

universe w v u

namespace DefectTQFT

namespace Net

variable {X : Type} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 2) X] {W : Disc X}
  (hoff : W.radius < W.centre 0) {a b : ℝ}

/-- The point of polar coordinates lies in each ring around its radius. -/
theorem Disc.polar_mem_openRing (hoff : W.radius < W.centre 0) {ρ : ℝ} (hρ : ρ ∈ Icc 0 W.radius)
    (α : ℝ) : (W.coord.symm (polar W.centre ρ α) ∈ W.openRing a b ↔ ρ ∈ Ioo a b) ∧
      dist (W.coord (W.coord.symm (polar W.centre ρ α))) W.centre = ρ := by
  obtain ⟨h1, h2⟩ := Disc.polar_point hoff hρ α
  have hd : dist (W.coord (W.coord.symm (polar W.centre ρ α))) W.centre = ρ := by
    rw [h2, dist_polar, abs_of_nonneg hρ.1]
  exact ⟨⟨fun h => hd ▸ h.2, fun h => ⟨h1.1, show dist _ _ ∈ Ioo a b from hd.symm ▸ h⟩⟩, hd⟩

include hoff in
/-- The coordinate of the point of polar coordinates. -/
theorem Disc.coord_polar {ρ : ℝ} (hρ : ρ ∈ Icc 0 W.radius) (α : ℝ) :
    W.coord (W.coord.symm (polar W.centre ρ α)) = polar W.centre ρ α :=
  (Disc.polar_point hoff hρ α).2

/-- **Polar coordinates in a ring.** -/
theorem Disc.exists_polar_eq_of_mem_openRing {x : X} (hx : x ∈ W.openRing a b) :
    ∃ α, W.coord.symm (polar W.centre (dist (W.coord x) W.centre) α) = x := by
  obtain ⟨α, hα⟩ := exists_polar_eq W.centre (W.coord x)
  exact ⟨α, by rw [hα, W.coord.left_inv (by rw [W.coord_source]; exact hx.1)]⟩

/-- A ring of smaller radius lies in the closed disc. -/
theorem Disc.openRing_subset_carrier (hb : b ≤ W.radius) : W.openRing a b ⊆ W.carrier :=
  fun _ hx => ⟨hx.1, mem_closedBall.2 (hx.2.2.le.trans hb)⟩

/-- Rings grow. -/
theorem Disc.openRing_mono {a' b' : ℝ} (ha : a' ≤ a) (hb : b ≤ b') :
    W.openRing a b ⊆ W.openRing a' b' :=
  fun _ hx => ⟨hx.1, ha.trans_lt hx.2.1, hx.2.2.trans_le hb⟩

include hoff in
/-- **The slit ring** is the ring without the points of the slit. -/
theorem Disc.mem_slitRegion_iff (hb : b ≤ W.radius) (ha : 0 ≤ a) {α : ℝ} {x : X}
    (hx : x ∈ W.openRing a b) :
    x ∈ W.slitRegion α a b ↔ ∀ ρ ∈ Ioo a b, x ≠ W.coord.symm (polar W.centre ρ α) := by
  refine ⟨fun h ρ hρ e => ?_, fun h => by_contra fun hn =>
    h _ hx.2 (W.eq_of_notMem_slitRegion hx hn)⟩
  have hρ0 : 0 < ρ := ha.trans_lt hρ.1
  have h2 := h.2.2
  rw [e, Disc.coord_polar hoff ⟨hρ0.le, hρ.2.le.trans hb⟩, dist_polar, abs_of_pos hρ0,
    slitFrame_polar] at h2
  simp at h2

include hoff in
/-- **Segments of radii are connected.** -/
theorem Disc.isPreconnected_radial {s : Set ℝ} (hs : _root_.IsPreconnected s)
    (hsub : s ⊆ Icc 0 W.radius) (α : ℝ) :
    _root_.IsPreconnected ((fun ρ => W.coord.symm (polar W.centre ρ α)) '' s) := by
  refine hs.image _ (W.continuousOn_coord_symm.comp
    (Continuous.continuousOn (continuous_polar _ continuous_id continuous_const)) fun ρ hρ => ?_)
  exact FRS.polar_mem_disc (W := W) (r := 0) hoff le_rfl le_rfl (hsub hρ) α

end Net

namespace FRS.Network

variable {k : Type w} [Semiring k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [BraidedCategory C]
  [RightRigidCategory C] {A : C} [FrobeniusObj A] {X : WorldSheet k A} {N N' : Network X}
  {S U : Set X.carrier} {h : X.carrier → ℝ}

/-- **One trace** where networks planar there agree. -/
theorem AgreeOn.mem_trace_iff (e : AgreeOn h N N' S) (hN : N.IsPlanarIn U) (hN' : N'.IsPlanarIn U)
    {x : X.carrier} (hxU : x ∈ U) (hxS : x ∈ S) (hpos : 0 < h x) :
    x ∈ N.trace ↔ x ∈ N'.trace :=
  ⟨fun hx => e.mem_trace (fun r s hs he => hN.slice r s hs (he ▸ hxU)) hx hxS hpos,
    fun hx => e.symm.mem_trace (fun r s hs he => hN'.slice r s hs (he ▸ hxU)) hx hxS hpos⟩

end FRS.Network

end DefectTQFT

end
