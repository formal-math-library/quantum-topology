/-
On which side of a circle the ends of an arc lie.
-/
import Canon.Bridge.Proofs.Surface.DehnLickorish.DiscChart

/-!
# Ends of arcs and the disc of a chart

* `Canon.ends_mem_iff_of_arc`: an arc off the unit circle of a chart has both ends inside or both
  outside;
* `Canon.ends_mem_iff_of_crossing`: an arc that crosses it once has one end inside.
-/

noncomputable section

open Set Function Filter Metric
open scoped Topology Manifold ContDiff

namespace Canon

variable {M : Type*} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 2)) M] {f : EuclideanSpace ℝ (Fin 2) → M}
  (hf : IsLocalDiffeomorph (𝓡 2) (𝓡 2) ∞ f)
include hf

/-- The limit of an arc off the unit circle of a chart is on the side of the arc. -/
theorem limit_mem_iff_of_arc {γ : ℝ → M} {I : Set ℝ} (hI : IsPreconnected I)
    (hc : ContinuousOn γ I) (hoff : ∀ t ∈ I, γ t ∉ f '' sphere 0 1) {l : Filter ℝ} [l.NeBot]
    (hl : I ∈ l) {a : M} (h : Tendsto γ l (𝓝 a)) (ha : a ∉ f '' sphere 0 1) {t : ℝ} (ht : t ∈ I) :
    a ∈ f '' ball 0 1 ↔ γ t ∈ f '' ball 0 1 := by
  have hU : IsOpen (f '' ball 0 1) := hf.isOpenMap _ isOpen_ball
  have hcl : IsClosed (f '' closedBall 0 1) :=
    ((isCompact_closedBall _ _).image hf.contMDiff.continuous).isClosed
  have hrim : ∀ x ∈ f '' closedBall 0 1, x ∉ f '' sphere 0 1 → x ∈ f '' ball 0 1 := by
    intro x hx hns
    rw [← ball_union_sphere, image_union] at hx
    exact hx.resolve_right hns
  rcases IsPreconnected.subset_or_subset hU hcl.isOpen_compl
    (disjoint_left.2 fun y hy hy' => hy' (image_mono ball_subset_closedBall hy))
    (by
      rintro _ ⟨t, ht, rfl⟩
      exact or_iff_not_imp_right.2 fun hn => hrim _ (not_not.1 hn) (hoff t ht))
    (hI.image γ hc) with h' | h'
  · refine iff_of_true (hrim a ?_ ha) (h' ⟨t, ht, rfl⟩)
    exact hcl.mem_of_tendsto h (mem_of_superset hl fun s hs =>
      image_mono ball_subset_closedBall (h' ⟨s, hs, rfl⟩))
  · refine iff_of_false (fun haU => ?_) fun h =>
      h' ⟨t, ht, rfl⟩ (image_mono ball_subset_closedBall h)
    obtain ⟨s, hs, hsI⟩ := ((h.eventually_mem (hU.mem_nhds haU)).and hl).exists
    exact h' ⟨s, hsI, rfl⟩ (image_mono ball_subset_closedBall hs)

variable {u v : ℝ} {γ : ℝ → M} {a b : M}

/-- The two ends of an arc that misses the unit circle of a chart are on one side of it. -/
theorem ends_mem_iff_of_arc (huv : u < v) (hc : ContinuousOn γ (Ioo u v))
    (hoff : ∀ t ∈ Ioo u v, γ t ∉ f '' sphere 0 1) (ha : Tendsto γ (𝓝[>] u) (𝓝 a))
    (hb : Tendsto γ (𝓝[<] v) (𝓝 b)) (ha' : a ∉ f '' sphere 0 1) (hb' : b ∉ f '' sphere 0 1) :
    a ∈ f '' ball 0 1 ↔ b ∈ f '' ball 0 1 := by
  obtain ⟨t, ht⟩ := exists_between huv
  exact (limit_mem_iff_of_arc hf isPreconnected_Ioo hc hoff (Ioo_mem_nhdsGT huv) ha ha' ht).trans
    (limit_mem_iff_of_arc hf isPreconnected_Ioo hc hoff (Ioo_mem_nhdsLT huv) hb hb' ht).symm

/-- An arc that crosses the unit circle of a chart once, from one side of a band about it to the
other, has one end inside. -/
theorem ends_mem_iff_of_crossing (hfi : Injective f) {e : ℝ × ℝ → M}
    (he : IsAnnularBand (𝓡 2) e) (hcore : range (fun x => e (x, 0)) = f '' sphere 0 1) {s : ℝ}
    (hs : s ∈ Ioo u v) (hc : ContinuousOn γ (Ioo u v))
    (hoff : ∀ t ∈ Ioo u v, t ≠ s → γ t ∉ f '' sphere 0 1) {c : Bool}
    (hr : ∀ᶠ t in 𝓝[>] s, ∃ q : ℝ × ℝ, γ t = e q ∧ 0 < coreSide c * q.2)
    (hl : ∀ᶠ t in 𝓝[<] s, ∃ q : ℝ × ℝ, γ t = e q ∧ 0 < coreSide (!c) * q.2)
    (ha : Tendsto γ (𝓝[>] u) (𝓝 a)) (hb : Tendsto γ (𝓝[<] v) (𝓝 b))
    (ha' : a ∉ f '' sphere 0 1) (hb' : b ∉ f '' sphere 0 1) :
    a ∈ f '' ball 0 1 ↔ b ∉ f '' ball 0 1 := by
  obtain ⟨i, hi⟩ := exists_side_of_rim hf hfi he hcore
  have hside : ∀ {x : M} {d : Bool}, (∃ q : ℝ × ℝ, x = e q ∧ 0 < coreSide d * q.2) →
      (x ∈ f '' ball 0 1 ↔ d = i) := by
    rintro _ d ⟨q, rfl, hq⟩
    rcases Bool.eq_or_eq_not d i with rfl | rfl
    · exact iff_of_true ((hi q).1 hq) rfl
    · exact iff_of_false (fun h => (hi q).2 hq (image_mono ball_subset_closedBall h)) (by simp)
  obtain ⟨t₁, h₁, ht₁⟩ := (hr.and (Ioo_mem_nhdsGT hs.2)).exists
  obtain ⟨t₂, h₂, ht₂⟩ := (hl.and (Ioo_mem_nhdsLT hs.1)).exists
  rw [limit_mem_iff_of_arc hf isPreconnected_Ioo (hc.mono (Ioo_subset_Ioo le_rfl hs.2.le))
      (fun t ht => hoff t ⟨ht.1, ht.2.trans hs.2⟩ ht.2.ne) (Ioo_mem_nhdsGT hs.1) ha ha' ht₂,
    limit_mem_iff_of_arc hf isPreconnected_Ioo (hc.mono (Ioo_subset_Ioo hs.1.le le_rfl))
      (fun t ht => hoff t ⟨hs.1.trans ht.1, ht.2⟩ ht.1.ne') (Ioo_mem_nhdsLT hs.2) hb hb' ht₁,
    hside h₂, hside h₁]
  cases c <;> cases i <;> simp

end Canon

end
