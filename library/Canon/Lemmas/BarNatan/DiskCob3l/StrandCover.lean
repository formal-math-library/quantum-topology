/-
Windows with one strand cover the disc.
-/
import Canon.Lemmas.BarNatan.DiskCob3l.SmallWindow
import Canon.Lemmas.BarNatan.DiskCob3.Strand

/-!
# Windows with one strand cover the disc

## Main results

* `BarNatan.DiskCob3.exists_isStrand`
-/

open Set Metric Topology

namespace BarNatan.DiskCob3

variable {B O : Set ℂ} {S : DiskCob3 B}

/-- Every point of a connected open part of the disc that meets the smoothing lies in a window with
one strand inside this part. -/
theorem exists_isStrand (hO : IsOpen O) (hOc : IsPreconnected O) (hO1 : O ⊆ ball 0 1)
    (hS : (S.curve ∩ O).Nonempty) {z : ℂ} (hz : z ∈ O) :
    ∃ g, IsStrand S g ∧ g '' closedBall 0 1 ⊆ O ∧ z ∈ g '' ball 0 1 := by
  have h0 : (0 : ℂ) ∈ ball (0 : ℂ) 1 := mem_ball_self one_pos
  have hloc : ∀ x ∈ O, x ∈ S.curve →
      ∃ g, IsStrand S g ∧ g '' closedBall 0 1 ⊆ O ∧ g 0 = x := fun x hx hxS => by
    obtain ⟨g, hg0, hg, -, hgS⟩ := exists_window S (hO1 hx) (hO.mem_nhds hx)
    exact ⟨g, ⟨hg.trans inter_subset_right, hgS hxS⟩, hg.trans inter_subset_left, hg0⟩
  by_cases hzS : z ∈ S.curve
  · obtain ⟨g, h, h', rfl⟩ := hloc z hz hzS
    exact ⟨g, h, h', mem_image_of_mem g h0⟩
  have hW : IsOpen (O \ S.curve) := hO.sdiff S.isCompact.isClosed
  set V := connectedComponentIn (O \ S.curve) z
  have hV : IsOpen V := hW.connectedComponentIn
  have hVc : IsPreconnected V := isPreconnected_connectedComponentIn
  have hVW : V ⊆ O \ S.curve := connectedComponentIn_subset _ _
  have hzV : z ∈ V := mem_connectedComponentIn ⟨hz, hzS⟩
  -- a point of the curve at the component
  obtain ⟨p, hp, hpS, hpV⟩ : ∃ p ∈ O, p ∈ S.curve ∧ p ∈ closure V := by
    by_contra! hcon
    obtain ⟨x, hxS, hx⟩ := hS
    refine (hVW (hOc.subset_of_closure_inter_subset hV ⟨z, hz, hzV⟩ ?_ hx)).2 hxS
    rintro y ⟨hy, hyO⟩
    have hyW : y ∈ O \ S.curve := ⟨hyO, fun h => hcon y hyO h hy⟩
    exact (hVc.subset_closure (subset_insert y V)
      (insert_subset hy subset_closure)).subset_connectedComponentIn (mem_insert_of_mem y hzV)
      (insert_subset hyW hVW) (mem_insert y V)
  obtain ⟨g, hg, hgO, rfl⟩ := hloc p hp hpS
  have hgo : IsOpen (g '' ball 0 1) := g.isOpenMap _ isOpen_ball
  obtain ⟨q, hqg, hqV⟩ := mem_closure_iff.1 hpV _ hgo (mem_image_of_mem g h0)
  -- the window is moved in the component
  obtain ⟨r, hr, hrV⟩ := nhds_basis_closedBall.mem_iff.1 (hV.mem_nhds hzV)
  obtain ⟨s, hs, hsV⟩ := nhds_basis_closedBall.mem_iff.1 ((hgo.inter hV).mem_nhds ⟨hqg, hqV⟩)
  obtain ⟨k, hk, hks⟩ := Jordan.movesIn_closedBall_of_isPreconnected hV hVc hs hr
    (hsV.trans inter_subset_right) hrV
  have hkO : ∀ v ∈ O, k v ∈ O := fun v hv => by
    by_cases hkv : k v ∈ V
    · exact (hVW hkv).1
    · rwa [k.injective (hk _ hkv)]
  refine ⟨g.trans k, hg.trans fun v hv => hk v fun h => hv ⟨hO1 (hVW h).1, (hVW h).2⟩, ?_, ?_⟩
  · rintro _ ⟨w, hw, rfl⟩
    exact hkO _ (hgO (mem_image_of_mem g hw))
  · obtain ⟨v, hv, rfl⟩ := hks.superset (mem_closedBall_self hr.le)
    obtain ⟨w, hw, rfl⟩ := (hsV hv).1
    exact ⟨w, hw, rfl⟩

end BarNatan.DiskCob3
