import Canon.Bridge.Proofs.Waldhausen.SystemHeights
import Canon.Bridge.Proofs.Waldhausen.NullLift

/-!
# Systems moved between functions with the same signs

Where two functions have the same signs on an open set, a system of the one with slabs in it is
a system of the other.  Cutting the other side of a
splitting along discs gives such a pair of functions, and so a system of the first side becomes
one of the side with those discs added.

* `WaldhausenSphere.SignsAgree`: equal signs off a set, positive where positive.
* `WaldhausenSphere.DiscSystem.exists_withHeights_subset`: slabs thinned into a neighbourhood of
  the discs.
* `WaldhausenSphere.DiscSystem.transfer`: the system of the second function.
* `WaldhausenSphere.DiscSystem.exists_disc_of_rims_null`: discs traded for null rims.
-/

open Set Metric Filter Function Topology Canon Canon.Chartwise
open scoped Manifold ContDiff

noncomputable section

namespace WaldhausenSphere

variable {N : Type*} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  {h k : N → ℝ} {K : Set N}

/-- The function `k` has the signs of `h` off `K`, and is positive where `h` is. -/
structure SignsAgree (h k : N → ℝ) (K : Set N) : Prop where
  pos_of_pos : ∀ x, 0 < h x → 0 < k x
  pos_iff : ∀ x ∉ K, 0 < k x ↔ 0 < h x
  eq_zero_iff : ∀ x ∉ K, k x = 0 ↔ h x = 0

omit [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] in
/-- Where `h` is positive or off `K` the signs are equal. -/
theorem SignsAgree.iff_of_mem (hs : SignsAgree h k K) {x : N} (hx : x ∈ {x | 0 < h x} ∪ Kᶜ) :
    (0 < k x ↔ 0 < h x) ∧ (k x = 0 ↔ h x = 0) := by
  rcases hx with (hx : 0 < h x) | hx
  · have := hs.pos_of_pos x hx
    exact ⟨iff_of_true this hx, iff_of_false this.ne' hx.ne'⟩
  · exact ⟨hs.pos_iff x hx, hs.eq_zero_iff x hx⟩

/-- A meridian chart cut down to an open set on which the signs agree. -/
theorem isMeridianChart_restrOpen {e : OpenPartialHomeomorph (ℂ × ℝ) N}
    (he : IsMeridianChart h e) {U : Set (ℂ × ℝ)} (hU : IsOpen U)
    (hD : closedBall 0 1 ×ˢ {0} ⊆ U)
    (hsign : ∀ p ∈ e.source, p ∈ U → (0 < k (e p) ↔ 0 < h (e p)) ∧ (k (e p) = 0 ↔ h (e p) = 0)) :
    IsMeridianChart k (e.restrOpen U hU) where
  contMDiffOn := he.contMDiffOn.mono fun _ hp => hp.1
  contMDiffOn_symm := he.contMDiffOn_symm.mono fun _ hx => hx.1
  disc_subset := fun _ hp => ⟨he.disc_subset hp, hD hp⟩
  pos_iff p hp := (hsign p hp.1 hp.2).1.trans (he.pos_iff p hp.1)
  eq_zero_iff p hp := (hsign p hp.1 hp.2).2.trans (he.eq_zero_iff p hp.1)

namespace DiscSystem

variable (D : DiscSystem h)

/-- Thinned slabs lie in any neighbourhood of the discs. -/
theorem exists_withHeights_subset {W : Set N} (hW : IsOpen W) (hDW : D.discs ⊆ W) :
    ∃ (τ : Fin D.card → ℝ) (hτ : ∀ i, 0 < τ i) (hle : ∀ i, τ i ≤ D.height i),
      (D.withHeights τ hτ hle).slabs ⊆ W := by
  have h1 : ∀ i, closedBall (0 : ℂ) 1 ×ˢ {(0 : ℝ)} ⊆ (D.chart i).source ∩ D.chart i ⁻¹' W :=
    fun i p hp => ⟨(D.isMeridianChart i).disc_subset hp, hDW (mem_iUnion.2 ⟨i, p.1, hp.1, by
      simp only [← mem_singleton_iff.1 hp.2]⟩)⟩
  choose τ₀ hτ₀ hsub using fun i =>
    exists_slab_subset ((D.chart i).isOpen_inter_preimage hW) (h1 i)
  refine ⟨fun i => min (τ₀ i) (D.height i), fun i => lt_min (hτ₀ i) (D.height_pos i),
    fun i => min_le_right _ _, iUnion_subset fun i => image_subset_iff.2 fun p hp => ?_⟩
  exact (hsub i _ (min_le_left _ _) hp).2

/-- A disc off its rim lies in the open side. -/
theorem mem_rims_or_pos {x : N} (hx : x ∈ D.discs) : x ∈ D.rims ∨ 0 < h x := by
  obtain ⟨i, z, hz, rfl⟩ := mem_iUnion.1 hx
  rcases (mem_closedBall_zero_iff.1 hz).lt_or_eq with hz' | hz'
  · exact Or.inr (((D.isMeridianChart i).pos_iff _
      (D.disc_subset_source hz'.le)).2 hz')
  · exact Or.inl (mem_iUnion.2 ⟨i, mem_image_of_mem _ (mem_sphere_zero_iff_norm.2 hz')⟩)

/-- The system as a system of a function with the same signs on an open set holding the slabs. -/
def transfer {W : Set N} (hW : IsOpen W) (hsub : D.slabs ⊆ W)
    (hsign : ∀ x ∈ W, (0 < k x ↔ 0 < h x) ∧ (k x = 0 ↔ h x = 0)) : DiscSystem k where
  card := D.card
  chart i := (D.chart i).restrOpen ((D.chart i).source ∩ D.chart i ⁻¹' W)
    ((D.chart i).isOpen_inter_preimage hW)
  height := D.height
  height_pos := D.height_pos
  isMeridianChart i := isMeridianChart_restrOpen (D.isMeridianChart i) _
    (fun p hp => ⟨(D.isMeridianChart i).disc_subset hp,
      hsub (mem_iUnion.2 ⟨i, p, ⟨closedBall_subset_closedBall (by linarith [D.height_pos i]) hp.1,
        by rw [mem_singleton_iff.1 hp.2]; simp [(D.height_pos i).le]⟩, rfl⟩)⟩)
    fun _ _ hp => hsign _ hp.2
  slab_subset i p hp :=
    ⟨D.slab_subset i hp, D.slab_subset i hp, hsub (mem_iUnion.2 ⟨i, p, hp, rfl⟩)⟩
  pairwise_disjoint := D.pairwise_disjoint

variable {D}

/-- A disc mapped into the surface and the discs, with boundary in the surface, gives one in any
set to which the surface maps with the images of all rims null, its boundary the image of the old
one. -/
theorem exists_disc_of_rims_null [T2Space N] {A : Set N} {φ : N → N}
    (hφ : ContinuousOn φ {x | h x = 0}) (hA : MapsTo φ {x | h x = 0} A) (hh : Continuous h)
    (hn : ∀ i, ∃ G : ℂ → N, ContinuousOn G (closedBall 0 1) ∧ MapsTo G (closedBall 0 1) A ∧
      ∀ z ∈ sphere (0 : ℂ) 1, G z = φ (D.chart i (z, 0)))
    {F : ℂ → N} (hF : ContinuousOn F (closedBall 0 1))
    (hFA : MapsTo F (closedBall 0 1) ({x | h x = 0} ∪ D.discs))
    (hF1 : ∀ z, ‖z‖ = 1 → h (F z) = 0) :
    ∃ F' : ℂ → N, ContinuousOn F' (closedBall 0 1) ∧ MapsTo F' (closedBall 0 1) A ∧
      ∀ z, ‖z‖ = 1 → F' z = φ (F z) := by
  classical
  choose G hG hGA hG1 using hn
  -- the map that keeps the surface and carries each disc to the disc of its rim
  let g : N → N := fun x => if hx : ∃ i, x ∈ D.disc i ∧ h x ≠ 0 then
    G hx.choose ((D.chart hx.choose).symm x).1 else φ x
  have hgS : ∀ x, h x = 0 → g x = φ x := fun x hx => dif_neg fun ⟨_, _, hne⟩ => hne hx
  have hsrc : ∀ i {z : ℂ}, z ∈ closedBall (0 : ℂ) 1 →
      ((z, (0 : ℝ)) : ℂ × ℝ) ∈ (D.chart i).source :=
    fun i z hz => D.disc_subset_source (mem_closedBall_zero_iff.1 hz)
  have hslab : ∀ i {z : ℂ}, z ∈ closedBall (0 : ℂ) 1 →
      ((z, (0 : ℝ)) : ℂ × ℝ) ∈ slab (D.height i) := fun i z hz =>
    ⟨closedBall_subset_closedBall (by linarith [D.height_pos i]) hz,
      by simp [(D.height_pos i).le]⟩
  have hgD : ∀ i, ∀ z ∈ closedBall (0 : ℂ) 1, g (D.chart i (z, 0)) = G i z := fun i z hz => by
    by_cases h0 : h (D.chart i (z, 0)) = 0
    · have hz1 : z ∈ sphere (0 : ℂ) 1 := mem_sphere_zero_iff_norm.2
        (((D.isMeridianChart i).eq_zero_iff _ (hsrc i hz)).1 h0)
      rw [hgS _ h0, hG1 i z hz1]
    · have hx : ∃ j, D.chart i (z, 0) ∈ D.disc j ∧ h (D.chart i (z, 0)) ≠ 0 :=
        ⟨i, mem_image_of_mem _ hz, h0⟩
      have hj : hx.choose = i := by
        obtain ⟨w, hw, he⟩ := hx.choose_spec.1
        exact (D.chart_eq (hslab _ hw) (hslab i hz) he).1
      simp only [g, dif_pos hx, hj, (D.chart i).left_inv (hsrc i hz)]
  have hgc : ContinuousOn g ({x | h x = 0} ∪ D.discs) := by
    refine ContinuousOn.union_of_isClosed (hφ.congr hgS) ?_
      (isClosed_eq hh continuous_const) (isClosed_iUnion_of_finite fun i => ?_)
    · refine (locallyFinite_of_finite fun i => D.disc i).continuousOn_iUnion (fun i => ?_)
        fun i => ?_
      · exact ((isCompact_closedBall 0 1).image_of_continuousOn ((D.chart i).continuousOn.comp
          (by fun_prop) fun z hz => hsrc i hz)).isClosed
      · have hv : ContinuousOn (fun x => ((D.chart i).symm x).1) (D.disc i) :=
          continuous_fst.comp_continuousOn ((D.chart i).continuousOn_symm.mono fun x ⟨z, hz, he⟩ =>
            he ▸ (D.chart i).map_source (hsrc i hz))
        refine ((hG i).comp hv fun x ⟨z, hz, he⟩ => ?_).congr fun x ⟨z, hz, he⟩ => ?_
        · rw [← he, (D.chart i).left_inv (hsrc i hz)]
          exact hz
        · rw [← he, hgD i z hz, comp_apply, (D.chart i).left_inv (hsrc i hz)]
    · exact ((isCompact_closedBall 0 1).image_of_continuousOn ((D.chart i).continuousOn.comp
        (by fun_prop) fun z hz => hsrc i hz)).isClosed
  refine ⟨g ∘ F, hgc.comp hF hFA, fun z hz => ?_, fun z hz => hgS _ (hF1 z hz)⟩
  rcases hFA hz with hx | hx
  · rw [comp_apply, hgS _ hx]
    exact hA hx
  · obtain ⟨i, w, hw, he⟩ := mem_iUnion.1 hx
    rw [comp_apply, ← he, hgD i w hw]
    exact hGA i hw

end DiscSystem

end WaldhausenSphere
