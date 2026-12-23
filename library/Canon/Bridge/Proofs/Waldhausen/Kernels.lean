import Canon.Bridge.Proofs.Waldhausen.LevelPush
import Canon.Bridge.Proofs.Waldhausen.NullBands
import Canon.Bridge.Proofs.Waldhausen.SystemSide

/-!
# What dies in a surface with the discs of a system

Let `k` have the signs of `h` near the rims of a system of `h` and be positive where `h` is.  The
discs then meet `k = 0` in their rims only, and a curve null in `k = 0` with the discs is null in
any larger set of the surface in which all the rims are null.  So two systems whose rims die in
each other's surfaces with discs kill the same curves.

* `WaldhausenSphere.eventually_signs_of_disjoint`.
* `WaldhausenSphere.DiscSystem.RimsNullIn`, `WaldhausenSphere.DiscSystem.RimsNullIn.trans`.
* `WaldhausenSphere.Band.IsNullIn.of_rimsNullIn`, `WaldhausenSphere.Band.isNullIn_map_iff`.
-/

open Set Metric Filter Function Topology Canon Canon.Chartwise
open scoped Manifold ContDiff

noncomputable section

namespace WaldhausenSphere

variable {N : Type*} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  {h k : N → ℝ}

/-- Near rims off the slabs of the other system the two functions have the same signs. -/
theorem eventually_signs_of_disjoint [T2Space N] {h₂ g₂ : N → ℝ} {D₂ : DiscSystem h₂}
    (hneg : ∀ x, h₂ x = -h x) (hg₂ : D₂.IsCut g₂) (hk : ∀ x, k x = -g₂ x) {D : DiscSystem h}
    (hD : Disjoint D.rims D₂.slabs) :
    ∀ x ∈ D.rims, ∀ᶠ y in 𝓝 x, (0 < k y ↔ 0 < h y) ∧ (k y = 0 ↔ h y = 0) := fun x hx => by
  have hs := signsAgree_of_isCut hneg hg₂ hk
  filter_upwards [(isClosed_iUnion_of_finite D₂.isClosed_slab).isOpen_compl.mem_nhds
    (disjoint_left.1 hD hx)] with y hy
  exact ⟨hs.pos_iff y hy, hs.eq_zero_iff y hy⟩

namespace DiscSystem

/-- Every rim bounds a singular disc in the set. -/
def RimsNullIn (D : DiscSystem h) (A : Set N) : Prop :=
  ∀ j, ∃ G : ℂ → N, ContinuousOn G (closedBall 0 1) ∧ MapsTo G (closedBall 0 1) A ∧
    ∀ z ∈ sphere (0 : ℂ) 1, G z = D.chart j (z, 0)

variable {D : DiscSystem h} {A B : Set N}

/-- A larger set will do. -/
theorem RimsNullIn.mono (hD : D.RimsNullIn A) (hAB : A ⊆ B) : D.RimsNullIn B := fun j =>
  let ⟨G, hG, hGA, hG1⟩ := hD j
  ⟨G, hG, hGA.mono_right hAB, hG1⟩

/-- The rims bound in the discs. -/
theorem rimsNullIn_discs (D : DiscSystem h) : D.RimsNullIn D.discs := fun j =>
  ⟨fun z => D.chart j (z, 0), (D.chart j).continuousOn.comp (by fun_prop) fun _ hz =>
      D.disc_subset_source (mem_closedBall_zero_iff.1 hz),
    fun _ hz => mem_iUnion.2 ⟨j, mem_image_of_mem _ hz⟩, fun _ _ => rfl⟩

variable [T2Space N]
  (hh : Continuous h) (hk : Continuous k) (hkpos : ∀ x, 0 < h x → 0 < k x)
  (hkh : ∀ x ∈ D.rims, ∀ᶠ y in 𝓝 x, (0 < k y ↔ 0 < h y) ∧ (k y = 0 ↔ h y = 0))
include hh hk hkpos hkh

/-- A singular disc in the surface with the discs, boundary in the surface, gives one with that
boundary in any larger set in which the rims are null. -/
theorem RimsNullIn.exists_disc (hD : D.RimsNullIn A) (hA : {x | k x = 0} ⊆ A) {F : ℂ → N}
    (hF : ContinuousOn F (closedBall 0 1))
    (hFA : MapsTo F (closedBall 0 1) ({x | k x = 0} ∪ D.discs))
    (hF1 : ∀ z, ‖z‖ = 1 → k (F z) = 0) :
    ∃ F' : ℂ → N, ContinuousOn F' (closedBall 0 1) ∧ MapsTo F' (closedBall 0 1) A ∧
      ∀ z, ‖z‖ = 1 → F' z = F z := by
  set W : Set N := {x | 0 < h x} ∪
    interior {y | (0 < k y ↔ 0 < h y) ∧ (k y = 0 ↔ h y = 0)}
  have hW : IsOpen W := (isOpen_lt continuous_const hh).union isOpen_interior
  have hsign : ∀ x ∈ W, (0 < k x ↔ 0 < h x) ∧ (k x = 0 ↔ h x = 0) := by
    rintro x ((hx : 0 < h x) | hx)
    · have := hkpos x hx
      exact ⟨iff_of_true this hx, iff_of_false this.ne' hx.ne'⟩
    · exact interior_subset (s := {y | (0 < k y ↔ 0 < h y) ∧ (k y = 0 ↔ h y = 0)}) hx
  obtain ⟨τ, hτ, hle, hsub⟩ := D.exists_withHeights_subset hW fun x hx =>
    (D.mem_rims_or_pos hx).symm.imp id fun hr => mem_interior_iff_mem_nhds.2 (hkh x hr)
  exact ((D.withHeights τ hτ hle).transfer hW hsub hsign).exists_disc_of_rims_null
    continuousOn_id hA hk hD hF hFA hF1

/-- The rims of a third system die where those of the first do. -/
theorem RimsNullIn.trans {h' : N → ℝ} {D' : DiscSystem h'}
    (hD' : D'.RimsNullIn ({x | k x = 0} ∪ D.discs)) (hD : D.RimsNullIn A)
    (hA : {x | k x = 0} ⊆ A) (hrim : ∀ x ∈ D'.rims, k x = 0) : D'.RimsNullIn A := fun j => by
  obtain ⟨G, hG, hGA, hG1⟩ := hD' j
  obtain ⟨G', hG', hG'A, hG'1⟩ := hD.exists_disc hh hk hkpos hkh hA hG hGA fun z hz => by
    have hz' : z ∈ sphere (0 : ℂ) 1 := mem_sphere_zero_iff_norm.2 hz
    rw [hG1 z hz']
    exact hrim _ (mem_iUnion.2 ⟨j, mem_image_of_mem _ hz'⟩)
  exact ⟨G', hG', hG'A, fun z hz => (hG'1 z (mem_sphere_zero_iff_norm.1 hz)).trans (hG1 z hz)⟩

/-- A band null in the surface with the discs is null where the rims are. -/
theorem _root_.WaldhausenSphere.Band.IsNullIn.of_rimsNullIn {a : Band k}
    (ha : a.IsNullIn ({x | k x = 0} ∪ D.discs)) (hD : D.RimsNullIn A)
    (hA : {x | k x = 0} ⊆ A) : a.IsNullIn A := by
  obtain ⟨F, hF, hFA, hFa⟩ := ha
  obtain ⟨F', h1, h2, h3⟩ := hD.exists_disc hh hk hkpos hkh hA hF hFA fun z hz => by
    rw [hFa (mem_sphere_zero_iff_norm.2 hz)]
    exact a.map_eq_zero z (Band.norm_mem hz)
  exact ⟨F', h1, h2, fun z hz => (h3 z (mem_sphere_zero_iff_norm.1 hz)).trans (hFa hz)⟩

end DiscSystem

/-- A level move keeps a band null in every set holding the surface. -/
theorem Band.isNullIn_map_iff {O A : Set N} {Φ : N ≃ₘ⟮𝓡 3, 𝓡 3⟯ N} (hΦ : IsLevelMove k O Φ)
    (a : Band k) (hA : {x | k x = 0} ⊆ A) :
    (a.map Φ fun x hx => (hΦ.apply_eq x).trans hx).IsNullIn A ↔ a.IsNullIn A := by
  obtain ⟨H, hc, h0, h1, hh, -⟩ := hΦ
  exact (isNullIn_iff_of_homotopy hc h0 (fun z _ => h1 _) fun s _ z hz => hA ((hh s _).trans
    (a.map_eq_zero z (Band.norm_mem (mem_sphere_zero_iff_norm.1 hz))))).symm

end WaldhausenSphere
