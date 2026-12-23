/-
The surgered surface injects in its collar with slabs.
-/
import Canon.Bridge.Proofs.Waldhausen.CollarBands
import Canon.Bridge.Proofs.Waldhausen.PushOff

/-!
# The surgered surface in its collar

Level moves keep null bands null.  A band of the surgered surface that is null in the collar with
slabs below it is pushed off the slabs, where the retraction of the collar fixes it, so it is null
in the surface with the discs and hence in the surgered surface.

## Main results

* `WaldhausenSphere.IsLevelMove.isNullIn_map_iff`
* `WaldhausenSphere.Collar.injectsIn`
-/

open Set Metric Filter Function Topology Canon Canon.Chartwise
open scoped Manifold ContDiff

noncomputable section

namespace WaldhausenSphere

variable {N : Type*} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  {h k g f₂ : N → ℝ}

/-- A level move keeps bands null in a set that contains the surface. -/
theorem IsLevelMove.isNullIn_map_iff {O : Set N} {Φ : N ≃ₘ⟮𝓡 3, 𝓡 3⟯ N}
    (hΦ : IsLevelMove h O Φ) (a : Band h) {b : Band h}
    (hb : ∀ z ∈ sphere (0 : ℂ) 1, Φ (a.toFun z) = b.toFun z) {A : Set N}
    (hA : {x | h x = 0} ⊆ A) : a.IsNullIn A ↔ b.IsNullIn A := by
  obtain ⟨H, hc, h0, h1, hh, -⟩ := hΦ
  exact Band.isNullIn_iff_of_homotopy hc h0 (fun z hz => (h1 _).trans (hb z hz)) fun s _ z hz =>
    hA ((hh s _).trans (a.map_eq_zero z (Band.norm_mem (mem_sphere_zero_iff_norm.1 hz))))

variable [T2Space N] [CompactSpace N] [IsManifold (𝓡 3) ∞ N]

/-- The surgered surface injects in the collar with slabs below it. -/
theorem Collar.injectsIn {D : DiscSystem k} (C : Collar D g f₂) :
    InjectsIn g (lower g C.fn) := by
  refine C.isLayer.injectsIn_lower_of_bands fun a ha hess => ?_
  have hA : {x | g x = 0} ⊆ lower g C.fn := fun x (hx : g x = 0) =>
    ⟨hx.le, (C.isLayer.pos_of_nonneg₀ x hx.ge).le⟩
  obtain ⟨c, hc, -⟩ := a.exists_of_isOpen (h' := fun x => -g x) isOpen_univ (subset_univ _)
    fun x _ hx => by simp [hx]
  obtain ⟨Φ, hΦ, hoff⟩ := exists_pushOff (h := fun x => -k x) (k := fun x => -g x)
    (fun x => (neg_neg (k x)).symm) C.isCut (fun _ => rfl) (DiscSystem.empty fun x => -k x)
    (by simp [DiscSystem.rims, DiscSystem.empty]) c (by simp [DiscSystem.rims, DiscSystem.empty])
  have hΦg : ∀ x, g (Φ x) = g x := fun x => neg_injective (hΦ.apply_eq x)
  have hΦ' : IsLevelMove g (DiscSystem.empty fun x => -k x).discsᶜ Φ := by
    obtain ⟨H, hH, h0, h1, hh, hfix⟩ := hΦ
    exact ⟨H, hH, h0, h1, fun t x => neg_injective (hh t x), hfix⟩
  set a' := a.map Φ fun x hx => (hΦg x).trans hx
  have hoff' : Disjoint a'.core D.slabs := by
    rw [Band.core_map, ← Band.core_congr c a hc]
    exact hoff
  obtain ⟨F, hF, hFA, hFa⟩ := (hΦ'.isNullIn_map_iff a (b := a') (fun _ _ => rfl) hA).1 ha
  have hfix : ∀ z ∈ sphere (0 : ℂ) 1,
      C.retract (F z) = a'.toFun z ∧ a'.toFun z ∉ D.slabs := fun z hz => by
    have hn : a'.toFun z ∉ D.slabs := disjoint_left.1 hoff' (mem_image_of_mem _ hz)
    rw [hFa hz]
    exact ⟨C.retract_eq (Or.inl ((C.isCut.eq_zero_iff _ hn).1
      (a'.map_eq_zero z (Band.norm_mem (mem_sphere_zero_iff_norm.1 hz))))), hn⟩
  obtain ⟨F', hF', hF'Z, hF'F⟩ := D.exists_disc_zeros (C.continuousOn_retract.comp hF hFA)
    (C.mapsTo_retract.comp hFA) fun z hz => by
      obtain ⟨h1, h2⟩ := hfix z (mem_sphere_zero_iff_norm.2 hz)
      rw [comp_apply, h1]
      exact h2
  refine a.isEssential_iff.1 hess ((hΦ'.isNullIn_map_iff a (b := a') (fun _ _ => rfl)
    Subset.rfl).2 ⟨F', hF', fun z hz => ?_, fun z hz => ?_⟩)
  · rw [C.isCut.zeros_eq]
    exact hF'Z hz
  · exact (hF'F z (mem_sphere_zero_iff_norm.1 hz)).trans (hfix z hz).1

end WaldhausenSphere
