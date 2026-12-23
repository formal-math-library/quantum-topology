/-
A side flow that reads as a slab and has a level between the edges is a slab extension.
-/
import Canon.Bridge.Proofs.Sutured.IsolatedFlow.Between.MiddleForced
import Canon.Bridge.Proofs.Sutured.IsolatedFlow.Between.LevelZero
import Canon.Bridge.Proofs.Sutured.IsolatedFlow.SheetPattern
import Canon.Bridge.Proofs.Sutured.IsolatedFlow.SlabReading

/-!
# The fields of a slab extension

A side flow that is that of the cut on it, reads as the slab of a flow along the sheet with
vanishing pattern, and has the level of the slab as a level between the edges, extends the flow of
the cut over the slab, once the discs of the slab's zeros are between the outer slices and the
fibres over the saddles are single orbits, the only ones at the middle zeros.

## Main results

* `Canon.Sutured.BetweenData.IsProduct.isSlabExtension`
-/

noncomputable section

open Set Filter Topology Function
open scoped Manifold ContDiff
open Sutured

namespace Canon.Sutured.BetweenData.IsProduct

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [IsManifold (𝓡 3) ∞ N] [T2Space N] [CompactSpace N] {o : Manifold.Orientation (𝓡 3) N}
  {h s h₀ s₀ : N → ℝ} {φ : N → ℂ} {B : BetweenData h s φ} {T : SheetTube h φ}
  {G : SheetFlow o h s φ}

/-- **A slab extension.** -/
theorem isSlabExtension (hB : B.IsProduct T G.field) {r : ℝ} (hr : 0 < r) (hr3 : r ≤ 1 / 3)
    (hw : slabAngle r 3 < T.width) {F : SideFlow o h s} {F₀ : SideFlow o h₀ s₀}
    (hZ : ∀ y, 0 ≤ h y → (φ y).arg ∈ Icc (slabAngle r (-3)) (slabAngle r 3) →
      F.field y = B.field r y)
    (hout : ∀ y, 0 ≤ h y → (φ y).arg ∈ Icc (slabAngle r (-3)) (slabAngle r 3) → h₀ y < 0)
    (hh : Chartwise.IsCompactSide h) {ψ : ℝ → N → N} (hE₀ : IsEdgeFlow h₀ s₀ F.field ψ)
    {lo hi : SideFlow.SlabIndex F₀.size G.size ≃ Fin F.size}
    (hL : SideFlow.IsLevelBetween F h₀ s₀ (B.level r) (B.middle r) lo hi)
    {c : ℝ} (hR : F.IsSlabReading G lo hi c) (hG : G.HasVanishingPattern)
    (hfield : ∀ x, 0 ≤ h₀ x → F.field x = F₀.field x)
    (hheight : ∀ x, h₀ x = 0 → (0 < F.height x ↔ 0 < s₀ x) ∧ (F.height x = 0 ↔ s₀ x = 0))
    (hlc : ∀ i, F.low (lo (.inl i)) = F₀.low i) (hhc : ∀ j, F.high (hi (.inl j)) = F₀.high j)
    (hslab : ∀ z : Fin G.size, ∀ x,
      x ∈ unstableIn h F.field (F.low (lo (SideFlow.mid z))) ∪
          stableIn h F.field (F.high (hi (SideFlow.mid z))) ∪
          stableIn h F.field (F.low (lo (SideFlow.mid z))) ∪
          unstableIn h F.field (F.high (hi (SideFlow.mid z))) ∪
          stableIn h F.field (F.low (lo (SideFlow.outer z))) ∪
          unstableIn h F.field (F.high (hi (SideFlow.outer z))) →
        0 ≤ h x ∧ (φ x).arg ∈ Icc (slabAngle r (-3)) (slabAngle r 3))
    (hlm : ∀ z j, (F.connection (lo (SideFlow.mid z)) (hi j)).Nonempty →
      j = SideFlow.mid z ∨ j = SideFlow.outer z)
    (hhm : ∀ z i, (F.connection (lo i) (hi (SideFlow.mid z))).Nonempty →
      i = SideFlow.mid z ∨ i = SideFlow.outer z)
    (hmiddle : ∀ z, IsConnected (F.connection (lo (SideFlow.mid z)) (hi (SideFlow.mid z))))
    (hbelow : ∀ z, IsConnected (F.connection (lo (SideFlow.mid z)) (hi (SideFlow.outer z))))
    (habove : ∀ z, IsConnected (F.connection (lo (SideFlow.outer z)) (hi (SideFlow.mid z))))
    {S : Set N} (hS : ∀ x, 0 < h x → (φ x = 1 ↔ x ∈ S)) :
    F.IsSlabExtension F₀ S lo hi := by
  have hs : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ s := B.contMDiff_sign
  have hS' : ∀ x, 0 < h x → φ x = 1 → x ∈ S := fun x hx => (hS x hx).1
  have hmid : B.middle r ∩ F.regular ⊆ F.forcedZero S :=
    hB.middle_subset_forcedZero hr hr3 hw hZ hh hs hS'
  refine
    { side := hL.side
      field_eq := hfield
      height_edge := hheight
      low_child := hlc
      high_child := hhc
      off_cut := fun z x hx => ?_
      low_mid := hlm
      high_mid := hhm
      middle := hmiddle
      below := hbelow
      above := habove
      pattern := fun x y D hx hy hD hpos hxy => ?_
      outer_low := fun z => hB.exists_outer_low hr hr3 hw hZ hh hs hS'
        ((habove z).nonempty.mono fun q hq => ⟨hq, hL.high_mid z hq.2⟩)
      outer_high := fun z => hB.exists_outer_high hr hr3 hw hZ hh hs hS'
        ((hbelow z).nonempty.mono fun q hq => ⟨hq, hL.low_mid z hq.1⟩)
      suture := fun q hq hsq => hL.suture hE₀ hh hs hmid hq hsq
      between := fun q hq _ => hL.between hE₀ hh hs hmid hq }
  · have key := fun hm => (hout x (hslab z x hm).1 (hslab z x hm).2).not_ge hx
    simp only [mem_union] at key
    exact ⟨fun hm => key (.inl (.inl (.inl (.inl (.inl hm))))),
      fun hm => key (.inl (.inl (.inl (.inl (.inr hm))))),
      fun hm => key (.inl (.inl (.inl (.inr hm)))), fun hm => key (.inl (.inl (.inr hm))),
      fun hm => key (.inl (.inr hm)), fun hm => key (.inr hm)⟩
  · have hreg : G.regular = F.regular ∩ S := by
      rw [hR.regular_eq]
      ext q
      exact and_congr_right fun hq => hS q hq.1
    have hposG : ∀ {w : Fin G.size} {q}, q ∈ unstableIn h G.field (G.saddle w) ∪
        stableIn h G.field (G.saddle w) → 0 < h q := by
      rintro w q (⟨γ, -, hp, rfl, -⟩ | ⟨γ, -, hp, rfl, -⟩)
      exacts [hp 0 self_mem_Iic, hp 0 self_mem_Ici]
    exact hG.pattern G B.contMDiff_map F (fun z => lo (SideFlow.mid z))
      (fun z => hi (SideFlow.mid z)) hreg
      (fun z q hq hm => (hR.mem_unstableIn q (hposG (.inl hm)) hq _).2 ⟨z, rfl, hm⟩)
      (fun z q hq hm => (hR.mem_stableIn q (hposG (.inr hm)) hq _).2 ⟨z, rfl, hm⟩)
      (fun z => hR.rise _ (G.saddle_mem z).1 (G.saddle_mem z).2.1)
      hmiddle x y D hx hy hD hpos hxy

end Canon.Sutured.BetweenData.IsProduct

end
