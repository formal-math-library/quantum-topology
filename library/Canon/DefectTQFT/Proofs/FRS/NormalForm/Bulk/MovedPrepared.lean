/-
Prepared networks moved by isotopies which carry frames to frames.
-/
import Canon.DefectTQFT.Proofs.FRS.NormalForm.Bulk.Moved
import Canon.DefectTQFT.Proofs.FRS.NormalForm.Bulk.Prepared
import Canon.DefectTQFT.Proofs.FRS.Transport.Collar
import Canon.Lemmas.DefectTQFT.FRS.NormalForm.Bulk.ColumnCoords

/-!
# Prepared networks under motions

A motion which is flat on the planar ribbons, keeps the region and carries the frames onto others
makes a prepared network prepared in these, provided the moved vertical ribbons do not wind there.

## Main results

* `DefectTQFT.FRS.Network.Motion.IsFlatOnPlanar.isPrepared_moved`.
-/

open CategoryTheory Set

noncomputable section

universe w v u

namespace DefectTQFT.FRS.Network.Motion

variable {k : Type w} [Semiring k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [BraidedCategory C]
  [RightRigidCategory C] {A : C} [FrobeniusObj A] {X : WorldSheet k A} {D : Double X}
  {N : Network X} {G : N.Motion} {depth : X.carrier → ℝ} {proj : X.carrier → X.carrier}
  {F F' : ∀ b, BulkFrame X b}

/-- A motion which keeps the closed region and fixes the double keeps the region. -/
theorem isInRegion_moved (hN : N.IsInRegion D)
    (hregion : ∀ p, (G.toDiffeomorph p).2 ^ 2 ≤ D.height (G.toDiffeomorph p).1 ↔
      p.2 ^ 2 ≤ D.height p.1)
    (hfix : ∀ s, G.toDiffeomorph (D.incl s) = D.incl s) : G.moved.IsInRegion D := by
  have hlevel : ∀ p, (G.toDiffeomorph p).2 ^ 2 = D.height (G.toDiffeomorph p).1 ↔
      p.2 ^ 2 = D.height p.1 := by
    refine fun p => ⟨fun hp => ?_, fun hp => ?_⟩
    · obtain ⟨s, hs⟩ : G.toDiffeomorph p ∈ range D.incl := D.range_incl.symm ▸ hp
      rw [show p = D.incl s from G.toDiffeomorph.injective (hs.symm.trans (hfix s).symm)]
      exact D.range_incl.subset (mem_range_self s)
    · obtain ⟨s, rfl⟩ : p ∈ range D.incl := D.range_incl.symm ▸ hp
      rw [hfix s]
      exact hp
  exact ⟨fun r s hs => lt_of_le_of_ne ((hregion _).2 (hN.inner r s hs).le) fun e =>
    (hN.inner r s hs).ne ((hlevel _).1 e), fun b hb => (hlevel _).2 (hN.free_end b hb)⟩

/-- **Prepared networks move along.** -/
theorem IsFlatOnPlanar.isPrepared_moved (hG : G.IsFlatOnPlanar)
    (hN : N.IsPrepared D depth proj F) (hbase : ∀ b, ∀ q ∈ frameRect, G.base (F b q) = F' b q)
    (hdisj : ∀ b b', b ≠ b' → Disjoint (F' b '' (F' b).dom) (F' b' '' (F' b').dom))
    (hregion : ∀ p, (G.toDiffeomorph p).2 ^ 2 ≤ D.height (G.toDiffeomorph p).1 ↔
      p.2 ^ 2 ≤ D.height p.1)
    (hfix : ∀ s, G.toDiffeomorph (D.incl s) = D.incl s)
    (hcol : ∀ b above r, N.IsVertical b above r →
      IsPlainColumn D.height (F' b) above (G.moved.strand r) (G.moved.framing r)) :
    G.moved.IsPrepared D (fun y => depth (G.base.symm y))
      (fun y => G.base (proj (G.base.symm y))) F' := by
  have himg : ∀ b, F' b '' frameRect = G.base '' (F b '' frameRect) := fun b => by
    rw [image_image]
    exact image_congr fun q hq => (hbase b q hq).symm
  exact
  { assembled := G.isAssembled_moved hN.assembled
    isCollar := hN.isCollar.comp_symm G.base
    shifted := hG.isShiftedBoundary_moved hN.shifted
    faces := hG.hasDiscFaces_moved hN.faces
    slice := fun r hr _ hs => hG.slice hN.slice r hr hs
    inside := fun r hr _ hs => hG.inside hN.inside r hr hs
    framing := fun r hr hpos s hs =>
      hG.framing_eq hr (Ioo_subset_Icc_self hs) (hN.framing r hr hpos s hs)
    leg := fun b r hr => hG.leg hr.isPlanar (hN.leg b r hr)
    deep := fun b q hq => by
      show 1 < depth (G.base.symm (F' b q))
      rw [← hbase b q hq, G.base.symm_apply_apply]
      exact hN.deep b q hq
    disjoint := hdisj
    region := isInRegion_moved hN.region hregion hfix
    clear := fun b =>
    { field := fun c hc q hq => by
        show G.base (N.plaque c q) = _
        rw [(hN.clear b).field c hc q hq]
        exact hbase b _ ⟨⟨by linarith [hq.1.1], by linarith [hq.1.2]⟩, by linarith [hq.2.1],
          by linarith [hq.2.2]⟩
      coupon := fun c hc => by
        show Disjoint ((fun q => G.base (N.plaque c q)) '' RibbonGraphB.unitSquare) _
        rw [← image_image G.base (N.plaque c), himg b]
        exact (disjoint_image_iff (EquivLike.injective G.base)).2 ((hN.clear b).coupon c hc)
      shadow := fun q hq => by
        rw [hG.shadow_moved, ← hbase b q hq, (EquivLike.injective G.base).mem_set_image]
        exact (hN.clear b).shadow q hq
      vertical := fun b' above r hr s hs hmem => by
        by_contra hne
        obtain ⟨g, hmono, h0, h1, hp, -⟩ := (hcol b' above r hr).profile
        rw [hp s hs] at hmem
        have hg : g s ∈ Icc (0 : ℝ) 1 :=
          ⟨h0 ▸ hmono (left_mem_Icc.2 zero_le_one) hs hs.1,
            h1 ▸ hmono hs (right_mem_Icc.2 zero_le_one) hs.2⟩
        exact disjoint_left.1 (hdisj b' b hne)
          (mem_image_of_mem _ ((F' b').rect_subset (columnPoint_mem above hg)))
          (image_mono (F' b).rect_subset hmem)
      column := fun above r hr => hcol b above r hr } }

end DefectTQFT.FRS.Network.Motion

end
