/-
Where the ribbons of a picture with legs cross a depth next to the rim.
-/
import Canon.Bridge.Proofs.GilmerMasbaum.PointNets.RibbonSets

/-!
# A picture cut at a depth

Let the thin ribbons of a picture with legs at the parameter zero have their lower part deep in the
handlebody, their upper part outside it and the legs in the sectors next to the depth `w`.  Then
they meet the frontier of the core at depth `w` only on the legs, once on each line, and there they
are the cables of the banded points.

## Main definitions

* `Canon.BHMVPlanar.strandPlace`: the place in the row of the legs of a strand of the cables.

## Main results

* `Canon.BHMVPlanar.ribbonPoint_mem_frontier_iff`
* `Canon.BHMVPlanar.legStart_side`
* `Canon.BHMVPlanar.ribbonPoint_crossTime`
-/

noncomputable section

open Set Function
open Canon.PlanarMatching (petalSize bundleSize)
open Canon.Skein.LineKink (Space)
open GilmerMasbaum (sectorSet sectorHeight rimRadius rimCollar collarCore openCore lineCollar)
open scoped Manifold ContDiff

namespace Canon.BHMVPlanar

variable {g n : ℕ}

/-- The place in the row of the legs of a strand of the cables. -/
def strandPlace (c : Fin n → ℕ) (j : Fin (∑ i, c i)) : Fin (bundleSize c) :=
  legPlace c (finSigmaFinEquiv.symm j).1 (finSigmaFinEquiv.symm j).2

theorem injective_strandPlace (c : Fin n → ℕ) : Injective (strandPlace c) := by
  have key : ∀ z z' : Σ i, Fin (c i), legPlace c z.1 z.2 = legPlace c z'.1 z'.2 → z = z' := by
    rintro ⟨i₁, k₁⟩ ⟨i₂, k₂⟩ h
    have h' := congrArg (legStrand c) h
    simp only [legStrand, legPlace, Fin.cast_cast, Fin.cast_eq_self,
      Equiv.symm_apply_apply] at h'
    obtain ⟨rfl, h''⟩ := Sigma.mk.inj h'
    rw [Fin.rev_injective (eq_of_heq h'')]
  exact fun j j' h => finSigmaFinEquiv.symm.injective (key _ _ h)

theorem surjective_strandPlace (c : Fin n → ℕ) : Surjective (strandPlace c) := fun q => by
  obtain ⟨i, k, rfl⟩ := exists_legPlace c q
  refine ⟨finSigmaFinEquiv ⟨i, k⟩, ?_⟩
  show (fun z : Σ i, Fin (c i) => legPlace c z.1 z.2)
    (finSigmaFinEquiv.symm (finSigmaFinEquiv ⟨i, k⟩)) = _
  rw [Equiv.symm_apply_apply]

/-- The height along a leg of a strand runs against the parameter of the strand by its sign. -/
theorem neg_legSign_mul_mem (c : Fin n → ℕ) (q : Fin (bundleSize c)) {t : ℝ}
    (ht : t ∈ Icc (-1 : ℝ) 1) : -legSign c q * t ∈ Icc (-1 : ℝ) 1 := by
  obtain ⟨h1, h2⟩ := ht
  rw [legSign]
  split_ifs <;> constructor <;> linarith

variable {S : BordismB.ExtendedSurface} {P : WRT.BandedPoints S}
  {e : S.surface.toOther.reverse.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ Canon.HandlebodyProfile.Surface g}
  {a b : Fin g → ℕ} (D : PlanarMatching 0 (petalSize a + bundleSize P.colour))
  (E : PlanarMatching 0 (petalSize b + bundleSize P.colour)) {ε w : ℝ}

/-- **The cables are crossings**: at a depth next to the rim a strand of the cables is where the
segments of the ribbon of its leg cross the depth. -/
theorem ribbonPoint_crossTime
    (hint : ∀ i, ∀ t ∈ Icc (-1 : ℝ) 1,
      e (P.interval i t) = rimPoint g (rimSlope g P.colour ε i t))
    (hε : IsThin g P.colour ε) (hw : (3 * (g : ℝ) + 2) ^ 2 - crossWindow g < rimRadius g w ^ 2)
    (j : Fin P.strandCount) {t : ℝ} (ht : t ∈ Icc (-1 : ℝ) 1) :
    ribbonPoint ε (framedPiece D E (legStart a b P.colour (strandPlace P.colour j))
        (0, crossTime a b P.colour (strandPlace P.colour j) w ε
          (-legSign P.colour (strandPlace P.colour j) * t)))
        (-legSign P.colour (strandPlace P.colour j) * t) =
      lineCollar (rimCollar e) (w, P.cable j t) := by
  set q := strandPlace P.colour j
  have hst := neg_legSign_mul_mem P.colour q ht
  have e1 := snd_track_crossTime (q := q) D E hε hw hst
  have hy := (GilmerMasbaum.abs_sectorHeight_sub_lt (sectorSlope_mem q hε hst) hw).le
  rw [← e1] at hy
  have hslope : sectorSlope g P.colour q ε (-legSign P.colour q * t) =
      strandSlope g P.colour (finSigmaFinEquiv.symm j).1 (finSigmaFinEquiv.symm j).2 - ε * t := by
    have h2 : legSign P.colour q ^ 2 = 1 := by rw [legSign]; split_ifs <;> norm_num
    rw [sectorSlope, show legSlope g P.colour q = _ from
      legSlope_legPlace g P.colour (finSigmaFinEquiv.symm j).1 (finSigmaFinEquiv.symm j).2]
    linear_combination (-(ε * t)) * h2
  rw [ribbonPoint_legStart_eq_sectorPoint D E ε _ hy, e1, hslope,
    GilmerMasbaum.lineCollar_cable hint w j ht]

variable (he : Canon.IsOrientationPreserving S.surface.toOther.reverse.orientation
    (Canon.StandardCollar.orientation g) e)
  (hleg : ∀ v ∈ legRibbons g P.colour ε, v ∉ sectorSet g P.colour ε →
    v ∈ openCore (rimCollar e) w ∨ v ∉ standardHandlebodyUnion [g])
include he hleg

/-- **Where the ribbons meet the frontier of the core**: on the legs at their crossing times. -/
theorem ribbonPoint_mem_frontier_iff (hε : IsThin g P.colour ε)
    (hw : (3 * (g : ℝ) + 2) ^ 2 - crossWindow g < rimRadius g w ^ 2)
    (hlow : ∀ v ∈ lowerRibbons D ε, v ∈ openCore (rimCollar e) w)
    (hup : ∀ v ∈ upperRibbons E ε, v ∉ standardHandlebodyUnion [g])
    (p : Place a b P.colour) {u : ℝ} (hu : u ∈ Ico (0 : ℝ) 1) {t : ℝ}
    (ht : t ∈ Icc (-1 : ℝ) 1) :
    ribbonPoint ε (framedPiece D E p (0, u)) t ∈ frontier (collarCore (rimCollar e) w) ↔
      ∃ j, legStart a b P.colour (strandPlace P.colour j) = p ∧
        u = crossTime a b P.colour (strandPlace P.colour j) w ε t := by
  have hcol := GilmerMasbaum.isBoundaryCollar_rimCollar e he
  constructor
  · intro hf
    obtain ⟨hnc, hH⟩ : ribbonPoint ε (framedPiece D E p (0, u)) t ∉ openCore (rimCollar e) w ∧
        ribbonPoint ε (framedPiece D E p (0, u)) t ∈ standardHandlebodyUnion [g] := by
      rw [(GilmerMasbaum.isCompact_collarCore hcol w).isClosed.frontier_eq,
        GilmerMasbaum.interior_collarCore hcol] at hf
      exact ⟨hf.2, GilmerMasbaum.collarCore_subset w hf.1⟩
    have hv : ribbonPoint ε (framedPiece D E p (0, u)) t ∈ ⋃ p, pieceRibbon D E p ε :=
      mem_iUnion.2 ⟨p, mem_image2_of_mem (Ico_subset_Icc_self hu) ht⟩
    rcases tilt_cases p with h | ⟨q₀, rfl⟩
    · exfalso
      rcases p with l | l
      · refine hnc (hlow _ (mem_iUnion₂.2 ⟨l, (track_inl D E l h).2, ?_⟩))
        rw [← pieceRibbon_inl D E l h]
        exact mem_image2_of_mem (Ico_subset_Icc_self hu) ht
      · refine hup _ (mem_iUnion₂.2 ⟨l, (track_inr D E l h).2, ?_⟩) hH
        rw [← pieceRibbon_inr D E l h]
        exact mem_image2_of_mem (Ico_subset_Icc_self hu) ht
    · obtain ⟨j, rfl⟩ := surjective_strandPlace P.colour q₀
      refine ⟨j, rfl, ?_⟩
      set q := strandPlace P.colour j
      have hs : ribbonPoint ε (framedPiece D E (legStart a b P.colour q) (0, u)) t
          ∈ legRibbons g P.colour ε := by
        rw [iUnion_pieceRibbon] at hv
        rcases hv with (h | h) | h
        exacts [absurd (hlow _ h) hnc, absurd hH (hup _ h), h]
      obtain ⟨i₁, k₁, t₁, -, y, hy, ev⟩ : ribbonPoint ε
          (framedPiece D E (legStart a b P.colour q) (0, u)) t ∈ sectorSet g P.colour ε :=
        by_contra fun h => (hleg _ hs h).elim hnc fun h' => h' hH
      have ey : y = (track D E (legStart a b P.colour q) u).2 := by
        have := congrArg (fun v : Space => v 1) ev
        rw [ribbonPoint_legStart] at this
        simpa [GilmerMasbaum.sectorPoint, legRibbonPoint] using this
      subst ey
      rw [ribbonPoint_legStart_eq_sectorPoint D E ε t hy,
        GilmerMasbaum.sectorPoint_mem_frontier_iff he hy] at hf
      exact (snd_track_eq_sectorHeight_iff D E hε hw ht).1 hf
  · rintro ⟨j, rfl, rfl⟩
    set q := strandPlace P.colour j
    have e1 := snd_track_crossTime (q := q) D E hε hw ht
    have hy := (GilmerMasbaum.abs_sectorHeight_sub_lt (sectorSlope_mem q hε ht) hw).le
    rw [← e1] at hy
    rw [ribbonPoint_legStart_eq_sectorPoint D E ε t hy,
      GilmerMasbaum.sectorPoint_mem_frontier_iff he hy]
    exact e1

omit he in
/-- **The sides of a leg**: it starts in the core if its sign is `-1`, and ends in it otherwise. -/
theorem legStart_side
    (hlegs : ∀ v ∈ legRibbons g P.colour ε, v ∈ sectorSet g P.colour ε ∨
      (v ∈ standardHandlebodyUnion [g] ∧
        v 0 ^ 2 + v 1 ^ 2 ≤ (3 * (g : ℝ) + 2) ^ 2 - crossWindow g / 2) ∨
      (v ∉ standardHandlebodyUnion [g] ∧ (3 * (g : ℝ) + 2) ^ 2 < v 0 ^ 2 + v 1 ^ 2))
    (q : Fin (bundleSize P.colour)) :
    ((framedPiece D E (legStart a b P.colour q) (0, 0)).proj ∈ collarCore (rimCollar e) w ↔
        -legSign P.colour q = 1) ∧
      ((framedPiece D E (legStart a b P.colour q) (0, 1)).proj ∈ collarCore (rimCollar e) w ↔
        -legSign P.colour q = -1) := by
  obtain ⟨w0, w1⟩ := crossWindow_mem g
  obtain ⟨y0, y1⟩ := crossHeight_mem g
  have hg : (0 : ℝ) ≤ g := Nat.cast_nonneg g
  have hend : ∀ u : ℝ, u ∈ Icc (0 : ℝ) 1 →
      ((track D E (legStart a b P.colour q) u).2 = 0 →
        (framedPiece D E (legStart a b P.colour q) (0, u)).proj ∈
          collarCore (rimCollar e) w) ∧
      ((track D E (legStart a b P.colour q) u).2 = netHeight g →
        (framedPiece D E (legStart a b P.colour q) (0, u)).proj ∉
          collarCore (rimCollar e) w) := by
    intro u hu
    have hl : (framedPiece D E (legStart a b P.colour q) (0, u)).proj ∈
        legRibbons g P.colour ε := by
      have h := mem_image2_of_mem (f := fun u t =>
        ribbonPoint ε (framedPiece D E (legStart a b P.colour q) (0, u)) t) hu
        (show (0 : ℝ) ∈ Icc (-1 : ℝ) 1 by norm_num)
      rw [← pieceRibbon.eq_def, pieceRibbon_legStart, ribbonPoint_zero] at h
      obtain ⟨y, hy, t, ht, e'⟩ := h
      exact ⟨q, t, ht, y, hy, e'⟩
    have hc1 : ((framedPiece D E (legStart a b P.colour q) (0, u)).proj : Space) 1 =
        (track D E (legStart a b P.colour q) u).2 := by
      rw [proj_framedPiece]
      rfl
    constructor
    · intro h0
      rw [h0] at hc1
      have hns : (framedPiece D E (legStart a b P.colour q) (0, u)).proj ∉
          sectorSet g P.colour ε := by
        rintro ⟨i₁, k₁, t₁, -, y, hy, e'⟩
        rw [← e'] at hc1
        simp [GilmerMasbaum.sectorPoint] at hc1
        rw [hc1] at hy
        linarith [(abs_le.1 hy).1]
      rcases hlegs _ hl with h | h | h
      · exact absurd h hns
      · exact GilmerMasbaum.openCore_subset_collarCore w
          ((hleg _ hl hns).resolve_right fun h' => h' h.1)
      · exfalso
        obtain ⟨h1, h2⟩ := legSlope_mem (g := g) P.colour q
        have hx := leg_mem (g := g) ⟨h1.le, h2.le⟩ 0
        have e0 : ((framedPiece D E (legStart a b P.colour q) (0, u)).proj : Space) 0 =
            legSlope g P.colour q * legLevel g 0 := by
          rw [proj_framedPiece]
          show (track D E (legStart a b P.colour q) u).1 = _
          rw [track_legStart] at h0 ⊢
          rw [← h0]
          rfl
        have := h.2
        rw [hc1, e0] at this
        nlinarith [hx.1, hx.2]
    · intro hY hm
      have hv : (framedPiece D E (legStart a b P.colour q) (0, u)).proj ∈
          standardHandlebodyUnion [g] := GilmerMasbaum.collarCore_subset w hm
      generalize (framedPiece D E (legStart a b P.colour q) (0, u)).proj = v at hc1 hv
      rw [hY, netHeight] at hc1
      rw [show v = (!₂[v 0, v 1, v 2] : Space) by ext i; fin_cases i <;> rfl,
        mem_handlebody_iff] at hv
      nlinarith [hv.1, sq_nonneg (v 0)]
  obtain ⟨e0, e1⟩ := legRise_zero_one g (petalSize a) (petalSize b)
  have h0 := hend 0 ⟨le_rfl, zero_le_one⟩
  have h1 := hend 1 ⟨zero_le_one, le_rfl⟩
  simp only [track_legStart, legTime, legTrack, legSign] at h0 h1 ⊢
  by_cases hev : Even (q : ℕ)
  · simp only [if_pos hev, sub_zero, sub_self, e0, e1] at h0 h1 ⊢
    exact ⟨iff_of_false (h0.2 trivial) (by norm_num), iff_of_true (h1.1 trivial) (by norm_num)⟩
  · simp only [if_neg hev, e0, e1] at h0 h1 ⊢
    exact ⟨iff_of_true (h0.1 trivial) (by norm_num), iff_of_false (h1.2 trivial) (by norm_num)⟩

end Canon.BHMVPlanar

end
