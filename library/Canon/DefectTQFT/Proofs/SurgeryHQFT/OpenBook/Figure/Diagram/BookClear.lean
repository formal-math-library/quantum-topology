/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.DefectTQFT.Proofs.SurgeryHQFT.OpenBook.Figure.Diagram.BookScene
import Canon.DefectTQFT.Proofs.SurgeryHQFT.OpenBook.Figure.Diagram.TransferPage
import Canon.DefectTQFT.Proofs.SurgeryHQFT.OpenBook.Figure.Diagram.RestTransfers
import Canon.DefectTQFT.Proofs.SurgeryHQFT.OpenBook.Figure.Diagram.StageCover

/-!
# The columns of a book are clear

Across the page the moved middle of a window is apart from every triangle that the flip leaves
alone and from every slot, and these are apart from each other.  So there is room for a slack, and
for a slack in the room the squeezed middles keep off them.

## Main definitions

* `Cell.IsBystander`, `Cell.windowPlace`, `Cell.windowMean`: what passes a window and where.

## Main results

* `Cell.across_bystander`: they are apart across.
* `Cell.exists_pos_windowRoom`: the room.
* `Cell.BookChoices.clear_of_room`: the columns are clear in it.
-/

open Set Filter Function Topology
open DefectTQFT.SurgeryHQFT.BendTransfer (across IsBend)
open DefectTQFT.SurgeryHQFT.OpenBook.Model

noncomputable section

namespace DefectTQFT.SurgeryHQFT.BendTransfer.IsBend

variable {ι : Type*} [Fintype ι] {m H : ℝ} {μ : ι → ℝ} {E : ι → ℂ} {L : ι → ℤ} {ℓ k : ℤ} {p : ℂ}

/-- A spectator is not seen over the mean. -/
theorem across_ne (h : IsBend m H μ E L ℓ p k) : across p ≠ across (∑ j, μ j • E j) := by
  rcases lt_trichotomy k ℓ with hk | hk | hk
  · exact (h.lt_across_mean fun _ _ => .inr hk).ne
  · intro e
    have hf := h.flat hk
    simp only [across] at e
    rw [Complex.sub_re, Complex.sub_im,
      show (∑ j, μ j • E j).im = p.im + 20 * (p.re - (∑ j, μ j • E j).re) by linarith,
      show p.im - (p.im + 20 * (p.re - (∑ j, μ j • E j).re)) =
        -(20 * (p.re - (∑ j, μ j • E j).re)) by ring, abs_neg, abs_mul,
      abs_of_pos (by norm_num : (0 : ℝ) < 20)] at hf
    exact lt_irrefl _ hf
  · exact (h.across_mean_lt fun _ _ => .inr hk).ne'

end DefectTQFT.SurgeryHQFT.BendTransfer.IsBend

namespace DefectTQFT.SurgeryHQFT.BendTransfer

variable {m H : ℝ} {ℓ ℓ' : ℤ} {z z' : ℂ}

/-- Points in different bands are apart across. -/
theorem across_lt_of_inBand (hH : 1000 ≤ H) (hz : InBand m H ℓ z) (hz' : InBand m H ℓ' z')
    (h : ℓ < ℓ') : across z < across z' := by
  have h₁ := abs_le.1 hz.1
  have h₂ := abs_le.1 hz.2
  have h₃ := abs_le.1 hz'.1
  have h₄ := abs_le.1 hz'.2
  have h₅ := mul_le_mul_of_nonneg_right (show (ℓ : ℝ) + 1 ≤ ℓ' by exact_mod_cast h)
    (show (0 : ℝ) ≤ H / 3 by linarith)
  simp only [across]
  linarith

/-- In a list that increases under a function the function is injective. -/
private theorem eq_of_pairwise_lt {α : Type*} {f : α → ℝ} {l : List α}
    (h : l.Pairwise fun a b => f a < f b) {a b : α} (ha : a ∈ l) (hb : b ∈ l) (e : f a = f b) :
    a = b := by
  induction l with
  | nil => simp at ha
  | cons c l ih =>
    obtain ⟨h₁, h₂⟩ := List.pairwise_cons.1 h
    rcases List.mem_cons.1 ha with rfl | ha' <;> rcases List.mem_cons.1 hb with rfl | hb'
    · rfl
    · exact absurd e (h₁ b hb').ne
    · exact absurd e.symm (h₁ a ha').ne
    · exact ih h₂ ha' hb'

end DefectTQFT.SurgeryHQFT.BendTransfer

namespace DefectTQFT.SurgeryHQFT.OpenBook.Cell

open Coordinates (slant straightPos straightScale)
open Stages (after bookFlips bookWord bookSchedule rowTable staticFlips wordFlips letterFlips
  letterPath turnTime flipStage legStrand pagePath isLaneExpansion_page bendShare bendShare_pos
  bendShare_mul_peak number)

variable {n : ℕ} {w : List (Fin (n - 1) × Bool)}

/-- The mean of the ends of the legs in a window, to which its middle moves. -/
def windowMean (w : List (Fin (n - 1) × Bool)) (k : Fin (bookFlips w).length) : ℂ :=
  ∑ m, bookWeight w k m • legEnd (bookSchedule w) k m

/-- The triangles that a flip leaves alone and the slots. -/
def IsBystander (w : List (Fin (n - 1) × Bool)) (k : Fin (bookFlips w).length)
    (x : Fin (4 * (n + 1)) ⊕ Fin n) : Prop :=
  ∀ b, x ≠ .inl ((bookFlips w)[k.1].pair b)

/-- The places of the triangles and slots in a window. -/
def windowPlace (w : List (Fin (n - 1) × Bool)) (k : Fin (bookFlips w).length) :
    Fin (4 * (n + 1)) ⊕ Fin n → ℂ :=
  Sum.elim (fun i => centroid (centres (bookWord w) ((bookSchedule w).depth (k.1 + 1)))
      (after (rowTable n) ((bookFlips w).take k.1) i))
    (centres (bookWord w) ((bookSchedule w).depth (k.1 + 1)))

/-- In a window the places stand still. -/
theorem stagePlace_of_window (k : Fin (bookFlips w).length) (x : Fin (4 * (n + 1)) ⊕ Fin n)
    {t : ℝ} (ht : |((bookFlips w).length : ℝ) * t - (k.1 + 1 / 2)| ≤ 1 / 10) :
    stagePlace (bookSchedule w) k.1 x t = windowPlace w k x := by
  rw [stagePlace, centres_time_of_window (bookSchedule w) k ht]
  rfl

/-- At rest the bystanders are spectators of the bend. -/
theorem exists_restSpectator {k : Fin (bookFlips w).length}
    (hk : k.1 < (staticFlips n).length) :
    ∃ (s : RestKind n) (back : Bool), windowMean w k =
        ∑ e, Stages.classWeight (flipLevel (restFlip s back)) (bendShare n) e • restEnd s back e ∧
      ∀ x, IsBystander w k x → ∃ c : RestSpectator s,
        x = Sum.map (number n) id c.1 ∧ windowPlace w k x = restPoint s c.1 := by
  obtain ⟨s, back, hf, hx⟩ := exists_restStage hk
  have hget : (bookFlips w)[k.1] = restFlip s back := by
    rw [← hf]
    exact List.getElem_append_left hk
  have hc := depth_restWindow (w := w) hk
  refine ⟨s, back, ?_, fun x hbx => ?_⟩
  · rw [windowMean, bookWeight, sum_faceWeight_smul, hget]
    refine Finset.sum_congr rfl fun e _ => ?_
    rw [← hget, legEnd_flipFace, hc, hget]
    rfl
  rcases x with i | i
  · obtain ⟨x, rfl⟩ := (number n).surjective i
    have hpair : ∀ b, s.flip.pair b ≠ number n x := fun b e => hbx b (congrArg Sum.inl (by
      rw [hget, ← e]
      cases back <;> rfl))
    refine ⟨⟨.inl x, fun b y hy => Sum.inl_injective hy ▸ hpair b⟩, rfl, ?_⟩
    rw [windowPlace, Sum.elim_inl, hc, show (bookFlips w).take k.1 = (staticFlips n).take k.1 from
      List.take_append_of_le_length hk.le, hx x hpair]
    rfl
  · exact ⟨⟨.inr i, fun _ _ h => by simp at h⟩, rfl, by rw [windowPlace, hc]; rfl⟩

/-- No spectator at rest is seen over the mean, and no two over each other. -/
theorem across_restSpectator {s : RestKind n} (back : Bool) (c : RestSpectator s) :
    across (restPoint s c.1) ≠ across
        (∑ e, Stages.classWeight (flipLevel (restFlip s back)) (bendShare n) e • restEnd s back e) ∧
      ∀ c' : RestSpectator s, across (restPoint s c.1) = across (restPoint s c'.1) → c = c' := by
  obtain ⟨r, t, hc⟩ := (exists_mem_restRun s c.1).2 c.2
  refine ⟨?_, fun c' e => ?_⟩
  · by_cases hs : s.home = 0
    · cases s with
      | middle =>
        have hμ := fun e => Stages.classWeight_nonneg (flipLevel (restFlip RestKind.middle back))
          (bendShare_pos 0).le (Stages.bendShare_le 0) e
        have h := across_middle_mean back _ hμ (Stages.sum_classWeight _ _)
        fin_cases r <;> cases t <;> simp [restRun] at hc
        · rw [hc]
          exact h.1.ne
        · rw [hc]
          exact h.2.ne'
      | _ => simp [RestKind.home] at hs
    · exact (isBend_rest s back hs (bendShare_pos n).le (bendShare_mul_peak n) c).across_ne
  · obtain ⟨r', t', hc'⟩ := (exists_mem_restRun s c'.1).2 c'.2
    have hH : 1000 ≤ Model.peak n := by
      have : (0 : ℝ) ≤ n := n.cast_nonneg
      simp only [Model.peak]
      linarith
    have hb := inBand_restPoint s c.1
    have hb' := inBand_restPoint s c'.1
    rw [(restRun_spec s r t c.1 hc).1] at hb
    rw [(restRun_spec s r' t' c'.1 hc').1] at hb'
    rcases lt_trichotomy r r' with h | rfl | h
    · exact absurd e (BendTransfer.across_lt_of_inBand hH hb hb'
        (BendTransfer.bandLevel_lt_iff.2 h)).ne
    · refine Subtype.ext (BendTransfer.eq_of_pairwise_lt (pairwise_restRun s r) ?_ ?_ e) <;>
        rw [List.mem_append]
      · cases t <;> simp [hc]
      · cases t' <;> simp [hc']
    · exact absurd e (BendTransfer.across_lt_of_inBand hH hb' hb
        (BendTransfer.bandLevel_lt_iff.2 h)).ne'

/-- In a letter the bystanders are spectators of the bend, and the strands stand apart. -/
theorem across_letterWindow {k : Fin (bookFlips w).length} {u : List (Fin (n - 1) × Bool)}
    {a : Fin (n - 1) × Bool} {v : List (Fin (n - 1) × Bool)} {j : Fin 9}
    (hW : bookWord w = u ++ a :: v)
    (hk : k.1 = (staticFlips n).length + (9 * u.length + j.1))
    {x : Fin (4 * (n + 1)) ⊕ Fin n} (hx : IsBystander w k x) :
    across (windowPlace w k x) ≠ across (windowMean w k) ∧
      ∀ x', IsBystander w k x' → across (windowPlace w k x) = across (windowPlace w k x') →
        x = x' := by
  obtain ⟨hf, hc⟩ := letterWindow_eq hW hk
  set τ := turnTime a.2 (j.1 + 1)
  have he : letterPath a τ = Stages.crossingCentres a.1 (Stages.letterDirection a.2 j) :=
    Stages.centres_letter a.1 a.2 _
  set g : Fin (4 * (n + 1)) ⊕ Fin n ≃ Stages.PageStrand n :=
    Equiv.sumCongr (Stages.wordIndex u) (Braid.strandPerm u)
  have hpage : ∀ y, IsBystander w k y → g y ∉ range (legStrand a j) ∧
      windowPlace w k y = pagePath a (flipStage j false) τ (g y) := by
    rintro (i | i) hi
    · refine ⟨?_, ?_⟩
      · rintro ⟨c, e⟩
        refine hi c (congrArg Sum.inl ?_)
        rw [hf]
        simp only [Stages.Flip.map, Stages.letterFlips, List.getElem_map]
        exact ((Equiv.symm_apply_eq _).2 (Sum.inl_injective e)).symm
      · have ht : (u.length : ℝ) + τ ∈ Icc (u.length : ℝ) (u.length + 1) :=
          ⟨le_add_of_nonneg_right (Stages.turnTime_nonneg _ _),
            add_le_add le_rfl (Stages.turnTime_le_one _ _)⟩
        have key := Stages.centroid_wordStage u a v (k := j.1) j.isLt.le ht i
        rw [Stages.centres_wordStage u a v ht, add_sub_cancel_left] at key
        rw [windowPlace, Sum.elim_inl, hc,
          show after (rowTable n) ((bookFlips w).take k.1) i =
            after (rowTable n) ((wordFlips (u ++ a :: v)).take (9 * u.length + j.1)) i by
              rw [hk, Stages.after_take_bookFlips, hW], key]
        rfl
    · exact ⟨fun ⟨c, e⟩ => Sum.inl_ne_inr e, by rw [windowPlace, hc]; rfl⟩
  have h := isLaneExpansion_page (k := j) (s := false) he
  have hζ := Stages.diagonal_turnTime a.2 j
  obtain ⟨hgx, hpx⟩ := hpage x hx
  refine ⟨?_, fun x' hx' e => ?_⟩
  · rw [hpx, windowMean, sum_bookWeight_legEnd hW hk]
    exact (h.isBend a.1 hζ (bendShare_pos n).le (bendShare_mul_peak n) ⟨_, hgx⟩).across_ne
  · obtain ⟨hgx', hpx'⟩ := hpage x' hx'
    rw [hpx, hpx'] at e
    refine g.injective (congrArg Subtype.val (Sum.inr_injective (BendTransfer.eq_of_pairwise_lt
      (h.pairwise_outer a.1 hζ) (a := .inr ⟨_, hgx⟩) (b := .inr ⟨_, hgx'⟩) ?_ ?_ e))) <;>
      obtain ⟨y, hy, hyc⟩ := h.covers ⟨_, _⟩ <;> exact List.mem_flatMap.2 ⟨y, hy, hyc⟩

/-- **Bystanders are apart from the mean and from each other across.** -/
theorem across_bystander {k : Fin (bookFlips w).length} {x : Fin (4 * (n + 1)) ⊕ Fin n}
    (hx : IsBystander w k x) :
    across (windowPlace w k x) ≠ across (windowMean w k) ∧
      ∀ x', IsBystander w k x' → across (windowPlace w k x) = across (windowPlace w k x') →
        x = x' := by
  rcases lt_or_ge k.1 (staticFlips n).length with hk | hk
  · obtain ⟨s, back, hmean, hspec⟩ := exists_restSpectator hk
    obtain ⟨c, rfl, hp⟩ := hspec x hx
    refine ⟨hp ▸ hmean ▸ (across_restSpectator back c).1, fun x' hx' e => ?_⟩
    obtain ⟨c', rfl, hp'⟩ := hspec x' hx'
    rw [hp, hp'] at e
    rw [(across_restSpectator back c).2 c' e]
  · obtain ⟨u, a, v, j, hW, hj⟩ := exists_letterWindow k hk
    exact across_letterWindow hW hj hx

/-- **The room in the windows**: three times the slack beside the means. -/
theorem exists_pos_windowRoom (w : List (Fin (n - 1) × Bool)) :
    ∃ δ > 0, ∀ k x, IsBystander w k x →
      3 * δ < |across (windowPlace w k x) - across (windowMean w k)| := by
  have hev : ∀ᶠ δ : ℝ in 𝓝 0, ∀ k x, IsBystander w k x →
      3 * δ < |across (windowPlace w k x) - across (windowMean w k)| := by
    refine eventually_all.2 fun k => eventually_all.2 fun x => ?_
    by_cases hx : IsBystander w k x
    · exact ((continuousAt_id.const_mul 3).eventually_lt continuousAt_const
        (by simpa [sub_eq_zero] using (across_bystander hx).1)).mono fun _ h _ => h
    · exact Eventually.of_forall fun _ h => absurd h hx
  obtain ⟨δ, h, (hδ : 0 < δ)⟩ := ((hev.filter_mono nhdsWithin_le_nhds).and
    (self_mem_nhdsWithin (s := Ioi (0 : ℝ)))).exists
  exact ⟨δ, hδ, h⟩

variable {s : BookShears w} {slack : ℝ}

/-- The column of a window stands at the mean of the ends. -/
theorem BookChoices.point_eq (C : BookChoices s slack) (k : Fin (bookFlips w).length) :
    C.point k = slant (straightPos n (windowMean w k)) := by
  have hB := C.isWindowMove k
  rw [BookChoices.point, columnPoint, Coordinates.SpiderMove.shiftVec, hB.origin_eq, hB.shift_eq,
    windowShift]
  congr 2
  refine Complex.ext ?_ ?_ <;>
    (simp [windowMean, straightPoint, toSpace, Coordinates.screenFrame,
      Coordinates.screenUnframe] <;> ring)

/-- The squeezed middles are below the slack. -/
theorem BookChoices.inner_lt_slack (C : BookChoices s slack) : C.inner < slack := by
  obtain ⟨k⟩ : Nonempty (Fin (bookFlips w).length) := ⟨⟨0, bookFlips_pos w⟩⟩
  have h := C.reach_lt k
  obtain ⟨j⟩ : Nonempty (Fin 4) := ⟨0⟩
  have hK : 0 ≤ C.edge k := le_trans
    (add_nonneg (div_nonneg (mul_nonneg zero_le_two (abs_nonneg _)) (abs_nonneg _)) (by norm_num))
    (C.edge_ge k j)
  have hS : 0 ≤ 2 * C.edge k * C.range / (MoveBall.rate / (12 * (bookFlips w).length)) *
      ∑ j, |(s.line k j).2.1| :=
    mul_nonneg (div_nonneg (by positivity [C.range_pos.le])
      (div_nonneg (by norm_num [MoveBall.rate]) (by positivity)))
      (Finset.sum_nonneg fun _ _ => abs_nonneg _)
  linarith [C.range_pos]

/-- **In room the squeezed middles keep off the triangles and slots that pass a window.** -/
theorem BookChoices.clear_of_room (C : BookChoices s slack) {δ : ℝ} (hslack : slack ≤ δ)
    (hroom : ∀ k x, IsBystander w k x →
      3 * δ < |across (windowPlace w k x) - across (windowMean w k)|)
    (k : Fin (bookFlips w).length) (z : ℂ)
    (hz : (∃ i, (∀ b, (bookFlips w)[k.1].pair b ≠ i) ∧
        z = centroid (centres (bookWord w) ((bookSchedule w).depth (k.1 + 1)))
          (after (rowTable n) ((bookFlips w).take k.1) i)) ∨
      ∃ i, z = centres (bookWord w) ((bookSchedule w).depth (k.1 + 1)) i) :
    straightScale n * C.inner ≤ |(slant (straightPos n z)).re - (C.point k).re| := by
  obtain ⟨x, hx, rfl⟩ : ∃ x, IsBystander w k x ∧ z = windowPlace w k x := by
    rcases hz with ⟨i, hi, rfl⟩ | ⟨i, rfl⟩
    · exact ⟨.inl i, fun b e => hi b (Sum.inl_injective e).symm, rfl⟩
    · exact ⟨.inr i, fun _ => Sum.inr_ne_inl, rfl⟩
  rw [C.point_eq, Coordinates.slant_straightPos_re, Coordinates.slant_straightPos_re]
  have e : ∀ y y' : ℂ, mid n + straightScale n * ((slant y).re - mid n) -
      (mid n + straightScale n * ((slant y').re - mid n)) =
      straightScale n * (across y - across y') := fun y y' => by
    rw [across_eq_slant, across_eq_slant]
    ring
  rw [e, abs_mul, abs_of_pos (Coordinates.straightScale_pos n)]
  exact mul_le_mul_of_nonneg_left
    (by linarith [C.inner_lt_slack, C.inner_pos, hroom k x hx])
    (Coordinates.straightScale_pos n).le

end DefectTQFT.SurgeryHQFT.OpenBook.Cell

end
