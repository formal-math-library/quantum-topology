/-
Charts adapted to incidence loci.
-/
import Canon.Lemmas.AlgebraicGeometry.CautisKamnitzer.Equations.CrossSwap
import Canon.Lemmas.AlgebraicGeometry.CautisKamnitzer.Loci.Cap

/-!
# Charts adapted to incidence loci

Over a local ring a pair of chains related by a crossing lies in the charts of one word, or in the
charts of a word with different letters at the place of the crossing and of that word with the two
letters exchanged; a chain in the correspondences of one or two caps lies in the chart of a word
with different letters at each of their places.  So the local equations computed in these charts
describe the loci everywhere.

## Main results

* `CautisKamnitzer.Chain.isFramedBy_iff_residue`: framing is decided at the closed point.
* `CautisKamnitzer.Chain.exists_crossChart`, `CautisKamnitzer.Chain.exists_crossChart_pair`
* `CautisKamnitzer.Chain.exists_capCrossChart`
* `CautisKamnitzer.Chain.exists_capChart`, `CautisKamnitzer.Chain.exists_capChart_pair`
-/

noncomputable section

namespace CautisKamnitzer

open Submodule

variable {N n m i j a : ℕ}

namespace Chain

/-- A chain framed near the closed point of a local ring is framed. -/
theorem isFramedBy_of_nhds {A : Type} [CommRing A] {L : Chain A N m} {s : Frame N m} {g : A}
    (hg : IsUnit g) (h : (L.map (algebraMap A (Localization.Away g))).IsFramedBy s) :
    L.IsFramedBy s := by
  have := h.map (IsLocalization.Away.lift g (g := RingHom.id A) hg : Localization.Away g →+* A)
  rwa [map_map, IsLocalization.Away.lift_comp, map_id] at this

/-- Over a local ring every chain is framed by the stacks of some word. -/
theorem exists_word_of_isLocalRing {A : Type} [CommRing A] [IsLocalRing A] (hm : m ≤ N)
    (L : Chain A N m) : ∃ w : ℕ → Fin 2, L.IsFramedBy (stackFrame w hm) := by
  obtain ⟨g, hg, w, hw⟩ :=
    exists_isFramedBy_stackFrame hm L (IsLocalRing.closedPoint A)
  exact ⟨w, isFramedBy_of_nhds (not_not.1 fun h => hg ((IsLocalRing.mem_maximalIdeal g).2 h)) hw⟩

/-- **Over a local ring framing is decided at the closed point.** -/
theorem isFramedBy_iff_residue {A : Type} [CommRing A] [IsLocalRing A] (hm : m ≤ N)
    (L : Chain A N m) (s : Frame N m) :
    (L.map (IsLocalRing.residue A)).IsFramedBy s ↔ L.IsFramedBy s := by
  refine ⟨fun h k => ?_, fun h => h.map _⟩
  obtain ⟨w, hw⟩ := exists_word_of_isLocalRing hm L
  obtain ⟨M, hM⟩ := hw k
  obtain ⟨M', hM'⟩ := h k
  refine hM.isFramed_iff.2 ?_
  have hu := (hM.coordMap (IsLocalRing.residue A)).isUnit_det hM'
  rw [Matrix.submatrix_map, ← RingHom.mapMatrix_apply, ← RingHom.map_det] at hu
  exact (isUnit_map_iff (IsLocalRing.residue A) _).1 hu

/-- Over a field a chain in the correspondence lies in the chart of an inserted word. -/
theorem exists_insertion_of_field {F : Type} [Field F] (hj : j ≤ n) (hN : n + 2 ≤ N)
    {K : Chain F N n} {L : Chain F N (n + 2)} (h : CapRel j K L) {w : ℕ → Fin 2}
    (hK : K.IsFramedBy (stackFrame w (show n ≤ N by omega))) :
    ∃ w', IsPairInsertion j w w' ∧ L.IsFramedBy (stackFrame w' hN) := by
  obtain ⟨g, hg, w', hw', hL⟩ :=
    exists_nhds_isFramedBy_insertion hj hN h hK ⟨⊥, Ideal.isPrime_bot⟩
  exact ⟨w', hw', isFramedBy_of_nhds (Ne.isUnit fun e => hg (by rw [e]; exact zero_mem _)) hL⟩

/-- Chains over a field related by a crossing are equal or both lie in the correspondence of the
cap. -/
theorem CrossRel.eq_or_map_shift_le {F : Type} [Field F] (hm : m ≤ N) {L L' : Chain F N m}
    (h : CrossRel a L L') (ha : a + 2 ≤ m) :
    L = L' ∨ (L.member (a + 2)).map (shift F N) ≤ L.member a := by
  by_cases he : L.member (a + 1) = L'.member (a + 1)
  · exact Or.inl (h.eq_of_member_eq he)
  refine Or.inr fun x hx => ?_
  have hx₁ : x ∈ L.member (a + 1) := L.map_shift_member (show a + 1 < m by omega) hx
  have hx₂ : x ∈ L'.member (a + 1) := by
    refine L'.map_shift_member (show a + 1 < m by omega) ?_
    rwa [← h (a + 2) ha (by omega)]
  obtain ⟨w, hw⟩ := exists_word_of_field hm L
  obtain ⟨t, M, hM, e⟩ := exists_isStepCoord hw (k := a) (by omega)
  rw [e] at hx₁
  obtain ⟨l, hl, y, hy, rfl⟩ := mem_sup.1 hx₁
  obtain ⟨c, rfl⟩ := mem_span_singleton.1 hy
  rcases eq_or_ne c 0 with rfl | hc
  · rwa [zero_smul, add_zero]
  refine absurd ((L.isMemberOfIndex_member (k := a + 1) (by omega)).eq_of_le
    (L'.isMemberOfIndex_member (by omega)) ?_) he
  have hl' : l ∈ L'.member (a + 1) :=
    L'.member_mono a.le_succ (h a (by omega) (by omega) ▸ hl)
  rw [e]
  refine sup_le ((h a (by omega) (by omega)).le.trans (L'.member_mono a.le_succ))
    ((span_singleton_le_iff_mem _ _).2 ?_)
  exact ((L'.member (a + 1)).smul_mem_iff hc).1 (((L'.member (a + 1)).add_mem_iff_right hl').1 hx₂)

/-- **Charts of a cap.** -/
theorem exists_capChart {A : Type} [CommRing A] [IsLocalRing A] (hj : j ≤ n) (hN : n + 2 ≤ N)
    {L : Chain A N (n + 2)} (hL : L.member (j + 2) = (L.member j).comap (shift A N)) :
    ∃ w : ℕ → Fin 2, L.IsFramedBy (stackFrame w hN) ∧ w (j + 1) ≠ w j := by
  suffices hres : ∃ w : ℕ → Fin 2,
      (L.map (IsLocalRing.residue A)).IsFramedBy (stackFrame w hN) ∧ w (j + 1) ≠ w j by
    obtain ⟨w, hw, hwj⟩ := hres
    exact ⟨w, (isFramedBy_iff_residue hN L _).1 hw, hwj⟩
  have h := ((CapRel.iff_eq_dropPair hj hN hL).2 rfl).map hN (IsLocalRing.residue A)
  obtain ⟨u, hu⟩ := exists_word_of_field (show n ≤ N by omega)
    ((L.dropPair hj hN hL).map (IsLocalRing.residue A))
  obtain ⟨w, hw, hLw⟩ := exists_insertion_of_field hj hN h hu
  exact ⟨w, hLw, hw.2.1⟩

/-- **Charts of two caps.** -/
theorem exists_capChart_pair {A : Type} [CommRing A] [IsLocalRing A] (hij : i < j) (hj : j ≤ n)
    (hN : n + 2 ≤ N) {L : Chain A N (n + 2)}
    (hLi : L.member (i + 2) = (L.member i).comap (shift A N))
    (hLj : L.member (j + 2) = (L.member j).comap (shift A N)) :
    ∃ w : ℕ → Fin 2,
      L.IsFramedBy (stackFrame w hN) ∧ w (i + 1) ≠ w i ∧ w (j + 1) ≠ w j := by
  suffices hres : ∃ w : ℕ → Fin 2, (L.map (IsLocalRing.residue A)).IsFramedBy (stackFrame w hN) ∧
      w (i + 1) ≠ w i ∧ w (j + 1) ≠ w j by
    obtain ⟨w, hw, hwij⟩ := hres
    exact ⟨w, (isFramedBy_iff_residue hN L _).1 hw, hwij⟩
  have hrel := ((CapRel.iff_eq_dropPair hj hN hLj).2 rfl).map hN (IsLocalRing.residue A)
  have hi := L.member_map_eq_comap (show i ≤ n by omega) hN hLi (IsLocalRing.residue A)
  generalize L.map (IsLocalRing.residue A) = K at hrel hi ⊢
  generalize (L.dropPair hj hN hLj).map (IsLocalRing.residue A) = M at hrel ⊢
  rcases Nat.lt_or_ge (i + 1) j with hlt | hge
  · -- the cap at `i` is kept by dropping the pair at `j`
    obtain ⟨l, rfl⟩ : ∃ l, n = l + 2 := ⟨n - 2, by omega⟩
    have hM : M.member (i + 2) = (M.member i).comap (shift _ N) := by
      rw [← hrel.1 (i + 2) (by omega), ← hrel.1 i (by omega)]
      exact hi
    obtain ⟨u, hu, hui⟩ := exists_capChart (show i ≤ l by omega) (show l + 2 ≤ N by omega) hM
    obtain ⟨w, hw, hLw⟩ := exists_insertion_of_field hj hN hrel hu
    exact ⟨w, hLw, by rwa [hw.1 (i + 1) hlt, hw.1 i (by omega)], hw.2.1⟩
  · obtain rfl : j = i + 1 := by omega
    obtain ⟨u, hu⟩ := exists_word_of_field (show n ≤ N by omega) M
    obtain ⟨w, hw, hwj⟩ := IsPairInsertion.exists_of_letter (i + 1) u (1 - u i)
    have hwi : w i = u i := hw.1 i (by omega)
    refine ⟨w, ?_, by rw [hwi, hwj]; omega, hw.2.1⟩
    refine hrel.isFramedBy_right hw hj hN hu ?_
    let v : ℕ → Fin 2 := fun l => if l < i then u l else w (l + 2)
    have hv : IsPairInsertion i v w :=
      ⟨fun l hl => by simp only [v, if_pos hl]; exact hw.1 l (by omega),
        by rw [hwi, hwj]; omega, fun l hl => by simp only [v, if_neg (not_lt.2 hl)]⟩
    have hsmall : CapRel i (K.take (show i ≤ n + 2 by omega))
        (K.take (show i + 2 ≤ n + 2 by omega)) := by
      refine ⟨fun k hk => by rw [member_take _ _ (by omega), member_take _ _ hk],
        fun k hk hki => ?_⟩
      obtain rfl : k = i := le_antisymm hki hk
      rw [member_take _ _ le_rfl, member_take _ _ le_rfl]
      exact hi
    have htake : (K.take (show i ≤ n + 2 by omega)).IsFramedBy
        (stackFrame v (show i ≤ N by omega)) := isFramedBy_of_member fun k hk => by
      rw [member_take _ _ hk, hrel.1 k (by omega),
        stack_congr (w' := u) _ fun l hl => if_pos (show l < i by omega)]
      exact hu.isFramed_member (by omega)
    have hP := hsmall.isFramed_right_add_two hv le_rfl (show i + 2 ≤ N by omega) htake (by
      rw [member_take _ _ (by omega), hrel.1 (i + 1) le_rfl, hw.stack_of_le le_rfl]
      exact hu.isFramed_member (by omega))
    rw [member_take _ _ le_rfl] at hP
    exact hP

/-- `L'` lies in the chart of `w` or in that of `w` with different letters at `a`, `a + 1`
exchanged. -/
def InCrossChart {A : Type} [CommRing A] (a : ℕ) (w : ℕ → Fin 2) (hm : m ≤ N)
    (L' : Chain A N m) : Prop :=
  L'.IsFramedBy (stackFrame w hm) ∨
    ∃ w', IsLetterSwap a w w' ∧ L'.IsFramedBy (stackFrame w' hm)

/-- Over a local ring a chain related to one in a chart with different letters at the place of the
crossing lies in that chart or in the exchanged one. -/
theorem CrossRel.inCrossChart {A : Type} [CommRing A] [IsLocalRing A] (hm : m ≤ N)
    {L L' : Chain A N m} (h : CrossRel a L L') (ha : a + 2 ≤ m) {w : ℕ → Fin 2}
    (hL : L.IsFramedBy (stackFrame w hm)) (hw : w (a + 1) ≠ w a) : InCrossChart a w hm L' := by
  let L₁ := L'.take (show a + 1 ≤ m by omega)
  have hL₁ : L₁.truncate.IsFramedBy (stackFrame w (show a ≤ N by omega)) :=
    isFramedBy_of_member fun k hk => by
      rw [member_truncate _ hk, member_take _ _ (by omega), ← h k (by omega) (by omega)]
      exact hL.isFramed_member (by omega)
  obtain ⟨g, hg, c, hc⟩ :=
    exists_nhds_isFramedBy_update (show a < N by omega) hL₁ (IsLocalRing.closedPoint A)
  have hc' := (isFramedBy_of_nhds (not_not.1 fun hu => hg ((IsLocalRing.mem_maximalIdeal g).2 hu))
    hc).isFramed_member (k := a + 1) le_rfl
  rw [member_take _ _ le_rfl] at hc'
  rcases eq_or_ne c (w a) with rfl | hne
  · left
    refine h.isFramedBy hL (by omega) ?_
    rwa [Function.update_eq_self] at hc'
  · right
    let w' : ℕ → Fin 2 := fun l => if l = a then w (a + 1) else if l = a + 1 then w a else w l
    have hw' : IsLetterSwap a w w' :=
      ⟨hw, by simp [w'], by simp [w'], fun l h0 h1 => by simp [w', h0, h1]⟩
    refine ⟨w', hw', isFramedBy_of_member fun k hk => ?_⟩
    rcases eq_or_ne k (a + 1) with rfl | hka
    · rwa [stack_congr (w' := Function.update w a c) _ fun l hl => ?_]
      rcases Nat.lt_succ_iff_lt_or_eq.1 hl with hl | rfl
      · rw [Function.update_of_ne hl.ne, hw'.2.2.2 l hl.ne (by omega)]
      · rw [Function.update_self, hw'.2.1]
        omega
    · rw [← h k hk hka]
      exact hw'.isFramed hka _ (hL.isFramed_member hk)

/-- Over a local ring two chains related by a crossing either agree at the closed point or both lie
in the correspondence of the cap there. -/
theorem CrossRel.eq_or_mem_residue {A : Type} [CommRing A] [IsLocalRing A] (hN : n + 2 ≤ N)
    {L L' : Chain A N (n + 2)} (h : CrossRel a L L') (ha : a ≤ n) :
    L.map (IsLocalRing.residue A) = L'.map (IsLocalRing.residue A) ∨
      (L.map (IsLocalRing.residue A)).member (a + 2) =
        ((L.map (IsLocalRing.residue A)).member a).comap (shift _ N) :=
  ((h.map _).eq_or_map_shift_le hN (by omega)).imp_right
    fun hcap => ((L.map _).map_shift_member_le_iff ha hN).1 hcap

/-- A chain equal at the closed point to one in a chart lies in it. -/
theorem IsFramedBy.of_residue_eq {A : Type} [CommRing A] [IsLocalRing A] {hm : m ≤ N}
    {L L' : Chain A N m} {w : ℕ → Fin 2} (hL : L.IsFramedBy (stackFrame w hm))
    (h : L.map (IsLocalRing.residue A) = L'.map (IsLocalRing.residue A)) :
    L'.IsFramedBy (stackFrame w hm) :=
  (isFramedBy_iff_residue hm L' _).1 (h ▸ hL.map _)

/-- A chart adapted at the closed point to a crossing is adapted to it. -/
theorem CrossRel.inCrossChart_of_residue {A : Type} [CommRing A] [IsLocalRing A] (hN : n + 2 ≤ N)
    {L L' : Chain A N (n + 2)} (h : CrossRel a L L') (ha : a ≤ n) {w : ℕ → Fin 2}
    (hL : L.IsFramedBy (stackFrame w hN))
    (hcases : L.map (IsLocalRing.residue A) = L'.map (IsLocalRing.residue A) ∨
      w (a + 1) ≠ w a) : InCrossChart a w hN L' :=
  hcases.elim (fun e => Or.inl (hL.of_residue_eq e)) (h.inCrossChart hN (by omega) hL)

/-- **Charts of a crossing.** -/
theorem exists_crossChart {A : Type} [CommRing A] [IsLocalRing A] (hN : n + 2 ≤ N)
    {L L' : Chain A N (n + 2)} (h : CrossRel a L L') (ha : a ≤ n) :
    ∃ w : ℕ → Fin 2, L.IsFramedBy (stackFrame w hN) ∧ InCrossChart a w hN L' := by
  rcases h.eq_or_mem_residue hN ha with he | hcap
  · obtain ⟨w, hw⟩ := exists_word_of_isLocalRing hN L
    exact ⟨w, hw, h.inCrossChart_of_residue hN ha hw (Or.inl he)⟩
  · obtain ⟨w, hw, hwa⟩ := exists_capChart ha hN hcap
    have hL := (isFramedBy_iff_residue hN L _).1 hw
    exact ⟨w, hL, h.inCrossChart_of_residue hN ha hL (Or.inr hwa)⟩

/-- **Charts of a cap and a crossing.** -/
theorem exists_capCrossChart {A : Type} [CommRing A] [IsLocalRing A] (hai : a ≠ i) (hi : i ≤ n)
    (hN : n + 2 ≤ N) {L L' : Chain A N (n + 2)} (h : CrossRel a L L') (ha : a ≤ n)
    (hL : L.member (i + 2) = (L.member i).comap (shift A N)) :
    ∃ w : ℕ → Fin 2,
      L.IsFramedBy (stackFrame w hN) ∧ w (i + 1) ≠ w i ∧ InCrossChart a w hN L' := by
  rcases h.eq_or_mem_residue hN ha with he | hcap
  · obtain ⟨w, hw, hwi⟩ := exists_capChart hi hN hL
    exact ⟨w, hw, hwi, h.inCrossChart_of_residue hN ha hw (Or.inl he)⟩
  · have hres := L.member_map_eq_comap hi hN hL (IsLocalRing.residue A)
    obtain ⟨w, hw, hwa, hwi⟩ : ∃ w : ℕ → Fin 2,
        (L.map (IsLocalRing.residue A)).IsFramedBy (stackFrame w hN) ∧
          w (a + 1) ≠ w a ∧ w (i + 1) ≠ w i := by
      rcases lt_or_gt_of_ne hai with hlt | hgt
      · exact exists_capChart_pair hlt hi hN hcap hres
      · obtain ⟨w, hw, h₁, h₂⟩ := exists_capChart_pair hgt ha hN hres hcap
        exact ⟨w, hw, h₂, h₁⟩
    have hLw := (isFramedBy_iff_residue hN L _).1 hw
    exact ⟨w, hLw, hwi, h.inCrossChart_of_residue hN ha hLw (Or.inr hwa)⟩

/-- **Charts of two crossings.** -/
theorem exists_crossChart_pair {A : Type} [CommRing A] [IsLocalRing A] {b : ℕ} (hab : a ≠ b)
    (hN : n + 2 ≤ N) {L L' L'' : Chain A N (n + 2)} (h : CrossRel a L L') (ha : a ≤ n)
    (h' : CrossRel b L L'') (hb : b ≤ n) :
    ∃ w : ℕ → Fin 2, L.IsFramedBy (stackFrame w hN) ∧
      InCrossChart a w hN L' ∧ InCrossChart b w hN L'' := by
  rcases h.eq_or_mem_residue hN ha with he | hcap
  · obtain ⟨w, hw, hw''⟩ := exists_crossChart hN h' hb
    exact ⟨w, hw, h.inCrossChart_of_residue hN ha hw (Or.inl he), hw''⟩
  rcases h'.eq_or_mem_residue hN hb with he | hcap'
  · obtain ⟨w, hw, hwa⟩ := exists_capChart ha hN hcap
    have hLw := (isFramedBy_iff_residue hN L _).1 hw
    exact ⟨w, hLw, h.inCrossChart_of_residue hN ha hLw (Or.inr hwa),
      h'.inCrossChart_of_residue hN hb hLw (Or.inl he)⟩
  obtain ⟨w, hw, hwa, hwb⟩ : ∃ w : ℕ → Fin 2,
      (L.map (IsLocalRing.residue A)).IsFramedBy (stackFrame w hN) ∧
        w (a + 1) ≠ w a ∧ w (b + 1) ≠ w b := by
    rcases lt_or_gt_of_ne hab with hlt | hgt
    · exact exists_capChart_pair hlt hb hN hcap hcap'
    · obtain ⟨w, hw, h₁, h₂⟩ := exists_capChart_pair hgt ha hN hcap' hcap
      exact ⟨w, hw, h₂, h₁⟩
  have hLw := (isFramedBy_iff_residue hN L _).1 hw
  exact ⟨w, hLw, h.inCrossChart_of_residue hN ha hLw (Or.inr hwa),
    h'.inCrossChart_of_residue hN hb hLw (Or.inr hwb)⟩

end Chain

end CautisKamnitzer
