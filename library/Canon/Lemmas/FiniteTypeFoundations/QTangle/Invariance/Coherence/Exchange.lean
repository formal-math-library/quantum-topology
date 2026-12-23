import Canon.Lemmas.FiniteTypeFoundations.QTangle.Invariance.Coherence.OneLevel
import Canon.Lemmas.StrandChord.GlueCap

/-!
# The brackets around a crossing, a maximum or a minimum do not matter

A level between the moves that re-bracket an upper word into its top word and its bottom word into
a lower word glues to a series that depends on the piece of the level and on the two outer words
only: the re-bracketing of the context passes through a crossing, and is swallowed by a maximum or
a minimum.

## Main results

* `FiniteTypeFoundations.QTangleDecomposition.glue_bridge_crossing`.
* `FiniteTypeFoundations.QTangleDecomposition.glue_bridge_cap`, `glue_bridge_cup`.
-/

noncomputable section

namespace FiniteTypeFoundations

open Kontsevich StrandChord StrandChord.MonomialCoherence StrandChord.SlicedPlat
open StrandChord.CompletedChordAlgebra SemidirectProduct

variable {R : Type*} [CommRing R] [Algebra ℚ R] {Φ : CompletedChordAlgebra R (Fin 3)}

/-- The context of a crossing passes through it. -/
theorem combWord_crossing (hΦ : IsAssociator R Φ) {N : ℕ} (pos : Bool) (t : FreeMagma Unit)
    (i : ℕ) (hi : i < t.length) (hN : t.length + 1 ≤ N) :
    (combWord hΦ N 0 (NonAssocWord.substAt Level.Shape.pair t i) 0)⁻¹ *
        ((if pos then rPair N i else (rPair N i)⁻¹) *
          permAut R (Fin N) (sw N i)
            (combWord hΦ N 0 (NonAssocWord.substAt Level.Shape.pair t i) 0)) =
      (assocAt hΦ N 0 i 1 1)⁻¹ * ((if pos then rPair N i else (rPair N i)⁻¹) *
        permAut R (Fin N) (sw N i) (assocAt hΦ N 0 i 1 1)) := by
  have h := congrArg SemidirectProduct.left
    (crossing_mul_combWord hΦ (N := N) i pos 0 0 t hi (by omega))
  rw [eventValue_cross hΦ i pos 0 0 (by omega)] at h
  simp only [crossingEl, mul_left, inv_left, inv_right, left_inl, right_inl, left_inr,
    right_inr, map_one, inv_one, MulAut.one_apply, one_mul, Nat.mul_zero, zero_add,
    mul_assoc] at h
  rw [inv_mul_eq_iff_eq_mul]
  exact h

/-- The places off a pair, numbered without it. -/
def offPair (N i : ℕ) (c : Fin N) : Option (Fin N) :=
  if c.val < i then some c
  else if h : i + 2 ≤ c.val then some ⟨c.val - 2, by omega⟩ else none

theorem offPair_eq_none {N i : ℕ} {c : Fin N} (h : c.val = i ∨ c.val = i + 1) :
    offPair N i c = none := by
  unfold offPair
  rw [if_neg (by omega), dif_neg (by omega)]

/-- Without the pair, doubling it is deleting it. -/
theorem dropPair_blow {N i : ℕ} {u y : Fin N}
    (h : (u.val = i ∧ y.val = i + 1) ∨ (u.val = i + 1 ∧ y.val = i)) :
    dropPair u y (blow N i 2) = fun c => (offPair N i c).bind (blow N i 0) := by
  funext c
  have := c.isLt
  unfold dropPair offPair blow
  rcases lt_trichotomy c.val i with hc | hc | hc
  · rw [if_neg (by simp [Fin.ext_iff]; omega), dif_pos hc, if_pos hc, Option.bind_some,
      dif_pos hc]
  · rw [if_pos (by simp [Fin.ext_iff]; omega), if_neg (by omega), dif_neg (by omega)]
    rfl
  · by_cases hc2 : c.val = i + 1
    · rw [if_pos (by simp [Fin.ext_iff]; omega), if_neg (by omega), dif_neg (by omega)]
      rfl
    · rw [if_neg (by simp [Fin.ext_iff]; omega), dif_neg (by omega), if_neg (by omega),
        dif_pos (by omega), if_neg (by omega), dif_pos (by omega), Option.bind_some,
        dif_neg (by simp; omega), if_neg (by simp; omega), dif_pos (by simp; omega)]
      simp [Fin.ext_iff]
      omega

namespace QTangleDecomposition

variable {X : Type} [DecidableEq X] {D : QTangleDecomposition X} {L₀ L L' : Level}

/-- The level `L` between the moves from `cT` and to `cB`, on the two cuts of `D`. -/
def bridge (D : QTangleDecomposition X) (hΦ : IsAssociator R Φ) (N : ℕ)
    (cT cB : (CompletedChordAlgebra R (Fin N))ˣ) (L : Level) :
    CompletedChordAlgebra R D.Strand :=
  pull R (cutStrands D N 0)
      (((cT * (wordComb hΦ N L.top)⁻¹ : (CompletedChordAlgebra R (Fin N))ˣ) :
        CompletedChordAlgebra R (Fin N)) * placedValue Φ N L.shape) *
    pull R (cutStrands D N 1)
      ((wordComb hΦ N L.bottom * cB⁻¹ : (CompletedChordAlgebra R (Fin N))ˣ) :
        CompletedChordAlgebra R (Fin N))

omit [DecidableEq X] in
theorem snd_lt_width (hD : D.levels = [L₀]) (a : D.Strand) :
    (a.1.1 = 0 → a.1.2 < L₀.shape.above.length) ∧
      (a.1.1 = 1 → a.1.2 < L₀.shape.below.length) ∧ (a.1.1 = 0 ∨ a.1.1 = 1) := by
  obtain ⟨h1, h2⟩ := mem_points_iff.mp a.2
  have hj : 0 < D.levels.length := by simp [hD]
  obtain ⟨e1, e2, -⟩ := Level.Shape.dirs_of_orientedRow L₀.oriented
  refine ⟨fun h => ?_, fun h => ?_, ?_⟩
  · rw [h, QTangle.getD_dirs_top D.joins hj] at h2
    simpa [hD, e1] using h2
  · rw [h, QTangle.getD_dirs_bottom (t := D.top) hj] at h2
    simpa [hD, e2] using h2
  · simp only [hD, List.length_singleton] at h1
    omega

omit [DecidableEq X] in
theorem mem_points_of_lt (hD : D.levels = [L₀]) {k i : ℕ}
    (h : (k = 0 ∧ i < L₀.shape.above.length) ∨ (k = 1 ∧ i < L₀.shape.below.length)) :
    (k, i) ∈ QTangle.points D.top D.levels := by
  have hj : 0 < D.levels.length := by simp [hD]
  obtain ⟨e1, e2, -⟩ := Level.Shape.dirs_of_orientedRow L₀.oriented
  rcases h with ⟨rfl, hi⟩ | ⟨rfl, hi⟩
  · refine mem_points_iff.mpr ⟨Nat.zero_le _, ?_⟩
    rw [QTangle.getD_dirs_top D.joins hj]
    simpa [hD, e1] using hi
  · refine mem_points_iff.mpr ⟨hj, ?_⟩
    rw [QTangle.getD_dirs_bottom (t := D.top) hj]
    simpa [hD, e2] using hi

/-- **The brackets around a crossing do not matter.** -/
theorem glue_bridge_crossing (hΦ : IsAssociator R Φ) (hD : D.levels = [L₀]) {pos : Bool}
    {t₀ t t' : FreeMagma Unit} {i : ℕ} {hi₀ : i < t₀.length} {hi : i < t.length}
    {hi' : i < t'.length} (h₀ : L₀.shape = .crossing pos t₀ i (hi := hi₀))
    (h : L.shape = .crossing pos t i (hi := hi)) (h' : L'.shape = .crossing pos t' i (hi := hi'))
    {N : ℕ} (hN₀ : t₀.length + 1 = N) (hN : t.length + 1 = N) (hN' : t'.length + 1 = N)
    (cT cB : (CompletedChordAlgebra R (Fin N))ˣ) :
    glue R D.piece (fun s => !D.isUp s.1) (bridge D hΦ N cT cB L) =
      glue R D.piece (fun s => !D.isUp s.1) (bridge D hΦ N cT cB L') := by
  obtain ⟨w0, w1⟩ := Level.Shape.width_crossing pos t₀ i hi₀
  rw [← h₀] at w0 w1
  have hsz := snd_lt_width hD
  let col : D.Strand → Fin N := fun a =>
    if a.1.1 = 0 then ⟨a.1.2 % N, Nat.mod_lt _ (by omega)⟩
    else sw N i ⟨a.1.2 % N, Nat.mod_lt _ (by omega)⟩
  let rep : Fin N → D.Strand := fun c =>
    ⟨(0, c.val), mem_points_of_lt hD (Or.inl ⟨rfl, by omega⟩)⟩
  have hrep : ∀ c, col (rep c) = c := fun c => by
    simp [col, rep, Nat.mod_eq_of_lt c.isLt]
  have hmod : ∀ a : D.Strand, a.1.2 % N = a.1.2 := fun a => Nat.mod_eq_of_lt (by
    obtain ⟨h1, h2, h3 | h3⟩ := hsz a
    · have := h1 h3; omega
    · have := h2 h3; omega)
  have hcut : ∀ a b : D.Strand, a.1.1 = b.1.1 → col a = col b → a = b := by
    intro a b hab e
    refine Subtype.ext (Prod.ext hab ?_)
    simp only [col, ← hab, hmod] at e
    split_ifs at e
    · exact congrArg Fin.val e
    · exact congrArg Fin.val ((sw N i).injective e)
  have hpair : ∀ a b : D.Strand, a.1.1 = 0 → b.1.1 = 1 → col a = col b →
      if D.isUp a.1 then QTangle.next? D.top D.levels b.1 = some a.1
      else QTangle.next? D.top D.levels a.1 = some b.1 := by
    intro a b ha hb e
    refine next?_thru hD ha hb (by rw [h₀]; exact id) ?_
    simp only [col, ha, hb, if_true, one_ne_zero, if_false, hmod] at e
    have e' := congrArg Fin.val e
    rw [sw_apply (by omega)] at e'
    simp only [h₀, Level.Shape.thru] at e' ⊢
    split_ifs at e' ⊢ <;> omega
  have hg : ∀ c j, (some c : Option (Fin N)) = some j ↔
      ∃ a : D.Strand, a.1 = (0, (j : ℕ)) ∧ col a = c := by
    intro c j
    constructor
    · intro e
      obtain rfl := Option.some.inj e
      exact ⟨rep c, rfl, hrep c⟩
    · rintro ⟨a, ha, rfl⟩
      simp [col, ha, Nat.mod_eq_of_lt j.isLt]
  have hg' : ∀ c j, (some ((sw N i).symm c) : Option (Fin N)) = some j ↔
      ∃ a : D.Strand, a.1 = (1, (j : ℕ)) ∧ col a = c := by
    intro c j
    rw [Option.some.injEq, Equiv.symm_apply_eq]
    constructor
    · intro e
      refine ⟨⟨(1, j.val), mem_points_of_lt hD (Or.inr ⟨rfl, by omega⟩)⟩, rfl, ?_⟩
      simp [col, e, Nat.mod_eq_of_lt j.isLt]
    · rintro ⟨a, ha, rfl⟩
      simp [col, ha, Nat.mod_eq_of_lt j.isLt]
  suffices key : ∀ (L : Level) (t : FreeMagma Unit) (hi : i < t.length),
      L.shape = .crossing pos t i (hi := hi) → t.length + 1 = N →
      glue R D.piece (fun s => !D.isUp s.1) (bridge D hΦ N cT cB L) =
        glue R (fun c => D.piece (rep c)) (fun c => !D.isUp (rep c).1)
          ((cT * ((assocAt hΦ N 0 i 1 1)⁻¹ * ((if pos then rPair N i else (rPair N i)⁻¹) *
            permAut R (Fin N) (sw N i) (assocAt hΦ N 0 i 1 1))) *
              permAut R (Fin N) (sw N i) cB⁻¹ : (CompletedChordAlgebra R (Fin N))ˣ) :
            CompletedChordAlgebra R (Fin N)) from
    (key L t hi h hN).trans (key L' t' hi' h' hN').symm
  intro L t hi h hN
  have e1 : wordComb hΦ N L.top =
      combWord hΦ N 0 (NonAssocWord.substAt Level.Shape.pair t i) 0 := by
    rw [wordComb, L.unsigned_top, h]
    rfl
  have e2 : wordComb hΦ N L.bottom =
      combWord hΦ N 0 (NonAssocWord.substAt Level.Shape.pair t i) 0 := by
    rw [wordComb, L.unsigned_bottom, h]
    rfl
  rw [glue_straighten (by simp [hD]) hrep hcut hpair, bridge,
    glue_stacked_mul (by simp [hD]) hcut hg hg', pull_some, h,
    placedValue_crossing pos t i (by omega), e1, e2, ← combWord_crossing hΦ pos t i hi (by omega),
    ← Units.val_mul, ← val_pullU, ← permAut_apply, ← Units.val_mul]
  simp only [map_mul, map_inv, mul_assoc]

/-- **A maximum swallows the brackets around it.** -/
theorem glue_bridge_cap (hΦ : IsAssociator R Φ) (hD : D.levels = [L₀])
    {t₀ t t' : FreeMagma Unit} {i : ℕ} {hi₀ : i < t₀.length} {hi : i < t.length}
    {hi' : i < t'.length} (h₀ : L₀.shape = .cap t₀ i (hi := hi₀))
    (h : L.shape = .cap t i (hi := hi)) (h' : L'.shape = .cap t' i (hi := hi'))
    {N : ℕ} (hN₀ : t₀.length + 1 = N) (hN : t.length + 1 = N) (hN' : t'.length + 1 = N)
    (cT cB : (CompletedChordAlgebra R (Fin N))ˣ) :
    glue R D.piece (fun s => !D.isUp s.1) (bridge D hΦ N cT cB L) =
      glue R D.piece (fun s => !D.isUp s.1) (bridge D hΦ N cT cB L') := by
  obtain ⟨w0, w1⟩ := Level.Shape.width_cap t₀ i hi₀
  rw [← h₀] at w0 w1
  have hsz := snd_lt_width hD
  let skip : D.Strand → ℕ := fun a =>
    if a.1.1 = 0 then (if a.1.2 < i then a.1.2 else a.1.2 + 2) else a.1.2
  have hskip : ∀ a, skip a < N := fun a => by
    obtain ⟨h1, h2, h3 | h3⟩ := hsz a
    · have := h1 h3
      simp only [skip, h3, if_true]
      split_ifs <;> omega
    · have := h2 h3
      simp only [skip, h3, one_ne_zero, if_false]
      omega
  let col : D.Strand → Fin N := fun a => ⟨skip a, hskip a⟩
  let rep : Fin N → D.Strand := fun c =>
    ⟨(1, c.val), mem_points_of_lt hD (Or.inr ⟨rfl, by omega⟩)⟩
  have hrep : ∀ c, col (rep c) = c := fun c => by simp [col, rep, skip]
  have hcut : ∀ a b : D.Strand, a.1.1 = b.1.1 → col a = col b → a = b := by
    intro a b hab e
    refine Subtype.ext (Prod.ext hab ?_)
    simp only [col, skip, ← hab, Fin.ext_iff] at e
    split_ifs at e <;> omega
  have hpair : ∀ a b : D.Strand, a.1.1 = 0 → b.1.1 = 1 → col a = col b →
      if D.isUp a.1 then QTangle.next? D.top D.levels b.1 = some a.1
      else QTangle.next? D.top D.levels a.1 = some b.1 := by
    intro a b ha hb e
    refine next?_thru hD ha hb (by rw [h₀]; exact id) ?_
    simp only [col, skip, ha, hb, if_true, one_ne_zero, if_false, Fin.ext_iff] at e
    simp only [h₀, Level.Shape.thru]
    exact e
  have hg : ∀ c j, offPair N i c = some j ↔ ∃ a : D.Strand, a.1 = (0, (j : ℕ)) ∧ col a = c := by
    intro c j
    have := c.isLt
    constructor
    · intro e
      unfold offPair at e
      split_ifs at e with h1 h2 <;> obtain rfl := Option.some.inj e
      · exact ⟨⟨(0, c.val), mem_points_of_lt hD (Or.inl ⟨rfl, by omega⟩)⟩, rfl,
          Fin.ext (by simp [col, skip, h1])⟩
      · refine ⟨⟨(0, c.val - 2), mem_points_of_lt hD (Or.inl ⟨rfl, by omega⟩)⟩, rfl,
          Fin.ext ?_⟩
        simp only [col, skip, if_true]
        rw [if_neg (by omega)]
        omega
    · rintro ⟨a, ha, e⟩
      have e' : (c : ℕ) = if (j : ℕ) < i then (j : ℕ) else j + 2 := by
        rw [← e]
        simp [col, skip, ha]
      unfold offPair
      split_ifs at e' ⊢ <;> first | omega | (simp [Fin.ext_iff]; omega)
  have hg' : ∀ c j, (some c : Option (Fin N)) = some j ↔
      ∃ a : D.Strand, a.1 = (1, (j : ℕ)) ∧ col a = c := by
    intro c j
    constructor
    · intro e
      obtain rfl := Option.some.inj e
      exact ⟨rep c, rfl, hrep c⟩
    · rintro ⟨a, ha, rfl⟩
      simp [col, skip, ha]
  have hlow : Diagram.simpleThrough L₀.shape.row (false, i) = (false, i + 1) ∧
      Diagram.simpleThrough L₀.shape.row (false, i + 1) = (false, i) :=
    h₀ ▸ Level.Shape.simpleThrough_row_cap t₀ i (hi := hi₀)
  obtain ⟨u, y, huy, hu, hupy⟩ : ∃ u y : Fin N,
      ((u.val = i ∧ y.val = i + 1) ∨ (u.val = i + 1 ∧ y.val = i)) ∧ D.isUp (rep u).1 = true ∧
        (D.isUp (rep y).1 = !D.isUp (rep u).1 ∧
          QTangle.next? D.top D.levels (rep u).1 = some (rep y).1) := by
    have hs := (Level.Shape.simpleEnds_row (l := L₀.shape)).2
    have ta := next?_turn hD (side := false) (a := rep ⟨i, by omega⟩) (b := rep ⟨i + 1, by omega⟩)
      rfl rfl (by simp only [rep, hs]; omega) hlow.1
    have tb := next?_turn hD (side := false) (a := rep ⟨i + 1, by omega⟩) (b := rep ⟨i, by omega⟩)
      rfl rfl (by simp only [rep, hs]; omega) hlow.2
    rcases Bool.eq_false_or_eq_true (D.isUp (rep ⟨i, by omega⟩).1) with hu | hu
    · exact ⟨_, _, Or.inl ⟨rfl, rfl⟩, hu, ta.1, ta.2 hu⟩
    · have hu' : D.isUp (rep ⟨i + 1, by omega⟩).1 = true := by rw [ta.1, hu]; rfl
      exact ⟨_, _, Or.inr ⟨rfl, rfl⟩, hu', tb.1, tb.2 hu'⟩
  obtain ⟨hy, hnext⟩ := hupy
  have hp : Function.Injective fun c => D.piece (rep c) := fun c c' e => by
    rw [← hrep c, piece_injective D e, hrep]
  obtain ⟨e1, e2, e3, -⟩ := piece_of_next (by simp [hD]) hnext
  have hcap : Diagram.IsCap (fun c => D.piece (rep c)) (fun c => !D.isUp (rep c).1) u y :=
    { fst_eq := e1
      snd_lt := by omega
      up := by simp [hu]
      down := by simp [hy, hu]
      between := fun a _ => by omega }
  suffices key : ∀ (L : Level) (t : FreeMagma Unit) (hi : i < t.length),
      L.shape = .cap t i (hi := hi) → t.length + 1 = N →
      glue R D.piece (fun s => !D.isUp s.1) (bridge D hΦ N cT cB L) =
        glue R (fun c => D.piece (rep c)) (fun c => !D.isUp (rep c).1)
          ((pullU R (offPair N i) cT * (assocAt hΦ N 0 i 1 1 * cB⁻¹) :
            (CompletedChordAlgebra R (Fin N))ˣ) : CompletedChordAlgebra R (Fin N)) from
    (key L t hi h hN).trans (key L' t' hi' h' hN').symm
  intro L t hi h hN
  have hl : NonAssocWord.length (NonAssocWord.substAt 1 t i) + 1 = t.length :=
    (Level.Shape.width_cap t i hi).1
  have e4 : wordComb hΦ N L.top = pullU R (blow N i 0) (comb hΦ N 0 t 0) := by
    rw [wordComb, L.unsigned_top, h]
    exact (combWord_substAt_one hΦ 0 i t hi (by omega)).trans (by rw [Nat.zero_add])
  have e5 : wordComb hΦ N L.bottom =
      pullU R (blow N i 2) (comb hΦ N 0 t 0) * assocAt hΦ N 0 i 1 1 := by
    rw [wordComb, L.unsigned_bottom, h]
    exact (combWord_substAt_pair hΦ 0 i t hi (by omega)).trans (by rw [Nat.zero_add])
  set C := pullU R (offPair N i) cT
  set G := pullU R (blow N i 2) (comb hΦ N 0 t 0)
  set W := C * (pullU R (offPair N i) (wordComb hΦ N L.top))⁻¹ * G
  set m : Fin N → Option (Fin N) := fun c => some (if c = y then u else c)
  have ho : offPair N i u = offPair N i y := by
    rw [offPair_eq_none (by omega), offPair_eq_none (by omega)]
  have hb : blow N i 2 u = blow N i 2 y := by
    unfold blow
    rw [dif_neg (by omega), if_pos (by omega), dif_neg (by omega), if_pos (by omega)]
  have hdo : dropPair u y (offPair N i) = offPair N i := funext fun c => by
    unfold dropPair
    split_ifs with hc
    · rcases hc with rfl | rfl <;> rw [offPair_eq_none (by omega)]
    · rfl
  obtain ⟨mC, dC⟩ := pullU_merge (R := R) (a := u) (b := y) _ ho cT _ (Or.inl rfl)
  obtain ⟨mK, dK⟩ :=
    pullU_merge (R := R) (a := u) (b := y) _ ho (wordComb hΦ N L.top) _ (Or.inl rfl)
  obtain ⟨mG, dG⟩ :=
    pullU_merge (R := R) (a := u) (b := y) _ hb (comb hΦ N 0 t 0) _ (Or.inl rfl)
  rw [hdo] at dC dK
  rw [dropPair_blow huy] at dG
  have hW : pullU R m W = W := by simp only [W, C, G, m, map_mul, map_inv, mC, mK, mG]
  have hW' : pullU R (dropPair u y m) W = C := by
    simp only [W, C, G, m, map_mul, map_inv, dC, dK, dG]
    rw [e4, pullU_pullU, inv_mul_cancel_right]
  have hm : m u = m y := by
    have : u ≠ y := fun e => by
      subst e
      omega
    simp [m, this]
  have hv : placedValue Φ N L.shape = 1 := by
    rw [h]
    simp [placedValue, Level.Shape.value]
  rw [glue_straighten (by simp [hD]) hrep hcut hpair, bridge,
    glue_stacked_mul (by simp [hD]) hcut hg hg', pull_some, hv, mul_one, ← val_pullU,
    ← Units.val_mul, map_mul, map_inv, e5,
    show C * (pullU R (offPair N i) (wordComb hΦ N L.top))⁻¹ *
      (G * assocAt hΦ N 0 i 1 1 * cB⁻¹) = W * (assocAt hΦ N 0 i 1 1 * cB⁻¹) by
      simp only [W, mul_assoc]]
  conv_lhs => rw [← hW, Units.val_mul, val_pullU]
  rw [glue_pull_mul_of_isCap R hp hcap hm]
  conv_rhs => rw [Units.val_mul, ← hW', val_pullU]
  rfl

/-- **A minimum swallows the brackets around it.** -/
theorem glue_bridge_cup (hΦ : IsAssociator R Φ) (hD : D.levels = [L₀])
    {t₀ t t' : FreeMagma Unit} {i : ℕ} {hi₀ : i < t₀.length} {hi : i < t.length}
    {hi' : i < t'.length} (h₀ : L₀.shape = .cup t₀ i (hi := hi₀))
    (h : L.shape = .cup t i (hi := hi)) (h' : L'.shape = .cup t' i (hi := hi'))
    {N : ℕ} (hN₀ : t₀.length + 1 = N) (hN : t.length + 1 = N) (hN' : t'.length + 1 = N)
    (cT cB : (CompletedChordAlgebra R (Fin N))ˣ) :
    glue R D.piece (fun s => !D.isUp s.1) (bridge D hΦ N cT cB L) =
      glue R D.piece (fun s => !D.isUp s.1) (bridge D hΦ N cT cB L') := by
  obtain ⟨w0, w1⟩ := Level.Shape.width_cup t₀ i hi₀
  rw [← h₀] at w0 w1
  have hsz := snd_lt_width hD
  let skip : D.Strand → ℕ := fun a =>
    if a.1.1 = 0 then a.1.2 else (if a.1.2 < i then a.1.2 else a.1.2 + 2)
  have hskip : ∀ a, skip a < N := fun a => by
    obtain ⟨h1, h2, h3 | h3⟩ := hsz a
    · have := h1 h3
      simp only [skip, h3, if_true]
      omega
    · have := h2 h3
      simp only [skip, h3, one_ne_zero, if_false]
      split_ifs <;> omega
  let col : D.Strand → Fin N := fun a => ⟨skip a, hskip a⟩
  let rep : Fin N → D.Strand := fun c =>
    ⟨(0, c.val), mem_points_of_lt hD (Or.inl ⟨rfl, by omega⟩)⟩
  have hrep : ∀ c, col (rep c) = c := fun c => by simp [col, rep, skip]
  have hcut : ∀ a b : D.Strand, a.1.1 = b.1.1 → col a = col b → a = b := by
    intro a b hab e
    refine Subtype.ext (Prod.ext hab ?_)
    simp only [col, skip, ← hab, Fin.ext_iff] at e
    split_ifs at e <;> omega
  have hpair : ∀ a b : D.Strand, a.1.1 = 0 → b.1.1 = 1 → col a = col b →
      if D.isUp a.1 then QTangle.next? D.top D.levels b.1 = some a.1
      else QTangle.next? D.top D.levels a.1 = some b.1 := by
    intro a b ha hb e
    simp only [col, skip, ha, hb, if_true, one_ne_zero, if_false, Fin.ext_iff] at e
    refine next?_thru hD ha hb ?_ ?_
    · simp only [h₀, Level.Shape.IsCupEnd]
      split_ifs at e <;> omega
    · simp only [h₀, Level.Shape.thru]
      split_ifs at e ⊢ <;> omega
  have hg : ∀ c j, (some c : Option (Fin N)) = some j ↔
      ∃ a : D.Strand, a.1 = (0, (j : ℕ)) ∧ col a = c := by
    intro c j
    constructor
    · intro e
      obtain rfl := Option.some.inj e
      exact ⟨rep c, rfl, hrep c⟩
    · rintro ⟨a, ha, rfl⟩
      simp [col, skip, ha]
  have hg' : ∀ c j, offPair N i c = some j ↔ ∃ a : D.Strand, a.1 = (1, (j : ℕ)) ∧ col a = c := by
    intro c j
    have := c.isLt
    constructor
    · intro e
      unfold offPair at e
      split_ifs at e with h1 h2 <;> obtain rfl := Option.some.inj e
      · exact ⟨⟨(1, c.val), mem_points_of_lt hD (Or.inr ⟨rfl, by omega⟩)⟩, rfl,
          Fin.ext (by simp [col, skip, h1])⟩
      · refine ⟨⟨(1, c.val - 2), mem_points_of_lt hD (Or.inr ⟨rfl, by omega⟩)⟩, rfl,
          Fin.ext ?_⟩
        simp only [col, skip, one_ne_zero, if_false]
        rw [if_neg (by omega)]
        omega
    · rintro ⟨a, ha, e⟩
      have e' : (c : ℕ) = if (j : ℕ) < i then (j : ℕ) else j + 2 := by
        rw [← e]
        simp [col, skip, ha]
      unfold offPair
      split_ifs at e' ⊢ <;> first | omega | (simp [Fin.ext_iff]; omega)
  have hlow : Diagram.simpleThrough L₀.shape.row (true, i) = (true, i + 1) ∧
      Diagram.simpleThrough L₀.shape.row (true, i + 1) = (true, i) :=
    h₀ ▸ Level.Shape.simpleThrough_row_cup t₀ i (hi := hi₀)
  obtain ⟨u, y, huy, hy, hupu⟩ : ∃ u y : Fin N,
      ((u.val = i ∧ y.val = i + 1) ∨ (u.val = i + 1 ∧ y.val = i)) ∧ D.isUp (rep y).1 = false ∧
        (D.isUp (rep u).1 = !D.isUp (rep y).1 ∧
          QTangle.next? D.top D.levels (rep y).1 = some (rep u).1) := by
    have hs := (Level.Shape.simpleEnds_row (l := L₀.shape)).1
    have ta := next?_turn hD (side := true) (a := rep ⟨i, by omega⟩) (b := rep ⟨i + 1, by omega⟩)
      rfl rfl (by simp only [rep, hs]; omega) hlow.1
    have tb := next?_turn hD (side := true) (a := rep ⟨i + 1, by omega⟩) (b := rep ⟨i, by omega⟩)
      rfl rfl (by simp only [rep, hs]; omega) hlow.2
    rcases Bool.eq_false_or_eq_true (D.isUp (rep ⟨i, by omega⟩).1) with hu | hu
    · have hu' : D.isUp (rep ⟨i + 1, by omega⟩).1 = false := by rw [ta.1, hu]; rfl
      exact ⟨_, _, Or.inl ⟨rfl, rfl⟩, hu', tb.1, tb.2 hu'⟩
    · exact ⟨_, _, Or.inr ⟨rfl, rfl⟩, hu, ta.1, ta.2 hu⟩
  obtain ⟨hu, hnext⟩ := hupu
  have hp : Function.Injective fun c => D.piece (rep c) := fun c c' e => by
    rw [← hrep c, piece_injective D e, hrep]
  obtain ⟨e1, e2, e3, -⟩ := piece_of_next (by simp [hD]) hnext
  have hcup : Diagram.IsCup (fun c => D.piece (rep c)) (fun c => !D.isUp (rep c).1) u y :=
    { fst_eq := e1.symm
      snd_lt := by omega
      up := by simp [hu, hy]
      down := by simp [hy]
      between := fun a _ => by omega }
  suffices key : ∀ (L : Level) (t : FreeMagma Unit) (hi : i < t.length),
      L.shape = .cup t i (hi := hi) → t.length + 1 = N →
      glue R D.piece (fun s => !D.isUp s.1) (bridge D hΦ N cT cB L) =
        glue R (fun c => D.piece (rep c)) (fun c => !D.isUp (rep c).1)
          ((cT * (assocAt hΦ N 0 i 1 1)⁻¹ * (pullU R (offPair N i) cB)⁻¹ :
            (CompletedChordAlgebra R (Fin N))ˣ) : CompletedChordAlgebra R (Fin N)) from
    (key L t hi h hN).trans (key L' t' hi' h' hN').symm
  intro L t hi h hN
  have hl : NonAssocWord.length (NonAssocWord.substAt 1 t i) + 1 = t.length :=
    (Level.Shape.width_cap t i hi).1
  have e4 : wordComb hΦ N L.bottom = pullU R (blow N i 0) (comb hΦ N 0 t 0) := by
    rw [wordComb, L.unsigned_bottom, h]
    exact (combWord_substAt_one hΦ 0 i t hi (by omega)).trans (by rw [Nat.zero_add])
  have e5 : wordComb hΦ N L.top =
      pullU R (blow N i 2) (comb hΦ N 0 t 0) * assocAt hΦ N 0 i 1 1 := by
    rw [wordComb, L.unsigned_top, h]
    exact (combWord_substAt_pair hΦ 0 i t hi (by omega)).trans (by rw [Nat.zero_add])
  set C := pullU R (offPair N i) cB
  set G := pullU R (blow N i 2) (comb hΦ N 0 t 0)
  set W := G⁻¹ * pullU R (offPair N i) (wordComb hΦ N L.bottom) * C⁻¹
  set m : Fin N → Option (Fin N) := fun c => some (if c = y then u else c)
  have ho : offPair N i u = offPair N i y := by
    rw [offPair_eq_none (by omega), offPair_eq_none (by omega)]
  have hb : blow N i 2 u = blow N i 2 y := by
    unfold blow
    rw [dif_neg (by omega), if_pos (by omega), dif_neg (by omega), if_pos (by omega)]
  have hdo : dropPair u y (offPair N i) = offPair N i := funext fun c => by
    unfold dropPair
    split_ifs with hc
    · rcases hc with rfl | rfl <;> rw [offPair_eq_none (by omega)]
    · rfl
  obtain ⟨mC, dC⟩ := pullU_merge (R := R) (a := u) (b := y) _ ho cB _ (Or.inl rfl)
  obtain ⟨mK, dK⟩ :=
    pullU_merge (R := R) (a := u) (b := y) _ ho (wordComb hΦ N L.bottom) _ (Or.inl rfl)
  obtain ⟨mG, dG⟩ :=
    pullU_merge (R := R) (a := u) (b := y) _ hb (comb hΦ N 0 t 0) _ (Or.inl rfl)
  rw [hdo] at dC dK
  rw [dropPair_blow huy] at dG
  have hW : pullU R m W = W := by simp only [W, C, G, m, map_mul, map_inv, mC, mK, mG]
  have hW' : pullU R (dropPair u y m) W = C⁻¹ := by
    simp only [W, C, G, m, map_mul, map_inv, dC, dK, dG]
    rw [e4, pullU_pullU, inv_mul_cancel, one_mul]
  have hm : m u = m y := by
    have : u ≠ y := fun e => by
      subst e
      omega
    simp [m, this]
  have hv : placedValue Φ N L.shape = 1 := by
    rw [h]
    simp [placedValue, Level.Shape.value]
  rw [glue_straighten (by simp [hD]) hrep hcut hpair, bridge,
    glue_stacked_mul (by simp [hD]) hcut hg hg', pull_some, hv, mul_one, ← val_pullU,
    ← Units.val_mul, map_mul, map_inv, e5,
    show cT * (G * assocAt hΦ N 0 i 1 1)⁻¹ *
      (pullU R (offPair N i) (wordComb hΦ N L.bottom) * C⁻¹) =
        cT * (assocAt hΦ N 0 i 1 1)⁻¹ * W by
      simp only [W, mul_inv_rev, mul_assoc]]
  conv_lhs => rw [← hW, Units.val_mul, val_pullU]
  rw [glue_mul_pull_of_isCup R hp hcup hm]
  conv_rhs => rw [Units.val_mul, ← hW', val_pullU]
  rfl

end QTangleDecomposition

end FiniteTypeFoundations

end
