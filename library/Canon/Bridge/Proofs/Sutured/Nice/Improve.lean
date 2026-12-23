/-
The fingers that improve the worst face.
-/
import Canon.Bridge.Proofs.Sutured.Nice.Trail

/-!
# Fingers improve the worst face

Some chain of far squares from the worst face ends outside it, as beta lines alone do not bound.
If one from a middle edge does, or the face has at least eight darts, a finger improves it.  What
is left is a face with six darts whose last two edges are joined by a chain.

## Main results

* `Sutured.Nice.exists_outside`: some chain ends outside.
* `Sutured.Nice.exists_finger_or_band`: the two cases.
-/

noncomputable section

open Function Canon.Floer.Heegaard Canon.Floer.Heegaard.SquareMap

namespace Sutured.Nice

variable {L : LineMap} {t : L.toMap.Dart}

/-- The chain from the corner `j` ends outside the face of `t`. -/
def EndsOutside (L : LineMap) (t : L.toMap.Dart) (j : ℕ) : Prop :=
  ∃ N, IsStrip L (L.distAcross t) (L.toMap.corner t j) N ∧
    ¬ L.toMap.SameFace t (across L (L.toMap.corner t j) N)

/-- The chain from the corner `j` comes back at the corner `k`. -/
def Returns (L : LineMap) (t : L.toMap.Dart) (j k : ℕ) : Prop :=
  ∃ N, IsStrip L (L.distAcross t) (L.toMap.corner t j) N ∧
    across L (L.toMap.corner t j) N = L.toMap.sA (L.toMap.corner t k)

/-- The corners seen from the other end of the edge. -/
theorem corner_sB (t : L.toMap.Dart) {i : ℕ} (hi : i < L.toMap.half t) :
    L.toMap.corner (L.toMap.sB t) i =
      L.toMap.sA (L.toMap.corner t (L.toMap.half t - 1 - i)) := by
  induction i with
  | zero => rw [corner_zero, L.toMap.sB_sB, Nat.sub_zero, sA_corner_last]
  | succ i ih =>
    have hrot : L.toMap.corner (L.toMap.sB t) (i + 1) =
        L.toMap.rot (L.toMap.corner (L.toMap.sB t) i) := iterate_succ_apply' _ _ _
    rw [hrot, ih (by omega), SquareMap.rot, L.toMap.sA_sA,
      show L.toMap.half t - 1 - i = (L.toMap.half t - 1 - (i + 1)) + 1 by omega, sB_corner_succ]

/-- The other end of the edge of a worst face is as good. -/
theorem IsWorst.sB (ht : IsWorst L t) (hBs : ∀ x, L.fixedB (L.toMap.sB x) ↔ L.fixedB x) :
    IsWorst L (L.toMap.sB t) where
  isBad := (sameFace_sB t).isBad_iff.1 ht.isBad
  dist_le x hx := (ht.dist_le x hx).trans_eq (LineMap.distAcross_congr (sameFace_sB t))
  badness_le x hx hd := by
    rw [(sameFace_sB t).badness_eq]
    exact ht.badness_le x hx (hd.trans (LineMap.distAcross_congr (sameFace_sB t)).symm)
  free := mt (hBs t).1 ht.free
  dist_fB := by
    rw [← LineMap.distAcross_congr (sameFace_sB t), ← L.toMap.sB_fB,
      ← LineMap.distAcross_congr (sameFace_sB (L.toMap.fB t))]
    exact ht.dist_fB

/-- A chain that returns, backwards. -/
theorem Returns.symm (ht : IsWorst L t) {j k : ℕ} (h : Returns L t j k) : Returns L t k j := by
  obtain ⟨N, hs, he⟩ := h
  have hr := hs.reverse (ht.not_isFar (sameFace_corner t j))
  have ha := hs.across_reverse
  rw [he, L.toMap.sA_sA] at hr ha
  exact ⟨N, hr, ha⟩

/-- A chain comes back at one corner only. -/
theorem Returns.unique {j k k' : ℕ} (h : Returns L t j k) (h' : Returns L t j k')
    (hk : k < L.toMap.half t) (hk' : k' < L.toMap.half t) : k = k' := by
  obtain ⟨N, hs, he⟩ := h
  obtain ⟨N', hs', he'⟩ := h'
  obtain rfl := hs.unique hs'
  exact (corner_inj hk hk').1 (L.toMap.sA_injective (he.symm.trans he'))

/-- A chain either ends outside or comes back at another corner. -/
theorem endsOutside_or_returns (ht : IsWorst L t) (j : ℕ) :
    EndsOutside L t j ∨ ∃ k < L.toMap.half t, k ≠ j ∧ Returns L t j k := by
  obtain ⟨N, hs⟩ := exists_isStrip (ht.not_isFar (d := L.distAcross t) (sameFace_corner t j))
  by_cases h : L.toMap.SameFace t (across L (L.toMap.corner t j) N)
  · obtain ⟨k, hk, he⟩ := exists_sA_corner h (by simp [across])
    exact Or.inr ⟨k, hk, fun e => hs.across_ne.2 (he.trans (by rw [e])), N, hs, he⟩
  · exact Or.inl ⟨N, hs, h⟩

/-- A chain that returns does not end outside. -/
theorem Returns.not_endsOutside {j k : ℕ} (h : Returns L t j k) : ¬ EndsOutside L t j := by
  rintro ⟨N', hs', hout⟩
  obtain ⟨N, hs, he⟩ := h
  obtain rfl := hs.unique hs'
  exact hout (he ▸ sameFace_sA_right.2 (sameFace_corner t k))

/-- Some chain from the worst face ends outside, if faces are reached from the marked ones
crossing alpha edges only. -/
theorem exists_outside (ht : IsWorst L t) (hcA : (swapMap L.toMap).IsCovered) :
    ∃ j < L.toMap.half t, EndsOutside L t j := by
  by_contra hno
  push Not at hno
  choose N hs hback using fun i : Fin (L.toMap.half t) =>
    ((endsOutside_or_returns ht i).resolve_left (hno i i.2)).elim fun k hk =>
      hk.2.2.elim fun N hN => (⟨N, hN.1, hN.2 ▸ sameFace_sA_right.2 (sameFace_corner t k)⟩ :
        ∃ N, IsStrip L (L.distAcross t) (L.toMap.corner t i) N ∧
          L.toMap.SameFace t (across L (L.toMap.corner t i) N))
  let U : L.toMap.Dart → Prop := fun x => L.toMap.SameFace t x ∨
    ∃ i, Along L (L.toMap.corner t i.1) (N i) x
  have hU : ∀ {x y}, L.toMap.SameFace x y → U x → U y := fun h hx =>
    hx.imp (·.trans h) fun ⟨i, l, hl, hxl⟩ => ⟨i, l, hl, hxl.trans h⟩
  have hedge : ∀ i l, l ≤ N i → U (across L (L.toMap.corner t (i : ℕ)) l) := fun i l hl => by
    rcases hl.lt_or_eq with hl | rfl
    exacts [Or.inr ⟨i, l, hl, .refl _⟩, Or.inl (hback i)]
  have hstart : ∀ i l, l ≤ N i → U (L.toMap.next^[l] (L.toMap.corner t (i : ℕ))) := fun i l hl => by
    rcases l with - | l
    · exact Or.inl (sameFace_corner t i)
    · rw [iterate_succ_apply']
      exact Or.inr ⟨i, l, by omega, sameFace_next _⟩
  have hclosed : ∀ y, U y → U (L.toMap.fA y) := by
    rintro y (hy | ⟨i, l, hl, hy⟩)
    · obtain ⟨i, hi, rfl | rfl⟩ := exists_corner hy
      · exact hedge ⟨i, hi⟩ 0 (Nat.zero_le _)
      · rw [← L.toMap.sA_fA]
        exact hU (sameFace_sA _) (hedge ⟨i, hi⟩ 0 (Nat.zero_le _))
    have hsq := (hs i).square l hl
    obtain ⟨m, hm, hy⟩ := sameFace_iff_exists.1 hy
    rw [hsq.2.1] at hm
    interval_cases m
    · rcases hy with rfl | rfl <;> simp only [iterate_zero_apply]
      · rw [L.toMap.fA_fA]
        exact hstart i l hl.le
      · rw [← L.toMap.sA_fA, L.toMap.fA_fA]
        exact hU (sameFace_sA _) (hstart i l hl.le)
    · rw [iterate_one, SquareMap.rot, ← sA_sB_comm hsq.2.1] at hy
      have hn := hedge i (l + 1) hl
      rw [across, iterate_succ_apply'] at hn
      rcases hy with rfl | rfl
      · rw [← L.toMap.sA_fA]
        exact hU (sameFace_sA _) hn
      · rw [L.toMap.sA_sA]
        exact hn
  have hreach : ∀ k x, (swapMap L.toMap).Reach k x → ¬ U x := by
    intro k x h
    induction h with
    | marked hm =>
      rintro (hx | ⟨i, hx⟩)
      exacts [ht.isBad.1 (hx.marked_iff.2 hm), ((hs i).isFar_of_along hx).1 hm]
    | @face k x y _ hstep ih =>
      have hxy : L.toMap.SameFace x y := Relation.ReflTransGen.single hstep.symm
      exact fun hy => ih (hU hxy.symm hy)
    | cross _ ih => exact fun hy => ih (by simpa using hclosed _ hy)
  obtain ⟨k, hk⟩ := hcA t
  exact hreach k t hk (Or.inl (.refl t))

/-- A corner at neither end of a returning chain is on none of the crossed edges. -/
theorem not_onRoute_of_ne (ht : IsWorst L t) {j k N : ℕ}
    (hs : IsStrip L (L.distAcross t) (L.toMap.corner t j) N)
    (he : across L (L.toMap.corner t j) N = L.toMap.sA (L.toMap.corner t k))
    (hj : j < L.toMap.half t) (hk : k < L.toMap.half t) {i : ℕ} (hi : i < L.toMap.half t)
    (hij : i ≠ j) (hik : i ≠ k) {x : L.toMap.Dart}
    (hx : x = L.toMap.corner t i ∨ x = L.toMap.sA (L.toMap.corner t i)) :
    ¬ OnRoute L (L.toMap.corner t j) N x := fun h => by
  have hpar : ∀ a b, L.toMap.corner t a ≠ L.toMap.sA (L.toMap.corner t b) := fun a b e => by
    have := congrArg L.toMap.parity e
    simp at this
  rcases hs.onRoute_cases h with h | ⟨hf, -⟩ | h
  · rcases hx with rfl | rfl <;> rcases h with h | h
    exacts [hij ((corner_inj hi hj).1 h), hpar _ _ h, hpar _ _ h.symm,
      hij ((corner_inj hi hj).1 (L.toMap.sA_injective h))]
  · refine ht.not_isFar ?_ hf
    rcases hx with rfl | rfl
    exacts [sameFace_corner t i, sameFace_sA_right.2 (sameFace_corner t i)]
  · rw [he, L.toMap.sA_sA] at h
    rcases hx with rfl | rfl <;> rcases h with h | h
    exacts [hpar _ _ h, hik ((corner_inj hi hk).1 h),
      hik ((corner_inj hi hk).1 (L.toMap.sA_injective h)), hpar _ _ h.symm]

/-- A returning chain shares no square with one from a corner at neither of its ends. -/
theorem not_along_of_ne (ht : IsWorst L t) {j k N : ℕ}
    (hs : IsStrip L (L.distAcross t) (L.toMap.corner t j) N)
    (he : across L (L.toMap.corner t j) N = L.toMap.sA (L.toMap.corner t k))
    (hj : j < L.toMap.half t) (hk : k < L.toMap.half t) {i N' : ℕ} (hi : i < L.toMap.half t)
    (hs' : IsStrip L (L.distAcross t) (L.toMap.corner t i) N') (hij : i ≠ j) (hik : i ≠ k)
    {x : L.toMap.Dart} (hx : Along L (L.toMap.corner t j) N x) :
    ¬ Along L (L.toMap.corner t i) N' x := fun hx' => by
  rcases hs.eq_or hs' (ht.not_isFar (sameFace_corner t j)) (ht.not_isFar (sameFace_corner t i))
    (by simp) hx hx' with h | h
  · exact hij ((corner_inj hi hj).1 h)
  · rw [he, L.toMap.sA_sA] at h
    exact hik ((corner_inj hi hk).1 h)

/-- An improvement by fingers. -/
def HasFinger (L : LineMap) (t : L.toMap.Dart) : Prop :=
  ∃ I : Improvement L t, Relation.ReflTransGen BetaFinger L I.result

/-- A trail that ends outside with few corners in the parts gives an improvement by fingers. -/
theorem Trail.hasFinger {C X : L.toMap.Dart → Prop} {E : L.toMap.Dart} (T : Trail L t C X E)
    (ht : IsWorst L t) (hstop : ¬ IsFar L (L.distAcross t) E) {a b : ℕ}
    (ha : T.result.toMap.half (T.emb.toFun (L.toMap.sB t)) ≤ a)
    (hb : T.result.toMap.half (T.emb.toFun t) ≤ b) (h2 : 2 ≤ a) (h2' : 2 ≤ b)
    (hab : a + b ≤ L.toMap.half t + 1) : HasFinger L t := by
  obtain ⟨I, hI⟩ := T.exists_improvement ht hstop (by simp only [SquareMap.badness]; omega)
  exact ⟨I, hI ▸ T.steps⟩

/-- A chain from a middle edge that ends outside gives an improvement. -/
theorem hasFinger_of_middle (ht : IsWorst L t) {j : ℕ} (hj0 : 0 < j)
    (hj : j + 1 < L.toMap.half t) (h : EndsOutside L t j) : HasFinger L t := by
  obtain ⟨N, hs, hout⟩ := h
  obtain ⟨T, hlow, hhigh, -⟩ := Trail.exists_start ht hj0 (by omega) hs
  have hno : ∀ i, ¬ (across L (L.toMap.corner t j) N = L.toMap.corner t i ∨
      across L (L.toMap.corner t j) N = L.toMap.sA (L.toMap.corner t i)) := by
    rintro i (e | e) <;> rw [e] at hout
    exacts [hout (sameFace_corner t i), hout (sameFace_sA_right.2 (sameFace_corner t i))]
  exact T.hasFinger ht hs.stop (hlow 0 fun ⟨i, _, h⟩ => absurd h (hno i))
    (hhigh 0 fun ⟨i, _, _, h⟩ => absurd h (hno i)) (by omega) (by omega) (by omega)

/-- The corner before the first edge, seen as a turn. -/
theorem sB_sA_sB (t : L.toMap.Dart) :
    L.toMap.sB (L.toMap.sA (L.toMap.sB t)) = L.toMap.corner t 1 := rfl

/-- If the chain from the second edge comes back before the last one, a finger that turns once
improves. -/
theorem hasFinger_of_turn (ht : IsWorst L t) {k : ℕ} (h2 : 2 ≤ k)
    (hk : k + 1 < L.toMap.half t) (h : Returns L t k 1) (h₀ : EndsOutside L t 0) :
    HasFinger L t := by
  obtain ⟨N, hs, he⟩ := h
  obtain ⟨N₀, hs₀, hout⟩ := h₀
  obtain ⟨T, hlow, hhigh, -⟩ := Trail.exists_start ht (by omega) (by omega) hs
  have hlow := hlow 1 fun _ => le_rfl
  have hhigh := hhigh 0 fun ⟨i, hki, hi, h⟩ => by
    rw [he] at h
    rcases h with h | h
    · simpa using congrArg L.toMap.parity h
    · have := (corner_inj (by omega) hi).1 (L.toMap.sA_injective h)
      omega
  have hs₀' : IsStrip L (L.distAcross t) (L.toMap.sA (L.toMap.sB t)) N₀ := hs₀.sA
  have hout' : ¬ L.toMap.SameFace t (across L (L.toMap.sA (L.toMap.sB t)) N₀) := fun h =>
    hout (sameFace_sA_right.1 (hs₀.across_sA le_rfl ▸ h))
  have h1 : L.toMap.SameFace t (across L (L.toMap.corner t k) N) :=
    he ▸ sameFace_sA_right.2 (sameFace_corner t 1)
  obtain ⟨T', hu, hu'⟩ := T.exists_turn ht (Or.inr rfl) (Or.inr he)
    (not_onRoute_of_ne ht hs he (by omega) (by omega) (i := 0) (by omega) (by omega) (by omega)
      (Or.inr rfl)) hs₀'
    (fun x hx hx' => not_along_of_ne ht hs he (by omega) (by omega) (i := 0) (by omega) hs₀
      (by omega) (by omega) hx (hs₀.along_sA.1 hx'))
    (T.not_crossed_of_outside h1 hout' hs₀'.stop) fun h => absurd h hout'
  have hu' := hu' 0 fun h => absurd h hout'
  rw [L.toMap.sB_sB] at hu'
  exact T'.hasFinger ht hs₀'.stop (a := k + 1) (b := L.toMap.half t - k) (by omega) (by omega)
    (by omega) (by omega) (by omega)

/-- If the chains from the second edge and from the last but one come back, a finger that turns
twice improves. -/
theorem hasFinger_of_two_turns (ht : IsWorst L t) {p : ℕ} (hp2 : 2 ≤ p)
    (hp : p + 2 < L.toMap.half t) (h : Returns L t p (L.toMap.half t - 2))
    (h₁ : Returns L t (L.toMap.half t - 1) 1) (h₀ : EndsOutside L t 0) : HasFinger L t := by
  set n := L.toMap.half t with hn
  obtain ⟨N, hs, he⟩ := h
  obtain ⟨N₁, hs₁, he₁⟩ := h₁
  obtain ⟨N₀, hs₀, hout⟩ := h₀
  obtain ⟨T, hlow, hhigh, hcor⟩ := Trail.exists_start ht (by omega) (by omega) hs
  have hlow := hlow 0 fun ⟨i, hip, h⟩ => by
    rw [he] at h
    rcases h with h | h
    · simpa using congrArg L.toMap.parity h
    · have := (corner_inj (by omega) (by omega)).1 (L.toMap.sA_injective h)
      omega
  have hhigh := hhigh 1 fun _ => le_rfl
  have hlast : L.toMap.sA t = L.toMap.corner t (n - 1) :=
    (congrArg L.toMap.sA (sA_corner_last t)).symm.trans (L.toMap.sA_sA _)
  have hs₁' : IsStrip L (L.distAcross t) (L.toMap.sA t) N₁ := hlast ▸ hs₁
  have he₁' : across L (L.toMap.sA t) N₁ = L.toMap.sA (L.toMap.corner t 1) := by rw [hlast, he₁]
  have hne1 : ¬ OnRoute L (L.toMap.corner t p) N (L.toMap.corner t 1) :=
    not_onRoute_of_ne ht hs he (by omega) (by omega) (i := 1) (by omega) (by omega) (by omega)
      (Or.inl rfl)
  obtain ⟨T₁, hu, hu'⟩ := T.exists_turn ht (Or.inl rfl)
    (Or.inl (by rw [he, hlast, show n - 1 = n - 2 + 1 by omega, sB_corner_succ]))
    (by
      rw [hlast]
      exact not_onRoute_of_ne ht hs he (by omega) (by omega) (i := n - 1) (by omega) (by omega)
        (by omega) (Or.inl rfl)) hs₁'
    (fun x hx hx' => not_along_of_ne ht hs he (by omega) (by omega) (i := n - 1) (by omega) hs₁
      (by omega) (by omega) hx (hlast ▸ hx'))
    (he₁' ▸ not_onRoute_of_ne ht hs he (by omega) (by omega) (i := 1) (by omega) (by omega)
      (by omega) (Or.inr rfl))
    fun _ => he₁' ▸ (hcor 1 (by omega)).trans
      (T.sA_eq _ hne1 ▸ sameFace_sA _)
  have hu' := hu' 1 fun _ => le_rfl
  have hs₀' : IsStrip L (L.distAcross t) (L.toMap.sA (L.toMap.sB t)) N₀ := hs₀.sA
  have hout' : ¬ L.toMap.SameFace t (across L (L.toMap.sA (L.toMap.sB t)) N₀) := fun h =>
    hout (sameFace_sA_right.1 (hs₀.across_sA le_rfl ▸ h))
  have hE₁ : L.toMap.SameFace t (across L (L.toMap.sA t) N₁) :=
    he₁' ▸ sameFace_sA_right.2 (sameFace_corner t 1)
  obtain ⟨T₀, hv, hv'⟩ := T₁.exists_turn ht (Or.inr rfl) (Or.inr he₁')
    (fun hX => hX.elim
      (not_onRoute_of_ne ht hs he (by omega) (by omega) (i := 0) (by omega) (by omega) (by omega)
        (Or.inr rfl))
      fun hX => not_onRoute_of_ne ht hs₁ he₁ (by omega) (by omega) (i := 0) (by omega) (by omega)
        (by omega) (Or.inr rfl) (hlast ▸ hX)) hs₀'
    (fun x hx hx' => hx.elim
      (fun hx => not_along_of_ne ht hs he (by omega) (by omega) (i := 0) (by omega) hs₀
        (by omega) (by omega) hx (hs₀.along_sA.1 hx'))
      fun hx => not_along_of_ne ht hs₁ he₁ (by omega) (by omega) (i := 0) (by omega) hs₀
        (by omega) (by omega) (hlast ▸ hx) (hs₀.along_sA.1 hx'))
    (T₁.not_crossed_of_outside hE₁ hout' hs₀'.stop) fun h => absurd h hout'
  have hv' := hv' 0 fun h => absurd h hout'
  rw [L.toMap.sB_sB] at hv'
  exact T₀.hasFinger ht hs₀'.stop (a := p + 1) (b := n - p) (by omega) (by omega) (by omega)
    (by omega) (by omega)

/-- A finger improves the face, or it has six darts and its last two edges are joined by a
chain. -/
theorem exists_finger_or_band (ht : IsWorst L t) (h₀ : EndsOutside L t 0) :
    HasFinger L t ∨ L.toMap.half t = 3 ∧ Returns L t 1 2 := by
  have hn := ht.isBad.2
  by_cases hmid : ∃ j, 0 < j ∧ j + 1 < L.toMap.half t ∧ EndsOutside L t j
  · obtain ⟨j, hj0, hj, h⟩ := hmid
    exact Or.inl (hasFinger_of_middle ht hj0 hj h)
  push Not at hmid
  obtain ⟨k, hk, hk1, hret⟩ :=
    (endsOutside_or_returns ht 1).resolve_left (hmid 1 one_pos (by omega))
  have hk0 : k ≠ 0 := by
    rintro rfl
    exact (hret.symm ht).not_endsOutside h₀
  by_cases hkn : k + 1 < L.toMap.half t
  · exact Or.inl (hasFinger_of_turn ht (by omega) hkn (hret.symm ht) h₀)
  rcases (show L.toMap.half t = 3 ∨ 3 < L.toMap.half t by omega) with h3 | h3
  · exact Or.inr ⟨h3, (show k = 2 by omega) ▸ hret⟩
  obtain ⟨p, hp, hpne, hretp⟩ := (endsOutside_or_returns ht
    (L.toMap.half t - 2)).resolve_left (hmid _ (by omega) (by omega))
  have hp0 : p ≠ 0 := by
    rintro rfl
    exact (hretp.symm ht).not_endsOutside h₀
  have hp1 : p ≠ 1 := by
    rintro rfl
    have := hret.unique (hretp.symm ht) hk (by omega)
    omega
  have hpn : p + 1 ≠ L.toMap.half t := fun e => by
    obtain rfl : p = k := by omega
    have := (hretp.symm ht).unique (hret.symm ht) (by omega) (by omega)
    omega
  exact Or.inl (hasFinger_of_two_turns ht (by omega) (by omega) (hretp.symm ht)
    ((show k = L.toMap.half t - 1 by omega) ▸ hret.symm ht) h₀)

end Sutured.Nice
