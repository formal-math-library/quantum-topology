/-
Caps at the right end of delta tangles, and words that carry any list to a rearrangement.
-/
import Canon.FiniteTypeFoundations.FiniteType.Proofs.DeltaClasses.DeltaPlatForm

/-!
# Caps at the right end

A cap commutes with everything to its left, a pair of strands may be slid to the right end before
it is capped, and two neighbouring pairs may be exchanged before both are capped.

## Main definitions

* `FiniteTypeFoundations.DeltaTangle.capTail`: caps on the last pairs of strands.

## Main results

* `FiniteTypeFoundations.exists_permuteBy_eq`: every rearrangement is done by crossings in range.
-/

open TangleB Autonomous.WordCat

noncomputable section

namespace FiniteTypeFoundations

variable {α : Type*} {G : α → α → ℤ}

theorem swapAt_append_of_lt : ∀ (i : ℕ) (L R : List α), i + 1 < L.length →
    swapAt i (L ++ R) = swapAt i L ++ R
  | 0, a :: b :: L, R, _ => rfl
  | 0, [], _, h | 0, [_], _, h | _ + 1, [], _, h => absurd h (by simp)
  | i + 1, a :: L, R, h => by simp [swapAt, swapAt_append_of_lt i L R (by simpa using h)]

theorem signAt_append_of_lt : ∀ (i : ℕ) (p : Bool) (L R : List α), i + 1 < L.length →
    signAt G i p (L ++ R) = signAt G i p L
  | 0, _, a :: b :: L, R, _ => rfl
  | 0, _, [], _, h | 0, _, [_], _, h | _ + 1, _, [], _, h => absurd h (by simp)
  | i + 1, p, a :: L, R, h => by simp [signAt, signAt_append_of_lt i p L R (by simpa using h)]

theorem permuteBy_append_of_lt {w : List (ℕ × Bool)} {L : List α} (R : List α)
    (hw : ∀ c ∈ w, c.1 + 1 < L.length) :
    permuteBy w (L ++ R) = permuteBy w L ++ R ∧ signSum G w (L ++ R) = signSum G w L := by
  induction w generalizing L with
  | nil => exact ⟨rfl, rfl⟩
  | cons c w ih =>
    have hc := hw c List.mem_cons_self
    obtain ⟨h1, h2⟩ := ih (L := swapAt c.1 L) fun d hd => by
      rw [length_swapAt]; exact hw d (List.mem_cons_of_mem _ hd)
    constructor
    · show permuteBy w (swapAt c.1 (L ++ R)) = _
      rw [swapAt_append_of_lt _ _ _ hc, h1]
      rfl
    · simp only [signSum]
      rw [signAt_append_of_lt _ _ _ _ hc, swapAt_append_of_lt _ _ _ hc, h2]

/-- Every rearrangement is done by crossings in range. -/
theorem exists_permuteBy_eq {L L' : List α} (h : L.Perm L') :
    ∃ w : List (ℕ × Bool), (∀ c ∈ w, c.1 + 1 < L.length) ∧ permuteBy w L = L' := by
  induction h with
  | nil => exact ⟨[], by simp, rfl⟩
  | @cons a L L' _ ih =>
    obtain ⟨w, hw, e⟩ := ih
    refine ⟨shiftBy [a].length w, fun c hc => ?_, ?_⟩
    · obtain ⟨d, hd, rfl⟩ := List.mem_map.1 hc
      simpa using hw d hd
    · show permuteBy (shiftBy [a].length w) ([a] ++ L) = [a] ++ L'
      rw [permuteBy_shiftBy, e]
  | swap a b L => exact ⟨[(0, true)], by simp, rfl⟩
  | @trans L₁ L₂ L₃ h _ ih ih' =>
    obtain ⟨w, hw, e⟩ := ih
    obtain ⟨w', hw', e'⟩ := ih'
    refine ⟨w ++ w', fun c hc => ?_, by rw [permuteBy_append, e, e']⟩
    rcases List.mem_append.1 hc with hc | hc
    · exact hw c hc
    · rw [h.length_eq]
      exact hw' c hc

/-- The signs of capped pairs at the right end. -/
def capSigns : ℕ → List Bool
  | 0 => []
  | m + 1 => capSigns m ++ [false, true]

theorem length_capSigns (m : ℕ) : (capSigns m).length = 2 * m := by
  induction m with
  | zero => rfl
  | succ m ih => simp [capSigns, ih]; ring

theorem capSigns_add (m n : ℕ) : capSigns (m + n) = capSigns m ++ capSigns n := by
  induction n with
  | zero => simp [capSigns]
  | succ n ih => rw [← Nat.add_assoc, capSigns, ih, capSigns, List.append_assoc]

namespace DeltaTangle

/-- Caps on the last `m` pairs of strands, the last pair first. -/
def capTail : ℕ → DeltaTangle → DeltaTangle
  | 0, x => x
  | m + 1, x => capTail m (cap (x.top.length - 2) x)

variable {x : DeltaTangle} {F : List Bool} {i : ℕ}

theorem capTail_succ {m : ℕ} (hx : x.top = F ++ capSigns (m + 1)) :
    capTail (m + 1) x = capTail m (cap (F.length + 2 * m) x) ∧
      (cap (F.length + 2 * m) x).top = F ++ capSigns m := by
  have e : x.top.length - 2 = F.length + 2 * m := by
    rw [hx, List.length_append, length_capSigns]; omega
  refine ⟨by rw [capTail, e], ?_⟩
  have := top_cap (x := x) (l := F ++ capSigns m) (r := []) (s := true)
    (by simp [hx, capSigns]) (i := F.length + 2 * m)
    (by rw [List.length_append, length_capSigns])
  simpa using this

theorem top_capTail : ∀ {m : ℕ} {x : DeltaTangle}, x.top = F ++ capSigns m →
    (capTail m x).top = F
  | 0, x, h => by simpa [capSigns, capTail] using h
  | m + 1, x, h => by
    obtain ⟨h1, h2⟩ := capTail_succ h
    rw [h1]
    exact top_capTail h2

/-- An operation that commutes with a cap to its right commutes with all tail caps. -/
theorem capTail_comm (op : DeltaTangle → DeltaTangle) (F' : List Bool)
    (htop : ∀ (y : DeltaTangle) (R : List Bool), y.top = F ++ R → (op y).top = F' ++ R)
    (hcap : ∀ (y : DeltaTangle) (R : List Bool), y.top = F ++ R ++ [false, true] →
      op (cap (F.length + R.length) y) = cap (F'.length + R.length) (op y)) :
    ∀ {m : ℕ} {x : DeltaTangle}, x.top = F ++ capSigns m →
      op (capTail m x) = capTail m (op x)
  | 0, x, _ => rfl
  | m + 1, x, h => by
    obtain ⟨h1, h2⟩ := capTail_succ h
    obtain ⟨h1', -⟩ := capTail_succ (htop x _ h)
    rw [h1, capTail_comm op F' htop hcap h2, h1']
    refine congrArg (capTail m) ?_
    have := hcap x (capSigns m) (by rw [h, capSigns, List.append_assoc])
    rwa [length_capSigns] at this

theorem cross_capTail {m : ℕ} (hi : i + 1 < F.length) (p : Bool) (hx : x.top = F ++ capSigns m) :
    cross i p (capTail m x) = capTail m (cross i p x) := by
  refine capTail_comm (cross i p) (swapAt i F) (fun y R hy => ?_) (fun y R hy => ?_) hx
  · rw [top_cross_eq_swapAt, hy, swapAt_append_of_lt _ _ _ hi]
  · rw [length_swapAt]
    exact cross_cap (l := F ++ R) (s := true) (r := []) (by omega)
      (by simpa using hy) (by simp) p

theorem curl_capTail {m : ℕ} (hi : i < F.length) (n : ℤ) (hx : x.top = F ++ capSigns m) :
    curl i n (capTail m x) = capTail m (curl i n x) :=
  capTail_comm (curl i n) F (fun y R hy => by rw [top_curl, hy])
    (fun y R hy => curl_cap (l := F ++ R) (s := true) (r := []) (by omega)
      (by simpa using hy) (by simp) n) hx

theorem cup_capTail {m : ℕ} (hi : i ≤ F.length) (s : Bool) (hx : x.top = F ++ capSigns m) :
    cup i s (capTail m x) = capTail m (cup i s x) := by
  refine capTail_comm (cup i s) (F.take i ++ s :: (!s) :: F.drop i) (fun y R hy => ?_)
    (fun y R hy => ?_) hx
  · rw [top_cup (x := y) (l := F.take i) (r := F.drop i ++ R) (i := i)
      (by rw [hy, ← List.append_assoc, List.take_append_drop]) (by simp [hi])]
    simp
  · rw [cup_cap (l := F ++ R) (s := true) (r := []) (j := F.length + R.length) (by omega)
      (by simpa using hy) (by simp)]
    congr 1
    simp only [List.length_append, List.length_cons, List.length_take, List.length_drop]
    omega

theorem cap_capTail {m : ℕ} {l r : List Bool} {s : Bool} (hF : F = l ++ (!s) :: s :: r)
    (hl : l.length = i) (hx : x.top = F ++ capSigns m) :
    cap i (capTail m x) = capTail m (cap i x) := by
  refine capTail_comm (cap i) (l ++ r) (fun y R hy => ?_) (fun y R hy => ?_) hx
  · rw [top_cap (x := y) (l := l) (s := s) (r := r ++ R) (by simp [hy, hF]) hl]
    simp
  · have hlen : F.length + R.length = i + r.length + R.length + 2 := by simp [hF]; omega
    rw [hlen, cap_cap (k := i + r.length + R.length) (l := l) (s := s)
      (r := r ++ R ++ [false, true]) (by simp [hy, hF]) hl
      ⟨true, r ++ R, [], by simp, by simp [Nat.add_assoc]⟩]
    congr 1
    simp [← hl]

theorem act_capTail {m : ℕ} {w : List (ℕ × Bool)} (hw : ∀ c ∈ w, c.1 + 1 < F.length)
    (hx : x.top = F ++ capSigns m) : act w (capTail m x) = capTail m (act w x) := by
  induction w generalizing x F with
  | nil => rfl
  | cons c w ih =>
    show act w (cross c.1 c.2 (capTail m x)) = capTail m (act w (cross c.1 c.2 x))
    rw [cross_capTail (hw c List.mem_cons_self) c.2 hx]
    refine ih (F := swapAt c.1 F) (fun d hd => ?_) ?_
    · rw [length_swapAt]; exact hw d (List.mem_cons_of_mem _ hd)
    · rw [top_cross_eq_swapAt, hx, swapAt_append_of_lt _ _ _ (hw c List.mem_cons_self)]

/-- A cup at the left end is moved to the right by slides. -/
theorem act_slideRight_cup : ∀ (k : ℕ) (j : ℕ) (s : Bool) (x : DeltaTangle),
    j + k ≤ x.top.length → act (shiftBy j (slideRight k)) (cup j s x) = cup (j + k) s x
  | 0, _, _, _, _ => rfl
  | k + 1, j, s, x, h => by
    have e : shiftBy j (slideRight (k + 1)) =
        (j + 1, true) :: (j, true) :: shiftBy (j + 1) (slideRight k) := by
      simp [slideRight, shiftBy, Function.comp_def, Nat.add_comm 1 j, Nat.add_assoc]
    rw [e]
    show act (shiftBy (j + 1) (slideRight k)) (cross j true (cross (j + 1) true (cup j s x))) = _
    rw [cup_left (by omega), act_slideRight_cup k (j + 1) s x (by omega)]
    congr 1
    omega

/-- A pair slides to the right before it is capped. -/
theorem cap_slideRight : ∀ (rest : List Bool) (l : List Bool) (s : Bool) (r : List Bool)
    (x : DeltaTangle), x.top = l ++ (!s) :: s :: (rest ++ r) →
    cap (l.length + rest.length) (act (shiftBy l.length (slideRight rest.length)) x) =
      cap l.length x
  | [], _, _, _, _, _ => rfl
  | t :: rest, l, s, r, x, h => by
    have e : shiftBy l.length (slideRight (rest.length + 1)) =
        (l.length + 1, true) :: (l.length, true) ::
          shiftBy (l.length + 1) (slideRight rest.length) := by
      simp [slideRight, shiftBy, Function.comp_def, Nat.add_comm 1 l.length, Nat.add_assoc]
    rw [List.length_cons, e]
    show cap _ (act (shiftBy (l.length + 1) (slideRight rest.length))
      (cross l.length true (cross (l.length + 1) true x))) = _
    have h0 : x.top = (l ++ [!s]) ++ s :: t :: (rest ++ r) := by simp [h]
    have h1 : (cross (l.length + 1) true x).top = l ++ (!s) :: t :: s :: (rest ++ r) := by
      simp [top_cross h0 (i := l.length + 1) (by simp) true]
    have h2 : (cross l.length true (cross (l.length + 1) true x)).top =
        (l ++ [t]) ++ (!s) :: s :: (rest ++ r) := by simp [top_cross h1 rfl true]
    have := cap_slideRight rest (l ++ [t]) s r _ h2
    rw [List.length_append, List.length_singleton] at this
    rw [show l.length + (rest.length + 1) = l.length + 1 + rest.length by omega, this,
      cap_left (l := l) (s := s) (t := t) (r := rest ++ r) (by simp [h]) rfl]

/-- Two neighbouring pairs may be exchanged before both are capped. -/
theorem capTail_swapPairs {m n : ℕ} (hx : x.top = F ++ capSigns (m + 2 + n)) :
    capTail (m + 2 + n) (act (shiftBy (F.length + 2 * m) (slideRight 2)) x) =
      capTail (m + 2 + n) x := by
  induction n generalizing x with
  | zero =>
    let j := F.length + 2 * m
    let R := shiftBy j (slideRight 2)
    have hx' : x.top = (F ++ capSigns m) ++ [false, true, false, true] := by
      simp [hx, capSigns, List.append_assoc]
    have hj : (F ++ capSigns m).length = j := by simp [length_capSigns, j]
    have hR : (act R x).top = F ++ capSigns (m + 2) := by
      rw [top_act, hx', show R = shiftBy (F ++ capSigns m).length (slideRight 2) by rw [hj],
        permuteBy_shiftBy]
      simp [capSigns, slideRight, permuteBy, shiftBy, swapAt, List.append_assoc]
    obtain ⟨a1, a2⟩ := capTail_succ (m := m + 1) hR
    obtain ⟨b1, b2⟩ := capTail_succ (m := m + 1) hx
    rw [Nat.add_zero, a1, b1, (capTail_succ a2).1, (capTail_succ b2).1]
    refine congrArg (capTail m) ?_
    have e := cap_slideRight [false, true] (F ++ capSigns m) true [] x (by simpa using hx')
    rw [hj] at e
    rw [show F.length + 2 * (m + 1) = j + 2 by simp [j]; omega]
    simp only [List.length_cons, List.length_nil] at e
    rw [show cap (j + 2) (act R x) = cap j x from e]
    exact (cap_cap (k := j) (l := F ++ capSigns m) (s := true) (r := [false, true])
      (by simpa using hx') hj ⟨true, [], [], rfl, rfl⟩).symm
  | succ n ih =>
    have hx' : x.top = (F ++ capSigns (m + 2)) ++ capSigns (n + 1) := by
      rw [hx, List.append_assoc, ← capSigns_add]
    have hletters : ∀ c ∈ shiftBy (F.length + 2 * m) (slideRight 2),
        c.1 + 1 < (F ++ capSigns (m + 2 + n)).length := by
      intro c hc
      simp [shiftBy, slideRight] at hc
      simp only [List.length_append, length_capSigns]
      rcases hc with rfl | rfl | rfl | rfl <;> simp only <;> omega
    have hx1 : x.top = (F ++ capSigns (m + 2 + n)) ++ capSigns 1 := by
      rw [hx, List.append_assoc, ← capSigns_add]
      rfl
    have e := act_capTail hletters hx1
    have e1 : ∀ y : DeltaTangle, y.top = F ++ capSigns (m + 2 + (n + 1)) →
        capTail (m + 2 + (n + 1)) y = capTail (m + 2 + n) (capTail 1 y) := fun y hy => by
      obtain ⟨a, -⟩ := capTail_succ (m := m + 2 + n) hy
      rw [show m + 2 + (n + 1) = m + 2 + n + 1 from rfl, a]
      refine congrArg _ ?_
      show _ = cap (y.top.length - 2) y
      rw [hy, List.length_append, length_capSigns]
      congr 1
    have hR : (act (shiftBy (F.length + 2 * m) (slideRight 2)) x).top =
        F ++ capSigns (m + 2 + (n + 1)) := by
      rw [top_act, hx1, (permuteBy_append_of_lt (G := fun _ _ => 0) _ hletters).1]
      rw [show m + 2 + (n + 1) = (m + 2 + n) + 1 from rfl, capSigns_add (m + 2 + n) 1,
        ← List.append_assoc]
      congr 1
      rw [capSigns_add (m + 2) n, ← List.append_assoc,
        (permuteBy_append_of_lt (G := fun _ _ => 0) _ (fun c hc => ?_)).1]
      · congr 1
        rw [capSigns_add m 2, ← List.append_assoc,
          show F.length + 2 * m = (F ++ capSigns m).length by simp [length_capSigns],
          permuteBy_shiftBy]
        rfl
      · simp [shiftBy, slideRight] at hc
        simp only [List.length_append, length_capSigns]
        rcases hc with rfl | rfl | rfl | rfl <;> simp only <;> omega
    rw [e1 _ hR, e1 _ hx, ← e]
    exact ih (top_capTail hx1)

end DeltaTangle

end FiniteTypeFoundations

end
