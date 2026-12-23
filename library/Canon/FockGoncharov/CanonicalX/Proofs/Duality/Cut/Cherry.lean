import Canon.FockGoncharov.CanonicalX.Proofs.Duality.AtomicA.Segments
import Canon.FockGoncharov.CanonicalX.Proofs.Duality.Tropical

/-!
# Parts of a graph that the leaves cross like a loop

An oriented edge `d` leads into a part of the graph that is loop-like of weight `β` for the
coordinates `m` and the weight `W`, with total `P`, when the segment sums of the leaves through
that part are bounded as if the part were a loop with the coordinate `β` and the weight `P` at
the end of `d`. A loop is such a part, and two such parts under a common vertex form one again
as soon as the coordinates of the two child edges pass the thresholds and the weights of the
short windings around the vertex are not positive.

## Main results

* `loopLike_of_loop`: a loop.
* `LoopLike.cherry`: two loop-like children collapse to one loop-like part.
-/

namespace ConjectureProofs.FGDuality

open FockGoncharov FockGoncharov.TrivalentRibbonGraph

variable {E : Type*} [Fintype E] [DecidableEq E]

/-- The leaves cross the part beyond the oriented edge `d`, which consists of the oriented edges
in `S`, like a loop of coordinate `β` and weight `P`. The sums on the other side enter through
the hypotheses of the two fields, only for shorter runs. -/
structure LoopLike (Γ : TrivalentRibbonGraph E) (m W : E → ℤ) (d : E × Bool) (β P : ℤ)
    (S : Set (E × Bool)) : Prop where
  /-- The coordinate of the loop is not negative. -/
  nonneg : 0 ≤ β
  /-- A run that enters the part, with the sum `c` up to the entering piece included. -/
  enter : ∀ (u : ℤ) (n : ℕ) (c : ℤ), ((leafNext Γ m)^[n + 1] (d, u)).2 < 0 →
    (u < 0 → c ≤ 0) → (u < 0 → u + β < 0 → c + P ≤ 0) →
    ((0 ≤ u ∨ u + β < 0) → ∀ k < n,
      ((leafNext Γ m)^[k] (otherEnd d, u + β + m d.1)).2 < 0 →
        c + P + segmentSum Γ m W (otherEnd d, u + β + m d.1) k ≤ 0) →
    (∀ u' : ℤ, ∀ k < n, m d.1 ≤ u' → ((leafNext Γ m)^[k] (otherEnd d, u')).2 < 0 →
      segmentSum Γ m W (otherEnd d, u') k ≤ 0) →
    c + segmentSum Γ m W (leafNext Γ m (d, u)) n ≤ 0
  /-- A segment that starts in the part. -/
  inside : ∀ (s : (E × Bool) × ℤ) (n : ℕ), s.1 ∈ S → m s.1.1 ≤ s.2 →
    ((leafNext Γ m)^[n] s).2 < 0 →
    (∀ u' : ℤ, ∀ k < n, m d.1 ≤ u' → ((leafNext Γ m)^[k] (otherEnd d, u')).2 < 0 →
      segmentSum Γ m W (otherEnd d, u') k ≤ 0) →
    (∀ u' : ℤ, ∀ k < n, β + m d.1 ≤ u' → ((leafNext Γ m)^[k] (otherEnd d, u')).2 < 0 →
      P + segmentSum Γ m W (otherEnd d, u') k ≤ 0) →
    segmentSum Γ m W s n ≤ 0

variable {Γ : TrivalentRibbonGraph E} {m W : E → ℤ}

/-- **A loop is loop-like.** -/
theorem loopLike_of_loop {d y : E × Bool} (h : 0 ≤ m y.1)
    (h₁ : Γ.rot (otherEnd d) = y) (h₂ : Γ.rot y = otherEnd y)
    (h₃ : Γ.rot (otherEnd y) = otherEnd d) :
    LoopLike Γ m W d (m y.1) (W y.1) {y, otherEnd y} := by
  have er : Γ.right d = y := by rw [right_apply, h₁]
  have el : Γ.left d = otherEnd y := (left_eq_iff _ _ _).2 h₃
  have err : Γ.right y = otherEnd d := by rw [right_apply]; exact h₃
  have ell : Γ.left (otherEnd y) = otherEnd d :=
    (left_eq_iff _ _ _).2 (by rw [h₁, otherEnd_otherEnd_eq])
  have elr : Γ.right (otherEnd y) = otherEnd y := by rw [right_apply, otherEnd_otherEnd_eq, h₂]
  have hod : (otherEnd d).1 = d.1 := rfl
  have hoy : (otherEnd y).1 = y.1 := rfl
  have inner : ∀ (k : ℕ) (w : ℤ), 0 ≤ w → 0 ≤ ((leafNext Γ m)^[k] (otherEnd y, w)).2 := by
    intro k
    induction k with
    | zero => exact fun w hw => hw
    | succ k ih =>
      intro w hw
      rw [Function.iterate_succ_apply, leafNext_of_nonneg Γ m hw, elr]
      exact ih _ (by simp only [hoy]; omega)
  refine ⟨h, fun u n c hn h0 h1 hout hstart => ?_, fun s n hs hu hn hstart hstart' => ?_⟩
  · rw [Function.iterate_succ_apply] at hn
    rcases lt_or_ge u 0 with hu | hu
    · rw [leafNext_of_neg Γ m hu, el, hoy] at hn ⊢
      rcases lt_or_ge (u + m y.1) 0 with h4 | h4
      · rcases n with _ | n
        · simpa [segmentSum_zero, hoy] using h1 hu h4
        rw [Function.iterate_succ_apply, leafNext_of_neg Γ m h4, ell, hod] at hn
        rw [segmentSum_succ_left, leafNext_of_neg Γ m h4, ell, hod, hoy, ← add_assoc]
        exact hout (Or.inr h4) n n.lt_succ_self hn
      · exact absurd (inner n _ h4) (not_le.2 hn)
    · rw [leafNext_of_nonneg Γ m hu, er] at hn ⊢
      have h4 : 0 ≤ u + m y.1 := by omega
      rcases n with _ | n
      · simp only [Function.iterate_zero_apply] at hn
        omega
      rw [Function.iterate_succ_apply, leafNext_of_nonneg Γ m h4, err, hod] at hn
      rw [segmentSum_succ_left, leafNext_of_nonneg Γ m h4, err, hod, ← add_assoc]
      exact hout (Or.inl hu) n n.lt_succ_self hn
  · obtain ⟨e, u⟩ := s
    dsimp only at hs hu
    rcases hs with rfl | rfl
    · have h4 : 0 ≤ u := h.trans hu
      rcases n with _ | n
      · simp only [Function.iterate_zero_apply] at hn
        omega
      rw [Function.iterate_succ_apply, leafNext_of_nonneg Γ m h4, err, hod] at hn
      rw [segmentSum_succ_left, leafNext_of_nonneg Γ m h4, err, hod]
      exact hstart' _ n n.lt_succ_self (by omega) hn
    · rw [hoy] at hu
      exact absurd (inner n u (h.trans hu)) (not_le.2 hn)

/-- The weights of the windings around a vertex with the children of coordinates `X, Y` and the
loop coordinates `β₁, β₂`: from the turn into the second child, with the sum `a` before it and a
position at least `lo`, after `j` rounds. -/
def TurnBound (X Y β₁ β₂ w₁ w₂ P₁ P₂ a lo : ℤ) : Prop :=
  ∀ j : ℕ, (j = 0 ∨ lo + ((j : ℤ) - 1) * (β₁ + β₂ + 2 * (X + Y)) < -2 * X - β₂) →
    let A := a + j * (P₁ + P₂ + 2 * (w₁ + w₂))
    (lo + j * (β₁ + β₂ + 2 * (X + Y)) + X < 0 → A + w₂ ≤ 0) ∧
      (lo + j * (β₁ + β₂ + 2 * (X + Y)) + X + β₂ < 0 → A + w₂ + P₂ ≤ 0) ∧
      A + 2 * w₂ + P₂ ≤ 0 ∧
      (lo + (j + 1) * (β₁ + β₂ + 2 * (X + Y)) < Y + β₁ → A + 2 * w₂ + P₂ + w₁ ≤ 0) ∧
      (lo + (j + 1) * (β₁ + β₂ + 2 * (X + Y)) < Y → A + 2 * w₂ + P₂ + w₁ + P₁ ≤ 0)

/-- **Two loop-like children collapse to one loop-like part.** At the vertex the entering edge
`d` is followed by the first child `p₁` and then by the second child `p₂`. -/
theorem LoopLike.cherry {d p₁ p₂ : E × Bool} {β₁ P₁ β₂ P₂ : ℤ} {S₁ S₂ : Set (E × Bool)}
    (hr₁ : Γ.rot (otherEnd d) = p₁) (hr₂ : Γ.rot p₁ = p₂) (hr₃ : Γ.rot p₂ = otherEnd d)
    (h₁ : LoopLike Γ m W p₁ β₁ P₁ S₁) (h₂ : LoopLike Γ m W p₂ β₂ P₂ S₂)
    (hβ : 0 ≤ β₁ + β₂ + 2 * (m p₂.1 + m p₁.1)) (hY : 0 ≤ m p₁.1) (hX : m p₂.1 + β₂ ≤ 0)
    (hw : W p₂.1 ≤ 0) (hwP : W p₂.1 + P₂ ≤ 0) (hw₂ : 2 * W p₂.1 + P₂ + W p₁.1 ≤ 0)
    (hw₂' : 2 * W p₂.1 + P₂ + W p₁.1 + P₁ ≤ 0)
    (hw₁ : m p₂.1 + m p₁.1 < 0 → W p₂.1 + W p₁.1 ≤ 0)
    (hw₁' : m p₂.1 + m p₁.1 + β₁ < 0 → W p₂.1 + W p₁.1 + P₁ ≤ 0)
    (hw₂'' : β₂ + m p₂.1 + m p₁.1 < 0 → P₂ + W p₂.1 + W p₁.1 ≤ 0)
    (hT : TurnBound (m p₂.1) (m p₁.1) β₁ β₂ (W p₁.1) (W p₂.1) P₁ P₂ 0
      (-(β₁ + β₂ + 2 * (m p₂.1 + m p₁.1))))
    (hT₁ : TurnBound (m p₂.1) (m p₁.1) β₁ β₂ (W p₁.1) (W p₂.1) P₁ P₂ (W p₁.1) (m p₁.1))
    (hT₂ : TurnBound (m p₂.1) (m p₁.1) β₁ β₂ (W p₁.1) (W p₂.1) P₁ P₂
      (W p₂.1 + 2 * W p₁.1 + P₁) (m p₂.1 + 2 * m p₁.1 + β₁))
    (hT₃ : TurnBound (m p₂.1) (m p₁.1) β₁ β₂ (W p₁.1) (W p₂.1) P₁ P₂ (P₁ + W p₁.1)
      (β₁ + m p₁.1))
    (hT₄ : TurnBound (m p₂.1) (m p₁.1) β₁ β₂ (W p₁.1) (W p₂.1) P₁ P₂
      (P₂ + W p₂.1 + 2 * W p₁.1 + P₁) (β₂ + m p₂.1 + 2 * m p₁.1 + β₁)) :
    LoopLike Γ m W d (β₁ + β₂ + 2 * (m p₂.1 + m p₁.1)) (P₁ + P₂ + 2 * (W p₁.1 + W p₂.1))
      (S₁ ∪ S₂ ∪ {p₁, p₂, otherEnd p₁, otherEnd p₂}) := by
  have er : Γ.right d = p₁ := by rw [right_apply, hr₁]
  have el : Γ.left d = p₂ := (left_eq_iff _ _ _).2 hr₃
  have er1 : Γ.right (otherEnd p₁) = p₂ := by rw [right_apply, otherEnd_otherEnd_eq, hr₂]
  have el1 : Γ.left (otherEnd p₁) = otherEnd d :=
    (left_eq_iff _ _ _).2 (by rw [otherEnd_otherEnd_eq, hr₁])
  have er2 : Γ.right (otherEnd p₂) = otherEnd d := by rw [right_apply, otherEnd_otherEnd_eq, hr₃]
  have el2 : Γ.left (otherEnd p₂) = p₁ := (left_eq_iff _ _ _).2 (by rw [otherEnd_otherEnd_eq, hr₂])
  have hod : ∀ y : E × Bool, (otherEnd y).1 = y.1 := fun _ => rfl
  have hb₁ := h₁.nonneg
  have hb₂ := h₂.nonneg
  set X := m p₂.1
  set Y := m p₁.1
  set w₁ := W p₁.1
  set w₂ := W p₂.1
  set β := β₁ + β₂ + 2 * (X + Y) with hβdef
  set P := P₁ + P₂ + 2 * (w₁ + w₂) with hPdef
  set f := leafNext Γ m with hf
  set o := otherEnd d
  have ho : o.1 = d.1 := rfl
  -- the runs inside, given the sums on the other side for runs shorter than `N`
  have key : ∀ N : ℕ, (∀ u' : ℤ, ∀ k < N, m d.1 ≤ u' → (f^[k] (o, u')).2 < 0 →
      segmentSum Γ m W (o, u') k ≤ 0) → ∀ n ≤ N,
      (∀ a lo : ℤ, TurnBound X Y β₁ β₂ w₁ w₂ P₁ P₂ a lo → ∀ (z : ℤ) (j : ℕ), 0 ≤ z →
        lo + j * β ≤ z → (j = 0 ∨ lo + ((j : ℤ) - 1) * β < -2 * X - β₂) →
          (f^[n] (p₂, z + X)).2 < 0 → a + j * P + segmentSum Γ m W (p₂, z + X) n ≤ 0) ∧
      (∀ u : ℤ, Y ≤ u → (f^[n] (otherEnd p₁, u)).2 < 0 →
        segmentSum Γ m W (otherEnd p₁, u) n ≤ 0) ∧
      ∀ u : ℤ, X ≤ u → (f^[n] (otherEnd p₂, u)).2 < 0 →
        segmentSum Γ m W (otherEnd p₂, u) n ≤ 0 := by
    intro N hN n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
    intro hnN
    refine ⟨fun a lo hab z j hz hlo hj hn => ?_, fun u hu hn => ?_, fun u hu hn => ?_⟩
    · obtain ⟨hA, hA', hA'', hA₁, hA₁'⟩ := hab j hj
      rcases n with _ | n
      · simp only [segmentSum_zero, Function.iterate_zero_apply] at hn ⊢
        exact hA (by linarith)
      have hsucc : segmentSum Γ m W (p₂, z + X) (n + 1) =
          w₂ + segmentSum Γ m W (f (p₂, z + X)) n := segmentSum_succ_left _ _ n
      rw [hsucc, ← add_assoc]
      refine h₂.enter (z + X) n _ hn (fun h => hA (by linarith)) (fun _ h => hA' (by linarith))
        (fun hcase k hk hk' => ?_)
        (fun u' k hk hu' hk' => (ih k (by omega) (by omega)).2.2 u' hu' hk')
      rcases k with _ | k
      · simp only [segmentSum_zero, hod]
        linarith
      rw [segmentSum_succ_left]
      rw [Function.iterate_succ_apply] at hk'
      simp only [hod] at hk' ⊢
      rcases lt_or_ge (z + X + β₂ + X) 0 with hz2 | hz2
      · rw [leafNext_of_neg Γ m hz2, el2] at hk' ⊢
        have hsum : a + j * P + w₂ + P₂ + (w₂ + segmentSum Γ m W (p₁, z + X + β₂ + X + Y) k) =
            a + j * P + 2 * w₂ + P₂ + segmentSum Γ m W (p₁, z + X + β₂ + X + Y) k := by ring
        rw [hsum]
        rcases k with _ | k
        · simp only [segmentSum_zero, Function.iterate_zero_apply] at hk' ⊢
          refine hA₁ ?_
          rw [add_mul, one_mul]
          linarith
        rw [segmentSum_succ_left, ← add_assoc]
        refine h₁.enter _ k _ hk' (fun hneg => hA₁ ?_) (fun _ hneg => ?_)
          (fun _ i hi hi' => ?_)
          (fun u' i hi hu' hi' => (ih i (by omega) (by omega)).2.1 u' hu' hi')
        · rw [add_mul, one_mul]
          linarith
        · refine hA₁' ?_
          rw [add_mul, one_mul]
          linarith
        have hval : z + X + β₂ + X + Y + β₁ + Y = z + β := by rw [hβdef]; ring
        rw [hval] at hi' ⊢
        rcases i with _ | i
        · simp only [Function.iterate_zero_apply] at hi'
          omega
        rw [Function.iterate_succ_apply, leafNext_of_nonneg Γ m (add_nonneg hz hβ), er1]
          at hi'
        rw [segmentSum_succ_left, leafNext_of_nonneg Γ m (add_nonneg hz hβ), er1]
        have h := (ih i (by omega) (by omega)).1 a lo hab (z + β) (j + 1) (add_nonneg hz hβ)
          (by push_cast; linarith) (Or.inr (by push_cast; linarith)) hi'
        simp only [hod, ho] at *
        push_cast at h
        linarith
      · rw [leafNext_of_nonneg Γ m hz2, er2] at hk' ⊢
        simp only [hod, ho] at *
        have h := hN (z + X + β₂ + X + m d.1) k (by omega) (by linarith) hk'
        linarith
    · rcases n with _ | n
      · simp only [Function.iterate_zero_apply] at hn
        omega
      have hu0 : 0 ≤ u := hY.trans hu
      rw [Function.iterate_succ_apply, hf, leafNext_of_nonneg Γ m hu0, er1, ← hf] at hn
      rw [segmentSum_succ_left, leafNext_of_nonneg Γ m hu0, er1, hod]
      have h := (ih n n.lt_succ_self (by omega)).1 w₁ Y hT₁ u 0 hu0
        (by push_cast; linarith) (Or.inl rfl) hn
      push_cast at h
      linarith
    · rcases n with _ | n
      · simp only [segmentSum_zero, hod]
        exact hw
      rw [segmentSum_succ_left, hod]
      rw [Function.iterate_succ_apply] at hn
      rcases lt_or_ge u 0 with hu0 | hu0
      · rw [hf, leafNext_of_neg Γ m hu0, el2, ← hf] at hn
        rw [leafNext_of_neg Γ m hu0, el2]
        rcases n with _ | n
        · simp only [segmentSum_zero, Function.iterate_zero_apply] at hn ⊢
          exact hw₁ (by linarith)
        rw [segmentSum_succ_left, ← add_assoc]
        refine h₁.enter _ n _ hn (fun hneg => hw₁ (by linarith)) (fun _ hneg => hw₁' (by linarith))
          (fun _ i hi hi' => ?_)
          (fun u' i hi hu' hi' => (ih i (by omega) (by omega)).2.1 u' hu' hi')
        have hz : 0 ≤ u + Y + β₁ + Y := by linarith
        rcases i with _ | i
        · simp only [Function.iterate_zero_apply] at hi'
          omega
        rw [Function.iterate_succ_apply, leafNext_of_nonneg Γ m hz, er1] at hi'
        rw [segmentSum_succ_left, leafNext_of_nonneg Γ m hz, er1]
        have h := (ih i (by omega) (by omega)).1 _ _ hT₂ (u + Y + β₁ + Y) 0 hz
          (by push_cast; linarith) (Or.inl rfl) hi'
        simp only [hod, ho] at *
        push_cast at h
        linarith
      · rw [hf, leafNext_of_nonneg Γ m hu0, er2, ← hf] at hn
        rw [leafNext_of_nonneg Γ m hu0, er2]
        simp only [hod, ho] at *
        have h := hN (u + m d.1) n (by omega) (by linarith) hn
        linarith
  refine ⟨hβ, fun u n c hn h0 h1 hout hstart => ?_, fun s n hs hu hn hstart hstart' => ?_⟩
  · have hin := key n hstart
    rw [Function.iterate_succ_apply] at hn
    rcases lt_or_ge u 0 with hu | hu
    · have hc := h0 hu
      have hj0 := hT 0 (Or.inl rfl)
      simp only [Nat.cast_zero, zero_mul, zero_add] at hj0
      obtain ⟨-, -, hj0'', -, -⟩ := hj0
      rw [leafNext_of_neg Γ m hu, el] at hn ⊢
      rcases n with _ | n
      · simp only [segmentSum_zero]
        linarith
      rw [segmentSum_succ_left, ← add_assoc]
      refine h₂.enter _ n _ hn (fun _ => by linarith) (fun _ _ => by linarith)
        (fun _ k hk hk' => ?_) (fun u' k hk hu' hk' => (hin k (by omega)).2.2 u' hu' hk')
      have hz2 : u + X + β₂ + X < 0 := by linarith
      rcases k with _ | k
      · simp only [segmentSum_zero, hod]
        linarith
      rw [Function.iterate_succ_apply, leafNext_of_neg Γ m hz2, el2] at hk'
      rw [segmentSum_succ_left, leafNext_of_neg Γ m hz2, el2]
      simp only [hod]
      rcases k with _ | k
      · simp only [segmentSum_zero]
        linarith
      rw [segmentSum_succ_left, ← add_assoc, ← add_assoc]
      refine h₁.enter _ k _ hk' (fun _ => by linarith) (fun _ _ => by linarith)
        (fun _ i hi hi' => ?_) (fun u' i hi hu' hi' => (hin i (by omega)).2.1 u' hu' hi')
      have hval : u + X + β₂ + X + Y + β₁ + Y = u + β := by rw [hβdef]; ring
      rw [hval] at hi' ⊢
      rcases lt_or_ge (u + β) 0 with hz' | hz'
      · have hcP := h1 hu hz'
        rcases i with _ | i
        · simp only [segmentSum_zero, hod]
          linarith
        rw [Function.iterate_succ_apply, leafNext_of_neg Γ m hz', el1] at hi'
        rw [segmentSum_succ_left, leafNext_of_neg Γ m hz', el1]
        have h := hout (Or.inr hz') i (by omega) hi'
        simp only [hod, ho] at *
        linarith
      · rcases i with _ | i
        · simp only [Function.iterate_zero_apply] at hi'
          omega
        rw [Function.iterate_succ_apply, leafNext_of_nonneg Γ m hz', er1] at hi'
        rw [segmentSum_succ_left, leafNext_of_nonneg Γ m hz', er1]
        have h := (hin i (by omega)).1 0 (-β) hT (u + β) 1 hz' (by push_cast; linarith)
          (Or.inr (by push_cast; linarith)) hi'
        simp only [hod, ho] at *
        push_cast at h
        linarith
    · rw [leafNext_of_nonneg Γ m hu, er] at hn ⊢
      rcases n with _ | n
      · simp only [Function.iterate_zero_apply] at hn
        omega
      rw [segmentSum_succ_left, ← add_assoc]
      refine h₁.enter _ n _ hn (fun h => absurd h (by omega)) (fun h => absurd h (by omega))
        (fun _ k hk hk' => ?_) (fun u' k hk hu' hk' => (hin k (by omega)).2.1 u' hu' hk')
      have hz : 0 ≤ u + Y + β₁ + Y := by linarith
      rcases k with _ | k
      · simp only [Function.iterate_zero_apply] at hk'
        omega
      rw [Function.iterate_succ_apply, leafNext_of_nonneg Γ m hz, er1] at hk'
      rw [segmentSum_succ_left, leafNext_of_nonneg Γ m hz, er1]
      simp only [hod]
      have hv : 0 ≤ u + Y + β₁ + Y + X := by linarith
      rcases k with _ | k
      · simp only [Function.iterate_zero_apply] at hk'
        omega
      rw [segmentSum_succ_left, ← add_assoc, ← add_assoc]
      refine h₂.enter _ k _ hk' (fun h => absurd h (by omega)) (fun h => absurd h (by omega))
        (fun _ i hi hi' => ?_) (fun u' i hi hu' hi' => (hin i (by omega)).2.2 u' hu' hi')
      have hval : u + Y + β₁ + Y + X + β₂ + X = u + β := by rw [hβdef]; ring
      rw [hval] at hi' ⊢
      have hz' : 0 ≤ u + β := by linarith
      rcases i with _ | i
      · simp only [Function.iterate_zero_apply] at hi'
        omega
      rw [Function.iterate_succ_apply, leafNext_of_nonneg Γ m hz', er2] at hi'
      rw [segmentSum_succ_left, leafNext_of_nonneg Γ m hz', er2]
      have h := hout (Or.inl hu) i (by omega) hi'
      simp only [hod, ho] at *
      linarith
  · obtain ⟨y, u⟩ := s
    dsimp only at hs hu
    have hin := key n hstart
    have hfrom₁ : ∀ u' : ℤ, ∀ k < n, m p₁.1 ≤ u' → (f^[k] (otherEnd p₁, u')).2 < 0 →
        segmentSum Γ m W (otherEnd p₁, u') k ≤ 0 :=
      fun u' k hk hu' hk' => (hin k hk.le).2.1 u' hu' hk'
    have hfrom₂ : ∀ u' : ℤ, ∀ k < n, m p₂.1 ≤ u' → (f^[k] (otherEnd p₂, u')).2 < 0 →
        segmentSum Γ m W (otherEnd p₂, u') k ≤ 0 :=
      fun u' k hk hu' hk' => (hin k hk.le).2.2 u' hu' hk'
    -- the runs that start at the loop of one of the children
    have hpass₁ : ∀ u' : ℤ, ∀ k < n, β₁ + m p₁.1 ≤ u' → (f^[k] (otherEnd p₁, u')).2 < 0 →
        P₁ + segmentSum Γ m W (otherEnd p₁, u') k ≤ 0 := by
      intro u' k hk hu' hk'
      have hu0 : 0 ≤ u' := by linarith
      rcases k with _ | k
      · simp only [Function.iterate_zero_apply] at hk'
        omega
      rw [Function.iterate_succ_apply, hf, leafNext_of_nonneg Γ m hu0, er1, ← hf] at hk'
      rw [segmentSum_succ_left, leafNext_of_nonneg Γ m hu0, er1, hod]
      have h := (hin k (by omega)).1 _ _ hT₃ u' 0 hu0 (by push_cast; linarith) (Or.inl rfl) hk'
      push_cast at h
      linarith
    have hpass₂ : ∀ u' : ℤ, ∀ k < n, β₂ + m p₂.1 ≤ u' → (f^[k] (otherEnd p₂, u')).2 < 0 →
        P₂ + segmentSum Γ m W (otherEnd p₂, u') k ≤ 0 := by
      intro u' k hk hu' hk'
      rcases k with _ | k
      · simp only [segmentSum_zero, hod]
        linarith
      rw [Function.iterate_succ_apply] at hk'
      rw [segmentSum_succ_left, hod, ← add_assoc]
      rcases lt_or_ge u' 0 with hu0 | hu0
      · rw [hf, leafNext_of_neg Γ m hu0, el2, ← hf] at hk'
        rw [leafNext_of_neg Γ m hu0, el2]
        rcases k with _ | k
        · simp only [segmentSum_zero, Function.iterate_zero_apply] at hk' ⊢
          exact hw₂'' (by linarith)
        rw [segmentSum_succ_left, ← add_assoc]
        refine h₁.enter _ k _ hk' (fun hneg => hw₂'' (by linarith))
          (fun _ hneg => absurd hneg (by omega)) (fun _ i hi hi' => ?_)
          (fun u'' i hi hu'' hi' => hfrom₁ u'' i (by omega) hu'' hi')
        have hz : 0 ≤ u' + Y + β₁ + Y := by linarith
        rcases i with _ | i
        · simp only [Function.iterate_zero_apply] at hi'
          omega
        rw [Function.iterate_succ_apply, leafNext_of_nonneg Γ m hz, er1] at hi'
        rw [segmentSum_succ_left, leafNext_of_nonneg Γ m hz, er1]
        have h := (hin i (by omega)).1 _ _ hT₄ (u' + Y + β₁ + Y) 0 hz
          (by push_cast; linarith) (Or.inl rfl) hi'
        simp only [hod, ho] at *
        push_cast at h
        linarith
      · rw [hf, leafNext_of_nonneg Γ m hu0, er2, ← hf] at hk'
        rw [leafNext_of_nonneg Γ m hu0, er2]
        simp only [hod, ho] at *
        have h := hstart (u' + m d.1) k (by omega) (by linarith) hk'
        linarith
    rcases hs with (hs | hs) | hs
    · exact h₁.inside _ n hs hu hn hfrom₁ hpass₁
    · exact h₂.inside _ n hs hu hn hfrom₂ hpass₂
    rcases hs with rfl | rfl | rfl | rfl
    · have hu0 : 0 ≤ u := hY.trans hu
      rcases n with _ | n
      · simp only [Function.iterate_zero_apply] at hn
        omega
      rw [segmentSum_succ_left]
      refine h₁.enter u n _ hn (fun h => absurd h (by omega)) (fun h => absurd h (by omega))
        (fun _ k hk hk' => ?_) (fun u' k hk hu' hk' => hfrom₁ u' k (by omega) hu' hk')
      have hz : 0 ≤ u + β₁ + Y := by omega
      rcases k with _ | k
      · simp only [Function.iterate_zero_apply] at hk'
        omega
      rw [Function.iterate_succ_apply, leafNext_of_nonneg Γ m hz, er1] at hk'
      rw [segmentSum_succ_left, leafNext_of_nonneg Γ m hz, er1]
      simp only [hod]
      have hv : 0 ≤ u + β₁ + Y + X := by linarith
      rcases k with _ | k
      · simp only [Function.iterate_zero_apply] at hk'
        omega
      rw [segmentSum_succ_left, ← add_assoc, ← add_assoc]
      refine h₂.enter _ k _ hk' (fun h => absurd h (by omega)) (fun h => absurd h (by omega))
        (fun _ i hi hi' => ?_) (fun u' i hi hu' hi' => hfrom₂ u' i (by omega) hu' hi')
      have hz' : 0 ≤ u + β₁ + Y + X + β₂ + X := by linarith
      rcases i with _ | i
      · simp only [Function.iterate_zero_apply] at hi'
        omega
      rw [Function.iterate_succ_apply, leafNext_of_nonneg Γ m hz', er2] at hi'
      rw [segmentSum_succ_left, leafNext_of_nonneg Γ m hz', er2]
      have h := hstart' (u + β₁ + Y + X + β₂ + X + m d.1) i (by omega) (by linarith) hi'
      simp only [hod, ho] at *
      linarith
    · have h := (hin n le_rfl).1 0 (-β) hT (u - X) 0 (by linarith) (by push_cast; linarith)
        (Or.inl rfl) (by rwa [sub_add_cancel])
      rw [sub_add_cancel] at h
      push_cast at h
      linarith
    · exact (hin n le_rfl).2.1 u hu hn
    · exact (hin n le_rfl).2.2 u hu hn

end ConjectureProofs.FGDuality
