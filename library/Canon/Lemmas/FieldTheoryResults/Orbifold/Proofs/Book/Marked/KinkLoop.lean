/-
A loop of configurations with an extra turn of one strand next to the axis.
-/
import Canon.Lemmas.Braid.ConfLoop.Destabilise
import Canon.Lemmas.Braid.ConfLoop.Jump
import Canon.Lemmas.Braid.ConfLoop.Kink
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Book.Marked.Section
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# The loop with a kink

Let a loop of configurations have its strand `k` next to the axis, at the radius `3/2` and the
height `1`, for the angles from `1` to `3`, the other strands being farther than `2` there.  Then
it is homotopic, with all points at the angle `0` at rest, to a loop with an arc at the radius
`1/2` along which the height of `k` rises (or falls), and this arc can be replaced by a kink: an
extra turn at the radius `1/2`, followed by a new strand.  The loop with the new strand reads the
word before the window, one crossing of the two innermost slots, and the word after it.

## Main results

* `FieldTheoryResults.Orbifold.readsOn_map_liftLetter`: reading with an idle innermost strand.
* `FieldTheoryResults.Orbifold.exists_kinkLoop`: the loop with the kink.
-/

open Set Function
open Braid Braid.ClosedBraid
open scoped ContDiff Manifold

noncomputable section

namespace FieldTheoryResults.Orbifold

variable {A B : Type*} {N n : ℕ}

/-- **Reading with an idle innermost strand.**  If the strands `ι a` read a word and the strand `o`
in the last slot stays nearer to the axis, all strands together read the word in the first
slots. -/
theorem readsOn_map_liftLetter {r z : B → ℝ → ℝ} (ι : A → B) (o : B) :
    ∀ {w : List (Fin (N - 1) × Bool)} {e' : B ≃ Fin (N + 1)} {e : A ≃ Fin N} {α β : ℝ},
      (∀ a, (e' (ι a) : ℕ) = e a) → (e' o : ℕ) = N →
      ReadsOn (fun a => r (ι a)) (fun a => z (ι a)) w e α β →
      (∀ θ ∈ Icc α β, ∀ a, r o θ < r (ι a) θ) → ReadsOn r z (w.map liftLetter) e' α β
  | w, e', e, α, β, hs, hn, h, ho => by
    have hcases : ∀ x, x = o ∨ ∃ a, x = ι a := fun x => by
      rcases Nat.lt_succ_iff_lt_or_eq.1 (e' x).isLt with hx | hx
      · exact Or.inr ⟨e.symm ⟨_, hx⟩, e'.injective (Fin.ext (by simp [hs]))⟩
      · exact Or.inl (e'.injective (Fin.ext (hx.trans hn.symm)))
    have hidle : ∀ {γ δ : ℝ}, α ≤ γ → δ ≤ β → IdleOn (fun a => r (ι a)) e γ δ →
        IdleOn r e' γ δ := fun {γ δ} hγ hδ hi θ hθ x y hxy => by
      rw [Fin.lt_def] at hxy
      rcases hcases x with rfl | ⟨a, rfl⟩
      · have := (e' y).isLt
        omega
      rcases hcases y with rfl | ⟨b, rfl⟩
      · exact ho θ ⟨hγ.trans hθ.1, hθ.2.trans hδ⟩ a
      · rw [hs, hs] at hxy
        exact hi θ hθ a b hxy
    match w, h with
    | [], h => exact ⟨h.1, hidle le_rfl le_rfl h.2⟩
    | l :: w, ⟨t, s, h1, h2, h3, h4, h5, h6⟩ =>
      have hl : (((liftLetter l).1 : Fin (N + 1 - 1)) : ℕ) = (l.1 : ℕ) := rfl
      have hlN := l.1.isLt
      refine ⟨t, s, h1, h2, h3, hidle le_rfl (h2.trans h3).le h4,
        fun θ hθ => ⟨fun x y hxy hnot => ?_, fun x y hx hy => ?_⟩,
        readsOn_map_liftLetter ι o (e := e.trans (slotSwap l.1)) ?_ ?_ h6
          fun θ hθ => ho θ ⟨(h1.trans h2).le.trans hθ.1, hθ.2⟩⟩
      · rw [Fin.lt_def] at hxy
        rcases hcases x with rfl | ⟨a, rfl⟩
        · have := (e' y).isLt
          omega
        rcases hcases y with rfl | ⟨b, rfl⟩
        · exact ho θ ⟨h1.le.trans hθ.1, hθ.2.trans h3.le⟩ a
        · rw [hs, hs] at hxy
          rw [hs, hs, hl] at hnot
          exact (h5 θ hθ).1 a b hxy hnot
      · rcases hcases x with rfl | ⟨a, rfl⟩
        · rw [hn, hl] at hx
          omega
        rcases hcases y with rfl | ⟨b, rfl⟩
        · rw [hn, hl] at hy
          omega
        · rw [hs, hl] at hx hy
          exact (h5 θ hθ).2 a b hx hy
      · intro a
        rw [slotSwap_trans_val, slotSwap_trans_val, hs, hl]
      · rw [slotSwap_trans_val, hn, hl, if_neg (by omega), if_neg (by omega)]

/-- The radius of the arc of the strand: from `3/2` down to `1`, to `1/2` at the angle `3/2`, and
up again after `5/2`. -/
def arcRadius (θ : ℝ) : ℝ :=
  3 / 2 - 1 / 2 * step (21 / 20) (23 / 20) θ - 1 / 2 * step (13 / 10) (3 / 2) θ +
    step (5 / 2) (14 / 5) θ

/-- The height of the arc of the strand: level `1`, with one turn's worth of climbing between the
angles `3/2` and `5/2` on top of a unit slope. -/
def arcHeight (s θ : ℝ) : ℝ :=
  1 + s * ((θ + 2 * Real.pi * step (8 / 5) (12 / 5) θ) * step (13 / 10) (29 / 20) θ *
    (1 - step (53 / 20) (11 / 4) θ))

/-- The radius of the arc outside the climbing part, and its bounds. -/
theorem arcRadius_spec (θ : ℝ) :
    (θ ≤ 21 / 20 ∨ 14 / 5 ≤ θ → arcRadius θ = 3 / 2) ∧
      (23 / 20 ≤ θ → θ ≤ 13 / 10 → arcRadius θ = 1) ∧
      (3 / 2 ≤ θ → θ ≤ 5 / 2 → arcRadius θ = 1 / 2) ∧
      (θ < 3 / 2 ∨ 5 / 2 < θ → 1 / 2 < arcRadius θ) ∧
      1 / 2 ≤ arcRadius θ ∧ arcRadius θ ≤ 3 / 2 := by
  simp only [arcRadius]
  have a0 := step_nonneg (21 / 20) (23 / 20) θ
  have a1 := step_le_one (21 / 20) (23 / 20) θ
  have b0 := step_nonneg (13 / 10) (3 / 2) θ
  have b1 := step_le_one (13 / 10) (3 / 2) θ
  have c0 := step_nonneg (5 / 2) (14 / 5) θ
  have c1 := step_le_one (5 / 2) (14 / 5) θ
  rcases le_total θ (5 / 2) with h | h
  · rw [step_of_le (by norm_num : (5 / 2 : ℝ) < 14 / 5) h]
    refine ⟨?_, ?_, ?_, ?_, by linarith, by linarith⟩
    · rintro (h' | h')
      · rw [step_of_le (by norm_num) h', step_of_le (by norm_num) (by linarith)]
        norm_num
      · linarith
    · intro h1 h2
      rw [step_of_ge (by norm_num) h1, step_of_le (by norm_num) h2]
      norm_num
    · intro h1 _
      rw [step_of_ge (by norm_num) h1, step_of_ge (by norm_num) (by linarith)]
      norm_num
    · rintro (h' | h')
      · have : step (13 / 10) (3 / 2) θ < 1 := Real.smoothTransition.lt_one_of_lt_one (by
          rw [div_lt_one (by norm_num)]; linarith)
        linarith
      · linarith
  · rw [step_of_ge (by norm_num : (21 / 20 : ℝ) < 23 / 20) (show (23 / 20 : ℝ) ≤ θ by linarith),
      step_of_ge (by norm_num : (13 / 10 : ℝ) < 3 / 2) (show (3 / 2 : ℝ) ≤ θ by linarith)]
    refine ⟨?_, fun _ _ => by linarith, fun _ h2 => ?_, ?_, by linarith, by linarith⟩
    · rintro (h' | h')
      · linarith
      · rw [step_of_ge (by norm_num) h']
        norm_num
    · rw [step_of_le (by norm_num) h2]
      norm_num
    · rintro (h' | h')
      · linarith
      · have : 0 < step (5 / 2) (14 / 5) θ := Real.smoothTransition.pos_of_pos
          (div_pos (by linarith) (by norm_num))
        linarith

/-- The height of the arc on the pieces. -/
theorem arcHeight_spec (s θ : ℝ) :
    (θ ≤ 13 / 10 ∨ 11 / 4 ≤ θ → arcHeight s θ = 1) ∧
      (θ ≤ 8 / 5 → arcHeight s θ = 1 + s * (θ * step (13 / 10) (29 / 20) θ)) ∧
      (12 / 5 ≤ θ → arcHeight s θ =
        1 + s * ((θ + 2 * Real.pi) * (1 - step (53 / 20) (11 / 4) θ))) := by
  simp only [arcHeight]
  refine ⟨?_, fun h => ?_, fun h => ?_⟩
  · rintro (h | h)
    · rw [step_of_le (α := 13 / 10) (by norm_num) h]; ring
    · rw [step_of_ge (α := 53 / 20) (by norm_num) h]; ring
  · rw [step_of_le (α := 8 / 5) (by norm_num) h,
      step_of_le (α := 53 / 20) (by norm_num) (show θ ≤ 53 / 20 by linarith)]
    ring
  · rw [step_of_ge (α := 8 / 5) (by norm_num) h,
      step_of_ge (α := 13 / 10) (by norm_num) (show (29 / 20 : ℝ) ≤ θ by linarith)]
    ring

/-- Smoothness of the arc. -/
theorem contDiff_arc (s : ℝ) : ContDiff ℝ ∞ arcRadius ∧ ContDiff ℝ ∞ (arcHeight s) :=
  ⟨((contDiff_const.sub (contDiff_const.mul (contDiff_step _ _))).sub
      (contDiff_const.mul (contDiff_step _ _))).add (contDiff_step _ _),
    contDiff_const.add (contDiff_const.mul
      (((contDiff_id.add (contDiff_const.mul (contDiff_step _ _))).mul (contDiff_step _ _)).mul
        (contDiff_const.sub (contDiff_step _ _))))⟩

/-- Along the middle of the arc the height goes the way of `s`. -/
theorem arcHeight_deriv_pos {s θ : ℝ} (hs : s = 1 ∨ s = -1) (hθ : θ ∈ Ioo (29 / 20 : ℝ) (53 / 20)) :
    0 < s * deriv (arcHeight s) θ := by
  have heq : arcHeight s =ᶠ[nhds θ] fun x => 1 + s * (x + 2 * Real.pi * step (8 / 5) (12 / 5) x) := by
    filter_upwards [Ioo_mem_nhds hθ.1 hθ.2] with x hx
    simp only [arcHeight]
    rw [step_of_ge (α := 13 / 10) (by norm_num) hx.1.le,
      step_of_le (α := 53 / 20) (by norm_num) hx.2.le]
    ring
  have hd : DifferentiableAt ℝ (step (8 / 5) (12 / 5)) θ :=
    (contDiff_step _ _).differentiable (by simp) θ
  have hda : HasDerivAt (fun x => 1 + s * (x + 2 * Real.pi * step (8 / 5) (12 / 5) x))
      (s * (1 + 2 * Real.pi * deriv (step (8 / 5) (12 / 5)) θ)) θ :=
    (((hasDerivAt_id θ).add (hd.hasDerivAt.const_mul (2 * Real.pi))).const_mul s).const_add 1
  rw [heq.deriv_eq, hda.deriv, ← mul_assoc]
  have hnn : 0 ≤ deriv (step (8 / 5) (12 / 5)) θ := (monotone_step (by norm_num)).deriv_nonneg
  rcases hs with rfl | rfl <;>
    nlinarith [mul_nonneg Real.pi_pos.le hnn]

/-- **The loop with a kink.**  The loop is homotopic, with the points at the angle `0` at rest, to
a loop `r₁`, `z₁` with an arc at the radius `1/2`; there is a loop `r'`, `z'` with a new strand,
into which `k` continues, for which every link of `r₁`, `z₁` gives a kink; it has the new strand
innermost up to the angle `1`, the strand `k` innermost from `3` on, and a crossing of these two
in between; the arc has a level point at the radius `1`. -/
theorem exists_kinkLoop {S : Set (ℝ × ℝ)} {π : Equiv.Perm (Fin n)} {r z : Fin n → ℝ → ℝ}
    (hc : IsConfLoop π r z) (k : Fin n) (b : Bool) (hS : ∀ j, (r j 0, z j 0) ∉ S)
    (hlow : ∀ j θ, 3 / 2 ≤ r j θ)
    (hwin : ∀ θ ∈ Icc (1 : ℝ) 3, r k θ = 3 / 2 ∧ z k θ = 1 ∧ ∀ j, j ≠ k → 2 ≤ r j θ) :
    ∃ (π' : Equiv.Perm (Option (Fin n))) (r₁ z₁ : Fin n → ℝ → ℝ)
      (r' z' : Option (Fin n) → ℝ → ℝ),
      π' (some k) = none ∧ Equiv.removeNone π' = π ∧ RestHomotopic S π r z r₁ z₁ ∧
      IsConfLoop π' r' z' ∧
      (∀ {m : ℕ} (L L' : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) m)
        (f : Fin m → Fin n), (∀ a, ∃! c, π.SameCycle (f c) a) →
        (∀ c t, L c t = cyl (r₁ (f c) (minimalPeriod π (f c) * t),
          z₁ (f c) (minimalPeriod π (f c) * t)) (minimalPeriod π (f c) * t)) →
        (∀ c t, L' c t = cyl (r' (some (f c)) (minimalPeriod π' (some (f c)) * t),
          z' (some (f c)) (minimalPeriod π' (some (f c)) * t))
          (minimalPeriod π' (some (f c)) * t)) →
        KinkRelated (if b then 1 else -1) L L') ∧
      (∀ θ ∈ Ioo (23 / 20 : ℝ) (13 / 10), r₁ k θ = 1 ∧ z₁ k θ = 1) ∧
      (∀ θ ∈ Icc (0 : ℝ) 1, r' none θ = 1 / 2 ∧
        ∀ j, r' (some j) θ = r j θ ∧ z' (some j) θ = z j θ) ∧
      (∀ θ ∈ Icc (3 : ℝ) (2 * Real.pi), r' (some k) θ = 1 / 2 ∧
        r' none θ = r k θ ∧ z' none θ = z k θ ∧
        ∀ j, j ≠ k → r' (some j) θ = r j θ ∧ z' (some j) θ = z j θ) ∧
      ∀ θ ∈ Icc (1 : ℝ) 3,
        (∀ j, j ≠ k → r' (some j) θ = r j θ) ∧ r' (some k) θ ≤ 3 / 2 ∧ r' none θ ≤ 3 / 2 ∧
        (θ ≤ 7 / 5 → r' none θ < r' (some k) θ) ∧ (13 / 5 ≤ θ → r' (some k) θ < r' none θ) ∧
        (θ ∈ Icc (7 / 5 : ℝ) (13 / 5) →
          if b then z' (some k) θ < z' none θ else z' none θ < z' (some k) θ) := by
  classical
  have hπ6 : (6 : ℝ) < 2 * Real.pi := by linarith [Real.pi_gt_three]
  set s : ℝ := if b then 1 else -1 with hsdef
  have hs : s = 1 ∨ s = -1 := by cases b <;> simp [hsdef]
  set π' : Equiv.Perm (Option (Fin n)) :=
    (Equiv.swap none (some k)).trans (Equiv.optionCongr π) with hπ'
  have hπk : π' (some k) = none := by simp [hπ']
  have hπn : π' none = some (π k) := by simp [hπ']
  have hπo : ∀ j, j ≠ k → π' (some j) = some (π j) := fun j hj => by
    simp [hπ', Equiv.swap_apply_of_ne_of_ne, hj]
  have hrem : Equiv.removeNone π' = π := by
    ext j
    congr 1
    refine Option.some_injective _ ?_
    by_cases hj : j = k
    · subst hj; rw [← hπn, Equiv.removeNone_none π' hπk]
    · rw [← hπo j hj, Equiv.removeNone_some π' ⟨π j, hπo j hj⟩]
  obtain ⟨hA, hH⟩ := contDiff_arc s
  -- the cutoffs and the families on one turn
  let M : ℝ → ℝ := step (101 / 100) (26 / 25)
  let M' : ℝ → ℝ := step (74 / 25) (299 / 100)
  have hM : ∀ θ, (θ ≤ 101 / 100 → M θ = 0) ∧ (26 / 25 ≤ θ → M θ = 1) := fun θ =>
    ⟨fun h => step_of_le (by norm_num) h, fun h => step_of_ge (by norm_num) h⟩
  have hM' : ∀ θ, (θ ≤ 74 / 25 → M' θ = 0) ∧ (299 / 100 ≤ θ → M' θ = 1) := fun θ =>
    ⟨fun h => step_of_le (by norm_num) h, fun h => step_of_ge (by norm_num) h⟩
  let ain : ℝ → ℝ := fun θ =>
    3 / 2 - 1 / 2 * step (21 / 20) (23 / 20) θ - 1 / 2 * step (13 / 10) (3 / 2) θ
  let aout : ℝ → ℝ := fun θ => 1 / 2 + step (5 / 2) (14 / 5) θ
  let bin : ℝ → ℝ := fun θ => 1 + s * (θ * step (13 / 10) (29 / 20) θ)
  let bout : ℝ → ℝ := fun θ => 1 + s * ((θ + 2 * Real.pi) * (1 - step (53 / 20) (11 / 4) θ))
  let g₁ : (Fin n → ℝ → ℝ) → (ℝ → ℝ) → Fin n → ℝ → ℝ := fun x a j θ =>
    x j θ + if j = k then (M θ - M' θ) * (a θ - x j θ) else 0
  let g : (Fin n → ℝ → ℝ) → (ℝ → ℝ) → (ℝ → ℝ) → Option (Fin n) → ℝ → ℝ := fun x ai ao o θ =>
    o.elim (x k θ + (1 - M' θ) * (ao θ - x k θ)) fun j =>
      x j θ + if j = k then M θ * (ai θ - x j θ) else 0
  have hg₁s : ∀ x a, (∀ j, ContDiff ℝ ∞ (x j)) → ContDiff ℝ ∞ a → ∀ j,
      ContDiff ℝ ∞ (g₁ x a j) := fun x a hx ha j => by
    refine (hx j).add ?_
    split_ifs
    · exact ((contDiff_step _ _).sub (contDiff_step _ _)).mul (ha.sub (hx j))
    · exact contDiff_const
  have hgs : ∀ x ai ao, (∀ j, ContDiff ℝ ∞ (x j)) → ContDiff ℝ ∞ ai → ContDiff ℝ ∞ ao → ∀ o,
      ContDiff ℝ ∞ (g x ai ao o) := fun x ai ao hx hai hao o => by
    cases o with
    | none => exact (hx k).add ((contDiff_const.sub (contDiff_step _ _)).mul (hao.sub (hx k)))
    | some j =>
      refine (hx j).add ?_
      split_ifs
      · exact (contDiff_step _ _).mul (hai.sub (hx j))
      · exact contDiff_const
  -- the pieces fit at the end of the turn
  have hfit₁ : ∀ x a, (∀ j θ, x j (θ + 2 * Real.pi) = x (π j) θ) → ∀ j θ, -1 < θ → θ < 0 →
      g₁ x a j (θ + 2 * Real.pi) = g₁ x a (π j) θ := fun x a hx j θ h1 h2 => by
    simp only [g₁, hx, (hM θ).1 (by linarith), (hM' θ).1 (by linarith),
      (hM (θ + 2 * Real.pi)).2 (by linarith), (hM' (θ + 2 * Real.pi)).2 (by linarith)]
    simp
  have hfit : ∀ (x : Fin n → ℝ → ℝ) (ai ao : ℝ → ℝ), (∀ j θ, x j (θ + 2 * Real.pi) = x (π j) θ) →
      (∀ θ, -1 < θ → θ < 0 → ai (θ + 2 * Real.pi) = ao θ) → ∀ o θ, -1 < θ → θ < 0 →
      g x ai ao o (θ + 2 * Real.pi) = g x ai ao (π' o) θ := fun x ai ao hx hio o θ h1 h2 => by
    have e1 := (hM θ).1 (by linarith)
    have e2 := (hM' θ).1 (by linarith)
    have e3 := (hM (θ + 2 * Real.pi)).2 (by linarith)
    have e4 := (hM' (θ + 2 * Real.pi)).2 (by linarith)
    cases o with
    | none => simp [g, hπn, hx, e1, e4]
    | some j =>
      by_cases hj : j = k
      · subst hj
        simp only [g, hπk, Option.elim_some, Option.elim_none, if_pos, e2, e3, hio θ h1 h2]
        ring
      · simp [g, hπo j hj, hx, hj, e1]
  have hioR : ∀ θ, -1 < θ → θ < 0 → ain (θ + 2 * Real.pi) = aout θ := fun θ h1 h2 => by
    simp only [ain, aout]
    rw [step_of_ge (α := 21 / 20) (by norm_num) (by linarith),
      step_of_ge (α := 13 / 10) (by norm_num) (by linarith),
      step_of_le (α := 5 / 2) (by norm_num) (by linarith)]
    norm_num
  have hioZ : ∀ θ, -1 < θ → θ < 0 → bin (θ + 2 * Real.pi) = bout θ := fun θ h1 h2 => by
    simp only [bin, bout]
    rw [step_of_ge (α := 13 / 10) (by norm_num) (by linarith),
      step_of_le (α := 53 / 20) (by norm_num) (by linarith)]
    ring
  have hain : ContDiff ℝ ∞ ain := (contDiff_const.sub (contDiff_const.mul (contDiff_step _ _))).sub
    (contDiff_const.mul (contDiff_step _ _))
  have haout : ContDiff ℝ ∞ aout := contDiff_const.add (contDiff_step _ _)
  have hbin : ContDiff ℝ ∞ bin :=
    contDiff_const.add (contDiff_const.mul (contDiff_id.mul (contDiff_step _ _)))
  have hbout : ContDiff ℝ ∞ bout := contDiff_const.add (contDiff_const.mul
    ((contDiff_id.add contDiff_const).mul (contDiff_const.sub (contDiff_step _ _))))
  set r₁ := monodromyExtend π (g₁ r arcRadius) with hr₁
  set z₁ := monodromyExtend π (g₁ z (arcHeight s)) with hz₁
  set r' := monodromyExtend π' (g r ain aout) with hr'
  set z' := monodromyExtend π' (g z bin bout) with hz'
  have hone : (1 : ℝ) ≤ 2 * Real.pi := by linarith
  -- the values on one turn
  have hain_eq : ∀ θ, θ ≤ 5 / 2 → ain θ = arcRadius θ := fun θ h => by
    simp only [ain, arcRadius]
    rw [step_of_le (α := 5 / 2) (by norm_num) h, add_zero]
  have haout_eq : ∀ θ, 3 / 2 ≤ θ → aout θ = arcRadius θ := fun θ h => by
    simp only [aout, arcRadius]
    rw [step_of_ge (α := 21 / 20) (by norm_num) (by linarith),
      step_of_ge (α := 13 / 10) (by norm_num) h]
    ring
  have hainb : ∀ θ, 1 / 2 ≤ ain θ ∧ ain θ ≤ 3 / 2 ∧ (3 / 2 ≤ θ → ain θ = 1 / 2) ∧
      (θ < 3 / 2 → 1 / 2 < ain θ) := fun θ => by
    refine ⟨?_, ?_, fun h => ?_, fun h => ?_⟩
    · simp only [ain]; linarith [step_le_one (21 / 20) (23 / 20) θ, step_le_one (13 / 10) (3 / 2) θ]
    · simp only [ain]; linarith [step_nonneg (21 / 20) (23 / 20) θ, step_nonneg (13 / 10) (3 / 2) θ]
    · simp only [ain]
      rw [step_of_ge (α := 21 / 20) (by norm_num) (by linarith),
        step_of_ge (α := 13 / 10) (by norm_num) h]
      norm_num
    · rw [hain_eq θ (by linarith)]
      exact (arcRadius_spec θ).2.2.2.1 (Or.inl h)
  have haoutb : ∀ θ, 1 / 2 ≤ aout θ ∧ aout θ ≤ 3 / 2 ∧ (θ ≤ 5 / 2 → aout θ = 1 / 2) ∧
      (5 / 2 < θ → 1 / 2 < aout θ) := fun θ => by
    refine ⟨?_, ?_, fun h => ?_, fun h => ?_⟩
    · simp only [aout]; linarith [step_nonneg (5 / 2) (14 / 5) θ]
    · simp only [aout]; linarith [step_le_one (5 / 2) (14 / 5) θ]
    · simp only [aout]
      rw [step_of_le (α := 5 / 2) (by norm_num) h, add_zero]
    · rw [haout_eq θ (by linarith)]
      exact (arcRadius_spec θ).2.2.2.1 (Or.inr h)
  have hin_win : ∀ θ, θ ≤ 3 → 1 ≤ θ → g r ain aout (some k) θ = ain θ ∧
      g₁ r arcRadius k θ = arcRadius θ ∧ g r ain aout none θ = aout θ := fun θ h3 h1 => by
    obtain ⟨hk, -, -⟩ := hwin θ ⟨h1, h3⟩
    refine ⟨?_, ?_, ?_⟩
    · simp only [g, Option.elim_some, if_pos, hk]
      rcases le_or_gt θ (21 / 20) with h | h
      · have : ain θ = 3 / 2 := by
          rw [hain_eq θ (by linarith)]; exact (arcRadius_spec θ).1 (Or.inl h)
        rw [this]; ring
      · rw [(hM θ).2 (by linarith)]; ring
    · simp only [g₁, if_pos, hk]
      by_cases h : θ ≤ 21 / 20 ∨ 14 / 5 ≤ θ
      · rw [(arcRadius_spec θ).1 h]; ring
      · push Not at h
        rw [(hM θ).2 (by linarith [h.1]), (hM' θ).1 (by linarith [h.2])]; ring
    · simp only [g, Option.elim_none, hk]
      rcases le_or_gt (14 / 5) θ with h | h
      · have : aout θ = 3 / 2 := by
          rw [haout_eq θ (by linarith)]; exact (arcRadius_spec θ).1 (Or.inr h)
        rw [this]; ring
      · rw [(hM' θ).1 (by linarith)]; ring
  have hoff₁ : ∀ θ j, θ ≤ 101 / 100 ∨ 299 / 100 ≤ θ → ∀ (x : Fin n → ℝ → ℝ) (a : ℝ → ℝ),
      g₁ x a j θ = x j θ := fun θ j h x a => by
    simp only [g₁]
    rcases h with h | h
    · simp [(hM θ).1 h, (hM' θ).1 (by linarith)]
    · simp [(hM θ).2 (by linarith), (hM' θ).2 h]
  have hother : ∀ θ j, j ≠ k → ∀ (x : Fin n → ℝ → ℝ) (a ai ao : ℝ → ℝ),
      g₁ x a j θ = x j θ ∧ g x ai ao (some j) θ = x j θ :=
    fun θ j hj x a ai ao => by simp [g₁, g, hj]
  have hlow₁ : ∀ θ j, 1 / 2 ≤ g₁ r arcRadius j θ := fun θ j => by
    by_cases hj : j = k
    · subst hj
      by_cases h : 1 ≤ θ ∧ θ ≤ 3
      · rw [(hin_win θ h.2 h.1).2.1]
        exact (arcRadius_spec θ).2.2.2.2.1
      · rw [hoff₁ θ j (by rw [not_and_or, not_le, not_le] at h; rcases h with h | h <;>
          [left; right] <;> linarith)]
        linarith [hlow j θ]
    · rw [(hother θ j hj r arcRadius ain aout).1]
      linarith [hlow j θ]
  -- the arc is a homotopy
  have hval₁ : ∀ θ ∈ Ico 0 (2 * Real.pi), ∀ j, r₁ j θ = g₁ r arcRadius j θ ∧
      z₁ j θ = g₁ z (arcHeight s) j θ := fun θ hθ j =>
    ⟨monodromyExtend_of_mem_Ico _ _ _ hθ, monodromyExtend_of_mem_Ico _ _ _ hθ⟩
  have hpat : ∀ θ a c, a ≠ c → 0 < (r a θ - r c θ) * (r₁ a θ - r₁ c θ) ∨
      0 < (z a θ - z c θ) * (z₁ a θ - z₁ c θ) := by
    intro θ a c hac
    refine forall_of_forall_Ico (π := π) (P := fun a c θ =>
      0 < (r a θ - r c θ) * (r₁ a θ - r₁ c θ) ∨ 0 < (z a θ - z c θ) * (z₁ a θ - z₁ c θ))
      (fun a c θ => by simp only [hr₁, hz₁, monodromyExtend_add_two_pi, hc.shift_r, hc.shift_z])
      (fun θ hθ a c hac => ?_) θ a c hac
    simp only [(hval₁ θ hθ _).1, (hval₁ θ hθ _).2]
    by_cases hm : (a = k ∨ c = k) ∧ 1 ≤ θ ∧ θ ≤ 3
    · obtain ⟨hk, -, hj⟩ := hwin θ hm.2
      have hb := (arcRadius_spec θ).2.2.2.2.2
      rcases hm.1 with rfl | rfl
      · rw [(hin_win θ hm.2.2 hm.2.1).2.1, (hother θ c (Ne.symm hac) r arcRadius ain aout).1, hk]
        exact Or.inl (mul_pos_of_neg_of_neg (by linarith [hj c (Ne.symm hac)])
          (by linarith [hj c (Ne.symm hac)]))
      · rw [(hin_win θ hm.2.2 hm.2.1).2.1, (hother θ a hac r arcRadius ain aout).1, hk]
        exact Or.inl (mul_pos (by linarith [hj a hac]) (by linarith [hj a hac]))
    · have e : ∀ j, (j = a ∨ j = c) → ∀ (x : Fin n → ℝ → ℝ) (u : ℝ → ℝ), g₁ x u j θ = x j θ := by
        intro j hj x u
        by_cases hjk : j = k
        · refine hoff₁ θ j ?_ x u
          rw [not_and, not_and_or, not_le, not_le] at hm
          rcases hm (by rcases hj with rfl | rfl <;> simp [hjk]) with h | h
          · exact Or.inl (by linarith)
          · exact Or.inr (by linarith)
        · exact (hother θ j hjk x u u u).1
      rw [e a (Or.inl rfl), e c (Or.inr rfl), e a (Or.inl rfl), e c (Or.inr rfl)]
      rcases hc.ne_or_ne θ hac with h | h
      · exact Or.inl (mul_self_pos.2 (sub_ne_zero.2 h))
      · exact Or.inr (mul_self_pos.2 (sub_ne_zero.2 h))
  have hc₁ : IsConfLoop π r₁ z₁ :=
    IsConfLoop.of_pattern hc
      (contDiff_monodromyExtend_of_compat (hg₁s r _ hc.contDiff_r hA) one_pos hone
        (hfit₁ r _ hc.shift_r))
      (contDiff_monodromyExtend_of_compat (hg₁s z _ hc.contDiff_z hH) one_pos hone
        (hfit₁ z _ hc.shift_z))
      (fun j θ => forall_of_forall_Ico_single (π := π) (P := fun j θ => 0 < r₁ j θ)
        (fun j θ => by simp only [hr₁, monodromyExtend_add_two_pi])
        (fun θ hθ j => by rw [(hval₁ θ hθ j).1]; linarith [hlow₁ θ j]) θ j)
      (monodromyExtend_add_two_pi π _) (monodromyExtend_add_two_pi π _) hpat
  have hhom : RestHomotopic S π r z r₁ z₁ := RestHomotopic.of_pattern hc hc₁ hpat fun j v _ => by
    rw [(hval₁ 0 ⟨le_rfl, by linarith⟩ j).1, (hval₁ 0 ⟨le_rfl, by linarith⟩ j).2,
      hoff₁ 0 j (Or.inl (by norm_num)), hoff₁ 0 j (Or.inl (by norm_num))]
    convert hS j using 3 <;> ring
  -- the loop with the new strand
  have hval : ∀ θ ∈ Ico 0 (2 * Real.pi), ∀ o, r' o θ = g r ain aout o θ ∧
      z' o θ = g z bin bout o θ := fun θ hθ o =>
    ⟨monodromyExtend_of_mem_Ico _ _ _ hθ, monodromyExtend_of_mem_Ico _ _ _ hθ⟩
  have hkb : ∀ θ, (θ ≤ 101 / 100 → g r ain aout (some k) θ = r k θ ∧
        g z bin bout (some k) θ = z k θ) ∧
      (26 / 25 ≤ θ → g r ain aout (some k) θ = ain θ ∧ g z bin bout (some k) θ = bin θ) ∧
      (θ ≤ 74 / 25 → g r ain aout none θ = aout θ ∧ g z bin bout none θ = bout θ) ∧
      (299 / 100 ≤ θ → g r ain aout none θ = r k θ ∧ g z bin bout none θ = z k θ) := fun θ =>
    ⟨fun h => by simp [g, (hM θ).1 h],
      fun h => by simp [g, (hM θ).2 h],
      fun h => by simp [g, (hM' θ).1 h],
      fun h => by simp [g, (hM' θ).2 h]⟩
  have hzdiff : ∀ θ, 0 ≤ θ → θ ≤ 53 / 20 → 0 < s * (bout θ - bin θ) := fun θ h0 h => by
    simp only [bin, bout]
    rw [step_of_le (α := 53 / 20) (by norm_num) h]
    have := mul_le_of_le_one_right h0 (step_le_one (13 / 10) (29 / 20) θ)
    rcases hs with e | e <;> rw [e] <;> linarith
  have hposg : ∀ o, ∀ θ ∈ Ico 0 (2 * Real.pi), 1 / 2 ≤ g r ain aout o θ := fun o θ hθ => by
    match o with
    | none =>
      rcases le_or_gt θ 3 with h | h
      · rcases le_or_gt 1 θ with h' | h'
        · rw [(hin_win θ h h').2.2]; exact (haoutb θ).1
        · rw [((hkb θ).2.2.1 (by linarith)).1]; exact (haoutb θ).1
      · rw [((hkb θ).2.2.2 (by linarith)).1]; linarith [hlow k θ]
    | some j =>
      by_cases hj : j = k
      · subst hj
        rcases le_or_gt θ 3 with h | h
        · rcases le_or_gt 1 θ with h' | h'
          · rw [(hin_win θ h h').1]; exact (hainb θ).1
          · rw [((hkb θ).1 (by linarith)).1]; linarith [hlow j θ]
        · rw [((hkb θ).2.1 (by linarith)).1]; exact (hainb θ).1
      · rw [(hother θ j hj r arcRadius ain aout).2]; linarith [hlow j θ]
  have hinjg : ∀ θ ∈ Ico 0 (2 * Real.pi), ∀ o o', g r ain aout o θ = g r ain aout o' θ →
      g z bin bout o θ = g z bin bout o' θ → o = o' := by
    intro θ hθ
    have key : ∀ j, j ≠ k → g r ain aout (some j) θ = g r ain aout none θ →
        g z bin bout (some j) θ = g z bin bout none θ → False := fun j hj e1 e2 => by
      rw [(hother θ j hj r arcRadius ain aout).2] at e1
      rcases le_or_gt θ (5 / 2) with h | h
      · rw [((hkb θ).2.2.1 (by linarith)).1, (haoutb θ).2.2.1 h] at e1
        linarith [hlow j θ]
      · rcases le_or_gt θ 3 with h' | h'
        · rw [(hin_win θ h' (by linarith)).2.2] at e1
          linarith [(hwin θ ⟨by linarith, h'⟩).2.2 j hj, (haoutb θ).2.1]
        · rw [((hkb θ).2.2.2 (by linarith)).1] at e1
          rw [(hother θ j hj z (arcHeight s) bin bout).2, ((hkb θ).2.2.2 (by linarith)).2] at e2
          exact hj (hc.inj θ j k e1 e2)
    have key' : ∀ j, j ≠ k → g r ain aout (some j) θ = g r ain aout (some k) θ →
        g z bin bout (some j) θ = g z bin bout (some k) θ → False := fun j hj e1 e2 => by
      rw [(hother θ j hj r arcRadius ain aout).2] at e1
      rcases le_or_gt θ (101 / 100) with h | h
      · rw [((hkb θ).1 h).1] at e1
        rw [(hother θ j hj z (arcHeight s) bin bout).2, ((hkb θ).1 h).2] at e2
        exact hj (hc.inj θ j k e1 e2)
      · rcases le_or_gt θ 3 with h' | h'
        · rw [(hin_win θ h' (by linarith)).1] at e1
          linarith [(hwin θ ⟨by linarith, h'⟩).2.2 j hj, (hainb θ).2.1]
        · rw [((hkb θ).2.1 (by linarith)).1, (hainb θ).2.2.1 (by linarith)] at e1
          linarith [hlow j θ]
    have key'' : g r ain aout (some k) θ = g r ain aout none θ →
        g z bin bout (some k) θ = g z bin bout none θ → False := fun e1 e2 => by
      rcases le_or_gt θ (26 / 25) with h | h
      · rw [((hkb θ).2.2.1 (by linarith)).1, (haoutb θ).2.2.1 (by linarith)] at e1
        rcases le_or_gt θ 1 with h' | h'
        · rw [((hkb θ).1 (by linarith)).1] at e1
          linarith [hlow k θ]
        · rw [(hin_win θ (by linarith) h'.le).1] at e1
          linarith [(hainb θ).2.2.2 (by linarith)]
      · rw [((hkb θ).2.1 h.le).1] at e1
        rcases le_or_gt θ (5 / 2) with h' | h'
        · rw [((hkb θ).2.2.1 (by linarith)).1, (haoutb θ).2.2.1 h'] at e1
          rcases lt_or_ge θ (3 / 2) with h'' | h''
          · linarith [(hainb θ).2.2.2 h'']
          · rw [((hkb θ).2.2.1 (by linarith)).2, ((hkb θ).2.1 h.le).2] at e2
            have h''' := hzdiff θ hθ.1 (by linarith)
            rw [e2, sub_self, mul_zero] at h'''
            exact lt_irrefl 0 h'''
        · rw [(hainb θ).2.2.1 (by linarith)] at e1
          rcases le_or_gt θ 3 with h'' | h''
          · rw [(hin_win θ h'' (by linarith)).2.2] at e1
            linarith [(haoutb θ).2.2.2 h']
          · rw [((hkb θ).2.2.2 (by linarith)).1] at e1
            linarith [hlow k θ]
    rintro (_ | i) (_ | j) e1 e2
    · rfl
    · by_cases hj : j = k
      · subst hj; exact (key'' e1.symm e2.symm).elim
      · exact (key j hj e1.symm e2.symm).elim
    · by_cases hi : i = k
      · subst hi; exact (key'' e1 e2).elim
      · exact (key i hi e1 e2).elim
    · by_cases hi : i = k <;> by_cases hj : j = k
      · rw [hi, hj]
      · subst hi; exact (key' j hj e1.symm e2.symm).elim
      · subst hj; exact (key' i hi e1 e2).elim
      · rw [(hother θ i hi r arcRadius ain aout).2, (hother θ j hj r arcRadius ain aout).2] at e1
        rw [(hother θ i hi z (arcHeight s) bin bout).2,
          (hother θ j hj z (arcHeight s) bin bout).2] at e2
        rw [hc.inj θ i j e1 e2]
  have hfr := hfit r ain aout hc.shift_r hioR
  have hfz := hfit z bin bout hc.shift_z hioZ
  have hc' : IsConfLoop π' r' z' :=
    isConfLoop_monodromyExtend (hgs r _ _ hc.contDiff_r hain haout)
      (hgs z _ _ hc.contDiff_z hbin hbout) one_pos hone hfr hfz
      (fun o θ hθ => by linarith [hposg o θ hθ]) hinjg
  have hat0 : r' none 0 = 1 / 2 := by
    rw [(hval 0 ⟨le_rfl, by linarith⟩ none).1, ((hkb 0).2.2.1 (by norm_num)).1]
    exact (haoutb 0).2.2.1 (by norm_num)
  refine ⟨π', r₁, z₁, r', z', hπk, hrem, hhom, hc', ?_, ?_, ?_, ?_, ?_⟩
  · intro m L L' f hf hL hL'
    refine kinkRelated_of_isConfLoop_kink hc' (r := r₁) (z := z₁) (hrem ▸ hc₁) hπk
      (θE := 3 / 2) (θX := 5 / 2) (ρ := 1 / 2) (ε := s) (by norm_num) (by norm_num) (by linarith)
      (fun a ha θ hθ => ?_) (fun θ hθ => ?_) (fun θ hθ => ?_) (fun θ hθ => ?_) (fun θ hθ => ?_)
      (fun θ hθ => ?_) (fun a ha θ hθ => ?_) (fun θ hθ hn => ?_) L L' f (hrem ▸ hf)
      (by rw [hrem]; exact hL) hL'
    · simp [(hval θ hθ _).1, (hval θ hθ _).2, (hval₁ θ hθ _).1, (hval₁ θ hθ _).2, g, g₁, ha]
    · have hI : θ ∈ Ico 0 (2 * Real.pi) := ⟨hθ.1, by linarith [hθ.2]⟩
      rw [(hval θ hI _).1, (hval θ hI _).2, (hval₁ θ hI _).1, (hval₁ θ hI _).2]
      simp only [g, g₁, Option.elim_some, if_pos, (hM' θ).1 (by linarith [hθ.2]), sub_zero]
      rw [hain_eq θ (by linarith [hθ.2]), (arcHeight_spec s θ).2.1 (by linarith [hθ.2])]
      exact ⟨rfl, rfl⟩
    · have hI : θ ∈ Ico 0 (2 * Real.pi) := ⟨by linarith [hθ.1], hθ.2⟩
      rw [(hval θ hI _).1, (hval θ hI _).2, (hval₁ θ hI _).1, (hval₁ θ hI _).2]
      simp only [g, g₁, Option.elim_none, if_pos, (hM θ).2 (by linarith [hθ.1])]
      rw [haout_eq θ (by linarith [hθ.1]), (arcHeight_spec s θ).2.2 (by linarith [hθ.1])]
      exact ⟨rfl, rfl⟩
    · rcases eq_or_lt_of_le hθ.2 with rfl | hlt
      · have e : z' (some k) =ᶠ[nhds (2 * Real.pi)] fun x => 1 + s * (x + 0) := by
          filter_upwards [Ioo_mem_nhds (show 2 * Real.pi - 1 < 2 * Real.pi by linarith)
            (show 2 * Real.pi < 2 * Real.pi + 1 by linarith)] with x hx
          rw [hz', monodromyExtend_eq_of_compat hone hfz (some k) 1
            (by push_cast; linarith [hx.1]) (by push_cast; linarith [hx.2]), zpow_one, hπk,
            ((hkb _).2.2.1 (by push_cast; linarith [hx.2])).2]
          simp only [bout]
          rw [step_of_le (α := 53 / 20) (by norm_num) (by push_cast; linarith [hx.2])]
          push_cast
          ring
        refine ⟨?_, ?_⟩
        · have h := hc'.shift_r (some k) 0
          rw [zero_add, hπk, hat0] at h
          exact h.le
        · rw [e.deriv_eq]
          simp only [add_zero]
          rw [((hasDerivAt_id' (2 * Real.pi)).const_mul s).const_add 1 |>.deriv]
          rcases hs with e | e <;> rw [e] <;> norm_num
      · refine ⟨?_, ?_⟩
        · rw [(hval θ ⟨by linarith [hθ.1], hlt⟩ _).1, ((hkb θ).2.1 (by linarith [hθ.1])).1,
            (hainb θ).2.2.1 hθ.1]
        · have e : z' (some k) =ᶠ[nhds θ] fun x => 1 + s * x := by
            filter_upwards [Ioo_mem_nhds (show (29 / 20 : ℝ) < θ by linarith [hθ.1]) hlt]
              with x hx
            rw [(hval x ⟨by linarith [hx.1], hx.2⟩ _).2, ((hkb x).2.1 (by linarith [hx.1])).2]
            simp only [bin]
            rw [step_of_ge (α := 13 / 10) (by norm_num) hx.1.le, mul_one]
          rw [e.deriv_eq, ((hasDerivAt_id' θ).const_mul s).const_add 1 |>.deriv]
          rcases hs with e | e <;> rw [e] <;> norm_num
    · refine ⟨?_, ?_⟩
      · rw [(hval θ ⟨hθ.1, by linarith [hθ.2]⟩ _).1, ((hkb θ).2.2.1 (by linarith [hθ.2])).1,
          (haoutb θ).2.2.1 hθ.2]
      · have e : z' none =ᶠ[nhds θ] fun x => 1 + s * (x + 2 * Real.pi) := by
          filter_upwards [Ioo_mem_nhds (show (-1 : ℝ) < θ by linarith [hθ.1])
            (show θ < 53 / 20 by linarith [hθ.2])] with x hx
          rw [hz', monodromyExtend_eq_of_compat hone hfz none 0 (by push_cast; linarith [hx.1])
            (by push_cast; linarith [hx.2]), zpow_zero, Equiv.Perm.one_apply, Int.cast_zero,
            zero_mul, sub_zero, ((hkb x).2.2.1 (by linarith [hx.2])).2]
          simp only [bout]
          rw [step_of_le (α := 53 / 20) (by norm_num) hx.2.le, sub_zero, mul_one]
        rw [e.deriv_eq, (((hasDerivAt_id' θ).add_const (2 * Real.pi)).const_mul s).const_add 1
          |>.deriv]
        rcases hs with e | e <;> rw [e] <;> norm_num
    · have hI : θ ∈ Ico 0 (2 * Real.pi) := ⟨by linarith [hθ.1], by linarith [hθ.2]⟩
      refine ⟨?_, ?_⟩
      · rw [(hval₁ θ hI k).1, (hin_win θ (by linarith [hθ.2]) (by linarith [hθ.1])).2.1,
          (arcRadius_spec θ).2.2.1 hθ.1 hθ.2]
      · have e : z₁ k =ᶠ[nhds θ] arcHeight s := by
          filter_upwards [Ioo_mem_nhds (show (26 / 25 : ℝ) < θ by linarith [hθ.1])
            (show θ < 74 / 25 by linarith [hθ.2])] with x hx
          rw [(hval₁ x ⟨by linarith [hx.1], by linarith [hx.2]⟩ k).2]
          simp [g₁, (hM x).2 hx.1.le, (hM' x).1 hx.2.le]
        rw [e.deriv_eq]
        exact arcHeight_deriv_pos hs ⟨by linarith [hθ.1], by linarith [hθ.2]⟩
    · rw [(hval₁ θ hθ a).1, (hother θ a ha r arcRadius ain aout).1]
      linarith [hlow a θ]
    · rw [(hval₁ θ hθ k).1]
      by_cases h : 1 ≤ θ ∧ θ ≤ 3
      · rw [(hin_win θ h.2 h.1).2.1]
        refine (arcRadius_spec θ).2.2.2.1 ?_
        rw [mem_Icc, not_and_or, not_le, not_le] at hn
        exact hn
      · rw [hoff₁ θ k (by rw [not_and_or, not_le, not_le] at h; rcases h with h | h <;>
          [left; right] <;> linarith)]
        linarith [hlow k θ]
  · intro θ hθ
    have hI : θ ∈ Ico 0 (2 * Real.pi) := ⟨by linarith [hθ.1], by linarith [hθ.2]⟩
    rw [(hval₁ θ hI k).1, (hval₁ θ hI k).2]
    simp [g₁, (hM θ).2 (by linarith [hθ.1]), (hM' θ).1 (by linarith [hθ.2]),
      (arcRadius_spec θ).2.1 hθ.1.le hθ.2.le, (arcHeight_spec s θ).1 (Or.inl hθ.2.le)]
  · intro θ hθ
    have hI : θ ∈ Ico 0 (2 * Real.pi) := ⟨hθ.1, by linarith [hθ.2]⟩
    refine ⟨by rw [(hval θ hI none).1, ((hkb θ).2.2.1 (by linarith [hθ.2])).1,
      (haoutb θ).2.2.1 (by linarith [hθ.2])], fun j => ?_⟩
    rw [(hval θ hI _).1, (hval θ hI _).2]
    simp [g, (hM θ).1 (show θ ≤ 101 / 100 by linarith [hθ.2])]
  · intro θ hθ
    rcases eq_or_lt_of_le hθ.2 with rfl | hlt
    · have h0 : (0 : ℝ) ∈ Ico 0 (2 * Real.pi) := ⟨le_rfl, by linarith⟩
      have hr := fun o => hc'.shift_r o 0
      have hz := fun o => hc'.shift_z o 0
      simp only [zero_add] at hr hz
      have e : ∀ j, r j (2 * Real.pi) = r' (some (π j)) 0 ∧
          z j (2 * Real.pi) = z' (some (π j)) 0 := fun j => by
        rw [(hval 0 h0 _).1, (hval 0 h0 _).2]
        have h1 := hc.shift_r j 0
        have h2 := hc.shift_z j 0
        rw [zero_add] at h1 h2
        rw [h1, h2]
        simp [g, (hM 0).1 (by norm_num)]
      refine ⟨by rw [hr, hπk]; exact hat0, by rw [hr, hπn, (e k).1], by rw [hz, hπn, (e k).2],
        fun j hj => by rw [hr, hz, hπo j hj, (e j).1, (e j).2]; exact ⟨rfl, rfl⟩⟩
    · have hI : θ ∈ Ico 0 (2 * Real.pi) := ⟨by linarith [hθ.1], hlt⟩
      refine ⟨by rw [(hval θ hI _).1, ((hkb θ).2.1 (by linarith [hθ.1])).1,
        (hainb θ).2.2.1 (by linarith [hθ.1])], by rw [(hval θ hI _).1,
        ((hkb θ).2.2.2 (by linarith [hθ.1])).1], by rw [(hval θ hI _).2,
        ((hkb θ).2.2.2 (by linarith [hθ.1])).2], fun j hj => ?_⟩
      rw [(hval θ hI _).1, (hval θ hI _).2, (hother θ j hj r arcRadius ain aout).2,
        (hother θ j hj z (arcHeight s) bin bout).2]
      exact ⟨rfl, rfl⟩
  · intro θ hθ
    have hI : θ ∈ Ico 0 (2 * Real.pi) := ⟨by linarith [hθ.1], by linarith [hθ.2]⟩
    obtain ⟨e1, -, e3⟩ := hin_win θ hθ.2 hθ.1
    rw [(hval θ hI (some k)).1, (hval θ hI none).1, e1, e3]
    refine ⟨fun j hj => by rw [(hval θ hI _).1, (hother θ j hj r arcRadius ain aout).2],
      (hainb θ).2.1, (haoutb θ).2.1,
      fun h => by rw [(haoutb θ).2.2.1 (by linarith)]; exact (hainb θ).2.2.2 (by linarith),
      fun h => by rw [(hainb θ).2.2.1 (by linarith)]; exact (haoutb θ).2.2.2 (by linarith),
      fun h => ?_⟩
    rw [(hval θ hI (some k)).2, (hval θ hI none).2, ((hkb θ).2.1 (by linarith [h.1])).2,
      ((hkb θ).2.2.1 (by linarith [h.2])).2]
    have h' := hzdiff θ (by linarith [h.1]) (by linarith [h.2])
    cases b <;> simp [hsdef] at h' ⊢ <;> linarith

end FieldTheoryResults.Orbifold

end
