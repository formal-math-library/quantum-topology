/-
Along a climbing choice of upper strands the potentials stay normalised at the downward strands.
-/
import Canon.Lemmas.BorderedKnot.StateSum.Transfer
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Data.Fin.SuccPred
import Mathlib.Tactic.Abel

/-!
# Kauffman's state weights along a climbing choice

Number the downward strands of a horizontal line from right to left.  A matrix of potentials is
normalised if its rows have colour one at their own downward strand and zero at the other ones,
their colours add up to one on every strand, and an upward strand has colour only in the rows of
downward strands that a walk passes no earlier.  If the walk passes at every crossing the lower
strand first, the state weights stay a power of `u` times the minors of normalised potentials.

## Main results

* `BorderedKnot.StateSum.Climbed.retime`: the walk may be followed along the strands.
* `BorderedKnot.StateSum.Climbed.crossing`: a climbed crossing.
-/

namespace BorderedKnot.StateSum

open Finset

variable {R : Type*} [CommRing R] {u : Rˣ}

/-- The colour of a linear combination of potentials. -/
theorem colour_add_smul (L : Line) (v w : ℕ → R) (c : R) (p : ℕ) :
    colour u L (fun j => v j + c * w j) p = colour u L v p + c * colour u L w p := by
  unfold colour
  split_ifs <;> ring

/-- The colour of a multiple of potentials. -/
theorem colour_smul (L : Line) (v : ℕ → R) (c : R) (p : ℕ) :
    colour u L (fun j => c * v j) p = c * colour u L v p := by
  unfold colour
  split_ifs <;> ring

/-- Potentials normalised at the downward strands of a line, numbered from right to left. -/
structure Rows (u : Rˣ) (L : Line) {k : ℕ} (pos : Fin k → ℕ) (U : Fin k → ℕ → R) : Prop where
  anti : StrictAnti pos
  lt : ∀ b, pos b < L.m
  down : ∀ b, L.up (pos b) = false
  exists_pos : ∀ p, p < L.m → L.up p = false → ∃ b, pos b = p
  zero_left : ∀ a, U a 0 = 0
  zero_right : ∀ a, U a L.m = 0
  normal : ∀ a b, colour u L (U a) (pos b) = if a = b then 1 else 0
  total : ∀ p, p < L.m → ∑ a, colour u L (U a) p = 1
  tri : ∀ a p, p < L.m → L.up p = true → colour u L (U a) p ≠ 0 → L.time p ≤ L.time (pos a)

/-- The state weights are a power of `u` times the minors of normalised potentials. -/
def Climbed (u : Rˣ) (L : Line) (G : Finset ℕ → R) : Prop :=
  ∃ (k : ℕ) (pos : Fin k → ℕ) (U : Fin k → ℕ → R) (K : ℤ),
    Rows u L pos U ∧ Rep L.m ((u ^ K : Rˣ) : R) U G

/-- The colours do not see the times. -/
theorem colour_congr {L L' : Line} (hm : L'.m = L.m) (hup : ∀ q, q < L.m → L'.up q = L.up q)
    (v : ℕ → R) {p : ℕ} (hp : p < L.m) : colour u L' v p = colour u L v p := by
  have hg : gauge u L' (p + 1) = gauge u L (p + 1) := by
    rw [gauge, gauge, hm]
    exact Finset.prod_congr rfl fun q hq => by rw [hup q (mem_Ico.1 hq).2]
  rw [colour, colour, hup p hp, hg]

/-- Upward strands may get earlier times and downward strands later ones. -/
theorem Climbed.retime {L L' : Line} {G : Finset ℕ → R} (h : Climbed u L G) (hm : L'.m = L.m)
    (hup : ∀ q, q < L.m → L'.up q = L.up q)
    (h₁ : ∀ q, q < L.m → L.up q = true → L'.time q ≤ L.time q)
    (h₂ : ∀ q, q < L.m → L.up q = false → L.time q ≤ L'.time q) : Climbed u L' G := by
  obtain ⟨k, pos, U, K, hR, hG⟩ := h
  refine ⟨k, pos, U, K, ?_, hm ▸ hG⟩
  constructor
  · exact hR.anti
  · exact hm ▸ hR.lt
  · exact fun b => (hup _ (hR.lt b)).trans (hR.down b)
  · exact fun p hp hq => hR.exists_pos p (hm ▸ hp) (by rw [← hup p (hm ▸ hp)]; exact hq)
  · exact hR.zero_left
  · exact hm ▸ hR.zero_right
  · exact fun a b => (colour_congr hm hup _ (hR.lt b)).trans (hR.normal a b)
  · intro p hp
    rw [hm] at hp
    simp only [colour_congr hm hup _ hp]
    exact hR.total p hp
  · intro a p hp hu hne
    rw [hm] at hp
    rw [hup p hp] at hu
    rw [colour_congr hm hup _ hp] at hne
    exact ((h₁ p hp hu).trans (hR.tri a p hp hu hne)).trans (h₂ _ (hR.lt a) (hR.down a))

/-- Row `A` is divided by `q A` and used to clear the column `q` in the other rows. -/
def fixRow {k : ℕ} (U : Fin k → ℕ → R) (q : Fin k → R) (A : Fin k) (c : Rˣ) (a : Fin k)
    (j : ℕ) : R :=
  if a = A then ((c⁻¹ : Rˣ) : R) * U A j else U a j + -(q a * ((c⁻¹ : Rˣ) : R)) * U A j

/-- The minors of `U` from those of `fixRow`. -/
theorem minor_fixRow {k : ℕ} (U : Fin k → ℕ → R) (q : Fin k → R) (A : Fin k) (c : Rˣ)
    (f : Fin k → ℕ) : minor U f = c * minor (fixRow U q A c) f := by
  set M : Matrix (Fin k) (Fin k) R :=
    (Matrix.of fun a s => U a (f s)).updateRow A (((c⁻¹ : Rˣ) : R) • fun s => U A (f s)) with hM
  have h₁ : minor (fixRow U q A c) f = M.det := by
    rw [minor]
    refine Matrix.det_eq_of_forall_row_eq_smul_add_const
      (fun a => if a = A then 0 else -q a) A (by simp) fun a s => ?_
    by_cases ha : a = A <;> simp [fixRow, hM, ha, mul_assoc]
  rw [h₁, hM, Matrix.det_updateRow_smul,
    show (fun s => U A (f s)) = (Matrix.of fun a s => U a (f s)) A from rfl,
    Matrix.updateRow_eq_self, ← mul_assoc, Units.mul_inv, one_mul]
  rfl

/-- Where a strand of a crossing over the interval `p + 1` goes. -/
theorem CrossRel.swap_lt {L L' : Line} {p : ℕ} (h : CrossRel L L' p) {q : ℕ} (hq : q < L.m) :
    Equiv.swap p (p + 1) q < L'.m := by
  have := h.lt
  rw [h.m_eq, Equiv.swap_apply_def]
  split_ifs <;> omega

/-- The directions of the strands are carried across a crossing. -/
theorem CrossRel.up_swap {L L' : Line} {p : ℕ} (h : CrossRel L L' p) (q : ℕ) :
    L'.up (Equiv.swap p (p + 1) q) = L.up q := by
  rcases eq_or_ne q p with rfl | h₁
  · rw [Equiv.swap_apply_left, h.up_right]
  rcases eq_or_ne q (p + 1) with rfl | h₂
  · rw [Equiv.swap_apply_right, h.up_left]
  · rw [Equiv.swap_apply_of_ne_of_ne h₁ h₂, h.up_other q h₁ h₂]

/-- The weights and the mixing factor at a crossing are powers of `u`, up to the sign of two
downward strands. -/
theorem exists_zpow_wS (u : Rˣ) (a b cp : Bool) :
    (∃ z : ℤ, wS u a b cp = if !a && !b then -u ^ z else u ^ z) ∧
      ∃ z : ℤ, underFactor u a b cp = u ^ z := by
  obtain ⟨z, hz⟩ : ∃ z : ℤ, signUnit u a b cp = u ^ z := by
    unfold signUnit
    split_ifs
    · exact ⟨1, (zpow_one u).symm⟩
    · exact ⟨-1, (zpow_neg_one u).symm⟩
  refine ⟨?_, ?_⟩
  · cases a <;> cases b <;> simp [wS, quadrant, hz]
    exacts [⟨-z, (zpow_neg u z).symm⟩, ⟨0, (zpow_zero u).symm⟩, ⟨0, (zpow_zero u).symm⟩]
  · have h2 : (u ^ z) ^ 2 = u ^ (2 * z) := by rw [sq, ← zpow_add, two_mul]
    unfold underFactor
    rw [hz, h2, ← zpow_neg]
    split_ifs <;> exact ⟨_, rfl⟩

/-- Normalised potentials that are carried, but not yet numbered, below a crossing. -/
theorem Climbed.of_injective {L : Line} {G : Finset ℕ → R} {k : ℕ} {pos : Fin k → ℕ}
    {U : Fin k → ℕ → R} {K : ℤ} (σ : Equiv.Perm (Fin k)) (hanti : StrictAnti (pos ∘ σ))
    (lt : ∀ b, pos b < L.m) (down : ∀ b, L.up (pos b) = false)
    (exists_pos : ∀ p, p < L.m → L.up p = false → ∃ b, pos b = p)
    (zero_left : ∀ a, U a 0 = 0) (zero_right : ∀ a, U a L.m = 0)
    (normal : ∀ a b, colour u L (U a) (pos b) = if a = b then 1 else 0)
    (total : ∀ p, p < L.m → ∑ a, colour u L (U a) p = 1)
    (tri : ∀ a p, p < L.m → L.up p = true → colour u L (U a) p ≠ 0 → L.time p ≤ L.time (pos a))
    (hG : Rep L.m (((Equiv.Perm.sign σ : ℤ) : R) * ((u ^ K : Rˣ) : R)) U G) : Climbed u L G := by
  refine ⟨k, pos ∘ σ, U ∘ σ, K, ?_, fun x hx => ?_⟩
  · exact ⟨hanti, fun b => lt _, fun b => down _,
      fun p hp hq => (exists_pos p hp hq).imp' σ.symm fun b hb => by simpa using hb,
      fun a => zero_left _, fun a => zero_right _,
      fun a b => by simpa [σ.injective.eq_iff] using normal (σ a) (σ b),
      fun p hp => (Equiv.sum_comp σ fun a => colour u L (U a) p).trans (total p hp),
      fun a => tri _⟩
  · rw [hG x hx]
    split_ifs with hc
    · have : minor (U ∘ σ) (x.orderEmbOfFin hc) =
          ((Equiv.Perm.sign σ : ℤ) : R) * minor U (x.orderEmbOfFin hc) :=
        Matrix.det_permute σ (Matrix.of fun a s => U a (x.orderEmbOfFin hc s))
      rw [this]
      ring
    · rfl

/-- **A climbed crossing**: the strands keep their times, and the lower one comes first. -/
theorem Climbed.crossing {L L' : Line} {p : ℕ} {G : Finset ℕ → R} (hcl : Climbed u L G)
    (h : CrossRel L L' p) (cp : Bool)
    (htime : ∀ q, q < L.m → L'.time (Equiv.swap p (p + 1) q) = L.time q)
    (hclimb : L.time (if cp then p else p + 1) < L.time (if cp then p + 1 else p)) :
    Climbed u L' (crossingOp u (p + 1) (L.up p) (L.up (p + 1)) cp G) := by
  obtain ⟨k, pos, U, K, hR, hG⟩ := hcl
  set a₀ := L.up p with ha₀
  set b₀ := L.up (p + 1) with hb₀
  set lo := if cp then p else p + 1 with hlo
  set hi := if cp then p + 1 else p with hhi
  set e := Equiv.swap p (p + 1) with he
  set s := underFactor u a₀ b₀ cp with hs
  set U₁ : Fin k → ℕ → R := fun a => crossingCol u (p + 1) a₀ b₀ cp (U a) with hU₁
  have hpm := h.lt
  have hlom : lo < L.m := by rw [hlo]; split_ifs <;> omega
  have him : hi < L.m := by rw [hhi]; split_ifs <;> omega
  have hne : lo ≠ hi := fun e => by rw [e] at hclimb; exact lt_irrefl _ hclimb
  -- the colours below
  have hkeep : ∀ a q, q ≠ lo → colour u L' (U₁ a) (e q) = colour u L (U a) q := by
    intro a q hq
    rcases eq_or_ne q hi with rfl | hq'
    · have := colour_over h u cp (U a)
      cases cp <;> simpa [hhi, he, hU₁] using this
    · have h₁ : q ≠ p ∧ q ≠ p + 1 := by cases cp <;> simp_all
      rw [he, Equiv.swap_apply_of_ne_of_ne h₁.1 h₁.2]
      exact colour_other h u cp (U a) h₁.1 h₁.2
  have hmix : ∀ a, colour u L' (U₁ a) (e lo) =
      s * colour u L (U a) lo + (1 - s) * colour u L (U a) hi := by
    intro a
    have := colour_under h u cp (U a)
    cases cp <;> simpa [hlo, hhi, he, hU₁, hs, ha₀, hb₀] using this
  have hex : ∀ q, q < L'.m → ∃ q₀ < L.m, e q₀ = q := fun q hq => ⟨e q, by
    rw [← h.m_eq, he, Equiv.swap_apply_def]
    have := h.m_eq
    split_ifs <;> omega, by simp [he]⟩
  have hex' : ∀ q, q < L'.m → L'.up q = false → ∃ b, e (pos b) = q := by
    intro q hq hdown
    obtain ⟨q₀, hq₀, rfl⟩ := hex q hq
    exact (hR.exists_pos q₀ hq₀ (h.up_swap q₀ ▸ hdown)).imp fun b hb => by rw [hb]
  have hz : ∀ a, U₁ a 0 = 0 ∧ U₁ a L'.m = 0 := fun a =>
    ⟨by simp [hU₁, crossingCol, hR.zero_left],
      by simp [hU₁, crossingCol, h.m_eq, hR.zero_right, show ¬L.m = p + 1 by omega]⟩
  have hrep : Rep L'.m ((wS u a₀ b₀ cp : R) * ((u ^ K : Rˣ) : R)) U₁
      (crossingOp u (p + 1) a₀ b₀ cp G) := h.m_eq ▸ hG.crossing u (by omega) (by omega) a₀ b₀ cp
  obtain ⟨⟨zS, hzS⟩, ⟨zs, hzs⟩⟩ := exists_zpow_wS u a₀ b₀ cp
  have hbool : ∀ a b : Bool, ¬(a = false ∧ b = false) → (!a && !b) = false := by decide
  -- the numbering below
  have horder : ¬(a₀ = false ∧ b₀ = false) → StrictAnti (e ∘ pos) := by
    intro hnot a b hab
    have h₁ : pos b < pos a := hR.anti hab
    have h₂ : ¬(pos b = p ∧ pos a = p + 1) := fun ⟨h₃, h₄⟩ =>
      hnot ⟨by rw [ha₀, ← h₃]; exact hR.down b, by rw [hb₀, ← h₄]; exact hR.down a⟩
    simp only [Function.comp_apply, he, Equiv.swap_apply_def]
    split_ifs <;> omega
  by_cases hlu : L.up lo = true
  · -- the lower strand points upwards
    have hnot : ¬(a₀ = false ∧ b₀ = false) := by rintro ⟨h₁, h₂⟩; cases cp <;> simp_all
    refine Climbed.of_injective (pos := e ∘ pos) (U := U₁) (K := zS + K) (Equiv.refl _)
      (horder hnot) (fun b => h.swap_lt (hR.lt b))
      (fun b => (h.up_swap _).trans (hR.down b)) hex' (fun a => (hz a).1) (fun a => (hz a).2)
      (fun a b => ?_) (fun q hq => ?_) (fun a q hq hup hne' => ?_) ?_
    · rw [Function.comp_apply, hkeep _ _ fun hb => by simp [← hb, hR.down] at hlu]
      exact hR.normal a b
    · obtain ⟨q, hq₀, rfl⟩ := hex q hq
      rcases eq_or_ne q lo with rfl | hq'
      · simp [hmix, sum_add_distrib, ← mul_sum, hR.total _ hlom, hR.total _ him]
      · simp only [hkeep _ _ hq', hR.total q hq₀]
    · obtain ⟨q, hq₀, rfl⟩ := hex q hq
      rw [h.up_swap] at hup
      rw [Function.comp_apply, htime q hq₀, htime _ (hR.lt a)]
      rcases eq_or_ne q lo with rfl | hq'
      · rw [hmix] at hne'
        by_cases h₁ : colour u L (U a) lo = 0
        · by_cases hhu : L.up hi = true
          · refine hclimb.le.trans (hR.tri a hi him hhu fun h₂ => hne' (by simp [h₁, h₂]))
          · obtain ⟨B, hB⟩ := hR.exists_pos hi him (by simpa using hhu)
            rw [← hB, hR.normal, h₁, mul_zero, zero_add] at hne'
            obtain rfl : a = B := by by_contra hab; simp [hab] at hne'
            rw [hB]
            exact hclimb.le
        · exact hR.tri a lo hlom hup h₁
      · rw [hkeep _ _ hq'] at hne'
        exact hR.tri a q hq₀ hup hne'
    · have hnb := hbool a₀ b₀ hnot
      simpa [hzS, hnb, zpow_add] using hrep
  · -- the lower strand points downwards and its row is renormalised
    rw [Bool.not_eq_true] at hlu
    obtain ⟨A, hA⟩ := hR.exists_pos lo hlom hlu
    set q : Fin k → R := fun a => colour u L' (U₁ a) (e lo) with hq
    have hAhi : colour u L (U A) hi = 0 := by
      by_cases hhu : L.up hi = true
      · by_contra h₁
        have := hR.tri A hi him hhu h₁
        rw [hA] at this
        omega
      · obtain ⟨B, hB⟩ := hR.exists_pos hi him (by simpa using hhu)
        rw [← hB, hR.normal, if_neg]
        rintro rfl
        exact hne (hA ▸ hB)
    have hlo' : ∀ a, colour u L (U a) lo = if a = A then 1 else 0 := fun a => by
      rw [← hA, hR.normal]
    have hqA : q A = s := by simp [hq, hmix, hlo', hAhi]
    have hqs : ∑ a, q a = 1 := by
      simp [hq, hmix, sum_add_distrib, ← mul_sum, hR.total _ hlom, hR.total _ him]
    set U₂ := fixRow U₁ q A s with hU₂
    have hcol : ∀ a r, colour u L' (U₂ a) r =
        if a = A then ((s⁻¹ : Rˣ) : R) * colour u L' (U₁ A) r
        else colour u L' (U₁ a) r + -(q a * ((s⁻¹ : Rˣ) : R)) * colour u L' (U₁ A) r := by
      intro a r
      by_cases ha : a = A
      · rw [if_pos ha, ← colour_smul]
        congr 1
        funext j
        simp [hU₂, fixRow, ha]
      · rw [if_neg ha, ← colour_add_smul]
        congr 1
        funext j
        simp [hU₂, fixRow, ha]
    have hinv : (s : R) * ((s⁻¹ : Rˣ) : R) = 1 := s.mul_inv
    obtain ⟨z, σ, hanti, hsign⟩ : ∃ (z : ℤ) (σ : Equiv.Perm (Fin k)),
        StrictAnti (e ∘ pos ∘ σ) ∧
        (wS u a₀ b₀ cp : R) * s = ((Equiv.Perm.sign σ : ℤ) : R) * ((u ^ z : Rˣ) : R) := by
      by_cases hboth : a₀ = false ∧ b₀ = false
      · obtain ⟨i, hi'⟩ := hR.exists_pos p (by omega) hboth.1
        obtain ⟨j, hj⟩ := hR.exists_pos (p + 1) hpm hboth.2
        have hij : i ≠ j := fun h₁ => by rw [h₁, hj] at hi'; omega
        refine ⟨zS + zs, Equiv.swap i j, ?_, by
          rw [hzS, show s = u ^ zs from hzs]
          simp [hboth, Equiv.Perm.sign_swap hij, zpow_add]⟩
        have : e ∘ pos ∘ Equiv.swap i j = pos := by
          funext b
          rcases eq_or_ne b i with rfl | hbi
          · simp [he, hj, hi']
          rcases eq_or_ne b j with rfl | hbj
          · simp [he, hj, hi']
          rw [Function.comp_apply, Function.comp_apply, Equiv.swap_apply_of_ne_of_ne hbi hbj, he,
            Equiv.swap_apply_of_ne_of_ne (fun h₁ => hbi (hR.anti.injective (h₁.trans hi'.symm)))
              fun h₁ => hbj (hR.anti.injective (h₁.trans hj.symm))]
        rw [this]
        exact hR.anti
      · refine ⟨zS + zs, Equiv.refl _, horder hboth, ?_⟩
        have hnb := hbool a₀ b₀ hboth
        simp [hzS, show s = u ^ zs from hzs, hnb, zpow_add]
    refine Climbed.of_injective (pos := e ∘ pos) (U := U₂) (K := z + K) σ hanti
      (fun b => h.swap_lt (hR.lt b)) (fun b => (h.up_swap _).trans (hR.down b)) hex'
      (fun a => by simp [hU₂, fixRow, (hz a).1, (hz A).1])
      (fun a => by simp [hU₂, fixRow, (hz a).2, (hz A).2])
      (fun a b => ?_) (fun r hr => ?_) (fun a r hr hup hne' => ?_) ?_
    · rw [hcol, Function.comp_apply]
      rcases eq_or_ne b A with rfl | hb
      · rw [hA]
        change (if a = b then _ * q b else q a + _ * q b) = _
        rw [hqA]
        split_ifs with ha
        · rw [mul_comm]; exact hinv
        · linear_combination -(q a) * hinv
      · rw [hkeep _ _ fun h₁ => hb (hR.anti.injective (h₁.trans hA.symm)),
          hkeep _ _ fun h₁ => hb (hR.anti.injective (h₁.trans hA.symm)), hR.normal A b,
          if_neg (Ne.symm hb), hR.normal a b]
        rcases eq_or_ne a A with rfl | ha <;> simp [*, Ne.symm hb]
    · have hsplit : ∀ a, colour u L' (U₂ a) r = colour u L' (U₁ a) r +
          ((if a = A then 1 else 0) - q a) * ((s⁻¹ : Rˣ) : R) * colour u L' (U₁ A) r := by
        intro a
        rw [hcol]
        split_ifs with ha
        · rw [ha, hqA]
          linear_combination (colour u L' (U₁ A) r) * hinv
        · ring
      have h₁ : ∑ a, colour u L' (U₁ a) r = 1 := by
        obtain ⟨r, hr₀, rfl⟩ := hex r hr
        rcases eq_or_ne r lo with rfl | hq'
        · exact hqs
        · simp only [hkeep _ _ hq', hR.total r hr₀]
      simp [hsplit, sum_add_distrib, ← sum_mul, hqs, h₁, sum_sub_distrib]
    · obtain ⟨r, hr₀, rfl⟩ := hex r hr
      rw [h.up_swap] at hup
      have hr' : r ≠ lo := by rintro rfl; simp [hlu] at hup
      rw [Function.comp_apply, htime r hr₀, htime _ (hR.lt a)]
      rw [hcol, hkeep _ _ hr', hkeep _ _ hr'] at hne'
      split_ifs at hne' with ha
      · exact hR.tri a r hr₀ hup fun h₁ => hne' (by simp [← ha, h₁])
      · by_cases h₁ : colour u L (U a) r = 0
        · have h₂ : q a ≠ 0 := fun h₂ => hne' (by simp [h₁, h₂])
          have h₃ : colour u L (U A) r ≠ 0 := fun h₃ => hne' (by simp [h₁, h₃])
          have hτ : L.time r ≤ L.time lo := hA ▸ hR.tri A r hr₀ hup h₃
          have h₄ : colour u L (U a) hi ≠ 0 := fun h₄ => h₂ (by
            simp [hq, hmix, h₄, hlo', ha])
          refine (hτ.trans hclimb.le).trans ?_
          by_cases hhu : L.up hi = true
          · exact hR.tri a hi him hhu h₄
          · obtain ⟨B, hB⟩ := hR.exists_pos hi him (by simpa using hhu)
            rw [← hB, hR.normal] at h₄
            obtain rfl : a = B := by by_contra hab; simp [hab] at h₄
            rw [hB]
        · exact hR.tri a r hr₀ hup h₁
    · intro x hx
      rw [hrep x hx]
      split_ifs with hc
      · rw [minor_fixRow U₁ q A s, zpow_add, Units.val_mul]
        linear_combination ((u ^ K : Rˣ) : R) * minor U₂ (x.orderEmbOfFin hc) * hsign
      · rfl

end BorderedKnot.StateSum
