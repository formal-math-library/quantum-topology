import Canon.Braid.Quasipositive
import Canon.Lemmas.Braid.PointFamily.Basic
import Mathlib.Analysis.SpecialFunctions.Complex.Log

/-!
# The holonomy of half turns of pairs of points

Let finitely many points of the plane move near fixed places, some disjoint pairs of them near
common places, and let the difference of each pair turn, within one period, counterclockwise from
the upper to the lower half-plane without meeting the nonnegative real axis.  With the imaginary
part as the radius and the real part as the height the holonomy of the motion over a period is
quasipositive: it is conjugate to that of rigid half turns made one after another.

## Main results

* `Braid.exists_holonomy_halfTurn`: the holonomy of the rigid half turn is a generator.
* `Braid.exists_holonomy_halfTurns`: rigid half turns one after another are quasipositive.
* `Braid.isQuasipositive_of_halfTurns`: so is a motion of this kind.
-/

open Set Real Complex Function

namespace Braid

variable {m : ℕ}

/-- The identity braid is quasipositive. -/
theorem isQuasipositive_one {n : ℕ} : IsQuasipositive (1 : BraidGroup n) :=
  ⟨[], by simp⟩

/-- A generator is quasipositive. -/
theorem isQuasipositive_σ {n : ℕ} (i : Fin (n - 1)) :
    IsQuasipositive (BraidGroup.σ (n := n) i) :=
  ⟨[(1, i)], by simp⟩

/-- A product of quasipositive braids is quasipositive. -/
theorem IsQuasipositive.mul {n : ℕ} {β β' : BraidGroup n} (h : IsQuasipositive β)
    (h' : IsQuasipositive β') : IsQuasipositive (β * β') := by
  obtain ⟨l, rfl⟩ := h
  obtain ⟨l', rfl⟩ := h'
  exact ⟨l ++ l', by simp⟩

/-- A conjugate of a quasipositive braid is quasipositive. -/
theorem IsQuasipositive.conj {n : ℕ} {β : BraidGroup n} (h : IsQuasipositive β)
    (c : BraidGroup n) : IsQuasipositive (c * β * c⁻¹) := by
  obtain ⟨l, rfl⟩ := h
  refine ⟨l.map fun p => (c * p.1, p.2), ?_⟩
  induction l with
  | nil => simp
  | cons p l ih =>
    simp only [List.map_cons, List.prod_cons] at ih ⊢
    rw [← ih]
    group

/-- A braid conjugate to a quasipositive braid is quasipositive. -/
theorem IsQuasipositive.of_isConj {n : ℕ} {β β' : BraidGroup n} (h : IsQuasipositive β')
    (hc : IsConj β β') : IsQuasipositive β := by
  obtain ⟨c, hc⟩ := isConj_iff.1 hc.symm
  exact hc ▸ h.conj c


/-- The holonomy of a path of configurations is a generator if two points make a half turn about
a point at a level that separates them from all others, which rest. -/
theorem exists_holonomy_halfTurn {r z : Fin (m + 1) → ℝ → ℝ} {a b : Fin (m + 1)} (hab : a ≠ b)
    {y X δ : ℝ} (hδ : 0 < δ) {ρ : Fin (m + 1) → ℝ}
    (hra : ∀ θ, r a θ = y + δ * Real.cos (θ / 2)) (hrb : ∀ θ, r b θ = y - δ * Real.cos (θ / 2))
    (hza : ∀ θ, z a θ = X - δ * Real.sin (θ / 2)) (hzb : ∀ θ, z b θ = X + δ * Real.sin (θ / 2))
    (hr : ∀ c, c ≠ a → c ≠ b → ∀ θ, r c θ = ρ c)
    (hρ : ∀ c d, c ≠ a → c ≠ b → d ≠ a → d ≠ b → c ≠ d → ρ c ≠ ρ d)
    (hy : ∀ c, c ≠ a → c ≠ b → δ < |ρ c - y|) :
    ∃ i : Fin m, Holonomy r z 0 (2 * π) (BraidGroup.σ (n := m + 1) i) := by
  have hπ := pi_pos
  have hcos : ∀ θ, |δ * Real.cos (θ / 2)| ≤ δ := fun θ => by
    rw [abs_mul, abs_of_pos hδ]
    exact mul_le_of_le_one_right hδ.le (Real.abs_cos_le_one _)
  -- a point that rests keeps its place in the radial order with respect to every other point
  have hrest : ∀ c d, c ≠ a → c ≠ b → c ≠ d → ∀ θ θ',
      0 < (r c θ - r d θ) * (r c θ' - r d θ') := by
    intro c d hca hcb hcd θ θ'
    have near : ∀ θ, (d = a ∨ d = b) → |r d θ - y| ≤ δ := fun θ h => by
      rcases h with rfl | rfl
      · rw [hra, add_sub_cancel_left]
        exact hcos θ
      · rw [hrb, sub_sub_cancel_left, abs_neg]
        exact hcos θ
    rw [hr c hca hcb, hr c hca hcb]
    by_cases hd : d = a ∨ d = b
    · have h1 := abs_le.1 (near θ hd)
      have h2 := abs_le.1 (near θ' hd)
      rcases lt_abs.1 (hy c hca hcb) with h | h
      · exact mul_pos (by linarith) (by linarith)
      · exact mul_pos_of_neg_of_neg (by linarith) (by linarith)
    · rw [not_or] at hd
      rw [hr d hd.1 hd.2, hr d hd.1 hd.2]
      exact mul_self_pos.2 (sub_ne_zero.2 (hρ c d hca hcb hd.1 hd.2 hcd))
  -- so the pattern is kept as soon as the pair keeps it
  have hpair : ∀ θ θ', (0 < (r a θ - r b θ) * (r a θ' - r b θ') ∨
      0 < (z a θ - z b θ) * (z a θ' - z b θ')) →
      SamePattern (fun c => r c θ) (fun c => z c θ) (fun c => r c θ') (fun c => z c θ') := by
    intro θ θ' h c d hcd
    by_cases hc : c = a ∨ c = b
    · by_cases hd : d = a ∨ d = b
      · rcases hc with rfl | rfl <;> rcases hd with rfl | rfl
        · exact absurd rfl hcd
        · exact h
        · refine h.imp (fun h => ?_) (fun h => ?_) <;> linarith
        · exact absurd rfl hcd
      · rw [not_or] at hd
        have := hrest d c hd.1 hd.2 (Ne.symm hcd) θ θ'
        left
        linarith
    · rw [not_or] at hc
      exact Or.inl (hrest c d hc.1 hc.2 hcd θ θ')
  -- the order of the radii at an angle is fixed by the sign of the cosine
  have hdiff : ∀ θ, r a θ - r b θ = 2 * δ * Real.cos (θ / 2) := fun θ => by rw [hra, hrb]; ring
  have hne : ∀ θ, Real.cos (θ / 2) ≠ 0 → ∀ c d, c ≠ d → r c θ ≠ r d θ := by
    intro θ hθ c d hcd he
    by_cases hc : c = a ∨ c = b
    · by_cases hd : d = a ∨ d = b
      · have h0 : r a θ - r b θ = 0 := by
          rcases hc with rfl | rfl <;> rcases hd with rfl | rfl
          · exact absurd rfl hcd
          · linarith
          · linarith
          · exact absurd rfl hcd
        rw [hdiff] at h0
        exact hθ ((mul_eq_zero.1 h0).resolve_left (by positivity))
      · rw [not_or] at hd
        have := hrest d c hd.1 hd.2 (Ne.symm hcd) θ θ
        simp [he] at this
    · rw [not_or] at hc
      have := hrest c d hc.1 hc.2 hcd θ θ
      simp [he] at this
  have hidle : ∀ α β, α ≤ β → (∀ θ ∈ Icc α β, ∀ θ' ∈ Icc α β,
      0 < Real.cos (θ / 2) * Real.cos (θ' / 2)) → Holonomy r z α β 1 := by
    intro α β hαβ h
    have hpos : ∀ θ ∈ Icc α β, ∀ θ' ∈ Icc α β, 0 < (r a θ - r b θ) * (r a θ' - r b θ') :=
      fun θ hθ θ' hθ' => by
        rw [hdiff, hdiff, mul_mul_mul_comm]
        exact mul_pos (by positivity) (h θ hθ θ' hθ')
    have hα : α ∈ Icc α β := ⟨le_rfl, hαβ⟩
    have hβ : β ∈ Icc α β := ⟨hαβ, le_rfl⟩
    have hp : PatternOn r z α β := fun θ hθ θ' hθ' => hpair θ θ' (Or.inl (hpos θ hθ θ' hθ'))
    have hcα : Real.cos (α / 2) ≠ 0 := fun h0 => by simpa [h0] using h α hα α hα
    have hs : slotPerm (fun c => r c α) (fun c => z c α) =
        slotPerm (fun c => r c β) (fun c => z c β) := by
      refine slotPerm_eq_of_forall (hne α hcα) fun c d hcd => ?_
      by_contra hle
      have hcd' : c ≠ d := fun e => by simp [e] at hcd
      have h1 : 0 < (r c α - r d α) * (r c β - r d β) := by
        by_cases hc : c = a ∨ c = b
        · by_cases hd : d = a ∨ d = b
          · have := hpos α hα β hβ
            rcases hc with rfl | rfl <;> rcases hd with rfl | rfl
            · exact absurd rfl hcd'
            · exact this
            · linarith
            · exact absurd rfl hcd'
          · rw [not_or] at hd
            have := hrest d c hd.1 hd.2 (Ne.symm hcd') α β
            linarith
        · rw [not_or] at hc
          exact hrest c d hc.1 hc.2 hcd' α β
      nlinarith
    have h1 := Holonomy.piece hαβ hp
    rwa [show transportAt r z α β = 1 from transport_eq_one_of_slotPerm_eq hs] at h1
  have hfirst : Holonomy r z 0 (π / 2) 1 := hidle _ _ (by positivity) fun θ hθ θ' hθ' =>
    mul_pos (Real.cos_pos_of_mem_Ioo ⟨by linarith [hθ.1], by linarith [hθ.2]⟩)
      (Real.cos_pos_of_mem_Ioo ⟨by linarith [hθ'.1], by linarith [hθ'.2]⟩)
  have hlast : Holonomy r z (3 * π / 2) (2 * π) 1 := hidle _ _ (by linarith) fun θ hθ θ' hθ' =>
    mul_pos_of_neg_of_neg
      (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [hθ.1]) (by linarith [hθ.2]))
      (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [hθ'.1]) (by linarith [hθ'.2]))
  -- the crossing
  have hsin : ∀ θ ∈ Icc (π / 2) (3 * π / 2), z a θ < z b θ := fun θ hθ => by
    rw [hza, hzb]
    have := mul_pos hδ (Real.sin_pos_of_pos_of_lt_pi (x := θ / 2) (by linarith [hθ.1])
      (by linarith [hθ.2]))
    linarith
  have hp : PatternOn r z (π / 2) (3 * π / 2) := fun θ hθ θ' hθ' =>
    hpair θ θ' (Or.inr (mul_pos_of_neg_of_neg (sub_neg.2 (hsin θ hθ)) (sub_neg.2 (hsin θ' hθ'))))
  have hc1 : 0 < Real.cos (π / 2 / 2) :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
  have hc2 : Real.cos (3 * π / 2 / 2) < 0 :=
    Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith) (by linarith)
  set e : Fin (m + 1) ≃ Fin (m + 1) := (slotPerm (fun c => r c (π / 2)) fun c => z c (π / 2)).symm
    with he
  have hself : SamePattern (fun c => r c (π / 2)) (fun c => z c (π / 2))
      (fun c => r c (π / 2)) (fun c => z c (π / 2)) :=
    hp _ ⟨le_rfl, by linarith⟩ _ ⟨le_rfl, by linarith⟩
  have horder : ∀ c d, e c < e d ↔ r d (π / 2) < r c (π / 2) := fun c d => by
    refine (slotPerm_inv_lt_iff hself).trans ⟨?_, Or.inl⟩
    rintro (h | ⟨h, h'⟩)
    · exact h
    · rcases eq_or_ne c d with rfl | hcd
      · exact absurd h' (lt_irrefl _)
      · exact absurd h (hne _ hc1.ne' c d hcd)
  have hab' : e a < e b := (horder a b).2 (sub_pos.1 (by rw [hdiff]; positivity))
  have hadj : (e b : ℕ) = e a + 1 := by
    by_contra hne'
    have hlt : (e a : ℕ) + 1 < e b := by
      rw [Fin.lt_def] at hab'
      omega
    set c := e.symm ⟨(e a : ℕ) + 1, by omega⟩ with hc
    have hec : (e c : ℕ) = e a + 1 := by simp [hc]
    have hca : c ≠ a := fun h => by simp [h] at hec
    have hcb : c ≠ b := fun h => by rw [h] at hec; omega
    have h1 := (horder a c).1 (Fin.lt_def.2 (by omega))
    have h2 := (horder c b).1 (Fin.lt_def.2 (by omega))
    rw [hra, hr c hca hcb] at h1
    rw [hrb, hr c hca hcb] at h2
    have h3 := abs_le.1 (hcos (π / 2))
    rcases lt_abs.1 (hy c hca hcb) with h | h <;> linarith
  obtain ⟨i, hi⟩ : ∃ i : Fin m, (e a : ℕ) = i :=
    ⟨⟨e a, by have := (e b).isLt; omega⟩, rfl⟩
  have hia : e.symm i.castSucc = a := e.symm_apply_eq.2 (Fin.ext hi.symm)
  have hib : e.symm i.succ = b :=
    e.symm_apply_eq.2 (Fin.ext (by rw [Fin.val_succ, hadj, hi]))
  have hswap : ∀ c d, (e.trans (slotSwap (N := m + 1) i)) c <
      (e.trans (slotSwap (N := m + 1) i)) d → r d (3 * π / 2) < r c (3 * π / 2) := by
    intro c d hcd
    have hcd' : c ≠ d := fun h => by simp [h] at hcd
    simp only [Equiv.trans_apply, slotSwap_eq_garsideAdjSwap] at hcd
    have hba : r a (3 * π / 2) < r b (3 * π / 2) := sub_neg.1 (by
      rw [hdiff]
      exact mul_neg_of_pos_of_neg (by positivity) hc2)
    have hea : e a = i.castSucc := Fin.ext hi
    have heb : e b = i.succ := Fin.ext (by rw [Fin.val_succ, hadj, hi])
    by_cases hpairs : (c = a ∨ c = b) ∧ (d = a ∨ d = b)
    · rcases hpairs.1 with rfl | rfl <;> rcases hpairs.2 with rfl | rfl
      · exact absurd rfl hcd'
      · exfalso
        simp [hea, heb, Garside.Perm.adjSwap, Fin.lt_def] at hcd
      · exact hba
      · exact absurd rfl hcd'
    · have hs : 0 < (r c (π / 2) - r d (π / 2)) * (r c (3 * π / 2) - r d (3 * π / 2)) := by
        rw [not_and_or] at hpairs
        rcases hpairs with h | h <;> rw [not_or] at h
        · exact hrest c d h.1 h.2 hcd' _ _
        · have := hrest d c h.1 h.2 (Ne.symm hcd') (π / 2) (3 * π / 2)
          linarith
      suffices e c < e d by
        have := (horder c d).1 this
        nlinarith
      by_contra hle
      have hdc : e d < e c := lt_of_le_of_ne (not_lt.1 hle) (e.injective.ne (Ne.symm hcd'))
      refine lt_asymm hcd ?_
      -- the transposition of two neighbours keeps the order of the other pairs
      have hne2 : ¬ (e d = i.castSucc ∧ e c = i.succ) := by
        rintro ⟨h1, h2⟩
        exact hpairs ⟨Or.inr (e.injective (h2.trans heb.symm)),
          Or.inl (e.injective (h1.trans hea.symm))⟩
      rw [Fin.lt_def] at hdc ⊢
      simp only [Fin.ext_iff, Fin.val_castSucc, Fin.val_succ] at hne2
      simp only [Garside.Perm.adjSwap, Equiv.swap_apply_def, Fin.ext_iff, Fin.val_castSucc,
        Fin.val_succ]
      split_ifs <;> (try simp only [Fin.val_castSucc, Fin.val_succ]) <;> omega
  have hcross : Holonomy r z (π / 2) (3 * π / 2) (BraidGroup.σ (n := m + 1) i) := by
    have h1 := Holonomy.piece (by linarith) hp
    have h2 := (transport_of_cross (r := fun c => r c (π / 2)) (z := fun c => z c (π / 2))
      (r' := fun c => r c (3 * π / 2)) (z' := fun c => z c (3 * π / 2)) i
      (fun c d h => (horder c d).1 h) hswap).1
      (by rw [hia, hib]; exact hsin _ ⟨le_rfl, by linarith⟩)
    rwa [show transportAt r z (π / 2) (3 * π / 2) = BraidGroup.σ (n := m + 1) i from h2] at h1
  exact ⟨i, by simpa using (hfirst.trans hcross).trans hlast⟩

/-- The phase of the turn number `j` of `k`: it rises from `0` to `2π` over its share of the
period and rests outside it. -/
noncomputable def turnPhase (k j : ℕ) (θ : ℝ) : ℝ :=
  2 * π * Set.projIcc (0 : ℝ) 1 zero_le_one ((θ - 2 * π * j / (k + 1)) / (2 * π / (k + 1)))

/-- The phase of a turn is continuous. -/
theorem continuous_turnPhase (k j : ℕ) : Continuous (turnPhase k j) :=
  continuous_const.mul (continuous_subtype_val.comp (continuous_projIcc.comp (by fun_prop)))

/-- The phase of a turn does not decrease. -/
theorem monotone_turnPhase (k j : ℕ) : Monotone (turnPhase k j) := fun x y hxy =>
  mul_le_mul_of_nonneg_left (Subtype.coe_le_coe.2 (Set.monotone_projIcc _
    (div_le_div_of_nonneg_right (by linarith) (by positivity)))) (by positivity)

/-- The phase is `0` up to the turn. -/
theorem turnPhase_of_le {k j : ℕ} {θ : ℝ} (h : θ ≤ 2 * π * j / (k + 1)) :
    turnPhase k j θ = 0 := by
  rw [turnPhase, Set.projIcc_of_le_left _ (div_nonpos_of_nonpos_of_nonneg (by linarith)
    (by positivity))]
  exact mul_zero _

/-- The phase is `2π` after the turn. -/
theorem turnPhase_of_ge {k j : ℕ} {θ : ℝ} (h : 2 * π * (j + 1) / (k + 1) ≤ θ) :
    turnPhase k j θ = 2 * π := by
  have h1 : 2 * π * (j + 1) / (k + 1) = 2 * π * j / (k + 1) + 2 * π / (k + 1) := by ring
  rw [turnPhase, Set.projIcc_of_right_le _ ((one_le_div (by positivity)).2 (by linarith))]
  exact mul_one _

/-- The phase of a turn at the start of a period. -/
theorem turnPhase_zero (k j : ℕ) : turnPhase k j 0 = 0 :=
  turnPhase_of_le (by positivity)

/-- The phase of a turn at the end of a period. -/
theorem turnPhase_two_pi {k j : ℕ} (h : j < k) : turnPhase k j (2 * π) = 2 * π := by
  have h1 : (j : ℝ) + 1 ≤ k + 1 := by exact_mod_cast Nat.succ_le_succ h.le
  exact turnPhase_of_ge ((div_le_iff₀ (by positivity)).2
    (mul_le_mul_of_nonneg_left h1 (by positivity)))

/-- Rigid half turns of disjoint pairs, made one after another, have a quasipositive holonomy. -/
theorem exists_holonomy_halfTurns {k : ℕ} {a b : Fin k → Fin (m + 1)}
    (hab : Injective (Sum.elim a b)) {x : Fin (m + 1) → ℂ} (hx : ∀ j, x (a j) = x (b j))
    (hxeq : ∀ c d, c ≠ d → x c = x d → ∃ j, c = a j ∧ d = b j ∨ c = b j ∧ d = a j) {δ : ℝ}
    (hδ : 0 < δ) (hsep : ∀ c d, x c ≠ x d → 2 * δ < |(x c).im - (x d).im|)
    {r z : Fin (m + 1) → ℝ → ℝ}
    (hra : ∀ j θ, r (a j) θ = (x (a j)).im + δ * Real.cos (turnPhase k j θ / 2))
    (hrb : ∀ j θ, r (b j) θ = (x (a j)).im - δ * Real.cos (turnPhase k j θ / 2))
    (hza : ∀ j θ, z (a j) θ = (x (a j)).re - δ * Real.sin (turnPhase k j θ / 2))
    (hzb : ∀ j θ, z (b j) θ = (x (a j)).re + δ * Real.sin (turnPhase k j θ / 2))
    (hr : ∀ c, (∀ j, c ≠ a j ∧ c ≠ b j) → ∀ θ, r c θ = (x c).im)
    (hz : ∀ c, (∀ j, c ≠ a j ∧ c ≠ b j) → ∀ θ, z c θ = (x c).re) :
    ∃ g : BraidGroup (m + 1), Holonomy r z 0 (2 * π) g ∧ IsQuasipositive g := by
  have hπ := pi_pos
  have hne : ∀ j, a j ≠ b j := fun j h => by simpa using @hab (Sum.inl j) (Sum.inr j) h
  have haa : ∀ i j, i ≠ j → a i ≠ a j ∧ a i ≠ b j ∧ b i ≠ a j ∧ b i ≠ b j := fun i j h =>
    ⟨fun e => h (by simpa using @hab (Sum.inl i) (Sum.inl j) e),
      fun e => by simpa using @hab (Sum.inl i) (Sum.inr j) e,
      fun e => by simpa using @hab (Sum.inr i) (Sum.inl j) e,
      fun e => h (by simpa using @hab (Sum.inr i) (Sum.inr j) e)⟩
  have hnear : ∀ c θ, |r c θ - (x c).im| ≤ δ := by
    intro c θ
    have hcos : ∀ t, |δ * Real.cos t| ≤ δ := fun t => by
      rw [abs_mul, abs_of_pos hδ]
      exact mul_le_of_le_one_right hδ.le (Real.abs_cos_le_one _)
    by_cases hc : ∃ j, c = a j ∨ c = b j
    · obtain ⟨j, rfl | rfl⟩ := hc
      · rw [hra, add_sub_cancel_left]
        exact hcos _
      · rw [hrb, ← hx, sub_sub_cancel_left, abs_neg]
        exact hcos _
    · push Not at hc
      rw [hr c hc, sub_self, abs_zero]
      exact hδ.le
  set t : ℕ → ℝ := fun j => 2 * π * j / (k + 1) with ht
  -- at the times of division no two points are at the same radius
  have hdist : ∀ i ≤ k, ∀ c d, c ≠ d → r c (t i) ≠ r d (t i) := by
    intro i _ c d hcd he
    by_cases hxcd : x c = x d
    · have key : ∀ j, r (a j) (t i) ≠ r (b j) (t i) := fun j h => by
        rw [hra, hrb] at h
        rcases le_or_gt i (j : ℕ) with hij | hij
        · rw [turnPhase_of_le (by simp only [ht]; gcongr), zero_div, Real.cos_zero] at h
          linarith
        · have h1 : ((j : ℕ) : ℝ) + 1 ≤ i := by exact_mod_cast hij
          rw [turnPhase_of_ge (by simp only [ht]; gcongr), mul_div_cancel_left₀ _ two_ne_zero,
            Real.cos_pi] at h
          linarith
      obtain ⟨j, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ := hxeq c d hcd hxcd
      · exact key j he
      · exact key j he.symm
    · have h1 := hnear c (t i)
      have h2 := hnear d (t i)
      rw [← he] at h2
      have := abs_sub_le (x c).im (r c (t i)) (x d).im
      rw [abs_sub_comm (x c).im (r c (t i))] at this
      linarith [hsep c d hxcd]
  have hrest : ∀ α β, α ≤ β → (∀ c, ∀ θ ∈ Icc α β, r c θ = r c α ∧ z c θ = z c α) →
      (∀ c d, c ≠ d → r c α ≠ r d α) → Holonomy r z α β 1 := by
    intro α β hαβ hc hd
    have hp : PatternOn r z α β := fun θ hθ θ' hθ' c d hcd => Or.inl (by
      simp only [(hc c θ hθ).1, (hc d θ hθ).1, (hc c θ' hθ').1, (hc d θ' hθ').1]
      exact mul_self_pos.2 (sub_ne_zero.2 (hd c d hcd)))
    have h1 := Holonomy.piece hαβ hp
    have h2 : transportAt r z α β = 1 := by
      simp only [transportAt, fun c => (hc c β ⟨hαβ, le_rfl⟩).1,
        fun c => (hc c β ⟨hαβ, le_rfl⟩).2, transport_self]
    rwa [h2] at h1
  have hstep : ∀ i : ℕ, i ≤ k → ∃ g : BraidGroup (m + 1),
      Holonomy r z 0 (t i) g ∧ IsQuasipositive g := by
    intro i
    induction i with
    | zero =>
      intro h
      have h0 : t 0 = 0 := by simp [ht]
      refine ⟨1, ?_, isQuasipositive_one⟩
      have h1 := hdist 0 h
      rw [h0] at h1 ⊢
      exact hrest 0 0 le_rfl (fun c θ hθ => by rw [le_antisymm hθ.2 hθ.1]; exact ⟨rfl, rfl⟩) h1
    | succ i ih =>
      intro hi
      obtain ⟨g, hg, hq⟩ := ih (Nat.le_of_succ_le hi)
      set J : Fin k := ⟨i, hi⟩ with hJ
      have hle : t i ≤ t (i + 1) := by simp only [ht]; gcongr; simp
      set r' : Fin (m + 1) → ℝ → ℝ := fun c s =>
        if c = a J then (x (a J)).im + δ * Real.cos (s / 2)
        else if c = b J then (x (a J)).im - δ * Real.cos (s / 2) else r c (t i) with hr'
      set z' : Fin (m + 1) → ℝ → ℝ := fun c s =>
        if c = a J then (x (a J)).re - δ * Real.sin (s / 2)
        else if c = b J then (x (a J)).re + δ * Real.sin (s / 2) else z c (t i) with hz'
      obtain ⟨σ, hσ⟩ := exists_holonomy_halfTurn (r := r') (z := z') (hne J) hδ
        (y := (x (a J)).im) (X := (x (a J)).re) (ρ := fun c => r c (t i))
        (fun s => by simp [hr']) (fun s => by simp [hr', (hne J).symm]) (fun s => by simp [hz'])
        (fun s => by simp [hz', (hne J).symm]) (fun c h h' s => by simp [hr', h, h'])
        (fun c d _ _ _ _ hcd => hdist i (Nat.le_of_succ_le hi) c d hcd)
        (fun c hca hcb => by
          have hxc : x c ≠ x (a J) := fun he => by
            obtain ⟨j, ⟨rfl, e⟩ | ⟨rfl, e⟩⟩ := hxeq c (a J) hca he
            · rcases eq_or_ne j J with rfl | hj
              · exact hca rfl
              · exact (haa j J hj).2.2.1 e.symm
            · rcases eq_or_ne j J with rfl | hj
              · exact hcb rfl
              · exact (haa j J hj).1 e.symm
          have h1 := hnear c (t i)
          have h2 := abs_sub_le (x c).im (r c (t i)) (x (a J)).im
          rw [abs_sub_comm (x c).im (r c (t i))] at h2
          linarith [hsep c (a J) hxc])
      have h0 : turnPhase k J (t i) = 0 := turnPhase_of_le le_rfl
      have h1 : turnPhase k J (t (i + 1)) = 2 * π :=
        turnPhase_of_ge (by simp only [ht, hJ]; push_cast; exact le_rfl)
      have hother : ∀ c, c ≠ a J → c ≠ b J → ∀ θ ∈ Icc (t i) (t (i + 1)),
          r c θ = r c (t i) ∧ z c θ = z c (t i) := by
        intro c hca hcb θ hθ
        by_cases hc : ∃ j, c = a j ∨ c = b j
        · obtain ⟨j, hj⟩ := hc
          have hjJ : (j : ℕ) ≠ i := fun h => by
            obtain rfl : j = J := Fin.ext h
            exact hj.elim hca hcb
          have hph : turnPhase k j θ = turnPhase k j (t i) := by
            rcases Nat.lt_or_gt_of_ne hjJ with hlt | hgt
            · have h2 : 2 * π * ((j : ℕ) + 1) / (k + 1) ≤ t i := by
                have : ((j : ℕ) : ℝ) + 1 ≤ i := by exact_mod_cast hlt
                simp only [ht]
                gcongr
              rw [turnPhase_of_ge h2, turnPhase_of_ge (h2.trans hθ.1)]
            · have h2 : t (i + 1) ≤ 2 * π * (j : ℕ) / (k + 1) := by
                simp only [ht]
                gcongr
                exact hgt
              rw [turnPhase_of_le (hle.trans h2), turnPhase_of_le (hθ.2.trans h2)]
          rcases hj with rfl | rfl
          · rw [hra, hra, hza, hza, hph]
            exact ⟨rfl, rfl⟩
          · rw [hrb, hrb, hzb, hzb, hph]
            exact ⟨rfl, rfl⟩
        · push Not at hc
          rw [hr c hc, hr c hc, hz c hc, hz c hc]
          exact ⟨rfl, rfl⟩
      have hturn : Holonomy r z (t i) (t (i + 1)) (BraidGroup.σ (n := m + 1) σ) := by
        refine (hσ.comp_monotone (continuous_turnPhase k J) (monotone_turnPhase k J) hle h0
          h1).congr (fun c θ hθ => ?_) fun c θ hθ => ?_
        · simp only [hr']
          split_ifs with hca hcb
          · rw [hca, hra]
          · rw [hcb, hrb]
          · exact (hother c hca hcb θ hθ).1
        · simp only [hz']
          split_ifs with hca hcb
          · rw [hca, hza]
          · rw [hcb, hzb]
          · exact (hother c hca hcb θ hθ).2
      exact ⟨_, hg.trans hturn, hq.mul (isQuasipositive_σ (n := m + 1) σ)⟩
  obtain ⟨g, hg, hq⟩ := hstep k le_rfl
  have hk : t k ≤ 2 * π := (div_le_iff₀ (by positivity)).2 (by nlinarith)
  have hend : ∀ c, ∀ θ ∈ Icc (t k) (2 * π), r c θ = r c (t k) ∧ z c θ = z c (t k) := by
    intro c θ hθ
    by_cases hc : ∃ j, c = a j ∨ c = b j
    · obtain ⟨j, hj⟩ := hc
      have h2 : 2 * π * ((j : ℕ) + 1) / (k + 1) ≤ t k := by
        have : ((j : ℕ) : ℝ) + 1 ≤ k := by exact_mod_cast j.isLt
        simp only [ht]
        gcongr
      have hph : turnPhase k j θ = turnPhase k j (t k) := by
        rw [turnPhase_of_ge h2, turnPhase_of_ge (h2.trans hθ.1)]
      rcases hj with rfl | rfl
      · rw [hra, hra, hza, hza, hph]
        exact ⟨rfl, rfl⟩
      · rw [hrb, hrb, hzb, hzb, hph]
        exact ⟨rfl, rfl⟩
    · push Not at hc
      rw [hr c hc, hr c hc, hz c hc, hz c hc]
      exact ⟨rfl, rfl⟩
  exact ⟨g * 1, hg.trans (hrest _ _ hk hend (hdist k le_rfl)), by rwa [mul_one]⟩

/-- Negation adds a half turn to the logarithm of a number of the lower half-plane. -/
theorem log_neg_of_im_neg {x : ℂ} (h : x.im < 0) : Complex.log (-x) = Complex.log x + π * I := by
  apply Complex.ext
  · simp [Complex.log_re]
  · simp [Complex.log_im, Complex.arg_neg_eq_arg_add_pi_of_im_neg h]

/-- A continuous logarithm of a function that avoids `0` and changes its sign over a period, and
which on some period avoids the nonpositive real axis and starts in the lower half-plane, grows by
half a turn over every period. -/
theorem exists_log_add_pi_I {W : ℝ → ℂ} (hW : Continuous W) (h0 : ∀ θ, W θ ≠ 0)
    (hper : ∀ θ, W (θ + 2 * π) = -W θ) {φ : ℝ}
    (hslit : ∀ θ ∈ Icc φ (φ + 2 * π), W θ ∈ slitPlane) (hφ : (W φ).im < 0) :
    ∃ L : ℝ → ℂ, Continuous L ∧ (∀ θ, exp (L θ) = W θ) ∧
      ∀ θ, L (θ + 2 * π) = L θ + π * I := by
  obtain ⟨F, ⟨-, hF⟩, -⟩ := Complex.isCoveringMapOn_exp.existsUnique_continuousMap_lifts
    ⟨W, hW⟩ (a₀ := φ) (e₀ := Complex.log (W φ)) (Complex.exp_log (h0 φ)) h0
  have hF' : ∀ θ, exp (F θ) = W θ := fun θ => congrFun hF θ
  -- two logarithms on a connected set differ by a constant
  have hconst : ∀ {s : Set ℝ} {f g : ℝ → ℂ}, IsPreconnected s → ContinuousOn f s →
      ContinuousOn g s → (∀ θ ∈ s, exp (f θ) = exp (g θ)) →
      ∀ x ∈ s, ∀ y ∈ s, f x - g x = f y - g y := by
    intro s f g hs hf hg he x hx y hy
    refine hs.constant_of_mapsTo (T := (AddSubgroup.zmultiples (2 * π * I : ℂ) : Set ℂ))
      (isDiscrete_iff_discreteTopology.2
        (NormedSpace.discreteTopology_zmultiples (2 * π * I : ℂ)))
      (hf.sub hg) (fun θ hθ => ?_) hx hy
    obtain ⟨n, hn⟩ := exp_eq_exp_iff_exists_int.1 (he θ hθ)
    exact AddSubgroup.mem_zmultiples_iff.2 ⟨n, by rw [zsmul_eq_mul, Pi.sub_apply, hn]; ring⟩
  refine ⟨F, F.continuous, hF', fun θ => ?_⟩
  have hφ2 : F (φ + 2 * π) = F φ + π * I := by
    have h1 := hconst (isPreconnected_Icc (a := φ) (b := φ + 2 * π)) F.continuous.continuousOn
      (hW.continuousOn.clog hslit) (fun x _ => by rw [hF', Complex.exp_log (h0 x)]) φ
      ⟨le_rfl, by linarith [pi_pos]⟩ (φ + 2 * π) ⟨by linarith [pi_pos], le_rfl⟩
    rw [hper, log_neg_of_im_neg hφ] at h1
    linear_combination -h1
  have h2 := hconst isPreconnected_univ
    (F.continuous.comp (continuous_add_const (2 * π))).continuousOn (g := fun x => F x + π * I)
    (F.continuous.add continuous_const).continuousOn
    (fun x _ => by rw [Function.comp_apply, hF', hper, Complex.exp_add, hF', exp_pi_mul_I,
      mul_neg_one]) θ trivial φ trivial
  simp only [Function.comp_apply] at h2
  linear_combination h2 + hφ2

/-- **The holonomy of half turns of pairs.**  The points of the periodic motion `e` stay near the
places `Q c`, which are apart except `Q (a j) = Q (b j)` for the disjoint pairs `(a j, b j)`; the
motion permutes the points over a period; the difference of each pair has a continuous logarithm
that grows by half a turn over a period.  Then the holonomy over a period is quasipositive. -/
theorem isQuasipositive_of_halfTurns {e : Fin (m + 1) → ℝ → ℂ} {Q : Fin (m + 1) → ℂ} {k : ℕ}
    {a b : Fin k → Fin (m + 1)} (hab : Injective (Sum.elim a b)) (hQ : ∀ j, Q (a j) = Q (b j))
    (hQeq : ∀ c d, c ≠ d → Q c = Q d → ∃ j, c = a j ∧ d = b j ∨ c = b j ∧ d = a j)
    {ε : ℝ} (hε : 0 < ε) (hsep : ∀ c d, Q c ≠ Q d → 8 * ε ≤ ‖Q c - Q d‖)
    (hc : ∀ c, Continuous (e c)) (hinj : ∀ θ, Injective (e · θ))
    (hper : ∀ θ, range (e · (θ + 2 * π)) = range (e · θ))
    (hnear : ∀ c θ, ‖e c θ - Q c‖ < ε)
    (hlog : ∀ j, ∃ L : ℝ → ℂ, Continuous L ∧ (∀ θ, exp (L θ) = e (b j) θ - e (a j) θ) ∧
      ∀ θ, L (θ + 2 * π) = L θ + π * I)
    {g : BraidGroup (m + 1)}
    (hg : Holonomy (fun c θ => (e c θ).im) (fun c θ => (e c θ).re) 0 (2 * π) g) :
    IsQuasipositive g := by
  have hπ := pi_pos
  have hne : ∀ j, a j ≠ b j := fun j h => by simpa using @hab (Sum.inl j) (Sum.inr j) h
  have hpair : ∀ {c j}, (c = a j ∨ c = b j) → ∀ i, (c = a i ∨ c = b i) → i = j := by
    rintro c j (rfl | rfl) i (h | h)
    · exact (by simpa using @hab (Sum.inl j) (Sum.inl i) h : j = i).symm
    · exact absurd (@hab (Sum.inl j) (Sum.inr i) h) (by simp)
    · exact absurd (@hab (Sum.inr j) (Sum.inl i) h) (by simp)
    · exact (by simpa using @hab (Sum.inr j) (Sum.inr i) h : j = i).symm
  have hfar : ∀ c d, ‖Q c - Q d‖ < 8 * ε → Q c = Q d := fun c d h =>
    not_not.1 fun hh => absurd (hsep c d hh) (not_le.2 h)
  -- the permutation of a period
  obtain ⟨τ, hτ⟩ := exists_perm_of_range_eq (isPreconnected_univ (α := ℝ))
    (fun c => (hc c).continuousOn)
    (fun c => ((hc c).comp (continuous_add_const (2 * π))).continuousOn) (fun θ _ => hinj θ)
    (fun θ _ => hinj (θ + 2 * π)) fun θ _ => hper θ
  have hτe : ∀ c θ, e c (θ + 2 * π) = e (τ c) θ := fun c θ => hτ θ trivial c
  have hQτ : ∀ c, Q (τ c) = Q c := fun c => hfar _ _ (by
    have hA := hnear c (0 + 2 * π)
    have hB := hnear (τ c) 0
    rw [hτe] at hA
    have := norm_sub_le_norm_sub_add_norm_sub (Q (τ c)) (e (τ c) 0) (Q c)
    rw [norm_sub_rev (Q (τ c)) (e (τ c) 0)] at this
    linarith)
  have hτpair : ∀ j, τ (a j) = b j ∧ τ (b j) = a j := fun j => by
    have hmem : ∀ c, c = a j ∨ c = b j → τ c = a j ∨ τ c = b j := fun c hcj => by
      rcases eq_or_ne (τ c) c with he | he
      · rwa [he]
      · obtain ⟨i, hi⟩ := hQeq _ _ he (hQτ c)
        obtain rfl := hpair hcj i (hi.elim (fun h => Or.inr h.2) fun h => Or.inl h.2)
        exact hi.elim (fun h => Or.inl h.1) fun h => Or.inr h.1
    have ha : τ (a j) = b j := by
      refine (hmem _ (Or.inl rfl)).resolve_left fun h => ?_
      have hb : τ (b j) = b j := (hmem _ (Or.inr rfl)).resolve_left fun h' =>
        hne j (τ.injective (h.trans h'.symm))
      obtain ⟨L, -, hL, hLp⟩ := hlog j
      have h1' := hL (0 + 2 * π)
      rw [hLp, Complex.exp_add, exp_pi_mul_I, hL, hτe, hτe, h, hb, mul_neg_one] at h1'
      exact hne j (hinj 0 (show e (a j) 0 = e (b j) 0 by linear_combination (1 / 2 : ℂ) * h1'))
    exact ⟨ha, (hmem _ (Or.inr rfl)).resolve_right fun h => hne j (τ.injective (ha.trans h.symm))⟩
  have hτfix : ∀ c, (∀ j, c ≠ a j ∧ c ≠ b j) → τ c = c := fun c hcj => by
    by_contra he
    obtain ⟨i, hi⟩ := hQeq _ _ he (hQτ c)
    exact hi.elim (fun h => (hcj i).2 h.2) fun h => (hcj i).1 h.2
  -- logarithms of the differences
  choose L hLc hLe hLper using hlog
  -- generic places
  obtain ⟨η, hη, hbad⟩ : ∃ η ∈ Ioo 0 (ε / ((m : ℝ) + 1)), η ∉ range fun p : Fin (m + 1) ×
      Fin (m + 1) => ((Q p.2).im - (Q p.1).im) / ((p.1 : ℕ) - (p.2 : ℕ) : ℝ) :=
    ((Ioo_infinite (by positivity)).sdiff (finite_range _)).nonempty
  set first : Fin (m + 1) → Fin (m + 1) := fun c => invFun Q (Q c) with hfirst
  set Q' : Fin (m + 1) → ℂ := fun c => Q c + ((η * (first c : ℕ) : ℝ) : ℂ) * I with hQ'
  have hQfirst : ∀ c, Q (first c) = Q c := fun c => invFun_eq ⟨c, rfl⟩
  have hQ'near : ∀ c, ‖Q' c - Q c‖ < ε := fun c => by
    simp only [hQ', add_sub_cancel_left, norm_mul, Complex.norm_real, norm_I, mul_one,
      Real.norm_eq_abs]
    rw [abs_of_pos hη.1, Nat.abs_cast]
    have h2 := hη.2
    rw [lt_div_iff₀ (by positivity)] at h2
    have h3 : ((first c : ℕ) : ℝ) ≤ m := by exact_mod_cast Nat.lt_succ_iff.1 (first c).isLt
    nlinarith [hη.1]
  have hQ'Q : ∀ c d, Q c = Q d → Q' c = Q' d := fun c d h => by simp [hQ', hfirst, h]
  have hQ'eq : ∀ c d, Q' c = Q' d → Q c = Q d := fun c d h => hfar c d (by
    have h2 := hQ'near c
    have h3 := hQ'near d
    rw [h] at h2
    have := norm_sub_le_norm_sub_add_norm_sub (Q c) (Q' d) (Q d)
    rw [norm_sub_rev (Q c) (Q' d)] at this
    linarith)
  have hQ'im : ∀ c d, Q c ≠ Q d → (Q' c).im ≠ (Q' d).im := by
    intro c d hcd h
    refine hbad ⟨(first c, first d), ?_⟩
    have hfne : first c ≠ first d := fun hh => hcd (by rw [← hQfirst c, hh, hQfirst])
    have hden : ((first c : ℕ) : ℝ) - (first d : ℕ) ≠ 0 :=
      sub_ne_zero.2 fun h => hfne (Fin.ext (Nat.cast_injective h))
    simp [hQ'] at h
    show ((Q (first d)).im - (Q (first c)).im) /
      ((first c : ℕ) - (first d : ℕ) : ℝ) = η
    rw [div_eq_iff hden, hQfirst, hQfirst]
    linarith
  obtain ⟨δ₀, hδ₀, hδle⟩ := exists_pos_le_of_finite
    (fun p : {p : Fin (m + 1) × Fin (m + 1) // Q p.1 ≠ Q p.2} =>
      |(Q' p.1.1).im - (Q' p.1.2).im|)
    fun p => abs_pos.2 (sub_ne_zero.2 (hQ'im _ _ p.2))
  set δ := min δ₀ ε / 3 with hδdef
  have hδ : 0 < δ := by positivity
  have hδ3 : 3 * δ = min δ₀ ε := by ring
  have hδε : 2 * δ < ε := by linarith [min_le_right δ₀ ε]
  have hδsep : ∀ c d, Q' c ≠ Q' d → 2 * δ < |(Q' c).im - (Q' d).im| := fun c d h => by
    have h2 := hδle ⟨(c, d), fun e => h (hQ'Q c d e)⟩
    have h3 := min_le_left δ₀ ε
    linarith
  -- the homotopy
  set T : Fin k → ℝ → ℂ := fun j θ =>
    (Real.log (2 * δ) : ℝ) + ((turnPhase k j θ / 2 - π / 2 : ℝ) : ℂ) * I with hT
  set W : ℝ → Fin k → ℝ → ℂ := fun u j θ =>
    exp ((1 - u : ℝ) * L j θ + (u : ℝ) * T j θ) with hW
  set M : ℝ → Fin k → ℝ → ℂ := fun u j θ =>
    (1 - u : ℝ) * ((e (a j) θ + e (b j) θ) / 2) + (u : ℝ) * Q' (a j) with hM
  have key : ∀ c, ∃ G : ℝ → ℝ → ℂ, Continuous (fun p : ℝ × ℝ => G p.1 p.2) ∧
      (∀ j, c = a j → ∀ u θ, G u θ = M u j θ - W u j θ / 2) ∧
      (∀ j, c = b j → ∀ u θ, G u θ = M u j θ + W u j θ / 2) ∧
      ((∀ j, c ≠ a j ∧ c ≠ b j) → ∀ u θ, G u θ = (1 - u : ℝ) * e c θ + (u : ℝ) * Q' c) := by
    intro c
    have hu : Continuous fun p : ℝ × ℝ => ((1 - p.1 : ℝ) : ℂ) := by fun_prop
    have hu' : Continuous fun p : ℝ × ℝ => (p.1 : ℂ) := by fun_prop
    have hWc : ∀ j, Continuous fun p : ℝ × ℝ => W p.1 j p.2 := fun j =>
      continuous_exp.comp ((hu.mul ((hLc j).comp continuous_snd)).add (hu'.mul
        (((continuous_const).add ((continuous_ofReal.comp
          (((continuous_turnPhase k j).div_const 2).sub continuous_const)).mul
            continuous_const)).comp continuous_snd)))
    have hMc : ∀ j, Continuous fun p : ℝ × ℝ => M p.1 j p.2 := fun j =>
      (hu.mul ((((hc (a j)).add (hc (b j))).div_const 2).comp continuous_snd)).add
        (hu'.mul continuous_const)
    by_cases hcj : ∃ j, c = a j ∨ c = b j
    · obtain ⟨j, hj⟩ := hcj
      rcases hj with rfl | rfl
      · refine ⟨fun u θ => M u j θ - W u j θ / 2, (hMc j).sub ((hWc j).div_const 2),
          fun i hi u θ => ?_, fun i hi => absurd (@hab (Sum.inl j) (Sum.inr i) hi) (by simp),
          fun h => absurd rfl (h j).1⟩
        rw [hpair (Or.inl rfl) i (Or.inl hi)]
      · refine ⟨fun u θ => M u j θ + W u j θ / 2, (hMc j).add ((hWc j).div_const 2),
          fun i hi => absurd (@hab (Sum.inr j) (Sum.inl i) hi) (by simp), fun i hi u θ => ?_,
          fun h => absurd rfl (h j).2⟩
        rw [hpair (Or.inr rfl) i (Or.inr hi)]
    · push Not at hcj
      exact ⟨fun u θ => (1 - u : ℝ) * e c θ + (u : ℝ) * Q' c,
        (hu.mul ((hc c).comp continuous_snd)).add (hu'.mul continuous_const),
        fun j hj => absurd hj (hcj j).1, fun j hj => absurd hj (hcj j).2, fun _ _ _ => rfl⟩
  choose G hGc hGa hGb hGo using key
  have hball : ∀ u ∈ Icc (0 : ℝ) 1, ∀ {p q o : ℂ} {s : ℝ}, ‖p - o‖ < s → ‖q - o‖ < s →
      ‖(1 - u : ℝ) * p + (u : ℝ) * q - o‖ < s := fun u hu p q o s hp hq => by
    have := (convex_ball o s) (mem_ball_iff_norm.2 hp) (mem_ball_iff_norm.2 hq)
      (show (0 : ℝ) ≤ 1 - u by linarith [hu.2]) hu.1 (sub_add_cancel 1 u)
    simpa [Metric.mem_ball, Complex.dist_eq, Complex.real_smul] using this
  have hGnear : ∀ u ∈ Icc (0 : ℝ) 1, ∀ c θ, ‖G c u θ - Q c‖ < 3 * ε := by
    intro u hu c θ
    by_cases hcj : ∃ j, c = a j ∨ c = b j
    · obtain ⟨j, hj⟩ := hcj
      have h2 := hnear (a j) θ
      have h3 := hnear (b j) θ
      rw [← hQ] at h3
      have hMnear : ‖M u j θ - Q (a j)‖ < ε := by
        refine hball u hu ?_ (hQ'near (a j))
        rw [show (e (a j) θ + e (b j) θ) / 2 - Q (a j) =
          ((e (a j) θ - Q (a j)) + (e (b j) θ - Q (a j))) / 2 by ring, norm_div]
        have := norm_add_le (e (a j) θ - Q (a j)) (e (b j) θ - Q (a j))
        norm_num
        linarith
      have hW2 : ‖W u j θ / 2‖ < ε := by
        have hA : ‖e (b j) θ - e (a j) θ‖ < 2 * ε := by
          have := norm_sub_le_norm_sub_add_norm_sub (e (b j) θ) (Q (a j)) (e (a j) θ)
          rw [norm_sub_rev (Q (a j)) (e (a j) θ)] at this
          linarith
        rw [← hLe j θ, Complex.norm_exp, ← Real.lt_log_iff_exp_lt (by positivity)] at hA
        have hB := Real.log_lt_log (by positivity) (show 2 * δ < 2 * ε by linarith)
        have hlt : ‖W u j θ‖ < 2 * ε := by
          rw [hW, Complex.norm_exp, ← Real.lt_log_iff_exp_lt (by positivity)]
          simp only [hT, add_re, mul_re, ofReal_re, ofReal_im, I_re, I_im, mul_zero,
            zero_mul, sub_zero, add_zero]
          rcases hu.1.eq_or_lt with rfl | hu0
          · linarith
          · nlinarith [hu.2]
        rw [norm_div]
        norm_num
        linarith
      rcases hj with rfl | rfl
      · rw [hGa _ j rfl, sub_right_comm]
        linarith [norm_sub_le (M u j θ - Q (a j)) (W u j θ / 2)]
      · rw [hGb _ j rfl, ← hQ, add_sub_right_comm]
        linarith [norm_add_le (M u j θ - Q (a j)) (W u j θ / 2)]
    · push Not at hcj
      rw [hGo c hcj]
      linarith [hball u hu (hnear c θ) (hQ'near c)]
  have hGinj : ∀ u ∈ Icc (0 : ℝ) 1, ∀ θ c d, c ≠ d → G c u θ ≠ G d u θ := by
    intro u hu θ c d hcd he
    have h2 := hGnear u hu c θ
    have h3 := hGnear u hu d θ
    rw [he] at h2
    have h4 := norm_sub_le_norm_sub_add_norm_sub (Q c) (G d u θ) (Q d)
    rw [norm_sub_rev (Q c) (G d u θ)] at h4
    obtain ⟨j, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ := hQeq c d hcd (hfar c d (by linarith))
    · rw [hGa _ j rfl, hGb _ j rfl] at he
      exact Complex.exp_ne_zero _
        (show W u j θ = 0 by linear_combination (-1 : ℂ) * he)
    · rw [hGa _ j rfl, hGb _ j rfl] at he
      exact Complex.exp_ne_zero _ (show W u j θ = 0 by linear_combination he)
  have hGend : ∀ u c, G c u (2 * π) = G (τ c) u 0 := by
    intro u c
    have hend : ∀ d, e d (2 * π) = e (τ d) 0 := fun d => by rw [← hτe, zero_add]
    by_cases hcj : ∃ j, c = a j ∨ c = b j
    · obtain ⟨j, hj⟩ := hcj
      have hM2 : M u j (2 * π) = M u j 0 := by
        simp only [hM, hend, (hτpair j).1, (hτpair j).2]
        ring
      have hW2 : W u j (2 * π) = -W u j 0 := by
        have hL : L j (2 * π) = L j 0 + π * I := by rw [← hLper, zero_add]
        simp only [hW, hT, hL, turnPhase_two_pi j.isLt, turnPhase_zero]
        rw [← mul_neg_one (Complex.exp _), ← Complex.exp_pi_mul_I, ← Complex.exp_add]
        congr 1
        push_cast
        ring
      rcases hj with rfl | rfl
      · rw [hGa _ j rfl, (hτpair j).1, hGb _ j rfl, hM2, hW2]
        ring
      · rw [hGb _ j rfl, (hτpair j).2, hGa _ j rfl, hM2, hW2]
        ring
    · push Not at hcj
      rw [hτfix c hcj, hGo c hcj, hGo c hcj, hend, hτfix c hcj]
  have hG0 : ∀ c θ, G c 0 θ = e c θ := fun c θ => by
    by_cases hcj : ∃ j, c = a j ∨ c = b j
    · obtain ⟨j, rfl | rfl⟩ := hcj
      · rw [hGa _ j rfl]
        simp [hM, hW, hLe]
        ring
      · rw [hGb _ j rfl]
        simp [hM, hW, hLe]
        ring
    · push Not at hcj
      simp [hGo c hcj]
  have hexp : ∀ j θ, exp (T j θ) / 2 = δ * exp ((turnPhase k j θ / 2 - π / 2 : ℝ) * I) :=
    fun j θ => by
    simp only [hT]
    rw [Complex.exp_add, ← Complex.ofReal_exp, Real.exp_log (by positivity)]
    push_cast
    ring
  have hW1 : ∀ j θ, (W 1 j θ / 2).re = δ * Real.sin (turnPhase k j θ / 2) ∧
      (W 1 j θ / 2).im = -(δ * Real.cos (turnPhase k j θ / 2)) := fun j θ => by
    have e1 : W 1 j θ = exp (T j θ) := by simp [hW]
    rw [e1, hexp, re_ofReal_mul, im_ofReal_mul, exp_ofReal_mul_I_re, exp_ofReal_mul_I_im,
      Real.cos_sub_pi_div_two, Real.sin_sub_pi_div_two]
    exact ⟨rfl, by ring⟩
  have hM1 : ∀ j θ, M 1 j θ = Q' (a j) := fun j θ => by simp [hM]
  obtain ⟨g', hg', hq⟩ := exists_holonomy_halfTurns (r := fun c θ => (G c 1 θ).im)
    (z := fun c θ => (G c 1 θ).re) hab (x := Q') (fun j => hQ'Q _ _ (hQ j))
    (fun c d hcd h => hQeq c d hcd (hQ'eq c d h)) hδ hδsep
    (fun j θ => by rw [hGa _ j rfl, sub_im, (hW1 j θ).2, hM1]; ring)
    (fun j θ => by rw [hGb _ j rfl, add_im, (hW1 j θ).2, hM1]; ring)
    (fun j θ => by rw [hGa _ j rfl, sub_re, (hW1 j θ).1, hM1])
    (fun j θ => by rw [hGb _ j rfl, add_re, (hW1 j θ).1, hM1])
    (fun c h θ => by simp [hGo c h]) (fun c h θ => by simp [hGo c h])
  refine hq.of_isConj (Holonomy.isConj_of_family (R := fun u c θ => (G c u θ).im)
    (Z := fun u c θ => (G c u θ).re)
    (fun c => continuous_im.comp (hGc c)) (fun c => continuous_re.comp (hGc c))
    (fun u hu θ _ c d hcd => ?_) (fun u _ c => congrArg Complex.im (hGend u c))
    (fun u _ c => congrArg Complex.re (hGend u c))
    (hg.congr (fun c θ _ => by simp [hG0]) fun c θ _ => by simp [hG0]) hg')
  by_contra hh
  push Not at hh
  exact hGinj u hu θ c d hcd (Complex.ext hh.2 hh.1)

end Braid
