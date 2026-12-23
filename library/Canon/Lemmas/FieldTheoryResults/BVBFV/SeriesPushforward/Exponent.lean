/-
Series that are the exponential of a quadratic function over `ħ`, up to a factor.
-/
import Canon.Lemmas.QuantisationTheory.BVBFV.SingleResidualFactor
import Canon.Lemmas.FieldTheoryResults.BVBFV.SeriesPushforward.Translation

/-!
# Series with a quadratic exponent

States and their pairings are the exponential of a real quadratic function over `ħ` times a factor
that carries few residual variables and, at order zero, none.  This is kept by substitutions, and it
determines the quadratic weight of every fibre integral and the factor that is averaged.

## Main definitions

* `FieldTheoryResults.BVBFV.HasExponent`: the property.

## Main results

* `FieldTheoryResults.BVBFV.HasExponent.comap`: substitutions.
* `FieldTheoryResults.BVBFV.HasExponent.exists_factor`: the factor that is averaged.

This file contains lemmas and auxiliary definitions only.
-/

open BVBFV QuantisationTheory.BVBFV

noncomputable section

namespace FieldTheoryResults.BVBFV

variable {V V' : GradedSpace.{0}} {p : V.Point → Prop} {p' : V'.Point → Prop}
  {A F : List V.Point → StateRing}

/-- A value on two vectors that are multiples of others. -/
theorem apply_pair_eq_zero (hA : A ∈ formalFunctions V StateRing) {x y x' y' : V.Point}
    (h : A [x, y] = 0) (hx : ∃ a : ℝ, x' = ⟨x.1, a • x.2⟩) (hy : ∃ b : ℝ, y' = ⟨y.1, b • y.2⟩) :
    A [x', y'] = 0 := by
  obtain ⟨a, rfl⟩ := hx
  obtain ⟨b, rfl⟩ := hy
  refine (hA.2.1 [] [⟨y.1, b • y.2⟩] x.1 a x.2).trans ((congrArg (a • ·) ?_).trans (smul_zero a))
  exact (hA.2.1 [x] [] y.1 b y.2).trans ((congrArg (b • ·) h).trans (smul_zero b))

/-- The series `F` has the **exponent** `A`, a real quadratic function of marked variables over `ħ`:
it is `exp A` times a factor that carries few marked entries and, at order zero, none. -/
structure HasExponent (p : V.Point → Prop) (A F : List V.Point → StateRing) : Prop where
  mem : A ∈ formalFunctions V StateRing
  eq_zero : ∀ l, l.length ≠ 2 → A l = 0
  hasDegree : HasDegree 0 A
  real : ∀ x y, A [x, y] ∈ LinearMap.range actionCoeff
  unmarked : ∀ x y, ¬ p x → A [x, y] = 0
  factor : ∃ R ∈ formalFunctions V StateRing, HasShortLists p R ∧
    (∀ l, l ≠ [] → (∀ x ∈ l, p x) → PowerSeries.coeff 0 (R l) = 0) ∧ F = mul (exp A) R

/-- The exponent is even. -/
theorem HasExponent.twist_eq (h : HasExponent p A F) (b : ℤ) : twist b A = A :=
  twist_eq_self_of_hasDegree h.hasDegree b

/-- A substitution that keeps marked entries and the others. -/
theorem HasExponent.comap (h : HasExponent p A F) {L : GradedMap V' V 0}
    (hL : ∀ x, p' x → ∀ y ∈ L.apply x, p y) (hL' : ∀ x, ¬ p' x → ∀ y ∈ L.apply x, ¬ p y) :
    HasExponent p' (BVBFV.comap L A) (BVBFV.comap L F) where
  mem := comap_mem L h.mem
  eq_zero := comap_eq_zero_of_length L h.eq_zero
  hasDegree l hl := by
    rw [BVBFV.comap]
    refine List.sum_eq_zero fun a ha => ?_
    obtain ⟨k, hk, rfl⟩ := List.mem_map.1 ha
    exact h.hasDegree k (by rwa [listDegree_of_mem_choices L hk])
  real x y := by
    rw [comap_pair]
    refine list_sum_mem fun a ha => ?_
    obtain ⟨a, -, rfl⟩ := List.mem_map.1 ha
    refine list_sum_mem fun b hb => ?_
    obtain ⟨b, -, rfl⟩ := List.mem_map.1 hb
    exact h.real a b
  unmarked x y hx := by
    rw [comap_pair]
    refine List.sum_eq_zero fun a ha => ?_
    obtain ⟨a, ha', rfl⟩ := List.mem_map.1 ha
    refine List.sum_eq_zero fun b hb => ?_
    obtain ⟨b, -, rfl⟩ := List.mem_map.1 hb
    exact h.unmarked a b (hL' x hx a ha')
  factor := by
    obtain ⟨R, hR, hs, h0, rfl⟩ := h.factor
    refine ⟨_, comap_mem L hR, hs.comap hL, fun l hl hp => ?_, by
      rw [comap_mul, comap_exp L h.twist_eq]⟩
    rw [BVBFV.comap, map_list_sum, List.map_map]
    refine List.sum_eq_zero fun a ha => ?_
    obtain ⟨k, hk, rfl⟩ := List.mem_map.1 ha
    obtain ⟨hlen, hp'⟩ := marked_of_mem_choices L hL hp hk
    exact h0 k (fun e => hl (List.length_eq_zero_iff.1 (by rw [← hlen, e]; rfl))) hp'

section Lines

variable {G : GradedSpace.{0}} {m : ℕ} {de : Fin m → ℤ} {q : Matrix (Fin m) (Fin m) ℝ}

/-- Lines and marked parameters are marked. -/
def IsMarked (p : G.Point → Prop) : (G.prod (lineSpace de)).Point → Prop
  | ⟨Sum.inl i, v⟩ => p ⟨i, v⟩
  | ⟨Sum.inr _, _⟩ => True

theorem isMarked_of_isLine {p : G.Point → Prop} {x : (G.prod (lineSpace de)).Point}
    (hx : IsLine x) : IsMarked p x := by
  obtain ⟨i | r, v⟩ := x
  · cases hx
  · trivial

variable {p : (G.prod (lineSpace de)).Point → Prop}
  {A F g : List (G.prod (lineSpace de)).Point → StateRing}

/-- **The quadratic weight is the exponent on the lines.** -/
theorem HasExponent.apply_lines (h : HasExponent p A F) (hp : ∀ x, IsLine x → p x)
    (h0 : PowerSeries.coeff 0 (F []) ≠ 0)
    (hg : ∀ r s, PowerSeries.coeff 0 (g [unitLine de G r, unitLine de G s]) = 0)
    (hF : F = mul (exp (seriesQuadratic de q G)) g) (r s : Fin m) :
    A [unitLine de G r, unitLine de G s] = actionCoeff (q r s) := by
  obtain ⟨R, -, -, hR, hFR⟩ := h.factor
  obtain ⟨t, ht⟩ := h.real (unitLine de G r) (unitLine de G s)
  have e1 : F [] = R [] := by rw [hFR, mul_nil, exp_nil, one_mul]
  have e2 : F [] = g [] := by rw [hF, mul_nil, exp_nil, one_mul]
  have e3 := (congrFun hFR [unitLine de G r, unitLine de G s]).symm.trans (congrFun hF _)
  rw [mul_exp_pair fun a => h.eq_zero [a] (by simp),
    mul_exp_pair fun a => seriesQuadratic_eq_zero de _ _ [a] (by simp), ← e1, ← e2] at e3
  have e4 := congrArg (PowerSeries.coeff 0) e3
  rw [map_add, map_add, hg, hR _ (by simp) (by simpa using ⟨hp _ rfl, hp _ rfl⟩), add_zero,
    add_zero, ← ht, actionCoeff_apply] at e4
  rw [← ht, eq_of_coeff_mul_eq (u := q r s) h0 (e4.trans (by simp [seriesQuadratic]))]

variable (h : HasExponent p A F) (hp : ∀ x, IsLine x → p x)
  (h0 : PowerSeries.coeff 0 (F []) ≠ 0)
  (hq : ∀ r s, q r s = koszulSign ℝ (de r) (de s) * q s r ∧ (de r + de s ≠ 0 → q r s = 0))
  (hg : ∀ r s, PowerSeries.coeff 0 (g [unitLine de G r, unitLine de G s]) = 0)
  (hF : F = mul (exp (seriesQuadratic de q G)) g)

include h hp h0 hq hg hF

/-- Besides the weight nothing in the exponent couples lines. -/
theorem HasExponent.sub_apply_lines {x y : (G.prod (lineSpace de)).Point} (hx : IsLine x)
    (hy : IsLine y) : (A - seriesQuadratic de q G) [x, y] = 0 := by
  have key : ∀ r s : Fin m, (A - seriesQuadratic de q G) [unitLine de G r, unitLine de G s] = 0 :=
    fun r s => by
      rw [Pi.sub_apply, h.apply_lines hp h0 hg hF, actionCoeff_apply, sub_eq_zero]
      simp [seriesQuadratic]
  obtain ⟨i | r, u⟩ := x
  · cases hx
  obtain ⟨i | s, v⟩ := y
  · cases hy
  exact apply_pair_eq_zero (sub_mem h.mem (seriesQuadratic_mem fun r s => (hq r s).1)) (key r s)
    ⟨u, Sigma.ext rfl (heq_of_eq (@mul_one ℝ _ u).symm)⟩
    ⟨v, Sigma.ext rfl (heq_of_eq (@mul_one ℝ _ v).symm)⟩

omit hp h0 hg in
/-- **The factor that is averaged** is, up to the couplings of the lines, the factor of `F`. -/
theorem HasExponent.exists_factor : ∃ R ∈ formalFunctions _ StateRing, HasShortLists p R ∧
    (∀ l, l ≠ [] → (∀ x ∈ l, p x) → PowerSeries.coeff 0 (R l) = 0) ∧
      g = mul (exp (A - seriesQuadratic de q G)) R := by
  obtain ⟨R, hR, hs, hR0, hFR⟩ := h.factor
  refine ⟨R, hR, hs, hR0, ?_⟩
  have hdeg := fun r s => (hq r s).2
  rw [← mul_exp_neg_mul_exp (G := G) hdeg g, ← hF, hFR, ← mul_assoc', ← exp_add
    (twist_neg_seriesQuadratic hdeg) h.twist_eq, neg_add_eq_sub]

/-- It carries few lines. -/
theorem HasExponent.hasShortLists_lines : HasShortLists IsLine g := by
  obtain ⟨R, -, hs, -, rfl⟩ := h.exists_factor hq hF
  refine HasShortLists.mul (HasLeafBound.hasShortLists (w := fun _ => 1)
    (hasLeafBound_exp (fun _ => le_rfl) fun res l hres hl => ?_)) (hs.mono hp)
  by_cases h2 : (res ++ l).length = 2
  · rw [List.length_append] at h2
    obtain rfl : l = [] := List.length_eq_zero_iff.1 (by omega)
    obtain ⟨x, y, rfl⟩ := List.length_eq_two.1 h2
    exact h.sub_apply_lines hp h0 hq hg hF (hres x (by simp)) (hres y (by simp))
  · rw [Pi.sub_apply, h.eq_zero _ h2, seriesQuadratic_eq_zero de _ _ _ h2, sub_zero]

omit hp h0 hg in
/-- **If the lines are coupled to nothing else**, no list with a line counts at order zero. -/
theorem HasExponent.coeff_zero_eq_zero
    (hA : ∀ x y, IsLine x → (A - seriesQuadratic de q G) [x, y] = 0)
    {l : List (G.prod (lineSpace de)).Point} (hl : ∀ x ∈ l, p x) (hl' : ∃ x ∈ l, IsLine x) :
    PowerSeries.coeff 0 (g l) = 0 := by
  obtain ⟨R, -, -, hR, rfl⟩ := h.exists_factor hq hF
  have hD := sub_mem h.mem (seriesQuadratic_mem (G := G) fun r s => (hq r s).1)
  have hD0 : ∀ k, (∃ x ∈ k, IsLine x) → (A - seriesQuadratic de q G) k = 0 := fun k hk => by
    by_cases h2 : k.length = 2
    · obtain ⟨x, y, rfl⟩ := List.length_eq_two.1 h2
      obtain ⟨z, hz, hz'⟩ := hk
      rcases List.mem_pair.1 hz with rfl | rfl
      · exact hA _ _ hz'
      · exact (hD.2.2 [] [] x z).trans ((congrArg _ (hA z x hz')).trans (mul_zero _))
    · rw [Pi.sub_apply, h.eq_zero _ h2, seriesQuadratic_eq_zero de _ _ _ h2, sub_zero]
  rw [mul, map_list_sum, List.map_map]
  refine List.sum_eq_zero fun a ha => ?_
  obtain ⟨s, hs, rfl⟩ := List.mem_map.1 ha
  simp only [Function.comp_apply, PowerSeries.coeff_zero_eq_constantCoeff, map_mul]
  by_cases hs2 : s.2.1 = []
  · obtain ⟨x, hx, hx'⟩ := hl'
    rcases mem_or_mem_of_mem_splits hs hx with h1 | h1
    · rw [exp_eq_zero_of_marked hD0 _ ⟨x, h1, hx'⟩, map_zero, zero_mul, mul_zero]
    · rw [hs2] at h1
      cases h1
  · have h1 := hR _ hs2 fun x hx => hl x (mem_of_mem_splits_snd hs x hx)
    rw [PowerSeries.coeff_zero_eq_constantCoeff] at h1
    rw [h1, mul_zero, mul_zero]

end Lines

end FieldTheoryResults.BVBFV
