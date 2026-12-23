/-
The change of the argument along a diagonal from squares, and along an inner circle from sectors.
-/
import Canon.Lemmas.BorderedFloer.Strips.Adjunction.ArgChange

/-!
# Squares below a diagonal and sectors below a circle

The change along the diagonal of a subdivided square is that along two sides of the square, the
defects of the diagonal cells, and less the loops of the cells below the diagonal.  The change
along an inner circle is the sum over sectors of the change between the ends of their outer arcs.

## Main results

* `BorderedFloer.Strips.Adjunction.staircase`: the sum over the cells.
* `BorderedFloer.Strips.Adjunction.diagonal_change`: the same for changes of the argument.
* `BorderedFloer.Strips.Adjunction.inner_change`: the change along an inner arc.
-/

open Set Complex ContinuousLog
open scoped Real

noncomputable section

namespace BorderedFloer.Strips.Adjunction

/-- The cells below a diagonal, summed. -/
theorem staircase (n : ℕ) (h v c : ℕ → ℕ → ℝ)
    (hc : ∀ i < n, ∀ j < i, c i j = h i j + v (i + 1) j - v i j - h i (j + 1)) :
    ∑ i ∈ Finset.range n, (h i i + v (i + 1) i) =
      (∑ i ∈ Finset.range n, h i 0) + (∑ j ∈ Finset.range n, v n j) -
        ∑ i ∈ Finset.range n, ∑ j ∈ Finset.range i, c i j := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hrow : ∀ m ≤ n, ∑ j ∈ Finset.range m, v (n + 1) j =
        (∑ j ∈ Finset.range m, v n j) + (∑ j ∈ Finset.range m, c n j) + h n m - h n 0 := by
      intro m hm
      induction m with
      | zero => simp
      | succ m ihm =>
        rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, ihm (by omega)]
        linarith [hc n n.lt_succ_self m (by omega)]
    have := ih fun i hi => hc i (by omega)
    have := hrow n le_rfl
    simp only [Finset.sum_range_succ]
    linarith

/-- Changes add over a subdivided interval. -/
theorem argChange_sum {f : ℝ → ℂ} {τ : ℕ → ℝ} {x : ℕ → ℝ} {n : ℕ}
    (hτ : ∀ i < n, τ i ≤ τ (i + 1)) (h0 : f (τ 0) ≠ 0)
    (h : ∀ i < n, HasArgChange f (τ i) (τ (i + 1)) (x i)) :
    HasArgChange f (τ 0) (τ n) (∑ i ∈ Finset.range n, x i) := by
  have hle : ∀ m ≤ n, τ 0 ≤ τ m := fun m hm => by
    induction m with
    | zero => rfl
    | succ m ih => exact (ih (by omega)).trans (hτ m (by omega))
  induction n with
  | zero =>
    exact ⟨fun _ => log (f (τ 0)), continuousOn_const, fun t ht => by
      rw [exp_log h0, show t = τ 0 from le_antisymm ht.2 ht.1], by simp⟩
  | succ m ih =>
    rw [Finset.sum_range_succ]
    exact (ih (fun i hi => hτ i (by omega)) (fun i hi => h i (by omega))
      fun i hi => hle i (by omega)).append (hle m m.le_succ) (hτ m m.lt_succ_self)
        (h m m.lt_succ_self)

/-- The linear parameter of a subdivision point. -/
theorem tau_le {τ : ℕ → ℝ} {n i j : ℕ} (hτ : ∀ i < n, τ i ≤ τ (i + 1)) (hij : i ≤ j) (hj : j ≤ n) :
    τ i ≤ τ j := by
  induction j, hij using Nat.le_induction with
  | base => rfl
  | succ j hij ih => exact (ih (by omega)).trans (hτ j (by omega))

/-- **The diagonal of a subdivided square.**  For a function of two times with given changes on the
sides of the cells, the changes along the diagonal cells add up to the two sides of the square, the
defects of the diagonal cells, less the loops below. -/
theorem diagonal_change {G : ℝ → ℝ → ℂ} {τ : ℕ → ℝ} {n : ℕ} {d D : ℕ → ℝ} {c : ℕ → ℕ → ℝ}
    {H V : ℝ} (hτ : ∀ i < n, τ i ≤ τ (i + 1))
    (hD : ∀ i < n, ∃ h v, HasArgChange (fun t => G t (τ i)) (τ i) (τ (i + 1)) h ∧
      HasArgChange (fun t => G (τ (i + 1)) t) (τ i) (τ (i + 1)) v ∧ d i = h + v + D i)
    (hc : ∀ i < n, ∀ j < i, ∃ h₀ h₁ v₀ v₁,
      HasArgChange (fun t => G t (τ j)) (τ i) (τ (i + 1)) h₀ ∧
      HasArgChange (fun t => G t (τ (j + 1))) (τ i) (τ (i + 1)) h₁ ∧
      HasArgChange (fun t => G (τ i) t) (τ j) (τ (j + 1)) v₀ ∧
      HasArgChange (fun t => G (τ (i + 1)) t) (τ j) (τ (j + 1)) v₁ ∧
      c i j = h₀ + v₁ - v₀ - h₁)
    (hH : HasArgChange (fun t => G t (τ 0)) (τ 0) (τ n) H)
    (hV : HasArgChange (fun t => G (τ n) t) (τ 0) (τ n) V) :
    ∑ i ∈ Finset.range n, d i = H + V + (∑ i ∈ Finset.range n, D i) -
      ∑ i ∈ Finset.range n, ∑ j ∈ Finset.range i, c i j := by
  classical
  set h : ℕ → ℕ → ℝ := fun i j =>
    if e : ∃ x, HasArgChange (fun t => G t (τ j)) (τ i) (τ (i + 1)) x then e.choose else 0
  set v : ℕ → ℕ → ℝ := fun i j =>
    if e : ∃ x, HasArgChange (fun t => G (τ i) t) (τ j) (τ (j + 1)) x then e.choose else 0
  have hh : ∀ {i j x}, i < n → HasArgChange (fun t => G t (τ j)) (τ i) (τ (i + 1)) x →
      h i j = x := fun {i j x} hi hx => by
    have e : ∃ y, HasArgChange (fun t => G t (τ j)) (τ i) (τ (i + 1)) y := ⟨x, hx⟩
    rw [show h i j = e.choose from dif_pos e]
    exact e.choose_spec.unique (hτ i hi) hx
  have hv : ∀ {i j x}, j < n → HasArgChange (fun t => G (τ i) t) (τ j) (τ (j + 1)) x →
      v i j = x := fun {i j x} hj hx => by
    have e : ∃ y, HasArgChange (fun t => G (τ i) t) (τ j) (τ (j + 1)) y := ⟨x, hx⟩
    rw [show v i j = e.choose from dif_pos e]
    exact e.choose_spec.unique (hτ j hj) hx
  have hd : ∀ i < n, d i = h i i + v (i + 1) i + D i := fun i hi => by
    obtain ⟨a, b, ha, hb, e⟩ := hD i hi
    rw [hh hi ha, hv hi hb, e]
  have hc' : ∀ i < n, ∀ j < i, c i j = h i j + v (i + 1) j - v i j - h i (j + 1) :=
    fun i hi j hj => by
      obtain ⟨a, b, a', b', ha, hb, ha', hb', e⟩ := hc i hi j hj
      rw [hh hi ha, hh hi hb, hv (by omega) ha', hv (by omega) hb', e]
  have h0n : τ 0 ≤ τ n := tau_le hτ (Nat.zero_le n) le_rfl
  have sides : ∀ i < n, Icc (τ i) (τ (i + 1)) ⊆ Icc (τ 0) (τ n) := fun i hi =>
    Icc_subset_Icc (tau_le hτ (Nat.zero_le i) hi.le) (tau_le hτ hi le_rfl)
  have sub : ∀ {f : ℝ → ℂ} {X : ℝ}, HasArgChange f (τ 0) (τ n) X → ∀ i < n,
      ∃ y, HasArgChange f (τ i) (τ (i + 1)) y := fun {f X} hf i hi => by
    obtain ⟨L, hL, he, -⟩ := hf
    exact ⟨_, L, hL.mono (sides i hi), fun t ht => he t (sides i hi ht), rfl⟩
  have eH : H = ∑ i ∈ Finset.range n, h i 0 := hH.unique h0n
    (argChange_sum (f := fun t => G t (τ 0)) hτ (hH.ne_zero (left_mem_Icc.2 h0n)) fun i hi => by
      obtain ⟨y, hy⟩ := sub hH i hi
      rwa [hh hi hy])
  have eV : V = ∑ j ∈ Finset.range n, v n j := hV.unique h0n
    (argChange_sum (f := fun t => G (τ n) t) hτ (hV.ne_zero (left_mem_Icc.2 h0n)) fun i hi => by
      obtain ⟨y, hy⟩ := sub hV i hi
      rwa [hv hi hy])
  rw [Finset.sum_congr rfl fun i hi => hd i (Finset.mem_range.1 hi), Finset.sum_add_distrib,
    staircase n h v c hc', eH, eV]
  ring

/-- **An inner arc.**  If `F` has a logarithm on a set containing the two radial sides and the
inner arc of a sector, the change along the inner arc is the change between the outer ends,
corrected by the two radial sides. -/
theorem inner_change {F : ℂ → ℂ} {L : ℂ → ℂ} {S : Set ℂ} {ρ a b x r₀ r₁ : ℝ}
    (hρ : ρ ≤ 1) (hab : a ≤ b) (hL : ContinuousOn L S) (he : ∀ z ∈ S, F z = exp (L z))
    (hrad : ∀ t ∈ Icc ρ 1, (t : ℂ) * exp (a * I) ∈ S ∧ (t : ℂ) * exp (b * I) ∈ S)
    (harc : ∀ t ∈ Icc a b, (ρ : ℂ) * exp (t * I) ∈ S)
    (h₀ : HasArgChange (fun t => F ((t : ℂ) * exp (a * I))) ρ 1 r₀)
    (h₁ : HasArgChange (fun t => F ((t : ℂ) * exp (b * I))) ρ 1 r₁)
    (hx : HasArgChange (fun t => F ((ρ : ℂ) * exp (t * I))) a b x) :
    x = r₀ - r₁ + ((L (exp (b * I))).im - (L (exp (a * I))).im) := by
  have e₀ := h₀.unique hρ (argChange_of_log hL he (γ := fun t : ℝ => (t : ℂ) * exp (a * I))
    (by fun_prop) fun t ht => (hrad t ht).1)
  have e₁ := h₁.unique hρ (argChange_of_log hL he (γ := fun t : ℝ => (t : ℂ) * exp (b * I))
    (by fun_prop) fun t ht => (hrad t ht).2)
  have ex := hx.unique hab (argChange_of_log hL he (γ := fun t : ℝ => (ρ : ℂ) * exp (t * I))
    (by fun_prop) harc)
  simp only [ofReal_one, one_mul] at e₀ e₁
  linarith

end BorderedFloer.Strips.Adjunction
