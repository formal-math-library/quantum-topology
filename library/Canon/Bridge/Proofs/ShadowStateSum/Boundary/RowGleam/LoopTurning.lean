/-
The turns of a loop of maps of the circle seen at moving pairs of points.
-/
import Canon.Bridge.Proofs.ShadowStateSum.Boundary.CircleFamily
import Canon.Lemmas.Topology.LogChange

/-!
# Turns at moving pairs

A loop of maps of the circle of degree `σ` turns `n` times at a fixed point.  Cut the loop at
three stages and take at each a pair of points that stays, then moves to the next pair while the
stage stands still: twice `n` and `σ` times the turns of the moving pairs add up to the turns of
the images.

## Main definitions

* `Canon.ShadowRow.turnsAlong`: the turns of a curve in the circle from one parameter to another.

## Main results

* `Canon.ShadowRow.two_mul_turns_add`: the turns add up.
-/

noncomputable section

open Set Function Topology
open scoped Real

namespace Canon.ShadowRow

/-- The turns of `f` from the parameter `a` to `b`. -/
def turnsAlong (f : ℝ → Circle) (a b : ℝ) : ℝ :=
  (Complex.logChange fun t : unitInterval => (f (AffineMap.lineMap a b (t : ℝ)) : ℂ)).im / (2 * π)

/-- The turns are the change of a continuous number of turns. -/
theorem turnsAlong_eq {f : ℝ → Circle} {a b : ℝ} {L : ℝ → ℝ} (hL : ContinuousOn L (uIcc a b))
    (h : ∀ s ∈ uIcc a b, Circle.exp (2 * π * L s) = f s) : turnsAlong f a b = L b - L a := by
  have hm : ∀ t : unitInterval, AffineMap.lineMap a b (t : ℝ) ∈ uIcc a b := fun t =>
    segment_eq_uIcc a b ▸ lineMap_mem_segment ℝ a b t.2
  rw [turnsAlong, Complex.logChange_eq
    (ℓ := fun t : unitInterval => ((2 * π * L (AffineMap.lineMap a b (t : ℝ)) : ℝ) : ℂ) * Complex.I)]
  · simp
    field_simp
  · have hc : Continuous fun t : unitInterval => AffineMap.lineMap a b (t : ℝ) := by
      simp only [AffineMap.lineMap_apply_ring]
      fun_prop
    exact (Complex.continuous_ofReal.comp
      (continuous_const.mul (hL.comp_continuous hc hm))).mul continuous_const
  · intro t
    rw [← Circle.coe_exp, h _ (hm t)]

/-- A loop of maps of the circle of degree `σ`: the number of turns less `σ` times that of the
point, periodic in the point and growing by the turns round the loop. -/
theorem exists_degreeTurns {A : ℝ → Circle → Circle} (hA : Continuous (uncurry A))
    (hper : ∀ s w, A (s + 1) w = A s w) {σ : ℤ} {s₀ : ℝ} {g : Circle → ℝ} (hg : Continuous g)
    (h₀ : ∀ w, A s₀ w = w ^ σ * Circle.exp (2 * π * g w)) {w₀ : Circle} {n : ℤ} {φ : ℝ → ℝ}
    (hφ : Continuous φ) (hφe : ∀ s, Circle.exp (2 * π * φ s) = A s w₀)
    (hφp : ∀ s, φ (s + 1) = φ s + n) :
    ∃ F : ℝ → ℝ → ℝ, Continuous (uncurry F) ∧
      (∀ s u, Circle.exp (2 * π * ((σ : ℝ) * u + F s u)) = A s (Circle.exp (2 * π * u))) ∧
      (∀ s u, ∀ k : ℤ, F s (u + k) = F s u) ∧ ∀ s u, F (s + 1) u = F s u + n := by
  have hexp : Continuous fun u : ℝ => Circle.exp (2 * π * u) :=
    Circle.exp.continuous.comp (continuous_const.mul continuous_id)
  obtain ⟨F, hF, hFe⟩ := exists_turns (f := fun p : ℝ × ℝ =>
      A p.1 (Circle.exp (2 * π * p.2)) * Circle.exp (2 * π * (-(σ : ℝ) * p.2)))
    ((hA.comp (continuous_fst.prodMk (hexp.comp continuous_snd))).mul
      (hexp.comp (continuous_const.mul continuous_snd)))
  have hA' : ∀ s u, Circle.exp (2 * π * ((σ : ℝ) * u + F (s, u))) =
      A s (Circle.exp (2 * π * u)) := fun s u => by
    rw [mul_add, Circle.exp_add, hFe, mul_left_comm, ← Circle.exp_add,
      show 2 * π * ((σ : ℝ) * u) + 2 * π * (-(σ : ℝ) * u) = 0 by ring, Circle.exp_zero, mul_one]
  -- no change round the circle, as at the stage `s₀`
  have hperu : ∀ s u, F (s, u + 1) = F (s, u) := by
    intro s u
    have h1 : ∀ x : ℝ, Circle.exp (2 * π * (x + 1)) = Circle.exp (2 * π * x) := fun x => by
      rw [mul_add, mul_one, Circle.exp_add, Circle.exp_two_pi, mul_one]
    have key := sub_eq_sub_of_exp_turns_eq (X := ℝ × ℝ) (f := fun p => F (p.1, p.2 + 1)) (g := F)
      (hF.comp (continuous_fst.prodMk (continuous_snd.add continuous_const))) hF (fun p => by
        show Circle.exp _ = _
        rw [hFe, hFe (_, _), h1, show 2 * π * (-(σ : ℝ) * (p.2 + 1)) =
          2 * π * (-(σ : ℝ) * p.2) + 2 * π * ((-σ : ℤ) : ℝ) by push_cast; ring, Circle.exp_add,
          exp_turns_intCast, mul_one]) (s, u) (s₀, 0)
    have key₀ := sub_eq_sub_of_exp_turns_eq (X := ℝ) (f := fun x => F (s₀, x))
      (g := fun x => g (Circle.exp (2 * π * x))) (hF.comp (continuous_const.prodMk continuous_id))
      (hg.comp hexp) (fun x => by
        show Circle.exp _ = _
        rw [hFe, h₀, mul_right_comm, ← Circle.exp_zsmul, zsmul_eq_mul, ← Circle.exp_add,
          show (σ : ℝ) * (2 * π * x) + 2 * π * (-(σ : ℝ) * x) = 0 by ring, Circle.exp_zero,
          one_mul]) ((0 : ℝ) + 1) 0
    rw [h1] at key₀
    simp only at key
    linarith
  have hperk : ∀ s, ∀ k : ℤ, ∀ u, F (s, u + k) = F (s, u) := fun s k => by
    induction k using Int.induction_on with
    | zero => simp
    | succ i ih => intro u; rw [show u + ((i + 1 : ℤ) : ℝ) = u + (i : ℤ) + 1 by push_cast; ring,
        hperu, ih]
    | pred i ih => intro u; rw [← ih u, show u + ((-i : ℤ) : ℝ) = u + ((-i - 1 : ℤ) : ℝ) + 1 by
        push_cast; ring, hperu]
  refine ⟨fun s u => F (s, u), hF, hA', fun s u k => hperk s k u, fun s u => ?_⟩
  obtain ⟨u₀, rfl⟩ := exists_exp_turns w₀
  have hA1 : ∀ p : ℝ × ℝ, Circle.exp (2 * π * F (p.1 + 1, p.2)) = Circle.exp (2 * π * F p) :=
    fun p => by rw [hFe, hFe, hper]
  have key := sub_eq_sub_of_exp_turns_eq (X := ℝ × ℝ) (f := fun p => F (p.1 + 1, p.2)) (g := F)
    (hF.comp ((continuous_fst.add continuous_const).prodMk continuous_snd)) hF hA1 (s, u) (s, u₀)
  have key₀ := sub_eq_sub_of_exp_turns_eq (X := ℝ) (f := fun x => (σ : ℝ) * u₀ + F (x, u₀))
    (g := φ) (continuous_const.add (hF.comp (continuous_id.prodMk continuous_const))) hφ
    (fun x => by show Circle.exp _ = _; rw [hA', hφe]) (s + 1) s
  rw [hφp] at key₀
  simp only at key
  linarith

/-- **Turns at moving pairs.**  Between the stages `a k` and `a (k + 1)` the pair `x k · 0` stays;
at `a (k + 1)` it moves along `x k` to the pair of the next stage. -/
theorem two_mul_turns_add {A : ℝ → Circle → Circle} (hA : Continuous (uncurry A))
    (hper : ∀ s w, A (s + 1) w = A s w) {σ : ℤ} {s₀ : ℝ} {g : Circle → ℝ} (hg : Continuous g)
    (h₀ : ∀ w, A s₀ w = w ^ σ * Circle.exp (2 * π * g w)) {w₀ : Circle} {n : ℤ} {φ : ℝ → ℝ}
    (hφ : Continuous φ) (hφe : ∀ s, Circle.exp (2 * π * φ s) = A s w₀)
    (hφp : ∀ s, φ (s + 1) = φ s + n) {a : Fin 4 → ℝ} (ha : a 3 = a 0 + 1)
    {x : Fin 3 → Fin 2 → ℝ → Circle} (hx : ∀ k i, ContinuousOn (x k i) (Icc 0 1))
    (hnext : ∀ k, ∃ π' : Equiv.Perm (Fin 2), ∀ i, x k i 1 = x (k + 1) (π' i) 0) :
    2 * (n : ℝ) + σ * ∑ k, turnsAlong (fun τ => x k 0 τ * x k 1 τ) 0 1 =
      ∑ k, (turnsAlong (fun s => A s (x k 0 0) * A s (x k 1 0)) (a k.castSucc) (a k.succ) +
        turnsAlong (fun τ => A (a k.succ) (x k 0 τ) * A (a k.succ) (x k 1 τ)) 0 1) := by
  obtain ⟨F, hF, hFe, hFk, hFn⟩ := exists_degreeTurns hA hper hg h₀ hφ hφe hφp
  have hlift : ∀ k i, ∃ u : ℝ → ℝ, Continuous u ∧
      ∀ τ ∈ Icc (0 : ℝ) 1, Circle.exp (2 * π * u τ) = x k i τ := fun k i => by
    obtain ⟨u, hu, hue⟩ := exists_turns
      (f := fun τ : ℝ => IccExtend (zero_le_one' ℝ) ((Icc (0 : ℝ) 1).domRestrict (x k i)) τ)
      (hx k i).domRestrict.Icc_extend'
    exact ⟨u, hu, fun τ hτ => by rw [hue, IccExtend_of_mem _ _ hτ]; rfl⟩
  choose u hu hue using hlift
  have he : ∀ p q : ℝ, Circle.exp (2 * π * (p + q)) =
      Circle.exp (2 * π * p) * Circle.exp (2 * π * q) := fun p q => by
    rw [mul_add, Circle.exp_add]
  have h01 : uIcc (0 : ℝ) 1 = Icc 0 1 := uIcc_of_le zero_le_one
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  have hθ : ∀ k, turnsAlong (fun τ => x k 0 τ * x k 1 τ) 0 1 =
      (u k 0 1 + u k 1 1) - (u k 0 0 + u k 1 0) := fun k =>
    turnsAlong_eq (L := fun τ => u k 0 τ + u k 1 τ) ((hu k 0).add (hu k 1)).continuousOn
      fun τ hτ => by rw [he, hue k 0 τ (h01 ▸ hτ), hue k 1 τ (h01 ▸ hτ)]
  have hfix : ∀ k, turnsAlong (fun s => A s (x k 0 0) * A s (x k 1 0)) (a k.castSucc) (a k.succ) =
      ∑ i, (F (a k.succ) (u k i 0) - F (a k.castSucc) (u k i 0)) := fun k => by
    rw [turnsAlong_eq (L := fun s => ((σ : ℝ) * u k 0 0 + F s (u k 0 0)) +
      ((σ : ℝ) * u k 1 0 + F s (u k 1 0))) ?_ fun s _ => by
        rw [he, hFe, hFe, hue k 0 0 h0, hue k 1 0 h0], Fin.sum_univ_two]
    · ring
    · exact ((continuous_const.add (hF.comp (continuous_id.prodMk continuous_const))).add
        (continuous_const.add (hF.comp (continuous_id.prodMk continuous_const)))).continuousOn
  have hmove : ∀ k, turnsAlong (fun τ => A (a k.succ) (x k 0 τ) * A (a k.succ) (x k 1 τ)) 0 1 =
      ∑ i, ((σ : ℝ) * u k i 1 + F (a k.succ) (u k i 1) -
        ((σ : ℝ) * u k i 0 + F (a k.succ) (u k i 0))) := fun k => by
    rw [turnsAlong_eq (L := fun τ => ((σ : ℝ) * u k 0 τ + F (a k.succ) (u k 0 τ)) +
      ((σ : ℝ) * u k 1 τ + F (a k.succ) (u k 1 τ))) ?_ fun τ hτ => by
        rw [he, hFe, hFe, hue k 0 τ (h01 ▸ hτ), hue k 1 τ (h01 ▸ hτ)], Fin.sum_univ_two]
    · ring
    · exact (((continuous_const.mul (hu k 0)).add
        (hF.comp (continuous_const.prodMk (hu k 0)))).add ((continuous_const.mul (hu k 1)).add
        (hF.comp (continuous_const.prodMk (hu k 1))))).continuousOn
  have htele : ∀ k, ∑ i, F (a k.succ) (u k i 1) =
      ∑ i, F (a k.succ) (u (k + 1) i 0) := fun k => by
    obtain ⟨π', hπ⟩ := hnext k
    rw [← Equiv.sum_comp π' fun i => F (a k.succ) (u (k + 1) i 0)]
    refine Finset.sum_congr rfl fun i _ => ?_
    obtain ⟨m, hm⟩ := exists_int_of_exp_turns_eq ((hue k i 1 (right_mem_Icc.2 zero_le_one)).trans
      ((hπ i).trans (hue (k + 1) (π' i) 0 h0).symm))
    rw [hm, hFk]
  simp only [hθ, hfix, hmove, Fin.sum_univ_three, Fin.sum_univ_two]
  have e0 := htele 0
  have e1 := htele 1
  have e2 := htele 2
  simp only [Fin.sum_univ_two, show (0 : Fin 3) + 1 = 1 from rfl, show (1 : Fin 3) + 1 = 2 from rfl,
    show (2 : Fin 3) + 1 = 0 from rfl, show (0 : Fin 3).succ = (1 : Fin 4) from rfl,
    show (1 : Fin 3).succ = (2 : Fin 4) from rfl, show (2 : Fin 3).succ = (3 : Fin 4) from rfl]
    at e0 e1 e2
  simp only [show (0 : Fin 3).castSucc = (0 : Fin 4) from rfl,
    show (1 : Fin 3).castSucc = (1 : Fin 4) from rfl, show (2 : Fin 3).castSucc = (2 : Fin 4) from rfl,
    show (0 : Fin 3).succ = (1 : Fin 4) from rfl,
    show (1 : Fin 3).succ = (2 : Fin 4) from rfl, show (2 : Fin 3).succ = (3 : Fin 4) from rfl]
  simp only [ha, hFn] at e2
  simp only [ha, hFn]
  linear_combination -e0 - e1 - e2

end Canon.ShadowRow

end
