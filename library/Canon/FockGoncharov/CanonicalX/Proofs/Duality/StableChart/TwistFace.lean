import Canon.FockGoncharov.CanonicalX.Proofs.Duality.StableChart.Twist

/-!
# Repeated periods on the exponents of largest weight

Repeating the period of a point with one leg moves every exponent along the leg vector by a
multiple, as large as wished, of its value at the point, and fixes the points compatible with it.
So the exponents of a good function of largest weight at a sum of such points keep their
coefficients and are moved in the same way.

## Main statements

* `OneLeg.exists_twist_pow`: the repeated period.
* `OneLeg.exists_twist_top`: the exponents of largest weight after it.
-/

namespace ConjectureProofs.FGDuality.StableChart

open FockGoncharov FockGoncharov.TrivalentRibbonGraph AtomicX

variable {E : Type*} [DecidableEq E] [Fintype E] {Γ : TrivalentRibbonGraph E} {a : E → ℤ}
  {l : E × Bool} {M : ℤ}

/-- A point compatible with the point with one leg has pairing zero with the leg vector. -/
theorem OneLeg.pairing_legVector (h : OneLeg Γ a l M) {b : E → ℤ} (hb : Compatible Γ a b) :
    pairing b (legVector Γ l) = 0 := by
  rw [legVector, pairing_sub_right, pairing_single, pairing_single,
    h.apply_eq hb.symm.pairing_eq, sub_self]

/-- **The repeated period**: it is positive, gives back the graph, fixes the compatible points
and moves an exponent by at least `B` times its value at the point along the leg vector. -/
theorem OneLeg.exists_twist_pow (h : OneLeg Γ a l M) (ha : HasNonnegCorners Γ a)
    (hrig : ∀ x : E → ℤ, (∀ e, a e = 0 → x e = 0) → shear Γ x = 0 → x = 0) (B : ℕ) :
    ∃ (u : List E) (e : ℤ), (B : ℤ) ≤ e ∧ PosWord Γ a u ∧ flips Γ u = Γ ∧
      (∀ b, Compatible Γ a b → tropAChart Γ b u = b) ∧
      ∀ m, afterChart Γ m u = m + (e * pairing a m) • legVector Γ l := by
  obtain ⟨w, hw, hfl, hfix, c, hc, hmove⟩ := h.exists_twist ha hrig
  have hfixT : ∀ b, Compatible Γ a b → tropAChart Γ b w = b := fun b hb => by
    obtain ⟨-, h2, -⟩ := posWord_sum (c := fun _ : Bool => (1 : ℤ)) (fun _ => zero_le_one)
      (i₀ := true) one_pos w (g := fun i => cond i a b)
      (fun i => by cases i; exacts [hb, compatible_self Γ a]) hw
    exact (h2 false).trans (hfix b hb.symm.pairing_eq)
  have hperp := h.pairing_legVector (compatible_self Γ a)
  have hK : ∀ K : ℕ, ∃ u : List E, PosWord Γ a u ∧ flips Γ u = Γ ∧
      (∀ b, Compatible Γ a b → tropAChart Γ b u = b) ∧
      ∀ m, ∃ φ : ℤ, M * φ = K * c * pairing a m ∧
        afterChart Γ m u = m + φ • legVector Γ l := by
    intro K
    induction K with
    | zero =>
      exact ⟨[], trivial, rfl, fun _ _ => rfl, fun m => ⟨0, by simp, by simp [afterChart]⟩⟩
    | succ K ih =>
      obtain ⟨u, hu, hflu, hfixu, hmoveu⟩ := ih
      refine ⟨w ++ u, ?_, by rw [flips_append, hfl, hflu], fun b hb => ?_, fun m => ?_⟩
      · rw [posWord_append, hfl, hfixT a (compatible_self Γ a)]
        exact ⟨hw, hu⟩
      · rw [tropAChart_append, hfl, hfixT b hb, hfixu b hb]
      · obtain ⟨φ, hφ, e1⟩ := hmove m
        obtain ⟨ψ, hψ, e2⟩ := hmoveu (m + φ • legVector Γ l)
        rw [pairing_add_right, pairing_smul_right, hperp, mul_zero, add_zero] at hψ
        refine ⟨φ + ψ, ?_, by rw [afterChart_append, hfl, e1, e2, add_smul, add_assoc]⟩
        push_cast
        linarith
  have hM := h.pos
  obtain ⟨u, hu, hflu, hfixu, hmoveu⟩ := hK (M.toNat * B)
  refine ⟨u, B * c, le_mul_of_one_le_right (by positivity) hc, hu, hflu, hfixu, fun m => ?_⟩
  obtain ⟨φ, hφ, e⟩ := hmoveu m
  rw [e]
  congr 2
  refine mul_left_cancel₀ hM.ne' ?_
  rw [hφ]
  push_cast
  rw [Int.toNat_of_nonneg hM.le]
  ring

/-- **The exponents of largest weight after repeated periods**: at a sum of compatible points with
a positive coefficient at the point with one leg the largest weight stays, and an exponent of
that weight has the coefficient of the exponent moved back. -/
theorem OneLeg.exists_twist_top {Γ : TrivalentRibbonGraph E}
    {f : FractionRing (MvPolynomial E ℤ)} (hf : f ∈ goodLaurent (aAtlas Γ)) {w : List E}
    {P : LPoly E} (hP : evalLP (aAtlas Γ w) P = f) {ι : Type*} [Fintype ι]
    {g : ι → E → ℤ} {i₀ : ι} (hg : ∀ i, Compatible (flips Γ w) (g i₀) (g i))
    (h : OneLeg (flips Γ w) (g i₀) l M) (ha : HasNonnegCorners (flips Γ w) (g i₀))
    (hrig : ∀ x : E → ℤ, (∀ e, g i₀ e = 0 → x e = 0) → shear (flips Γ w) x = 0 → x = 0) (B : ℕ) :
    ∃ (u : List E) (e : ℤ), (B : ℤ) ≤ e ∧ flips (flips Γ w) u = flips Γ w ∧
      (∀ b, Compatible (flips Γ w) (g i₀) b → tropAChart (flips Γ w) b u = b) ∧
      ∀ (c : ι → ℤ), (∀ i, 0 ≤ c i) → 0 < c i₀ → ∀ t : ℤ,
        (∀ m ∈ P.coeff.support, pairing (∑ i, c i • g i) m ≤ t) →
        ∀ Q : LPoly E, evalLP (aAtlas Γ (w ++ u)) Q = f →
          (∀ n ∈ Q.coeff.support, pairing (∑ i, c i • g i) n ≤ t) ∧
          ∀ n, pairing (∑ i, c i • g i) n = t →
            Q.coeff n =
              P.coeff (n - (e * pairing (g i₀) n) • legVector (flips Γ w) l) := by
  obtain ⟨u, e, he, hu, hfl, hfix, hmove⟩ := h.exists_twist_pow ha hrig B
  refine ⟨u, e, he, hfl, hfix, fun c hc h₀ t ht Q hQ => ?_⟩
  obtain ⟨hv, -, hsum⟩ := posWord_sum hc h₀ u hg hu
  have hfixv : tropAChart (flips Γ w) (∑ i, c i • g i) u = ∑ i, c i • g i :=
    hsum.trans (Finset.sum_congr rfl fun i _ => by rw [hfix _ (hg i)])
  refine ⟨fun n hn => ?_, fun n hn => ?_⟩
  · rw [← hfixv]
    exact (forall_pairing_le_aAtlas Γ hf hP hQ).1 ht n hn
  have hsum0 : pairing (∑ i, c i • g i) (legVector (flips Γ w) l) = 0 := by
    have : pairing (∑ i, c i • g i) (legVector (flips Γ w) l) =
        ∑ i, c i * pairing (g i) (legVector (flips Γ w) l) := by
      simp only [pairing, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_mul,
        Finset.mul_sum, mul_assoc]
      exact Finset.sum_comm
    rw [this]
    exact Finset.sum_eq_zero fun i _ => by rw [h.pairing_legVector (hg i), mul_zero]
  have hperp := h.pairing_legVector (compatible_self _ (g i₀))
  have hback : afterChart (flips Γ w)
      (n - (e * pairing (g i₀) n) • legVector (flips Γ w) l) u = n := by
    rw [hmove, pairing_sub_right, pairing_smul_right, hperp, mul_zero, sub_zero, sub_add_cancel]
  have hpair : pairing (∑ i, c i • g i)
      (n - (e * pairing (g i₀) n) • legVector (flips Γ w) l) = t := by
    rw [pairing_sub_right, pairing_smul_right, hsum0, mul_zero, sub_zero, hn]
  have := coeff_afterChart Γ hf hP hQ hv ht hpair
  rwa [hback] at this

end ConjectureProofs.FGDuality.StableChart
