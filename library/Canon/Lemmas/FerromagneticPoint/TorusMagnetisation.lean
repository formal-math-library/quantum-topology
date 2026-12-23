/-
The magnetisation of the torus in terms of relative signs.
-/
import Canon.Lemmas.FerromagneticPoint.Degradation
import Canon.Lemmas.FurtherNotions.ToricCode.Magnetisation
import Canon.ToricCode.RandomBond.Magnetisation

/-!
# The magnetisation of the torus in terms of relative signs

On the Nishimori line the thermal state of the spins is the posterior of the spins that are seen
through noisy bonds.  So the mean correlation of two spins is `1 - 2 * e`, where `e` is the error of
their relative sign, and the mean squared magnetisation per site is the mean of these numbers over
all pairs.

## Main results

* `ComparisonTheorems.RandomBond.meanCorrelation_eq`: the mean correlation of two spins.
* `ComparisonTheorems.RandomBond.meanSquaredMagnetisation_eq`: the magnetisation on the Nishimori line.
* `ComparisonTheorems.RandomBond.meanSquaredMagnetisation_anti`: it decreases with the noise.
-/

open Finset TorusChain FurtherNotions.ToricCode

namespace ComparisonTheorems.RandomBond

variable {L : ℕ} [NeZero L]

/-- The bonds of the torus, named by a face and a direction. -/
def toEdgeEquiv (L : ℕ) : (ZMod L × ZMod L × Fin 2 → ZMod 2) ≃+ (Edge L → ZMod 2) where
  toFun := toEdge
  invFun z e := z ((e.1, e.2.1), e.2.2)
  map_add' _ _ := rfl

omit [NeZero L] in
/-- The bonds are only named in another way. -/
theorem toEdgeEquiv_apply (c : ZMod L × ZMod L × Fin 2 → ZMod 2) (e : Edge L) :
    toEdgeEquiv L c e = c (e.1.1, e.1.2, e.2) :=
  rfl

/-- The law of the wrong bonds on the torus. -/
theorem noise_eq_chainProb (p : ℝ) (c : ZMod L × ZMod L × Fin 2 → ZMod 2) :
    noise (fun _ => p) c = chainProb p (toEdgeEquiv L c) := by
  rw [chainProb_eq_prod, noise, ← Equiv.prod_comp (Equiv.prodAssoc (ZMod L) (ZMod L) (Fin 2))]
  refine prod_congr rfl fun e _ => ?_
  change (if toEdgeEquiv L c e = 0 then 1 - p else p) = _
  rcases (by decide : ∀ a : ZMod 2, a = 0 ∨ a = 1) (toEdgeEquiv L c e) with h | h <;> simp [h]

omit [NeZero L] in
/-- The bonds between different spins bound the set of faces with spin `1`. -/
theorem toEdgeEquiv_cut (x : Site L → ZMod 2) :
    toEdgeEquiv L (cut (ToricCode.edgeFaces L) x) = faceBoundary x := by
  ext ⟨⟨i, j⟩, b⟩
  revert b
  refine Fin.forall_fin_two.2 ⟨?_, ?_⟩ <;>
    simp [toEdgeEquiv_apply, cut_apply, ToricCode.edgeFaces, faceBoundary]

/-- The mean correlation of two spins in terms of the error of their relative sign. -/
theorem meanCorrelation_eq (p : ℝ) (f g : Site L) :
    meanCorrelation p f g = 1 - 2 * signError (ToricCode.edgeFaces L) (fun _ => p) f g := by
  have hs : ∀ x s g' : Site L → ZMod 2, ((if (x + g') f = (x + g') g then 1 else -1 : ℝ) *
      if (s + g') f = (s + g') g then 1 else -1) =
        (if x f = x g then 1 else -1) * if s f = s g then 1 else -1 := fun x s g' => by
    have h : ∀ a b c d u v : ZMod 2, ((a + u = b + v ↔ a = b) ∧ (c + u = d + v ↔ c = d)) ∨
        ((a + u = b + v ↔ ¬a = b) ∧ (c + u = d + v ↔ ¬c = d)) := by decide
    simp only [Pi.add_apply]
    rcases h (x f) (x g) (s f) (s g) (g' f) (g' g) with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩ <;>
      simp only [h₁, h₂]
    split_ifs <;> norm_num
  have hspin : ∀ a b : ZMod 2, spin (a + b) = if a = b then 1 else -1 := fun a b => by
    simp only [spin, CharTwo.add_eq_zero]
  rw [← pairMean_sign, pairMean_eq_sum hs, meanCorrelation]
  refine (Fintype.sum_equiv (toEdgeEquiv L).toEquiv _ _ fun c => ?_).symm
  simp only [noise_eq_chainProb, map_add, toEdgeEquiv_cut, spinSum, classWeight, hspin,
    Pi.zero_apply, if_true, one_mul]
  rfl

/-- **The magnetisation on the Nishimori line**: the mean squared magnetisation per site is the mean
over all pairs of spins of `1 - 2 * e`, where `e` is the error of their relative sign. -/
theorem meanSquaredMagnetisation_eq {p : ℝ} (h0 : 0 < p) (h1 : p < 1) :
    meanSquaredMagnetisation L (ToricCode.nishimoriCoupling p) p =
      (∑ f, ∑ g, (1 - 2 * signError (ToricCode.edgeFaces L) (fun _ => p) f g)) /
        ((L : ℝ) ^ 2) ^ 2 := by
  simp only [← meanCorrelation_eq]
  rw [← FurtherNotions.ToricCode.meanSquaredMagnetisation_eq h0 h1]
  refine congrArg (· / _) ((sum_congr rfl fun f _ => sum_comm).trans (sum_comm.trans ?_))
  exact sum_congr rfl fun c _ => by simp only [mul_sum]; rfl

/-- The magnetisation on the Nishimori line decreases as more bonds are negative. -/
theorem meanSquaredMagnetisation_anti {p q : ℝ} (h0 : 0 < p) (h : p ≤ q) (h1 : q ≤ 1 / 2) :
    meanSquaredMagnetisation L (ToricCode.nishimoriCoupling q) q ≤
      meanSquaredMagnetisation L (ToricCode.nishimoriCoupling p) p := by
  rw [meanSquaredMagnetisation_eq h0 (by linarith), meanSquaredMagnetisation_eq (by linarith)
    (by linarith)]
  refine div_le_div_of_nonneg_right (sum_le_sum fun f _ => sum_le_sum fun g _ => ?_) (by positivity)
  have := signError_mono (ToricCode.edgeFaces L) (fun _ => h0.le) (fun _ => h) (fun _ => h1) f g
  linarith

/-- The magnetisation on the Nishimori line does not change when all bonds are turned. -/
theorem meanSquaredMagnetisation_one_sub {p : ℝ} (h0 : 0 < p) (h1 : p < 1) :
    meanSquaredMagnetisation L (ToricCode.nishimoriCoupling (1 - p)) (1 - p) =
      meanSquaredMagnetisation L (ToricCode.nishimoriCoupling p) p := by
  rw [meanSquaredMagnetisation_eq h0 h1, meanSquaredMagnetisation_eq (by linarith) (by linarith)]
  simp only [signError_one_sub (ToricCode.edgeFaces L) fun _ => p]

end ComparisonTheorems.RandomBond
