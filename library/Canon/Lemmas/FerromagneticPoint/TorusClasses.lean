/-
The walls around the torus.
-/
import Canon.Lemmas.FerromagneticPoint.TorusMagnetisation
import Canon.Lemmas.FerromagneticPoint.Witness

/-!
# The walls around the torus

The spins on the faces of the torus may obey periodic or antiperiodic boundary conditions in the two
directions.  When the four choices are equally likely, the posterior given noisy bonds tells them
apart if and only if the walls around the torus are dear.

## Main definitions

* `ComparisonTheorems.RandomBond.torusCut`: the bonds with different spins at their ends, for given
  boundary conditions.
* `ComparisonTheorems.RandomBond.wallError`: the error of the boundary conditions.

## Main results

* `ComparisonTheorems.RandomBond.wallError_mono`: the error grows with the noise.
* `ComparisonTheorems.RandomBond.sum_unclear_le_wallError`,
  `ComparisonTheorems.RandomBond.wallError_le_sum_unclear`: the error is small if and only if the weight
  of one class dominates.
-/

open Finset TorusChain

namespace ComparisonTheorems.RandomBond

/-- The bonds that are turned by the boundary conditions `k`: the bonds `(x, 0, 0)` if `k 0 = 1`,
and the bonds `(0, y, 1)` if `k 1 = 1`. -/
def seamBonds (L : ℕ) (k : Fin 2 → ZMod 2) (e : ZMod L × ZMod L × Fin 2) : ZMod 2 :=
  if ![e.2.1, e.1] e.2.2 = 0 then k e.2.2 else 0

/-- The bonds of the torus with different spins at their ends, when the spins `x.1` on the faces
obey the boundary conditions `x.2`. -/
def torusCut (L : ℕ) :
    (ZMod L × ZMod L → ZMod 2) × (Fin 2 → ZMod 2) →+ (ZMod L × ZMod L × Fin 2 → ZMod 2) where
  toFun x := cut (ToricCode.edgeFaces L) x.1 + seamBonds L x.2
  map_zero' := by ext e; simp [seamBonds]
  map_add' x y := by
    have h : seamBonds L (x.2 + y.2) = seamBonds L x.2 + seamBonds L y.2 := by
      ext e
      simp only [seamBonds, Pi.add_apply]
      split_ifs <;> simp
    rw [Prod.fst_add, Prod.snd_add, map_add, h, add_add_add_comm]

/-- The bonds between different spins in terms of boundaries of sets of faces. -/
theorem toEdgeEquiv_torusCut {L : ℕ} (x : (ZMod L × ZMod L → ZMod 2) × (Fin 2 → ZMod 2)) :
    toEdgeEquiv L (torusCut L x) = faceBoundary x.1 + rep x.2 := by
  rw [← toEdgeEquiv_cut]
  exact map_add _ _ _

variable {L : ℕ} [NeZero L] {p : ℝ}

/-- The probability that a sample of the posterior has wrong boundary conditions. -/
noncomputable def wallError (L : ℕ) [NeZero L] (p : ℝ) : ℝ :=
  pairProb (noise fun _ => p) (torusCut L) fun x s => x.2 ≠ s.2

/-- The error of the boundary conditions in terms of the weights of the four classes. -/
theorem wallError_eq (p : ℝ) :
    wallError L p = ∑ z : Edge L → ZMod 2, chainProb p z *
      ((∑ k with k ≠ 0, classWeight p (z + rep k)) /
        (classWeight p z + ∑ k with k ≠ 0, classWeight p (z + rep k))) := by
  classical
  have h : ∀ (z : Edge L → ZMod 2) (F : (Fin 2 → ZMod 2) → ℝ),
      ∑ s : (Site L → ZMod 2) × (Fin 2 → ZMod 2),
        chainProb p (z + (faceBoundary s.1 + rep s.2)) * F s.2 =
          ∑ k, classWeight p (z + rep k) * F k :=
    fun z F => by
      rw [Fintype.sum_prod_type, sum_comm]
      refine sum_congr rfl fun k _ => ?_
      rw [classWeight, sum_mul]
      exact sum_congr rfl fun x _ => congrArg (chainProb p · * F k)
        ((congrArg (z + ·) (add_comm _ _)).trans (add_assoc _ _ _).symm)
  have h0 : ∀ z : Edge L → ZMod 2, ∑ k, classWeight p (z + rep k) =
      classWeight p z + ∑ k with k ≠ 0, classWeight p (z + rep k) := fun z => by
    rw [← add_sum_erase _ _ (mem_univ 0), filter_ne']
    congr 2
    ext e
    simp [rep]
  rw [wallError, pairProb, pairMean_eq_sum fun x s g => by simp]
  refine Fintype.sum_equiv (toEdgeEquiv L).toEquiv _ _ fun c => ?_
  have h₁ := h (toEdgeEquiv L c) fun _ => 1
  have h₂ := h (toEdgeEquiv L c) fun k => if k ≠ 0 then 1 else 0
  simp only [mul_ite, mul_one, mul_zero] at h₁ h₂
  simp only [noise_eq_chainProb, map_add, toEdgeEquiv_torusCut, h₁, Prod.snd_zero,
    ne_comm (a := (0 : Fin 2 → ZMod 2)), sum_filter, mul_ite, mul_one, mul_zero, h₂]
  rw [h0, sum_filter]
  rfl

open scoped Classical in
/-- If the boundary conditions are mostly read off correctly, then the weight of one class mostly
dominates. -/
theorem sum_unclear_le_wallError (h0 : 0 < p) (h1 : p < 1) (M : ℝ) :
    ∑ z : Edge L → ZMod 2 with Unclear p M z, chainProb p z ≤ (1 + Real.exp M) * wallError L p := by
  have hA := classWeight_pos (L := L) h0 h1
  rw [wallError_eq, mul_sum, sum_filter]
  refine sum_le_sum fun z _ => ?_
  have hz : 0 ≤ chainProb p z := EdgeTrail.chainWeight_nonneg h0.le h1.le _
  have hle : ∀ k ≠ 0, classWeight p (z + rep k) ≤ ∑ k with k ≠ 0, classWeight p (z + rep k) :=
    fun k hk => single_le_sum (f := fun k => classWeight p (z + rep k)) (fun j _ => (hA _).le)
      (by simpa using hk)
  have hS : 0 ≤ ∑ k with k ≠ 0, classWeight p (z + rep k) := sum_nonneg fun k _ => (hA _).le
  generalize ∑ k with k ≠ 0, classWeight p (z + rep k) = S at *
  have hz' := hA z
  have hM := Real.exp_pos M
  rw [mul_left_comm]
  split_ifs with h
  · obtain ⟨k, hk, h⟩ := h
    refine le_mul_of_one_le_right hz ?_
    rw [mul_div_assoc', one_le_div (by linarith)]
    nlinarith [hle k hk]
  · exact mul_nonneg hz (mul_nonneg (by linarith) (div_nonneg hS (by linarith)))

open scoped Classical in
/-- If the weight of one class mostly dominates, then the boundary conditions are mostly read off
correctly. -/
theorem wallError_le_sum_unclear (h0 : 0 < p) (h1 : p < 1) (M : ℝ) :
    wallError L p ≤
      ∑ z : Edge L → ZMod 2 with Unclear p M z, chainProb p z + 3 * Real.exp (-M) := by
  have hA := classWeight_pos (L := L) h0 h1
  have h3 : 3 * Real.exp (-M) = ∑ z : Edge L → ZMod 2, chainProb p z * (3 * Real.exp (-M)) := by
    rw [← sum_mul, ← Equiv.sum_comp (toEdgeEquiv L).toEquiv]
    exact ((congrArg (· * _) ((sum_congr rfl fun c _ => (noise_eq_chainProb p c).symm).trans
      (sum_noise _))).trans (one_mul _)).symm
  rw [wallError_eq, h3, sum_filter, ← sum_add_distrib]
  refine sum_le_sum fun z _ => ?_
  have hz : 0 ≤ chainProb p z := EdgeTrail.chainWeight_nonneg h0.le h1.le _
  have hS : 0 ≤ ∑ k with k ≠ 0, classWeight p (z + rep k) := sum_nonneg fun k _ => (hA _).le
  have hM := Real.exp_pos (-M)
  have hz' := hA z
  split_ifs with h
  · exact (mul_le_of_le_one_right hz (div_le_one_of_le₀ (by linarith) (by linarith))).trans
      (le_add_of_nonneg_right (by positivity))
  · rw [zero_add]
    refine mul_le_mul_of_nonneg_left ?_ hz
    rw [div_le_iff₀ (by linarith)]
    have h₁ : ∑ k with k ≠ 0, classWeight p (z + rep k) ≤
        ∑ k : Fin 2 → ZMod 2 with k ≠ 0, Real.exp (-M) * classWeight p z := by
      refine sum_le_sum fun k hk => ?_
      simp only [Unclear, not_exists, not_and, not_le] at h
      rw [Real.exp_neg, le_inv_mul_iff₀ (Real.exp_pos M)]
      exact (h k (by simpa using hk)).le
    have h₂ : #{k : Fin 2 → ZMod 2 | k ≠ 0} = 3 := by decide
    rw [sum_const, h₂, nsmul_eq_mul] at h₁
    push_cast at h₁
    nlinarith

/-- **Rules for the walls.** If for each of the three nontrivial classes a rule tells this class
from the trivial one, then the error of the boundary conditions is at most twice the sum of the
errors of these rules. -/
theorem wallError_le_sum (h0 : 0 ≤ p) (h1 : p ≤ 1)
    {F : (Fin 2 → ZMod 2) → (ZMod L × ZMod L × Fin 2 → ZMod 2) → ℝ} (hF : ∀ k c, 0 ≤ F k c)
    (h : ∀ k ≠ 0, ∀ c x,
      1 ≤ F k c + F k (c + (cut (ToricCode.edgeFaces L) x + seamBonds L k))) :
    wallError L p ≤ ∑ k with k ≠ 0, 2 * noiseMean (fun _ => p) (F k) := by
  have hω := noise_nonneg (E := ZMod L × ZMod L × Fin 2) (fun _ => h0) fun _ => h1
  refine (pairProb_le_sum hω (J := {k | k ≠ 0}) (R := fun k x s => s.2 - x.2 = k)
    fun x s hxs => ⟨s.2 - x.2, ?_, rfl⟩).trans (sum_le_sum fun k hk => ?_)
  · rw [mem_filter]
    exact ⟨mem_univ _, sub_ne_zero.2 hxs.symm⟩
  · refine pairProb_le_two_mul_sum hω (hF k) fun a x s hxs => ?_
    subst hxs
    have h₁ := h _ (mem_filter.1 hk).2 (a + torusCut L x) (s.1 - x.1)
    rwa [show cut (ToricCode.edgeFaces L) (s.1 - x.1) + seamBonds L (s.2 - x.2) =
      torusCut L (s - x) from rfl, add_assoc, ← map_add, add_sub_cancel] at h₁

/-- **Monotonicity.** The error of the boundary conditions grows with the noise. -/
theorem wallError_mono {q : ℝ} (h0 : 0 ≤ p) (h : p ≤ q) (h1 : q ≤ 1 / 2) :
    wallError L p ≤ wallError L q := by
  obtain ⟨ρ, hρ₀, hρ, hq⟩ :=
    exists_noise_eq_sum (E := ZMod L × ZMod L × Fin 2) (fun _ => h) fun _ => h1
  exact pairProb_ne_le (noise_nonneg (fun _ => h0) fun _ => by linarith) (sum_noise _) (sum_noise _)
    hρ₀ hρ hq Prod.snd

/-- The error of the boundary conditions does not change when all bonds are turned. -/
theorem wallError_one_sub (p : ℝ) : wallError L (1 - p) = wallError L p := by
  rw [wallError, pairProb, funext (noise_one_sub fun _ : ZMod L × ZMod L × Fin 2 => p),
    pairMean_add_right]
  rfl

end ComparisonTheorems.RandomBond
