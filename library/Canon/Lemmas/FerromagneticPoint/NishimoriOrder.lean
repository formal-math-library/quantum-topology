/-
Order on the Nishimori line and the error of the boundary conditions.
-/
import Canon.Lemmas.FerromagneticPoint.TorusClasses
import Canon.Lemmas.FurtherNotions.ToricCode.MeanWallCost

/-!
# Order on the Nishimori line

The random-bond Ising model is ordered at `p` on the Nishimori line if and only if noisy bonds tell
the boundary conditions of large tori.  So order at `p` gives order at every `q < p`, and it is
enough to know the model for `p ≤ 1 / 2`.

## Main results

* `AdditionalLemmas.RandomBond.domainWallFreeEnergy_bondSigns`: the cost of a wall.
* `AdditionalLemmas.RandomBond.cheapestDomainWall_le_iff`: the cost of the walls in terms of the classes
  of the negative bonds.
* `ComparisonTheorems.RandomBond.isNishimoriOrdered_iff_tendsto`: order in terms of the error of the
  boundary conditions.
* `ComparisonTheorems.RandomBond.isNishimoriOrdered_of_le`: order is kept when there are fewer negative
  bonds.
* `ComparisonTheorems.RandomBond.isNishimoriOrdered_one_sub`: the two halves of the line are alike.
-/

open Filter Finset FurtherNotions.ToricCode Topology TorusChain

namespace AdditionalLemmas.RandomBond

open ComparisonTheorems.RandomBond

variable {L : ℕ} [NeZero L] {p : ℝ}

/-- On the Nishimori line the partition function is the weight of a class, up to a constant. -/
theorem randomBondPartition_mul (h0 : 0 < p) (h1 : p < 1)
    (c : ZMod L × ZMod L × Fin 2 → ZMod 2) :
    ToricCode.randomBondPartition L (ToricCode.nishimoriCoupling p) (ToricCode.bondSigns L c) *
      √(p * (1 - p)) ^ Fintype.card (Edge L) = classWeight p (toEdgeEquiv L c) := by
  rw [ToricCode.randomBondPartition, sum_mul, classWeight, ← Equiv.sum_comp spinEquiv]
  exact sum_congr rfl fun x _ => exp_mul_sqrt_pow h0 h1 c x

/-- **The cost of a domain wall** on the Nishimori line is the logarithm of the ratio of the weights
of the two classes of negative bonds that differ by the wall. -/
theorem domainWallFreeEnergy_bondSigns (h0 : 0 < p) (h1 : p < 1)
    (c z : ZMod L × ZMod L × Fin 2 → ZMod 2) :
    ToricCode.domainWallFreeEnergy L p (ToricCode.bondSigns L c) z =
      Real.log (classWeight p (toEdgeEquiv L c) / classWeight p (toEdgeEquiv L (c + z))) := by
  have hK : √(p * (1 - p)) ^ Fintype.card (Edge L) ≠ 0 :=
    (pow_pos (Real.sqrt_pos.2 (mul_pos h0 (sub_pos.2 h1))) _).ne'
  have hZ : ∀ τ, ToricCode.randomBondPartition L (ToricCode.nishimoriCoupling p) τ ≠ 0 := fun τ =>
    (sum_pos (fun _ _ => Real.exp_pos _) univ_nonempty).ne'
  rw [← randomBondPartition_mul h0 h1, ← randomBondPartition_mul h0 h1, mul_div_mul_right _ _ hK,
    Real.log_div (hZ _) (hZ _), ToricCode.domainWallFreeEnergy, bondSigns_add]

omit [NeZero L] in
/-- The straight cycles around the torus. -/
theorem toEdgeEquiv_cycles : toEdgeEquiv L (ToricCode.horizontalCycle L) = rep ![1, 0] ∧
    toEdgeEquiv L (ToricCode.verticalCycle L) = rep ![0, 1] := by
  constructor <;> funext ⟨⟨i, j⟩, b⟩ <;> fin_cases b <;>
    simp [toEdgeEquiv_apply, ToricCode.horizontalCycle, ToricCode.verticalCycle, rep,
      Prod.ext_iff] <;> split_ifs <;> simp_all

/-- **The cheapest domain wall** costs at most `M` if and only if the class of the negative bonds is
unclear at the level `M`. -/
theorem cheapestDomainWall_le_iff (h0 : 0 < p) (h1 : p < 1) (M : ℝ)
    (c : ZMod L × ZMod L × Fin 2 → ZMod 2) :
    ToricCode.cheapestDomainWall L p (ToricCode.bondSigns L c) ≤ M ↔
      Unclear p M (toEdgeEquiv L c) := by
  have hW : ∀ c : ZMod L × ZMod L × Fin 2 → ZMod 2, 0 < classWeight p (toEdgeEquiv L c) :=
    fun c => by
      rw [← randomBondPartition_mul h0 h1]
      exact mul_pos (sum_pos (fun _ _ => Real.exp_pos _) univ_nonempty)
        (pow_pos (Real.sqrt_pos.2 (mul_pos h0 (sub_pos.2 h1))) _)
  have key : ∀ z, ToricCode.domainWallFreeEnergy L p (ToricCode.bondSigns L c) z ≤ M ↔
      classWeight p (toEdgeEquiv L c) ≤
        Real.exp M * classWeight p (toEdgeEquiv L c + toEdgeEquiv L z) := fun z => by
    rw [domainWallFreeEnergy_bondSigns h0 h1, Real.log_le_iff_le_exp (div_pos (hW _) (hW _)),
      div_le_iff₀ (hW _), map_add]
  rw [ToricCode.cheapestDomainWall, min_le_iff, min_le_iff, key, key, key, map_add,
    toEdgeEquiv_cycles.1, toEdgeEquiv_cycles.2, ← rep_add]
  have h : ∀ k : Fin 2 → ZMod 2, k ≠ 0 ↔ k = ![1, 0] ∨ k = ![0, 1] ∨ k = ![1, 0] + ![0, 1] := by
    decide
  simp only [Unclear, h, or_and_right, exists_or, exists_eq_left]

open scoped Classical in
/-- The probability that all domain walls are dear. -/
theorem sum_lt_cheapestDomainWall (h0 : 0 < p) (h1 : p < 1) (M : ℝ) :
    ∑ c with M < ToricCode.cheapestDomainWall L p (ToricCode.bondSigns L c),
      ToricCode.bernoulliWeight p c =
        1 - ∑ z : Edge L → ZMod 2 with Unclear p M z, chainProb p z := by
  have h : ∑ c : ZMod L × ZMod L × Fin 2 → ZMod 2, ToricCode.bernoulliWeight p c = 1 :=
    sum_noise fun _ => p
  rw [eq_sub_iff_add_eq, ← h, ← sum_filter_add_sum_filter_not univ
    fun c => M < ToricCode.cheapestDomainWall L p (ToricCode.bondSigns L c)]
  congr 1
  refine (sum_equiv (toEdgeEquiv L).toEquiv (fun c => ?_) fun c _ => noise_eq_chainProb p c).symm
  simp only [mem_filter, mem_univ, true_and, not_lt]
  exact cheapestDomainWall_le_iff h0 h1 M c

/-- The mean of the ratio of the weights of two classes, for the classes of a subgroup. -/
theorem sum_mul_div_classes {X G : Type*} [Fintype X] [AddGroup X] [Fintype G] [AddCommGroup G]
    (P W : G → ℝ) (d : X → G) (hW : ∀ z, W z = ∑ x, P (z + d x))
    (hd : ∀ x y, d (x + y) = d x + d y) (hpos : ∀ z, 0 < W z) (r : G) :
    ∑ z, P z * (W (z + r) / W z) = ∑ z, P z := by
  have hinv : ∀ x z, W (z + d x) = W z := fun x z => by
    have h := Equiv.sum_comp (Equiv.addLeft x) fun y => P (z + d y)
    simp only [Equiv.coe_addLeft, hd, ← add_assoc] at h
    rw [hW (z + d x), hW z]
    exact h
  have hN : (Fintype.card X : ℝ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  have key : ∀ g : G → ℝ, (∀ x z, g (z + d x) = g z) →
      (Fintype.card X : ℝ) * ∑ z, P z * g z = ∑ z, W z * g z := by
    intro g hg
    have h : ∀ x, ∑ z, P (z + d x) * g z = ∑ z, P z * g z := fun x => by
      have h := Equiv.sum_comp (Equiv.addRight (d x)) fun z => P z * g z
      simpa only [Equiv.coe_addRight, hg] using h
    simp only [hW, sum_mul]
    rw [sum_comm]
    simp only [h, sum_const, Finset.card_univ, nsmul_eq_mul]
  have h₁ := key (fun z => W (z + r) / W z) fun x z => by
    simp only [hinv, add_right_comm z (d x) r]
  have h₂ := key (fun _ => 1) fun _ _ => rfl
  simp only [mul_one] at h₂
  have h₃ : ∑ z, W z * (W (z + r) / W z) = ∑ z, W z := by
    refine (sum_congr rfl fun z _ => ?_).trans (Equiv.sum_comp (Equiv.addRight r) W)
    change W z * (W (z + r) / W z) = W (z + r)
    have := (hpos z).ne'
    field_simp
  exact mul_left_cancel₀ hN (h₁.trans (h₃.trans h₂.symm))

/-- Domain walls of very negative cost are rare. -/
theorem sum_exp_neg_cheapestDomainWall_le (h0 : 0 < p) (h1 : p < 1) :
    ∑ c : ZMod L × ZMod L × Fin 2 → ZMod 2, ToricCode.bernoulliWeight p c *
      Real.exp (-ToricCode.cheapestDomainWall L p (ToricCode.bondSigns L c)) ≤
        (Fintype.card (Fin 2 → ZMod 2) : ℝ) := by
  have hpos : ∀ z : Edge L → ZMod 2, 0 < classWeight p z := fun z => by
    obtain ⟨c, rfl⟩ := (toEdgeEquiv L).surjective z
    rw [← randomBondPartition_mul h0 h1]
    exact mul_pos (sum_pos (fun _ _ => Real.exp_pos _) univ_nonempty)
      (pow_pos (Real.sqrt_pos.2 (mul_pos h0 (sub_pos.2 h1))) _)
  have hs : ∑ c : ZMod L × ZMod L × Fin 2 → ZMod 2, ToricCode.bernoulliWeight p c = 1 :=
    sum_noise fun _ => p
  have ht : ∑ z : Edge L → ZMod 2, chainProb p z = 1 := by
    refine Eq.trans ?_ hs
    exact (sum_equiv (toEdgeEquiv L).toEquiv (fun _ => by simp)
      fun c _ => noise_eq_chainProb p c).symm
  have hr : ∀ r : Edge L → ZMod 2,
      ∑ z : Edge L → ZMod 2, chainProb p z * (classWeight p (z + r) / classWeight p z) =
        ∑ z : Edge L → ZMod 2, chainProb p z := by
    intro r
    first
      | refine sum_mul_div_classes (chainProb p) (classWeight p) _ (fun _ => rfl)
          (fun x y => ?_) hpos r
      | refine sum_mul_div_classes (chainProb p) (classWeight p) _
          (fun z => sum_congr rfl fun x _ => congrArg (chainProb p) (add_comm _ _))
          (fun x y => ?_) hpos r
    first
      | exact map_add _ x y
      | (funext e; exact add_add_add_comm _ _ _ _)
      | (funext e; change (_ + _ : ZMod 2) = (_ + _ : ZMod 2) + (_ + _ : ZMod 2); simp only [Pi.add_apply]; ring)
      | (funext ⟨⟨i, j⟩, b⟩; fin_cases b <;> first
          | exact add_add_add_comm _ _ _ _
          | exact add_sub_add_comm _ _ _ _
          | (change (_ + _ : ZMod 2) = (_ + _ : ZMod 2) + (_ + _ : ZMod 2); simp only [Pi.add_apply]; ring))
  have hu : ∀ c : ZMod L × ZMod L × Fin 2 → ZMod 2, ∃ k : Fin 2 → ZMod 2,
      classWeight p (toEdgeEquiv L c) ≤
        Real.exp (ToricCode.cheapestDomainWall L p (ToricCode.bondSigns L c)) *
          classWeight p (toEdgeEquiv L c + rep k) := by
    intro c
    have h := (cheapestDomainWall_le_iff h0 h1 _ c).1 le_rfl
    first
      | (obtain ⟨k, -, hk⟩ := h; exact ⟨k, hk⟩)
      | (obtain ⟨k, hk⟩ := h; exact ⟨k, hk⟩)
      | (obtain ⟨k, -, hk⟩ := h; exact ⟨k, by simpa only [add_comm, mul_comm] using hk⟩)
      | (rcases h with h | h | h; exacts [⟨_, h⟩, ⟨_, h⟩, ⟨_, h⟩])
  calc
    _ ≤ ∑ c : ZMod L × ZMod L × Fin 2 → ZMod 2, ∑ k : Fin 2 → ZMod 2,
        chainProb p (toEdgeEquiv L c) *
          (classWeight p (toEdgeEquiv L c + rep k) / classWeight p (toEdgeEquiv L c)) := by
      refine sum_le_sum fun c _ => ?_
      obtain ⟨k, hk⟩ := hu c
      have hP : ToricCode.bernoulliWeight p c = chainProb p (toEdgeEquiv L c) :=
        noise_eq_chainProb p c
      have h : Real.exp (-ToricCode.cheapestDomainWall L p (ToricCode.bondSigns L c)) ≤
          classWeight p (toEdgeEquiv L c + rep k) / classWeight p (toEdgeEquiv L c) := by
        rw [le_div_iff₀ (hpos _), Real.exp_neg, inv_mul_le_iff₀ (Real.exp_pos _)]
        exact hk
      rw [hP, ← mul_sum]
      exact mul_le_mul_of_nonneg_left (h.trans (single_le_sum
        (f := fun k : Fin 2 → ZMod 2 =>
          classWeight p (toEdgeEquiv L c + rep k) / classWeight p (toEdgeEquiv L c))
        (fun k _ => (div_pos (hpos _) (hpos _)).le) (mem_univ k)))
        (EdgeTrail.chainWeight_nonneg h0.le h1.le _)
    _ = ∑ k : Fin 2 → ZMod 2, ∑ z : Edge L → ZMod 2,
        chainProb p z * (classWeight p (z + rep k) / classWeight p z) := by
      rw [sum_comm]
      exact sum_congr rfl fun k _ => Equiv.sum_comp (toEdgeEquiv L).toEquiv
        fun z => chainProb p z * (classWeight p (z + rep k) / classWeight p z)
    _ = (Fintype.card (Fin 2 → ZMod 2) : ℝ) := by
      simp only [hr, ht, sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]

open scoped Classical in
/-- The mean cost of the cheapest domain wall is large if most domain walls are dear. -/
theorem mul_sub_le_sum_cheapestDomainWall (h0 : 0 < p) (h1 : p < 1) {M : ℝ} (hM : 0 ≤ M) :
    M * (1 - ∑ z : Edge L → ZMod 2 with Unclear p M z, chainProb p z) -
      (Fintype.card (Fin 2 → ZMod 2) : ℝ) ≤
        ∑ c : ZMod L × ZMod L × Fin 2 → ZMod 2, ToricCode.bernoulliWeight p c *
          ToricCode.cheapestDomainWall L p (ToricCode.bondSigns L c) := by
  rw [← sum_lt_cheapestDomainWall h0 h1 M, sum_filter, mul_sum]
  refine (sub_le_sub_left (sum_exp_neg_cheapestDomainWall_le (L := L) h0 h1) _).trans ?_
  rw [← sum_sub_distrib]
  refine sum_le_sum fun c _ => ?_
  have hP : 0 ≤ ToricCode.bernoulliWeight p c := by
    have h : ToricCode.bernoulliWeight p c = chainProb p (toEdgeEquiv L c) :=
      noise_eq_chainProb p c
    rw [h]
    exact EdgeTrail.chainWeight_nonneg h0.le h1.le _
  generalize ToricCode.cheapestDomainWall L p (ToricCode.bondSigns L c) = x
  have he := Real.add_one_le_exp (-x)
  have hx := Real.exp_pos (-x)
  split_ifs with h
  · nlinarith [mul_nonneg hP (show 0 ≤ x + Real.exp (-x) - M by linarith)]
  · nlinarith [mul_nonneg hP (show 0 ≤ x + Real.exp (-x) by linarith)]

end AdditionalLemmas.RandomBond

namespace ComparisonTheorems.RandomBond

open AdditionalLemmas.RandomBond

variable {p q : ℝ}

/-- **Order on the Nishimori line**: the domain walls order the model if and only if the error of
the boundary conditions tends to zero. -/
theorem isNishimoriOrdered_iff_tendsto (h0 : 0 < p) (h1 : p < 1) :
    ToricCode.IsDomainWallOrdered p ↔ Tendsto (fun n : ℕ => wallError (n + 2) p) atTop (𝓝 0) := by
  classical
  have h₀ : ∀ n : ℕ, 0 ≤ wallError (n + 2) p := fun n =>
    pairProb_nonneg (noise_nonneg (fun _ => h0.le) fun _ => h1.le) _
  have h₂ : ToricCode.IsDomainWallOrdered p ↔ ∀ M : ℝ, Tendsto (fun n : ℕ =>
      ∑ z : Edge (n + 2) → ZMod 2 with Unclear p M z, chainProb p z) atTop (𝓝 0) := by
    refine (isDomainWallOrdered_iff h0 h1).trans (forall_congr' fun M => ?_)
    simp only [sum_lt_cheapestDomainWall h0 h1]
    exact ⟨fun h => by simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub h,
      fun h => by simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub h⟩
  refine h₂.trans ⟨fun h => tendsto_order.2 ⟨fun a ha => .of_forall fun n => ha.trans_le (h₀ n),
    fun a ha => ?_⟩, fun h M => squeeze_zero (fun n => sum_nonneg fun z _ =>
      EdgeTrail.chainWeight_nonneg h0.le h1.le _) (fun n => sum_unclear_le_wallError h0 h1 M)
      (by simpa using h.const_mul (1 + Real.exp M))⟩
  filter_upwards [(h (Real.log (6 / a))).eventually_lt_const (half_pos ha)] with n hn
  refine (wallError_le_sum_unclear h0 h1 (Real.log (6 / a))).trans_lt ?_
  rw [Real.exp_neg, Real.exp_log (by positivity), inv_div]
  linarith

/-- The model is ordered at `1 - p` if and only if it is ordered at `p`. -/
theorem isNishimoriOrdered_one_sub (h0 : 0 < p) (h1 : p < 1) :
    ToricCode.IsDomainWallOrdered (1 - p) ↔ ToricCode.IsDomainWallOrdered p := by
  rw [isNishimoriOrdered_iff_tendsto (by linarith) (by linarith),
    isNishimoriOrdered_iff_tendsto h0 h1]
  simp only [wallError_one_sub]

/-- **Monotonicity.** Order is kept when fewer bonds are negative. -/
theorem isNishimoriOrdered_of_le (h0 : 0 < q) (hq : q ≤ p) (h1 : p ≤ 1 / 2)
    (h : ToricCode.IsDomainWallOrdered p) : ToricCode.IsDomainWallOrdered q := by
  rw [isNishimoriOrdered_iff_tendsto (by linarith) (by linarith)] at h ⊢
  exact squeeze_zero
    (fun n => pairProb_nonneg (noise_nonneg (fun _ => h0.le) fun _ => by linarith) _)
    (fun n => wallError_mono h0.le hq h1) h

end ComparisonTheorems.RandomBond
