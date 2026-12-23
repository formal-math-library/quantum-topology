import Canon.Geometry.Hyperbolic.Kleinian.ConvexCore

noncomputable section

open Matrix

namespace Hyperboloid

variable {n : ℕ}

/-- The relation of `ProjQuotient Γ S` (`v ∼ w` iff `γ v = c w` for some `γ ∈ Γ` and some nonzero
real `c`) is an equivalence, for every `S`.
See more: none (a lemma on a helper of this library, not printed); it serves thurston-gt3m-notes,
Definition 8.3.5.
Catalogue: qt-con-kleinian-manifold. -/
theorem projQuotient_rel_equivalence (Γ : Subgroup (isometryGroup n)) (S : Set (Fin (n + 1) → ℝ)) :
    Equivalence fun v w : S => ∃ γ ∈ Γ, ∃ c : ℝ, c ≠ 0 ∧
      ((γ : GL (Fin (n + 1)) ℝ) : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) *ᵥ v.1 = c • w.1 := by
  refine ⟨fun v => ⟨1, Γ.one_mem, 1, one_ne_zero, by
    simp only [OneMemClass.coe_one, Units.val_one, one_mulVec, one_smul]⟩, ?_, ?_⟩
  · rintro v w ⟨γ, hγ, c, hc, h⟩
    refine ⟨γ⁻¹, Γ.inv_mem hγ, c⁻¹, inv_ne_zero hc, ?_⟩
    have hw : w.1 =
        c⁻¹ • (((γ : GL (Fin (n + 1)) ℝ) : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) *ᵥ v.1) := by
      rw [h, smul_smul, inv_mul_cancel₀ hc, one_smul]
    rw [hw, mulVec_smul, mulVec_mulVec, InvMemClass.coe_inv, Units.inv_mul, one_mulVec]
  · rintro u v w ⟨γ, hγ, c, hc, h⟩ ⟨δ, hδ, d, hd, h'⟩
    refine ⟨δ * γ, Γ.mul_mem hδ hγ, c * d, mul_ne_zero hc hd, ?_⟩
    rw [Subgroup.coe_mul, Units.val_mul, ← mulVec_mulVec, h, mulVec_smul, h', smul_smul]

/-- `kleinianCone Γ` is mapped to itself by multiplication by each nonzero scalar.
See more: none (a lemma of this library, not printed); it serves thurston-gt3m-notes,
Definition 8.3.5.
Catalogue: qt-con-kleinian-manifold. -/
theorem smul_mem_kleinianCone (Γ : Subgroup (isometryGroup n)) {c : ℝ} (hc : c ≠ 0)
    {v : Fin (n + 1) → ℝ} (hv : v ∈ kleinianCone Γ) : c • v ∈ kleinianCone Γ := by
  have hm : minkowskiForm (c • v) (c • v) = c ^ 2 * minkowskiForm v v := by
    simp only [minkowskiForm, Pi.smul_apply, smul_eq_mul, mul_add, Finset.mul_sum]
    congr 1
    · ring
    · exact Finset.sum_congr rfl fun i _ => by ring
  have hk : kleinProjection (c • v) = kleinProjection v := by
    simp only [kleinProjection, Pi.smul_apply, smul_eq_mul, mul_div_mul_left _ _ hc]
  have hc2 : 0 < c ^ 2 := by positivity
  rcases hv with h | ⟨h0, h1, h2⟩
  · left
    rw [hm]
    exact mul_neg_of_pos_of_neg hc2 h
  · right
    exact ⟨smul_ne_zero hc h0, by rw [hm, h1, mul_zero], by rw [hk]; exact h2⟩

/-- `kleinianCone Γ` is mapped to itself by each element of `Γ`: an element of `isometryGroup n`
keeps the Minkowski form, and an element of `Γ` keeps the limit set `L_Γ`, hence `D_Γ`.
See more: none (a lemma of this library, not printed); it serves thurston-gt3m-notes,
Definition 8.3.5.
Catalogue: qt-con-kleinian-manifold. -/
theorem mulVec_mem_kleinianCone (Γ : Subgroup (isometryGroup n)) {γ : isometryGroup n}
    (hγ : γ ∈ Γ) {v : Fin (n + 1) → ℝ} (hv : v ∈ kleinianCone Γ) :
    ((γ : GL (Fin (n + 1)) ℝ) : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) *ᵥ v ∈ kleinianCone Γ := by
  have hsq : ∀ (c : ℝ) (x : Fin (n + 1) → ℝ),
      minkowskiForm (c • x) (c • x) = c ^ 2 * minkowskiForm x x := by
    intro c x
    simp only [minkowskiForm, Pi.smul_apply, smul_eq_mul, mul_add, Finset.mul_sum]
    congr 1
    · ring
    · exact Finset.sum_congr rfl fun i _ => by ring
  have hpar : ∀ a b : Fin (n + 1) → ℝ,
      minkowskiForm (a + b) (a + b) + minkowskiForm (a - b) (a - b) =
        2 * minkowskiForm a a + 2 * minkowskiForm b b := by
    intro a b
    simp only [minkowskiForm, Pi.add_apply, Pi.sub_apply]
    have h : ∑ i : Fin n, (a i.succ + b i.succ) * (a i.succ + b i.succ) +
        ∑ i : Fin n, (a i.succ - b i.succ) * (a i.succ - b i.succ) =
        2 * ∑ i : Fin n, a i.succ * a i.succ + 2 * ∑ i : Fin n, b i.succ * b i.succ := by
      rw [← Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ => by ring
    linear_combination h
  have hform : ∀ u : Fin (n + 1) → ℝ,
      minkowskiForm u u = -u 0 ^ 2 + ∑ i : Fin n, u i.succ ^ 2 := by
    intro u
    simp only [minkowskiForm, sq]
  have hnorm : ∀ u : Fin (n + 1) → ℝ, u 0 ≠ 0 →
      ‖kleinProjection u‖ ^ 2 = (∑ i : Fin n, u i.succ ^ 2) / u 0 ^ 2 := by
    intro u h0
    rw [EuclideanSpace.real_norm_sq_eq, Finset.sum_div]
    simp only [kleinProjection, PiLp.toLp_apply, div_pow]
  have hnull : ∀ u : Fin (n + 1) → ℝ, u ≠ 0 → minkowskiForm u u = 0 →
      u 0 ≠ 0 ∧ kleinProjection u ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 := by
    intro u hu h
    rw [hform] at h
    have h0 : u 0 ≠ 0 := by
      intro h0
      apply hu
      rw [h0] at h
      have hs' : ∑ i : Fin n, u i.succ ^ 2 = 0 := by linarith
      have hi : ∀ i : Fin n, u i.succ = 0 := fun i =>
        pow_eq_zero_iff two_ne_zero |>.1 ((Finset.sum_eq_zero_iff_of_nonneg
          fun j _ => sq_nonneg (u j.succ)).1 hs' i (Finset.mem_univ _))
      funext k
      exact Fin.cases h0 hi k
    refine ⟨h0, ?_⟩
    have hp : 0 < u 0 ^ 2 := by positivity
    rw [mem_sphere_zero_iff_norm, ← pow_left_inj₀ (norm_nonneg _) zero_le_one two_ne_zero,
      one_pow, hnorm u h0, div_eq_one_iff_eq hp.ne']
    linarith
  have htime : ∀ g : isometryGroup n, ∀ u : Fin (n + 1) → ℝ, minkowskiForm u u < 0 →
      minkowskiForm (((g : GL (Fin (n + 1)) ℝ) : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) *ᵥ u)
        (((g : GL (Fin (n + 1)) ℝ) : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) *ᵥ u) =
        minkowskiForm u u := by
    intro g u hu
    have hgs : ∀ x, ((g : GL (Fin (n + 1)) ℝ) : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) *ᵥ x ∈
        upperSheet n ↔ x ∈ upperSheet n := g.2.1
    have h0 : u 0 ≠ 0 := by
      intro h0
      rw [hform, h0] at hu
      have : 0 ≤ ∑ i : Fin n, u i.succ ^ 2 := Finset.sum_nonneg fun i _ => sq_nonneg _
      linarith
    have key : ∀ c : ℝ, 0 < c * u 0 → c ^ 2 * minkowskiForm u u = -1 →
        minkowskiForm (((g : GL (Fin (n + 1)) ℝ) : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) *ᵥ u)
          (((g : GL (Fin (n + 1)) ℝ) : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) *ᵥ u) =
          minkowskiForm u u := by
      intro c hc hcu
      have hc0 : c ≠ 0 := by
        rintro rfl
        rw [zero_mul] at hc
        exact lt_irrefl 0 hc
      have hx : c • u ∈ upperSheet n :=
        ⟨by rw [hsq, hcu], by rw [Pi.smul_apply, smul_eq_mul]; exact hc⟩
      have hy := ((hgs (c • u)).2 hx).1
      rw [mulVec_smul, hsq] at hy
      exact mul_left_cancel₀ (pow_ne_zero 2 hc0) (by rw [hy, hcu])
    have hr : 0 < -1 / minkowskiForm u u := div_pos_of_neg_of_neg (by norm_num) hu
    have hrpos : 0 < Real.sqrt (-1 / minkowskiForm u u) := Real.sqrt_pos.2 hr
    have hr2 : Real.sqrt (-1 / minkowskiForm u u) ^ 2 * minkowskiForm u u = -1 := by
      rw [Real.sq_sqrt hr.le, div_mul_cancel₀ _ hu.ne]
    rcases h0.lt_or_gt with hneg | hpos
    · exact key (-Real.sqrt (-1 / minkowskiForm u u))
        (mul_pos_of_neg_of_neg (neg_neg_of_pos hrpos) hneg) (by rw [neg_sq, hr2])
    · exact key (Real.sqrt (-1 / minkowskiForm u u)) (mul_pos hrpos hpos) hr2
  have hQ : ∀ g : isometryGroup n, ∀ w : Fin (n + 1) → ℝ,
      minkowskiForm (((g : GL (Fin (n + 1)) ℝ) : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) *ᵥ w)
        (((g : GL (Fin (n + 1)) ℝ) : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) *ᵥ w) =
        minkowskiForm w w := by
    intro g w
    have hN0 : 0 ≤ ∑ i : Fin n, w i.succ ^ 2 := Finset.sum_nonneg fun i _ => sq_nonneg _
    set N := ∑ i : Fin n, w i.succ ^ 2 with hN
    set s : ℝ := 1 + |w 0| + N with hs
    set e : Fin (n + 1) → ℝ := Pi.single 0 1 with he
    have hs0 : 0 < s := by positivity
    have hplus : minkowskiForm (s • e + w) (s • e + w) < 0 := by
      rw [hform]
      have h0 : (s • e + w) 0 = s + w 0 := by
        simp only [he, Pi.add_apply, Pi.smul_apply, Pi.single_eq_same, smul_eq_mul, mul_one]
      have hi : ∀ i : Fin n, (s • e + w) i.succ = w i.succ := by
        intro i
        simp only [he, Pi.add_apply, Pi.smul_apply, ne_eq, Fin.succ_ne_zero, not_false_eq_true,
          Pi.single_eq_of_ne, smul_eq_mul, mul_zero, zero_add]
      simp only [h0, hi]
      have hge : 1 + N ≤ s + w 0 := by linarith [neg_abs_le (w 0)]
      have hsq' : (1 + N) ^ 2 ≤ (s + w 0) ^ 2 := pow_le_pow_left₀ (by positivity) hge 2
      rw [← hN]
      nlinarith [sq_nonneg N]
    have hminus : minkowskiForm (s • e - w) (s • e - w) < 0 := by
      rw [hform]
      have h0 : (s • e - w) 0 = s - w 0 := by
        simp only [he, Pi.sub_apply, Pi.smul_apply, Pi.single_eq_same, smul_eq_mul, mul_one]
      have hi : ∀ i : Fin n, (s • e - w) i.succ = -w i.succ := by
        intro i
        simp only [he, Pi.sub_apply, Pi.smul_apply, ne_eq, Fin.succ_ne_zero, not_false_eq_true,
          Pi.single_eq_of_ne, smul_eq_mul, mul_zero, zero_sub]
      simp only [h0, hi, neg_sq]
      have hge : 1 + N ≤ s - w 0 := by linarith [le_abs_self (w 0)]
      have hsq' : (1 + N) ^ 2 ≤ (s - w 0) ^ 2 := pow_le_pow_left₀ (by positivity) hge 2
      rw [← hN]
      nlinarith [sq_nonneg N]
    have hse : minkowskiForm (s • e) (s • e) < 0 := by
      rw [hsq, hform]
      have hee : -e 0 ^ 2 + ∑ i : Fin n, e i.succ ^ 2 = -1 := by
        simp only [he, Pi.single_eq_same, one_pow, ne_eq, Fin.succ_ne_zero, not_false_eq_true,
          Pi.single_eq_of_ne, OfNat.ofNat_ne_zero, zero_pow, Finset.sum_const_zero, add_zero]
      rw [hee]
      nlinarith [sq_pos_of_pos hs0]
    have h1 := hpar
      (((g : GL (Fin (n + 1)) ℝ) : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) *ᵥ (s • e))
      (((g : GL (Fin (n + 1)) ℝ) : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) *ᵥ w)
    have h2 := hpar (s • e) w
    rw [← mulVec_add, ← mulVec_sub, htime g _ hplus, htime g _ hminus, htime g _ hse] at h1
    linarith
  have hne : ∀ g : isometryGroup n, ∀ u : Fin (n + 1) → ℝ, u ≠ 0 →
      ((g : GL (Fin (n + 1)) ℝ) : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) *ᵥ u ≠ 0 := by
    intro g u hu h
    apply hu
    have hinv : (((g⁻¹ : isometryGroup n) : GL (Fin (n + 1)) ℝ) :
        Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) *
        ((g : GL (Fin (n + 1)) ℝ) : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) = 1 := by
      rw [InvMemClass.coe_inv, Units.inv_mul]
    rw [← one_mulVec u, ← hinv, ← mulVec_mulVec, h, mulVec_zero]
  have hkp : ∀ (c : ℝ) (y : Fin (n + 1) → ℝ), c ≠ 0 →
      kleinProjection (c • y) = kleinProjection y := by
    intro c y hc
    simp only [kleinProjection, Pi.smul_apply, smul_eq_mul, mul_div_mul_left _ _ hc]
  have hL : ∀ h : isometryGroup n, h ∈ Γ → ∀ u : Fin (n + 1) → ℝ, u ≠ 0 →
      minkowskiForm u u = 0 → kleinProjection u ∈ limitSet Γ →
      kleinProjection (((h : GL (Fin (n + 1)) ℝ) : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) *ᵥ u) ∈
        limitSet Γ := by
    intro h hh u hu hu0 hLu
    rw [limitSet, Set.mem_inter_iff] at hLu ⊢
    have hHu := hnull _ (hne h u hu) (by rw [hQ h u, hu0])
    have hu0' := (hnull u hu hu0).1
    refine ⟨hHu.2, ?_⟩
    let lift : EuclideanSpace ℝ (Fin n) → Fin (n + 1) → ℝ := fun p => Fin.cons 1 fun i => p i
    let F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) := fun p =>
      kleinProjection (((h : GL (Fin (n + 1)) ℝ) : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) *ᵥ lift p)
    have hlift : ∀ x : Fin (n + 1) → ℝ, x 0 ≠ 0 → lift (kleinProjection x) = (x 0)⁻¹ • x := by
      intro x hx
      funext k
      refine Fin.cases ?_ (fun i => ?_) k
      · simp only [Fin.cons_zero, Pi.smul_apply, smul_eq_mul, ne_eq, hx, not_false_eq_true,
          inv_mul_cancel₀, lift]
      · simp only [kleinProjection, div_eq_inv_mul, Fin.cons_succ, Pi.smul_apply, smul_eq_mul,
          lift]
    have hF : ∀ x : Fin (n + 1) → ℝ, x 0 ≠ 0 → F (kleinProjection x) = kleinProjection
        (((h : GL (Fin (n + 1)) ℝ) : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) *ᵥ x) := by
      intro x hx
      simp only [F, hlift x hx, mulVec_smul]
      exact hkp _ _ (inv_ne_zero hx)
    have hcont : ContinuousAt F (kleinProjection u) := by
      have hl : Continuous lift := by
        refine continuous_pi fun k => ?_
        refine Fin.cases ?_ (fun i => ?_) k
        · simp only [lift, Fin.cons_zero]
          exact continuous_const
        · simp only [lift, Fin.cons_succ]
          exact PiLp.continuous_apply 2 _ i
      have hml : Continuous fun p =>
          ((h : GL (Fin (n + 1)) ℝ) : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) *ᵥ lift p :=
        continuous_const.matrix_mulVec hl
      have hden : (((h : GL (Fin (n + 1)) ℝ) : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) *ᵥ
          lift (kleinProjection u)) 0 ≠ 0 := by
        rw [hlift u hu0', mulVec_smul, Pi.smul_apply, smul_eq_mul]
        exact mul_ne_zero (inv_ne_zero hu0') hHu.1
      exact ContinuousAt.comp (g := WithLp.toLp 2) (PiLp.continuous_toLp _ _).continuousAt
        (continuousAt_pi.2 fun i => ((continuous_apply i.succ).comp hml).continuousAt.div
          ((continuous_apply 0).comp hml).continuousAt hden)
    have hsub : F '' Set.range (fun γ' : Γ => kleinProjection ((((γ' : isometryGroup n) :
        GL (Fin (n + 1)) ℝ) : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) *ᵥ Pi.single 0 1)) ⊆
        Set.range (fun γ' : Γ => kleinProjection ((((γ' : isometryGroup n) :
        GL (Fin (n + 1)) ℝ) : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) *ᵥ Pi.single 0 1)) := by
      rintro _ ⟨_, ⟨γ', rfl⟩, rfl⟩
      refine ⟨⟨h * γ', Γ.mul_mem hh γ'.2⟩, ?_⟩
      have he : (((γ' : isometryGroup n) : GL (Fin (n + 1)) ℝ) :
          Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) *ᵥ Pi.single 0 1 ∈ upperSheet n := by
        refine ((γ' : isometryGroup n).2.1 _).2 ⟨?_, ?_⟩ <;>
          simp only [minkowskiForm, Pi.single_eq_same, mul_one, ne_eq, Fin.succ_ne_zero,
            not_false_eq_true, Pi.single_eq_of_ne, mul_zero, Finset.sum_const_zero, add_zero,
            zero_lt_one]
      rw [hF _ he.2.ne']
      show kleinProjection ((((h * γ' : isometryGroup n) : GL (Fin (n + 1)) ℝ) :
        Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) *ᵥ Pi.single 0 1) = _
      rw [Subgroup.coe_mul, Units.val_mul, ← mulVec_mulVec]
    have hcl := mem_closure_image hcont hLu.2
    rw [hF u hu0'] at hcl
    exact closure_mono hsub hcl
  rcases hv with h | ⟨h0, h1, h2⟩
  · left
    rw [hQ γ v]
    exact h
  · right
    have hM0 := hne γ v h0
    have hMn : minkowskiForm
        (((γ : GL (Fin (n + 1)) ℝ) : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) *ᵥ v)
        (((γ : GL (Fin (n + 1)) ℝ) : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) *ᵥ v) = 0 := by
      rw [hQ γ v, h1]
    refine ⟨hM0, hMn, ?_⟩
    rw [domainOfDiscontinuity, Set.mem_sdiff] at h2 ⊢
    refine ⟨(hnull _ hM0 hMn).2, fun hmem => h2.2 ?_⟩
    have := hL γ⁻¹ (Γ.inv_mem hγ) _ hM0 hMn hmem
    rwa [mulVec_mulVec, InvMemClass.coe_inv, Units.inv_mul, one_mulVec] at this

/-- A vector lies in `kleinianCone Γ` exactly when `v 0 ≠ 0` and its Klein projection lies in the
open unit ball or in `D_Γ` (which lies in the unit sphere by definition).
See more: none (a lemma of this library, not printed); it serves thurston-gt3m-notes,
Definition 8.3.5.
Catalogue: qt-con-kleinian-manifold. -/
theorem mem_kleinianCone_iff (Γ : Subgroup (isometryGroup n)) (v : Fin (n + 1) → ℝ) :
    v ∈ kleinianCone Γ ↔ v 0 ≠ 0 ∧
      kleinProjection v ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1 ∪
        domainOfDiscontinuity Γ := by
  set s := ∑ i : Fin n, v i.succ ^ 2 with hs
  have hs0 : 0 ≤ s := Finset.sum_nonneg fun i _ => sq_nonneg _
  have hm : minkowskiForm v v = -v 0 ^ 2 + s := by
    simp only [minkowskiForm, hs, sq]
  have hn : ∀ h0 : v 0 ≠ 0, ‖kleinProjection v‖ ^ 2 = s / v 0 ^ 2 := by
    intro h0
    rw [EuclideanSpace.real_norm_sq_eq, hs, Finset.sum_div]
    simp only [kleinProjection, PiLp.toLp_apply, div_pow]
  have hball : ∀ h0 : v 0 ≠ 0, kleinProjection v ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1 ↔
      s < v 0 ^ 2 := by
    intro h0
    have hp : 0 < v 0 ^ 2 := by positivity
    rw [mem_ball_zero_iff, ← sq_lt_one_iff₀ (norm_nonneg _), hn h0, div_lt_one hp]
  have hsph : ∀ h0 : v 0 ≠ 0, kleinProjection v ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ↔
      s = v 0 ^ 2 := by
    intro h0
    have hp : 0 < v 0 ^ 2 := by positivity
    rw [mem_sphere_zero_iff_norm, ← pow_left_inj₀ (norm_nonneg _) zero_le_one two_ne_zero,
      one_pow, hn h0, div_eq_one_iff_eq hp.ne']
  constructor
  · rintro (h | ⟨hne, h1, h2⟩)
    · rw [hm] at h
      have h0 : v 0 ≠ 0 := by
        intro h0
        rw [h0] at h
        linarith
      exact ⟨h0, Or.inl ((hball h0).2 (by linarith))⟩
    · have h0 : v 0 ≠ 0 := by
        intro h0
        apply hne
        rw [hm, h0] at h1
        have hs' : s = 0 := by linarith
        have hi : ∀ i : Fin n, v i.succ = 0 := fun i =>
          pow_eq_zero_iff two_ne_zero |>.1 ((Finset.sum_eq_zero_iff_of_nonneg
            fun j _ => sq_nonneg (v j.succ)).1 hs' i (Finset.mem_univ _))
        funext k
        exact Fin.cases h0 hi k
      exact ⟨h0, Or.inr h2⟩
  · rintro ⟨h0, h | h⟩
    · left
      rw [hm]
      linarith [(hball h0).1 h]
    · right
      refine ⟨fun hv => h0 (by rw [hv]; rfl), ?_, h⟩
      rw [hm, (hsph h0).1 h.1]
      ring

end Hyperboloid
