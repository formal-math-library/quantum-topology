/-
Pressing a compact set below a plane into a thin layer under it.
-/
import Canon.Lemmas.IsotopyExtension.Ambient
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Pressing a compact set into a thin layer under a plane

A compact subset of the open lower half space is carried into a given thin layer under the plane
by the end of a smooth isotopy of space which fixes everything outside a compact subset of the
open lower half space, has a jointly smooth inverse, and moves points vertically only.

The isotopy repeats one short vertical step: a small multiple of a product of two bump functions,
small enough to be a perturbation of the identity with smooth inverse.

## Main results

* `FloerAnalysis.exists_verticalPress`: the isotopy.
-/

open Set Function Metric
open scoped ContDiff

noncomputable section

namespace FloerAnalysis

/-- Space with three coordinates. -/
private abbrev E3 := EuclideanSpace ℝ (Fin 3)

/-- The vertical unit vector. -/
private def up : E3 := EuclideanSpace.single 2 1

/-- The plane projection of a point of space. -/
private def flatCoord : E3 →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun q => !₂[q 0, q 1]
      map_add' := fun p q => by ext i; fin_cases i <;> simp
      map_smul' := fun c q => by ext i; fin_cases i <;> simp }

/-- Two jointly smooth families which are inverse to each other, fix everything at time zero and
outside a compact set `C`, and keep the two horizontal coordinates. -/
private structure IsPress (C : Set E3) (h k : ℝ × E3 → E3) : Prop where
  smooth : ContDiff ℝ ∞ h
  smooth_inv : ContDiff ℝ ∞ k
  left : ∀ t q, k (t, h (t, q)) = q
  right : ∀ t q, h (t, k (t, q)) = q
  zero : ∀ q, h (0, q) = q
  fixed : ∀ t, ∀ q ∉ C, h (t, q) = q
  flat : ∀ t q, flatCoord (h (t, q)) = flatCoord q

/-- The composite of two presses is one. -/
private theorem IsPress.comp {C : Set E3} {h k h' k' : ℝ × E3 → E3} (a : IsPress C h k)
    (b : IsPress C h' k') :
    IsPress C (fun p => h' (p.1, h p)) (fun p => k (p.1, k' p)) where
  smooth := b.smooth.comp (contDiff_fst.prodMk a.smooth)
  smooth_inv := a.smooth_inv.comp (contDiff_fst.prodMk b.smooth_inv)
  left t q := by simp only [b.left, a.left]
  right t q := by simp only [a.right, b.right]
  zero q := by simp only [a.zero, b.zero]
  fixed t q hq := by simp only [a.fixed t q hq, b.fixed t q hq]
  flat t q := by simp only [b.flat, a.flat]

/-- The family which stays at the identity is a press. -/
private theorem IsPress.id (C : Set E3) : IsPress C Prod.snd Prod.snd :=
  ⟨contDiff_snd, contDiff_snd, fun _ _ => rfl, fun _ _ => rfl, fun _ => rfl, fun _ _ _ => rfl,
    fun _ _ => rfl⟩

/-- A compact subset of the open lower half space is pressed vertically into the layer of height
`η` under the plane by an isotopy supported in a compact subset of the open lower half space. -/
theorem exists_verticalPress {S : Set (EuclideanSpace ℝ (Fin 3))} (hS : IsCompact S)
    (hS0 : ∀ q ∈ S, q 2 < 0) {η : ℝ} (hη : 0 < η) :
    ∃ (h k : ℝ × EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
      (C : Set (EuclideanSpace ℝ (Fin 3))),
      ContDiff ℝ ∞ h ∧ ContDiff ℝ ∞ k ∧ IsCompact C ∧ (∀ q ∈ C, q 2 < 0) ∧
      (∀ t q, k (t, h (t, q)) = q) ∧ (∀ t q, h (t, k (t, q)) = q) ∧ (∀ q, h (0, q) = q) ∧
      (∀ t, ∀ q ∉ C, h (t, q) = q) ∧ (∀ t q, h (t, q) 0 = q 0 ∧ h (t, q) 1 = q 1) ∧
      ∀ q ∈ S, -η < h (1, q) 2 ∧ h (1, q) 2 < 0 := by
  -- bounds: the set lies in `‖(x, y)‖ ≤ R`, `-L ≤ z ≤ -2 a`
  obtain ⟨R₀, hR₀⟩ := hS.isBounded.subset_closedBall 0
  set R : ℝ := max R₀ 1
  have hRpos : 0 < R := lt_max_of_lt_right one_pos
  have hSR : ∀ q ∈ S, ‖flatCoord q‖ ≤ R ∧ -R ≤ q 2 := fun q hq => by
    have hn : ‖q‖ ≤ R := (mem_closedBall_zero_iff.1 (hR₀ hq)).trans (le_max_left _ _)
    refine ⟨?_, ?_⟩
    · refine (sq_le_sq₀ (norm_nonneg _) hRpos.le).1 ?_
      calc ‖flatCoord q‖ ^ 2 ≤ ‖q‖ ^ 2 := by
            simp [flatCoord, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Fin.sum_univ_three,
              sq_nonneg]
        _ ≤ R ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hn 2
    · have h2 := PiLp.norm_apply_le q 2
      rw [Real.norm_eq_abs, abs_le] at h2
      linarith
  obtain ⟨a, ha, haS, haη⟩ : ∃ a : ℝ, 0 < a ∧ (∀ q ∈ S, q 2 ≤ -(2 * a)) ∧ 2 * a < η ∧
      2 * a < R := by
    rcases S.eq_empty_or_nonempty with he | hne
    · exact ⟨min η R / 3, by positivity, by simp [he],
        by linarith [min_le_left η R, lt_min hη hRpos],
        by linarith [min_le_right η R, lt_min hη hRpos]⟩
    · obtain ⟨q₀, hq₀, hmax⟩ := hS.exists_isMaxOn hne (PiLp.continuous_apply 2 _ 2).continuousOn
      refine ⟨min (-(q₀ 2)) (min η R) / 3, ?_, fun q hq => ?_, ?_, ?_⟩
      · have := hS0 q₀ hq₀
        have : 0 < min (-(q₀ 2)) (min η R) := lt_min (by linarith) (lt_min hη hRpos)
        positivity
      · have h1 : q 2 ≤ q₀ 2 := hmax hq
        have := min_le_left (-(q₀ 2)) (min η R)
        linarith [hS0 q hq]
      · have := min_le_right (-(q₀ 2)) (min η R)
        linarith [min_le_left η R]
      · have := min_le_right (-(q₀ 2)) (min η R)
        linarith [min_le_right η R]
  obtain ⟨haη, haR⟩ := haη
  -- the two bumps
  let ρ : ContDiffBump (0 : EuclideanSpace ℝ (Fin 2)) := ⟨R, R + 1, hRpos, by linarith⟩
  let β : ContDiffBump (-((R + 2 * a) / 2) : ℝ) :=
    ⟨(R - 2 * a) / 2, (R - 2 * a) / 2 + a, by linarith, by linarith⟩
  set C : Set E3 := {q | ‖flatCoord q‖ ≤ R + 1 ∧ -(R + a) ≤ q 2 ∧ q 2 ≤ -a}
  have hC : IsCompact C := by
    refine Metric.isCompact_of_isClosed_isBounded ?_ ?_
    · have hz : Continuous fun q : E3 => q 2 := PiLp.continuous_apply 2 _ 2
      exact (isClosed_le flatCoord.continuous.norm continuous_const).inter
        ((isClosed_le continuous_const hz).inter (isClosed_le hz continuous_const))
    · refine (isBounded_closedBall (x := (0 : E3)) (r := 2 * (R + a + 1))).subset fun q hq => ?_
      rw [mem_closedBall_zero_iff]
      refine (sq_le_sq₀ (norm_nonneg _) (by positivity)).1 ?_
      have h1 : ‖flatCoord q‖ ^ 2 ≤ (R + a + 1) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) (by linarith [hq.1]) 2
      have h2 : q 2 ^ 2 ≤ (R + a + 1) ^ 2 := by
        obtain ⟨-, hz1, hz2⟩ := hq
        refine sq_le_sq' ?_ ?_ <;> linarith
      simp [flatCoord, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Fin.sum_univ_three] at h1 ⊢
      nlinarith
  -- one step, small, with a bump in the time
  let τ : ContDiffBump (1 : ℝ) := ⟨1 / 2, 1, by norm_num, by norm_num⟩
  set G : ℝ × E3 → ℝ × E3 := fun p =>
    (0, (τ p.1 * (ρ (flatCoord p.2) * β (p.2 2))) • up)
  have hG : ContDiff ℝ ∞ G := by
    have hz : ContDiff ℝ ∞ fun p : ℝ × E3 => p.2 2 :=
      (EuclideanSpace.proj (2 : Fin 3) : E3 →L[ℝ] ℝ).contDiff.comp contDiff_snd
    exact contDiff_const.prodMk
      (((τ.contDiff.comp contDiff_fst).mul
        ((ρ.contDiff.comp (flatCoord.contDiff.comp contDiff_snd)).mul
          (β.contDiff.comp hz))).smul contDiff_const)
  -- off `C` a point is not moved
  have hoff : ∀ q : E3, q ∉ C → ρ (flatCoord q) * β (q 2) = 0 := fun q hq => by
    by_contra hne
    obtain ⟨h1, h2⟩ := mul_ne_zero_iff.1 hne
    have hr : ρ.rOut = R + 1 ∧ β.rOut = (R - 2 * a) / 2 + a := ⟨rfl, rfl⟩
    refine hq ⟨?_, ?_, ?_⟩
    · by_contra! h
      exact h1 (ρ.zero_of_le_dist (by rw [dist_zero_right, hr.1]; exact h.le))
    all_goals
      by_contra! h
      refine h2 (β.zero_of_le_dist ?_)
      rw [Real.dist_eq, hr.2]
    · exact le_trans (by linarith) (neg_le_abs _)
    · exact le_trans (by linarith) (le_abs_self _)
  obtain ⟨Λ, hΛ⟩ : ∃ Λ : ℝ, ∀ p, ‖fderiv ℝ G p‖ ≤ Λ := by
    have hsupp : HasCompactSupport G := by
      refine HasCompactSupport.intro (K := Icc (0 : ℝ) 2 ×ˢ C) (isCompact_Icc.prod hC) ?_
      intro p hp
      rcases not_and_or.1 (mem_prod.not.1 hp) with ht | hq
      · have : τ p.1 = 0 := τ.zero_of_le_dist (by
          show 1 ≤ dist p.1 1
          rw [Real.dist_eq]
          rw [mem_Icc, not_and_or, not_le, not_le] at ht
          rcases ht with ht | ht
          · exact le_trans (by linarith) (neg_le_abs _)
          · exact le_trans (by linarith) (le_abs_self _))
        simp [G, this]
      · simp [G, hoff p.2 hq]
    exact (hsupp.fderiv ℝ).exists_bound_of_continuous (hG.continuous_fderiv (by simp))
  set d : ℝ := 1 / (2 * (max Λ 0 + 1)) with hd
  have hdpos : 0 < d := by positivity
  obtain ⟨K, hK, hKl, hKr⟩ := IsotopyExtension.exists_contDiff_inverse_id_add (n := ∞) (by simp)
    (g := fun p => d • G p) (hG.const_smul d) (c := 1 / 2) (by norm_num) fun p => by
      rw [← NNReal.coe_le_coe, coe_nnnorm, show fderiv ℝ (fun p => d • G p) p = d • fderiv ℝ G p
        from fderiv_const_smul (hG.differentiable (by simp) p) d, norm_smul, Real.norm_of_nonneg
        hdpos.le]
      calc d * ‖fderiv ℝ G p‖ ≤ d * (max Λ 0 + 1) := by
            gcongr
            linarith [hΛ p, le_max_left Λ 0]
        _ = _ := by
            rw [hd]
            have : max Λ 0 + 1 ≠ 0 := by positivity
            field_simp
            norm_num
  let h₀ : ℝ × E3 → E3 := fun p => p.2 + d • (G p).2
  let k₀ : ℝ × E3 → E3 := fun p => (K p).2
  have hpair : ∀ p : ℝ × E3, p + d • G p = (p.1, h₀ p) := fun p => by
    ext1 <;> simp [G, h₀]
  have hK1 : ∀ p : ℝ × E3, K p = (p.1, k₀ p) := fun p => by
    refine Prod.ext ?_ rfl
    have h := congrArg Prod.fst (hKr p)
    simpa [G] using h
  have hup : flatCoord up = 0 := by ext i; fin_cases i <;> simp [flatCoord, up]
  have hstep : IsPress C h₀ k₀ :=
    { smooth := contDiff_snd.add ((contDiff_snd.comp hG).const_smul d)
      smooth_inv := contDiff_snd.comp hK
      left := fun t q => by
        have h : K ((t, q) + d • G (t, q)) = (t, q) := hKl (t, q)
        rw [hpair] at h
        exact congrArg Prod.snd h
      right := fun t q => by
        have h : K (t, q) + d • G (K (t, q)) = (t, q) := hKr (t, q)
        rw [hpair, hK1] at h
        exact congrArg Prod.snd h
      zero := fun q => by
        have : τ (0 : ℝ) = 0 := τ.zero_of_le_dist (by simp [τ])
        simp [h₀, G, this]
      fixed := fun t q hq => by simp [h₀, G, hoff q hq]
      flat := fun t q => by simp [h₀, G, hup] }
  -- the repeated step
  have hiter : ∀ n : ℕ, ∃ h k, IsPress C h k ∧
      ∀ q, h (1, q) = (fun q => h₀ (1, q))^[n] q := fun n => by
    induction n with
    | zero => exact ⟨_, _, IsPress.id C, fun q => rfl⟩
    | succ n ih =>
      obtain ⟨h, k, hp, he⟩ := ih
      exact ⟨_, _, hp.comp hstep, fun q => by rw [iterate_succ_apply', ← he]⟩
  have hmove : ∀ q : E3, h₀ (1, q) 2 = q 2 + d * (ρ (flatCoord q) * β (q 2)) := fun q => by
    have : τ (1 : ℝ) = 1 := τ.one_of_mem_closedBall (by simp [τ])
    simp [h₀, G, up, this]
  -- points over the ball of radius `R` rise by `d` until they are above `-η`
  have hrise : ∀ n : ℕ, ∀ q : E3, ‖flatCoord q‖ ≤ R → -R ≤ q 2 → q 2 < 0 →
      flatCoord ((fun q => h₀ (1, q))^[n] q) = flatCoord q ∧
      min (-(2 * a)) (-R + n * d) ≤ ((fun q => h₀ (1, q))^[n] q) 2 ∧
      ((fun q => h₀ (1, q))^[n] q) 2 < 0 := fun n => by
    induction n with
    | zero => exact fun q h1 h2 h3 => ⟨rfl, (min_le_right _ _).trans (by simpa using h2), h3⟩
    | succ n ih =>
      intro q h1 h2 h3
      obtain ⟨e, hlo, hhi⟩ := ih q h1 h2 h3
      rw [iterate_succ_apply']
      set p := (fun q => h₀ (1, q))^[n] q
      refine ⟨by rw [hstep.flat, e], ?_, ?_⟩
      · rw [hmove, e, ρ.one_of_mem_closedBall (by simpa using h1)]
        by_cases hp : p 2 ≤ -(2 * a)
        · have hb : β (p 2) = 1 := β.one_of_mem_closedBall (by
            rw [mem_closedBall, Real.dist_eq, show β.rIn = (R - 2 * a) / 2 from rfl, abs_le]
            have : -R ≤ p 2 := le_trans
              (le_min (by linarith) (le_add_of_nonneg_right (by positivity))) hlo
            constructor <;> linarith)
          rw [hb]
          rcases min_le_iff.1 hlo with h | h
          · exact (min_le_left _ _).trans (by linarith)
          · refine (min_le_right _ _).trans ?_
            push_cast
            linarith
        · exact (min_le_left _ _).trans (by
            have := mul_nonneg hdpos.le (mul_nonneg (zero_le_one (α := ℝ)) (β.nonneg (x := p 2)))
            linarith)
      · by_contra hge
        have hmem : h₀ (1, p) ∉ C := fun hc => hge (by linarith [hc.2.2])
        have e1 : k₀ (1, h₀ (1, p)) = p := hstep.left 1 p
        have e2 : h₀ (1, h₀ (1, p)) = h₀ (1, p) := hstep.fixed 1 _ hmem
        have e3 : h₀ (1, p) = p := by
          have := congrArg (fun x => k₀ (1, x)) e2
          simpa [hstep.left] using this
        exact hge (e3.symm ▸ hhi)
  obtain ⟨n, hn⟩ := exists_nat_ge ((R - 2 * a) / d)
  rw [div_le_iff₀ hdpos] at hn
  obtain ⟨h, k, hp, he⟩ := hiter n
  refine ⟨h, k, C, hp.smooth, hp.smooth_inv, hC, fun q hq => lt_of_le_of_lt hq.2.2 (by linarith),
    hp.left, hp.right, hp.zero, hp.fixed, fun t q => ?_, fun q hq => ?_⟩
  · have h2 := hp.flat t q
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v 0) h2
    have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v 1) h2
    simp [flatCoord] at h0 h1
    exact ⟨h0, h1⟩
  · obtain ⟨-, hlo, hhi⟩ := hrise n q (hSR q hq).1 (hSR q hq).2 (hS0 q hq)
    rw [he]
    refine ⟨lt_of_lt_of_le (lt_min ?_ ?_) hlo, hhi⟩ <;> linarith

end FloerAnalysis
