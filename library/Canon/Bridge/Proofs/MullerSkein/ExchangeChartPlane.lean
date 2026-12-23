import Canon.Lemmas.Skein.BoundaryOrder
import Canon.Other.Proofs.Lemmas.Analysis.SlopeWithin
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Straightening two curves which leave the edge of the half-plane

Two curves in the half-plane which leave the origin with the velocities `(1, σ)` and `(1, σ')`,
`σ < σ'`, are the images of the lines of slope `-1` and `1` under a map of a small half-square
which is injective, preserves the orientation and keeps the edge.

## Main results

* `Canon.MarkedSurface.exists_straightening`: the map.
-/

noncomputable section

open Set Filter Topology
open scoped ContDiff

namespace Canon.MarkedSurface

/-- The half-square of half-side `ρ`. -/
abbrev edgeSquare (ρ : ℝ) : Set (EuclideanSpace ℝ (Fin 2)) :=
  {z | z 0 ∈ Icc 0 ρ ∧ |z 1| ≤ ρ}

/-- The norm of a vector of the plane is at most the sum of its absolute coordinates. -/
lemma norm_le_abs_add_abs (v : (EuclideanSpace ℝ (Fin 2))) : ‖v‖ ≤ |v 0| + |v 1| := by
  rw [EuclideanSpace.norm_eq, Real.sqrt_le_left (by positivity), Fin.sum_univ_two]
  simp only [Real.norm_eq_abs]
  nlinarith [mul_nonneg (abs_nonneg (v 0)) (abs_nonneg (v 1))]

/-- A coordinate of a vector of the plane is at most its norm. -/
lemma abs_apply_le_norm (v : (EuclideanSpace ℝ (Fin 2))) (k : Fin 2) : |v k| ≤ ‖v‖ :=
  (Real.norm_eq_abs (v k)).symm.trans_le (PiLp.norm_apply_le v k)

/-- The half-square is convex. -/
lemma convex_edgeSquare (ρ : ℝ) : Convex ℝ (edgeSquare ρ) := by
  intro x hx y hy a b ha hb hab
  have h0 := convex_Icc (0 : ℝ) ρ hx.1 hy.1 ha hb hab
  have h1 := convex_Icc (-ρ) ρ (abs_le.1 hx.2) (abs_le.1 hy.2) ha hb hab
  exact ⟨by simpa using h0, abs_le.2 (by simpa using h1)⟩

/-- The derivative at the origin of the straightening: `(u₀, u₁) ↦ (u₀, m u₀ + d u₁)`. -/
def straightLin (m d : ℝ) : (EuclideanSpace ℝ (Fin 2)) →L[ℝ] (EuclideanSpace ℝ (Fin 2)) :=
  (EuclideanSpace.proj (0 : Fin 2) : (EuclideanSpace ℝ (Fin 2)) →L[ℝ] ℝ).smulRight !₂[1, m] +
    (EuclideanSpace.proj (1 : Fin 2) : (EuclideanSpace ℝ (Fin 2)) →L[ℝ] ℝ).smulRight !₂[0, d]

/-- The coordinates of the derivative at the origin. -/
lemma straightLin_apply (m d : ℝ) (u : (EuclideanSpace ℝ (Fin 2))) :
    straightLin m d u 0 = u 0 ∧ straightLin m d u 1 = m * u 0 + d * u 1 := by
  constructor
  · simp [straightLin]
  · simp [straightLin]
    ring

/-- The derivative at the origin is bounded below. -/
lemma norm_le_straightLin (m : ℝ) {d : ℝ} (hd : 0 < d) (u : (EuclideanSpace ℝ (Fin 2))) :
    ‖u‖ ≤ (1 + (1 + |m|) / d) * ‖straightLin m d u‖ := by
  obtain ⟨e0, e1⟩ := straightLin_apply m d u
  have h0 := abs_apply_le_norm (straightLin m d u) 0
  have h1 := abs_apply_le_norm (straightLin m d u) 1
  rw [e0] at h0
  rw [e1] at h1
  have h2 : |d * u 1| ≤ (1 + |m|) * ‖straightLin m d u‖ := by
    have := abs_sub (m * u 0 + d * u 1) (m * u 0)
    rw [add_sub_cancel_left, abs_mul m] at this
    nlinarith [mul_le_mul_of_nonneg_left h0 (abs_nonneg m)]
  rw [abs_mul, abs_of_pos hd] at h2
  refine (norm_le_abs_add_abs u).trans ?_
  rw [add_mul, one_mul, div_mul_eq_mul_div]
  exact add_le_add h0 ((le_div_iff₀ hd).2 (by linarith))

/-- The map through two curves: their mean, moved by a multiple of their divided difference. -/
def straightMap (U : Bool → ℝ → (EuclideanSpace ℝ (Fin 2))) (g : ℝ → (EuclideanSpace ℝ (Fin 2)))
    (z : (EuclideanSpace ℝ (Fin 2))) : (EuclideanSpace ℝ (Fin 2)) :=
  (1 / 2 : ℝ) • (U false (z 0) + U true (z 0)) + (z 1 / 2) • g (z 0)

/-- **Straightening.** Two curves leaving the origin into the half-plane in different directions
are the images of the lines of slope `∓ 1` under a map of a small half-square. -/
theorem exists_straightening {U : Bool → ℝ → (EuclideanSpace ℝ (Fin 2))} {σ : Bool → ℝ} {η : ℝ}
    (hη : 0 < η)
    (hU : ∀ k, ContDiffOn ℝ ∞ (U k) (Ico 0 η)) (h0 : ∀ k, U k 0 = 0)
    (hd : ∀ k, derivWithin (U k) (Ico 0 η) 0 = !₂[1, σ k]) (hσ : σ false < σ true) :
    ∃ ρ, 0 < ρ ∧ ρ < η ∧ ∃ Φ : (EuclideanSpace ℝ (Fin 2)) → (EuclideanSpace ℝ (Fin 2)),
        ContDiffOn ℝ ∞ Φ (edgeSquare ρ) ∧
      InjOn Φ (edgeSquare ρ) ∧
      (∀ z ∈ edgeSquare ρ, ∃ D : (EuclideanSpace ℝ (Fin 2)) →L[ℝ] (EuclideanSpace ℝ (Fin 2)),
          HasFDerivWithinAt Φ D (edgeSquare ρ) z ∧
        0 < LinearMap.det (D : (EuclideanSpace ℝ (Fin 2)) →ₗ[ℝ] (EuclideanSpace ℝ (Fin 2)))) ∧
      (∀ z ∈ edgeSquare ρ, 0 ≤ Φ z 0 ∧ (Φ z 0 = 0 ↔ z 0 = 0)) ∧
      (∀ z ∈ edgeSquare ρ, ∀ i, |Φ z i| ≤ 2) ∧ Φ 0 = 0 ∧
      ∀ k, ∀ X ∈ Icc (0 : ℝ) ρ, Φ !₂[X, cond k X (-X)] = U k X := by
  obtain ⟨G, hG, hGeq, hG0⟩ := Canon.exists_eq_smul_slope (P := ℝ) (J := univ) convex_univ
    uniqueDiffOn_univ hη (f := fun q => U true q.2 - U false q.2)
    (((hU true).comp contDiffOn_snd fun q hq => hq.2).sub
      ((hU false).comp contDiffOn_snd fun q hq => hq.2))
    (fun s _ => by simp [h0])
  set g : ℝ → (EuclideanSpace ℝ (Fin 2)) := fun X => G (0, X) with hg
  have hgs : ContDiffOn ℝ ∞ g (Ico 0 η) :=
    hG.comp (contDiff_const.prodMk contDiff_id).contDiffOn fun X hX => ⟨mem_univ _, hX⟩
  have hgU : ∀ X ∈ Ico (0 : ℝ) η, U true X - U false X = X • g X := fun X hX =>
    hGeq 0 (mem_univ _) X hX
  have h0η : (0 : ℝ) ∈ Ico 0 η := ⟨le_rfl, hη⟩
  have hdU : ∀ k, HasDerivWithinAt (U k) !₂[1, σ k] (Ico 0 η) 0 := fun k =>
    hd k ▸ ((hU k).differentiableOn (by simp) 0 h0η).hasDerivWithinAt
  have hg0 : g 0 = !₂[0, σ true - σ false] := by
    rw [hg]
    dsimp only
    rw [hG0 0 (mem_univ _)]
    refine (((hdU true).sub (hdU false)).derivWithin (uniqueDiffOn_Ico 0 η 0 h0η)).trans ?_
    ext i
    fin_cases i <;> simp
  set D : Set (EuclideanSpace ℝ (Fin 2)) := {z | z 0 ∈ Ico 0 η} with hD
  have hDc : Convex ℝ D := (convex_Ico 0 η).linear_preimage
    ((EuclideanSpace.proj (0 : Fin 2) : (EuclideanSpace ℝ (Fin 2)) →L[ℝ] ℝ) :
        (EuclideanSpace ℝ (Fin 2)) →ₗ[ℝ] ℝ)
  have hDu : UniqueDiffOn ℝ D := uniqueDiffOn_convex hDc ⟨!₂[η / 2, 0], by
    refine mem_interior.2 ⟨{z | z 0 ∈ Ioo 0 η}, fun z hz => Ioo_subset_Ico_self hz,
      isOpen_Ioo.preimage (EuclideanSpace.proj (0 : Fin 2)).continuous, ?_⟩
    simp [half_pos hη, half_lt_self hη]⟩
  set Φ := straightMap U g with hΦ
  have hp : ∀ i : Fin 2, ContDiff ℝ ∞ fun z : (EuclideanSpace ℝ (Fin 2)) => z i := fun i =>
      contDiff_piLp_apply 2
  have hΦs : ContDiffOn ℝ ∞ Φ D := by
    have hm : MapsTo (fun z : (EuclideanSpace ℝ (Fin 2)) => z 0) D (Ico 0 η) := fun z hz => hz
    exact ((contDiffOn_const (c := (1 / 2 : ℝ))).smul
      (((hU false).comp (hp 0).contDiffOn hm).add ((hU true).comp (hp 0).contDiffOn hm))).add
        (((hp 1).div_const 2).contDiffOn.smul (hgs.comp (hp 0).contDiffOn hm))
  set m := (σ false + σ true) / 2 with hm
  set d := (σ true - σ false) / 2 with hdd
  have hdpos : 0 < d := by rw [hdd]; linarith
  have h0D : (0 : (EuclideanSpace ℝ (Fin 2))) ∈ D := by simp [hD, hη]
  have hΦ0 : Φ 0 = 0 := by simp [hΦ, straightMap, h0]
  -- the derivative at the origin
  have hA : HasFDerivWithinAt Φ (straightLin m d) D 0 := by
    have hx : HasFDerivWithinAt (fun z : (EuclideanSpace ℝ (Fin 2)) => z 0)
        (EuclideanSpace.proj (0 : Fin 2) : (EuclideanSpace ℝ (Fin 2)) →L[ℝ] ℝ) D 0 :=
      (EuclideanSpace.proj (0 : Fin 2) : (EuclideanSpace ℝ (Fin 2)) →L[ℝ] ℝ).hasFDerivWithinAt
    have hy : HasFDerivWithinAt (fun z : (EuclideanSpace ℝ (Fin 2)) => z 1 / 2)
        ((2 : ℝ)⁻¹ • (EuclideanSpace.proj (1 : Fin 2) : (EuclideanSpace ℝ (Fin 2)) →L[ℝ] ℝ)) D 0 :=
      ((EuclideanSpace.proj (1 : Fin 2) : (EuclideanSpace ℝ (Fin 2))
          →L[ℝ] ℝ).hasFDerivWithinAt.const_smul
        (2 : ℝ)⁻¹).congr (fun z _ => by simp [div_eq_inv_mul]) (by simp)
    have hk : ∀ k, HasFDerivWithinAt (fun z : (EuclideanSpace ℝ (Fin 2)) => U k (z 0))
        ((EuclideanSpace.proj (0 : Fin 2) : (EuclideanSpace ℝ (Fin 2)) →L[ℝ] ℝ).smulRight
            !₂[1, σ k]) D 0 := fun k =>
      (HasFDerivWithinAt.comp (g := U k) (f := fun z : (EuclideanSpace ℝ (Fin 2)) => z 0)
          (0 : (EuclideanSpace ℝ (Fin 2)))
        (hdU k).hasFDerivWithinAt hx fun z hz => hz).congr_fderiv (by ext v; simp)
    have hgd : HasFDerivWithinAt (fun z : (EuclideanSpace ℝ (Fin 2)) => g (z 0))
        ((EuclideanSpace.proj (0 : Fin 2) : (EuclideanSpace ℝ (Fin 2)) →L[ℝ] ℝ).smulRight
            (derivWithin g (Ico 0 η) 0))
        D 0 :=
      (HasFDerivWithinAt.comp (g := g) (f := fun z : (EuclideanSpace ℝ (Fin 2)) => z 0)
          (0 : (EuclideanSpace ℝ (Fin 2)))
        (hgs.differentiableOn (by simp) 0 h0η).hasDerivWithinAt.hasFDerivWithinAt hx
        fun z hz => hz).congr_fderiv (by ext v; simp)
    refine ((((hk false).add (hk true)).const_smul (1 / 2 : ℝ)).add (hy.smul hgd)).congr_fderiv ?_
    ext v i
    fin_cases i <;> simp [straightLin, hg0, hm, hdd] <;> ring
  have hfd : fderivWithin ℝ Φ D 0 = straightLin m d := hA.fderivWithin (hDu 0 h0D)
  have hcont : ContinuousWithinAt (fun z => fderivWithin ℝ Φ D z) D 0 :=
    hΦs.continuousOn_fderivWithin hDu (by simp) 0 h0D
  set K := 1 + (1 + |m|) / d with hK
  have hK1 : 1 ≤ K := by
    rw [hK]
    linarith [div_nonneg (add_nonneg zero_le_one (abs_nonneg m)) hdpos.le]
  set c : ℝ := 1 / (2 * K) with hc
  have hc0 : 0 < c := by positivity
  have hc2 : c ≤ 1 / 2 := by
    rw [hc, div_le_div_iff₀ (by positivity) two_pos]
    linarith
  -- a small half-square
  obtain ⟨ε, hε, hball⟩ : ∃ ε > 0, ∀ z ∈ D, ‖z‖ < ε →
      ‖fderivWithin ℝ Φ D z - straightLin m d‖ ≤ c ∧
        0 < LinearMap.det (fderivWithin ℝ Φ D z : (EuclideanSpace ℝ (Fin 2)) →ₗ[ℝ]
            (EuclideanSpace ℝ (Fin 2))) ∧ ‖Φ z‖ ≤ 2 := by
    have e1 : ∀ᶠ z in 𝓝[D] 0, ‖fderivWithin ℝ Φ D z - straightLin m d‖ ≤ c :=
      ((hcont.sub continuousWithinAt_const).norm).eventually
        (eventually_le_nhds (by simpa [hfd] using hc0))
    have e2 : ∀ᶠ z in 𝓝[D] 0, 0 < LinearMap.det
        (fderivWithin ℝ Φ D z : (EuclideanSpace ℝ (Fin 2)) →ₗ[ℝ] (EuclideanSpace ℝ (Fin 2))) := by
      have hf : Continuous fun L : (EuclideanSpace ℝ (Fin 2)) →L[ℝ] (EuclideanSpace ℝ (Fin 2)) =>
          LinearMap.det (L : (EuclideanSpace ℝ (Fin 2)) →ₗ[ℝ] (EuclideanSpace ℝ (Fin 2))) := by
        simp only [Skein.HalfPlaneBoundary.det_eq]
        have happ : ∀ (v : (EuclideanSpace ℝ (Fin 2))) (i : Fin 2), Continuous fun L :
            (EuclideanSpace ℝ (Fin 2)) →L[ℝ] (EuclideanSpace ℝ (Fin 2)) => L v i :=
          fun v i => (PiLp.continuous_apply 2 _ i).comp (continuous_eval_const v)
        exact ((happ _ _).mul (happ _ _)).sub ((happ _ _).mul (happ _ _))
      refine (hf.continuousAt.comp_continuousWithinAt hcont).eventually (eventually_gt_nhds ?_)
      rw [Function.comp_apply, hfd, Skein.HalfPlaneBoundary.det_eq, (straightLin_apply m d _).1,
        (straightLin_apply m d _).1, (straightLin_apply m d _).2, (straightLin_apply m d _).2]
      simpa using hdpos
    have e3 : ∀ᶠ z in 𝓝[D] 0, ‖Φ z‖ ≤ 2 :=
      ((hΦs.continuousOn 0 h0D).norm).eventually (eventually_le_nhds (by simp [hΦ0]))
    obtain ⟨ε, hε, hs⟩ := Metric.mem_nhdsWithin_iff.1 (e1.and (e2.and e3))
    exact ⟨ε, hε, fun z hz hn => hs ⟨by simpa using hn, hz⟩⟩
  set ρ := min (η / 2) (ε / 3) with hρ
  have hρ0 : 0 < ρ := lt_min (half_pos hη) (by linarith)
  have hρη : ρ < η := (min_le_left _ _).trans_lt (half_lt_self hη)
  have hsub : edgeSquare ρ ⊆ D := fun z hz => ⟨hz.1.1, hz.1.2.trans_lt hρη⟩
  have hsmall : ∀ z ∈ edgeSquare ρ, ‖z‖ < ε := fun z hz => by
    refine (norm_le_abs_add_abs z).trans_lt ?_
    rw [abs_of_nonneg hz.1.1]
    linarith [hz.1.2, hz.2, min_le_right (η / 2) (ε / 3), hρ]
  have hder : ∀ z ∈ edgeSquare ρ, HasFDerivWithinAt Φ (fderivWithin ℝ Φ D z) (edgeSquare ρ) z :=
    fun z hz => ((hΦs.differentiableOn (by simp) z (hsub hz)).hasFDerivWithinAt).mono hsub
  have hmvt : ∀ x ∈ edgeSquare ρ, ∀ y ∈ edgeSquare ρ,
      ‖Φ y - Φ x - straightLin m d (y - x)‖ ≤ c * ‖y - x‖ := fun x hx y hy =>
    (convex_edgeSquare ρ).norm_image_sub_le_of_norm_hasFDerivWithin_le' hder
      (fun z hz => (hball z (hsub hz) (hsmall z hz)).1) hx hy
  refine ⟨ρ, hρ0, hρη, Φ, hΦs.mono hsub, fun x hx y hy e => ?_,
    fun z hz => ⟨_, hder z hz, (hball z (hsub hz) (hsmall z hz)).2.1⟩, fun z hz => ?_,
    fun z hz i => (abs_apply_le_norm _ i).trans (hball z (hsub hz) (hsmall z hz)).2.2, hΦ0,
    fun k X hX => ?_⟩
  · have h := hmvt x hx y hy
    rw [e, sub_self, zero_sub, norm_neg] at h
    have h' := norm_le_straightLin m hdpos (y - x)
    rw [← hK] at h'
    have h'' : ‖y - x‖ ≤ K * (c * ‖y - x‖) :=
      h'.trans (mul_le_mul_of_nonneg_left h (zero_le_one.trans hK1))
    rw [← mul_assoc, show K * c = 1 / 2 by rw [hc]; field_simp] at h''
    exact (sub_eq_zero.1 (norm_le_zero_iff.1 (by linarith))).symm
  · have hz' : !₂[(0 : ℝ), z 1] ∈ edgeSquare ρ := ⟨by simp [hρ0.le], by simpa using hz.2⟩
    have he : Φ !₂[(0 : ℝ), z 1] 0 = 0 := by simp [hΦ, straightMap, h0, hg0]
    have hn : ‖z - !₂[(0 : ℝ), z 1]‖ ≤ z 0 :=
      (norm_le_abs_add_abs _).trans (by simp [abs_of_nonneg hz.1.1])
    have h := (abs_apply_le_norm _ 0).trans (hmvt _ hz' z hz)
    rw [PiLp.sub_apply, PiLp.sub_apply, he, sub_zero, (straightLin_apply m d _).1] at h
    replace h := h.trans (mul_le_mul hc2 hn (norm_nonneg _) (by norm_num))
    simp only [PiLp.sub_apply, Matrix.cons_val_zero, sub_zero, abs_le] at h
    refine ⟨by linarith [hz.1.1], fun e => by linarith [hz.1.1], fun e => ?_⟩
    rw [e] at h
    linarith
  · have hX' : X ∈ Ico (0 : ℝ) η := ⟨hX.1, hX.2.trans_lt hρη⟩
    have h2 : ∀ s : ℝ, (s / 2) • g X = (1 / 2 : ℝ) • (s • g X) := fun s => by
      rw [smul_smul, one_div_mul_eq_div]
    cases k <;>
      simp only [hΦ, straightMap, Matrix.cons_val_zero, Matrix.cons_val_one, cond_true,
        cond_false, h2, neg_smul, ← hgU X hX'] <;>
      module

end Canon.MarkedSurface
