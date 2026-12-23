import Canon.EulerStructure.Opposite
import Canon.GPPV.Conjecture.Proofs.ConjectureProofs.WRTVanishing
import Canon.GPPV.Conjecture.Proofs.ConjectureProofs.Weights
import Canon.GPPV.SurgerySum
import Canon.Lemmas.Plumbing.OneVertex
import Canon.Lemmas.Plumbing.ZhatLattice
import Canon.Lemmas.FurtherNotions.PlumbingWRT.Presentation

/-!
# The plumbing series of the projective space

The real projective space is presented by the tree with one vertex of weight `-2`, with the series
`-2 q ^ (-1/4)` and `2 q ^ (1/4)`.  They do not satisfy the formula of Gukov, Pei, Putrov and Vafa
with the coefficients `exp (2πi lk (a, b))`, in whichever order they are taken.  So the statement
that plumbing series satisfy it needs a first homology group of odd order.

## Main results

* `Plumbing.exists_zhatFunction_singleVertex_eq`: the two series
* `Manifold3.sum_radialLimit_ne_wrt_projectiveSpace`: they do not satisfy the formula
-/

open Filter Matrix Metric
open scoped Manifold ContDiff Topology

noncomputable section

namespace Plumbing

/-- **The series of the vertex of weight `-2`** are `-2 q ^ (-1/4)` and `2 q ^ (1/4)`. -/
theorem exists_zhatFunction_singleVertex_eq {b : Fin 1 → ℤ}
    (hb : (singleVertex (-2)).IsSpinCLabel b) : ∃ (c : ℂ) (e : ℚ), c ≠ 0 ∧ ∀ τ : ℂ, 0 < τ.im →
      (singleVertex (-2)).zhatFunction b τ = c * Complex.exp (2 * Real.pi * Complex.I * e * τ) := by
  have hdeg : (singleVertex (-2)).degree 0 = 0 := degree_oneVertex (-2)
  have h0 (x : Fin 1 → ℤ) : (b + 2 • (singleVertex (-2)).linkingMatrix *ᵥ x) 0 = b 0 - 4 * x 0 := by
    simp [singleVertex, linkingMatrix_oneVertex, mulVec, dotProduct]
    ring
  have hterm (τ : ℂ) (n : Fin 1 → ℤ) : (singleVertex (-2)).latticeTerm τ n =
      ((if n 0 = 2 then 1 else 0) - (if n 0 = 0 then 2 else 0) + (if n 0 = -2 then 1 else 0) : ℂ) *
        Complex.exp
          (2 * Real.pi * Complex.I * ((if n 0 = 0 then -1 / 4 else 1 / 4 : ℚ) : ℂ) * τ) := by
    rw [Graph.latticeTerm, Fin.prod_univ_one, hdeg, vertexCoeff_isolated, singleVertex,
      zhatExponent_oneVertex (by norm_num)]
    push_cast
    split_ifs <;> first | omega | (simp [*]; try norm_num)
  obtain ⟨m, hm⟩ : (2 : ℤ) ∣ b 0 := by
    have := hb 0
    rw [hdeg] at this
    exact Int.modEq_zero_iff_dvd.1 (by simpa using this)
  have hsum (S : Finset (Fin 1 → ℤ)) (hS : ∀ x ∉ S, b 0 - 4 * x 0 ≠ 0 ∧ b 0 - 4 * x 0 ≠ 2 ∧
      b 0 - 4 * x 0 ≠ -2) {τ : ℂ} (hτ : 0 < τ.im) : (singleVertex (-2)).zhatFunction b τ =
        ∑ x ∈ S, (singleVertex (-2)).latticeTerm τ
          (b + 2 • (singleVertex (-2)).linkingMatrix *ᵥ x) :=
    (Graph.hasSum_zhatFunction (Γ := singleVertex (-2))
      (isNegativeDefinite_oneVertex (by norm_num)) b hτ).1.unique
      (hasSum_sum_of_ne_finset_zero fun x hx => by
        obtain ⟨h1, h2, h3⟩ := hS x hx
        rw [hterm, h0, if_neg h1, if_neg h2, if_neg h3]
        simp)
  have hext {x : Fin 1 → ℤ} {c : ℤ} (h : x 0 = c) : x = fun _ => c :=
    funext fun v => by fin_cases v; exact h
  obtain ⟨c, rfl | rfl⟩ := Int.even_or_odd' m
  · refine ⟨-2, -1 / 4, by norm_num, fun τ hτ => ?_⟩
    rw [hsum {fun _ => c} (fun x hx => ?_) hτ, Finset.sum_singleton, hterm, h0, hm]
    · simp [show 2 * (2 * c) - 4 * c = 0 by ring]
    · have : x 0 ≠ c := fun h => hx (Finset.mem_singleton.2 (hext h))
      omega
  · refine ⟨2, 1 / 4, by norm_num, fun τ hτ => ?_⟩
    rw [hsum {fun _ => c, fun _ => c + 1} (fun x hx => ?_) hτ, Finset.sum_pair, hterm, hterm, h0,
      h0, hm]
    · simp [show 2 * (2 * c + 1) - 4 * c = 2 by ring,
        show 2 * (2 * c + 1) - 4 * (c + 1) = -2 by ring]
      ring
    · exact fun h => by simpa using congrFun h 0
    · have h1 : x 0 ≠ c := fun h => hx (by simp [hext h])
      have h2 : x 0 ≠ c + 1 := fun h => hx (by simp [hext h])
      omega

end Plumbing

namespace Manifold3

open ConjectureProofs.GPPV

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [T2Space M] [CompactSpace M] [TopologicalSpace.MetrizableSpace M]
  {o : Manifold.Orientation (𝓡 3) M}
  {L : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1} {T : Knot.Tube L}
  {φ : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → M}

open Classical in
/-- **The plumbing series of the projective space do not satisfy the formula.**  The tree with one
vertex of weight `-2` presents the real projective space, whose first homology has order `2`.  For
odd `k ≥ 3` its invariant `τ_k` is `0`.  But the double sum of the formula is then a non-zero
multiple of the limit of one of the two series, for every bijection `ι` and every choice of labels
`b` for the structures. -/
theorem sum_radialLimit_ne_wrt_projectiveSpace
    (h : (Plumbing.singleVertex (-2)).IsPlumbingPresentation T o φ) {lk : H1 M → H1 M → ℚ}
    (hlk : ∀ y z x, Manifold.IsLinkingValue o y z x ↔ x = (lk y z : AddCircle (1 : ℚ)))
    {ι : Euler M ≃ H1 M} (hι : ∀ σ, ι σ.conj = -ι σ) {b : Euler M → Fin 1 → ℤ}
    (hb : ∀ σ, (Plumbing.singleVertex (-2)).IsSpinCLabel (b σ)) {k : ℕ} (hk : Odd k) (hk3 : 3 ≤ k)
    {R : Euler M → ℂ} (hR : ∀ σ, Tendsto (fun t : ℝ =>
      (Plumbing.singleVertex (-2)).zhatFunction (b σ) (1 / (k : ℂ) + t * Complex.I)) (𝓝[>] 0)
        (𝓝 (R σ)))
    {u : ℂˣ} (hu : (u : ℂ) = -Complex.exp (Real.pi * Complex.I / (2 * k))) {τ : ℂ}
    (hτ : WRT.IsValue k u M o τ) {A : Finset (H1 M)} {B : Finset (Euler M)}
    (hA : ∀ x, ∃! y, y ∈ A ∧ (x = y ∨ x = -y)) (hB : ∀ σ, ∃! y, y ∈ B ∧ (σ = y ∨ σ = y.conj)) :
    ((√(2 / k) * Real.sin (Real.pi / k) : ℝ) : ℂ) * τ ≠
      (Complex.I * (√(2 * k) : ℝ))⁻¹ * ∑ x ∈ A, ∑ σ ∈ B,
        Complex.exp (2 * Real.pi * Complex.I * k * (lk x x : ℂ)) *
          ((∑ y ∈ {x, -x}, Complex.exp (2 * Real.pi * Complex.I * (lk y (ι σ) : ℂ))) /
            (√(firstHomologyOrder M : ℝ) : ℝ)) /
          (if σ = σ.conj then 2 else 1) * R σ := by
  have hdet : (Plumbing.singleVertex (-2)).linkingMatrix.det = -2 := by
    rw [det_fin_one, Plumbing.singleVertex, Plumbing.linkingMatrix_oneVertex]
    rfl
  have hM := FurtherNotions.PlumbingWRT.isRationalHomologySphere h (by rw [hdet]; norm_num)
  have hcard : Nat.card (H1 M) = 2 := by
    have hs := (Manifold3.isOrientedDehnSurgery_iff_exists_isSurgeryMap _ _ _ _ _).2 ⟨φ, h.2.2⟩
    have : SimplyConnectedSpace (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :=
      EuclideanSpace.simplyConnectedSpace_sphere (n := 3) (by norm_num)
    have : PathConnectedSpace M := hs.pathConnectedSpace
    have h1 := hs.firstHomologyOrder_eq_natAbs_det
    rwa [FurtherNotions.PlumbingWRT.surgeryRelationMatrix_eq h, hdet] at h1
  obtain ⟨lk', hlk', hadd, hsymm, hnd⟩ := exists_linkingForm hM o
  have hl (x y) : (lk x y : AddCircle (1 : ℚ)) = lk' x y := (hlk' x y _).1 ((hlk x y _).2 rfl)
  simp only [← hl] at hadd hsymm hnd
  have h0 (y) : (lk 0 y : AddCircle (1 : ℚ)) = 0 := by simpa using hadd 0 0 y
  obtain ⟨t, ht, htu⟩ := (Nat.card_eq_two_iff' (0 : H1 M)).1 hcard
  have hx (x : H1 M) : x = 0 ∨ x = t := or_iff_not_imp_left.2 fun hx => htu x hx
  have h2t : t + t = 0 := (hx _).resolve_right fun h => ht (by simpa using h)
  have hneg (x : H1 M) : -x = x := by
    obtain rfl | rfl := hx x
    · exact neg_zero
    · exact neg_eq_of_add_eq_zero_left h2t
  have hhalf : (lk t t : AddCircle (1 : ℚ)) = ((1 / 2 : ℚ) : AddCircle (1 : ℚ)) := by
    have h1 : ((lk t t + lk t t : ℚ) : AddCircle (1 : ℚ)) = 0 := by
      rw [AddCircle.coe_add, ← hadd, h2t, h0]
    obtain ⟨n, hn⟩ := (AddCircle.coe_eq_zero_iff 1).1 h1
    obtain ⟨m, rfl | rfl⟩ := Int.even_or_odd' n
    · refine absurd (hnd t fun z => ?_) ht
      obtain rfl | rfl := hx z
      · rw [hsymm, h0]
      · exact (AddCircle.coe_eq_zero_iff 1).2 ⟨m, by push_cast [zsmul_eq_mul] at hn ⊢; linarith⟩
    · rw [← sub_eq_zero, ← AddCircle.coe_sub]
      exact (AddCircle.coe_eq_zero_iff 1).2 ⟨m, by push_cast [zsmul_eq_mul] at hn ⊢; linarith⟩
  have hτ0 : τ = 0 := value_eq_zero hM o hk3 hk hu hτ t (by rw [two_nsmul, h2t])
    ((hlk t t _).2 hhalf.symm)
  have hconj (σ : Euler M) : σ.conj = σ := ι.injective ((hι σ).trans (hneg _))
  have hA' : A = {0, t} := by
    ext x
    obtain ⟨y, ⟨hy, hxy⟩, -⟩ := hA x
    rw [hneg, or_self] at hxy
    simpa [hxy ▸ hy] using hx x
  have hB' : B = {ι.symm 0, ι.symm t} := by
    ext σ
    obtain ⟨y, ⟨hy, hxy⟩, -⟩ := hB σ
    rw [hconj, or_self] at hxy
    simpa [hxy ▸ hy, ← ι.eq_symm_apply] using hx (ι σ)
  have hR0 (σ) : R σ ≠ 0 := by
    obtain ⟨c, e, hc, he⟩ := Plumbing.exists_zhatFunction_singleVertex_eq (hb σ)
    have hlim : Tendsto (fun t : ℝ => c * Complex.exp (2 * Real.pi * Complex.I * e *
        (1 / (k : ℂ) + t * Complex.I))) (𝓝[>] 0) (𝓝 (c * Complex.exp (2 * Real.pi * Complex.I * e *
          (1 / (k : ℂ) + (0 : ℝ) * Complex.I)))) :=
      (Continuous.tendsto (by fun_prop) 0).mono_left nhdsWithin_le_nhds
    rw [tendsto_nhds_unique (hR σ) (hlim.congr' ?_)]
    · exact mul_ne_zero hc (Complex.exp_ne_zero _)
    · filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
      rw [he _ (by simpa using ht)]
  have hexp (x y) : Complex.exp (2 * Real.pi * Complex.I * (lk x y : ℂ)) =
      if x = t ∧ y = t then -1 else 1 := by
    rw [← circleExp_coe]
    split_ifs with hxy
    · rw [hxy.1, hxy.2, hhalf, circleExp_coe, ← Complex.exp_pi_mul_I]
      congr 1
      push_cast
      ring
    · rw [show (lk x y : AddCircle (1 : ℚ)) = 0 from ?_, AddChar.map_zero_eq_one]
      obtain rfl | rfl := hx x
      · exact h0 y
      · rw [(hx y).resolve_right fun h => hxy ⟨rfl, h⟩, hsymm, h0]
  have hexpk (x) : Complex.exp (2 * Real.pi * Complex.I * k * (lk x x : ℂ)) =
      if x = t then -1 else 1 := by
    rw [show 2 * Real.pi * Complex.I * k * (lk x x : ℂ) =
      k * (2 * Real.pi * Complex.I * (lk x x : ℂ)) by ring, Complex.exp_nat_mul, hexp]
    by_cases hxt : x = t
    · rw [if_pos ⟨hxt, hxt⟩, if_pos hxt, hk.neg_one_pow]
    · rw [if_neg fun h => hxt h.1, if_neg hxt, one_pow]
  simp only [hneg, hconj, Finset.pair_eq_singleton, Finset.sum_singleton, if_true, hexp, hexpk]
  rw [hτ0, mul_zero, hA', hB', Finset.sum_pair ht.symm, Finset.sum_pair, Finset.sum_pair]
  · simp only [ht.symm, ι.apply_symm_apply, false_and, and_false, and_self, if_false, if_true]
    have hk0 : (k : ℝ) ≠ 0 := by positivity
    have h1 : Complex.I * ((√(2 * k) : ℝ) : ℂ) ≠ 0 := mul_ne_zero Complex.I_ne_zero
      (Complex.ofReal_ne_zero.2 (Real.sqrt_ne_zero'.2 (by positivity)))
    have h2 : ((√(firstHomologyOrder M : ℝ) : ℝ) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.2 (Real.sqrt_ne_zero'.2 (by rw [firstHomologyOrder, hcard]; norm_num))
    refine ((mul_ne_zero (inv_ne_zero h1) (div_ne_zero (hR0 (ι.symm t)) h2)).symm.trans_eq ?_)
    ring
  all_goals exact fun h => ht (by simpa using h.symm)

end Manifold3
