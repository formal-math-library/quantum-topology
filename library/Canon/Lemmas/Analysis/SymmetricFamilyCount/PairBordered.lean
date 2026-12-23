/-
Operators bordered by one line and the flows of their families.
-/
import Canon.Lemmas.Analysis.SymmetricFamilyCount.Parity
import Canon.Lemmas.SpectralFlow.CompactResolvent.Stabilization

/-!
# Operators bordered by one line

An operator with compact resolvent bordered by one vector is an operator with compact resolvent on
the Hilbert sum with one line.  With border zero and corner one the bordered operators of
`SymmetricFamilyCount.borderedSum` split off a constant line, so they have the flows of these
operators, and the flow does not depend on the border as long as it vanishes at the start and
pairs positively with the kernel at the end.

## Main definitions and results

* `SymmetricFamilyCount.pairBordered`: the operator.
* `SymmetricFamilyCount.compactResolvent_pairBordered`: it has compact resolvent.
* `SymmetricFamilyCount.segmentFlow_borderedSum_corner_one`: the split line.
* `SymmetricFamilyCount.segmentFlow_pairBordered_eq_of_pos`: change of the border.
-/

open Set Filter Topology AffineMap
open scoped RealInnerProductSpace

noncomputable section

namespace SymmetricFamilyCount

variable {D H : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D] [NormedAddCommGroup H]
  [InnerProductSpace ℝ H]

/-- `H × ℝ` as a Hilbert sum. -/
def toPairSum : (H × ℝ) ≃L[ℝ] WithLp 2 (H × ℝ) :=
  (WithLp.prodContinuousLinearEquiv 2 ℝ H ℝ).symm

theorem inner_toPairSum (p q : H × ℝ) :
    ⟪toPairSum p, toPairSum q⟫ = ⟪p.1, q.1⟫ + p.2 * q.2 := by
  simp [toPairSum, WithLp.prod_inner_apply, mul_comm]

/-- The inclusion of the domain of the operators bordered by one line. -/
def pairIncl (j : D →L[ℝ] H) : D × ℝ →L[ℝ] WithLp 2 (H × ℝ) :=
  (toPairSum (H := H) : H × ℝ →L[ℝ] _) ∘L j.prodMap (.id ℝ ℝ)

theorem pairIncl_apply (j : D →L[ℝ] H) (p : D × ℝ) : pairIncl j p = toPairSum (j p.1, p.2) :=
  rfl

/-- The operator `(w, c) ↦ (A w + c v, ⟪v, j w⟫)`. -/
def pairBordered (j A : D →L[ℝ] H) (v : H) : D × ℝ →L[ℝ] WithLp 2 (H × ℝ) :=
  (toPairSum (H := H) : H × ℝ →L[ℝ] _) ∘L
    (A ∘L .fst ℝ D ℝ + (ContinuousLinearMap.snd ℝ D ℝ).smulRight v).prod
      ((innerSL ℝ v ∘L j) ∘L .fst ℝ D ℝ)

theorem pairBordered_apply (j A : D →L[ℝ] H) (v : H) (p : D × ℝ) :
    pairBordered j A v p = toPairSum (A p.1 + p.2 • v, ⟪v, j p.1⟫) := by
  simp [pairBordered]

theorem continuous_pairBordered (j : D →L[ℝ] H) :
    Continuous fun q : (D →L[ℝ] H) × H => pairBordered j q.1 q.2 := by
  have hprod : ∀ (f : D × ℝ →L[ℝ] H) (g : D × ℝ →L[ℝ] ℝ),
      f.prod g = .inl ℝ H ℝ ∘L f + .inr ℝ H ℝ ∘L g := fun f g => by
    ext <;> simp
  have hsr : ∀ (f : D × ℝ →L[ℝ] ℝ) (y : H),
      f.smulRight y = ContinuousLinearMap.smulRightL ℝ (D × ℝ) H f y := fun f y => rfl
  unfold pairBordered
  simp only [hprod, hsr]
  fun_prop

variable [CompleteSpace D] [CompleteSpace H]

/-- An operator with compact resolvent keeps one when bordered by one line. -/
theorem compactResolvent_pairBordered {j A : D →L[ℝ] H} (hA : SpectralFlow.CompactResolvent j A)
    (v : H) : SpectralFlow.CompactResolvent (pairIncl j) (pairBordered j A v) := by
  have hsymm : ∀ (v : H) (p q : D × ℝ),
      ⟪pairBordered j A v p, pairIncl j q⟫ = ⟪pairIncl j p, pairBordered j A v q⟫ := fun v p q => by
    simp only [pairBordered_apply, pairIncl_apply, inner_toPairSum, inner_add_left, inner_add_right,
      real_inner_smul_left, real_inner_smul_right, hA.symm, real_inner_comm v (j p.1)]
    ring
  have h0 : SpectralFlow.CompactResolvent (pairIncl j) (pairBordered j A 0) := by
    refine ⟨?_, toPairSum.injective.comp (hA.injective.prodMap Function.injective_id), hsymm 0, ?_⟩
    · have hd : j.prodMap (.id ℝ ℝ) = .inl ℝ H ℝ ∘L j ∘L .fst ℝ D ℝ +
          .inr ℝ H ℝ ∘L .snd ℝ D ℝ := by ext <;> simp
      rw [pairIncl, hd]
      exact (((hA.isCompactOperator.comp_clm (ContinuousLinearMap.fst ℝ D ℝ)).clm_comp
          (ContinuousLinearMap.inl ℝ H ℝ)).add
        ((isCompactOperator_of_locallyCompactSpace_dom (ContinuousLinearMap.snd ℝ D ℝ)).clm_comp
          (ContinuousLinearMap.inr ℝ H ℝ))).clm_comp
            ((toPairSum (H := H)).toContinuousLinearMap)
    · obtain ⟨c, hc, -, hinj, -⟩ := hA.exists_pos_level one_pos
      refine ⟨c, ?_⟩
      have hb : Function.Bijective fun r : ℝ => (-c) • r :=
        (LinearEquiv.smulOfNeZero ℝ ℝ (-c) (neg_ne_zero.2 hc.ne')).bijective
      convert toPairSum.bijective.comp ((hA.bijective_of_injective hinj).prodMap hb) using 1
      funext p
      simp only [_root_.sub_apply, _root_.smul_apply, pairBordered_apply, pairIncl_apply,
        Function.comp_apply, Prod.map, ← map_smul, ← map_sub]
      congr 1
      simp
  have hdec : pairBordered j A v =
      pairBordered j A 0 + (pairBordered j A v - pairBordered j A 0) :=
    (add_sub_cancel _ _).symm
  rw [hdec]
  refine h0.add ?_ fun p q => by
    simp only [_root_.sub_apply, inner_sub_left, inner_sub_right, hsymm]
  have hK : pairBordered j A v - pairBordered j A 0 =
      (toPairSum (H := H) : H × ℝ →L[ℝ] _) ∘L (.inl ℝ H ℝ ∘L
        ((ContinuousLinearMap.id ℝ ℝ).smulRight v) ∘L .snd ℝ D ℝ +
          .inr ℝ H ℝ ∘L (innerSL ℝ v ∘L j) ∘L .fst ℝ D ℝ) := by
    refine ContinuousLinearMap.ext fun p => ?_
    simp only [_root_.sub_apply, pairBordered_apply, ← map_sub, ContinuousLinearMap.comp_apply,
      ContinuousLinearEquiv.coe_coe]
    congr 1
    simp
  rw [hK]
  exact ((((isCompactOperator_of_locallyCompactSpace_rng
    ((ContinuousLinearMap.id ℝ ℝ).smulRight v)).comp_clm
      (ContinuousLinearMap.snd ℝ D ℝ)).clm_comp (ContinuousLinearMap.inl ℝ H ℝ)).add
    (((isCompactOperator_of_locallyCompactSpace_dom (innerSL ℝ v ∘L j)).comp_clm
      (ContinuousLinearMap.fst ℝ D ℝ)).clm_comp (ContinuousLinearMap.inr ℝ H ℝ))).clm_comp
        ((toPairSum (H := H)).toContinuousLinearMap)

/-- The Hilbert sum with one line in the one with two. -/
def pairToSum : WithLp 2 (H × ℝ) →ₗᵢ[ℝ] WithLp 2 (H × WithLp 2 (ℝ × ℝ)) :=
  LinearMap.isometryOfInner
    ((toHilbertSum (H := H)).toLinearEquiv.toLinearMap ∘ₗ
      ((LinearMap.id (R := ℝ) (M := H)).prodMap (LinearMap.inl ℝ ℝ ℝ)) ∘ₗ
        (toPairSum (H := H)).symm.toLinearEquiv.toLinearMap) fun a b => by
    obtain ⟨a, rfl⟩ := toPairSum.surjective a
    obtain ⟨b, rfl⟩ := toPairSum.surjective b
    show ⟪toHilbertSum _, toHilbertSum _⟫ = _
    rw [inner_toHilbertSum, inner_toPairSum]
    simp

omit [CompleteSpace D] [CompleteSpace H] in
@[simp]
theorem pairToSum_toPairSum (p : H × ℝ) : pairToSum (toPairSum p) = toHilbertSum (p.1, p.2, 0) := by
  simp [pairToSum]

variable {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y] {C : Set Y}
  {j : D →L[ℝ] H} {A : Y → D →L[ℝ] H} {v v' : Y → H}

/-- **A border zero with corner one splits off a constant line.** -/
theorem segmentFlow_borderedSum_corner_one (hC : Convex ℝ C) (hA : ContinuousOn A C)
    (hcr : ∀ p ∈ C, SpectralFlow.CompactResolvent j (A p)) (hv : ContinuousOn v C) {x y : Y}
    (hx : x ∈ C) (hy : y ∈ C) :
    SpectralFlow.segmentFlow (borderedIncl j) (fun p => borderedSum j (A p) (v p) 0 1) x y =
      SpectralFlow.segmentFlow (pairIncl j) (fun p => pairBordered j (A p) (v p)) x y := by
  refine SpectralFlow.CompactResolvent.segmentFlow_eq_of_blockDiagonal pairToSum
    ((ContinuousLinearMap.id ℝ D).prodMap (.inl ℝ ℝ ℝ))
    ((ContinuousLinearMap.id ℝ D).prodMap (.fst ℝ ℝ ℝ)) (fun σ => ?_) (fun a => ?_) hC
    (fun p hp => compactResolvent_borderedSum (hcr p hp) _ _ _)
    ((continuous_pairBordered j).comp_continuousOn (f := fun p => (A p, v p)) (hA.prodMk hv))
    (fun p hp => compactResolvent_pairBordered (hcr p hp) _)
    ((toHilbertSum (H := H) : H × ℝ × ℝ →L[ℝ] _) ∘L (.inr ℝ H (ℝ × ℝ) ∘L .inr ℝ ℝ ℝ ∘L
      .snd ℝ ℝ ℝ ∘L .snd ℝ D (ℝ × ℝ))) (fun p _ a => ?_) (fun b _ => ?_) hx hy
  · simp [borderedIncl_apply, pairIncl_apply]
  · refine ext_inner_right ℝ fun z => ?_
    obtain ⟨z, rfl⟩ := toPairSum.surjective z
    rw [ContinuousLinearMap.adjoint_inner_left, LinearIsometry.coe_toContinuousLinearMap,
      pairToSum_toPairSum, borderedIncl_apply, pairIncl_apply, inner_toHilbertSum, inner_toPairSum]
    simp
  · simp [borderedSum_apply, bordered_apply, pairBordered_apply, ← map_add]
  · refine ext_inner_right ℝ fun z => ?_
    obtain ⟨z, rfl⟩ := toPairSum.surjective z
    rw [ContinuousLinearMap.adjoint_inner_left, LinearIsometry.coe_toContinuousLinearMap,
      pairToSum_toPairSum, ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
      inner_toHilbertSum]
    simp

omit [CompleteSpace D] [CompleteSpace H] in
/-- A border pairing with the kernel makes the operator injective. -/
theorem injective_pairBordered {A : D →L[ℝ] H} (hsymm : ∀ a b, ⟪A a, j b⟫ = ⟪j a, A b⟫) {w₀ : D}
    (hw₀ : A w₀ = 0) (hker : ∀ w, A w = 0 → ∃ r : ℝ, w = r • w₀) {b : H}
    (hb : ⟪b, j w₀⟫ ≠ 0) : Function.Injective (pairBordered j A b) := by
  refine (injective_iff_map_eq_zero _).2 fun ⟨w, c⟩ hwc => ?_
  rw [pairBordered_apply, EmbeddingLike.map_eq_zero_iff, Prod.mk_eq_zero] at hwc
  have h1 := congrArg (fun z => ⟪z, j w₀⟫) hwc.1
  simp only [inner_add_left, real_inner_smul_left, inner_zero_left, hsymm, hw₀, inner_zero_right,
    zero_add, mul_eq_zero, hb, or_false] at h1
  subst h1
  obtain ⟨r, rfl⟩ := hker w (by simpa using hwc.1)
  have hr : r = 0 := by simpa [real_inner_smul_right, hb] using hwc.2
  simp [hr]

/-- **The flow does not see the border** as long as it vanishes at the start and pairs positively
with the kernel at the end. -/
theorem segmentFlow_pairBordered_eq_of_pos (hC : Convex ℝ C) (hA : ContinuousOn A C)
    (hcr : ∀ p ∈ C, SpectralFlow.CompactResolvent j (A p)) (hv : ContinuousOn v C)
    (hv' : ContinuousOn v' C) {x y : Y} (hx : x ∈ C) (hy : y ∈ C) (hvx : v x = 0)
    (hv'x : v' x = 0) {w₀ : D} (hw₀ : A y w₀ = 0) (hker : ∀ w, A y w = 0 → ∃ r : ℝ, w = r • w₀)
    (hpos : 0 < ⟪v y, j w₀⟫) (hpos' : 0 < ⟪v' y, j w₀⟫) :
    SpectralFlow.segmentFlow (pairIncl j) (fun p => pairBordered j (A p) (v p)) x y =
      SpectralFlow.segmentFlow (pairIncl j) (fun p => pairBordered j (A p) (v' p)) x y := by
  set G : ℝ × Y → D × ℝ →L[ℝ] WithLp 2 (H × ℝ) :=
    fun q => pairBordered j (A q.2) ((1 - q.1) • v q.2 + q.1 • v' q.2) with hG
  have hcont : ContinuousOn G (Icc 0 1 ×ˢ C) := by
    refine (continuous_pairBordered j).comp_continuousOn
      (f := fun q : ℝ × Y => (A q.2, (1 - q.1) • v q.2 + q.1 • v' q.2))
      ((hA.comp continuousOn_snd fun q hq => hq.2).prodMk ?_)
    exact ((continuousOn_const.sub continuousOn_fst).smul
        (hv.comp continuousOn_snd fun q hq => hq.2)).add
      (continuousOn_fst.smul (hv'.comp continuousOn_snd fun q hq => hq.2))
  have h := SpectralFlow.CompactResolvent.segmentFlow_eq_of_homotopy hC hcont
    (fun q hq => compactResolvent_pairBordered (hcr _ hq.2) _) hx hy fun z hz θ hθ => ?_
  · simpa [hG] using h
  rcases hz with h0 | h0
  · simp [h0, hG, hvx, hv'x]
  · rw [Set.mem_singleton_iff] at h0
    subst z
    have hinj : ∀ θ ∈ Icc (0 : ℝ) 1, Function.Injective (G (θ, y)) := fun θ hθ => by
      refine injective_pairBordered (hcr y hy).symm hw₀ hker (ne_of_gt ?_)
      rw [inner_add_left, real_inner_smul_left, real_inner_smul_left]
      rcases hθ.1.eq_or_lt with h0 | h0
      · subst h0
        simpa using hpos
      · have := mul_pos h0 hpos'
        have := mul_nonneg (sub_nonneg.2 hθ.2) hpos.le
        linarith
    have hji : Function.Injective (pairIncl j) :=
      (compactResolvent_pairBordered (hcr y hy) (v y)).injective
    rw [SpectralFlow.CompactResolvent.eigenCount_singleton_zero hji (hinj θ hθ),
      SpectralFlow.CompactResolvent.eigenCount_singleton_zero hji
        (hinj 0 ⟨le_rfl, zero_le_one⟩)]

end SymmetricFamilyCount

end
