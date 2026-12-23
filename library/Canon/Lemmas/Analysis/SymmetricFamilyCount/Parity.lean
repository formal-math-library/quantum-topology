/-
The parity sign of the bordered operators of a symmetric family.
-/
import Mathlib.Analysis.InnerProductSpace.ProdL2
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Algebra.Ring.NegOnePow
import Canon.Lemmas.Analysis.SymmetricFamilyCount.Family
import Canon.Lemmas.Analysis.SymmetricFamilyCount.Fredholm
import Canon.Lemmas.SpectralFlow.CompactResolvent.Segment
import Canon.Lemmas.SpectralFlow.CompactResolvent.Crossing

/-!
# The parity sign

Bordered operators with the border `b` and the corner `l` left free form a family of self-adjoint
operators with compact resolvent on the Hilbert sum of `H` and two lines, parametrised by the
convex set of triples `(z, b, l)`.  The parity of the spectral flow along the segment from a base
triple `(z₀, 0, 1)` with `z₀` fixed by the phases is the sign which orients the zeros: it is
locally constant where the operators are injective, it changes across the singular corner of a
regular point, and it is invariant under the group, since the loop of the base under a group
element commutes with a phase of order four.

## Main definitions and results

* `SymmetricFamilyCount.paritySign`: the sign.
* `SymmetricFamilyCount.eventually_paritySign_eq`: local constancy.
* `SymmetricFamilyCount.paritySign_eq_neg`: the change at the singular corner.
* `SymmetricFamilyCount.IsPhaseFamily.paritySign_smul`: invariance under the group.
* `SymmetricFamilyCount.paritySign_eq_corner_one`: above the singular corner the border drops out.
-/

open Set Filter Topology AffineMap
open scoped RealInnerProductSpace

noncomputable section

namespace SymmetricFamilyCount

variable {D H : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D] [NormedAddCommGroup H]
  [InnerProductSpace ℝ H]

/-- `H × ℝ × ℝ` as a Hilbert sum. -/
def toHilbertSum : (H × ℝ × ℝ) ≃L[ℝ] WithLp 2 (H × WithLp 2 (ℝ × ℝ)) :=
  ((ContinuousLinearEquiv.refl ℝ H).prodCongr
    (WithLp.prodContinuousLinearEquiv 2 ℝ ℝ ℝ).symm).trans
      (WithLp.prodContinuousLinearEquiv 2 ℝ H (WithLp 2 (ℝ × ℝ))).symm

theorem inner_toHilbertSum (p q : H × ℝ × ℝ) :
    ⟪toHilbertSum p, toHilbertSum q⟫ = ⟪p.1, q.1⟫ + (p.2.1 * q.2.1 + p.2.2 * q.2.2) := by
  simp [toHilbertSum, WithLp.prod_inner_apply, mul_comm]

/-- The inclusion of the domain of the bordered operators into the Hilbert sum. -/
def borderedIncl (j : D →L[ℝ] H) : D × ℝ × ℝ →L[ℝ] WithLp 2 (H × WithLp 2 (ℝ × ℝ)) :=
  (toHilbertSum (H := H) : H × ℝ × ℝ →L[ℝ] _) ∘L j.prodMap (.id ℝ (ℝ × ℝ))

theorem borderedIncl_apply (j : D →L[ℝ] H) (p : D × ℝ × ℝ) :
    borderedIncl j p = toHilbertSum (j p.1, p.2) :=
  rfl

/-- The bordered operator with values in the Hilbert sum. -/
def borderedSum (j A : D →L[ℝ] H) (v b : H) (l : ℝ) :
    D × ℝ × ℝ →L[ℝ] WithLp 2 (H × WithLp 2 (ℝ × ℝ)) :=
  (toHilbertSum (H := H) : H × ℝ × ℝ →L[ℝ] _) ∘L bordered j A v b l

theorem borderedSum_apply (j A : D →L[ℝ] H) (v b : H) (l : ℝ) (p : D × ℝ × ℝ) :
    borderedSum j A v b l p = toHilbertSum (bordered j A v b l p) :=
  rfl

theorem injective_borderedSum_iff {j A : D →L[ℝ] H} {v b : H} {l : ℝ} :
    Function.Injective (borderedSum j A v b l) ↔ Function.Injective (bordered j A v b l) :=
  toHilbertSum.injective.of_comp_iff _

theorem continuous_borderedSum (j : D →L[ℝ] H) :
    Continuous fun q : (D →L[ℝ] H) × H × H × ℝ => borderedSum j q.1 q.2.1 q.2.2.1 q.2.2.2 := by
  have hprod : ∀ (f : D × ℝ × ℝ →L[ℝ] H) (g : D × ℝ × ℝ →L[ℝ] ℝ × ℝ),
      f.prod g = .inl ℝ H (ℝ × ℝ) ∘L f + .inr ℝ H (ℝ × ℝ) ∘L g := fun f g => by
    ext <;> simp
  have hprod' : ∀ f g : D × ℝ × ℝ →L[ℝ] ℝ,
      f.prod g = .inl ℝ ℝ ℝ ∘L f + .inr ℝ ℝ ℝ ∘L g := fun f g => by
    ext <;> simp
  have hsr : ∀ (f : D × ℝ × ℝ →L[ℝ] ℝ) (y : H),
      f.smulRight y = ContinuousLinearMap.smulRightL ℝ (D × ℝ × ℝ) H f y := fun f y => rfl
  unfold borderedSum bordered
  simp only [hprod, hprod', hsr]
  fun_prop

variable [CompleteSpace D] [CompleteSpace H]

/-- A bordered operator of an operator with compact resolvent has compact resolvent. -/
theorem compactResolvent_borderedSum {j A : D →L[ℝ] H} (hA : SpectralFlow.CompactResolvent j A)
    (v b : H) (l : ℝ) :
    SpectralFlow.CompactResolvent (borderedIncl j) (borderedSum j A v b l) := by
  have hsymm : ∀ (v b : H) (l : ℝ) (p q : D × ℝ × ℝ),
      ⟪borderedSum j A v b l p, borderedIncl j q⟫ =
        ⟪borderedIncl j p, borderedSum j A v b l q⟫ := fun v b l p q => by
    simp only [borderedSum_apply, borderedIncl_apply, inner_toHilbertSum, bordered_apply,
      inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right, hA.symm,
      real_inner_comm v (j p.1), real_inner_comm b (j p.1)]
    ring
  have h0 : SpectralFlow.CompactResolvent (borderedIncl j) (borderedSum j A 0 0 0) := by
    refine ⟨?_, toHilbertSum.injective.comp (hA.injective.prodMap Function.injective_id),
      hsymm 0 0 0, ?_⟩
    · have hd : j.prodMap (.id ℝ (ℝ × ℝ)) = .inl ℝ H (ℝ × ℝ) ∘L j ∘L .fst ℝ D (ℝ × ℝ) +
          .inr ℝ H (ℝ × ℝ) ∘L .snd ℝ D (ℝ × ℝ) := by ext <;> simp
      rw [borderedIncl, hd]
      exact (((hA.isCompactOperator.comp_clm (ContinuousLinearMap.fst ℝ D (ℝ × ℝ))).clm_comp
          (ContinuousLinearMap.inl ℝ H (ℝ × ℝ))).add
        ((isCompactOperator_of_locallyCompactSpace_dom (ContinuousLinearMap.snd ℝ D (ℝ × ℝ))).clm_comp
          (ContinuousLinearMap.inr ℝ H (ℝ × ℝ)))).clm_comp
            ((toHilbertSum (H := H)).toContinuousLinearMap)
    · obtain ⟨c, hc, -, hinj, -⟩ := hA.exists_pos_level one_pos
      refine ⟨c, ?_⟩
      have hb : Function.Bijective fun r : ℝ × ℝ => (-c) • r :=
        (LinearEquiv.smulOfNeZero ℝ (ℝ × ℝ) (-c) (neg_ne_zero.2 hc.ne')).bijective
      convert toHilbertSum.bijective.comp ((hA.bijective_of_injective hinj).prodMap hb) using 1
      funext p
      simp only [_root_.sub_apply, _root_.smul_apply, borderedSum_apply, borderedIncl_apply,
        Function.comp_apply, Prod.map, bordered_apply, ← map_smul, ← map_sub]
      congr 1
      simp [Prod.ext_iff]
  have hdec : borderedSum j A v b l =
      borderedSum j A 0 0 0 + (borderedSum j A v b l - borderedSum j A 0 0 0) :=
    (add_sub_cancel _ _).symm
  rw [hdec]
  refine h0.add ?_ fun p q => by
    simp only [_root_.sub_apply, inner_sub_left, inner_sub_right, hsymm]
  have hK : borderedSum j A v b l - borderedSum j A 0 0 0 =
      (toHilbertSum (H := H) : H × ℝ × ℝ →L[ℝ] _) ∘L (.inl ℝ H (ℝ × ℝ) ∘L
        ((ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight v + (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight b)
          ∘L .snd ℝ D (ℝ × ℝ) + .inr ℝ H (ℝ × ℝ) ∘L .snd ℝ H (ℝ × ℝ) ∘L bordered j A v b l) := by
    refine ContinuousLinearMap.ext fun p => ?_
    simp only [_root_.sub_apply, borderedSum_apply, ← map_sub, ContinuousLinearMap.comp_apply,
      ContinuousLinearEquiv.coe_coe]
    congr 1
    simp [add_assoc]
  rw [hK]
  exact ((((isCompactOperator_of_locallyCompactSpace_rng
    ((ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight v
      + (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight b)).comp_clm
        (ContinuousLinearMap.snd ℝ D (ℝ × ℝ))).clm_comp (ContinuousLinearMap.inl ℝ H (ℝ × ℝ))).add
    ((isCompactOperator_of_locallyCompactSpace_dom
      (.snd ℝ H (ℝ × ℝ) ∘L bordered j A v b l)).clm_comp
        (ContinuousLinearMap.inr ℝ H (ℝ × ℝ)))).clm_comp
          ((toHilbertSum (H := H)).toContinuousLinearMap)

/-- The bordered operators of the family `A` with the border and the corner as parameters. -/
def borderedFamily (j : D →L[ℝ] H) (J : H →L[ℝ] H) (A : ℝ × D → D →L[ℝ] H)
    (q : (ℝ × D) × H × ℝ) : D × ℝ × ℝ →L[ℝ] WithLp 2 (H × WithLp 2 (ℝ × ℝ)) :=
  borderedSum j (A q.1) (J (j q.1.2)) q.2.1 q.2.2

/-- The parity of the spectral flow of the bordered operators from `(z₀, 0, 1)` to `q`. -/
def paritySign (j : D →L[ℝ] H) (J : H →L[ℝ] H) (A : ℝ × D → D →L[ℝ] H) (z₀ : ℝ × D)
    (q : (ℝ × D) × H × ℝ) : ℤ :=
  ((SpectralFlow.segmentFlow (borderedIncl j) (borderedFamily j J A) (z₀, 0, 1) q).negOnePow : ℤˣ)

omit [CompleteSpace D] [CompleteSpace H] in
theorem paritySign_eq_one_or (j : D →L[ℝ] H) (J : H →L[ℝ] H) (A : ℝ × D → D →L[ℝ] H)
    (z₀ : ℝ × D) (q : (ℝ × D) × H × ℝ) :
    paritySign j J A z₀ q = 1 ∨ paritySign j J A z₀ q = -1 := by
  unfold paritySign
  rcases Int.units_eq_one_or
    (SpectralFlow.segmentFlow (borderedIncl j) (borderedFamily j J A) (z₀, 0, 1) q).negOnePow with
    e | e <;> simp [e]

variable {j : D →L[ℝ] H} {J : H →L[ℝ] H} {A : ℝ × D → D →L[ℝ] H} {C : Set (ℝ × D)}
  {z₀ z : ℝ × D} (hC : Convex ℝ C) (hA : ContinuousOn A C)
  (hcr : ∀ z ∈ C, SpectralFlow.CompactResolvent j (A z)) (hz₀ : z₀ ∈ C)

include hA in
omit [CompleteSpace D] [CompleteSpace H] in
theorem continuousOn_borderedFamily : ContinuousOn (borderedFamily j J A) (C ×ˢ univ) :=
  (continuous_borderedSum j).comp_continuousOn
    (f := fun q : (ℝ × D) × H × ℝ => (A q.1, J (j q.1.2), q.2.1, q.2.2))
    ((hA.comp continuousOn_fst fun _ hq => hq.1).prodMk
      ((J.continuous.comp (j.continuous.comp (continuous_snd.comp continuous_fst))).prodMk
        continuous_snd).continuousOn)

include hcr in
theorem compactResolvent_borderedFamily :
    ∀ q ∈ C ×ˢ (univ : Set (H × ℝ)),
      SpectralFlow.CompactResolvent (borderedIncl j) (borderedFamily j J A q) :=
  fun q hq => compactResolvent_borderedSum (hcr q.1 hq.1) _ _ _

include hC hA hcr hz₀ in
/-- The sign is locally constant where the bordered operator is injective. -/
theorem eventually_paritySign_eq {b : ℝ × D → H} (hb : ContinuousAt b z) (hz : C ∈ 𝓝 z) {l : ℝ}
    (hl : Function.Injective (bordered j (A z) (J (j z.2)) (b z) l)) :
    ∀ᶠ p in 𝓝 (z, l), paritySign j J A z₀ (p.1, b p.1, p.2) = paritySign j J A z₀ (z, b z, l) := by
  have hzC := mem_of_mem_nhds hz
  have hlim : Tendsto (fun p : (ℝ × D) × ℝ => (p.1, b p.1, p.2)) (𝓝 (z, l))
      (𝓝[C ×ˢ univ] (z, b z, l)) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · exact continuousAt_fst.prodMk ((hb.comp_of_eq continuousAt_fst rfl).prodMk continuousAt_snd)
    · filter_upwards [continuousAt_fst.preimage_mem_nhds hz] with p hp using ⟨hp, trivial⟩
  refine (hlim.eventually (SpectralFlow.CompactResolvent.eventually_segmentFlow_eq
    (hC.prod convex_univ) (continuousOn_borderedFamily hA) (compactResolvent_borderedFamily hcr)
    (x := (z₀, 0, 1)) ⟨hz₀, trivial⟩ (y := (z, b z, l)) ⟨hzC, trivial⟩
    (injective_borderedSum_iff.2 hl))).mono fun q hq => ?_
  simp only [paritySign, hq]

include hC hA hcr hz₀ in
/-- Along a segment of injective bordered operators over one point the sign is constant. -/
theorem paritySign_eq_of_injective (hz : z ∈ C) {b b' : H} {l l' : ℝ}
    (h : ∀ t ∈ Icc (0 : ℝ) 1, Function.Injective
      (bordered j (A z) (J (j z.2)) (lineMap b b' t) (lineMap l l' t))) :
    paritySign j J A z₀ (z, b, l) = paritySign j J A z₀ (z, b', l') := by
  have hC' := hC.prod (convex_univ (𝕜 := ℝ) (E := H × ℝ))
  have hS := continuousOn_borderedFamily (j := j) (J := J) hA
  have hK := compactResolvent_borderedFamily (J := J) hcr
  have hinj : ∀ t ∈ Icc (0 : ℝ) 1, Function.Injective
      (borderedFamily j J A (lineMap (z, b, l) (z, b', l') t)) := fun t ht => by
    have e : lineMap (z, b, l) (z, b', l') t = (z, lineMap b b' t, lineMap l l' t) := by
      simp [lineMap_apply_module, ← add_smul]
    rw [e]
    exact injective_borderedSum_iff.2 (h t ht)
  unfold paritySign
  rw [← SpectralFlow.CompactResolvent.segmentFlow_add hC' hS hK (x := (z₀, 0, 1))
    (y := (z, b, l)) (z := (z, b', l')) ⟨hz₀, trivial⟩ ⟨hz, trivial⟩ ⟨hz, trivial⟩,
    SpectralFlow.CompactResolvent.segmentFlow_eq_zero hC' hS hK (x := (z, b, l))
      (y := (z, b', l')) ⟨hz, trivial⟩ ⟨hz, trivial⟩ fun t ht => ?_, add_zero]
  have hji := (hK (z, b, l) ⟨hz, trivial⟩).injective
  rw [SpectralFlow.CompactResolvent.eigenCount_singleton_zero hji (hinj t ht),
    SpectralFlow.CompactResolvent.eigenCount_singleton_zero hji
      (by simpa using hinj 0 (by simp))]

include hC hA hcr hz₀ in
/-- **The sign changes at the singular corner of a regular point.** -/
theorem paritySign_eq_neg (hz : z ∈ C) {b : H} (hreg : IsRegular j (A z) (J (j z.2)) b)
    {l l₀ l' : ℝ} (hl : l < l₀) (hl' : l₀ < l')
    (h₀ : ¬ Function.Bijective (bordered j (A z) (J (j z.2)) b l₀)) :
    paritySign j J A z₀ (z, b, l) = -paritySign j J A z₀ (z, b, l') := by
  set v := J (j z.2)
  have hj := (hcr z hz).injective
  have hsa := (hcr z hz).symm
  have h₀' : ¬ Function.Injective (bordered j (A z) v b l₀) :=
    mt (bordered_bijective_of_injective (hcr z hz)) h₀
  have hinj : ∀ x, x ≠ l₀ → Function.Injective (bordered j (A z) v b x) := fun x hx =>
    by_contra fun hi => hx (eq_of_not_injective hj hsa hreg hi h₀')
  obtain ⟨p, hp, hpne⟩ : ∃ p, bordered j (A z) v b l₀ p = 0 ∧ p ≠ 0 := by
    rw [injective_iff_map_eq_zero] at h₀'
    push Not at h₀'
    exact h₀'
  have hs0 : ∀ q, bordered j (A z) v b l₀ q = 0 → q.2.2 = 0 → q = 0 := by
    rintro ⟨w, c, s⟩ hq rfl
    simp only [bordered_apply, Prod.mk_eq_zero, zero_smul, add_zero, mul_zero] at hq
    by_contra hne
    exact inner_ne_zero hj hsa hreg hq.1 hq.2.1 (fun h => hne (by simp_all)) hq.2.2
  have hs : p.2.2 ≠ 0 := fun h => hpne (hs0 p hp h)
  -- the crossing
  set Q : D × ℝ × ℝ →L[ℝ] WithLp 2 (H × WithLp 2 (ℝ × ℝ)) :=
    (toHilbertSum (H := H) : H × ℝ × ℝ →L[ℝ] _) ∘L (.inr ℝ H (ℝ × ℝ) ∘L .inr ℝ ℝ ℝ ∘L
      .snd ℝ ℝ ℝ ∘L .snd ℝ D (ℝ × ℝ)) with hQ
  have hline : ∀ t : ℝ, borderedSum j (A z) v b l₀ + t • Q = borderedSum j (A z) v b (l₀ + t) :=
    fun t => ContinuousLinearMap.ext fun q => by
      simp only [hQ, _root_.add_apply, _root_.smul_apply, borderedSum_apply,
        ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe, ← map_smul, ← map_add]
      congr 1
      simp [add_mul, add_assoc]
  have hcross := SpectralFlow.CompactResolvent.eventually_isSpectralFlow_crossing
    (j := borderedIncl j) (T := borderedSum j (A z) v b l₀) (Q := Q) (p := p)
    (fun t => hline t ▸ compactResolvent_borderedSum (hcr z hz) _ _ _)
    (by rw [borderedSum_apply, hp, map_zero])
    (fun q hq => ⟨q.2.2 / p.2.2, sub_eq_zero.1 (hs0 _ (by
      rw [borderedSum_apply, EmbeddingLike.map_eq_zero_iff] at hq
      rw [map_sub, map_smul, hq, hp, smul_zero, sub_zero]) (by simp [div_mul_cancel₀ _ hs]))⟩)
    (by
      rw [hQ, ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe, borderedIncl_apply,
        inner_toHilbertSum]
      simpa using mul_self_pos.2 hs)
  obtain ⟨ε, hflow, hε, hεl⟩ := (hcross.and (eventually_mem_nhdsWithin.and
    (nhdsWithin_le_nhds (Iio_mem_nhds (lt_min (sub_pos.2 hl) (sub_pos.2 hl')))))).exists
  replace hε : 0 < ε := hε
  replace hεl : ε < l₀ - l ∧ ε < l' - l₀ := lt_min_iff.1 hεl
  have hmid : SpectralFlow.segmentFlow (borderedIncl j) (borderedFamily j J A)
      (z, b, l₀ - ε) (z, b, l₀ + ε) = 1 := by
    refine SpectralFlow.segmentFlow_eq (hflow.congr_family fun t _ => ?_)
    rw [hline, borderedFamily]
    simp only [lineMap_apply_module, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
      ← add_smul, sub_add_cancel, one_smul, smul_eq_mul]
    congr 2
    ring
  have hseg : ∀ x y : ℝ, (x < l₀ ∧ y < l₀) ∨ (l₀ < x ∧ l₀ < y) →
      paritySign j J A z₀ (z, b, x) = paritySign j J A z₀ (z, b, y) := fun x y hxy => by
    refine paritySign_eq_of_injective hC hA hcr hz₀ hz fun t ht => ?_
    rw [lineMap_same_apply]
    refine hinj _ ?_
    rcases hxy with ⟨hx, hy⟩ | ⟨hx, hy⟩
    · exact ne_of_lt ((convex_Iio l₀).lineMap_mem hx hy ht)
    · exact ne_of_gt ((convex_Ioi l₀).lineMap_mem hx hy ht)
  rw [hseg l (l₀ - ε) (Or.inl ⟨hl, by linarith⟩),
    hseg l' (l₀ + ε) (Or.inr ⟨hl', by linarith⟩)]
  unfold paritySign
  rw [← SpectralFlow.CompactResolvent.segmentFlow_add (hC.prod convex_univ)
    (continuousOn_borderedFamily hA) (compactResolvent_borderedFamily hcr)
    (x := (z₀, 0, 1)) (y := (z, b, l₀ - ε)) (z := (z, b, l₀ + ε))
    ⟨hz₀, trivial⟩ ⟨hz, trivial⟩ ⟨hz, trivial⟩, hmid, Int.negOnePow_succ]
  simp

include hC hA hcr hz₀ in
/-- **Above the singular corner the sign is the one without border.**  If the operator bordered
by the phase direction alone is injective, the corners above the singular one give the sign of
the corner one with border zero. -/
theorem paritySign_eq_corner_one (hz : z ∈ C) {b : H}
    (hE : ∀ (w : D) (c : ℝ), A z w + c • J (j z.2) = 0 → ⟪J (j z.2), j w⟫ = 0 → w = 0 ∧ c = 0)
    {l₀ l : ℝ} (hl : l₀ < l)
    (h₀ : ¬ Function.Bijective (bordered j (A z) (J (j z.2)) b l₀)) :
    paritySign j J A z₀ (z, b, l) = paritySign j J A z₀ (z, 0, 1) := by
  set v := J (j z.2)
  obtain ⟨⟨w, c, s⟩, hp, hpne⟩ : ∃ p, bordered j (A z) v b l₀ p = 0 ∧ p ≠ 0 := by
    have h := mt (bordered_bijective_of_injective (hcr z hz) (v := v) (b := b) (l := l₀)) h₀
    rw [injective_iff_map_eq_zero] at h
    push Not at h
    exact h
  simp only [bordered_apply, Prod.mk_eq_zero] at hp
  have hs : s ≠ 0 := fun hs => by
    subst hs
    simp only [zero_smul, add_zero] at hp
    obtain ⟨rfl, rfl⟩ := hE w c hp.1 hp.2.1
    exact hpne rfl
  have hinj : ∀ u x : ℝ, x ≠ u * u * l₀ → Function.Injective (bordered j (A z) v (u • b) x) := by
    intro u x hx
    refine (injective_iff_map_eq_zero _).2 fun ⟨w', c', s'⟩ hq => ?_
    simp only [bordered_apply, Prod.mk_eq_zero] at hq
    obtain ⟨hw, hc⟩ := hE (s • w' - (u * s') • w) (s * c' - u * s' * c) (by
      have e := congrArg₂ (fun y y' => s • y - (u * s') • y') hq.1 hp.1
      simp only [smul_zero, sub_zero] at e
      rw [← e]
      simp only [map_sub, map_smul]
      module) (by
      rw [map_sub, map_smul, map_smul, inner_sub_right, real_inner_smul_right,
        real_inner_smul_right, hq.2.1, hp.2.1, mul_zero, mul_zero, sub_zero])
    have hbw : s * ⟪b, j w'⟫ = u * s' * ⟪b, j w⟫ := by
      have e := congrArg (fun y => ⟪b, j y⟫) (sub_eq_zero.1 hw)
      simpa [real_inner_smul_right] using e
    have hs' : s' = 0 := by
      have h3 := hq.2.2
      rw [real_inner_smul_left] at h3
      have : (x - u * u * l₀) * (s * s') = 0 := by
        linear_combination s * h3 - u * hbw - u * u * s' * hp.2.2
      simpa [sub_eq_zero, hx, hs] using this
    subst hs'
    obtain ⟨rfl, rfl⟩ := hE w' c' (by simpa using hq.1) hq.2.1
    rfl
  set L := max l (max l₀ 0 + 1)
  have hL : max l₀ 0 < L := (lt_add_one _).trans_le (le_max_right _ _)
  refine (paritySign_eq_of_injective hC hA hcr hz₀ hz (b' := b) (l' := L) fun t ht => ?_).trans
    (paritySign_eq_of_injective hC hA hcr hz₀ hz fun t ht => ?_)
  · rw [lineMap_same_apply, ← one_smul ℝ b]
    refine hinj 1 _ (ne_of_gt ?_)
    rw [one_mul, one_mul]
    exact (convex_Ioi l₀).lineMap_mem hl ((le_max_left _ _).trans_lt hL) ht
  · rw [show lineMap b 0 t = (1 - t) • b by simp [lineMap_apply_module]]
    refine hinj _ _ (ne_of_gt ?_)
    simp only [lineMap_apply_module, smul_eq_mul, mul_one]
    have hL0 : 0 < L := (le_max_right _ _).trans_lt hL
    have h1 : (1 - t) * (1 - t) * l₀ ≤ (1 - t) * max l₀ 0 := by
      rw [mul_assoc]
      refine mul_le_mul_of_nonneg_left ?_ (by linarith [ht.2])
      calc (1 - t) * l₀ ≤ (1 - t) * max l₀ 0 :=
            mul_le_mul_of_nonneg_left (le_max_left _ _) (by linarith [ht.2])
        _ ≤ max l₀ 0 :=
            mul_le_of_le_one_left (le_max_right _ _) (by linarith [ht.1])
    rcases ht.1.eq_or_lt with rfl | ht0
    · linarith
    · linarith [mul_le_mul_of_nonneg_left hL.le (show (0 : ℝ) ≤ 1 - t by linarith [ht.2])]

variable {G : Type*} [Group G] [MulAction G D] {JD : D →L[ℝ] D} {AG : G → D ≃L[ℝ] D}
  {U : G → H ≃ₗᵢ[ℝ] H} {Φ : ℝ × D → H} {W : Set (ℝ × D)}

omit [CompleteSpace D] [CompleteSpace H] in
/-- The action is affine, with the given linear parts. -/
theorem IsPhaseFamily.smul_eq (h : IsPhaseFamily j J JD AG U Φ W) (g : G) (x : D) :
    g • x = AG g x + g • (0 : D) := by
  have hd : ∀ y, HasFDerivAt (fun y => g • y - AG g y) (0 : D →L[ℝ] D) y := fun y => by
    simpa using (h.hasFDerivAt_smul g y).fun_sub (AG g : D →L[ℝ] D).hasFDerivAt
  have := is_const_of_fderiv_eq_zero (fun y => (hd y).differentiableAt) (fun y => (hd y).fderiv) x 0
  simp only [map_zero, sub_zero] at this
  rw [← this]
  abel

/-- An isometry of `H` on the Hilbert sum, trivial on the two lines. -/
def sumEquiv (u : H ≃ₗᵢ[ℝ] H) :
    WithLp 2 (H × WithLp 2 (ℝ × ℝ)) ≃ₗ[ℝ] WithLp 2 (H × WithLp 2 (ℝ × ℝ)) :=
  ((toHilbertSum (H := H)).symm.toLinearEquiv.trans
    (u.toLinearEquiv.prodCongr (LinearEquiv.refl ℝ (ℝ × ℝ)))).trans
      (toHilbertSum (H := H)).toLinearEquiv

omit [CompleteSpace H] in
@[simp]
theorem sumEquiv_toHilbertSum (u : H ≃ₗᵢ[ℝ] H) (y : H × ℝ × ℝ) :
    sumEquiv u (toHilbertSum y) = toHilbertSum (u y.1, y.2) := by
  simp [sumEquiv]

omit [CompleteSpace D] [CompleteSpace H] in
theorem IsPhaseFamily.borderedIncl_smul (h : IsPhaseFamily j J JD AG U Φ W) (g : G)
    (a : D × ℝ × ℝ) : borderedIncl j (AG g a.1, a.2) = sumEquiv (U g) (borderedIncl j a) := by
  rw [borderedIncl_apply, borderedIncl_apply, sumEquiv_toHilbertSum, h.incl_smul]

omit [CompleteSpace D] [CompleteSpace H] in
/-- The group intertwines the bordered operators of an equivariant family. -/
theorem IsPhaseFamily.borderedFamily_smul (h : IsPhaseFamily j J JD AG U Φ W) (g : G)
    (hequiv : ∀ w, A (z.1, g • z.2) (AG g w) = U g (A z w)) (b : H) (l : ℝ) (a : D × ℝ × ℝ) :
    borderedFamily j J A ((z.1, g • z.2), U g b, l) (AG g a.1, a.2) =
      sumEquiv (U g) (borderedFamily j J A (z, b, l) a) := by
  simp only [borderedFamily, borderedSum_apply, sumEquiv_toHilbertSum]
  congr 1
  simp [bordered_apply, hequiv, h.skew_smul, h.incl_smul]

omit [CompleteSpace D] [CompleteSpace H] in
/-- The group carries segments of the parameters to segments. -/
theorem IsPhaseFamily.lineMap_smul_param (h : IsPhaseFamily j J JD AG U Φ W) (g : G)
    (q q' : (ℝ × D) × H × ℝ) (t : ℝ) :
    lineMap ((q.1.1, g • q.1.2), U g q.2.1, q.2.2) ((q'.1.1, g • q'.1.2), U g q'.2.1, q'.2.2) t =
      (((lineMap q q' t).1.1, g • (lineMap q q' t).1.2), U g (lineMap q q' t).2.1,
        (lineMap q q' t).2.2) := by
  obtain ⟨⟨s, x⟩, b, l⟩ := q
  obtain ⟨⟨s', x'⟩, b', l'⟩ := q'
  have e : g • ((1 - t) • x + t • x') = (1 - t) • (g • x) + t • (g • x') := by
    rw [h.smul_eq g, h.smul_eq g x, h.smul_eq g x', map_add, map_smul, map_smul]
    generalize g • (0 : D) = τ
    module
  simp only [lineMap_apply_module, Prod.smul_mk, Prod.mk_add_mk, map_add, map_smul, e]

include hC hA hcr hz₀ in
/-- The loop of the base under a group element has even flow. -/
theorem IsPhaseFamily.even_segmentFlow_base (h : IsPhaseFamily j J JD AG U Φ W)
    (hCG : ∀ (g : G), ∀ z ∈ C, ((z.1, g • z.2) : ℝ × D) ∈ C)
    (hequiv : ∀ (g : G), ∀ z ∈ C, ∀ w, A (z.1, g • z.2) (AG g w) = U g (A z w))
    (hfix₀ : J (j z₀.2) = 0)
    (hconst : ∀ (g : G), ∀ θ ∈ Icc (0 : ℝ) 1, ∀ w, J (j w) = 0 →
      A (z₀.1, lineMap z₀.2 (g • z₀.2) θ) w = A z₀ w) (g : G) :
    Even (SpectralFlow.segmentFlow (borderedIncl j) (borderedFamily j J A) (z₀, 0, 1)
      ((z₀.1, g • z₀.2), 0, 1)) := by
  obtain ⟨g₁, hg₁⟩ := h.phase (Real.pi / 2)
  have hA₁ : ∀ w, AG g₁ w = phaseRot JD (Real.pi / 2) w := fun w =>
    congrArg (fun T : D →L[ℝ] D => T w) ((h.hasFDerivAt_smul g₁ w).unique
      ((phaseRot JD (Real.pi / 2)).hasFDerivAt.congr_of_eventuallyEq (Eventually.of_forall hg₁)))
  have hA₂ : ∀ w, AG g₁ (AG g₁ w) = w + (2 : ℝ) • JD (JD w) := fun w => by
    rw [hA₁, hA₁, phaseRot_phaseRot h.cube_lift, phaseRot_apply, add_halves, Real.sin_pi,
      Real.cos_pi, zero_smul, add_zero]
    norm_num
  have hA₄ : ∀ w, AG g₁ (AG g₁ (AG g₁ (AG g₁ w))) = w := fun w => by
    rw [hA₂, hA₂]
    simp only [map_add, map_smul, h.cube_lift, map_neg, smul_neg]
    module
  have hU₄ : ∀ y, U g₁ (U g₁ (U g₁ (U g₁ y))) = y := fun y => by
    refine sub_eq_zero.1 ((hcr z₀ hz₀).eq_zero_of_forall_inner_incl fun a => ?_)
    rw [inner_sub_left]
    nth_rw 1 [← hA₄ a]
    simp only [h.incl_smul, LinearIsometryEquiv.inner_map_map, sub_self]
  have hC' := hC.prod (convex_univ (𝕜 := ℝ) (E := H × ℝ))
  have hline : ∀ t : ℝ, lineMap (z₀, (0 : H), (1 : ℝ)) ((z₀.1, g • z₀.2), (0 : H), (1 : ℝ)) t =
      ((z₀.1, lineMap z₀.2 (g • z₀.2) t), (0 : H), (1 : ℝ)) := fun t => by
    simp [lineMap_apply_module, Prod.ext_iff, ← add_mul]
  have hfixed : ∀ t : ℝ, J (j (lineMap z₀.2 (g • z₀.2) t)) = 0 := fun t => by
    simp [lineMap_apply_module, hfix₀, h.skew_smul]
  have hg₁fix : ∀ x, J (j x) = 0 → g₁ • x = x := fun x hx => by
    have hJD : JD x = 0 := h.injective (by rw [h.lift, hx, map_zero])
    simp [hg₁, phaseRot_apply, hJD]
  refine SpectralFlow.CompactResolvent.even_segmentFlow hC' (continuousOn_borderedFamily hA)
    (compactResolvent_borderedFamily hcr) ⟨hz₀, trivial⟩ ⟨hCG g z₀ hz₀, trivial⟩
    (sumEquiv (U g₁) : _ →ₗ[ℝ] _) (fun a => (AG g₁ a.1, a.2)) (fun y => ?_)
    (fun a => h.borderedIncl_smul g₁ a) (fun t ht a => ?_) (fun t ht a ha => ?_)
  · obtain ⟨y, rfl⟩ := toHilbertSum.surjective y
    simp only [LinearEquiv.coe_coe, sumEquiv_toHilbertSum, hU₄]
  · have hm : ((z₀.1, lineMap z₀.2 (g • z₀.2) t) : ℝ × D) ∈ C := by
      have := hC'.lineMap_mem (show (z₀, (0 : H), (1 : ℝ)) ∈ C ×ˢ univ from ⟨hz₀, trivial⟩)
        (show ((z₀.1, g • z₀.2), (0 : H), (1 : ℝ)) ∈ C ×ˢ univ from ⟨hCG g z₀ hz₀, trivial⟩) ht
      rw [hline] at this
      exact this.1
    have e := h.borderedFamily_smul g₁ (hequiv g₁ _ hm) 0 1 a
    rw [map_zero, hg₁fix _ (hfixed t)] at e
    rw [hline]
    exact e
  · simp only [LinearEquiv.coe_coe, borderedIncl_apply, sumEquiv_toHilbertSum,
      EmbeddingLike.apply_eq_iff_eq, Prod.mk.injEq, and_true] at ha
    rw [← h.incl_smul, ← h.incl_smul, hA₂, map_add, map_smul, h.lift, h.lift, add_eq_left,
      smul_eq_zero_iff_right two_ne_zero] at ha
    have hw : J (j a.1) = 0 := neg_eq_zero.1 (by rw [← h.cube, ha, map_zero])
    rw [hline]
    simp only [borderedFamily, borderedSum_apply]
    congr 1
    simp [bordered_apply, hfixed t, hfix₀, hconst g t ht _ hw]

include hC hcr in
/-- The group carries the eigenspaces along a segment to those along the translated one. -/
theorem IsPhaseFamily.eigenspace_borderedFamily_smul (h : IsPhaseFamily j J JD AG U Φ W)
    (hequiv : ∀ (g : G), ∀ z ∈ C, ∀ w, A (z.1, g • z.2) (AG g w) = U g (A z w))
    (hz₀ : z₀ ∈ C) (hz : z ∈ C) (g : G) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) (b : H) (l μ : ℝ) :
    SpectralFlow.eigenspace (SpectralFlow.CompactResolvent.toPMap (borderedIncl j)
        (borderedFamily j J A
          (lineMap ((z₀.1, g • z₀.2), (0 : H), (1 : ℝ)) ((z.1, g • z.2), U g b, l) t))) μ =
      (SpectralFlow.eigenspace (SpectralFlow.CompactResolvent.toPMap (borderedIncl j)
        (borderedFamily j J A (lineMap (z₀, (0 : H), (1 : ℝ)) (z, b, l) t))) μ).map
        (sumEquiv (U g) : _ →ₗ[ℝ] _) := by
  have hincl := (compactResolvent_borderedSum (hcr z hz) (J (j z.2)) b l).injective
  have hline := h.lineMap_smul_param g (z₀, (0 : H), (1 : ℝ)) (z, b, l) t
  simp only [map_zero] at hline
  rw [hline]
  obtain ⟨⟨q, c, x⟩, hq⟩ : ∃ q, q = lineMap (z₀, (0 : H), (1 : ℝ)) (z, b, l) t := ⟨_, rfl⟩
  have hqC : q ∈ C := by
    have := (hC.prod (convex_univ (𝕜 := ℝ) (E := H × ℝ))).lineMap_mem
      (show (z₀, (0 : H), (1 : ℝ)) ∈ C ×ˢ univ from ⟨hz₀, trivial⟩)
      (show (z, b, l) ∈ C ×ˢ univ from ⟨hz, trivial⟩) ht
    rw [← hq] at this
    exact this.1
  rw [← hq]
  exact SpectralFlow.CompactResolvent.eigenspace_toPMap_map hincl hincl
    ((AG g).toLinearEquiv.prodCongr (LinearEquiv.refl ℝ (ℝ × ℝ))) (sumEquiv (U g)).toLinearMap
    (fun a => h.borderedIncl_smul g a) (fun a => h.borderedFamily_smul g (hequiv g q hqC) c x a)
    (sumEquiv (U g)).injective μ

include hC hA hcr hz₀ in
/-- **The sign is invariant under the group**, for a base point fixed by the phases between whose
translates the family is constant on the vectors fixed by the phases. -/
theorem IsPhaseFamily.paritySign_smul (h : IsPhaseFamily j J JD AG U Φ W)
    (hCG : ∀ (g : G), ∀ z ∈ C, ((z.1, g • z.2) : ℝ × D) ∈ C)
    (hequiv : ∀ (g : G), ∀ z ∈ C, ∀ w, A (z.1, g • z.2) (AG g w) = U g (A z w))
    (hfix₀ : J (j z₀.2) = 0)
    (hconst : ∀ (g : G), ∀ θ ∈ Icc (0 : ℝ) 1, ∀ w, J (j w) = 0 →
      A (z₀.1, lineMap z₀.2 (g • z₀.2) θ) w = A z₀ w)
    (g : G) (hz : z ∈ C) (b : H) (l : ℝ) :
    paritySign j J A z₀ ((z.1, g • z.2), U g b, l) = paritySign j J A z₀ (z, b, l) := by
  have hC' := hC.prod (convex_univ (𝕜 := ℝ) (E := H × ℝ))
  have hS := continuousOn_borderedFamily (j := j) (J := J) hA
  have hK := compactResolvent_borderedFamily (J := J) hcr
  have key : SpectralFlow.segmentFlow (borderedIncl j) (borderedFamily j J A)
      ((z₀.1, g • z₀.2), 0, 1) ((z.1, g • z.2), U g b, l) =
      SpectralFlow.segmentFlow (borderedIncl j) (borderedFamily j J A) (z₀, 0, 1) (z, b, l) := by
    refine SpectralFlow.CompactResolvent.segmentFlow_map (j := borderedIncl j)
      (S := borderedFamily j J A) (C := C ×ˢ univ) hC' hS hK (x := (z₀, 0, 1)) (y := (z, b, l))
      (x' := ((z₀.1, g • z₀.2), 0, 1)) (y' := ((z.1, g • z.2), U g b, l)) ⟨hz₀, trivial⟩
      ⟨hz, trivial⟩ (sumEquiv (U g)) fun t ht μ => ?_
    exact h.eigenspace_borderedFamily_smul hC hcr hequiv hz₀ hz g ht b l μ
  unfold paritySign
  rw [← SpectralFlow.CompactResolvent.segmentFlow_add hC' hS hK (x := (z₀, 0, 1))
    (y := ((z₀.1, g • z₀.2), 0, 1)) (z := ((z.1, g • z.2), U g b, l)) ⟨hz₀, trivial⟩
    ⟨hCG g z₀ hz₀, trivial⟩ ⟨hCG g z hz, trivial⟩, Int.negOnePow_add,
    Int.negOnePow_even _ (h.even_segmentFlow_base hC hA hcr hz₀ hCG hequiv hfix₀ hconst g),
    one_mul, key]

end SymmetricFamilyCount
