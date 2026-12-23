/-
The joining term of the glued exponent against fields of one kind.
-/
import Canon.Lemmas.FieldTheory.BVBFV.Glued.Existence
import Canon.Lemmas.FieldTheory.BVBFV.Glued.SeamResidual

/-!
# The glued exponent against fields of one kind

Against a residual vector of pure `A` kind and an `𝔸`-field, the glued exponent is the sum of the
actions of the two pieces on the restrictions, the second piece also getting the seam field which
represents the action of the first on these.  Against a residual vector of pure `B` kind it is
the same with the pieces exchanged: the first gets, as a `𝔹`-field of the seam, the representative
of the class of the second.

## Main results

* `BVBFV.BoundaryGluing.gluedExponent_add_eq`: pure `A` kind.
* `BVBFV.BoundaryGluing.gluedExponent_pureB_eq`: pure `B` kind.
-/

open scoped Manifold ContDiff
open Manifold Module Set

set_option maxSynthPendingDepth 3

noncomputable section

namespace BVBFV

variable {n : ℕ} {P : PolarisedManifold n}

/-- The effective action is graded symmetric. -/
theorem effectiveAction_comm (G : GaugeFixing P) (x y : (stateFields P).Point) :
    effectiveAction G [x, y] = koszulSign ℝ ((stateFields P).degree x.1)
      ((stateFields P).degree y.1) * effectiveAction G [y, x] :=
  (effectiveAction_mem G).2.2 [] [] x y

/-- The effective action vanishes on entries whose degrees are not opposite. -/
theorem effectiveAction_eq_zero_of_degree (G : GaugeFixing P) (x y : (stateFields P).Point)
    (h : (stateFields P).degree x.1 + (stateFields P).degree y.1 ≠ 0) :
    effectiveAction G [x, y] = 0 :=
  hasDegree_effectiveAction G [x, y] (by simpa [GradedSpace.listDegree] using h)

/-- The effective action on an `𝔸`-field and a residual field without `b`. -/
theorem effectiveAction_aField_of_snd_eq_zero (G : GaugeFixing P) {r : ℕ}
    (α : formsOn P P.aPart r) {g : ℤ} {v : ResidualFields P g} (hv : v.2 = 0) :
    effectiveAction G [⟨Sum.inr (Sum.inl r), α⟩, leftPoint _ v] = 0 := by
  show (0 : ℝ) + _ * orderedAction G (leftPoint _ v) ⟨Sum.inr (Sum.inl r), α⟩ = 0
  rw [zero_add]
  refine mul_eq_zero_of_right _ (finsum_eq_zero_of_forall_eq_zero fun k => ?_)
  show _ * boundaryWedgeIntegral (pullback (𝓡 n) (𝓡∂ (n + 1)) P.incl
    (G.repB k.1 (v.2 k)).1.1) α.1 = 0
  rw [congrFun hv k, show G.repB k.1
      ((0 : (k : {k : ℕ // (k : ℤ) = (n : ℤ) - 1 - g}) → P.cohomologyB k.1) k) = 0
    from map_zero _]
  refine mul_eq_zero_of_right _ ?_
  rw [show ((0 : P.closedB k.1).1.1) = (0 : ℝ) • (0 : P.closedB k.1).1.1 from (zero_smul ℝ _).symm,
    pullback_smul, boundaryWedgeIntegral, integral_wedgeForms_smul_left, zero_mul]

/-- The effective action on a `𝔹`-field and a residual field without `a`. -/
theorem effectiveAction_bField_of_fst_eq_zero (G : GaugeFixing P) {p : ℕ}
    (β : formsOn P P.bPart p) {g : ℤ} {v : ResidualFields P g} (hv : v.1 = 0) :
    effectiveAction G [⟨Sum.inr (Sum.inr p), β⟩, leftPoint _ v] = 0 := by
  show orderedAction G ⟨Sum.inr (Sum.inr p), β⟩ (leftPoint _ v) + _ * (0 : ℝ) = 0
  rw [mul_zero, add_zero]
  refine finsum_eq_zero_of_forall_eq_zero fun k => ?_
  show _ * boundaryWedgeIntegral β.1 (pullback (𝓡 n) (𝓡∂ (n + 1)) P.incl
    (G.repA k.1 (v.1 k)).1.1) = 0
  rw [congrFun hv k, show G.repA k.1
      ((0 : (k : {k : ℕ // (k : ℤ) = 1 - g}) → P.cohomologyA k.1) k) = 0 from map_zero _]
  refine mul_eq_zero_of_right _ ?_
  rw [show ((0 : P.closedA k.1).1.1) = (0 : ℝ) • (0 : P.closedA k.1).1.1 from (zero_smul ℝ _).symm,
    pullback_smul, boundaryWedgeIntegral, integral_wedgeForms_smul_right, zero_mul]

namespace BoundaryGluing

variable {P₁ P₂ : PolarisedManifold n} (G : BoundaryGluing P₁ P₂ P)
  (G₁ : GaugeFixing P₁) (G₂ : GaugeFixing P₂) {ħ : ℝ} (hħ : ħ ≠ 0)

/-- The glued exponent on two entries: the pieces and the two joining terms. -/
theorem gluedExponent_pair (x y : (gluedFields G).Point) :
    G.gluedExponent G₁ G₂ hħ [x, y] =
      Complex.I / ħ * (effectiveAction G₁ [G.leftRestriction x, G.leftRestriction y] : ℂ) +
        (G.seamData G₁ G₂ ħ hħ).cross (G.leftRestriction x) (G.rightRestriction y) +
      (koszulSign ℂ ((gluedFields G).degree x.1) ((gluedFields G).degree y.1) *
          (G.seamData G₁ G₂ ħ hħ).cross (G.leftRestriction y) (G.rightRestriction x) +
        Complex.I / ħ * (effectiveAction G₂ [G.rightRestriction x, G.rightRestriction y] : ℂ)) := by
  rw [gluedExponent]
  simp only [comap_cons, comap_nil, restrictionMap_apply, List.map_cons, List.map_nil,
    List.sum_cons, List.sum_nil, add_zero]
  show _ + (G.seamData G₁ G₂ ħ hħ).glued [leftEntry _ _, rightEntry _ _] +
    ((G.seamData G₁ G₂ ħ hħ).glued [rightEntry _ _, leftEntry _ _] + _) = _
  rw [SeamData.glued_left_right, SeamData.glued_right_left, G.degree_rightRestriction x,
    G.degree_leftRestriction y]
  rfl

/-- The seam fields representing the action against an entry vanish when the action of the first
piece on seam fields and the entry does. -/
theorem partner_eq_zero {x : (stateFields P₁).Point} {q : Fin (n + 1)}
    (h : ∀ β : formsOn P₁ (range G.seam₁) (q : ℕ), effectiveAction G₁ [seamFieldB G β, x] = 0) :
    (G.seamData G₁ G₂ ħ hħ).partner x q = 0 :=
  G.eq_zero_of_forall_seamIntegral_eq_zero (Nat.add_sub_of_le (Nat.lt_succ_iff.1 q.2)) _
    fun β => ((G.exists_seamPartner G₁ q x).choose_spec β).symm.trans (h β)

/-- The joining term vanishes if the second entry is killed by all `𝔸`-fields. -/
theorem cross_eq_zero (x : (stateFields P₁).Point) {y : (stateFields P₂).Point}
    (h : ∀ (r : ℕ) (J : formsOn P₂ P₂.aPart r),
      effectiveAction G₂ [⟨Sum.inr (Sum.inl r), J⟩, y] = 0) :
    (G.seamData G₁ G₂ ħ hħ).cross x y = 0 := by
  refine Finset.sum_eq_zero fun q _ => mul_eq_zero_of_right _ ?_
  show Complex.I / ħ * (effectiveAction G₂ [_, y] : ℂ) = 0
  exact mul_eq_zero_of_right _ (Complex.ofReal_eq_zero.2 (h _ _))

/-- The coefficient of the joining term of a degree. -/
theorem crossCoefficient_eq (q : Fin (n + 1)) :
    (G.seamData G₁ G₂ ħ hħ).crossCoefficient q = (-1 : ℂ) ^ (n + n * (q : ℕ)) := by
  show Complex.I * ħ * (-1) ^ (n + 1) * koszulSign ℂ ((n + 1 + (q : ℕ) : ℕ) : ℤ) (1 + (q : ℕ)) *
    koszulSign ℂ ((n + 1 + (q : ℕ) : ℕ) : ℤ) ((n + 1 + (q : ℕ) : ℕ) : ℤ) * (Complex.I / ħ) = _
  have hħ' : (ħ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hħ
  rcases Nat.even_or_odd n with hn | hn <;> rcases Nat.even_or_odd (q : ℕ) with hq | hq <;>
    simp [koszulSign, Int.negOnePow_add, pow_add, pow_mul, hn.neg_one_pow,
      hq.neg_one_pow, Int.negOnePow_even, Int.negOnePow_odd, mul_add, add_mul, hn, hq,
      parity_simps] <;> field_simp <;> simp [Complex.I_sq]

/-- **The glued exponent against pure `A` kind.**  Let `w` be a residual vector without `b₂`, `φ`
an `𝔸`-field and `J` the seam field representing the action of the first piece on them.  Then the
exponent on any entry and `φ + w` is the sum of the actions of the pieces, the second getting
`J`. -/
theorem gluedExponent_add_eq (y : (gluedFields G).Point) {r : ℕ} (φ : formsOn P P.aPart r)
    (w : PairResidual P₁ P₂ (1 - (r : ℤ))) (hw : w.2.2 = 0)
    (J : formsOn P₂ (range G.seam₂) r)
    (hJ : ∀ p, p + r = n → ∀ β : formsOn P₁ (range G.seam₁) p,
      effectiveAction G₁ [seamFieldB G β, G.leftRestriction ⟨Sum.inr (Sum.inl r), φ⟩] +
          effectiveAction G₁ [seamFieldB G β, leftPoint _ w.1] =
        (-1 : ℝ) ^ (n + p * (1 + r)) * seamIntegral G β J) :
    G.gluedExponent G₁ G₂ hħ [y, ⟨Sum.inr (Sum.inl r), φ⟩] +
        G.gluedExponent G₁ G₂ hħ [y, leftPoint _ w] =
      Complex.I / ħ *
        ((effectiveAction G₁ [G.leftRestriction y, G.leftRestriction ⟨Sum.inr (Sum.inl r), φ⟩] +
          effectiveAction G₁ [G.leftRestriction y, leftPoint _ w.1] +
          (effectiveAction G₂ [G.rightRestriction y,
              G.rightRestriction ⟨Sum.inr (Sum.inl r), φ⟩] +
            effectiveAction G₂ [G.rightRestriction y, seamFieldA G J] +
            effectiveAction G₂ [G.rightRestriction y, leftPoint _ w.2]) : ℝ) : ℂ) := by
  set d := G.seamData G₁ G₂ ħ hħ
  set x : (gluedFields G).Point := ⟨Sum.inr (Sum.inl r), φ⟩
  have hφ0 : d.cross (G.leftRestriction y) (G.rightRestriction x) = 0 :=
    G.cross_eq_zero G₁ G₂ hħ _ fun r' J' => show (0 : ℝ) + _ * 0 = 0 by simp
  have hw0 : d.cross (G.leftRestriction y) (G.rightRestriction (leftPoint _ w)) = 0 :=
    G.cross_eq_zero G₁ G₂ hħ _ fun r' J' => effectiveAction_aField_of_snd_eq_zero G₂ J' hw
  have hne : ∀ q : Fin (n + 1), (q : ℕ) + r ≠ n →
      d.partner (G.leftRestriction x) q = 0 ∧ d.partner (leftPoint _ w.1) q = 0 := fun q hq =>
    ⟨G.partner_eq_zero G₁ G₂ hħ fun β => effectiveAction_eq_zero_of_degree G₁ _ _ (by
      show (n : ℤ) - 1 - (q : ℕ) + (1 - (r : ℤ)) ≠ 0
      omega),
    G.partner_eq_zero G₁ G₂ hħ fun β => effectiveAction_eq_zero_of_degree G₁ _ _ (by
      show (n : ℤ) - 1 - (q : ℕ) + (1 - (r : ℤ)) ≠ 0
      omega)⟩
  have hsum : ∀ z : (stateFields P₂).Point,
      d.cross (G.leftRestriction x) z + d.cross (leftPoint _ w.1) z =
        Complex.I / ħ * (effectiveAction G₂ [seamFieldA G J, z] : ℂ) := by
    intro z
    rw [SeamData.cross, SeamData.cross, ← Finset.sum_add_distrib]
    by_cases hr : r ≤ n
    · obtain ⟨q₀, rfl⟩ : ∃ q₀ : Fin (n + 1), n - (q₀ : ℕ) = r :=
        ⟨⟨n - r, by omega⟩, by simp; omega⟩
      have hq₀ := Nat.lt_succ_iff.1 q₀.2
      rw [Finset.sum_eq_single q₀ ?_ (by simp)]
      · set A : formsOn P₂ (range G.seam₂) (n - (q₀ : ℕ)) :=
          (G.exists_seamPartner G₁ q₀ (G.leftRestriction x)).choose
        set B : formsOn P₂ (range G.seam₂) (n - (q₀ : ℕ)) :=
          (G.exists_seamPartner G₁ q₀ (leftPoint _ w.1)).choose
        set s : ℝ := (-1 : ℝ) ^ (n + (q₀ : ℕ) * (1 + (n - (q₀ : ℕ)))) with hs
        have hp : A + B = s • J := by
          refine sub_eq_zero.1 (G.eq_zero_of_forall_seamIntegral_eq_zero (q := (q₀ : ℕ))
            (by omega) _ fun β => ?_)
          rw [← G.seamPairing_apply, map_sub, map_add, map_smul, smul_eq_mul, G.seamPairing_apply,
            G.seamPairing_apply, G.seamPairing_apply, sub_eq_zero, hs, ← hJ _ (by omega) β]
          exact (congrArg₂ (· + ·) ((G.exists_seamPartner G₁ q₀ _).choose_spec β)
            ((G.exists_seamPartner G₁ q₀ _).choose_spec β)).symm
        have hadd := (effectiveAction_mem G₂).1 [] [z] (Sum.inr (Sum.inl (n - (q₀ : ℕ))))
          (G.seamInclusionA _ A) (G.seamInclusionA _ B)
        have hsm := (effectiveAction_mem G₂).2.1 [] [z] (Sum.inr (Sum.inl (n - (q₀ : ℕ)))) s
          (G.seamInclusionA _ J)
        rw [← mul_add]
        show d.crossCoefficient q₀ *
          (Complex.I / ħ * (effectiveAction G₂ [⟨Sum.inr (Sum.inl _), G.seamInclusionA _ A⟩, z] : ℂ) +
            Complex.I / ħ *
              (effectiveAction G₂ [⟨Sum.inr (Sum.inl _), G.seamInclusionA _ B⟩, z] : ℂ)) = _
        have hAB : effectiveAction G₂ [⟨Sum.inr (Sum.inl _), G.seamInclusionA _ A⟩, z] +
            effectiveAction G₂ [⟨Sum.inr (Sum.inl _), G.seamInclusionA _ B⟩, z] =
            s * effectiveAction G₂ [seamFieldA G J, z] := by
          have e : G.seamInclusionA _ A + G.seamInclusionA _ B =
              s • G.seamInclusionA _ J := by
            rw [← map_add, hp, map_smul]
          exact hadd.symm.trans ((congrArg (fun v => effectiveAction G₂
            [⟨Sum.inr (Sum.inl (n - (q₀ : ℕ))), v⟩, z]) e).trans hsm)
        rw [← mul_add, ← Complex.ofReal_add, hAB, Complex.ofReal_mul, mul_left_comm (Complex.I / _),
          ← mul_assoc, G.crossCoefficient_eq]
        have h1 : (-1 : ℂ) ^ (n + n * (q₀ : ℕ)) *
            (((-1 : ℝ) ^ (n + (q₀ : ℕ) * (1 + (n - (q₀ : ℕ))))) : ℝ) = 1 := by
          push_cast
          rw [← pow_add]
          obtain ⟨m, hm⟩ : ∃ m, n = (q₀ : ℕ) + m := ⟨n - q₀, by omega⟩
          have he : ∀ a m : ℕ, Even (a + m + (a + m) * a + (a + m + a * (1 + m))) := fun a m => by
            obtain ⟨j, hj⟩ := Nat.even_mul_succ_self a
            exact ⟨a + m + a * m + j, by linear_combination hj⟩
          refine Even.neg_one_pow ?_
          convert he (q₀ : ℕ) m using 1
          rw [show n - (q₀ : ℕ) = m by omega, ← hm]
        rw [hs, h1, one_mul]
      · intro q _ hq
        have hq' : (q : ℕ) + (n - (q₀ : ℕ)) ≠ n := fun h => hq (Fin.ext (by omega))
        rw [(hne q hq').1, (hne q hq').2, d.apply_second_zero d.quadratic₂.1, mul_zero, add_zero]
    · rw [Finset.sum_eq_zero fun q _ => ?_]
      · have hJ0 : J = 0 := Subtype.ext (funext fun u =>
          PolarisedManifold.alternating_eq_zero (not_le.1 hr) _)
        have h0 : effectiveAction G₂ [⟨Sum.inr (Sum.inl r), G.seamInclusionA r J⟩, z] = 0 := by
          have h := (effectiveAction_mem G₂).2.1 [] [z] (Sum.inr (Sum.inl r)) 0
            (G.seamInclusionA r J)
          have e : (0 : ℝ) • G.seamInclusionA r J = G.seamInclusionA r J := by
            rw [hJ0, map_zero, smul_zero]
          exact (congrArg (fun v => effectiveAction G₂ [⟨Sum.inr (Sum.inl r), v⟩, z]) e).symm.trans
            (h.trans (zero_smul ℝ _))
        rw [← G.seamInclusionA_point, h0, Complex.ofReal_zero, mul_zero]
      · rw [(hne q (by omega)).1, (hne q (by omega)).2, d.apply_second_zero d.quadratic₂.1,
          mul_zero, add_zero]
  have hswap : ∀ z : (stateFields P₂).Point,
      koszulSign ℂ ((stateFields P₂).degree z.1) (1 - (r : ℤ)) *
          (effectiveAction G₂ [seamFieldA G J, z] : ℂ) =
        (effectiveAction G₂ [z, seamFieldA G J] : ℂ) := fun z => by
    rw [effectiveAction_comm G₂ z (seamFieldA G J), Complex.ofReal_mul]
    refine congrArg (· * _) ?_
    show _ = ((koszulSign ℝ ((stateFields P₂).degree z.1) (1 - (r : ℤ)) : ℝ) : ℂ)
    simp [koszulSign]
  have hy := hswap (G.rightRestriction y)
  rw [G.degree_rightRestriction y] at hy
  rw [G.gluedExponent_pair, G.gluedExponent_pair, hφ0, hw0]
  simp only [add_zero, Complex.ofReal_add]
  show Complex.I / ħ * (effectiveAction G₁ [G.leftRestriction y, G.leftRestriction x] : ℂ) +
      (koszulSign ℂ _ (1 - (r : ℤ)) * d.cross (G.leftRestriction x) (G.rightRestriction y) +
        Complex.I / ħ * (effectiveAction G₂ [G.rightRestriction y, G.rightRestriction x] : ℂ)) +
    (Complex.I / ħ * (effectiveAction G₁ [G.leftRestriction y, leftPoint _ w.1] : ℂ) +
      (koszulSign ℂ _ (1 - (r : ℤ)) * d.cross (leftPoint _ w.1) (G.rightRestriction y) +
        Complex.I / ħ * (effectiveAction G₂ [G.rightRestriction y, leftPoint _ w.2] : ℂ))) = _
  linear_combination koszulSign ℂ ((gluedFields G).degree y.1) (1 - (r : ℤ)) *
    hsum (G.rightRestriction y) + Complex.I / ħ * hy

/-- **The glued exponent against pure `B` kind.**  Let `w` be a residual vector without `a₁` and
`β` the `𝔹`-field on the seam which restricts as the representative of `b₂`.  Then the exponent
on any entry and `w` is the sum of the actions of the pieces, the first getting `β`. -/
theorem gluedExponent_pureB_eq (y : (gluedFields G).Point) {k : ℕ}
    (w : PairResidual P₁ P₂ ((n : ℤ) - 1 - k)) (hw : w.1.1 = 0)
    (β : formsOn P₁ (range G.seam₁) k)
    (hβ : pullback (𝓡 n) (𝓡 n) G.seam₁ β.1 =
      pullback (𝓡 n) (𝓡∂ (n + 1)) (P₂.incl ∘ G.seam₂) (G₂.repB k (componentB P₂ k w.2)).1.1) :
    G.gluedExponent G₁ G₂ hħ [y, leftPoint _ w] =
      Complex.I / ħ *
        ((effectiveAction G₁ [G.leftRestriction y, leftPoint _ w.1] +
          effectiveAction G₁ [G.leftRestriction y, seamFieldB G β] +
          effectiveAction G₂ [G.rightRestriction y, leftPoint _ w.2] : ℝ) : ℂ) := by
  set d := G.seamData G₁ G₂ ħ hħ
  have hw0 : d.cross (leftPoint _ w.1) (G.rightRestriction y) = 0 := by
    refine Finset.sum_eq_zero fun q _ => ?_
    rw [G.partner_eq_zero G₁ G₂ hħ fun γ => effectiveAction_bField_of_fst_eq_zero G₁ _ hw,
      d.apply_second_zero d.quadratic₂.1, mul_zero]
  set x₁ := G.leftRestriction y
  have hcross : d.cross x₁ (leftPoint _ w.2) =
      Complex.I / ħ * (effectiveAction G₁ [x₁, seamFieldB G β] : ℂ) := by
    have hval : ∀ (q : ℕ) (hq : q + k = n) (J : formsOn P₂ (range G.seam₂) q),
        effectiveAction G₂ [seamFieldA G J, leftPoint _ w.2] =
          koszulSign ℝ (1 - (q : ℤ)) ((n : ℤ) - 1 - k) * ((-1) ^ (n + k * (1 + q)) *
            seamIntegral G β J) := by
      intro q hq J
      show (0 : ℝ) + _ * orderedAction G₂ (leftPoint _ w.2) _ = _
      rw [zero_add]
      refine congrArg _ ((finsum_eq_single _
        (⟨k, by ring⟩ : {j : ℕ // (j : ℤ) = (n : ℤ) - 1 - ((n : ℤ) - 1 - k)})
        fun j hj => absurd (Subtype.ext (Nat.cast_injective (j.2.trans (by ring)))) hj).trans ?_)
      show (-1 : ℝ) ^ (n + 1) * (-1) ^ (k * (1 + q)) * boundaryWedgeIntegral
        (pullback (𝓡 n) (𝓡∂ (n + 1)) P₂.incl (G₂.repB k (componentB P₂ k w.2)).1.1) J.1 = _
      rw [G.boundaryWedgeIntegral_seam₂ J
          ((G₂.repB k (componentB P₂ k w.2)).1.2.1.pullback P₂.smooth_incl),
        ← pullback_comp (P₂.smooth_incl.mdifferentiable (by simp))
          (G.seam₂_spec.1.mdifferentiable (by simp)), ← hβ, pow_succ, pow_add]
      show _ * -seamIntegral G β J = _
      ring
    have hzero : ∀ q : Fin (n + 1), (q : ℕ) ≠ k →
        d.crossCoefficient q * d.S₂ [d.secondPoint q (d.partner x₁ q), leftPoint _ w.2] = 0 := by
      intro q hq
      refine mul_eq_zero_of_right _ ?_
      show Complex.I / ħ * (effectiveAction G₂ [_, _] : ℂ) = 0
      rw [effectiveAction_eq_zero_of_degree G₂ _ _ ?_, Complex.ofReal_zero, mul_zero]
      show (1 : ℤ) - ((n - (q : ℕ) : ℕ) : ℤ) + ((n : ℤ) - 1 - k) ≠ 0
      have := q.2
      omega
    by_cases hk : k < n + 1
    · rw [SeamData.cross, Finset.sum_eq_single (⟨k, hk⟩ : Fin (n + 1))
        (fun q _ hq => hzero q fun h => hq (Fin.ext h)) (by simp)]
      show _ * (Complex.I / ħ * (effectiveAction G₂ [seamFieldA G
        (G.exists_seamPartner G₁ ⟨k, hk⟩ x₁).choose, _] : ℂ)) = _
      rw [hval (n - k) (by omega), ← (G.exists_seamPartner G₁ ⟨k, hk⟩ x₁).choose_spec β,
        effectiveAction_comm G₁ (seamFieldB G β) x₁, G.crossCoefficient_eq]
      by_cases hdeg : (stateFields P₁).degree x₁.1 + ((n : ℤ) - 1 - k) = 0
      · have hd : (stateFields P₁).degree x₁.1 = -((n : ℤ) - 1 - k) := by omega
        have hkk : koszulSign ℝ (1 - ((n - k : ℕ) : ℤ)) ((n : ℤ) - 1 - k) *
            koszulSign ℝ ((n : ℤ) - 1 - k) ((stateFields P₁).degree x₁.1) = 1 := by
          rw [hd, show (1 : ℤ) - ((n - k : ℕ) : ℤ) = -((n : ℤ) - 1 - k) by omega,
            koszulSign_comm (-((n : ℤ) - 1 - k)), koszulSign_mul_self]
        have hsgn : (-1 : ℂ) ^ (n + n * k) * (-1) ^ (n + k * (1 + (n - k))) = 1 := by
          rw [← pow_add]
          obtain ⟨j, hj⟩ := Nat.even_mul_succ_self k
          obtain ⟨m, hm⟩ : ∃ m, n - k = m := ⟨_, rfl⟩
          refine Even.neg_one_pow ⟨k + m + k * m + j, ?_⟩
          rw [hm, show n = k + m by omega]
          linear_combination hj
        have hkk' := congrArg (fun t : ℝ => (t : ℂ)) hkk
        simp only [Complex.ofReal_mul, Complex.ofReal_one] at hkk'
        show _ * (_ * ((koszulSign ℝ (1 - ((n - k : ℕ) : ℤ)) ((n : ℤ) - 1 - k) * (_ *
          (koszulSign ℝ ((n : ℤ) - 1 - k) _ * _)) : ℝ) : ℂ)) = _
        push_cast
        linear_combination (Complex.I / ħ * (effectiveAction G₁ [x₁, seamFieldB G β] : ℂ)) *
          ((-1 : ℂ) ^ (n + n * k) * (-1) ^ (n + k * (1 + (n - k)))) * hkk' +
          (Complex.I / ħ * (effectiveAction G₁ [x₁, seamFieldB G β] : ℂ)) * hsgn
      · rw [effectiveAction_eq_zero_of_degree G₁ x₁ (seamFieldB G β) hdeg]
        simp
    · rw [SeamData.cross, Finset.sum_eq_zero fun q _ => hzero q (by omega)]
      have hβ0 : β = 0 := Subtype.ext (funext fun u =>
        PolarisedManifold.alternating_eq_zero (by omega : n < k) _)
      have h0 : effectiveAction G₁ [x₁, seamFieldB G β] = 0 := by
        have h := (effectiveAction_mem G₁).2.1 [x₁] [] (Sum.inr (Sum.inr k)) 0
          (seamFieldB G β).2
        refine Eq.trans ?_ (h.trans (zero_smul ℝ _))
        refine congrArg (fun v => effectiveAction G₁ [x₁, ⟨Sum.inr (Sum.inr k), v⟩]) ?_
        refine Eq.trans ?_ (zero_smul ℝ (seamFieldB G β).2).symm
        exact Subtype.ext (congrArg (fun b => b.1) hβ0)
      rw [h0, Complex.ofReal_zero, mul_zero]
  rw [G.gluedExponent_pair]
  show _ + d.cross x₁ (leftPoint _ w.2) + (_ * d.cross (leftPoint _ w.1) _ + _) = _
  rw [hw0, hcross]
  show _ + _ + (_ * 0 + Complex.I / ħ * (effectiveAction G₂ [_, leftPoint _ w.2] : ℂ)) = _
  push_cast
  show Complex.I / ħ * (effectiveAction G₁ [x₁, leftPoint _ w.1] : ℂ) + _ + _ = _
  ring

end BoundaryGluing

end BVBFV
