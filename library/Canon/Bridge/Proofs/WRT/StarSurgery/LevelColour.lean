/-
The colour of a level of quantum `sl₂` and the Kirby colour of the Kauffman bracket.
-/
import Canon.Bridge.Proofs.Braid.ClosedLinkVia
import Canon.Other.Proofs.Lemmas.Braid.Closure.AscendingFramed
import Canon.Other.Proofs.Lemmas.QuantumInvariant.RankOneBridge.Kirby
import Canon.Other.Proofs.Lemmas.QuantumInvariant.SimpleLie.LevelKirby.ModelSum
import Canon.Other.Proofs.Lemmas.QuantumInvariant.Cyclotomic.Evaluation
import Canon.Other.Proofs.Lemmas.QuantumInvariant.UnorientedKirbyBracket
import Canon.Other.Proofs.Lemmas.QuantumInvariant.PeriodicTorus.LevelDictionary
import Canon.Lemmas.Verlinde.SineSums

/-!
# The colour of a level of `sl₂` at the root of the Kauffman bracket

At the level `k`, with `r = k + 2`, the root of `SU(2)` is `a = exp(πi/(2r))`, and a framed link of
at least two components coloured by the colour of the level has the Kirby coloured bracket of any
of its diagrams at `a` as value.  The two curls give the two Kirby coloured curls.

## Main results

* `Canon.CartanDatum.IsLinkColourValue.eq_bracketEval_kirbyJones`: the value of a link.
* `Canon.CartanDatum.levelScale_two_eq`: the scale is `√(2/r) sin(π/r)`.
-/

noncomputable section

open Finset

namespace Canon

namespace CartanDatum

open BraidGroup BraidWord RankOneBridge Canon.MelvinMorton

/-- The root of the level `k` of `SU(2)` is `exp(πi/(2r))`, `r = k + 2`. -/
theorem coe_suLevelRoot_two (k : ℕ) :
    ((suLevelRoot 2 k : ℂˣ) : ℂ) = Complex.exp (Real.pi * Complex.I / (2 * (k + 2 : ℕ))) := by
  rw [suLevelRoot, levelRoot, Units.val_mk0, NaturalModule.weightDenominator_A1]
  congr 1
  push_cast
  ring

/-- The dimension of a weight at the level of `SU(2)` is a quantum integer. -/
theorem suQuantumDimension_two (k : ℕ) (v : Fin 1 → ℕ) :
    suQuantumDimension 2 k v = qNat (suLevelRoot 2 k ^ 2) (v 0 + 1) := by
  have hN : (typeA 1).connectionIndex = 2 := by
    rw [TypeA.isFiniteType.connectionIndex_eq_natAbs_det]
    simp [typeA, CartanMatrix.A]
  show (typeA 1).weylQuantumDimension ((typeA 1).quantumParameter (suLevelRoot 2 k)) v = _
  rw [quantumParameter, hN]
  have hqd : ∀ (q : ℂˣ) (u : Fin 1 → ℕ), (typeA 1).weylQuantumDimension q u = qNat q (u 0 + 1) :=
    fun q u => LusztigSpecialisation.trace_pivotalElement_weylModule_A1 q u
  exact hqd _ v

/-- The coefficient of a weight in the colour of the level of `SU(2)`. -/
theorem levelColour_two_apply (k : ℕ) (v : Fin 1 → ℕ) :
    levelColour 2 k v =
      if v 0 < k + 1 then qNat (suLevelRoot 2 k ^ 2) (v 0 + 1) else 0 := by
  rw [levelColour_apply]
  refine if_congr ?_ ?_ rfl
  · simp [levelWeights, Fin.forall_fin_one]
  · exact suQuantumDimension_two k v

/-- **The value of a framed link in the colour of the level of `SU(2)`** is the Kirby coloured
bracket of any diagram of it at the root of the level. -/
theorem IsLinkColourValue.eq_bracketEval_kirbyJones {k : ℕ} {L : SpatialFramedLink}
    (hn : 2 ≤ L.numComponents) {y : ℂ}
    (hy : (typeA 1).IsLinkColourValue (suLevelRoot 2 k) L (fun _ => levelColour 2 k) y)
    {D : LinkDiagram} (hD : D.RepresentsFramed L) :
    y = bracketEval (suLevelRoot 2 k) (D.kirbyJones (k + 2)) := by
  classical
  obtain ⟨-, n, β, f, hl, hx⟩ := hy
  have hn' : 2 ≤ n := hn.trans (by simpa using Fintype.card_le_of_surjective f hl.surjective)
  obtain ⟨v, rfl⟩ := ofWord_surjective β
  set w := cancellingPairs n ++ v
  have hw : ∀ p, IsTouched w p := isTouched_cancellingPairs_append hn' v
  rw [← (ofWord_cancellingPairs_append v).1] at hl hx
  change (ofWord w).IsLabelledClosure L f at hl
  change (typeA 1).IsColourValue _ (ofWord w) f _ y at hx
  obtain ⟨hg, e, hvia, -⟩ := hl.exists_closedLink_isIsotopicVia
  have hW : w.closureDiagram.RepresentsFramed L :=
    ⟨_, isProjectionOf_closedLink _, e, hvia⟩
  rw [hD.kirbyJones_eq hW (SpatialFramedLink.isIsotopicUnoriented_refl L)]
  obtain ⟨jc, hjc⟩ := exists_componentEquiv (w := w) (by omega) (hw := hw) hl.surjective
    hl.apply_eq_iff
  rw [(isColourValue_iff_sum_eval_framedColoredJones (suLevelRoot 2 k) (by omega)
    (w := w) (hw := hw) (isAscending_cancellingPairs_append v) hl.surjective hl.apply_eq_iff hjc
    _ _).1 hx]
  refine (Eq.trans ?_ (sum_subset (s₁ := Fintype.piFinset fun _ : Fin L.numComponents =>
      (levelColour 2 k).support)
    (f := fun g : Fin L.numComponents → Fin 1 → ℕ => (∏ j, levelColour 2 k (g j)) *
      LaurentPolynomial.eval₂ (Int.castRingHom ℂ) (suLevelRoot 2 k)
        (w.closureDiagram.framedColoredJones fun i => g (jc i) 0 + 1))
    (s₂ := (univ : Finset (w.closureDiagram.Component → Fin (k + 2 - 1))).image
      fun c j _ => (c (jc.symm j) : ℕ)) ?_ ?_)).trans ?_
  · congr!
  · intro g hg
    have hlt : ∀ j, g j 0 < k + 1 := fun j => by
      by_contra hlt
      exact (Finsupp.mem_support_iff.1 (Fintype.mem_piFinset.1 hg j))
        ((levelColour_two_apply k _).trans (if_neg hlt))
    exact mem_image.2 ⟨fun i => ⟨g (jc i) 0, hlt _⟩, mem_univ _,
      funext fun j => funext fun (i : Fin 1) => by
      simp [Subsingleton.elim i 0]⟩
  · intro g _ hg
    simp only [Fintype.mem_piFinset, not_forall, Finsupp.mem_support_iff, not_not] at hg
    obtain ⟨j, hj⟩ := hg
    rw [prod_eq_zero (mem_univ j) hj, zero_mul]
  · rw [sum_image fun c _ c' _ h => funext fun i => Fin.ext (by
      simpa using congrFun (congrFun h (jc i)) 0)]
    rw [LinkDiagram.kirbyJones, map_sum]
    refine sum_congr rfl fun c _ => ?_
    rw [map_mul, map_prod, ← jc.prod_comp]
    refine congrArg₂ (· * ·) (prod_congr rfl fun i _ => ?_) ?_
    · simp only [Equiv.symm_apply_apply]
      have hci : (c i : ℕ) < k + 1 := by have := (c i).isLt; omega
      rw [levelColour_two_apply, if_pos hci, bracketQInt,
        map_qInt]
      rw [show ((c i : ℕ) : ℤ) + 1 = (((c i : ℕ) + 1 : ℕ) : ℤ) by push_cast; rfl, qInt_natCast]
      refine congrArg (fun u => qNat u _) ?_
      generalize suLevelRoot 2 k = a
      ext
      simp [bracketEval]
    · generalize suLevelRoot 2 k = a
      simp only [Equiv.symm_apply_apply]
      rfl

/-- The twist of a weight at the level of `SU(2)` is a power of the root. -/
theorem suTwistValue_two (k : ℕ) (v : Fin 1 → ℕ) :
    suTwistValue 2 k v = ((suLevelRoot 2 k : ℂˣ) : ℂ) ^ ((v 0 : ℤ) * (v 0 + 2)) := by
  rw [show suTwistValue 2 k v = _ from suTwistValue_eq (m := 1) (k := k) v, coe_suLevelRoot_two,
    ← Complex.exp_int_mul, expPiI_apply]
  congr 1
  simp only [tracelessForm, levelVector, staircaseWeight, TypeA.sect]
  simp
  field_simp
  ring

/-- A sum over the weights of the level of `SU(2)` is a sum over the colours. -/
theorem sum_levelWeights_two {A : Type*} [AddCommMonoid A] (k : ℕ) (F : (Fin 1 → ℕ) → A) :
    ∑ v ∈ levelWeights 2 k, F v = ∑ i ∈ range (k + 1), F fun _ => i := by
  refine sum_nbij' (fun v => v 0) (fun i _ => i) (fun v hv => ?_) (fun i hi => ?_)
    (fun v _ => funext fun (i : Fin 1) => by simp [Subsingleton.elim i 0]) (fun i _ => rfl)
    fun v _ => by congr; funext (i : Fin 1); simp [Subsingleton.elim i 0]
  · simpa [levelWeights, Fin.forall_fin_one] using hv
  · simpa [levelWeights, Fin.forall_fin_one] using hi

/-- The curl in the colour of the level of `SU(2)` is the Kirby coloured curl. -/
theorem sum_twist_mul_dimension_sq_eq_bracketEval_curl (k : ℕ) :
    (∑ a ∈ levelWeights 2 k, suTwistValue 2 k a ^ (1 : ℤ) * suQuantumDimension 2 k a ^ 2) =
        bracketEval (suLevelRoot 2 k) (LinkDiagram.curl.kirbyJones (k + 2)) ∧
      (∑ a ∈ levelWeights 2 k, suTwistValue 2 k a ^ (-1 : ℤ) * suQuantumDimension 2 k a ^ 2) =
        bracketEval (suLevelRoot 2 k) (LinkDiagram.curl.mirror.kirbyJones (k + 2)) := by
  obtain ⟨h, h'⟩ := LinkDiagram.bracketEval_kirbyJones_curls (k + 2) (suLevelRoot 2 k)
  rw [h, h']
  simp only [sum_levelWeights_two, suTwistValue_two, suQuantumDimension_two]
  refine ⟨sum_congr rfl fun i _ => ?_, sum_congr rfl fun i _ => ?_⟩
  · rw [zpow_one, mul_comm]
  · rw [zpow_neg_one, ← zpow_neg, mul_comm]

/-- At the root of the level the quantum integer is the quotient of sines. -/
theorem qNat_suLevelRoot_two (k i : ℕ) :
    qNat (suLevelRoot 2 k ^ 2) (i + 1) = ((Real.sin ((i + 1 : ℕ) * Real.pi / (k + 2 : ℕ)) /
      Real.sin (Real.pi / (k + 2 : ℕ)) : ℝ) : ℂ) := by
  have hpos : 0 < Real.sin (Real.pi / (k + 2 : ℕ)) := by
    refine Real.sin_pos_of_pos_of_lt_pi (by positivity) (div_lt_self Real.pi_pos ?_)
    exact_mod_cast (by omega : 1 < k + 2)
  have key : ∀ j : ℕ, ((suLevelRoot 2 k ^ 2 : ℂˣ) : ℂ) ^ (j : ℤ) -
      ((suLevelRoot 2 k ^ 2 : ℂˣ) : ℂ) ^ (-(j : ℤ)) =
        2 * Complex.I * Complex.sin ((j : ℂ) * Real.pi / (k + 2 : ℕ)) := fun j => by
    rw [Units.val_pow_eq_pow_val, coe_suLevelRoot_two, ← Complex.exp_nat_mul,
      ← Complex.exp_int_mul, ← Complex.exp_int_mul, Complex.sin]
    have e : ((2 : ℕ) : ℂ) * (Real.pi * Complex.I / (2 * (k + 2 : ℕ))) =
        Real.pi / (k + 2 : ℕ) * Complex.I := by
      push_cast; field_simp
    rw [e]
    push_cast
    ring_nf
    rw [Complex.I_sq]
    ring
  have h1 := key 1
  have h2 := key (i + 1)
  have h := sub_inv_mul_qNat (suLevelRoot 2 k ^ 2) (i + 1)
  have hq : (((suLevelRoot 2 k ^ 2 : ℂˣ)⁻¹ : ℂˣ) : ℂ) =
      ((suLevelRoot 2 k ^ 2 : ℂˣ) : ℂ) ^ (-(1 : ℕ) : ℤ) := by simp
  rw [hq, Units.val_zpow_eq_zpow_val, Units.val_zpow_eq_zpow_val] at h
  simp only [Nat.cast_one, zpow_one, zpow_natCast] at h h1 h2 ⊢
  have hs : Complex.sin ((Real.pi : ℂ) / (k + 2 : ℕ)) ≠ 0 := by
    exact_mod_cast hpos.ne'
  push_cast at h h1 h2 hs ⊢
  rw [eq_div_iff hs]
  refine mul_left_cancel₀ (mul_ne_zero two_ne_zero Complex.I_ne_zero) ?_
  rw [one_mul] at h1
  linear_combination h + h2 - qNat (suLevelRoot 2 k ^ 2) (i + 1) * h1

/-- The scale of the level of `SU(2)` is `√(2/r) sin(π/r)`, `r = k + 2`. -/
theorem levelScale_two_eq (k : ℕ) :
    levelScale 2 k = Real.sqrt (2 / (k + 2 : ℕ)) * Real.sin (Real.pi / (k + 2 : ℕ)) := by
  have hpos : 0 < Real.sin (Real.pi / (k + 2 : ℕ)) := by
    refine Real.sin_pos_of_pos_of_lt_pi (by positivity) (div_lt_self Real.pi_pos ?_)
    exact_mod_cast (by omega : 1 < k + 2)
  rw [levelScale]
  show (Real.sqrt (∑ w ∈ levelWeights 2 k, ‖suQuantumDimension 2 k w‖ ^ 2))⁻¹ = _
  simp only [sum_levelWeights_two, suQuantumDimension_two, qNat_suLevelRoot_two, Complex.norm_real,
    Real.norm_eq_abs, sq_abs, div_pow, ← sum_div]
  have h := Verlinde.sum_sin_sq_pi_div (k + 2) (by omega)
  rw [sum_range_succ'] at h
  simp only [Nat.cast_zero, mul_zero, zero_div, Real.sin_zero, ne_eq, OfNat.ofNat_ne_zero,
    not_false_eq_true, zero_pow, add_zero] at h
  rw [sum_congr rfl fun i _ => by rw [mul_comm _ Real.pi], h, Real.sqrt_div (by positivity),
    Real.sqrt_sq hpos.le, inv_div, Real.sqrt_div zero_le_two, Real.sqrt_div (by positivity)]
  field_simp

end CartanDatum

end Canon

end
