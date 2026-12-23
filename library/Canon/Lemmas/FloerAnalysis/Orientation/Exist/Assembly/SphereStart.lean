/-
Sums with spheres at the complex structure, read in gauges.
-/
import Canon.Lemmas.FloerAnalysis.Orientation.Exist.Assembly.FamilyTransport
import Canon.Lemmas.FloerAnalysis.Orientation.Exist.Assembly.ZeroMapTransport
import Canon.Lemmas.FloerAnalysis.Orientation.Exist.Nesting

/-!
# Sums with spheres at the complex structure

At the complex structure a sum with spheres, read in gauges of the two representatives, is an
insertion of zeros between two normal forms, the shift of the second gauge being larger by the
number of zeros.  So signs that are invariant under insertions are invariant under such sums.

## Main definitions

* `FloerAnalysis.Orientation.IsGaugeSum`: a sum with spheres at the complex structure.
* `FloerAnalysis.Orientation.gaugedField`: the field read in two gauges.

## Main results

* `FloerAnalysis.Orientation.IsGaugeSum.isInsertion`: it is an insertion.
* `FloerAnalysis.Orientation.IsGaugeSum.gaugeSign_eq`: the signs agree.
-/

open scoped Manifold ContDiff Topology
open Set Filter HeegaardFloer SingularInstanton

set_option maxSynthPendingDepth 3

noncomputable section

namespace FloerAnalysis.Orientation

variable {d n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]

/-- The field `M` read in the frames changed by `G` and `G'`. -/
def gaugedField (M G G' : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) (q : ℝ × ℝ) :
    (Fin d → ℂ) →L[ℝ] (Fin d → ℂ) :=
  Ring.inverse (G' q) * (M q * G q)

variable [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X]

/-- A sum with spheres at the complex structure: the field is complex linear with simple positive
zeros, changes the frame on the edges and late, and carries operator to operator. -/
structure IsGaugeSum (r r' : StripRep d X) (M : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ))
    (p : Fin n → ℝ × ℝ) (v : Fin n → (Fin d → ℂ) →L[ℝ] ℂ) : Prop where
  isZeroMap : IsZeroMap (r.operator (complexPath d X)) (r'.operator (complexPath d X)) M p v
  commute : ∀ q ∈ HeegaardFloer.strip, frameStructure r' q * M q = M q * frameStructure r q
  edge : ∀ q ∈ HeegaardFloer.strip, q.1 = 0 ∨ q.1 = 1 →
    r'.map q = r.map q ∧ M q = frameChange r r' 0 q
  late : ∃ R : ℝ, ∀ q ∈ HeegaardFloer.strip, R ≤ |q.2| →
    r'.map q = r.map q ∧ M q = frameChange r r' 0 q
  simpleZero : ∀ k, ∃ w, M (p k) w = 0 ∧
    v k (fderivWithin ℝ M HeegaardFloer.strip (p k) (1, 0) w) ≠ 0 ∧
    v k (fderivWithin ℝ M HeegaardFloer.strip (p k) (0, 1) w) =
      Complex.I * v k (fderivWithin ℝ M HeegaardFloer.strip (p k) (1, 0) w)
  apply_structure : ∀ k w, v k (frameStructure r' (p k) w) = Complex.I * v k w

variable [IsManifold 𝓘(ℂ, Fin d → ℂ) ω X] {Tα Tβ : Set X} {x y z : X}
  {φ φ' : WhitneyClass Tα Tβ x y} {F : FramedTori (d := d) Tα Tβ} {r r' : StripRep d X}
  {M G G' : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)} {p : Fin n → ℝ × ℝ}
  {v : Fin n → (Fin d → ℂ) →L[ℝ] ℂ} {k k' : ℤ}

variable (h : IsGaugeSum r r' M p v) (hr : r.IsOver φ) (hr' : r'.IsOver φ')
  (hG : IsGauge F r x y k G) (hG' : IsGauge F r' x y k' G')
include h hr hr' hG hG'

omit [IsManifold 𝓘(ℂ, Fin d → ℂ) ω X] in
/-- In the gauges the field is complex linear. -/
theorem IsGaugeSum.commute_gaugedField {q : ℝ × ℝ} (hq : q ∈ HeegaardFloer.strip) :
    Commute (gaugedField M G G' q) (Gauge.mulI d) := by
  have hu := hG'.isUnit hq
  have e : Ring.inverse (G' q) * frameStructure r' q = Gauge.mulI d * Ring.inverse (G' q) := by
    calc Ring.inverse (G' q) * frameStructure r' q
        = Ring.inverse (G' q) * (frameStructure r' q * G' q) * Ring.inverse (G' q) := by
          rw [mul_assoc, mul_assoc, Ring.mul_inverse_cancel _ hu, mul_one]
      _ = Gauge.mulI d * Ring.inverse (G' q) := by
          rw [hG'.frameStructure_mul hr' hq, ← mul_assoc, Ring.inverse_mul_cancel _ hu, one_mul]
  show Ring.inverse (G' q) * (M q * G q) * Gauge.mulI d = Gauge.mulI d * _
  rw [mul_assoc, mul_assoc (M q), ← hG.frameStructure_mul hr hq, ← mul_assoc (M q),
    ← h.commute q hq,
    mul_assoc (frameStructure r' q), ← mul_assoc (Ring.inverse (G' q)), e, mul_assoc]
  rfl

omit [IsManifold 𝓘(ℂ, Fin d → ℂ) ω X] hr in
/-- On the edges it is one. -/
theorem IsGaugeSum.gaugedField_edge {q : ℝ × ℝ} (hq : q ∈ HeegaardFloer.strip)
    (he : q.1 = 0 ∨ q.1 = 1) : gaugedField M G G' q = 1 := by
  suffices e : M q * G q = G' q by
    rw [gaugedField, e, Ring.inverse_mul_cancel _ (hG'.isUnit hq)]
  obtain ⟨e1, e2⟩ := h.edge q hq he
  ext w : 1
  have hc : r'.coframe q (r'.frame q (G' q w)) = G' q w := DFunLike.congr_fun (hr'.2.1 q hq).2 _
  rw [e2, ← hc]
  obtain ⟨s, t⟩ := q
  show r'.coframe (s, t) (r.frame (s, t - 0) (G (s, t) w)) = _
  rw [sub_zero]
  refine congrArg _ ?_
  rcases he with rfl | rfl
  · rw [hG.edge_zero, hG'.edge_zero, e1]
  · rw [hG.edge_one, hG'.edge_one, e1]

omit [IsManifold 𝓘(ℂ, Fin d → ℂ) ω X] in
/-- At an end it tends to the quotient of the rotations. -/
theorem IsGaugeSum.endLimit_gaugedField {σ : ℤˣ} (he : r.HasEnd z σ) (he' : r'.HasEnd z σ)
    {B : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)} (hB : IsUnit B) {θ θ' : Fin d → ℝ}
    (hlim : ConvergesAtEnd (fun q => (r.frameInChart z q).comp (G q))
      (fun s => B.comp (TR.endRotation θ s)) σ)
    (hlim' : ConvergesAtEnd (fun q => (r'.frameInChart z q).comp (G' q))
      (fun s => B.comp (TR.endRotation θ' s)) σ) :
    EndLimit (gaugedField M G G') (fun s => TR.endRotation (θ - θ') s) σ := by
  have hs : ∀ η : Fin d → ℝ, ContDiffOn ℝ ∞
      (fun s => B.comp (TR.endRotation η s)) (Icc 0 1) := fun η =>
    contDiffOn_const.clm_comp (contDiffOn_rotation η)
  have hl := IsGauge.endLimit_frameInChart_mul hr hG he (hs θ) hlim
  have hl' := IsGauge.endLimit_frameInChart_mul hr' hG' he' (hs θ') hlim'
  obtain ⟨R, l, hR, -⟩ := exists_rep_end hr' he'
  obtain ⟨R₀, h₀⟩ := h.late
  refine (((hl'.inverse fun s _ => ?_).mul hl).congr (T₀ := max R R₀) fun q hq hT => ?_).congr_limit
    fun s _ => ?_
  · exact hB.mul (isUnit_endRotation θ' s)
  · obtain ⟨e1, e2⟩ := h₀ q hq (((le_max_right _ _).trans hT).trans (by
      rcases Int.units_eq_one_or σ with rfl | rfl <;> simp [le_abs_self, neg_le_abs]))
    have hs' := hR q hq ((le_max_left _ _).trans hT)
    have hf := frameInChart_inverse (hr'.2.1 q hq) hs'
    have hfu := hf.mul (hG'.isUnit hq)
    have eM : M q = Ring.inverse (r'.frameInChart z q) * r.frameInChart z q := by
      rw [e2, frameChange_eq_chart (r := r) (c := 0) hr' hq (by simpa using e1) hs']
      simp
    have key : r.frameInChart z q * G q =
        (r'.frameInChart z q * G' q) * gaugedField M G G' q := by
      rw [gaugedField, mul_assoc, Ring.mul_inverse_cancel_left _ _ (hG'.isUnit hq), eM, mul_assoc,
        Ring.mul_inverse_cancel_left _ _ hf]
    rw [key, Ring.inverse_mul_cancel_left _ _ hfu]
  · show TR.endRotation (θ - θ') s =
      Ring.inverse (B * TR.endRotation θ' s) * (B * TR.endRotation θ s)
    have e : B * TR.endRotation θ s = B * TR.endRotation θ' s * TR.endRotation (θ - θ') s := by
      rw [mul_assoc, ← endRotation_add, add_sub_cancel]
    rw [e, Ring.inverse_mul_cancel_left _ _ (hB.mul (isUnit_endRotation θ' s))]

omit [IsManifold 𝓘(ℂ, Fin d → ℂ) ω X] hr hr' in
/-- It is smooth. -/
theorem IsGaugeSum.contDiffOn_gaugedField :
    ContDiffOn ℝ ∞ (gaugedField M G G') HeegaardFloer.strip :=
  (contDiffOn_inverse hG'.contDiffOn fun _ hq => hG'.isUnit hq).clm_comp
    (h.isZeroMap.contDiffOn.clm_comp hG.contDiffOn)

omit [IsManifold 𝓘(ℂ, Fin d → ℂ) ω X] hr hr' in
/-- It keeps the simple positive zeros. -/
theorem IsGaugeSum.simpleZero_gaugedField (i : Fin n) :
    ∃ w, gaugedField M G G' (p i) w = 0 ∧
      (v i).comp (G' (p i)) (fderivWithin ℝ (gaugedField M G G') HeegaardFloer.strip (p i) (1, 0) w)
          ≠ 0 ∧
      (v i).comp (G' (p i))
          (fderivWithin ℝ (gaugedField M G G') HeegaardFloer.strip (p i) (0, 1) w) =
        Complex.I *
          (v i).comp (G' (p i))
            (fderivWithin ℝ (gaugedField M G G') HeegaardFloer.strip (p i) (1, 0) w) := by
  obtain ⟨w, hw, hne, hI⟩ := h.simpleZero i
  have hq : p i ∈ HeegaardFloer.strip :=
    ⟨Ioo_subset_Icc_self (h.isZeroMap.interior i).1, mem_univ _⟩
  have hu := hG.isUnit hq
  have hu' := hG'.isUnit hq
  set w' := Ring.inverse (G (p i)) w with hw'
  have hGw : G (p i) w' = w := DFunLike.congr_fun (Ring.mul_inverse_cancel _ hu) w
  have hGG : ∀ u, G' (p i) (Ring.inverse (G' (p i)) u) = u := fun u =>
    DFunLike.congr_fun (Ring.mul_inverse_cancel _ hu') u
  have hker : ∀ u, v i (M (p i) u) = 0 := fun u => (h.isZeroMap.eq_zero_iff i _).2 ⟨u, rfl⟩
  have hd : ∀ {A : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)},
      ContDiffOn ℝ ∞ A HeegaardFloer.strip →
      DifferentiableWithinAt ℝ A HeegaardFloer.strip (p i) := fun hA =>
    (hA (p i) hq).differentiableWithinAt (by simp)
  have hiA := hd (contDiffOn_inverse hG'.contDiffOn fun _ hx => hG'.isUnit hx)
  have hMd := hd h.isZeroMap.contDiffOn
  have hGd := hd hG.contDiffOn
  have key : ∀ e : ℝ × ℝ, (v i).comp (G' (p i))
      (fderivWithin ℝ (gaugedField M G G') HeegaardFloer.strip (p i) e w') =
      v i (fderivWithin ℝ M HeegaardFloer.strip (p i) e w) := fun e => by
    show v i (G' (p i) (fderivWithin ℝ (fun q => Ring.inverse (G' q) * (M q * G q))
      HeegaardFloer.strip (p i) e w')) = _
    rw [fderivWithin_fun_mul' (uniqueDiffOn_strip _ hq) hiA (hMd.fun_mul hGd),
      fderivWithin_fun_mul' (uniqueDiffOn_strip _ hq) hMd hGd]
    simp only [add_apply, smul_apply, smul_eq_mul, MulOpposite.smul_eq_mul_unop,
      MulOpposite.unop_op, mul_apply_eq_comp, map_add, hGw, hw, hGG, hker, map_zero, zero_add,
      add_zero]
  refine ⟨w', ?_, ?_, ?_⟩
  · show Ring.inverse (G' (p i)) (M (p i) (G (p i) w')) = 0
    rw [hGw, hw, map_zero]
  · rwa [key]
  · rw [key, key, hI]

variable (hI : IsTamedPath Tα Tβ (complexPath d X)) (hF : F.ExtendsLocally)
include hI hF

omit hI hF in
/-- In the gauges it carries normal form to normal form. -/
theorem IsGaugeSum.operator_gaugedField {ξ : ℝ × ℝ → Fin d → ℂ} (hξ : ξ ∈ stripSections d) :
    modelOperator (gaugePotential r' G') (fun q => gaugedField M G G' q (ξ q)) =
      fun q => gaugedField M G G' q (modelOperator (gaugePotential r G) ξ q) := by
  have hGξ : fieldMul G ξ ∈ stripSections d := (hG.change hr).bijOn_back.mapsTo hξ
  have hsm : ContDiffOn ℝ ∞ (fun q => gaugedField M G G' q (ξ q)) HeegaardFloer.strip :=
    (h.contDiffOn_gaugedField hG hG').clm_apply hξ.1.2.1
  have hback : fieldMul G' (fun q => gaugedField M G G' q (ξ q)) = fieldMul M (fieldMul G ξ) := by
    funext q
    by_cases hq : q ∈ HeegaardFloer.strip
    · exact DFunLike.congr_fun (Ring.mul_inverse_cancel _ (hG'.isUnit hq)) (M q (G q (ξ q)))
    · show G' q (gaugedField M G G' q (ξ q)) = M q (G q (ξ q))
      rw [hξ.1.1 q hq, map_zero, map_zero, map_zero, map_zero]
  rw [hG'.modelOperator_eq hr' (fun s _ q v => complexPath_apply s q v) hsm,
    hG.modelOperator_eq hr (fun s _ q v => complexPath_apply s q v) hξ.1.2.1]
  show fieldMul (fun q => Ring.inverse (G' q))
      (r'.operator (complexPath d X) (fieldMul G' (fun q => gaugedField M G G' q (ξ q)))) =
    fun q => gaugedField M G G' q (fieldMul (fun q => Ring.inverse (G q))
      (r.operator (complexPath d X) (fieldMul G ξ)) q)
  rw [hback, h.isZeroMap.operator_comp _ hGξ]
  funext q
  simp only [fieldMul_apply, gaugedField, mul_apply_eq_comp]
  by_cases hq : q ∈ HeegaardFloer.strip
  · rw [← mul_apply_eq_comp (G q), Ring.mul_inverse_cancel _ (hG.isUnit hq)]
    rfl
  · rw [show r.operator (complexPath d X) (fieldMul G ξ) q = 0 from if_neg hq]
    simp

omit h in
/-- **The shift of the second gauge** is larger by the number of zeros. -/
theorem IsGauge.isGauge_shift_of_sum {f : StripBorder d}
    {Q : (ℝ × ℝ → Fin d → ℂ) → Fin f.n → ℝ}
    (hf : f.IsFraming (r.operator (complexPath d X)) (stripSections d) (stripTargets d)
      (stripForms d))
    (hf' : (StripRep.sphereSumBorder f M Q p v).IsFraming (r'.operator (complexPath d X))
      (stripSections d) (stripTargets d) (stripForms d)) :
    IsGauge F r' x y (k + n) G' := by
  rcases Nat.eq_zero_or_pos d with hd | hd
  · exact hG'.of_subsingleton hd
  have := NeZero.of_pos hd
  obtain ⟨ha, hb⟩ := isGeneric_ends (F := F) hr k
  obtain ⟨-, hb'⟩ := isGeneric_ends (F := F) hr' k'
  have hS := hG.isPotential hr
  have hS' := hG'.isPotential hr'
  have e := (realisation d).index_eq_of_isFraming ((stripModel d).realises _ _ _ ha hb hS)
    ((stripModel d).isFredholm _ _ _ ha hb hS) (hG.isModelFraming hI hF hr hf)
  have e' := (realisation d).index_eq_of_isFraming ((stripModel d).realises _ _ _ ha hb' hS')
    ((stripModel d).isFredholm _ _ _ ha hb' hS') (hG'.isModelFraming hI hF hr' hf')
  rw [modelMap, (isFredholm_index_modelOperator two_lt_four four_ne_top ha hb hS).2,
    sum_floor_shiftEnd] at e
  rw [modelMap, (isFredholm_index_modelOperator two_lt_four four_ne_top ha hb' hS').2,
    sum_floor_shiftEnd] at e'
  have hmn : ∀ (H H' : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) (g : StripBorder d),
      (changeBorder H H' g).m = g.m ∧ (changeBorder H H' g).n = g.n := fun _ _ g => by
    cases g
    exact ⟨rfl, rfl⟩
  simp only [(hmn _ _ _).1, (hmn _ _ _).2, (sphereSumBorder_level f M Q p v).1,
    (sphereSumBorder_level f M Q p v).2] at e e'
  push_cast at e'
  rwa [show k + (n : ℤ) = k' by linarith]

omit hI hF in
/-- **In the gauges it is an insertion.** -/
theorem IsGaugeSum.isInsertion (hk : k' = k + n) :
    IsInsertion (F.angle x) (shiftEnd k (F.angle y)) (gaugePotential r G) (gaugePotential r' G')
      (gaugedField M G G') p (fun i => (v i).comp (G' (p i))) where
  potential := hG.isPotential hr
  potential' := by
    rw [shiftEnd_shiftEnd, add_comm, ← hk]
    exact hG'.isPotential hr'
  contDiffOn := h.contDiffOn_gaugedField hG hG'
  map_smul_I q hq := commute_mulI_iff.1 (h.commute_gaugedField hr hr' hG hG' hq)
  edges t := ⟨h.gaugedField_edge hr' hG hG' ⟨left_mem_Icc.2 zero_le_one, mem_univ _⟩ (Or.inl rfl),
    h.gaugedField_edge hr' hG hG' ⟨right_mem_Icc.2 zero_le_one, mem_univ _⟩ (Or.inr rfl)⟩
  left := ((h.endLimit_gaugedField hr hr' hG hG' hr.2.2.2.2.2.1 hr'.2.2.2.2.2.1
    (ContinuousLinearMap.isUnit_iff_bijective.2 (F.bijective_β x (mem_inter_of_isOver hr).1.2))
      hG.left hG'.left).congr_limit fun s _ => by
        ext w i
        simp).convergesAtEnd
  right := ((h.endLimit_gaugedField hr hr' hG hG' hr.2.2.2.2.2.2 hr'.2.2.2.2.2.2
    (ContinuousLinearMap.isUnit_iff_bijective.2 (F.bijective_β y (mem_inter_of_isOver hr).2.2))
      hG.right hG'.right).congr_limit fun s _ => by
        show TR.endRotation _ s = TR.endRotation _ s
        congr 1
        subst hk
        funext i
        simp only [shiftEnd, Pi.sub_apply, Pi.zero_apply]
        split_ifs <;> push_cast <;> ring).convergesAtEnd
  injective := h.isZeroMap.injective
  interior := h.isZeroMap.interior
  bijective q hq hp := ContinuousLinearMap.isUnit_iff_bijective.1
    ((hG'.isUnit hq).ringInverse.mul ((h.isZeroMap.isUnit hq hp).mul (hG.isUnit hq)))
  surjective i := (h.isZeroMap.surjective i).comp
    (hG'.bijective _ ⟨Ioo_subset_Icc_self (h.isZeroMap.interior i).1, mem_univ _⟩).2
  eq_zero_iff i w := by
    have hq : p i ∈ HeegaardFloer.strip :=
      ⟨Ioo_subset_Icc_self (h.isZeroMap.interior i).1, mem_univ _⟩
    show v i (G' (p i) w) = 0 ↔ w ∈ range (gaugedField M G G' (p i))
    rw [h.isZeroMap.eq_zero_iff]
    constructor
    · rintro ⟨u, hu⟩
      refine ⟨Ring.inverse (G (p i)) u, ?_⟩
      show Ring.inverse (G' (p i)) (M (p i) (G (p i) (Ring.inverse (G (p i)) u))) = w
      rw [← mul_apply_eq_comp (G (p i)), Ring.mul_inverse_cancel _ (hG.isUnit hq)]
      show Ring.inverse (G' (p i)) (M (p i) u) = w
      rw [hu, ← mul_apply_eq_comp, Ring.inverse_mul_cancel _ (hG'.isUnit hq)]
      rfl
    · rintro ⟨u, rfl⟩
      exact ⟨G (p i) u,
        (DFunLike.congr_fun (Ring.mul_inverse_cancel _ (hG'.isUnit hq)) _).symm⟩
  simpleZero := h.simpleZero_gaugedField hG hG'
  apply_smul_I i w := by
    have hq : p i ∈ HeegaardFloer.strip :=
      ⟨Ioo_subset_Icc_self (h.isZeroMap.interior i).1, mem_univ _⟩
    show v i (G' (p i) (Gauge.mulI d w)) = Complex.I * v i (G' (p i) w)
    rw [← h.apply_structure, ← mul_apply_eq_comp, ← hG'.frameStructure_mul hr' hq]
    rfl
  operator_comp _ hξ := h.operator_gaugedField hr hr' hG hG' hξ

variable {sgn : (Fin d → ℝ) → (Fin d → ℝ) →
  (ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) → StripBorder d → ℤ}

/-- **The signs agree** if they are invariant under insertions. -/
theorem IsGaugeSum.gaugeSign_eq (hk : k' = k + n)
    (hins : ∀ a b, IsGeneric a → IsGeneric b → ∀ S S' N q u,
      IsInsertion (n := n) a b S S' N q u →
        IsInsertionSign (sgn a b) (sgn a (shiftEnd n b)) S S' N q u 1)
    {f : StripBorder d} {Q : (ℝ × ℝ → Fin d → ℂ) → Fin f.n → ℝ}
    (hf : f.IsFraming (r.operator (complexPath d X)) (stripSections d) (stripTargets d)
      (stripForms d)) (hQ : IsLift M f Q) :
    gaugeSign sgn F r' x y k' G' (StripRep.sphereSumBorder f M Q p v) =
      gaugeSign sgn F r x y k G f := by
  obtain ⟨ha, hb⟩ := isGeneric_ends (F := F) hr k
  obtain ⟨m₀, n₀, ψ, Qf, Mf⟩ := f
  set Q' : (ℝ × ℝ → Fin d → ℂ) → Fin n₀ → ℝ := fun u => Q (fieldMul G' u) with hQ'
  have hlift : IsLift (gaugedField M G G')
      (changeBorder G (fun q => Ring.inverse (G q)) (⟨m₀, n₀, ψ, Qf, Mf⟩ : StripBorder d)) Q' := by
    refine ⟨fun i => ?_, fun ξ hξ => ?_⟩
    · obtain ⟨q, ℓ, hq, e⟩ := hQ.mem i
      exact ⟨q, ℓ.comp (G' q), hq, funext fun u => congrFun e (fieldMul G' u)⟩
    · show Q (fieldMul G' fun q => gaugedField M G G' q (ξ q)) = Qf (fieldMul G ξ)
      refine Eq.trans (congrArg Q (funext fun q => ?_))
        (hQ.eq _ ((hG.change hr).bijOn_back.mapsTo hξ))
      by_cases hq : q ∈ HeegaardFloer.strip
      · exact DFunLike.congr_fun (Ring.mul_inverse_cancel _ (hG'.isUnit hq)) (M q (G q (ξ q)))
      · show G' q (gaugedField M G G' q (ξ q)) = M q (G q (ξ q))
        rw [hξ.1.1 q hq, map_zero, map_zero, map_zero, map_zero]
  have key := hins _ _ ha hb _ _ _ _ _ (h.isInsertion hr hr' hG hG' hk) _ Q'
    (hG.isModelFraming hI hF hr hf) hlift
  rw [one_mul, shiftEnd_shiftEnd, add_comm, ← hk] at key
  show sgn _ _ _ _ = sgn _ _ _ _
  rw [← key]
  refine congrArg (sgn (F.angle x) (shiftEnd k' (F.angle y)) (gaugePotential r' G')) ?_
  refine (transport_append (fieldMul fun q => Ring.inverse (G' q)) (fieldMul G')
    (⟨m₀, n₀, fun j q => M q (ψ j q), Q, Mf⟩ : StripBorder d)
    (Border.ofComplex id 0 n Fin.elim0 (fun ξ i => v i (ξ (p i))) 0)).trans
      (congrArg₂ Border.append ?_ ?_)
  · show (⟨m₀, n₀, _, _, Mf⟩ : StripBorder d) = ⟨m₀, n₀, _, _, Mf⟩
    refine congrArg (fun a => (⟨m₀, n₀, a, Q', Mf⟩ : StripBorder d))
      (funext fun j => funext fun q => ?_)
    show Ring.inverse (G' q) (M q (ψ j q)) =
      gaugedField M G G' q (Ring.inverse (G q) (ψ j q))
    by_cases hq : q ∈ HeegaardFloer.strip
    · show _ = Ring.inverse (G' q) (M q (G q (Ring.inverse (G q) (ψ j q))))
      rw [← mul_apply_eq_comp (G q), Ring.mul_inverse_cancel _ (hG.isUnit hq)]
      rfl
    · have h0 : ψ j q = 0 := (hf.1 j).1 q hq
      simp [h0]
  · refine congrArg₂ (fun a b => (⟨0 * 2, n * 2, a, b, _⟩ : StripBorder d))
      (funext fun j => absurd j.2 (by simp)) ?_
    rfl

end FloerAnalysis.Orientation
