import Canon.Lemmas.CobordismLow.Generic.JetAlgebra
import Mathlib.Analysis.Analytic.Order

/-!
# Flat jets are cut out by many independent equations

A jet is flat up to the step `r` when it is not finite in any of the orders `jetOrder 0`, …,
`jetOrder r`, each the square of the successor of the previous one.  Since the coefficients of the
degrees new at a step can always make a jet finite, a minor of that step, or one of its partial
derivatives in the new coefficients, vanishes and has a nonzero derivative in a new coefficient.
So the flat jets up to the step `r` lie in countably many level sets of `r` independent equations.

## Main definitions

* `CobordismLow.jetOrder`: the orders of the steps.
* `CobordismLow.IsFlatJet r c`: the jet is flat up to the step `r`.
* `CobordismLow.JetSpace r`, `CobordismLow.jetCoeff`: the coefficients that the steps up to `r`
  see.

## Main results

* `CobordismLow.exists_countable_equations_flatJet`: the equations.
-/

open Module
open scoped ContDiff

noncomputable section

namespace CobordismLow

/-- The orders in which flatness is tested. -/
def jetOrder : ℕ → ℕ
  | 0 => 0
  | r + 1 => (jetOrder r + 1) ^ 2

/-- The orders increase. -/
theorem jetOrder_lt_succ (r : ℕ) : jetOrder r < jetOrder (r + 1) := by
  simp only [jetOrder]
  exact Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (Nat.le_self_pow (by norm_num) _)

/-- A jet is flat up to the step `r` when it is finite in none of the orders up to `jetOrder r`. -/
def IsFlatJet (r : ℕ) (c : ℕ × ℕ → ℝ) : Prop :=
  ∀ s ≤ r, ¬ IsFiniteJet (jetOrder s) c

/-- The coefficients seen by the steps up to `r`. -/
abbrev JetSpace (r : ℕ) : Type := JetIndex (jetOrder r + 1) → ℝ

/-- The coefficients of a point of a space of jets, zero in higher degrees. -/
def jetCoeff {r : ℕ} (v : JetSpace r) (q : ℕ × ℕ) : ℝ :=
  if h : q.1 + q.2 ≤ jetOrder r + 1 then v (JetIndex.mk q.1 q.2 h) else 0

/-- Finiteness in the order `K` sees only the coefficients of degree at most `K + 1`. -/
theorem jetColumn_congr {K : ℕ} {c c' : ℕ × ℕ → ℝ}
    (h : ∀ i j, i + j ≤ K + 1 → c (i, j) = c' (i, j)) : jetColumn K c = jetColumn K c' := by
  funext a
  refine PiLp.ext fun β => ?_
  have hβ : β.exponents.1 + β.exponents.2 ≤ K := β.2
  rw [jetColumn_apply, jetColumn_apply]
  split_ifs with hle
  · cases a.1 <;> simp only [gradCoeff]
    · rw [h _ _ (by omega)]
    · rw [h _ _ (by omega)]
  · rfl

/-- Finiteness in the order `K` depends only on the coefficients of degree at most `K + 1`. -/
theorem isFiniteJet_congr {K : ℕ} {c c' : ℕ × ℕ → ℝ}
    (h : ∀ i j, i + j ≤ K + 1 → c (i, j) = c' (i, j)) : IsFiniteJet K c ↔ IsFiniteJet K c' := by
  unfold IsFiniteJet gradientSpan
  rw [jetColumn_congr h]

/-- The orders are monotone. -/
theorem jetOrder_mono : Monotone jetOrder :=
  monotone_nat_of_le_succ fun r => (jetOrder_lt_succ r).le

/-- The coefficient of a point of a space of jets depends smoothly on it. -/
theorem contDiff_jetCoeff {r : ℕ} {n : WithTop ℕ∞} (q : ℕ × ℕ) :
    ContDiff ℝ n fun v : JetSpace r => jetCoeff v q := by
  by_cases h : q.1 + q.2 ≤ jetOrder r + 1
  · simpa [jetCoeff, h] using contDiff_apply ℝ ℝ (JetIndex.mk q.1 q.2 h)
  · simpa [jetCoeff, h] using contDiff_const

/-- The minors are analytic in the coefficients. -/
theorem contDiff_jetMinor_jetCoeff {r K : ℕ} {n : WithTop ℕ∞}
    (s : Fin (finiteRank K) → Bool × JetIndex K) :
    ContDiff ℝ n fun v : JetSpace r => jetMinor K (jetCoeff v) s := by
  classical
  have hentry : ∀ a β, ContDiff ℝ n fun v : JetSpace r => jetColumn K (jetCoeff v) (s a) β := by
    intro a β
    simp only [jetColumn_apply]
    split_ifs
    · cases (s a).1 <;> simp only [gradCoeff] <;>
        exact contDiff_const.mul (contDiff_jetCoeff _)
    · exact contDiff_const
  simp only [jetMinor, Matrix.det_apply', Matrix.gram_apply, PiLp.inner_apply, RCLike.inner_apply,
    conj_trivial]
  exact ContDiff.sum fun σ _ => contDiff_const.mul
    (contDiff_prod fun i _ => ContDiff.sum fun β _ => (hentry _ β).mul (hentry _ β))

/-- A function analytic everywhere on a finite-dimensional space whose derivatives at a point
vanish on all words in finitely many vectors is constant zero on the affine subspace through the
point which they span. -/
theorem eq_zero_of_iteratedFDeriv_words {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {κ : Type*} [Fintype κ] {P : V → ℝ} (hP : ContDiff ℝ ω P) {v : V} {e : κ → V}
    (h : ∀ n (w : Fin n → κ), iteratedFDeriv ℝ n P v (e ∘ w) = 0) (x : κ → ℝ) :
    P (v + ∑ j, x j • e j) = 0 := by
  classical
  set u := ∑ j, x j • e j
  let L : ℝ →L[ℝ] V := (1 : ℝ →L[ℝ] ℝ).smulRight u
  let q : ℝ → ℝ := fun t => P (v + L t)
  have hq : ContDiff ℝ ω q := hP.comp (contDiff_const.add L.contDiff)
  have hder : ∀ i, iteratedDeriv i q 0 = 0 := by
    intro i
    rw [iteratedDeriv_eq_iteratedFDeriv]
    have hPv : ContDiff ℝ i fun y => P (v + y) :=
      ((hP.comp (contDiff_const.add contDiff_id)).of_le le_top)
    rw [show q = (fun y => P (v + y)) ∘ L from rfl, L.iteratedFDeriv_comp_right hPv 0 le_rfl,
      ContinuousMultilinearMap.compContinuousLinearMap_apply, iteratedFDeriv_comp_add_left]
    simp only [L, map_zero, add_zero, ContinuousLinearMap.smulRight_apply,
      one_apply_eq_self, one_smul]
    rw [show (fun _ : Fin i => u) = fun _ => ∑ j, x j • e j from rfl,
      ContinuousMultilinearMap.map_sum]
    refine Finset.sum_eq_zero fun w _ => ?_
    rw [ContinuousMultilinearMap.map_smul_univ]
    simp [show (fun k => e (w k)) = e ∘ w from rfl, h i w]
  have hana : AnalyticOnNhd ℝ q Set.univ := fun t _ => hq.contDiffAt.analyticAt
  have hord : analyticOrderAt q 0 = ⊤ := ENat.eq_top_iff_forall_ge.2 fun n =>
    (natCast_le_analyticOrderAt_iff_iteratedDeriv_eq_zero (hana 0 trivial)).2 fun i _ => hder i
  have h0 : q =ᶠ[nhds 0] 0 := analyticOrderAt_eq_top.1 hord
  have := hana.eqOn_zero_of_preconnected_of_eventuallyEq_zero isPreconnected_univ
    (Set.mem_univ 0) h0 (Set.mem_univ 1)
  simpa [q, L] using this

/-- The restriction to the coefficients seen one step earlier. -/
def jetRestrict (r : ℕ) : JetSpace (r + 1) →L[ℝ] JetSpace r :=
  ContinuousLinearMap.pi fun q => ContinuousLinearMap.proj (JetIndex.mk q.1.1 q.1.2
    (q.2.trans (Nat.succ_le_succ (jetOrder_mono (Nat.le_succ r)))))

/-- The extension by zero to the coefficients seen one step later. -/
def jetExtend (r : ℕ) : JetSpace r →L[ℝ] JetSpace (r + 1) :=
  ContinuousLinearMap.pi fun q =>
    if h : (q.1.1 : ℕ) + q.1.2 ≤ jetOrder r + 1 then
      ContinuousLinearMap.proj (JetIndex.mk q.1.1 q.1.2 h)
    else 0

/-- Extending and restricting again changes nothing. -/
theorem jetRestrict_jetExtend (r : ℕ) (u : JetSpace r) :
    jetRestrict r (jetExtend r u) = u := by
  funext q
  have h : (q.1.1 : ℕ) + q.1.2 ≤ jetOrder r + 1 := q.2
  simp [jetRestrict, jetExtend, JetIndex.mk, h]

/-- Restriction keeps the coefficients that remain. -/
theorem jetCoeff_jetRestrict (r : ℕ) (v : JetSpace (r + 1)) {i j : ℕ}
    (h : i + j ≤ jetOrder r + 1) : jetCoeff (jetRestrict r v) (i, j) = jetCoeff v (i, j) := by
  have h' : i + j ≤ jetOrder (r + 1) + 1 :=
    h.trans (Nat.succ_le_succ (jetOrder_mono (Nat.le_succ r)))
  simp [jetCoeff, jetRestrict, h, h', JetIndex.mk]

/-- The coefficients new at a step. -/
abbrev NewIndex (r : ℕ) : Type :=
  {q : JetIndex (jetOrder (r + 1) + 1) // jetOrder r + 1 < (q.1.1 : ℕ) + q.1.2}

/-- The unit vector of a new coefficient. -/
def newVector {r : ℕ} (j : NewIndex r) : JetSpace (r + 1) :=
  Pi.single (j : JetIndex (jetOrder (r + 1) + 1)) 1

/-- New coefficients are forgotten by restriction. -/
theorem jetRestrict_newVector {r : ℕ} (j : NewIndex r) : jetRestrict r (newVector j) = 0 := by
  funext q
  have h : (q.1.1 : ℕ) + q.1.2 ≤ jetOrder r + 1 := q.2
  obtain ⟨⟨⟨⟨a, ha⟩, ⟨b, hb⟩⟩, hab⟩, hj⟩ := j
  simp only [jetRestrict, newVector, ContinuousLinearMap.pi_apply, ContinuousLinearMap.proj_apply,
    Pi.zero_apply]
  refine Pi.single_eq_of_ne (fun he => ?_) _
  simp only [JetIndex.mk, Subtype.mk.injEq, Prod.mk.injEq, Fin.mk.injEq] at he hj
  omega

/-- The jets agreeing with a given one in the old coefficients differ from it by new vectors. -/
theorem exists_eq_add_sum_newVector {r : ℕ} {v v' : JetSpace (r + 1)}
    (h : ∀ q, (q.1.1 : ℕ) + q.1.2 ≤ jetOrder r + 1 → v' q = v q) :
    ∃ x : NewIndex r → ℝ, v' = v + ∑ j, x j • newVector j := by
  classical
  refine ⟨fun j => v' j - v j, funext fun q => ?_⟩
  simp only [Pi.add_apply, Finset.sum_apply, Pi.smul_apply, newVector, smul_eq_mul]
  by_cases hq : (q.1.1 : ℕ) + q.1.2 ≤ jetOrder r + 1
  · rw [Finset.sum_eq_zero fun j _ => ?_, h q hq, add_zero]
    rw [Pi.single_eq_of_ne (fun e => ?_), mul_zero]
    subst e
    exact (not_le.2 j.2) hq
  · rw [Finset.sum_eq_single (⟨q, not_le.1 hq⟩ : NewIndex r) (fun j _ hj => ?_) (by simp)]
    · simp
    · rw [Pi.single_eq_of_ne (fun e => hj (Subtype.ext e.symm)), mul_zero]

/-- A flat jet has a vanishing equation with a nonzero derivative in some new coefficient. -/
theorem exists_word_of_isFlatJet {r : ℕ} {v : JetSpace (r + 1)}
    (hv : ¬ IsFiniteJet (jetOrder (r + 1)) (jetCoeff v)) :
    ∃ (s : Fin (finiteRank (jetOrder (r + 1))) → Bool × JetIndex (jetOrder (r + 1)))
      (n : ℕ) (w : Fin n → NewIndex r) (j : NewIndex r),
      iteratedFDeriv ℝ n (fun x => jetMinor (jetOrder (r + 1)) (jetCoeff x) s) v
          (newVector ∘ w) = 0 ∧
        iteratedFDeriv ℝ (n + 1) (fun x => jetMinor (jetOrder (r + 1)) (jetCoeff x) s) v
          (newVector ∘ Fin.cons j w) ≠ 0 := by
  by_contra! hcon
  obtain ⟨c', hc', hfin⟩ := exists_isFiniteJet_extension (jetOrder r) (jetCoeff v)
  let v' : JetSpace (r + 1) := fun q => c' (q.1.1, q.1.2)
  have hfin' : IsFiniteJet (jetOrder (r + 1)) (jetCoeff v') := by
    refine (isFiniteJet_congr fun i j h => ?_).2 hfin
    simp [jetCoeff, v', JetIndex.mk, h]
  obtain ⟨s, hs⟩ := (isFiniteJet_iff_exists_det_ne_zero _ _).1 hfin'
  obtain ⟨x, hx⟩ := exists_eq_add_sum_newVector (v := v) (v' := v') fun q hq => by
    simp only [v', hc' _ _ hq]
    rw [jetCoeff, dif_pos (show (q.1.1 : ℕ) + q.1.2 ≤ jetOrder (r + 1) + 1 from q.2)]
    rfl
  have hall : ∀ n (w : Fin n → NewIndex r),
      iteratedFDeriv ℝ n (fun x => jetMinor (jetOrder (r + 1)) (jetCoeff x) s) v
        (newVector ∘ w) = 0 := by
    intro n
    induction n with
    | zero =>
      intro w
      rw [iteratedFDeriv_zero_apply]
      by_contra h
      exact hv ((isFiniteJet_iff_exists_det_ne_zero _ _).2 ⟨s, h⟩)
    | succ n ih =>
      intro w
      rw [← Fin.cons_self_tail w]
      exact hcon s n (Fin.tail w) (w 0) (ih _)
  exact hs (hx ▸ eq_zero_of_iteratedFDeriv_words (contDiff_jetMinor_jetCoeff s) hall x)

/-- **Flat jets have high codimension.** The jets flat up to the step `r` lie in countably many
sets where `r` functions with independent derivatives vanish. -/
theorem exists_countable_equations_flatJet (r : ℕ) :
    ∃ (ι : Type) (_ : Countable ι) (F : ι → JetSpace r → Fin r → ℝ),
      (∀ i, ContDiff ℝ ∞ (F i)) ∧
      ∀ v, IsFlatJet r (jetCoeff v) → ∃ i, F i v = 0 ∧ Function.Surjective (fderiv ℝ (F i) v) := by
  induction r with
  | zero =>
    exact ⟨Unit, inferInstance, fun _ _ => 0, fun _ => contDiff_const,
      fun v _ => ⟨(), rfl, fun w => ⟨0, Subsingleton.elim _ _⟩⟩⟩
  | succ r ih =>
    obtain ⟨ι, _, F, hF, hcover⟩ := ih
    let σ := Fin (finiteRank (jetOrder (r + 1))) → Bool × JetIndex (jetOrder (r + 1))
    let G : σ × (Σ n, Fin n → NewIndex r) → JetSpace (r + 1) → ℝ := fun a v =>
      iteratedFDeriv ℝ a.2.1 (fun x => jetMinor (jetOrder (r + 1)) (jetCoeff x) a.1) v
        (newVector ∘ a.2.2)
    have hG : ∀ a, ContDiff ℝ ∞ (G a) := fun a =>
      (ContinuousMultilinearMap.apply ℝ _ ℝ (newVector ∘ a.2.2)).contDiff.comp
        ((contDiff_jetMinor_jetCoeff (n := ω) a.1).iteratedFDeriv_right le_top)
    let F' : ι × σ × (Σ n, Fin n → NewIndex r) → JetSpace (r + 1) → Fin (r + 1) → ℝ :=
      fun a v => Fin.snoc (F a.1 (jetRestrict r v)) (G a.2 v)
    refine ⟨ι × σ × (Σ n, Fin n → NewIndex r), inferInstance, F', fun a => ?_, fun v hv => ?_⟩
    · refine contDiff_pi.2 fun i => ?_
      refine Fin.lastCases ?_ (fun i => ?_) i
      · simpa [F'] using hG a.2
      · simpa [F'] using contDiff_pi.1 ((hF a.1).comp (jetRestrict r).contDiff) i
    obtain ⟨i, hi0, hisurj⟩ := hcover (jetRestrict r v) fun s hs hfin => hv s (hs.trans r.le_succ)
      ((isFiniteJet_congr fun a b hab => jetCoeff_jetRestrict r v
        (hab.trans (Nat.succ_le_succ (jetOrder_mono hs)))).1 hfin)
    obtain ⟨s, n, w, j, hw0, hwj⟩ := exists_word_of_isFlatJet (hv (r + 1) le_rfl)
    refine ⟨(i, s, ⟨n, w⟩), ?_, fun y => ?_⟩
    · funext k
      refine Fin.lastCases ?_ (fun k => ?_) k
      · simpa [F'] using hw0
      · simp [F', hi0]
    let A : JetSpace (r + 1) →L[ℝ] Fin r → ℝ := (fderiv ℝ (F i) (jetRestrict r v)).comp
      (jetRestrict r)
    let B : JetSpace (r + 1) →L[ℝ] ℝ := fderiv ℝ (G (s, ⟨n, w⟩)) v
    have hd : HasFDerivAt (F' (i, s, ⟨n, w⟩)) (ContinuousLinearMap.pi fun k =>
        Fin.lastCases B (fun k => (ContinuousLinearMap.proj k).comp A) k) v := by
      refine hasFDerivAt_pi.2 fun k => ?_
      refine Fin.lastCases ?_ (fun k => ?_) k
      · simpa [F', B] using ((hG (s, ⟨n, w⟩)).differentiable (by simp) v).hasFDerivAt
      · simpa [F', A, ContinuousLinearMap.comp_assoc] using hasFDerivAt_pi'.1
          (((hF i).differentiable (by simp) _).hasFDerivAt.comp v (jetRestrict r).hasFDerivAt) k
    rw [hd.fderiv]
    have hBj : B (newVector j) ≠ 0 := by
      have hm : DifferentiableAt ℝ (iteratedFDeriv ℝ n
          fun x => jetMinor (jetOrder (r + 1)) (jetCoeff x) s) v :=
        ((contDiff_jetMinor_jetCoeff (n := ω) s).iteratedFDeriv_right
          (m := 1) le_top).differentiable one_ne_zero v
      have := fderiv_continuousMultilinear_apply_const_apply hm (newVector ∘ w) (newVector j)
      rw [iteratedFDeriv_succ_apply_left] at hwj
      rw [Fin.comp_cons] at hwj
      simpa [B, G, this] using hwj
    obtain ⟨u, hu⟩ := hisurj (fun k => y k.castSucc)
    let u' := jetExtend r u
    refine ⟨u' + ((y (Fin.last r) - B u') / B (newVector j)) • newVector j, funext fun k => ?_⟩
    refine Fin.lastCases ?_ (fun k => ?_) k
    · simp [hBj]
    · simp [A, u', jetRestrict_jetExtend, jetRestrict_newVector, hu]

end CobordismLow
