import Canon.BorderedFloer.DecoratedCurve
import Canon.BorderedFloer.TypeD.Sanity
import Canon.Lemmas.Analysis.AbsPow
import Canon.Lemmas.BorderedFloer.CurveClassification.Smoothing
import Canon.Lemmas.BorderedFloer.CurvePosition.RegularClass
import Canon.Lemmas.BorderedFloer.CurvePosition.TotalTurning
import Canon.Lemmas.BorderedFloer.CurveUniqueness.EquivalenceClass
import Canon.Lemmas.BorderedFloer.CurveUniqueness.Merge
import Canon.Lemmas.BorderedFloer.DoubleTranslate
import Canon.Lemmas.BorderedFloer.PuncturedTorus.WordCurve
import Canon.Lemmas.FloerLinks.ImmersedCurve.UniquenessReading
import Canon.Lemmas.StatementNotions.BorderedFloer.Generators
import Mathlib.Data.Fintype.Pi
import Mathlib.Topology.Separation.Lemmas
import Mathlib.Analysis.Calculus.Deriv.Abs
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.Complex.CoveringMap
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Topology.Homotopy.Lifting
import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected

/-!
# Tests for decorated curves
-/

namespace BorderedFloer.DecoratedCurveTest

noncomputable section

open BorderedFloer TorusAlgebra CurveClassification

/-- The displacement over a period is the same for homotopic curves. -/
theorem displacement_eq {γ γ' : ℝ → ℝ × ℝ} (h : IsFreelyHomotopic γ γ') :
    γ 1 - γ 0 = γ' 1 - γ' 0 := by
  obtain ⟨F, p, hF, hc, h0, h1⟩ := h
  let f : ℝ → ℝ × ℝ := fun u => F u 1 - F u 0
  have hcont : Continuous f :=
    (hF.comp (continuous_id.prodMk continuous_const)).sub
      (hF.comp (continuous_id.prodMk continuous_const))
  have hval : Set.MapsTo f (Set.Icc 0 1) (Set.range latticePoint) := fun u hu => by
    obtain ⟨q, hq⟩ := (hc u hu).1
    exact ⟨q, by have h' := hq 0; rw [zero_add] at h'; simp [f, h']⟩
  have hd : (Set.range latticePoint).Countable := Set.countable_range _
  have hsub : IsPreconnected (f '' Set.Icc (0 : ℝ) 1) :=
    isPreconnected_Icc.image f hcont.continuousOn
  have hss : (f '' Set.Icc (0 : ℝ) 1).Subsingleton := by
    intro x hx y hy
    by_contra hne
    have : (f '' Set.Icc (0 : ℝ) 1).Countable := hd.mono hval.image_subset
    exact hne (this.isTotallyDisconnected _ subset_rfl hsub hx hy)
  have := hss (Set.mem_image_of_mem f (Set.left_mem_Icc.2 zero_le_one))
    (Set.mem_image_of_mem f (Set.right_mem_Icc.2 zero_le_one))
  simpa [f, h0, h1] using this

/-- The straight curve through the centre of the square with the displacement `p`. -/
def straight (p : ℤ × ℤ) (t : ℝ) : ℝ × ℝ :=
  (1 / 2, 1 / 2) + t • latticePoint p

/-- The horizontal curve and the vertical curve are immersed closed curves. -/
theorem straight_isImmersed (p : ℤ × ℤ) (hp : p = (1, 0) ∨ p = (0, 1)) :
    IsImmersedCurve (straight p) := by
  have hd : ∀ t, HasDerivAt (straight p) (latticePoint p) t := fun t => by
    have h : HasDerivAt (fun x : ℝ => ((1 / 2, 1 / 2) : ℝ × ℝ) + x • latticePoint p)
        ((1 : ℝ) • latticePoint p) t :=
      ((hasDerivAt_id t).smul_const (latticePoint p)).const_add _
    rw [one_smul] at h
    exact h
  refine ⟨⟨by unfold straight; fun_prop, ⟨p, fun t => by simp [straight, add_smul]; abel⟩,
    fun t q h => ?_⟩, ?_, fun t => ?_⟩
  · have hh : ∀ n : ℤ, (1 / 2 : ℝ) ≠ n := fun n hn => by
      have : (2 * n : ℤ) = 1 := by exact_mod_cast (by linarith : (2 : ℝ) * n = 1)
      omega
    rcases hp with rfl | rfl <;> simp [straight, latticePoint, Prod.ext_iff] at h
    · exact hh _ (by simpa using h.2)
    · exact hh _ (by simpa using h.1)
  · exact contDiff_const.add (contDiff_id.smul contDiff_const)
  · rw [(hd t).deriv]
    rcases hp with rfl | rfl <;> simp [latticePoint]

/-- The horizontal curve has constant velocity. -/
theorem deriv_straight (t : ℝ) : deriv (straight (1, 0)) t = (1, 0) := by
  have h : HasDerivAt (straight (1, 0)) ((1 : ℝ) • latticePoint (1, 0)) t :=
    ((hasDerivAt_id t).smul_const (latticePoint (1, 0))).const_add _
  simpa [latticePoint] using h.deriv

theorem straight_not_nullHomotopic (p : ℤ × ℤ) (hp : p = (1, 0) ∨ p = (0, 1)) (c : ℝ × ℝ) :
    ¬ IsFreelyHomotopic (straight p) fun _ => c := fun h => by
  have h' := displacement_eq h
  rcases hp with rfl | rfl <;> simp [straight, latticePoint] at h'

/-- A closed curve with displacement `(1, 0)` or `(0, 1)` is no proper multiple. -/
theorem isPrimitive_of_displacement {γ : ℝ → ℝ × ℝ} (p : ℤ × ℤ) (hp : p = (1, 0) ∨ p = (0, 1))
    (hγ : γ 1 - γ 0 = latticePoint p) (δ : ℝ → ℝ × ℝ) (n : ℕ) (hn : 2 ≤ n)
    (hδ : IsClosedCurve δ) : ¬ IsFreelyHomotopic γ fun t => δ (n * t) := fun h => by
  have h' := displacement_eq h
  rw [hγ] at h'
  obtain ⟨q, hq⟩ := hδ.2.1
  have hiter : ∀ j : ℕ, δ (j : ℝ) = δ 0 + (j : ℝ) • latticePoint q := by
    intro j
    induction j with
    | zero => simp
    | succ j ih => push_cast; rw [hq, ih, add_smul, one_smul, add_assoc]
  simp [hiter n] at h'
  have hq' : ∀ z : ℤ, (n : ℝ) * z ≠ 1 := fun z hz => by
    have h1 : (n : ℤ) * z = 1 := by exact_mod_cast hz
    have := Int.eq_one_of_mul_eq_one_right (by omega) h1
    omega
  rcases hp with rfl | rfl <;> simp [latticePoint, Prod.ext_iff] at h'
  · exact hq' q.1 h'.1.symm
  · exact hq' q.2 h'.2.symm

/-- The horizontal and vertical curves meet themselves nowhere. -/
theorem straight_selfIntersections (p : ℤ × ℤ) (hp : p = (1, 0) ∨ p = (0, 1)) :
    selfIntersections (straight p) = ∅ := by
  rw [Set.eq_empty_iff_forall_notMem]
  rintro ⟨s, t⟩ ⟨hs, hst, ht, q, h⟩
  dsimp only at hs hst ht h
  have key : ∀ n : ℤ, s = t + n → False := fun n hn => by
    have h1 : (-1 : ℝ) < n := by linarith
    have h2 : (n : ℝ) < 0 := by linarith
    have h1' : -1 < n := by exact_mod_cast h1
    have h2' : n < 0 := by exact_mod_cast h2
    omega
  rcases hp with rfl | rfl <;> simp [straight, latticePoint, Prod.ext_iff] at h
  · exact key q.1 (by linarith [h.1])
  · exact key q.2 (by linarith [h.2])

/-- A decorated straight curve. -/
def straightCurve (p : ℤ × ℤ) (hp : p = (1, 0) ∨ p = (0, 1)) (n : ℕ) (hn : 0 < n)
    (Φ : GL (Fin n) (ZMod 2)) : DecoratedCurve where
  curve := straight p
  rank := n
  monodromy := Φ
  rank_pos := hn
  isImmersed := straight_isImmersed p hp

/-- A straight curve is essential and pulled tight. -/
theorem straightCurve_isPulledTight (p : ℤ × ℤ) (hp : p = (1, 0) ∨ p = (0, 1)) (n : ℕ) (hn : 0 < n)
    (Φ : GL (Fin n) (ZMod 2)) : (straightCurve p hp n hn Φ).IsPulledTight :=
  ⟨straight_not_nullHomotopic p hp,
    fun _ _ _ => by simp [straightCurve, straight_selfIntersections p hp]⟩

/-- A straight curve is not periodic. -/
theorem straightCurve_not_isPeriodic (p : ℤ × ℤ) (hp : p = (1, 0) ∨ p = (0, 1)) (n : ℕ) (hn : 0 < n)
    (Φ : GL (Fin n) (ZMod 2)) : ¬ (straightCurve p hp n hn Φ).IsPeriodic :=
  fun ⟨δ, m, hm, hδ, F, q, hF, _, hc, h0, h1⟩ =>
    isPrimitive_of_displacement p hp (by simp [straightCurve, straight]) δ m hm hδ.1
      ⟨F, q, hF, fun u hu => (hc u hu).1.2, h0, h1⟩

/-- The curve of the solid torus: horizontal, with trivial local system. -/
def horizontal : DecoratedCurve := straightCurve (1, 0) (Or.inl rfl) 1 one_pos 1

/-- The vertical curve with trivial local system. -/
def vertical : DecoratedCurve := straightCurve (0, 1) (Or.inr rfl) 1 one_pos 1

/-- A constant curve is not immersed, so it carries no decoration. -/
theorem constant_not_decorated (c : DecoratedCurve) : c.curve ≠ fun _ => (1 / 2, 1 / 2) := by
  intro h
  exact c.isImmersed.2.2 0 (by simp [h])

open scoped ContDiff in
/-- Decorated curves are smooth: a wave with finitely many continuous derivatives carries no
decoration, however many they are. -/
theorem wave_not_decorated (k : ℕ) (c : DecoratedCurve) : c.curve ≠ fun t =>
    (1 / 2 + t, 1 / 2 + Real.sin (2 * Real.pi * t) ^ k * |Real.sin (2 * Real.pi * t)| / 8) := by
  intro h
  have h2 : ContDiff ℝ ∞ fun t => ((c.curve t).2 - 1 / 2) * 8 :=
    (c.isImmersed.2.1.snd.sub contDiff_const).mul contDiff_const
  have h3 : ContDiffAt ℝ ∞ (fun x : ℝ => Real.arcsin x / (2 * Real.pi)) 0 :=
    (Real.contDiffAt_arcsin (by norm_num) (by norm_num)).div_const _
  refine Real.not_contDiffAt_pow_mul_abs_pow k 0
    ((h2.contDiffAt.comp (0 : ℝ) h3).congr_of_eventuallyEq ?_)
  filter_upwards [Icc_mem_nhds (show (-1 : ℝ) < 0 by norm_num) one_pos] with x hx
  have e : 2 * Real.pi * (Real.arcsin x / (2 * Real.pi)) = Real.arcsin x :=
    mul_div_cancel₀ _ (by positivity)
  simp [h, e, Real.sin_arcsin hx.1 hx.2]

/-- The curve that runs twice round with one crossing. -/
def doubled (t : ℝ) : ℝ × ℝ :=
  (1 / 2 + 2 * t, 1 / 2 + Real.sin (2 * Real.pi * t) / 8)

/-- Between the doubled curve and the horizontal curve run twice round, all intermediate curves
stay in the punctured torus, and the doubled curve is immersed. -/
theorem doubled_isImmersed :
    IsImmersedCurve doubled ∧ IsFreelyHomotopic doubled fun t => straight (1, 0) (2 * t) := by
  have hc : ∀ u ∈ Set.Icc (0 : ℝ) 1,
      IsClosedCurve fun t => (1 - u) • doubled t + u • straight (1, 0) (2 * t) := fun u hu => by
    refine ⟨by unfold doubled straight; fun_prop, ⟨(2, 0), fun t => ?_⟩, fun t p h => ?_⟩
    · simp [doubled, straight, latticePoint, Prod.ext_iff, mul_add, Real.sin_add_two_pi]
      ring
    · have h2 := congrArg Prod.snd h
      simp [doubled, straight, latticePoint] at h2
      have h3 := Real.sin_le_one (2 * Real.pi * t)
      have h4 := Real.neg_one_le_sin (2 * Real.pi * t)
      have h5 : (0 : ℝ) < p.2 := by nlinarith [hu.1, hu.2]
      have h6 : (p.2 : ℝ) < 1 := by nlinarith [hu.1, hu.2]
      have h5' : 0 < p.2 := by exact_mod_cast h5
      have h6' : p.2 < 1 := by exact_mod_cast h6
      omega
  have hd : ∀ t, HasDerivAt doubled (2, Real.cos (2 * Real.pi * t) * (Real.pi / 4)) t := fun t => by
    have hl : HasDerivAt (fun t : ℝ => 2 * Real.pi * t) (2 * Real.pi) t := by
      simpa using (hasDerivAt_id t).const_mul (2 * Real.pi)
    have h : HasDerivAt doubled (0 + 2 * 1, 0 + Real.cos (2 * Real.pi * t) * (2 * Real.pi) / 8) t :=
      ((hasDerivAt_const t (1 / 2 : ℝ)).add ((hasDerivAt_id t).const_mul 2)).prodMk
        ((hasDerivAt_const t (1 / 2 : ℝ)).add (hl.sin.div_const 8))
    refine h.congr_deriv ?_
    ext <;> ring
  refine ⟨⟨by simpa using hc 0 (by norm_num), by unfold doubled; fun_prop, fun t => ?_⟩,
    fun u t => (1 - u) • doubled t + u • straight (1, 0) (2 * t), 0,
    by unfold doubled straight; fun_prop, fun u hu => (hc u hu).2, funext fun t => by simp,
    fun t => by simp [latticePoint]⟩
  rw [(hd t).deriv]
  simp

/-- The doubled curve with trivial local system. -/
def doubledCurve : DecoratedCurve :=
  ⟨doubled, 1, 1, one_pos, doubled_isImmersed.1⟩

/-- The horizontal curve with a kink. -/
def kinked (t : ℝ) : ℝ × ℝ :=
  (t - Real.sin (2 * Real.pi * t) / 4, 1 / 2 + Real.cos (2 * Real.pi * t) / 8)

/-- The kinked curve is immersed and homotopic to the horizontal one. -/
theorem kinked_isImmersed :
    IsImmersedCurve kinked ∧ IsFreelyHomotopic kinked (straight (1, 0)) := by
  have hsin : ∀ t : ℝ, Real.sin (2 * Real.pi * (t + 1)) = Real.sin (2 * Real.pi * t) := fun t => by
    rw [mul_add, mul_one, Real.sin_add_two_pi]
  have hcos : ∀ t : ℝ, Real.cos (2 * Real.pi * (t + 1)) = Real.cos (2 * Real.pi * t) := fun t => by
    rw [mul_add, mul_one, Real.cos_add_two_pi]
  have hc : ∀ u ∈ Set.Icc (0 : ℝ) 1,
      IsClosedCurve fun t => (1 - u) • kinked t + u • straight (1, 0) t := fun u hu => by
    refine ⟨by unfold kinked straight; fun_prop, ⟨(1, 0), fun t => ?_⟩, fun t p h => ?_⟩
    · simp [kinked, straight, latticePoint, hsin, hcos, Prod.ext_iff]
      ring
    · have h2 := congrArg Prod.snd h
      simp [kinked, straight, latticePoint] at h2
      have h3 := Real.cos_le_one (2 * Real.pi * t)
      have h4 := Real.neg_one_le_cos (2 * Real.pi * t)
      have h5 : (0 : ℝ) < p.2 := by nlinarith [hu.1, hu.2]
      have h6 : (p.2 : ℝ) < 1 := by nlinarith [hu.1, hu.2]
      have h5' : 0 < p.2 := by exact_mod_cast h5
      have h6' : p.2 < 1 := by exact_mod_cast h6
      omega
  have hd : ∀ t, HasDerivAt kinked (1 - Real.cos (2 * Real.pi * t) * (Real.pi / 2),
      -(Real.sin (2 * Real.pi * t) * (Real.pi / 4))) t := fun t => by
    have hl : HasDerivAt (fun t : ℝ => 2 * Real.pi * t) (2 * Real.pi) t := by
      simpa using (hasDerivAt_id t).const_mul (2 * Real.pi)
    have h : HasDerivAt kinked (1 - Real.cos (2 * Real.pi * t) * (2 * Real.pi) / 4,
        0 + -Real.sin (2 * Real.pi * t) * (2 * Real.pi) / 8) t :=
      ((hasDerivAt_id t).sub (hl.sin.div_const 4)).prodMk
        ((hasDerivAt_const t (1 / 2 : ℝ)).add (hl.cos.div_const 8))
    refine h.congr_deriv ?_
    ext <;> ring
  refine ⟨⟨by simpa using hc 0 (by norm_num), by unfold kinked; fun_prop, fun t => ?_⟩,
    fun u t => (1 - u) • kinked t + u • straight (1, 0) t, 0,
    by unfold kinked straight; fun_prop, fun u hu => (hc u hu).2, funext fun t => by simp,
    fun t => by simp [latticePoint]⟩
  rw [(hd t).deriv]
  intro h
  have h1 : 1 - Real.cos (2 * Real.pi * t) * (Real.pi / 2) = 0 := congrArg Prod.fst h
  have h2 : -(Real.sin (2 * Real.pi * t) * (Real.pi / 4)) = 0 := congrArg Prod.snd h
  have hpi := Real.pi_gt_three
  have h3 := Real.sin_sq_add_cos_sq (2 * Real.pi * t)
  rw [(mul_eq_zero_iff_right (by positivity : Real.pi / 4 ≠ 0)).1 (neg_eq_zero.1 h2)] at h3
  rcases mul_self_eq_one_iff.1 (by linarith : Real.cos (2 * Real.pi * t) *
    Real.cos (2 * Real.pi * t) = 1) with e | e <;> rw [e] at h1 <;> linarith

/-- The kinked curve with trivial local system. -/
def kinkedCurve : DecoratedCurve :=
  ⟨kinked, 1, 1, one_pos, kinked_isImmersed.1⟩

/-- The kinked curve meets itself where the horizontal one does not, so it is not pulled tight. -/
theorem kinkedCurve_not_isPulledTight : ¬ kinkedCurve.IsPulledTight := by
  intro h
  have h1 := h.2 _ (straight_isImmersed (1, 0) (Or.inl rfl)) kinked_isImmersed.2
  rw [straight_selfIntersections _ (Or.inl rfl), Set.encard_empty, nonpos_iff_eq_zero,
    Set.encard_eq_zero] at h1
  refine Set.notMem_empty ((1 / 4, 3 / 4) : ℝ × ℝ) (h1 ▸ ⟨by norm_num, by norm_num, by norm_num,
    (-1, 0), ?_⟩)
  have e : 2 * Real.pi * (3 / 4) = -(Real.pi / 2) + 2 * Real.pi := by ring
  have e' : 2 * Real.pi * (1 / 4) = Real.pi / 2 := by ring
  simp only [kinkedCurve]
  rw [kinked, kinked, e, e', Real.sin_add_two_pi, Real.cos_add_two_pi, Real.sin_neg, Real.cos_neg,
    Real.sin_pi_div_two, Real.cos_pi_div_two]
  norm_num [latticePoint, Prod.ext_iff]

/-- A loop through a lattice point is not a curve in the punctured torus. -/
theorem through_puncture_not_isClosedCurve : ¬ IsClosedCurve fun t => (t, 0) := fun h =>
  h.2.2 0 0 (by simp [latticePoint])

/-- Every translate of the puncture is missing from the torus: the horizontal line at height one
is no closed curve. -/
theorem through_translate_not_isClosedCurve : ¬ IsClosedCurve fun t => (t, 1) := fun h =>
  h.2.2 0 (0, 1) (by simp [latticePoint])

/-- The horizontal curve is homotopic to itself and not to the vertical one, in either
orientation. -/
theorem horizontal_vertical :
    IsFreelyHomotopic horizontal.curve horizontal.curve ∧
      ¬ IsFreelyHomotopic horizontal.curve vertical.curve := by
  have hnot : ∀ γ : ℝ → ℝ × ℝ, (γ 1 - γ 0).1 = 0 → ¬ IsFreelyHomotopic horizontal.curve γ := by
    intro γ hγ h
    have h' := congrArg Prod.fst (displacement_eq h)
    simp [horizontal, straightCurve, straight, latticePoint] at h' hγ
    linarith
  refine ⟨⟨fun _ => horizontal.curve, 0, horizontal.isImmersed.1.1.comp continuous_snd,
    fun _ _ => horizontal.isImmersed.1.2, rfl, fun t => by simp [latticePoint]⟩, hnot _ ?_⟩
  simp [vertical, straightCurve, straight, latticePoint]

/-- Law. Free homotopy is an equivalence of closed curves of the punctured torus, and its two
sides are closed curves. -/
theorem isFreelyHomotopic_equivalence {γ γ' γ'' : ℝ → ℝ × ℝ} :
    (IsClosedCurve γ → IsFreelyHomotopic γ γ) ∧
      (IsFreelyHomotopic γ γ' → IsFreelyHomotopic γ' γ) ∧
      (IsFreelyHomotopic γ γ' → IsFreelyHomotopic γ' γ'' → IsFreelyHomotopic γ γ'') ∧
      (IsFreelyHomotopic γ γ' → IsClosedCurve γ ∧ IsClosedCurve γ') :=
  ⟨PuncturedTorus.isFreelyHomotopic_refl, PuncturedTorus.isFreelyHomotopic_symm,
    PuncturedTorus.isFreelyHomotopic_trans, PuncturedTorus.isClosedCurve_of_isFreelyHomotopic⟩

/-- Law. Lifts that differ by a lattice vector, or by a shift of the parameter, give one class of
free homotopy: it is a relation of curves in the punctured torus and not of curves in the plane. -/
theorem isFreelyHomotopic_translate (γ : ℝ → ℝ × ℝ) (h : IsClosedCurve γ) (q : ℤ × ℤ) (s : ℝ) :
    (IsFreelyHomotopic γ fun t => γ t + latticePoint q) ∧
      IsFreelyHomotopic γ fun t => γ (t + s) :=
  ⟨PuncturedTorus.isFreelyHomotopic_add h q, PuncturedTorus.isFreelyHomotopic_comp_add h s⟩

/-- A decorated curve is isomorphic to itself. -/
theorem horizontal_isIsomorphic : horizontal.IsIsomorphic horizontal := by
  refine ⟨LinearEquiv.refl _ _, Or.inl ⟨⟨fun _ => horizontal.curve, 0,
    horizontal.isImmersed.1.1.comp continuous_snd, ?_, fun _ _ => horizontal.isImmersed, rfl,
    fun t => by simp [latticePoint]⟩, fun v => rfl⟩⟩
  simp only [show ∀ t, deriv horizontal.curve t = (1, 0) from deriv_straight]
  exact continuous_const

/-- Two parallel curves are not reduced; a horizontal and a vertical one are. -/
theorem reduced_examples :
    IsReducedCollection (fun _ : Fin 1 => horizontal) ∧
      ¬ IsReducedCollection (fun _ : Fin 2 => horizontal) := by
  refine ⟨⟨fun _ => straightCurve_not_isPeriodic _ _ _ _ _,
    fun a b h => absurd (Subsingleton.elim a b) h⟩, fun h => ?_⟩
  obtain ⟨-, ⟨hr, -⟩ | ⟨hr, -⟩⟩ := horizontal_isIsomorphic
  · exact (h.2 (i := 0) (j := 1) (by decide)).1 hr
  · exact (h.2 (i := 0) (j := 1) (by decide)).2 hr

/-- A shear is a change of parametrisation; the exchange of the axes reverses the orientation. -/
theorem torusChange_examples :
    IsTorusChange (Homeomorph.refl (ℝ × ℝ)) ∧ ¬ IsTorusChange (Homeomorph.prodComm ℝ ℝ) := by
  refine ⟨⟨rfl, 1, 0, 0, 1, by norm_num, fun x i j => by simp⟩, ?_⟩
  rintro ⟨-, a, b, c, d, hdet, h⟩
  have h1 := h 0 1 0
  have h2 := h 0 0 1
  simp [latticePoint, Prod.ext_iff] at h1 h2
  obtain ⟨ha, hc⟩ := h1
  obtain ⟨hb, hd⟩ := h2
  have ha' : a = 0 := by exact_mod_cast ha.symm
  have hb' : b = 1 := by exact_mod_cast hb.symm
  have hc' : c = 1 := by exact_mod_cast hc.symm
  have hd' : d = 0 := by exact_mod_cast hd.symm
  subst ha' hb' hc' hd'
  norm_num at hdet

/-- The shear `(x, y) ↦ (x + y, y)` is a change of parametrisation. -/
theorem shear_isTorusChange :
    ∃ H : ℝ × ℝ ≃ₜ ℝ × ℝ, IsTorusChange H ∧ H (0, 1) = (1, 1) := by
  refine ⟨⟨⟨fun x => (x.1 + x.2, x.2), fun x => (x.1 - x.2, x.2), fun x => by simp,
    fun x => by simp⟩, by fun_prop, by fun_prop⟩, ⟨by simp, 1, 1, 0, 1, by norm_num,
    fun x i j => ?_⟩, by simp⟩
  simp [latticePoint]
  ring

/-- A change of parametrisation need not be linear: `(x, y) ↦ (x, y + sin (2 π x))` commutes with
the translations of the lattice. -/
theorem wave_isTorusChange :
    ∃ H : ℝ × ℝ ≃ₜ ℝ × ℝ, IsTorusChange H ∧ H (1 / 4, 0) = (1 / 4, 1) ∧
      H (1 / 2, 0) = (1 / 2, 0) := by
  refine ⟨⟨⟨fun x => (x.1, x.2 + Real.sin (2 * Real.pi * x.1)),
    fun x => (x.1, x.2 - Real.sin (2 * Real.pi * x.1)), fun x => by simp, fun x => by simp⟩,
    by fun_prop, by fun_prop⟩, ⟨by simp, 1, 0, 0, 1, by norm_num, fun x i j => ?_⟩, ?_, ?_⟩
  · have h : Real.sin (2 * Real.pi * (x.1 + i)) = Real.sin (2 * Real.pi * x.1) := by
      rw [mul_add, mul_comm (2 * Real.pi) (i : ℝ), Real.sin_add_int_mul_two_pi]
    simp [latticePoint, h]
    ring
  · simp [show 2 * Real.pi * 4⁻¹ = Real.pi / 2 by ring]
  · simp [show 2 * Real.pi * 2⁻¹ = Real.pi by ring]

/-- The translation by half a period permutes the translations of the lattice but moves the base
point, so it is no change of parametrisation. -/
theorem half_translation_not_isTorusChange :
    ¬ IsTorusChange (Homeomorph.addRight ((1 / 2, 0) : ℝ × ℝ)) := by
  rintro ⟨h, -⟩
  have h' : ((0 : ℝ × ℝ) + (1 / 2, 0)).1 = (0 : ℝ × ℝ).1 := congrArg Prod.fst h
  norm_num at h'

/-- The translation by a whole period covers the identity of the torus but moves the origin of the
plane: the lift of the identity that counts is the identity. -/
theorem translation_not_isTorusChange :
    ¬ IsTorusChange (Homeomorph.addRight ((1, 0) : ℝ × ℝ)) := by
  rintro ⟨h, -⟩
  have h' : ((0 : ℝ × ℝ) + (1, 0)).1 = (0 : ℝ × ℝ).1 := congrArg Prod.fst h
  norm_num at h'

/-- The elliptic involution `w ↦ -w` is a change of parametrisation. -/
theorem involution_isTorusChange : IsTorusChange (Homeomorph.neg (ℝ × ℝ)) := by
  refine ⟨neg_zero, -1, 0, 0, -1, by norm_num, fun x i j => ?_⟩
  change -(x + latticePoint (i, j)) = -x + latticePoint (-1 * i + 0 * j, 0 * i + -1 * j)
  rw [neg_add]
  simp [latticePoint]

/-- Changes of parametrisation compose. -/
theorem isTorusChange_trans {H K : ℝ × ℝ ≃ₜ ℝ × ℝ} (hH : IsTorusChange H) (hK : IsTorusChange K) :
    IsTorusChange (H.trans K) := by
  obtain ⟨h0, a, b, c, d, hdet, hab⟩ := hH
  obtain ⟨k0, a', b', c', d', hdet', hab'⟩ := hK
  refine ⟨by simp [h0, k0], a' * a + b' * c, a' * b + b' * d, c' * a + d' * c, c' * b + d' * d,
    by linear_combination (a' * d' - b' * c') * hdet + hdet', fun x i j => ?_⟩
  rw [Homeomorph.trans_apply, Homeomorph.trans_apply, hab, hab']
  congr 2
  refine Prod.ext ?_ ?_ <;> ring

/-- The invariant of the solid torus, one generator in `ι₀` with `δ x = ρ₁₂ x`, is the type D
structure of the horizontal curve: an example. -/
theorem solid_isTypeDOfCurves :
    IsTypeDOfCurves TypeDTest.solid (fun _ : Fin 1 => horizontal) (Homeomorph.refl (ℝ × ℝ)) := by
  let G := (c : Fin 1) × (Fin (0 + 1) × Fin horizontal.rank)
  let δ' : Matrix G G TorusAlgebra :=
    Matrix.blockDiagonal' fun _ : Fin 1 => wordArrows ![3] horizontal.monodromy
  have hall : ∀ x : G, x = ⟨0, (0, ⟨0, one_pos⟩)⟩ := by
    rintro ⟨c, a, b⟩
    have ha : a = 0 := Fin.ext (by omega)
    have hb : b = ⟨0, one_pos⟩ := Fin.ext (Nat.lt_one_iff.1 b.isLt)
    rw [Subsingleton.elim c 0, ha, hb]
  have : Unique G := ⟨⟨⟨0, (0, ⟨0, one_pos⟩)⟩⟩, hall⟩
  have hδ : ∀ x y : G, δ' x y = ρ {1, 2} := fun x y => by
    rw [hall x, hall y]
    decide +kernel
  refine ⟨torusChange_examples.1, fun _ => 0, fun _ => ![3],
    ⟨fun _ => 0, δ', fun x y => by rw [hδ]; decide, Matrix.ext fun x y => by
      rw [Matrix.mul_apply, Fintype.sum_unique, hδ, hδ]
      exact (by decide : ρ {1, 2} * ρ {1, 2} = (0 : TorusAlgebra))⟩,
    fun c => ⟨?_, ?_⟩, fun x => ?_, rfl, ?_⟩
  · intro i
    rw [Subsingleton.elim (α := Fin 1) (i + 1) i]
    show (![3] : Fin 1 → ZMod 4) i ≠ ![3] i + 2
    rw [Matrix.cons_val_fin_one]
    decide
  · refine ⟨fun _ => horizontal.curve, 0, horizontal.isImmersed.1.1.comp continuous_snd,
      fun _ _ => horizontal.isImmersed.1.2, rfl, fun t => ?_⟩
    simp [horizontal, straightCurve, straight, wordCurve, wordVertex, stepVector, latticePoint,
      Prod.ext_iff, show (3 : ZMod 4) ≠ 0 by decide, show (3 : ZMod 4) ≠ 1 by decide,
      show (3 : ZMod 4) ≠ 2 by decide]
    linarith [Int.floor_add_fract t]
  · rw [hall x]
    show (0 : ZMod 2) = ((![3] : Fin 1 → ZMod 4) 0).val + 1
    decide
  · have e1 : ι 0 * ι 0 = (ι 0 : TorusAlgebra) := by decide
    have e2 : ι 0 * ρ {1, 2} + ρ {1, 2} * ι 0 = (0 : TorusAlgebra) := by decide
    have e3 : ρ {1, 2} * ι 0 + ι 0 * ρ {1, 2} = (0 : TorusAlgebra) := by decide
    have hs : ∀ i j, TypeDTest.solid.δ i j = ρ {1, 2} := fun i j => by
      fin_cases i; fin_cases j; rfl
    refine ⟨Matrix.of fun _ _ => ι 0, Matrix.of fun _ _ => ι 0, 0, 0, fun x y => ?_, fun x y => ?_,
      fun x y => ?_, fun x y => ?_, ?_, ?_, ?_, ?_⟩
    · simp [TypeDTest.solid, e1]
    · simp [TypeDTest.solid, e1]
    · simp
    · simp
    all_goals refine Matrix.ext fun x y => ?_
    · rw [Matrix.add_apply, Matrix.mul_apply, Matrix.mul_apply, Fintype.sum_unique,
        Fintype.sum_unique, hs]
      show ρ {1, 2} * ι 0 + ι 0 * δ' _ _ = 0
      rw [hδ]
      exact e3
    · rw [Matrix.add_apply, Matrix.mul_apply, Matrix.mul_apply, Fintype.sum_unique,
        Fintype.sum_unique, hs]
      show δ' _ _ * ι 0 + ι 0 * ρ {1, 2} = 0
      rw [hδ]
      exact e3
    · rw [Matrix.mul_apply, Fintype.sum_unique, Subsingleton.elim y x]
      simp [TypeD.idMatrix, TypeDTest.solid, e1]
    · rw [Matrix.mul_apply, Fintype.sum_unique, Subsingleton.elim y x]
      simp [TypeD.idMatrix, e1]

/-- Property: which curves a type D structure comes from depends on its homotopy type alone. -/
theorem isTypeDOfCurves_of_isHomotopyEquivalent {G G' : Type} [Fintype G] [DecidableEq G]
    [Fintype G'] [DecidableEq G'] {N : TypeD G} {N' : TypeD G'} (h : N.IsHomotopyEquivalent N')
    {r : ℕ} {C : Fin r → DecoratedCurve} {H : ℝ × ℝ ≃ₜ ℝ × ℝ} (h' : IsTypeDOfCurves N' C H) :
    IsTypeDOfCurves N C H := by
  obtain ⟨hH, k, w, M, hw, hi, hδ, hM⟩ := h'
  exact ⟨hH, k, w, M, hw, hi, hδ, TypeDTest.isHomotopyEquivalent_trans h hM⟩

/-- Example: after a finger move the solid torus has three generators and an arrow with coefficient
one, which no curve has in minimal position; its curve is still the horizontal one. -/
theorem finger_isTypeDOfCurves :
    IsTypeDOfCurves TypeDTest.finger (fun _ : Fin 1 => horizontal) (Homeomorph.refl (ℝ × ℝ)) :=
  isTypeDOfCurves_of_isHomotopyEquivalent TypeDTest.finger_isHomotopyEquivalent
    solid_isTypeDOfCurves

/-- The solid torus is not the type D structure of the empty collection. -/
theorem solid_not_isTypeDOfCurves_empty :
    ¬ IsTypeDOfCurves TypeDTest.solid (fun c : Fin 0 => c.elim0) (Homeomorph.refl (ℝ × ℝ)) := by
  rintro ⟨-, k, w, N', -, -, -, f, g, h, l, hf, hg, hh, -, hdf, -, hfg, -⟩
  have hm : ∀ A B : Matrix (Fin 1) (Fin 1) TorusAlgebra, (A * B) 0 0 = A 0 0 * B 0 0 := by
    intro A B; simp [Matrix.mul_apply]
  have hs : TypeDTest.solid.δ 0 0 = ρ {1, 2} := rfl
  have h1 := congrFun (congrFun hfg 0) 0
  simp only [Matrix.add_apply, hm, hs] at h1
  have he := congrArg TorusAlgebra.e₀ h1
  simp [Matrix.mul_apply, TypeDTest.solid, TypeD.idMatrix, TorusAlgebra.mul_def,
    TorusAlgebra.add_def, TorusAlgebra.zero_def, TorusAlgebra.ι, TorusAlgebra.ρ] at he

/-- In the reference parametrisation the structure is read from the curves themselves: they are
homotopic to the curves of reduced words, whose crossings with `α` and `β` are the generators. -/
theorem isTypeDOfCurves_refl {G : Type*} [Fintype G] [DecidableEq G] (N : TypeD G) {r : ℕ}
    (C : Fin r → DecoratedCurve) (h : IsTypeDOfCurves N C (Homeomorph.refl (ℝ × ℝ))) :
    ∃ (k : Fin r → ℕ) (w : ∀ c, Fin (k c + 1) → ZMod 4),
      ∀ c, IsReducedWord (w c) ∧ IsFreelyHomotopic (C c).curve (wordCurve (w c)) := by
  obtain ⟨-, k, w, -, hw, -, -, -⟩ := h
  exact ⟨k, w, hw⟩

/-- The exchange of the axes is no parametrisation of the same orientation, so it gives no type D
structure, not even to the empty collection. -/
theorem not_isTypeDOfCurves_prodComm {G : Type*} [Fintype G] [DecidableEq G] (N : TypeD G) {r : ℕ}
    (C : Fin r → DecoratedCurve) :
    ¬ IsTypeDOfCurves N C (Homeomorph.prodComm ℝ ℝ) := fun h =>
  torusChange_examples.2 h.1

/-- The shear `(x, y) ↦ (x, y + x)`. -/
def upShear : ℝ × ℝ ≃ₜ ℝ × ℝ :=
  ⟨⟨fun x => (x.1, x.2 + x.1), fun x => (x.1, x.2 - x.1), fun x => by simp, fun x => by simp⟩,
    by fun_prop, by fun_prop⟩

/-- The shear is a change of parametrisation. -/
theorem upShear_isTorusChange : IsTorusChange upShear := by
  refine ⟨by simp [upShear], 1, 0, 1, 1, by norm_num, fun x i j => ?_⟩
  simp [upShear, latticePoint]
  ring

/-- The diagonal line `(t, t + 1/2)` is an immersed closed curve. -/
theorem diagonalLine_isImmersed : IsImmersedCurve fun t : ℝ => (t, t + 1 / 2) := by
  have hd : ∀ t, HasDerivAt (fun t : ℝ => ((t, t + 1 / 2) : ℝ × ℝ)) (1, 1) t := fun t =>
    (hasDerivAt_id t).prodMk ((hasDerivAt_id t).add_const _)
  refine ⟨⟨by fun_prop, ⟨(1, 1), fun t => by simp [latticePoint]; ring⟩, fun t p h => ?_⟩,
    by fun_prop, fun t => by rw [(hd t).deriv]; simp⟩
  have h1 : t = (p.1 : ℝ) := congrArg Prod.fst h
  have h2 : t + 1 / 2 = (p.2 : ℝ) := congrArg Prod.snd h
  have : (2 * (p.2 - p.1) : ℤ) = 1 := by
    exact_mod_cast (by linarith : (2 : ℝ) * ((p.2 : ℝ) - p.1) = 1)
  omega

/-- The diagonal curve with trivial local system. -/
def diagonal : DecoratedCurve where
  curve t := (t, t + 1 / 2)
  rank := 1
  monodromy := 1
  rank_pos := one_pos
  isImmersed := diagonalLine_isImmersed

/-- In the parametrisation changed by the shear the diagonal curve gives the solid torus. -/
theorem diagonal_isTypeDOfCurves :
    IsTypeDOfCurves TypeDTest.solid (fun _ : Fin 1 => diagonal) upShear := by
  let G := (c : Fin 1) × (Fin (0 + 1) × Fin diagonal.rank)
  let δ' : Matrix G G TorusAlgebra :=
    Matrix.blockDiagonal' fun _ : Fin 1 => wordArrows ![3] diagonal.monodromy
  have hall : ∀ x : G, x = ⟨0, (0, ⟨0, one_pos⟩)⟩ := by
    rintro ⟨c, a, b⟩
    have ha : a = 0 := Fin.ext (by omega)
    have hb : b = ⟨0, one_pos⟩ := Fin.ext (Nat.lt_one_iff.1 b.isLt)
    rw [Subsingleton.elim c 0, ha, hb]
  have : Unique G := ⟨⟨⟨0, (0, ⟨0, one_pos⟩)⟩⟩, hall⟩
  have hδ : ∀ x y : G, δ' x y = ρ {1, 2} := fun x y => by
    rw [hall x, hall y]
    decide +kernel
  refine ⟨upShear_isTorusChange, fun _ => 0, fun _ => ![3],
    ⟨fun _ => 0, δ', fun x y => by rw [hδ]; decide, Matrix.ext fun x y => by
      rw [Matrix.mul_apply, Fintype.sum_unique, hδ, hδ]
      exact (by decide : ρ {1, 2} * ρ {1, 2} = (0 : TorusAlgebra))⟩,
    fun c => ⟨?_, ?_⟩, fun x => ?_, rfl, ?_⟩
  · intro i
    rw [Subsingleton.elim (α := Fin 1) (i + 1) i]
    show (![3] : Fin 1 → ZMod 4) i ≠ ![3] i + 2
    rw [Matrix.cons_val_fin_one]
    decide
  · have hcl : ∀ u : ℝ, IsClosedCurve fun t => (t + u / 2, (1 : ℝ) / 2) := fun u =>
      ⟨by fun_prop, ⟨(1, 0), fun t => by simp [latticePoint]; ring⟩, fun t p h => by
        have h2 : ((1 : ℝ) / 2) = (p.2 : ℝ) := congrArg Prod.snd h
        have : (2 * p.2 : ℤ) = 1 := by exact_mod_cast (by linarith : (2 : ℝ) * p.2 = 1)
        omega⟩
    refine ⟨fun u t => (t + u / 2, 1 / 2), 0, by fun_prop, fun u _ => (hcl u).2,
      funext fun t => by simp [upShear, diagonal], fun t => ?_⟩
    simp [wordCurve, wordVertex, stepVector, latticePoint, Prod.ext_iff,
      show (3 : ZMod 4) ≠ 0 by decide, show (3 : ZMod 4) ≠ 1 by decide,
      show (3 : ZMod 4) ≠ 2 by decide]
    linarith [Int.floor_add_fract t]
  · rw [hall x]
    show (0 : ZMod 2) = ((![3] : Fin 1 → ZMod 4) 0).val + 1
    decide
  · have e1 : ι 0 * ι 0 = (ι 0 : TorusAlgebra) := by decide
    have e3 : ρ {1, 2} * ι 0 + ι 0 * ρ {1, 2} = (0 : TorusAlgebra) := by decide
    have hs : ∀ i j, TypeDTest.solid.δ i j = ρ {1, 2} := fun i j => by
      fin_cases i; fin_cases j; rfl
    refine ⟨Matrix.of fun _ _ => ι 0, Matrix.of fun _ _ => ι 0, 0, 0, fun x y => ?_, fun x y => ?_,
      fun x y => ?_, fun x y => ?_, ?_, ?_, ?_, ?_⟩
    · simp [TypeDTest.solid, e1]
    · simp [TypeDTest.solid, e1]
    · simp
    · simp
    all_goals refine Matrix.ext fun x y => ?_
    · rw [Matrix.add_apply, Matrix.mul_apply, Matrix.mul_apply, Fintype.sum_unique,
        Fintype.sum_unique, hs]
      show ρ {1, 2} * ι 0 + ι 0 * δ' _ _ = 0
      rw [hδ]
      exact e3
    · rw [Matrix.add_apply, Matrix.mul_apply, Matrix.mul_apply, Fintype.sum_unique,
        Fintype.sum_unique, hs]
      show δ' _ _ * ι 0 + ι 0 * ρ {1, 2} = 0
      rw [hδ]
      exact e3
    · rw [Matrix.mul_apply, Fintype.sum_unique, Subsingleton.elim y x]
      simp [TypeD.idMatrix, TypeDTest.solid, e1]
    · rw [Matrix.mul_apply, Fintype.sum_unique, Subsingleton.elim y x]
      simp [TypeD.idMatrix, e1]

/-- The same for every curve, homeomorphism and structure with these values: a curve along the
diagonal, with a local system of rank one, gives in the parametrisation changed by the shear the
structure with one generator in `ι₀` and the differential `ρ₁₂`. -/
theorem sheared_diagonal_isTypeDOfCurves (c : DecoratedCurve) (H : ℝ × ℝ ≃ₜ ℝ × ℝ)
    (N : TypeD (Fin 1)) (hc : c.curve = fun t => (t, t + 1 / 2)) (hr : c.rank = 1)
    (hH : ∀ x, H x = (x.1, x.2 + x.1)) (hi : N.idem 0 = 0) (hδ : N.δ 0 0 = ρ {1, 2}) :
    IsTypeDOfCurves N (fun _ : Fin 1 => c) H := by
  obtain rfl : H = upShear := Homeomorph.ext fun x => hH x
  obtain rfl : N = TypeDTest.solid := by
    obtain ⟨i, δ, p, q⟩ := N
    congr
    · funext x; rw [Subsingleton.elim x 0]; exact hi
    · ext1 x y; rw [Subsingleton.elim x 0, Subsingleton.elim y 0]; exact hδ
  obtain ⟨γ, n, Φ, hn, h1⟩ := c
  dsimp only at hc hr
  subst hr hc
  obtain rfl : Φ = 1 := Units.ext (Matrix.ext fun i j => by
    rw [Subsingleton.elim i 0, Subsingleton.elim j 0]
    have hd := (Matrix.isUnit_iff_isUnit_det (Φ : Matrix (Fin 1) (Fin 1) (ZMod 2))).1 Φ.isUnit
    rw [Matrix.det_fin_one] at hd
    have hz := hd.ne_zero
    revert hz
    generalize (Φ : Matrix (Fin 1) (Fin 1) (ZMod 2)) 0 0 = z
    revert z
    simp
    decide)
  exact diagonal_isTypeDOfCurves

/-- The middles of the right, lower, left and upper side of the unit square. -/
def sideMiddle : Fin 4 → ℚ × ℚ :=
  ![(1, 1 / 2), (1 / 2, 0), (0, 1 / 2), (1 / 2, 1)]

/-- The corners of the unit square, clockwise from the upper right one, into which the puncture is
moved. -/
def squareCorner : ZMod 4 → ℚ × ℚ :=
  ![(1, 1), (1, 0), (0, 0), (0, 1)]

/-- The arrows go from a side of the square to a later one in the order right, bottom, left, top.
Such an arrow has the corners of its label, which the arc cuts off, on its left and the other
corners on its right, among them the upper right one with the puncture. -/
theorem mem_cornerLabels_iff_left (a b : Fin 4) (hab : a < b) (c : ZMod 4) :
    let u := sideMiddle b - sideMiddle a
    let v := squareCorner c - sideMiddle a
    (c ∈ cornerLabels a b ↔ 0 < u.1 * v.2 - u.2 * v.1) ∧
      (c ∉ cornerLabels a b ↔ u.1 * v.2 - u.2 * v.1 < 0) ∧ 0 ∉ cornerLabels a b := by
  revert a b c
  decide +kernel

/-- The Reeb element of an arc between two sides has no idempotent part. -/
theorem e_ρ_cornerLabels {a b : ZMod 4} (h : a.val < b.val) :
    (e₀ (ρ (cornerLabels a.val b.val))) = 0 ∧ e₁ (ρ (cornerLabels a.val b.val)) = 0 := by
  revert a b
  decide +kernel

/-- In a reduced word the sides where an arc enters and leaves a square differ. -/
theorem lt_corner {d d' : ZMod 4} (h : d' ≠ d + 2) (h' : ¬ (d + 3).val < (d' + 1).val) :
    (d' + 1).val < (d + 3).val := by
  revert d d'
  decide +kernel

/-- The point `z` lies on the right of the straight arrow from `p` to `q`. -/
def IsRightOf (z p q : ℝ × ℝ) : Prop :=
  (q.1 - p.1) * (z.2 - p.2) < (q.2 - p.2) * (z.1 - p.1)

/-- Every arrow has the puncture, just inside the upper right corner of the square, on its right: it
runs between the middles of the sides by which the curve enters and leaves the square. -/
theorem wordArrows_puncture {k n : ℕ} {w : Fin (k + 1) → ZMod 4} (hw : IsReducedWord w)
    {Φ : GL (Fin n) (ZMod 2)} {x y : Fin (k + 1) × Fin n} (h : wordArrows w Φ x y ≠ 0) {ε : ℝ}
    (h0 : 0 < ε) (h1 : ε < 1 / 4) :
    ∃ (i : Fin (k + 1)) (p q : ℝ × ℝ), p = (1 / 2, 1 / 2) - (1 / 2 : ℝ) • stepVector (w i) ∧
      q = (1 / 2, 1 / 2) + (1 / 2 : ℝ) • stepVector (w (i + 1)) ∧
      (x.1 = i ∧ y.1 = i + 1 ∧ IsRightOf (1 - ε, 1 - ε) p q ∨
        x.1 = i + 1 ∧ y.1 = i ∧ IsRightOf (1 - ε, 1 - ε) q p) := by
  obtain ⟨i, -, hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  refine ⟨i, _, _, rfl, rfl, ?_⟩
  have hr := hw i
  have hs : stepVector 0 = (0, -1) ∧ stepVector 1 = (-1, 0) ∧ stepVector 2 = (0, 1) ∧
      stepVector 3 = (1, 0) := by
    refine ⟨if_pos rfl, ?_, ?_, ?_⟩ <;> simp [stepVector, show (1 : ZMod 4) ≠ 0 by decide,
      show (2 : ZMod 4) ≠ 0 by decide, show (2 : ZMod 4) ≠ 1 by decide,
      show (3 : ZMod 4) ≠ 0 by decide, show (3 : ZMod 4) ≠ 1 by decide,
      show (3 : ZMod 4) ≠ 2 by decide]
  have h4 : ∀ a : ZMod 4, a = 0 ∨ a = 1 ∨ a = 2 ∨ a = 3 := by decide
  by_cases hab : (w i + 3).val < (w (i + 1) + 1).val
  · rw [if_pos hab] at hi
    have hx := (ite_ne_right_iff.1 hi).1
    refine .inl ⟨hx.1, hx.2.1, ?_⟩
    rcases h4 (w i) with ha | ha | ha | ha <;> rcases h4 (w (i + 1)) with hb | hb | hb | hb <;>
      rw [ha, hb] at hab hr ⊢ <;>
      first
        | exact absurd hab (by decide)
        | exact absurd (by decide) hr
        | (simp only [IsRightOf, hs, Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub,
            Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; linarith)
  · rw [if_neg hab] at hi
    have hx := (ite_ne_right_iff.1 hi).1
    refine .inr ⟨hx.1, hx.2.1, ?_⟩
    rcases h4 (w i) with ha | ha | ha | ha <;> rcases h4 (w (i + 1)) with hb | hb | hb | hb <;>
      rw [ha, hb] at hab hr ⊢ <;>
      first
        | exact absurd (by decide) hab
        | exact absurd (by decide) hr
        | (simp only [IsRightOf, hs, Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub,
            Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; linarith)

/-- A single curve whose type D structure in a parametrisation is that of the solid torus runs
once round the meridian of that parametrisation: with one generator, in `ι₀`, only one horizontal
step is possible. -/
theorem solid_displacement (c : DecoratedCurve) (H : ℝ × ℝ ≃ₜ ℝ × ℝ)
    (h : IsTypeDOfCurves TypeDTest.solid (fun _ : Fin 1 => c) H) :
    H.symm (c.curve 1) - H.symm (c.curve 0) = (1, 0) ∨
      H.symm (c.curve 1) - H.symm (c.curve 0) = (-1, 0) := by
  obtain ⟨-, k, w, N', hw, hidem, hN, f, g, p, l, -, hg, -, -, -, -, -, hgf⟩ := h
  let e : TorusAlgebra →+* ZMod 2 :=
    { toFun := fun a => e₀ a, map_one' := rfl, map_zero' := rfl, map_add' := fun _ _ => rfl,
      map_mul' := fun a b => by simp [TorusAlgebra.mul_def] }
  let e' : TorusAlgebra →+* ZMod 2 :=
    { toFun := fun a => e₁ a, map_one' := rfl, map_zero' := rfl, map_add' := fun _ _ => rfl,
      map_mul' := fun a b => by simp [TorusAlgebra.mul_def] }
  have hδ : ∀ x y, e (N'.δ x y) = 0 ∧ e' (N'.δ x y) = 0 := by
    intro x y
    rw [hN, Matrix.blockDiagonal'_apply]
    split_ifs with hxy
    · simp only [wordArrows, map_sum]
      constructor <;> refine Finset.sum_eq_zero fun i _ => ?_ <;>
        split_ifs with h1 h2 <;>
        first
          | rfl
          | exact (e_ρ_cornerLabels h1).1
          | exact (e_ρ_cornerLabels h1).2
          | exact (e_ρ_cornerLabels (lt_corner ((hw x.1).1 i) h1)).1
          | exact (e_ρ_cornerLabels (lt_corner ((hw x.1).1 i) h1)).2
    · exact ⟨rfl, rfl⟩
  -- every generator lies in `ι₀` and there is only one
  have key : ∀ x y, N'.idem x = 0 ∧ x = y := by
    have hgf' : ∀ x y, e (g x 0) * e (f 0 y) = (if x = y then e (ι (N'.idem x)) else 0) ∧
        e' (g x 0) * e' (f 0 y) = (if x = y then e' (ι (N'.idem x)) else 0) := by
      intro x y
      have := congrFun (congrFun hgf x) y
      simp only [Matrix.add_apply, Matrix.mul_apply, TypeD.idMatrix, Matrix.diagonal_apply,
        Fin.sum_univ_one] at this
      constructor
      · have h := congrArg e this
        simp only [map_add, map_sum, map_mul, (hδ _ _).1, zero_mul, mul_zero,
          Finset.sum_const_zero, add_zero] at h
        rw [h]; split_ifs <;> simp
      · have h := congrArg e' this
        simp only [map_add, map_sum, map_mul, (hδ _ _).2, zero_mul, mul_zero,
          Finset.sum_const_zero, add_zero] at h
        rw [h]; split_ifs <;> simp
    have h1 : ∀ x, e' (g x 0) = 0 := fun x => by
      have := congrArg e' (hg x 0)
      simp only [map_mul] at this
      rw [← this, show e' (ι (TypeDTest.solid.idem 0)) = 0 from rfl, mul_zero]
    have hid : ∀ x, N'.idem x = 0 := fun x => by
      have := (hgf' x x).2
      rw [h1, zero_mul, if_pos rfl] at this
      revert this
      generalize N'.idem x = z
      revert z
      decide
    refine fun x y => ⟨hid x, by_contra fun hne => ?_⟩
    have hx := (hgf' x x).1
    have hy := (hgf' y y).1
    have hxy := (hgf' x y).1
    rw [if_pos rfl, hid] at hx hy
    rw [if_neg hne] at hxy
    revert hx hy hxy
    show e (g x 0) * e (f 0 x) = (1 : ZMod 2) → e (g y 0) * e (f 0 y) = 1 →
      e (g x 0) * e (f 0 y) = 0 → False
    generalize e (g x 0) = a, e (f 0 x) = b, e (g y 0) = c, e (f 0 y) = d
    revert a b c d
    decide
  have hk : k 0 = 0 := by
    by_contra hk0
    have := (key ⟨0, (0, ⟨0, c.rank_pos⟩)⟩ ⟨0, (⟨1, by omega⟩, ⟨0, c.rank_pos⟩)⟩).2
    simp [Fin.ext_iff] at this
  obtain ⟨F, q, hF, hcl, h0, h1⟩ := (hw 0).2
  have hd := displacement_eq ⟨F, q, hF, hcl, h0, h1⟩
  have hw0 := (key ⟨0, (0, ⟨0, c.rank_pos⟩)⟩ ⟨0, (0, ⟨0, c.rank_pos⟩)⟩).1
  rw [hidem] at hw0
  simp only at hd hw0
  revert hw0 hd
  generalize w 0 = v
  revert v
  rw [hk]
  intro v hd hw0
  rw [hd]
  have hv : v 0 = 1 ∨ v 0 = 3 := by
    revert hw0
    generalize v 0 = z
    revert z
    decide
  rcases hv with hv | hv <;>
    simp [wordCurve, wordVertex, stepVector, hv, show (3 : ZMod 4) ≠ 0 by decide,
      show (3 : ZMod 4) ≠ 1 by decide, show (3 : ZMod 4) ≠ 2 by decide,
      show (1 : ZMod 4) ≠ 0 by decide]

/-- A curve that runs twice round `α` meets itself at the parameters a half apart. -/
theorem mem_selfIntersections :
    ((1 / 4, 3 / 4) : ℝ × ℝ) ∈ selfIntersections fun t => (1 / 2, 1 / 2 + 2 * t) := by
  refine ⟨by norm_num, by norm_num, by norm_num, (0, -1), ?_⟩
  norm_num [latticePoint, Prod.ext_iff]

/-- The circle of radius an eighth about the centre of the square. -/
def smallCircle (t : ℝ) : ℝ × ℝ :=
  (1 / 2 + Real.cos (2 * Real.pi * t) / 8, 1 / 2 + Real.sin (2 * Real.pi * t) / 8)

theorem smallCircle_isImmersed : IsImmersedCurve smallCircle := by
  refine ⟨⟨by unfold smallCircle; fun_prop, ⟨0, fun t => ?_⟩, fun t p h => ?_⟩,
    by unfold smallCircle; fun_prop, fun t => ?_⟩
  · simp [smallCircle, latticePoint, mul_add, Real.sin_add_two_pi, Real.cos_add_two_pi]
  · have h2 : 1 / 2 + Real.sin (2 * Real.pi * t) / 8 = (p.2 : ℝ) := congrArg Prod.snd h
    have h3 := Real.sin_le_one (2 * Real.pi * t)
    have h4 := Real.neg_one_le_sin (2 * Real.pi * t)
    have h5 : (0 : ℝ) < p.2 := by linarith
    have h6 : (p.2 : ℝ) < 1 := by linarith
    have h5' : 0 < p.2 := by exact_mod_cast h5
    have h6' : p.2 < 1 := by exact_mod_cast h6
    omega
  · have hl : HasDerivAt (fun t : ℝ => 2 * Real.pi * t) (2 * Real.pi) t := by
      simpa using (hasDerivAt_id t).const_mul (2 * Real.pi)
    have h : HasDerivAt smallCircle (0 + -Real.sin (2 * Real.pi * t) * (2 * Real.pi) / 8,
        0 + Real.cos (2 * Real.pi * t) * (2 * Real.pi) / 8) t :=
      ((hasDerivAt_const t (1 / 2 : ℝ)).add (hl.cos.div_const 8)).prodMk
        ((hasDerivAt_const t (1 / 2 : ℝ)).add (hl.sin.div_const 8))
    rw [h.deriv]
    intro he
    have h3 := Real.sin_sq_add_cos_sq (2 * Real.pi * t)
    simp [Prod.ext_iff, Real.pi_ne_zero] at he
    rw [he.1, he.2] at h3
    norm_num at h3

/-- The small circle with trivial local system. -/
def smallCurve : DecoratedCurve :=
  ⟨smallCircle, 1, 1, one_pos, smallCircle_isImmersed⟩

/-- A null-homotopic curve is freely homotopic to itself run twice round and is not pulled
tight. -/
theorem smallCurve_not_isPulledTight :
    (IsFreelyHomotopic smallCurve.curve fun t => smallCircle (((2 : ℕ) : ℝ) * t)) ∧
      ¬ smallCurve.IsPulledTight := by
  have key : ∀ a : ℝ, a = 1 ∨ a = 0 →
      IsFreelyHomotopic smallCurve.curve fun t => (1 / 2 + a * Real.cos (2 * Real.pi * (2 * t)) / 8,
        1 / 2 + a * Real.sin (2 * Real.pi * (2 * t)) / 8) := by
    intro a ha
    refine ⟨fun u t => (1 / 2 + ((1 - u) * Real.cos (2 * Real.pi * t) +
        u * a * Real.cos (2 * Real.pi * (2 * t))) / 8, 1 / 2 + ((1 - u) * Real.sin (2 * Real.pi * t)
        + u * a * Real.sin (2 * Real.pi * (2 * t))) / 8), 0, by fun_prop,
      fun u hu => ⟨⟨0, fun t => ?_⟩, fun t p h => ?_⟩,
      funext fun t => by simp [smallCurve, smallCircle], fun t => by simp [latticePoint]⟩
    · simp only
      rw [show 2 * Real.pi * (2 * (t + 1)) = 2 * Real.pi * (2 * t) + (2 : ℕ) * (2 * Real.pi) by
        push_cast; ring, Real.cos_add_nat_mul_two_pi, Real.sin_add_nat_mul_two_pi]
      simp [latticePoint, mul_add, Real.sin_add_two_pi, Real.cos_add_two_pi]
    · have h2 : _ = (p.2 : ℝ) := congrArg Prod.snd h
      have h3 := Real.sin_le_one (2 * Real.pi * t)
      have h4 := Real.neg_one_le_sin (2 * Real.pi * t)
      have h3' := Real.sin_le_one (2 * Real.pi * (2 * t))
      have h4' := Real.neg_one_le_sin (2 * Real.pi * (2 * t))
      have h5 : (0 : ℝ) < p.2 := by rcases ha with rfl | rfl <;> nlinarith [hu.1, hu.2]
      have h6 : (p.2 : ℝ) < 1 := by rcases ha with rfl | rfl <;> nlinarith [hu.1, hu.2]
      have h5' : 0 < p.2 := by exact_mod_cast h5
      have h6' : p.2 < 1 := by exact_mod_cast h6
      omega
  refine ⟨?_, fun h => h.1 (1 / 2, 1 / 2) ?_⟩
  · unfold smallCircle
    simpa using key 1 (Or.inl rfl)
  · simpa using key 0 (Or.inr rfl)

/-- There are decorated curves. -/
theorem nonempty_decoratedCurve : Nonempty DecoratedCurve := ⟨horizontal⟩

/-- A constant curve off the lattice is homotopic to itself. -/
theorem constant_isFreelyHomotopic :
    IsFreelyHomotopic (fun _ => (1 / 3, 1 / 3)) fun _ => (1 / 3, 1 / 3) := by
  refine ⟨fun _ _ => (1 / 3, 1 / 3), 0, by fun_prop,
    fun _ _ => ⟨⟨0, fun t => by simp [latticePoint]⟩, fun t p h => ?_⟩, rfl,
    fun t => by simp [latticePoint]⟩
  have h' : ((1 : ℝ) / 3) = (p.1 : ℝ) := congrArg Prod.fst h
  have : (3 * p.1 : ℤ) = 1 := by exact_mod_cast (by linarith : (3 : ℝ) * p.1 = 1)
  omega

/-- A straight immersed curve is regularly homotopic to itself. -/
theorem line_isRegularlyHomotopic :
    IsRegularlyHomotopic (fun t => (1 / 3 + t, 1 / 3)) fun t => (1 / 3 + t, 1 / 3) := by
  have hd : ∀ t : ℝ, HasDerivAt (fun t : ℝ => ((1 / 3 + t, 1 / 3) : ℝ × ℝ)) (1, 0) t := fun t =>
    ((hasDerivAt_id t).const_add _).prodMk (hasDerivAt_const t _)
  refine ⟨fun _ t => (1 / 3 + t, 1 / 3), 0, by fun_prop, ?_,
    fun _ _ => ⟨⟨by fun_prop, ⟨(1, 0), fun t => ?_⟩, fun t p h => ?_⟩, by fun_prop, fun t => ?_⟩,
    rfl, fun t => by simp [latticePoint]⟩
  · simp only [fun x : ℝ × ℝ => (hd x.2).deriv]
    exact continuous_const
  · simp [latticePoint]; ring
  · have h' : ((1 : ℝ) / 3) = (p.2 : ℝ) := congrArg Prod.snd h
    have : (3 * p.2 : ℤ) = 1 := by exact_mod_cast (by linarith : (3 : ℝ) * p.2 = 1)
    omega
  · rw [(hd t).deriv]
    simp

/-- A free homotopy is one through closed curves of the punctured torus. -/
theorem isFreelyHomotopic_iff {γ γ' : ℝ → ℝ × ℝ} :
    IsFreelyHomotopic γ γ' ↔ ∃ (F : ℝ → ℝ → ℝ × ℝ) (p : ℤ × ℤ),
      Continuous (Function.uncurry F) ∧ (∀ u ∈ Set.Icc (0 : ℝ) 1, IsClosedCurve (F u)) ∧
      F 0 = γ ∧ ∀ t, F 1 t = γ' t + latticePoint p := by
  constructor
  · rintro ⟨F, p, hF, hc, h0, h1⟩
    exact ⟨F, p, hF, fun u hu => ⟨hF.comp (continuous_const.prodMk continuous_id), hc u hu⟩, h0, h1⟩
  · rintro ⟨F, p, hF, hc, h0, h1⟩
    exact ⟨F, p, hF, fun u hu => (hc u hu).2, h0, h1⟩

/-- A loop in `ℂ \ {0}` that winds once about `0` does not deform to one that repeats itself
`n ≥ 2` times. -/
theorem winding_ne_of_homotopy_periodic {g : ℝ × ℝ → ℂ} (hg : Continuous g)
    (hne : ∀ u ∈ Set.Icc (0 : ℝ) 1, ∀ t, g (u, t) ≠ 0)
    (hper : ∀ u ∈ Set.Icc (0 : ℝ) 1, g (u, 1) = g (u, 0)) (a : ℂ)
    (h0 : ∀ t : ℝ, g (0, t) = a * Complex.exp (2 * Real.pi * Complex.I * t)) {n : ℕ} (hn : 2 ≤ n) :
    ¬ ∀ t : ℝ, g (1, t + 1 / n) = g (1, t) := by
  intro h1
  let c : ℝ → ℝ := fun x => max 0 (min 1 x)
  have hc : ∀ x, c x ∈ Set.Icc (0 : ℝ) 1 := fun x =>
    ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩
  obtain ⟨L, ⟨-, hL⟩, -⟩ := Complex.isCoveringMap_exp.existsUnique_continuousMap_lifts
    (⟨fun x : ℝ × ℝ => ⟨g (c x.1, x.2), hne _ (hc _) _⟩, Continuous.subtype_mk (by
      show Continuous fun x : ℝ × ℝ => g (c x.1, x.2)
      simp only [c]
      fun_prop) _⟩ : C(ℝ × ℝ, {z : ℂ // z ≠ 0}))
    (0, 0) (Complex.log (g (c 0, 0))) (Subtype.ext (Complex.exp_log (hne _ (hc _) _)))
  have hL' : ∀ x : ℝ × ℝ, Complex.exp (L x) = g (c x.1, x.2) := fun x =>
    congrArg Subtype.val (congrFun hL x)
  have key : ∀ f : ℝ → ℂ, Continuous f → ∀ w : ℂ,
      (∀ x, Complex.exp (f x) = Complex.exp w) → f 0 = f 1 := fun f hf w h => by
    have hc : (f '' Set.univ).Countable :=
      (Set.countable_range fun n : ℤ => w + n * (2 * Real.pi * Complex.I)).mono (by
        rintro z ⟨u, -, rfl⟩
        obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.1 (h u)
        exact ⟨n, hn.symm⟩)
    exact hc.isTotallyDisconnected _ subset_rfl (isPreconnected_univ.image f hf.continuousOn)
      (Set.mem_image_of_mem f trivial) (Set.mem_image_of_mem f trivial)
  have c0 : c 0 = 0 := by simp [c]
  have c1 : c 1 = 1 := by simp [c]
  have ha : a ≠ 0 := fun h => hne 0 (by simp) 0 (by simp [h0, h])
  have e0 := key (fun t => L (0, t) - 2 * Real.pi * Complex.I * t) (by fun_prop) (Complex.log a)
    fun t => by
      rw [Complex.exp_sub, hL', c0, h0, Complex.exp_log ha,
        mul_div_cancel_right₀ _ (Complex.exp_ne_zero _)]
  have hφ : ∀ t : ℝ, Complex.exp (L (1, t + 1 / n) - L (1, t)) = 1 := fun t => by
    rw [Complex.exp_sub, hL', hL', c1, h1, div_self (hne _ (by simp) _)]
  have hφc : ∀ s : ℝ, L (1, 1 / n) - L (1, 0) = L (1, s + 1 / n) - L (1, s) := fun s => by
    simpa using key (fun x => L (1, x * s + 1 / n) - L (1, x * s)) (by fun_prop) 0 fun x => by
      rw [hφ, Complex.exp_zero]
  have hj : ∀ j : ℕ, L (1, j / n) = L (1, 0) + j * (L (1, 1 / n) - L (1, 0)) := fun j => by
    induction j with
    | zero => simp
    | succ j ih =>
      rw [show ((j + 1 : ℕ) : ℝ) / n = (j : ℝ) / n + 1 / n by push_cast; ring]
      push_cast
      linear_combination ih - hφc (j / n)
  obtain ⟨k, hk⟩ := Complex.exp_eq_one_iff.1 (hφ 0)
  rw [zero_add] at hk
  have e1 := hj n
  rw [div_self (by positivity), hk] at e1
  have e := key (fun u => L (u, 1) - L (u, 0)) (by fun_prop) 0 fun u => by
    rw [Complex.exp_zero, Complex.exp_sub, hL', hL', hper _ (hc _), div_self (hne _ (hc _) _)]
  simp only [Complex.ofReal_one, Complex.ofReal_zero, mul_zero, sub_zero, mul_one] at e0 e
  have h2 : ((n : ℂ) * k - 1) * (2 * Real.pi * Complex.I) = 0 := by
    linear_combination -e0 - e1 - e
  simp [Real.pi_ne_zero, sub_eq_zero] at h2
  have h3 : (n : ℤ) * k = 1 := by exact_mod_cast h2
  have := Int.eq_one_of_mul_eq_one_right (by omega) h3
  omega

/-- A loop in `ℂ \ {0}` that winds once about `0` does not deform to one that does not move. -/
theorem winding_ne_of_homotopy {g : ℝ × ℝ → ℂ} (hg : Continuous g)
    (hne : ∀ u ∈ Set.Icc (0 : ℝ) 1, ∀ t, g (u, t) ≠ 0)
    (hper : ∀ u ∈ Set.Icc (0 : ℝ) 1, g (u, 1) = g (u, 0)) (a b : ℂ)
    (h0 : ∀ t : ℝ, g (0, t) = a * Complex.exp (2 * Real.pi * Complex.I * t)) :
    ¬ ∀ t, g (1, t) = b := fun h =>
  winding_ne_of_homotopy_periodic hg hne hper a h0 le_rfl fun t => (h _).trans (h t).symm

/-- A point of the plane as a complex number. -/
def toComplex (z : ℝ × ℝ) : ℂ := ⟨z.1, z.2⟩

theorem continuous_toComplex : Continuous toComplex := by
  show Continuous fun z : ℝ × ℝ => Complex.equivRealProdCLM.symm z
  fun_prop

theorem toComplex_eq_zero {z : ℝ × ℝ} : toComplex z = 0 ↔ z = 0 := by
  simp [toComplex, Complex.ext_iff, Prod.ext_iff]

/-- The small circle about the puncture. -/
def aroundPuncture (t : ℝ) : ℝ × ℝ :=
  (Real.cos (2 * Real.pi * t) / 4, Real.sin (2 * Real.pi * t) / 4)

/-- The circle about the puncture contracts in the closed torus but not in the punctured one: the
puncture is no point of the curves of a homotopy. -/
theorem aroundPuncture_not_nullHomotopic (x : ℝ × ℝ) :
    ¬ IsFreelyHomotopic aroundPuncture fun _ => x := by
  rintro ⟨F, p, hF, hc, h0, h1⟩
  refine winding_ne_of_homotopy
    (g := fun y => toComplex (Function.uncurry F y)) (continuous_toComplex.comp hF)
    (fun u hu t h => (hc u hu).2 t 0 ?_) (fun u hu => ?_) (1 / 4 : ℂ)
    (toComplex (x + latticePoint p)) (fun t => ?_) fun t => ?_
  · exact (toComplex_eq_zero.1 h).trans (by simp [latticePoint, Prod.ext_iff])
  · obtain ⟨q, hq⟩ := (hc u hu).1
    have hd := displacement_eq (γ := aroundPuncture) (γ' := fun _ => x) ⟨F, p, hF, hc, h0, h1⟩
    have hd' := displacement_eq (γ := aroundPuncture) (γ' := F u)
      ⟨fun s t => F (s * u) t, 0, by fun_prop,
        fun s hs => hc _ ⟨mul_nonneg hs.1 hu.1, mul_le_one₀ hs.2 hu.1 hu.2⟩, by simp [h0],
        fun t => by simp [latticePoint]⟩
    rw [hd] at hd'
    simp only [sub_self] at hd'
    exact congrArg _ (sub_eq_zero.1 hd'.symm)
  · simp only [Function.uncurry_apply_pair, h0, aroundPuncture]
    apply Complex.ext <;>
      simp [toComplex, Complex.exp_re, Complex.exp_im] <;> ring
  · simp only [Function.uncurry_apply_pair, h1]

/-- The small circle turns once, so although it is freely homotopic to itself run twice round it
is no multiple up to regular homotopy: it is not periodic, and alone it is a reduced collection. -/
theorem smallCurve_not_isPeriodic :
    ¬ smallCurve.IsPeriodic ∧ IsReducedCollection fun _ : Fin 1 => smallCurve := by
  have h : ¬ smallCurve.IsPeriodic := by
    rintro ⟨δ, n, hn, hδ, F, p, -, hD, hc, h0, h1⟩
    refine winding_ne_of_homotopy_periodic (g := fun y => toComplex (deriv (F y.1) y.2))
      (continuous_toComplex.comp hD)
      (fun u hu t h => (hc u hu).2.2 t (toComplex_eq_zero.1 h)) (fun u hu => ?_)
      (Complex.I * (Real.pi / 4)) (fun t => ?_) hn fun t => ?_
    · obtain ⟨⟨-, ⟨q, hq⟩, -⟩, -⟩ := hc u hu
      have := congrArg (fun f => deriv f 0) (funext hq)
      simp only [deriv_comp_add_const, deriv_add_const, zero_add] at this
      exact congrArg toComplex this
    · have hl : HasDerivAt (fun t : ℝ => 2 * Real.pi * t) (2 * Real.pi) t := by
        simpa using (hasDerivAt_id t).const_mul (2 * Real.pi)
      have h : HasDerivAt smallCircle (0 + -Real.sin (2 * Real.pi * t) * (2 * Real.pi) / 8,
          0 + Real.cos (2 * Real.pi * t) * (2 * Real.pi) / 8) t :=
        ((hasDerivAt_const t (1 / 2 : ℝ)).add (hl.cos.div_const 8)).prodMk
          ((hasDerivAt_const t (1 / 2 : ℝ)).add (hl.sin.div_const 8))
      simp only [h0, smallCurve, h.deriv]
      apply Complex.ext <;>
        simp [toComplex, Complex.exp_re, Complex.exp_im] <;> ring
    · obtain ⟨q, hq⟩ := hδ.1.2.1
      have hn0 : (n : ℝ) ≠ 0 := by positivity
      have hs : (fun t => F 1 (t + 1 / n)) = fun t => F 1 t + latticePoint q := funext fun t => by
        simp only [h1]
        rw [show (n : ℝ) * (t + 1 / n) = n * t + 1 by field_simp, hq]
        abel
      have := congrArg (fun f => deriv f t) hs
      simp only [deriv_comp_add_const, deriv_add_const] at this
      exact congrArg toComplex this
  exact ⟨h, fun _ => h, fun a b hab => absurd (Subsingleton.elim a b) hab⟩

/-- Law. For pulled tight curves periodic is the same as having a proper power as free homotopy
class. -/
theorem isPeriodic_iff_of_isPulledTight {c : DecoratedCurve} (ht : c.IsPulledTight) :
    c.IsPeriodic ↔ ∃ (δ : ℝ → ℝ × ℝ) (n : ℕ), 2 ≤ n ∧ IsImmersedCurve δ ∧
      IsFreelyHomotopic c.curve fun t => δ (n * t) :=
  ⟨CurveUniqueness.isProperPower_of_isPeriodic, CurvePosition.isPeriodic_of_isPulledTight ht⟩

/-- The circle about the puncture and the small circle turn once, so they are regularly homotopic
in the plane; in the punctured torus they are not, as only the small circle contracts. -/
theorem aroundPuncture_not_isRegularlyHomotopic :
    ¬ IsRegularlyHomotopic aroundPuncture smallCircle := by
  rintro ⟨F, p, hF, -, hc, h0, h1⟩
  have h : IsFreelyHomotopic aroundPuncture smallCircle :=
    ⟨F, p, hF, fun u hu => (hc u hu).1.2, h0, h1⟩
  refine aroundPuncture_not_nullHomotopic (1 / 2, 1 / 2)
    (PuncturedTorus.isFreelyHomotopic_trans h
      ⟨fun u t => (1 / 2 + (1 - u) * (Real.cos (2 * Real.pi * t) / 8),
        1 / 2 + (1 - u) * (Real.sin (2 * Real.pi * t) / 8)), 0, by fun_prop, fun u hu => ?_,
        by funext t; simp [smallCircle], fun t => by simp [latticePoint]⟩)
  refine ⟨⟨0, fun t => by simp [latticePoint, mul_add, Real.sin_add_two_pi,
    Real.cos_add_two_pi]⟩, fun t q he => ?_⟩
  have h2 : 1 / 2 + (1 - u) * (Real.sin (2 * Real.pi * t) / 8) = (q.2 : ℝ) := congrArg Prod.snd he
  have h3 := Real.sin_le_one (2 * Real.pi * t)
  have h4 := Real.neg_one_le_sin (2 * Real.pi * t)
  have h5 : (0 : ℝ) < q.2 := by nlinarith [hu.1, hu.2]
  have h6 : (q.2 : ℝ) < 1 := by nlinarith [hu.1, hu.2]
  have h5' : 0 < q.2 := by exact_mod_cast h5
  have h6' : q.2 < 1 := by exact_mod_cast h6
  omega

/-- The straight line has constant velocity and the velocity of the kinked curve winds once, so
they are freely but not regularly homotopic. -/
theorem kinked_not_isRegularlyHomotopic : ¬ IsRegularlyHomotopic kinked (straight (1, 0)) := by
  rintro ⟨F, p, -, hD, hc, h0, h1⟩
  let E : ℝ → ℝ → ℝ × ℝ := fun s t =>
    (s - (1 + s * (Real.pi / 2 - 1)) * Real.cos (2 * Real.pi * t),
      -(1 + s * (Real.pi / 4 - 1)) * Real.sin (2 * Real.pi * t))
  let c : ℝ → ℝ := fun x => max 0 (min 1 x)
  have hk : ∀ t, deriv kinked t = E 1 t := fun t => by
    have hl : HasDerivAt (fun t : ℝ => 2 * Real.pi * t) (2 * Real.pi) t := by
      simpa using (hasDerivAt_id t).const_mul (2 * Real.pi)
    have h : HasDerivAt kinked (1 - Real.cos (2 * Real.pi * t) * (2 * Real.pi) / 4,
        0 + -Real.sin (2 * Real.pi * t) * (2 * Real.pi) / 8) t :=
      ((hasDerivAt_id t).sub (hl.sin.div_const 4)).prodMk
        ((hasDerivAt_const t (1 / 2 : ℝ)).add (hl.cos.div_const 8))
    rw [h.deriv]
    simp only [E, Prod.mk.injEq]
    constructor <;> ring
  -- the velocity of the homotopy, preceded by a deformation of a circle to the ellipse
  let G : ℝ × ℝ → ℝ × ℝ := fun y =>
    if y.1 ≤ 1 / 2 then E (c (2 * y.1)) y.2 else deriv (F (c (2 * y.1 - 1))) y.2
  have hG : Continuous G := by
    refine Continuous.if_le ?_ (hD.comp (f := fun y : ℝ × ℝ => (c (2 * y.1 - 1), y.2))
      (by simp only [c]; fun_prop)) continuous_fst
      continuous_const fun y hy => ?_
    · simp only [E, c]
      fun_prop
    · rw [hy, show c (2 * (1 / 2)) = 1 by simp [c], show c (2 * (1 / 2) - 1) = 0 by simp [c], h0]
      exact (hk _).symm
  refine winding_ne_of_homotopy (g := fun y => toComplex (G y))
    (continuous_toComplex.comp hG)
    (fun u hu t h => ?_) (fun u hu => ?_) (-1 : ℂ)
    (toComplex (1, 0)) (fun t => ?_) fun t => ?_
  · rw [toComplex_eq_zero] at h
    simp only [G] at h
    have hcm : ∀ x, c x ∈ Set.Icc (0 : ℝ) 1 := fun x =>
      ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩
    split_ifs at h with hu'
    · obtain ⟨hs0, hs1⟩ := hcm (2 * u)
      generalize c (2 * u) = r at h hs0 hs1
      obtain ⟨e1, e2⟩ := Prod.mk.injEq .. ▸ h
      have hpi := Real.pi_gt_three
      have hA : r < 1 + r * (Real.pi / 2 - 1) := by nlinarith
      have hB : 0 < 1 + r * (Real.pi / 4 - 1) := by nlinarith
      have hsin : Real.sin (2 * Real.pi * t) = 0 :=
        (mul_eq_zero.1 e2).resolve_left (neg_ne_zero.2 hB.ne')
      have h3 := Real.sin_sq_add_cos_sq (2 * Real.pi * t)
      rw [hsin] at h3
      rcases mul_self_eq_one_iff.1 (by linarith : Real.cos (2 * Real.pi * t) *
        Real.cos (2 * Real.pi * t) = 1) with e | e <;> rw [e] at e1 <;> linarith
    · exact (hc _ (hcm _)).2.2 t h
  · simp only [G]
    congr 1
    split_ifs with hu'
    · simp [E]
    · obtain ⟨⟨-, ⟨q, hq⟩, -⟩, -, -⟩ :=
        hc (c (2 * u - 1)) ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩
      have := congrArg (fun f => deriv f 0) (funext hq)
      simp only [deriv_comp_add_const, deriv_add_const, zero_add] at this
      exact this
  · simp only [G, c, mul_zero]
    norm_num [E]
    apply Complex.ext <;>
      simp [toComplex, Complex.exp_re, Complex.exp_im]
  · simp only [G, c]
    norm_num
    rw [show F 1 = fun t => straight (1, 0) t + latticePoint p from funext h1, deriv_add_const]
    rw [deriv_straight t]

/-- So the kinked and the horizontal curve with equal local systems are not isomorphic. -/
theorem kinked_not_isIsomorphic : ¬ kinkedCurve.IsIsomorphic horizontal := by
  rintro ⟨e, (⟨h, -⟩ | ⟨h, -⟩)⟩
  · exact kinked_not_isRegularlyHomotopic h
  · obtain ⟨F, p, hF, -, hc, h0, h1⟩ := h
    have hd := congrArg Prod.fst
      (displacement_eq ⟨F, p, hF, fun u hu => (hc u hu).1.2, h0, h1⟩)
    simp [kinkedCurve, kinked, horizontal, straightCurve, straight, latticePoint] at hd
    norm_num at hd

/-- Regular homotopy is symmetric. -/
theorem isRegularlyHomotopic_symm {γ γ' : ℝ → ℝ × ℝ} (h : IsRegularlyHomotopic γ γ') :
    IsRegularlyHomotopic γ' γ := by
  obtain ⟨F, p, hF, hD, hc, h0, h1⟩ := h
  refine ⟨fun u t => F (1 - u) t - latticePoint p, -p, by fun_prop, ?_, fun u hu => ?_,
    funext fun t => by simp [h1], fun t => ?_⟩
  · simp only [deriv_sub_const]
    exact hD.comp (f := fun x : ℝ × ℝ => (1 - x.1, x.2)) (by fun_prop)
  · obtain ⟨⟨hcont, ⟨q, hq⟩, hl⟩, hs, hd⟩ := hc (1 - u) ⟨by linarith [hu.2], by linarith [hu.1]⟩
    refine ⟨⟨hcont.sub continuous_const, ⟨q, fun t => by simp only; rw [hq]; abel⟩,
      fun t r hr => ?_⟩,
      hs.sub contDiff_const, fun t => by rw [deriv_sub_const]; exact hd t⟩
    refine hl t (r + p) ?_
    rw [sub_eq_iff_eq_add] at hr
    rw [hr]
    simp [latticePoint]
  · simp only
    rw [show (1 : ℝ) - 1 = 0 by norm_num, h0]
    simp [latticePoint, Prod.ext_iff]
    constructor <;> ring

/-- Distinctness is by regular homotopy: the horizontal curve and the kinked one, homotopic but
not regularly homotopic, form a reduced collection although one of them is not pulled tight. -/
theorem horizontal_kinked_reduced :
    IsReducedCollection ![horizontal, kinkedCurve] ∧ ¬ kinkedCurve.IsPulledTight := by
  have hk : kinked 1 - kinked 0 = latticePoint (1, 0) := by
    simp [kinked, latticePoint, Real.sin_two_pi, Real.cos_two_pi]
  have hfree : ∀ γ γ', IsRegularlyHomotopic γ γ' → γ 1 - γ 0 = γ' 1 - γ' 0 := by
    rintro γ γ' ⟨F, p, hF, -, hc, h0, h1⟩
    exact displacement_eq ⟨F, p, hF, fun u hu => (hc u hu).1.2, h0, h1⟩
  have hs : horizontal.curve 1 - horizontal.curve 0 = latticePoint (1, 0) := by
    simp [horizontal, straightCurve, straight]
  have hrev : ∀ γ : ℝ → ℝ × ℝ, IsClosedCurve γ → γ 1 - γ 0 = latticePoint (1, 0) →
      γ (-1) - γ (-0) = -latticePoint (1, 0) := by
    intro γ hγ hd
    obtain ⟨q, hq⟩ := hγ.2.1
    have h1 := hq 0
    have h2 := hq (-1)
    rw [zero_add] at h1
    rw [neg_add_cancel] at h2
    rw [h1, add_sub_cancel_left] at hd
    rw [neg_zero, ← hd, h2]
    abel
  refine ⟨⟨fun a => ?_, fun a b hab => ?_⟩, kinkedCurve_not_isPulledTight⟩
  · fin_cases a
    · exact straightCurve_not_isPeriodic (1, 0) (Or.inl rfl) 1 one_pos 1
    · rintro ⟨δ, n, hn, hδ, h⟩
      obtain ⟨F, p, hF, -, hc, h0, h1⟩ := h
      exact isPrimitive_of_displacement (γ := kinked) (1, 0) (Or.inl rfl) hk δ n hn hδ.1
        ⟨F, p, hF, fun u hu => (hc u hu).1.2, h0, h1⟩
  · fin_cases a <;> fin_cases b
    all_goals first | exact absurd rfl hab | refine ⟨fun h => ?_, fun h => ?_⟩
    · exact kinked_not_isRegularlyHomotopic (isRegularlyHomotopic_symm h)
    · have := hfree _ _ h
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Fin.isValue, Fin.mk_one,
        Fin.zero_eta] at this
      rw [hs, hrev _ kinkedCurve.isImmersed.1 hk] at this
      simp [latticePoint, Prod.ext_iff] at this
      linarith
    · exact kinked_not_isRegularlyHomotopic h
    · have := hfree _ _ h
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Fin.isValue, Fin.mk_one,
        Fin.zero_eta] at this
      rw [hrev _ horizontal.isImmersed.1 hs] at this
      simp only [kinkedCurve] at this
      rw [hk] at this
      simp [latticePoint, Prod.ext_iff] at this
      linarith

/-- A translate by a lattice vector of an immersed curve is immersed, with the same velocity. -/
theorem isImmersedCurve_add {γ : ℝ → ℝ × ℝ} (h : IsImmersedCurve γ) (p : ℤ × ℤ) :
    IsImmersedCurve (fun t => γ t + latticePoint p) ∧
      ∀ t, deriv (fun t => γ t + latticePoint p) t = deriv γ t := by
  obtain ⟨⟨hc, ⟨q, hq⟩, hav⟩, hd, hv⟩ := h
  have hderiv : ∀ t, deriv (fun t => γ t + latticePoint p) t = deriv γ t := fun t =>
    deriv_add_const _
  refine ⟨⟨⟨hc.add continuous_const, ⟨q, fun t => ?_⟩, fun t k hk => hav t (k - p) ?_⟩,
    hd.add contDiff_const, fun t => by rw [hderiv]; exact hv t⟩, hderiv⟩
  · simp only [hq t]; abel
  · rw [eq_sub_of_add_eq hk]; simp [latticePoint]

/-- A curve run backwards is immersed, with the opposite velocity. -/
theorem isImmersedCurve_reverse {γ : ℝ → ℝ × ℝ} (h : IsImmersedCurve γ) :
    IsImmersedCurve (fun t => γ (-t)) ∧ ∀ t, deriv (fun t => γ (-t)) t = -deriv γ (-t) := by
  obtain ⟨⟨hc, ⟨q, hq⟩, hav⟩, hd, hv⟩ := h
  have hderiv : ∀ t, deriv (fun t => γ (-t)) t = -deriv γ (-t) := fun t => deriv_comp_neg ..
  refine ⟨⟨⟨hc.comp continuous_neg, ⟨-q, fun t => ?_⟩, fun t k => hav (-t) k⟩,
    hd.comp contDiff_neg, fun t => by rw [hderiv]; simpa using hv (-t)⟩, hderiv⟩
  have := hq (-t - 1)
  rw [show -t - 1 + 1 = -t by ring] at this
  simp only [show -(t + 1) = -t - 1 by ring, this]
  ext <;> simp [latticePoint]

/-- Regular homotopy is reflexive on immersed curves. -/
theorem isRegularlyHomotopic_refl {γ : ℝ → ℝ × ℝ} (h : IsImmersedCurve γ) :
    IsRegularlyHomotopic γ γ :=
  ⟨fun _ => γ, 0, h.1.1.comp continuous_snd,
    (h.2.1.continuous_deriv (by simp)).comp continuous_snd, fun _ _ => h, rfl,
    fun t => by simp [latticePoint]⟩

/-- The function `x ↦ x |x|` has the derivative `2 |x|`. -/
theorem hasDerivAt_mul_abs (x : ℝ) : HasDerivAt (fun x : ℝ => x * |x|) (2 * |x|) x := by
  rcases eq_or_ne x 0 with rfl | hx
  · rw [hasDerivAt_iff_tendsto_slope]
    have h : Filter.Tendsto (fun y : ℝ => |y|) (nhdsWithin 0 {0}ᶜ) (nhds (2 * |0|)) := by
      simpa using (continuous_abs.tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds
    refine h.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with y hy
    have hy : y ≠ 0 := hy
    simp [slope_def_field, hy]
  · refine ((hasDerivAt_id x).mul (hasDerivAt_abs hx)).congr_deriv ?_
    rw [id, self_mul_sign]
    ring

/-- A closed curve that is only once continuously differentiable: its second derivative jumps at
`0`. -/
def bent (t : ℝ) : ℝ × ℝ :=
  (t, 1 / 2 + Real.sin (2 * Real.pi * t) * |Real.sin (2 * Real.pi * t)| / 8)

theorem hasDerivAt_bent (t : ℝ) : HasDerivAt bent
    (1, Real.pi / 2 * (|Real.sin (2 * Real.pi * t)| * Real.cos (2 * Real.pi * t))) t := by
  have hl : HasDerivAt (fun t : ℝ => 2 * Real.pi * t) (2 * Real.pi) t := by
    simpa using (hasDerivAt_id t).const_mul (2 * Real.pi)
  have h := (((hasDerivAt_mul_abs _).comp t hl.sin).div_const 8).const_add (1 / 2 : ℝ)
  exact (hasDerivAt_id t).prodMk (h.congr_deriv (by ring))

/-- Only smooth curves are regularly homotopic to themselves: the bent curve is not. -/
theorem bent_not_isRegularlyHomotopic : ¬ IsRegularlyHomotopic bent bent := by
  rintro ⟨F, p, -, -, hi, h0, -⟩
  have hs : ContDiff ℝ 2 bent := h0 ▸ contDiff_infty.1 (hi 0 (by simp)).2.1 2
  have hd : DifferentiableAt ℝ (fun t => (deriv bent t).2) 0 := (hs.differentiable_deriv_two 0).snd
  simp only [fun t => (hasDerivAt_bent t).deriv] at hd
  obtain ⟨d, hd⟩ : ∃ d, HasDerivAt
      (fun t => |Real.sin (2 * Real.pi * t)| * Real.cos (2 * Real.pi * t)) d 0 := by
    refine ⟨_, ((hd.const_mul (Real.pi / 2)⁻¹).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun t => ?_)).hasDerivAt⟩
    exact (inv_mul_cancel_left₀ (by positivity) _).symm
  have hl : HasDerivAt (fun t : ℝ => 2 * Real.pi * t) (2 * Real.pi) 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).const_mul (2 * Real.pi)
  have hsc : HasDerivAt (fun t => Real.sin (2 * Real.pi * t) * Real.cos (2 * Real.pi * t))
      (2 * Real.pi) 0 := (hl.sin.mul hl.cos).congr_deriv (by simp)
  have h1 : d = 2 * Real.pi :=
    (uniqueDiffOn_Icc (show (0 : ℝ) < 1 / 2 by norm_num) 0 (by norm_num)).eq_deriv _
      hd.hasDerivWithinAt (hsc.hasDerivWithinAt.congr (fun t ht => by
        rw [abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi
          (by have := ht.1; positivity) (by have := ht.2; nlinarith [Real.pi_pos]))]) (by simp))
  have h2 : d = -(2 * Real.pi) :=
    (uniqueDiffOn_Icc (show (-1 / 2 : ℝ) < 0 by norm_num) 0 (by norm_num)).eq_deriv _
      hd.hasDerivWithinAt (hsc.neg.hasDerivWithinAt.congr (fun t ht => by
        rw [abs_of_nonpos (Real.sin_nonpos_of_nonpos_of_neg_pi_le
          (by have := ht.2; nlinarith [Real.pi_pos]) (by have := ht.1; nlinarith [Real.pi_pos]))]
        simp) (by simp))
  linarith [Real.pi_pos]

/-- Regular homotopy is transitive. -/
theorem isRegularlyHomotopic_trans {γ γ' γ'' : ℝ → ℝ × ℝ} (h : IsRegularlyHomotopic γ γ')
    (h' : IsRegularlyHomotopic γ' γ'') : IsRegularlyHomotopic γ γ'' := by
  classical
  obtain ⟨F, p, hF, hF', himm, h0, h1⟩ := h
  obtain ⟨G, q, hG, hG', himm', g0, g1⟩ := h'
  let H : ℝ → ℝ → ℝ × ℝ := fun u t =>
    if u ≤ 1 / 2 then F (2 * u) t else G (2 * u - 1) t + latticePoint p
  have hHd : ∀ x : ℝ × ℝ, deriv (H x.1) x.2 =
      if x.1 ≤ 1 / 2 then deriv (F (2 * x.1)) x.2 else deriv (G (2 * x.1 - 1)) x.2 := fun x => by
    by_cases hx : x.1 ≤ 1 / 2
    · rw [if_pos hx]; exact congrArg (fun f => deriv f x.2) (funext fun t => if_pos hx)
    · rw [if_neg hx, show H x.1 = fun t => G (2 * x.1 - 1) t + latticePoint p from
        funext fun t => if_neg hx, deriv_add_const]
  have hF1 : F 1 = fun t => γ' t + latticePoint p := funext h1
  have hmap : Continuous fun x : ℝ × ℝ => (2 * x.1, x.2) := by fun_prop
  have hmap' : Continuous fun x : ℝ × ℝ => (2 * x.1 - 1, x.2) := by fun_prop
  refine ⟨H, p + q, ?_, ?_, fun u hu => ?_, ?_, fun t => ?_⟩
  · refine continuous_if_le continuous_fst continuous_const (hF.comp hmap).continuousOn
      ((hG.comp hmap').add continuous_const).continuousOn fun x hx => ?_
    norm_num [hx, Function.uncurry, hF1, g0]
  · simp only [hHd]
    refine continuous_if_le continuous_fst continuous_const (hF'.comp hmap).continuousOn
      (hG'.comp hmap').continuousOn fun x hx => ?_
    norm_num [hx, hF1, g0]
  · by_cases hu' : u ≤ 1 / 2
    · rw [show H u = F (2 * u) from funext fun t => if_pos hu']
      exact himm _ ⟨by linarith [hu.1], by linarith⟩
    · rw [show H u = fun t => G (2 * u - 1) t + latticePoint p from
        funext fun t => if_neg hu']
      exact (isImmersedCurve_add (himm' _ ⟨by linarith, by linarith [hu.2]⟩) p).1
  · funext t; simp [H, h0]
  · norm_num [H, g1]
    ext <;> simp [latticePoint] <;> ring

/-- A regular homotopy of curves run backwards. -/
theorem isRegularlyHomotopic_reverse {γ γ' : ℝ → ℝ × ℝ} (h : IsRegularlyHomotopic γ γ') :
    IsRegularlyHomotopic (fun t => γ (-t)) fun t => γ' (-t) := by
  obtain ⟨F, p, hF, hF', himm, h0, h1⟩ := h
  have hmap : Continuous fun x : ℝ × ℝ => (x.1, -x.2) := by fun_prop
  have hd : ∀ x : ℝ × ℝ, deriv (fun t => F x.1 (-t)) x.2 = -deriv (F x.1) (-x.2) := fun x =>
    deriv_comp_neg ..
  refine ⟨fun u t => F u (-t), p, hF.comp hmap, ?_,
    fun u hu => (isImmersedCurve_reverse (himm u hu)).1, by simp [h0], fun t => h1 _⟩
  simp only [hd]
  exact (hF'.comp hmap).neg

/-- If an isomorphism of local systems commutes with two automorphisms, it commutes with their
inverses. -/
theorem mulVec_inv_comm {m n : ℕ} (e : (Fin m → ZMod 2) ≃ₗ[ZMod 2] (Fin n → ZMod 2))
    (A : GL (Fin m) (ZMod 2)) (B : GL (Fin n) (ZMod 2))
    (h : ∀ v, e ((A : Matrix (Fin m) (Fin m) (ZMod 2)).mulVec v) =
      (B : Matrix (Fin n) (Fin n) (ZMod 2)).mulVec (e v)) (v : Fin m → ZMod 2) :
    e (((A⁻¹ : GL (Fin m) (ZMod 2)) : Matrix (Fin m) (Fin m) (ZMod 2)).mulVec v) =
      ((B⁻¹ : GL (Fin n) (ZMod 2)) : Matrix (Fin n) (Fin n) (ZMod 2)).mulVec (e v) := by
  have key := h (((A⁻¹ : GL (Fin m) (ZMod 2)) : Matrix (Fin m) (Fin m) (ZMod 2)).mulVec v)
  rw [Matrix.mulVec_mulVec, ← Units.val_mul, mul_inv_cancel, Units.val_one,
    Matrix.one_mulVec] at key
  rw [key, Matrix.mulVec_mulVec, ← Units.val_mul, inv_mul_cancel, Units.val_one,
    Matrix.one_mulVec]

/-- Law. Regular homotopy and reversal with conjugate automorphisms form an equivalence
relation. -/
theorem isIsomorphic_equivalence : Equivalence DecoratedCurve.IsIsomorphic := by
  refine ⟨fun c => ⟨LinearEquiv.refl _ _, Or.inl
    ⟨isRegularlyHomotopic_refl c.isImmersed, fun _ => rfl⟩⟩, ?_, ?_⟩
  · rintro c c' ⟨e, ⟨h, hv⟩ | ⟨h, hv⟩⟩
    · refine ⟨e.symm, Or.inl ⟨isRegularlyHomotopic_symm h, fun v => e.injective ?_⟩⟩
      rw [hv]; simp
    · refine ⟨e.symm, Or.inr ⟨?_, fun v => e.injective ?_⟩⟩
      · simpa using isRegularlyHomotopic_reverse (isRegularlyHomotopic_symm h)
      · rw [mulVec_inv_comm e c.monodromy c'.monodromy⁻¹ hv]
        simp
  · rintro a b c ⟨e, ⟨h, hv⟩ | ⟨h, hv⟩⟩ ⟨f, ⟨h', hw⟩ | ⟨h', hw⟩⟩
    · exact ⟨e.trans f, Or.inl ⟨isRegularlyHomotopic_trans h h',
        fun v => by simp [hv, hw]⟩⟩
    · exact ⟨e.trans f, Or.inr ⟨isRegularlyHomotopic_trans h h',
        fun v => by simp only [LinearEquiv.trans_apply, hv, hw]⟩⟩
    · exact ⟨e.trans f, Or.inr ⟨isRegularlyHomotopic_trans h (isRegularlyHomotopic_reverse h'),
        fun v => by simp only [LinearEquiv.trans_apply, hv,
          mulVec_inv_comm f b.monodromy c.monodromy hw]⟩⟩
    · refine ⟨e.trans f, Or.inl ⟨?_, fun v => ?_⟩⟩
      · simpa using isRegularlyHomotopic_trans h (isRegularlyHomotopic_reverse h')
      · simp only [LinearEquiv.trans_apply, hv,
          mulVec_inv_comm f b.monodromy c.monodromy⁻¹ hw, inv_inv]

section Laws

/-- The displacement over a period of a curve run backwards. -/
theorem displacement_reverse {γ : ℝ → ℝ × ℝ} (h : IsClosedCurve γ) :
    γ (-1) - γ (-0) = -(γ 1 - γ 0) := by
  obtain ⟨q, hq⟩ := h.2.1
  have h1 := hq 0
  have h2 := hq (-1)
  rw [zero_add] at h1
  rw [neg_add_cancel] at h2
  rw [h1, neg_zero, h2]
  abel

/-- The displacement of a multiple is the multiple of the displacement. -/
theorem displacement_mul {γ : ℝ → ℝ × ℝ} (h : IsClosedCurve γ) (m : ℕ) :
    γ (m * 1) - γ (m * 0) = (m : ℝ) • (γ 1 - γ 0) := by
  obtain ⟨q, hq⟩ := h.2.1
  have h1 := hq 0
  rw [zero_add] at h1
  have hiter : ∀ j : ℕ, γ (j : ℝ) = γ 0 + (j : ℝ) • latticePoint q := by
    intro j
    induction j with
    | zero => simp
    | succ j ih => push_cast; rw [hq, ih, add_smul, one_smul, add_assoc]
  rw [mul_one, mul_zero, hiter m, h1]
  simp

/-- Regular homotopy keeps the displacement. -/
theorem displacement_regular {γ γ' : ℝ → ℝ × ℝ} (h : IsRegularlyHomotopic γ γ') :
    γ 1 - γ 0 = γ' 1 - γ' 0 := by
  obtain ⟨F, p, hF, -, hc, h0, h1⟩ := h
  exact displacement_eq ⟨F, p, hF, fun u hu => (hc u hu).1.2, h0, h1⟩

/-- Law. Equality up to regular homotopy and isomorphism of local systems is an equivalence
relation, so the classes of p.4 are its classes. -/
theorem isEquivalent_equivalence : Equivalence DecoratedCurve.IsEquivalent :=
  ⟨fun _ => Relation.EqvGen.refl _, fun h => Relation.EqvGen.symm _ _ h,
    fun h h' => Relation.EqvGen.trans _ _ _ h h'⟩

/-- Regularly homotopic curves with the same or the reversed local system are equivalent. -/
theorem isEquivalent_of_isIsomorphic {c c' : DecoratedCurve} (h : c.IsIsomorphic c') :
    DecoratedCurve.IsEquivalent {c} {c'} :=
  Relation.EqvGen.rel _ _ ⟨0, Or.inl ⟨c, c', Or.inl h, rfl, rfl⟩⟩

/-- Law. For two pulled tight curves that are not periodic, joining and unwinding add nothing: the
curves are equivalent exactly when they are regularly homotopic, one of them possibly reversed, and
their local systems isomorphic. -/
theorem isEquivalent_singleton_iff {c c' : DecoratedCurve} (ht : c.IsPulledTight)
    (ht' : c'.IsPulledTight) (hp : ¬ c.IsPeriodic) (hp' : ¬ c'.IsPeriodic) :
    DecoratedCurve.IsEquivalent {c} {c'} ↔ c.IsIsomorphic c' :=
  FloerLinks.isEquivalent_singleton_iff_isIsomorphic (C := fun _ : Fin 1 => c)
    (C' := fun _ : Fin 1 => c') ⟨fun _ => hp, Subsingleton.pairwise⟩ (fun _ => ht)
    ⟨fun _ => hp', Subsingleton.pairwise⟩ (fun _ => ht') 0 0

/-- Law. Equivalent collections may be put together: the steps take place in any larger
collection. -/
theorem isEquivalent_add {S T S' T' : Multiset DecoratedCurve}
    (h : DecoratedCurve.IsEquivalent S T) (h' : DecoratedCurve.IsEquivalent S' T') :
    DecoratedCurve.IsEquivalent (S + S') (T + T') := by
  have key {S T : Multiset DecoratedCurve} (h : DecoratedCurve.IsEquivalent S T)
      (V : Multiset DecoratedCurve) : DecoratedCurve.IsEquivalent (S + V) (T + V) := by
    induction h with
    | rel S T h =>
      obtain ⟨U, ⟨c, c', hc, rfl, rfl⟩ | ⟨c₁, c₂, c, hc, rfl, rfl⟩⟩ := h
      · exact .rel _ _ ⟨U + V, Or.inl ⟨c, c', hc, Multiset.cons_add _ _ _,
          Multiset.cons_add _ _ _⟩⟩
      · exact .rel _ _ ⟨U + V, Or.inr ⟨c₁, c₂, c, hc, by
          rw [Multiset.cons_add, Multiset.cons_add], Multiset.cons_add _ _ _⟩⟩
    | refl S => exact .refl _
    | symm S T _ ih => exact .symm _ _ ih
    | trans R S T _ _ ih ih' => exact .trans _ _ _ ih ih'
  refine .trans _ _ _ (key h S') ?_
  rw [add_comm T, add_comm T]
  exact key h' T

/-- Whether the displacement is vertical depends only on the class. -/
theorem vertical_iff_of_isEquivalent {c c' : DecoratedCurve}
    (h : DecoratedCurve.IsEquivalent {c} {c'}) :
    (c.curve 1 - c.curve 0).1 = 0 ↔ (c'.curve 1 - c'.curve 0).1 = 0 := by
  suffices key : ∀ S T : Multiset DecoratedCurve, Relation.EqvGen CollectionStep S T →
      ((∀ x ∈ S, (x.curve 1 - x.curve 0).1 = 0) ↔ ∀ x ∈ T, (x.curve 1 - x.curve 0).1 = 0) by
    simpa using key _ _ h
  intro S T hST
  induction hST with
  | rel S T hST =>
    obtain ⟨U, ⟨a, b, hab, rfl, rfl⟩ | ⟨a, a', b, ⟨h1, h2, -⟩, rfl, rfl⟩⟩ := hST
    · simp only [Multiset.forall_mem_cons]
      refine and_congr_left' ?_
      rcases hab with ⟨e, ⟨hr, -⟩ | ⟨hr, -⟩⟩ | ⟨m, e, hm, hr, -⟩
      · rw [displacement_regular hr]
      · have h' := displacement_regular hr
        simp only [displacement_reverse b.isImmersed.1] at h'
        rw [h', Prod.fst_neg, neg_eq_zero]
      · have h' := displacement_regular hr
        simp only [displacement_mul b.isImmersed.1] at h'
        rw [h', Prod.smul_fst, smul_eq_mul, mul_eq_zero]
        simp [show m ≠ 0 by omega]
    · simp only [Multiset.forall_mem_cons, displacement_regular h1, displacement_regular h2,
        ← and_assoc, and_self]
  | refl S => rfl
  | symm S T _ ih => exact ih.symm
  | trans S T V _ _ ih ih' => exact ih.trans ih'

/-- The horizontal curve is not equivalent to the vertical one. -/
theorem horizontal_not_isEquivalent_vertical :
    ¬ DecoratedCurve.IsEquivalent {horizontal} {vertical} := fun h => by
  have h' := vertical_iff_of_isEquivalent h
  simp [horizontal, vertical, straightCurve, straight, latticePoint] at h'

/-- An unwound curve has the rank of its copies taken together. -/
theorem rank_of_isUnwinding {c c' : DecoratedCurve} (h : c.IsUnwinding c') :
    2 * c.rank ≤ c'.rank := by
  obtain ⟨m, e, hm, -, -⟩ := h
  have he := e.finrank_eq
  simp only [Module.finrank_fintype_fun_eq_card, Fintype.card_prod, Fintype.card_fin] at he
  rw [← he]
  exact Nat.mul_le_mul_right _ hm

/-- Isomorphic curves have local systems of one rank. -/
theorem rank_of_isIsomorphic {c c' : DecoratedCurve} (h : c.IsIsomorphic c') :
    c.rank = c'.rank := by
  obtain ⟨e, -⟩ := h
  simpa using e.finrank_eq

/-- A curve that runs once along a primitive class, with a local system of rank one, is equivalent
only to single curves, isomorphic to it: there is nothing to unwind or to split. -/
theorem exists_eq_singleton_of_isEquivalent {c₀ : DecoratedCurve} (hr : c₀.rank = 1)
    (hd : (c₀.curve 1 - c₀.curve 0).1 = 1) {T : Multiset DecoratedCurve}
    (h : DecoratedCurve.IsEquivalent {c₀} T) : ∃ a, c₀.IsIsomorphic a ∧ T = {a} := by
  suffices key : ∀ S T : Multiset DecoratedCurve, Relation.EqvGen CollectionStep S T →
      ((∃ a, c₀.IsIsomorphic a ∧ S = {a}) ↔ ∃ a, c₀.IsIsomorphic a ∧ T = {a}) from
    (key _ _ h).1 ⟨c₀, isIsomorphic_equivalence.refl _, rfl⟩
  intro S T hST
  induction hST with
  | rel S T hST =>
    obtain ⟨U, ⟨a, b, hab, rfl, rfl⟩ | ⟨a, a', b, ⟨-, -, e, -⟩, rfl, rfl⟩⟩ := hST
    · rcases hab with hab | hab
      · constructor <;> rintro ⟨x, h, he⟩ <;>
          obtain ⟨hx, rfl⟩ := (Multiset.singleton_eq_cons_iff _).1 he.symm <;> rw [hx] at h
        · exact ⟨b, isIsomorphic_equivalence.trans h hab, rfl⟩
        · exact ⟨a, isIsomorphic_equivalence.trans h (isIsomorphic_equivalence.symm hab), rfl⟩
      · constructor <;> rintro ⟨x, h, he⟩ <;>
          obtain ⟨hx, rfl⟩ := (Multiset.singleton_eq_cons_iff _).1 he.symm <;> rw [hx] at h
        · exfalso
          obtain ⟨m, -, hm, hreg, -⟩ := hab
          obtain ⟨q, hq⟩ := b.isImmersed.1.2.1
          have hq0 := hq 0
          rw [zero_add] at hq0
          have h1 : ∀ z : ℤ, (m : ℝ) * z ≠ 1 ∧ (m : ℝ) * z ≠ -1 := fun z => by
            constructor <;> intro hz
            · have h1 : (m : ℤ) * z = 1 := by exact_mod_cast hz
              have := Int.eq_one_of_mul_eq_one_right (by omega) h1
              omega
            · have h1 : (m : ℤ) * -z = 1 := by
                rw [mul_neg]; exact_mod_cast (by linarith : -((m : ℝ) * z) = 1)
              have := Int.eq_one_of_mul_eq_one_right (by omega) h1
              omega
          have h2 := displacement_regular hreg
          simp only [displacement_mul b.isImmersed.1, hq0, add_sub_cancel_left] at h2
          obtain ⟨e, ⟨h3, -⟩ | ⟨h3, -⟩⟩ := h <;> have h4 := displacement_regular h3
          · rw [h4, h2] at hd
            exact (h1 q.1).1 (by simpa [latticePoint] using hd)
          · simp only [displacement_reverse a.isImmersed.1] at h4
            rw [h4, h2] at hd
            simp [latticePoint] at hd
            exact (h1 q.1).2 (by linarith)
        · have := rank_of_isUnwinding hab
          have := rank_of_isIsomorphic h
          have := a.rank_pos
          omega
    · constructor <;> rintro ⟨x, h, he⟩
      · simpa using congrArg Multiset.card he
      · obtain ⟨hx, -⟩ := (Multiset.singleton_eq_cons_iff _).1 he.symm
        rw [hx] at h
        have h1 := rank_of_isIsomorphic h
        have h2 := e.finrank_eq
        simp only [Module.finrank_prod, Module.finrank_fintype_fun_eq_card, Fintype.card_fin] at h2
        have := a.rank_pos
        have := a'.rank_pos
        omega
  | refl S => rfl
  | symm S T _ ih => exact ih.symm
  | trans S T V _ _ ih ih' => exact ih.trans ih'

/-- For a curve that runs once along a primitive class with a local system of rank one, the
relation is regular homotopy up to reversal. -/
theorem isEquivalent_iff_of_rank_one {c₀ c : DecoratedCurve} (hr : c₀.rank = 1)
    (hd : (c₀.curve 1 - c₀.curve 0).1 = 1) :
    DecoratedCurve.IsEquivalent {c₀} {c} ↔ c₀.IsIsomorphic c := by
  refine ⟨fun h => ?_, isEquivalent_of_isIsomorphic⟩
  obtain ⟨a, ha, hca⟩ := exists_eq_singleton_of_isEquivalent hr hd h
  rwa [Multiset.singleton_inj.1 hca]

/-- So the kinked and the horizontal curve with trivial local systems are not equivalent. -/
theorem kinked_not_isEquivalent :
    ¬ DecoratedCurve.IsEquivalent {kinkedCurve} {horizontal} := fun h =>
  kinked_not_isIsomorphic ((isEquivalent_iff_of_rank_one rfl
    (by simp [kinkedCurve, kinked, Real.sin_two_pi])).1 h)

/-- The curve run backwards, with the inverse automorphism. -/
def reversed (c : DecoratedCurve) : DecoratedCurve where
  curve t := c.curve (-t)
  rank := c.rank
  monodromy := c.monodromy⁻¹
  rank_pos := c.rank_pos
  isImmersed := (isImmersedCurve_reverse c.isImmersed).1

/-- Law. A curve is the same as its reverse with the inverse automorphism. -/
theorem reversed_isIsomorphic (c : DecoratedCurve) : c.IsIsomorphic (reversed c) := by
  refine ⟨LinearEquiv.refl _ _, Or.inr ⟨?_, fun v => ?_⟩⟩
  · simpa [reversed] using isRegularlyHomotopic_refl c.isImmersed
  · exact congrArg (fun Φ : GL (Fin c.rank) (ZMod 2) => Φ.1.mulVec v) (inv_inv c.monodromy).symm

/-- A horizontal curve and the same curve run backwards are one unoriented curve, so they are no
reduced collection. -/
theorem horizontal_reversed_not_reduced :
    ¬ IsReducedCollection ![horizontal, reversed horizontal] := fun h =>
  (h.2 (i := 0) (j := 1) (by decide)).2
    (by simpa [reversed] using isRegularlyHomotopic_refl horizontal.isImmersed)

/-- The horizontal line at height `a`. -/
def level (a t : ℝ) : ℝ × ℝ := (1 / 2 + t, a)

theorem level_isImmersed {a : ℝ} (h0 : 0 < a) (h1 : a < 1) : IsImmersedCurve (level a) := by
  have hd : ∀ t, HasDerivAt (level a) (1, 0) t := fun t =>
    ((hasDerivAt_id t).const_add _).prodMk (hasDerivAt_const t a)
  refine ⟨⟨by unfold level; fun_prop, ⟨(1, 0), fun t => by simp [level, latticePoint]; ring⟩,
    fun t p h => ?_⟩, by unfold level; fun_prop, fun t => by rw [(hd t).deriv]; simp⟩
  have h2 : a = (p.2 : ℝ) := congrArg Prod.snd h
  subst h2
  have h0' : 0 < p.2 := by exact_mod_cast h0
  have h1' : p.2 < 1 := by exact_mod_cast h1
  omega

/-- Two different parallel lines on one side of the puncture are regularly homotopic. -/
theorem level_isRegularlyHomotopic {a b : ℝ} (ha : 0 < a) (ha' : a < 1) (hb : 0 < b)
    (hb' : b < 1) : IsRegularlyHomotopic (level a) (level b) := by
  refine ⟨fun u => level ((1 - u) * a + u * b), 0, by unfold level; fun_prop, ?_,
    fun u hu => level_isImmersed ?_ ?_, by simp, fun t => by simp [level, latticePoint]⟩
  · have hd : ∀ c t, deriv (level c) t = (1, 0) := fun c t => by
      have h : HasDerivAt (level c) (1, 0) t :=
        ((hasDerivAt_id t).const_add _).prodMk (hasDerivAt_const t c)
      exact h.deriv
    simp only [hd]
    exact continuous_const
  · rcases eq_or_lt_of_le hu.1 with h | h
    · subst h; simpa using ha
    · nlinarith [hu.2]
  · rcases eq_or_lt_of_le hu.1 with h | h
    · subst h; simpa using ha'
    · nlinarith [hu.2]

/-- Lifts that differ by a lattice vector give one curve. -/
theorem translate_isRegularlyHomotopic {γ : ℝ → ℝ × ℝ} (h : IsImmersedCurve γ) (q : ℤ × ℤ) :
    IsRegularlyHomotopic γ fun t => γ t + latticePoint q :=
  ⟨fun _ => γ, -q, h.1.1.comp continuous_snd,
    (h.2.1.continuous_deriv (by simp)).comp continuous_snd, fun _ _ => h, rfl,
    fun t => by simp [latticePoint, Prod.ext_iff]⟩

/-- The doubled curve is regularly homotopic to the horizontal curve run twice round. -/
theorem doubled_isRegularlyHomotopic :
    IsRegularlyHomotopic doubled fun t => straight (1, 0) (2 * t) := by
  let F : ℝ → ℝ → ℝ × ℝ := fun u t =>
    (1 / 2 + 2 * t, 1 / 2 + (1 - u) * Real.sin (2 * Real.pi * t) / 8)
  have hd : ∀ u t, HasDerivAt (F u)
      (2, (1 - u) * Real.cos (2 * Real.pi * t) * (Real.pi / 4)) t := fun u t => by
    have hl : HasDerivAt (fun t : ℝ => 2 * Real.pi * t) (2 * Real.pi) t := by
      simpa using (hasDerivAt_id t).const_mul (2 * Real.pi)
    have h : HasDerivAt (F u) (0 + 2 * 1,
        0 + (1 - u) * (Real.cos (2 * Real.pi * t) * (2 * Real.pi)) / 8) t :=
      ((hasDerivAt_const t (1 / 2 : ℝ)).add ((hasDerivAt_id t).const_mul 2)).prodMk
        ((hasDerivAt_const t (1 / 2 : ℝ)).add ((hl.sin.const_mul (1 - u)).div_const 8))
    refine h.congr_deriv ?_
    ext <;> ring
  refine ⟨F, 0, by simp only [F]; fun_prop, ?_, fun u hu => ⟨⟨by simp only [F]; fun_prop,
    ⟨(2, 0), fun t => ?_⟩, fun t p h => ?_⟩, by simp only [F]; fun_prop,
      fun t => by rw [(hd u t).deriv]; simp⟩,
    funext fun t => by simp [F, doubled], fun t => ?_⟩
  · simp only [fun x : ℝ × ℝ => (hd x.1 x.2).deriv]
    fun_prop
  · simp [F, latticePoint, Prod.ext_iff, mul_add, Real.sin_add_two_pi]
    ring
  · have h2 : 1 / 2 + (1 - u) * Real.sin (2 * Real.pi * t) / 8 = (p.2 : ℝ) := congrArg Prod.snd h
    have h3 := Real.sin_le_one (2 * Real.pi * t)
    have h4 := Real.neg_one_le_sin (2 * Real.pi * t)
    have h5 : (0 : ℝ) < p.2 := by nlinarith [hu.1, hu.2]
    have h6 : (p.2 : ℝ) < 1 := by nlinarith [hu.1, hu.2]
    have h5' : 0 < p.2 := by exact_mod_cast h5
    have h6' : p.2 < 1 := by exact_mod_cast h6
    omega
  · simp [F, straight, latticePoint]

/-- The doubled curve is periodic. -/
theorem doubled_isPeriodic : doubledCurve.IsPeriodic :=
  ⟨straight (1, 0), 2, le_rfl, straight_isImmersed _ (Or.inl rfl),
    by simpa [doubledCurve] using doubled_isRegularlyHomotopic⟩

/-- So no reduced collection contains the doubled curve. -/
theorem doubled_not_reduced : ¬ IsReducedCollection fun _ : Fin 1 => doubledCurve := fun h =>
  h.1 0 doubled_isPeriodic

/-- The exchange of two generators. -/
def exchange : GL (Fin 2) (ZMod 2) :=
  ⟨!![0, 1; 1, 0], !![0, 1; 1, 0], by decide +kernel, by decide +kernel⟩

/-- The horizontal curve with two generators exchanged once round. -/
def horizontalExchange : DecoratedCurve :=
  straightCurve (1, 0) (Or.inl rfl) 2 (by norm_num) exchange

/-- The loose component of the twisted interval bundle over the Klein bottle, a curve twice round
the longitude with trivial local system, unwinds to the longitude with two generators exchanged. -/
theorem doubled_isEquivalent : DecoratedCurve.IsEquivalent {doubledCurve} {horizontalExchange} := by
  refine Relation.EqvGen.rel _ _ ⟨0, Or.inl ⟨_, _, Or.inr ⟨2, LinearEquiv.funCongrLeft (ZMod 2)
    (ZMod 2) (Equiv.prodUnique (Fin 2) (Fin 1)).symm, le_rfl, ?_, ?_⟩, rfl, rfl⟩⟩
  · simpa [horizontalExchange, straightCurve, doubledCurve] using doubled_isRegularlyHomotopic
  · show ∀ v : Fin 2 × Fin 1 → ZMod 2, _
    decide +kernel

/-- Two local systems on one curve are no reduced collection, isomorphic or not. -/
theorem horizontal_exchange_not_reduced :
    ¬ IsReducedCollection ![horizontal, horizontalExchange] := fun h =>
  (h.2 (i := 0) (j := 1) (by decide)).1 (isRegularlyHomotopic_refl horizontal.isImmersed)

/-- Law. Two copies of one curve are, as a collection, that curve with the direct sum of the two
local systems. -/
theorem horizontal_join :
    DecoratedCurve.IsEquivalent {horizontal, horizontal}
      {straightCurve (1, 0) (Or.inl rfl) 2 (by norm_num) 1} := by
  refine Relation.EqvGen.rel _ _ ⟨0, Or.inr ⟨horizontal, horizontal,
    straightCurve (1, 0) (Or.inl rfl) 2 (by norm_num) 1,
    ⟨isRegularlyHomotopic_refl horizontal.isImmersed,
      isRegularlyHomotopic_refl horizontal.isImmersed,
      (LinearEquiv.sumArrowLequivProdArrow (Fin 1) (Fin 1) (ZMod 2) (ZMod 2)).symm.trans
        (LinearEquiv.funCongrLeft (ZMod 2) (ZMod 2)
          ((finSumFinEquiv (m := 1) (n := 1)).symm : Fin 2 ≃ Fin 1 ⊕ Fin 1)), fun u v => ?_⟩,
    rfl, rfl⟩⟩
  revert u v
  show ∀ u v : Fin 1 → ZMod 2, _
  decide +kernel

/-- Joined curves have to be regularly homotopic: a kinked and a horizontal curve are not two
horizontal ones, although all of them are freely homotopic. -/
theorem kinked_horizontal_not_isEquivalent :
    ¬ DecoratedCurve.IsEquivalent {kinkedCurve, horizontal} {horizontal, horizontal} :=
  CurvePosition.not_isEquivalent_of_isFreelyHomotopic kinked_isImmersed.2
    kinked_not_isRegularlyHomotopic ⟨fun _ => 0, contDiff_const, fun t => ⟨1, one_pos,
      (deriv_straight t).trans (by simp [RegularHomotopy.rotate])⟩, fun t => by simp⟩ {horizontal}

/-- The small circle with two generators exchanged once round. -/
def smallExchange : DecoratedCurve :=
  ⟨smallCircle, 2, exchange, two_pos, smallCircle_isImmersed⟩

/-- Unwinding needs a regular homotopy: the small circle is freely homotopic to itself run twice
round, but it is not the same as the small circle with two generators exchanged. -/
theorem smallCurve_not_isEquivalent_exchange :
    ¬ DecoratedCurve.IsEquivalent {smallCurve} {smallExchange} := fun h => by
  have h1 := CurvePosition.hasTurning_circle (1 / 2, 1 / 2) (r := 1 / 8) (by norm_num)
  simp only [one_div_mul_eq_div] at h1
  exact absurd (CurvePosition.rank_eq_of_isEquivalent h
    (isRegularlyHomotopic_refl smallCircle_isImmersed) fun h0 =>
      zero_ne_one (RegularHomotopy.hasTurning_unique h0 h1)) (by decide)

/-- The number of vectors of the local system that once round the curve leaves fixed. -/
def fixedCount (c : DecoratedCurve) : ℕ :=
  Nat.card {v : Fin c.rank → ZMod 2 //
    (c.monodromy : Matrix (Fin c.rank) (Fin c.rank) (ZMod 2)).mulVec v = v}

/-- An invariant. Equivalent collections have the same product of the numbers of fixed vectors:
conjugation, inversion and unwinding keep the number and a direct sum multiplies it. -/
theorem fixedCount_prod_of_isEquivalent {S T : Multiset DecoratedCurve}
    (h : DecoratedCurve.IsEquivalent S T) :
    (S.map fixedCount).prod = (T.map fixedCount).prod := by
  induction h with
  | rel S T hST =>
    obtain ⟨U, ⟨c, c', h, rfl, rfl⟩ | ⟨c₁, c₂, c, ⟨-, -, e, he⟩, rfl, rfl⟩⟩ := hST
    · simp only [Multiset.map_cons, Multiset.prod_cons]
      congr 1
      rcases h with ⟨e, ⟨-, he⟩ | ⟨-, he⟩⟩ | ⟨m, e, hm, -, he⟩
      · refine Nat.card_congr (e.toEquiv.subtypeEquiv fun v => ?_)
        simp only [LinearEquiv.coe_toEquiv, ← he, EmbeddingLike.apply_eq_iff_eq]
      · refine Nat.card_congr (e.toEquiv.subtypeEquiv fun v => ?_)
        simp only [LinearEquiv.coe_toEquiv]
        rw [← e.injective.eq_iff, he]
        constructor <;> intro hv <;> conv_lhs => rw [← hv]
        · simp [Matrix.mulVec_mulVec]
        · simp [Matrix.mulVec_mulVec]
      · let U := unwoundMonodromy m (c.monodromy : Matrix (Fin c.rank) (Fin c.rank) (ZMod 2))
        have : NeZero m := ⟨by omega⟩
        have hU : ∀ v x, U.mulVec v x = if (x.1 : ℕ) = 0 then
            (c.monodromy : Matrix (Fin c.rank) (Fin c.rank) (ZMod 2)).mulVec
              (fun p => v (⟨m - 1, by omega⟩, p)) x.2
            else v (⟨x.1 - 1, by omega⟩, x.2) := fun v x => by
          rw [Matrix.mulVec, dotProduct, Fintype.sum_prod_type]
          split_ifs with hx
          · rw [Finset.sum_eq_single (⟨m - 1, by omega⟩ : Fin m) (fun j _ hj => ?_) (by simp)]
            · refine Finset.sum_congr rfl fun p _ => ?_
              simp [U, unwoundMonodromy, hx, show m - 1 + 1 = m by omega, show 0 ≠ m by omega]
            · have : (j : ℕ) + 1 ≠ m := fun hh => hj (Fin.ext (by simp only; omega))
              simp [U, unwoundMonodromy, hx, this]
          · rw [Finset.sum_eq_single (⟨x.1 - 1, by omega⟩ : Fin m) (fun j _ hj => ?_) (by simp)]
            · rw [Finset.sum_eq_single x.2 (fun p _ hp => ?_) (by simp)]
              · simp [U, unwoundMonodromy, show (x.1 : ℕ) - 1 + 1 = x.1 by omega]
              · simp [U, unwoundMonodromy, show (x.1 : ℕ) - 1 + 1 = x.1 by omega,
                  Matrix.one_apply_ne (Ne.symm hp)]
            · have : (x.1 : ℕ) ≠ j + 1 := fun hh => hj (Fin.ext (by simp only; omega))
              simp [U, unwoundMonodromy, hx, this]
        have hconst : ∀ v, U.mulVec v = v → ∀ j p, v (j, p) = v (0, p) := fun v hv j p => by
          obtain ⟨j, hj⟩ := j
          induction j with
          | zero => rfl
          | succ j ih =>
            rw [← ih (by omega)]
            have := congrFun hv (⟨j + 1, hj⟩, p)
            simpa [hU] using this.symm
        have h1 : Nat.card {w : Fin c.rank → ZMod 2 //
            (c.monodromy : Matrix (Fin c.rank) (Fin c.rank) (ZMod 2)).mulVec w = w} =
            Nat.card {v // U.mulVec v = v} := by
          refine Nat.card_congr
            { toFun := fun w => ⟨fun x => w.1 x.2, funext fun x => ?_⟩
              invFun := fun v => ⟨fun p => v.1 (0, p), funext fun p => ?_⟩
              left_inv := fun w => rfl
              right_inv := fun v => Subtype.ext (funext fun x => (hconst v.1 v.2 x.1 x.2).symm) }
          · rw [hU]
            split_ifs
            · exact congrFun w.2 x.2
            · rfl
          · have := congrFun v.2 (0, p)
            rw [hU, if_pos (Fin.val_zero m)] at this
            simpa only [hconst v.1 v.2 ⟨m - 1, by omega⟩] using this
        rw [fixedCount, h1]
        refine Nat.card_congr (e.toEquiv.subtypeEquiv fun v => ?_)
        simp only [LinearEquiv.coe_toEquiv, U, ← he, EmbeddingLike.apply_eq_iff_eq]
    · simp only [Multiset.map_cons, Multiset.prod_cons, ← mul_assoc]
      congr 1
      rw [fixedCount, fixedCount, fixedCount, ← Nat.card_prod]
      refine Nat.card_congr (Equiv.subtypeProdEquivProd.symm.trans
        (e.toEquiv.subtypeEquiv fun x => ?_))
      simp only [LinearEquiv.coe_toEquiv, ← he, EmbeddingLike.apply_eq_iff_eq, Prod.ext_iff]
  | refl S => rfl
  | symm S T _ ih => exact ih.symm
  | trans S T V _ _ ih ih' => exact ih.trans ih'

/-- A non-example: on one curve the trivial system of rank two is not the exchange of two
generators. -/
theorem straight_trivial_not_isEquivalent_exchange :
    ¬ DecoratedCurve.IsEquivalent {straightCurve (1, 0) (Or.inl rfl) 2 (by norm_num) 1}
      {horizontalExchange} := fun h => by
  have h' := fixedCount_prod_of_isEquivalent h
  simp only [Multiset.map_singleton, Multiset.prod_singleton, fixedCount,
    Nat.card_eq_fintype_card] at h'
  revert h'
  show Fintype.card {v : Fin 2 → ZMod 2 // (1 : Matrix (Fin 2) (Fin 2) (ZMod 2)).mulVec v = v} =
    Fintype.card {v : Fin 2 → ZMod 2 //
      (!![0, 1; 1, 0] : Matrix (Fin 2) (Fin 2) (ZMod 2)).mulVec v = v} → False
  decide +kernel

/-- The horizontal curve run `n` times round. -/
def multiple (n : ℕ) (t : ℝ) : ℝ × ℝ := (n * t, 1 / 2)

theorem multiple_isImmersed {n : ℕ} (hn : n ≠ 0) : IsImmersedCurve (multiple n) := by
  refine ⟨⟨by unfold multiple; fun_prop, ⟨(n, 0), fun t => ?_⟩, fun t p h => ?_⟩,
    by unfold multiple; fun_prop, fun t => ?_⟩
  · simp [multiple, latticePoint]; ring
  · have h2 : (1 / 2 : ℝ) = (p.2 : ℝ) := congrArg Prod.snd h
    have : (2 * p.2 : ℤ) = 1 := by exact_mod_cast (by linarith : (2 : ℝ) * p.2 = 1)
    omega
  · have h : HasDerivAt (multiple n) ((n : ℝ) * 1, 0) t :=
      ((hasDerivAt_id t).const_mul (n : ℝ)).prodMk (hasDerivAt_const t _)
    rw [h.deriv]
    simpa using hn

/-- An automorphism of rank three and order seven, the companion matrix of `x³ + x + 1`: it is
similar neither to its inverse nor to the identity. -/
def companion : GL (Fin 3) (ZMod 2) :=
  ⟨!![0, 0, 1; 1, 0, 1; 0, 1, 0], !![1, 1, 0; 0, 0, 1; 1, 0, 0], by decide +kernel,
    by decide +kernel⟩

/-- The curve twice round the longitude with that automorphism. -/
def twiceCompanion : DecoratedCurve :=
  ⟨multiple 2, 3, companion, three_pos, multiple_isImmersed two_ne_zero⟩

/-- The automorphism of two copies of a local system of rank three that carries the first to the
second and the second to the first by `A`. -/
def onPairs (A : GL (Fin 3) (ZMod 2)) : GL (Fin (3 + 3)) (ZMod 2) :=
  Units.map (Matrix.reindexAlgEquiv (ZMod 2) (ZMod 2) finSumFinEquiv).toMonoidHom
    ⟨Matrix.fromBlocks 0 A.1 1 0, Matrix.fromBlocks 0 1 A⁻¹.1 0,
      by simp [Matrix.fromBlocks_multiply], by simp [Matrix.fromBlocks_multiply]⟩

/-- The longitude with that automorphism. -/
def oncePairs (A : GL (Fin 3) (ZMod 2)) : DecoratedCurve :=
  ⟨multiple 1, 3 + 3, onPairs A, by norm_num, multiple_isImmersed one_ne_zero⟩

/-- Twice round the longitude with an automorphism is once round with two copies of the local system
and the automorphism on the second step. -/
theorem twiceCompanion_isEquivalent :
    DecoratedCurve.IsEquivalent {twiceCompanion} {oncePairs companion} := by
  refine Relation.EqvGen.rel _ _ ⟨0, Or.inl ⟨_, _, Or.inr ⟨2, LinearEquiv.funCongrLeft (ZMod 2)
    (ZMod 2) (finProdFinEquiv (m := 2) (n := 3)).symm, le_rfl, ?_, ?_⟩, rfl, rfl⟩⟩
  · have e : (fun t => (oncePairs companion).curve ((2 : ℕ) * t)) = multiple 2 :=
      funext fun t => by simp [oncePairs, multiple]
    rw [e]
    exact isRegularlyHomotopic_refl twiceCompanion.isImmersed
  · show ∀ v : Fin 2 × Fin 3 → ZMod 2, _
    decide +kernel

/-- The cyclic permutation of three generators. -/
def threeCycle : GL (Fin 3) (ZMod 2) :=
  ⟨!![0, 0, 1; 1, 0, 0; 0, 1, 0], !![0, 1, 0; 0, 0, 1; 1, 0, 0], by decide +kernel,
    by decide +kernel⟩

/-- The curve three times round the longitude with trivial local system. -/
def thrice : DecoratedCurve :=
  ⟨multiple 3, 1, 1, one_pos, multiple_isImmersed three_ne_zero⟩

/-- The longitude with three generators permuted cyclically once round. -/
def onceCycle : DecoratedCurve :=
  ⟨multiple 1, 3, threeCycle, three_pos, multiple_isImmersed one_ne_zero⟩

theorem thrice_isRegularlyHomotopic :
    IsRegularlyHomotopic thrice.curve fun t => onceCycle.curve ((3 : ℕ) * t) := by
  have e : (fun t => onceCycle.curve ((3 : ℕ) * t)) = multiple 3 :=
    funext fun t => by simp [onceCycle, multiple]
  rw [e]
  exact isRegularlyHomotopic_refl thrice.isImmersed

/-- Curves are unwound from any number of turns: three times round the longitude is once round with
three generators permuted cyclically. -/
theorem thrice_isEquivalent : DecoratedCurve.IsEquivalent {thrice} {onceCycle} := by
  refine Relation.EqvGen.rel _ _ ⟨0, Or.inl ⟨_, _, Or.inr ⟨3, LinearEquiv.funCongrLeft (ZMod 2)
    (ZMod 2) (Equiv.prodUnique (Fin 3) (Fin 1)).symm, by norm_num, thrice_isRegularlyHomotopic, ?_⟩,
    rfl, rfl⟩⟩
  show ∀ v : Fin 3 × Fin 1 → ZMod 2, _
  decide +kernel

/-- The curve three times round the longitude is periodic. -/
theorem thrice_isPeriodic : thrice.IsPeriodic :=
  ⟨onceCycle.curve, 3, by norm_num, onceCycle.isImmersed, thrice_isRegularlyHomotopic⟩

/-- With `companion` and with its inverse the automorphisms of pairs are not similar: only for the
first is the sixth power the square plus one. -/
theorem onPairs_not_similar (Λ : (Fin (3 + 3) → ZMod 2) ≃ₗ[ZMod 2] (Fin (3 + 3) → ZMod 2))
    (h : ∀ v, Λ ((onPairs companion).1.mulVec v) = (onPairs companion⁻¹).1.mulVec (Λ v)) :
    False := by
  have hpow : ∀ (n : ℕ) v, Λ ((onPairs companion ^ n).1.mulVec v) =
      (onPairs companion⁻¹ ^ n).1.mulVec (Λ v) := fun n => by
    induction n with
    | zero => simp
    | succ n ih =>
      intro v
      rw [pow_succ', pow_succ', Units.val_mul, Units.val_mul, ← Matrix.mulVec_mulVec, h, ih,
        Matrix.mulVec_mulVec]
  have hA : ∀ v, (onPairs companion ^ 6).1.mulVec v = (onPairs companion ^ 2).1.mulVec v + v := by
    decide +kernel
  obtain ⟨v, hv⟩ := Λ.surjective (Pi.single 0 1)
  have h' := congrArg Λ (hA v)
  rw [map_add, hpow, hpow, hv] at h'
  revert h'
  decide +kernel

/-- A non-example: it is not once round with the inverse on the second step. -/
theorem twiceCompanion_not_isEquivalent_inv :
    ¬ DecoratedCurve.IsEquivalent {twiceCompanion} {oncePairs companion⁻¹} := fun h => by
  have hp : ∀ A, ¬ (oncePairs A).IsProperPower := fun A ⟨δ, n, hn, hδ, hh⟩ =>
    isPrimitive_of_displacement (1, 0) (Or.inl rfl) (by simp [oncePairs, multiple, latticePoint])
      δ n hn hδ.1 hh
  obtain ⟨Λ, ⟨-, hΛ⟩ | ⟨hr, -⟩⟩ := CurveUniqueness.exists_conj_of_isEquivalent (hp companion)
    (hp companion⁻¹) (.trans _ _ _ (.symm _ _ twiceCompanion_isEquivalent) h)
  · exact onPairs_not_similar Λ hΛ
  · have := displacement_eq hr
    norm_num [oncePairs, multiple] at this

end Laws

section TypeDStructures

/-- Relabelling the generators gives a homotopy equivalent structure. -/
theorem isHomotopyEquivalent_of_equiv {G G' : Type*} [Fintype G] [DecidableEq G] [Fintype G']
    [DecidableEq G'] {N : TypeD G} {N' : TypeD G'} (e : G ≃ G')
    (hi : ∀ x, N'.idem (e x) = N.idem x) (hδ : ∀ x y, N'.δ (e x) (e y) = N.δ x y) :
    N.IsHomotopyEquivalent N' := by
  let f : Matrix G G' TorusAlgebra := fun x y => if e x = y then ι (N.idem x) else 0
  let g : Matrix G' G TorusAlgebra := fun y x => if e x = y then ι (N.idem x) else 0
  have hu : ∀ i : ZMod 2, ι i * ι i = (ι i : TorusAlgebra) := TypeDTest.ι_mul_self
  have hl : ∀ x y, ι (N.idem x) * N.δ x y = N.δ x y := fun x y => by
    rw [← N.idem_mul_δ_mul_idem x y, ← mul_assoc, ← mul_assoc, hu]
  have hr : ∀ x y, N.δ x y * ι (N.idem y) = N.δ x y := fun x y => by
    rw [← N.idem_mul_δ_mul_idem x y, mul_assoc, hu]
  have hfN : ∀ x y, (f * N'.δ) x (e y) = N.δ x y := fun x y => by
    rw [Matrix.mul_apply, Finset.sum_eq_single (e x)]
    · simp [f, hδ, hl]
    · intro b _ hb; simp [f, Ne.symm hb]
    · simp
  have hNf : ∀ x y, (N.δ * f) x (e y) = N.δ x y := fun x y => by
    rw [Matrix.mul_apply, Finset.sum_eq_single y]
    · simp [f, hr]
    · intro b _ hb; simp [f, e.injective.ne hb]
    · simp
  have hgN : ∀ x y, (g * N.δ) (e x) y = N.δ x y := fun x y => by
    rw [Matrix.mul_apply, Finset.sum_eq_single x]
    · simp [g, hl]
    · intro b _ hb; simp [g, e.injective.ne hb]
    · simp
  have hNg : ∀ x y, (N'.δ * g) (e x) y = N.δ x y := fun x y => by
    rw [Matrix.mul_apply, Finset.sum_eq_single (e y)]
    · simp [g, hδ, hr]
    · intro b _ hb; simp [g, Ne.symm hb]
    · simp
  refine ⟨f, g, 0, 0, fun x y => ?_, fun y x => ?_, fun _ _ => by simp, fun _ _ => by simp,
    ?_, ?_, ?_, ?_⟩
  · by_cases h : e x = y
    · subst h; simp [f, hi, hu]
    · simp [f, h]
  · by_cases h : e x = y
    · subst h; simp [g, hi, hu]
    · simp [g, h]
  · refine Matrix.ext fun x y => ?_
    obtain ⟨y, rfl⟩ := e.surjective y
    rw [Matrix.add_apply, hNf, hfN]
    exact congrFun (congrFun (TypeDTest.add_self_matrix N.δ) x) y
  · refine Matrix.ext fun x y => ?_
    obtain ⟨x, rfl⟩ := e.surjective x
    rw [Matrix.add_apply, hNg, hgN]
    exact congrFun (congrFun (TypeDTest.add_self_matrix N.δ) x) y
  · refine Matrix.ext fun x y => ?_
    simp only [Matrix.mul_zero, Matrix.zero_mul, add_zero]
    rw [Matrix.mul_apply, Finset.sum_eq_single (e x)]
    · by_cases h : x = y
      · subst h; simp [f, g, TypeD.idMatrix, hu]
      · simp [f, g, TypeD.idMatrix, h, Ne.symm h]
    · intro b _ hb; simp [f, Ne.symm hb]
    · simp
  · refine Matrix.ext fun x y => ?_
    obtain ⟨x, rfl⟩ := e.surjective x
    obtain ⟨y, rfl⟩ := e.surjective y
    simp only [Matrix.mul_zero, Matrix.zero_mul, add_zero]
    rw [Matrix.mul_apply, Finset.sum_eq_single x]
    · by_cases h : x = y
      · subst h; simp [f, g, TypeD.idMatrix, hu, hi]
      · simp [f, g, TypeD.idMatrix, h]
    · intro b _ hb; simp [g, e.injective.ne hb]
    · simp

/-- The exterior of the right-hand trefoil in the framing by meridian and longitude, seven
generators as in the decorated graph of p.13. -/
def trefoil : TypeD (Fin 7) where
  idem := ![0, 1, 0, 1, 0, 1, 1]
  δ := !![0, ρ {1, 2, 3}, 0, 0, 0, 0, ρ {3};
    0, 0, 0, 0, 0, 0, 0;
    0, ρ {1}, 0, ρ {3}, 0, 0, 0;
    0, 0, 0, 0, ρ {2}, 0, 0;
    0, 0, 0, 0, 0, ρ {1}, 0;
    0, 0, 0, 0, 0, 0, 0;
    0, 0, 0, 0, 0, ρ {2, 3}, 0]
  idem_mul_δ_mul_idem x y := by fin_cases x <;> fin_cases y <;> decide +kernel
  δ_mul_δ := by decide +kernel

/-- The steps of the trefoil's curve, from the first vertex of the graph. -/
def trefoilWord : Fin 7 → ZMod 4 := ![1, 2, 3, 2, 1, 0, 0]

theorem trefoilWord_isReduced : IsReducedWord (k := 6) trefoilWord := by
  unfold IsReducedWord
  decide +kernel

/-- The arcs of the trefoil's curve read off its decorated graph. -/
theorem trefoil_arrows : ∀ i j : Fin 7,
    wordArrows (k := 6) (n := 1) trefoilWord 1 (i, 0) (j, 0) = trefoil.δ i j := by
  intro i j
  fin_cases i <;> fin_cases j <;> decide +kernel

/-- The immersed curve of the trefoil exterior. -/
def trefoilCurve : DecoratedCurve :=
  ⟨roundedCurve (k := 6) trefoilWord, 1, 1, one_pos,
    isImmersedCurve_roundedCurve _ trefoilWord_isReduced⟩

/-- Example of the source: the immersed curve of the trefoil exterior has the type D structure of
that exterior. -/
theorem trefoil_isTypeDOfCurves :
    IsTypeDOfCurves trefoil (fun _ : Fin 1 => trefoilCurve) (Homeomorph.refl (ℝ × ℝ)) := by
  let G := (c : Fin 1) × (Fin (6 + 1) × Fin trefoilCurve.rank)
  let e : Fin 7 ≃ G :=
    { toFun := fun i => ⟨0, (i, ⟨0, one_pos⟩)⟩
      invFun := fun x => x.2.1
      left_inv := fun i => rfl
      right_inv := fun x => by
        rcases x with ⟨c, i, b⟩
        obtain rfl : c = 0 := Subsingleton.elim _ _
        obtain rfl : b = ⟨0, one_pos⟩ := Fin.ext (Nat.lt_one_iff.1 b.isLt)
        rfl }
  let δ' : Matrix G G TorusAlgebra :=
    Matrix.blockDiagonal' fun _ : Fin 1 => wordArrows (k := 6) trefoilWord trefoilCurve.monodromy
  have hδ : ∀ x y, δ' x y = trefoil.δ (e.symm x) (e.symm y) := fun x y => by
    obtain ⟨i, rfl⟩ := e.surjective x
    obtain ⟨j, rfl⟩ := e.surjective y
    rw [e.symm_apply_apply, e.symm_apply_apply, ← trefoil_arrows]
    exact Matrix.blockDiagonal'_apply_eq _ _ _ _
  have hid : ∀ i : Fin 7, trefoil.idem i = ((trefoilWord i).val : ZMod 2) + 1 := by decide +kernel
  refine ⟨torusChange_examples.1, fun _ => 6, fun _ => trefoilWord,
    ⟨fun x => trefoil.idem (e.symm x), δ', fun x y => by
      rw [hδ]; exact trefoil.idem_mul_δ_mul_idem _ _,
      Matrix.ext fun x y => by
        rw [Matrix.mul_apply, ← e.sum_comp]
        simp only [hδ, e.symm_apply_apply]
        have h := congrFun (congrFun trefoil.δ_mul_δ (e.symm x)) (e.symm y)
        rw [Matrix.mul_apply] at h
        exact h⟩,
    fun _ => ⟨trefoilWord_isReduced,
      isFreelyHomotopic_roundedCurve _ trefoilWord_isReduced⟩, fun x => ?_, rfl, ?_⟩
  · show trefoil.idem (e.symm x) = _
    rw [hid]
    rfl
  · exact isHomotopyEquivalent_of_equiv e (fun x => by simp) fun x y => by
      show δ' (e x) (e y) = _
      rw [hδ, e.symm_apply_apply, e.symm_apply_apply]

/-- The exterior of the figure eight knot in the framing by meridian and longitude: one loop
`ρ₁₂` and a square of four generators in `ι₀` joined by chains through four generators in `ι₁`. -/
def figureEight : TypeD (Fin 9) where
  idem := ![0, 1, 0, 1, 0, 1, 0, 1, 0]
  δ := !![0, ρ {1}, 0, 0, 0, 0, 0, ρ {3}, 0;
    0, 0, 0, 0, 0, 0, 0, 0, 0;
    0, ρ {1, 2, 3}, 0, ρ {3}, 0, 0, 0, 0, 0;
    0, 0, 0, 0, ρ {2}, 0, 0, 0, 0;
    0, 0, 0, 0, 0, ρ {1, 2, 3}, 0, 0, 0;
    0, 0, 0, 0, 0, 0, 0, 0, 0;
    0, 0, 0, 0, 0, ρ {1}, 0, 0, 0;
    0, 0, 0, 0, 0, 0, ρ {2}, 0, 0;
    0, 0, 0, 0, 0, 0, 0, 0, ρ {1, 2}]
  idem_mul_δ_mul_idem x y := by fin_cases x <;> fin_cases y <;> decide +kernel
  δ_mul_δ := by decide +kernel

/-- The steps of the component that encloses two punctures. -/
def eightWord : Fin 8 → ZMod 4 := ![1, 0, 3, 2, 1, 2, 3, 0]

theorem eightWord_isReduced : IsReducedWord (k := 7) eightWord := by
  unfold IsReducedWord
  decide +kernel

/-- The component of the figure eight invariant that encloses two punctures. -/
def eightCurve : DecoratedCurve :=
  ⟨roundedCurve (k := 7) eightWord, 1, 1, one_pos,
    isImmersedCurve_roundedCurve _ eightWord_isReduced⟩

/-- The generators of the two components, in the order of the nine generators of the exterior. -/
def eightIndex (i : Fin 9) :
    (c : Fin 2) × (Fin (![7, 0] c + 1) × Fin (![eightCurve, horizontal] c).rank) :=
  if h : (i : ℕ) < 8 then ⟨0, (⟨i, h⟩, ⟨0, (![eightCurve, horizontal] 0).rank_pos⟩)⟩
  else ⟨1, (⟨0, Nat.succ_pos _⟩, ⟨0, (![eightCurve, horizontal] 1).rank_pos⟩)⟩

theorem eightIndex_bijective : Function.Bijective eightIndex := by
  refine ⟨fun i j h => ?_, fun x => ?_⟩
  · revert h
    fin_cases i <;> fin_cases j <;> decide +kernel
  · rcases x with ⟨c, i, b⟩
    fin_cases c
    · revert i b; decide +kernel
    · revert i b; decide +kernel

/-- The arrows of the two components are those of the exterior. -/
theorem eight_arrows : ∀ i j : Fin 9,
    Matrix.blockDiagonal' (fun c : Fin 2 => wordArrows
        ((Fin.cases eightWord fun _ _ => 3 : ∀ c : Fin 2, Fin (![7, 0] c + 1) → ZMod 4) c)
        (![eightCurve, horizontal] c).monodromy) (eightIndex i) (eightIndex j) =
      figureEight.δ i j := by
  intro i j
  fin_cases i <;> fin_cases j <;> decide +kernel

/-- The idempotents of the two components are those of the exterior. -/
theorem eight_idem : ∀ i : Fin 9, figureEight.idem i =
    (((Fin.cases eightWord fun _ _ => 3 : ∀ c : Fin 2, Fin (![7, 0] c + 1) → ZMod 4)
      (eightIndex i).1 (eightIndex i).2.1).val : ZMod 2) + 1 := by
  decide +kernel

/-- Example of the source: the pair of curves of the figure eight exterior has the type D
structure of that exterior. -/
theorem figureEight_isTypeDOfCurves :
    IsTypeDOfCurves figureEight ![eightCurve, horizontal] (Homeomorph.refl (ℝ × ℝ)) := by
  let k : Fin 2 → ℕ := ![7, 0]
  let w : ∀ c, Fin (k c + 1) → ZMod 4 := Fin.cases eightWord fun _ _ => 3
  let G := (c : Fin 2) × (Fin (k c + 1) × Fin (![eightCurve, horizontal] c).rank)
  let e : Fin 9 ≃ G := Equiv.ofBijective eightIndex eightIndex_bijective
  let δ' : Matrix G G TorusAlgebra :=
    Matrix.blockDiagonal' fun c => wordArrows (w c) (![eightCurve, horizontal] c).monodromy
  have hδ : ∀ i j, δ' (e i) (e j) = figureEight.δ i j := eight_arrows
  refine ⟨torusChange_examples.1, k, w,
    ⟨fun x => figureEight.idem (e.symm x), δ', fun x y => ?_, Matrix.ext fun x y => ?_⟩,
    fun c => ?_, fun x => ?_, rfl,
    isHomotopyEquivalent_of_equiv e (fun i => by simp) fun i j => hδ i j⟩
  · obtain ⟨i, rfl⟩ := e.surjective x
    obtain ⟨j, rfl⟩ := e.surjective y
    rw [hδ, e.symm_apply_apply, e.symm_apply_apply]
    exact figureEight.idem_mul_δ_mul_idem i j
  · obtain ⟨i, rfl⟩ := e.surjective x
    obtain ⟨j, rfl⟩ := e.surjective y
    rw [Matrix.mul_apply, ← e.sum_comp]
    simp only [hδ]
    have h := congrFun (congrFun figureEight.δ_mul_δ i) j
    rw [Matrix.mul_apply] at h
    exact h
  · fin_cases c
    · exact ⟨eightWord_isReduced, isFreelyHomotopic_roundedCurve _ eightWord_isReduced⟩
    · refine ⟨fun _ => (by decide +kernel : (3 : ZMod 4) ≠ 3 + 2),
        fun _ => horizontal.curve, 0, horizontal.isImmersed.1.1.comp continuous_snd,
        fun _ _ => horizontal.isImmersed.1.2, rfl, fun t => ?_⟩
      show horizontal.curve t = wordCurve (k := 0) (fun _ => 3) t + latticePoint 0
      simp [horizontal, straightCurve, straight, wordCurve, wordVertex, stepVector, latticePoint,
        Prod.ext_iff, show (3 : ZMod 4) ≠ 0 by decide, show (3 : ZMod 4) ≠ 1 by decide,
        show (3 : ZMod 4) ≠ 2 by decide]
      linarith [Int.floor_add_fract t]
  · obtain ⟨i, rfl⟩ := e.surjective x
    show figureEight.idem (e.symm (e i)) = _
    rw [e.symm_apply_apply]
    exact eight_idem i

/-- The loose component of the twisted interval bundle over the Klein bottle: two generators in
`ι₀`, each sent to the other by `ρ₁₂`. -/
def loose : TypeD (Fin 2) where
  idem := ![0, 0]
  δ := !![0, ρ {1, 2}; ρ {1, 2}, 0]
  idem_mul_δ_mul_idem x y := by fin_cases x <;> fin_cases y <;> decide +kernel
  δ_mul_δ := by decide +kernel

/-- Law. Unwinding does not change the type D structure: the loose component is the structure of
the curve twice round with trivial local system and of the longitude with two generators
exchanged. -/
theorem loose_isTypeDOfCurves :
    IsTypeDOfCurves loose (fun _ : Fin 1 => doubledCurve) (Homeomorph.refl (ℝ × ℝ)) ∧
      IsTypeDOfCurves loose (fun _ : Fin 1 => horizontalExchange)
        (Homeomorph.refl (ℝ × ℝ)) := by
  have key : ∀ (c : DecoratedCurve) (k : ℕ) (w : Fin (k + 1) → ZMod 4)
      (e : Fin 2 ≃ (_ : Fin 1) × (Fin (k + 1) × Fin c.rank)),
      IsReducedWord w → IsFreelyHomotopic c.curve (wordCurve w) →
      (∀ i, ((w (e i).2.1).val : ZMod 2) + 1 = 0) →
      (∀ i j, wordArrows w c.monodromy (e i).2 (e j).2 = loose.δ i j) →
      IsTypeDOfCurves loose (fun _ : Fin 1 => c) (Homeomorph.refl (ℝ × ℝ)) := by
    intro c k w e hw hc hi hd
    let δ' : Matrix ((_ : Fin 1) × (Fin (k + 1) × Fin c.rank))
        ((_ : Fin 1) × (Fin (k + 1) × Fin c.rank)) TorusAlgebra :=
      Matrix.blockDiagonal' fun _ : Fin 1 => wordArrows w c.monodromy
    have hδ : ∀ i j, δ' (e i) (e j) = loose.δ i j := fun i j => by
      rw [← hd i j]
      obtain ⟨a, x⟩ := e i
      obtain ⟨b, y⟩ := e j
      obtain rfl : a = b := Subsingleton.elim _ _
      exact Matrix.blockDiagonal'_apply_eq _ _ _ _
    refine ⟨torusChange_examples.1, fun _ => k, fun _ => w,
      ⟨fun x => loose.idem (e.symm x), δ', fun x y => ?_, Matrix.ext fun x y => ?_⟩,
      fun _ => ⟨hw, hc⟩, fun x => ?_, rfl,
      isHomotopyEquivalent_of_equiv e (fun i => by simp) fun i j => hδ i j⟩
    · obtain ⟨i, rfl⟩ := e.surjective x
      obtain ⟨j, rfl⟩ := e.surjective y
      rw [hδ, e.symm_apply_apply, e.symm_apply_apply]
      exact loose.idem_mul_δ_mul_idem i j
    · obtain ⟨i, rfl⟩ := e.surjective x
      obtain ⟨j, rfl⟩ := e.surjective y
      rw [Matrix.mul_apply, ← e.sum_comp]
      simp only [hδ]
      have h := congrFun (congrFun loose.δ_mul_δ i) j
      rw [Matrix.mul_apply] at h
      exact h
    · obtain ⟨i, rfl⟩ := e.surjective x
      show loose.idem (e.symm (e i)) = _
      rw [e.symm_apply_apply, hi]
      fin_cases i <;> rfl
  constructor
  · refine key doubledCurve 1 ![3, 3]
      { toFun := fun i => ⟨0, (i, ⟨0, one_pos⟩)⟩
        invFun := fun x => x.2.1
        left_inv := fun i => rfl
        right_inv := fun x => by
          rcases x with ⟨c, i, b⟩
          obtain rfl : c = 0 := Subsingleton.elim _ _
          obtain rfl : b = ⟨0, one_pos⟩ := Fin.ext (Nat.lt_one_iff.1 b.isLt)
          rfl } (by unfold IsReducedWord; decide +kernel) ?_ (by decide +kernel)
      (fun i j => by fin_cases i <;> fin_cases j <;> decide +kernel)
    obtain ⟨F, p, hF, hc, h0, h1⟩ := doubled_isImmersed.2
    refine ⟨F, p, hF, hc, h0, fun t => ?_⟩
    rw [h1]
    congr 1
    have hu : stepVector 3 = (1, 0) := by
      simp [stepVector, show (3 : ZMod 4) ≠ 0 by decide, show (3 : ZMod 4) ≠ 1 by decide,
        show (3 : ZMod 4) ≠ 2 by decide]
    have hv : ∀ j : ℤ, wordVertex (k := 1) ![3, 3] j = (1 / 2 + (j : ℝ), 1 / 2) := fun j => by
      have hj : j = 2 * (j / 2) + j % 2 := by omega
      have hj' : (j : ℝ) = 2 * ((j / 2 : ℤ) : ℝ) + ((j % 2 : ℤ) : ℝ) := by exact_mod_cast hj
      rcases Int.emod_two_eq_zero_or_one j with h | h <;>
        · rw [h] at hj'
          simp [wordVertex, Finset.sum_filter, Fin.sum_univ_two, h, hu, Prod.ext_iff, hj']
          ring
    have hw : ∀ i, (![3, 3] : Fin 2 → ZMod 4) i = 3 := by decide +kernel
    simp [wordCurve, straight, latticePoint, hv, hw, hu, Prod.ext_iff]
    norm_num
    linarith [Int.floor_add_fract (2 * t)]
  · refine key horizontalExchange 0 ![3]
      { toFun := fun i => ⟨0, (0, i)⟩
        invFun := fun x => x.2.2
        left_inv := fun i => rfl
        right_inv := fun x => by
          rcases x with ⟨c, i, b⟩
          obtain rfl : c = 0 := Subsingleton.elim _ _
          obtain rfl : i = 0 := Fin.ext (Nat.lt_one_iff.1 i.isLt)
          rfl } (by unfold IsReducedWord; decide +kernel) ?_ (by decide +kernel)
      (fun i j => by fin_cases i <;> fin_cases j <;> decide +kernel)
    refine ⟨fun _ => horizontal.curve, 0, horizontal.isImmersed.1.1.comp continuous_snd,
      fun _ _ => horizontal.isImmersed.1.2, rfl, fun t => ?_⟩
    simp [horizontal, straightCurve, straight, wordCurve, wordVertex, stepVector, latticePoint,
      Prod.ext_iff, show (3 : ZMod 4) ≠ 0 by decide, show (3 : ZMod 4) ≠ 1 by decide,
      show (3 : ZMod 4) ≠ 2 by decide]
    linarith [Int.floor_add_fract t]

/-- No decorated curve gives the zero structure: each crossing of an essential curve with the
axes carries a nonzero local system. -/
theorem no_zero_typeD (N : TypeD (Fin 0)) (c : DecoratedCurve) (H : ℝ × ℝ ≃ₜ ℝ × ℝ) :
    ¬ IsTypeDOfCurves N (fun _ : Fin 1 => c) H := by
  rintro ⟨-, k, w, N', hw, -, hN, f, g, p, q, -, -, -, -, -, -, -, hgf⟩
  let e : TorusAlgebra →+* ZMod 2 :=
    { toFun := fun a => TorusAlgebra.e₀ a, map_one' := rfl, map_zero' := rfl,
      map_add' := fun _ _ => rfl, map_mul' := fun a b => by simp [TorusAlgebra.mul_def] }
  let e' : TorusAlgebra →+* ZMod 2 :=
    { toFun := fun a => TorusAlgebra.e₁ a, map_one' := rfl, map_zero' := rfl,
      map_add' := fun _ _ => rfl, map_mul' := fun a b => by simp [TorusAlgebra.mul_def] }
  have hδ : ∀ x y, e (N'.δ x y) = 0 ∧ e' (N'.δ x y) = 0 := by
    intro x y
    rw [hN, Matrix.blockDiagonal'_apply]
    split_ifs with hxy
    · simp only [wordArrows, map_sum]
      constructor <;> refine Finset.sum_eq_zero fun i _ => ?_ <;>
        split_ifs with h1 h2 <;>
        first
          | rfl
          | exact (e_ρ_cornerLabels h1).1
          | exact (e_ρ_cornerLabels h1).2
          | exact (e_ρ_cornerLabels (lt_corner ((hw x.1).1 i) h1)).1
          | exact (e_ρ_cornerLabels (lt_corner ((hw x.1).1 i) h1)).2
    · exact ⟨rfl, rfl⟩
  let x : (a : Fin 1) × (Fin (k a + 1) × Fin c.rank) := ⟨0, (0, ⟨0, c.rank_pos⟩)⟩
  have h := congrFun (congrFun hgf x) x
  simp only [Matrix.add_apply, Matrix.mul_apply, Finset.univ_eq_empty, Finset.sum_empty,
    TypeD.idMatrix, Matrix.diagonal_apply_eq] at h
  have h0 := congrArg e h
  have h1 := congrArg e' h
  simp only [map_zero, map_add, map_sum, map_mul, (hδ _ _).1, (hδ _ _).2, zero_mul, mul_zero,
    Finset.sum_const_zero, add_zero] at h0 h1
  revert h0 h1
  show (0 : ZMod 2) = TorusAlgebra.e₀ (ι (N'.idem x)) →
    0 = TorusAlgebra.e₁ (ι (N'.idem x)) → False
  generalize N'.idem x = z
  revert z
  decide +kernel


/-- A change of parametrisation carries free homotopies back to free homotopies. -/
theorem isFreelyHomotopic_torusChange_symm {H : ℝ × ℝ ≃ₜ ℝ × ℝ} (hH : IsTorusChange H)
    {γ γ' : ℝ → ℝ × ℝ} (h : IsFreelyHomotopic γ γ') :
    IsFreelyHomotopic (fun t => H.symm (γ t)) fun t => H.symm (γ' t) := by
  obtain ⟨h0, a, b, c, d, hdet, hadd⟩ := hH
  have hsymm : ∀ x q, H.symm (x + latticePoint q) =
      H.symm x + latticePoint (d * q.1 - b * q.2, a * q.2 - c * q.1) := by
    intro x q
    have h1 : a * (d * q.1 - b * q.2) + b * (a * q.2 - c * q.1) = q.1 := by
      linear_combination q.1 * hdet
    have h2 : c * (d * q.1 - b * q.2) + d * (a * q.2 - c * q.1) = q.2 := by
      linear_combination q.2 * hdet
    rw [Homeomorph.symm_apply_eq, hadd, Homeomorph.apply_symm_apply, h1, h2]
  have hlat : ∀ q : ℤ × ℤ, H (latticePoint q) =
      latticePoint (a * q.1 + b * q.2, c * q.1 + d * q.2) := fun q => by
    simpa [h0] using hadd 0 q.1 q.2
  obtain ⟨F, p, hF, hc, hF0, hF1⟩ := h
  refine ⟨fun u t => H.symm (F u t), (d * p.1 - b * p.2, a * p.2 - c * p.1),
    H.symm.continuous.comp hF, fun u hu => ?_, funext fun t => by simp [hF0],
    fun t => by simp only [hF1, hsymm]⟩
  obtain ⟨⟨q, hq⟩, hne⟩ := hc u hu
  refine ⟨⟨_, fun t => by simp only [hq, hsymm]; rfl⟩, fun t q' heq => ?_⟩
  exact hne t _ ((H.symm_apply_eq.1 heq).trans (hlat q'))

/-- Law. Curves that are regularly homotopic with similar local systems, or oppositely oriented
with inverse ones, give the same type D structures: neither the orientation nor the matrix chosen
in a similarity class matters. -/
theorem isTypeDOfCurves_of_isIsomorphic {G : Type*} [Fintype G] [DecidableEq G] {N : TypeD G}
    {r : ℕ} {C C' : Fin r → DecoratedCurve} {H : ℝ × ℝ ≃ₜ ℝ × ℝ}
    (hC : ∀ c, (C c).IsIsomorphic (C' c)) (h : IsTypeDOfCurves N C H) :
    IsTypeDOfCurves N C' H := by
  obtain ⟨hH, k, w, N', hw, hid, hδ, heq⟩ := h
  choose e he using hC
  have free : ∀ {γ γ'}, IsRegularlyHomotopic γ γ' → IsFreelyHomotopic γ γ' := fun h => by
    obtain ⟨F, p, hF, -, hc, h0, h1⟩ := h
    exact ⟨F, p, hF, fun u hu => (hc u hu).1.2, h0, h1⟩
  have hd : ∀ c, ∃ o : Bool,
      IsFreelyHomotopic (C' c).curve (fun t => (C c).curve (if o then t else -t)) ∧
      ∀ v, e c ((C c).monodromy.1.mulVec v) =
        if o then (C' c).monodromy.1.mulVec (e c v)
          else ((C' c).monodromy⁻¹).1.mulVec (e c v) := by
    intro c
    rcases he c with ⟨hr, hv⟩ | ⟨hr, hv⟩
    · exact ⟨true, by simpa using PuncturedTorus.isFreelyHomotopic_symm (free hr),
        fun v => by simpa using hv v⟩
    · refine ⟨false, ?_, fun v => by simpa using hv v⟩
      simpa using PuncturedTorus.isFreelyHomotopic_symm
        (PuncturedTorus.isFreelyHomotopic_reverse (free hr))
  choose o hhom hv using hd
  let w' : ∀ c, Fin (k c + 1) → ZMod 4 :=
    fun c i => if o c then w c i else w c (Fin.rev i) + 2
  have hw' : ∀ c, IsReducedWord (w' c) := by
    intro c i he'
    cases ho : o c <;> simp only [w', ho, Bool.false_eq_true, if_true, if_false] at he'
    · have key : ∀ x y : ZMod 4, x + 2 = y + 2 + 2 → y = x + 2 := by decide +kernel
      refine (hw c).1 (Fin.rev (i + 1)) ?_
      rw [← key _ _ he']
      congr 1
      rw [← Fin.last_sub, ← Fin.last_sub]
      abel
    · exact (hw c).1 i he'
  have hrev : ∀ {m : ℕ} (i : Fin (m + 1)), Fin.rev (i + 1) = Fin.rev i - 1 := fun i => by
    rw [← Fin.last_sub, ← Fin.last_sub, sub_add_eq_sub_sub]
  let F : CurveUniqueness.WordFold w (fun c => (C c).monodromy) w'
      (fun c => (C' c).monodromy) :=
    { image := id
      dir := o
      pos := fun c => if o c then Equiv.refl _ else Fin.revPerm
      letter := fun c i => by cases ho : o c <;> simp [w', ho]
      pos_add_one := fun c i => by
        cases o c
        · exact hrev i
        · rfl
      mark := fun c => Fin.last _
      pos_mark := fun c => by cases o c <;> simp
      sum := fun b =>
        { toFun := fun x => e b (x ⟨b, rfl⟩)
          map_add' := fun x y => map_add (e b) _ _
          map_smul' := fun a x => map_smul (e b) a _
          invFun := fun u c i =>
            (e b).symm u (Fin.cast (congrArg (fun d => (C d).rank) c.2) i)
          left_inv := fun x => funext fun ⟨c, hc⟩ => by cases hc; simp
          right_inv := fun u => (e b).apply_symm_apply u }
      sum_single := by
        rintro b ⟨c, rfl⟩ u
        cases ho : o c <;> simpa [ho] using hv c u }
  refine ⟨hH, k, w', CurveUniqueness.wordTypeD w' hw' fun c => (C' c).monodromy,
    fun c => ⟨hw' c, ?_⟩, fun _ => rfl, rfl,
    TypeDTest.isHomotopyEquivalent_trans heq
      (F.isHomotopyEquivalent (fun c => (hw c).1) hw' N' hid hδ _ (fun _ => rfl) rfl)⟩
  have h1 := isFreelyHomotopic_torusChange_symm hH (hhom c)
  cases ho : o c <;> simp only [w', ho, Bool.false_eq_true, if_true, if_false] at h1 ⊢
  · exact PuncturedTorus.isFreelyHomotopic_trans h1 (PuncturedTorus.isFreelyHomotopic_trans
      (PuncturedTorus.isFreelyHomotopic_reverse (hw c).2)
      (PuncturedTorus.isFreelyHomotopic_wordCurve_reverse _))
  · exact PuncturedTorus.isFreelyHomotopic_trans h1 (hw c).2

/-- The horizontal curve with the automorphism `companion`. -/
def horizontalCompanion : DecoratedCurve :=
  straightCurve (1, 0) (Or.inl rfl) 3 (by norm_num) companion

/-- Three generators in `ι₀` with `δ` equal to `ρ₁₂` times the inverse of the automorphism. -/
def companionTypeD : TypeD (Fin 3) where
  idem := ![0, 0, 0]
  δ := !![ρ {1, 2}, 0, ρ {1, 2}; ρ {1, 2}, 0, 0; 0, ρ {1, 2}, 0]
  idem_mul_δ_mul_idem x y := by fin_cases x <;> fin_cases y <;> decide +kernel
  δ_mul_δ := by decide +kernel

/-- Value. The single arc of the horizontal curve is followed backwards, so the monodromy enters
by its inverse; run the other way with the inverse monodromy it gives the same structure. -/
theorem companion_isTypeDOfCurves :
    IsTypeDOfCurves companionTypeD (fun _ : Fin 1 => horizontalCompanion)
        (Homeomorph.refl (ℝ × ℝ)) ∧
      IsTypeDOfCurves companionTypeD (fun _ : Fin 1 => reversed horizontalCompanion)
        (Homeomorph.refl (ℝ × ℝ)) := by
  have key : IsTypeDOfCurves companionTypeD (fun _ : Fin 1 => horizontalCompanion)
      (Homeomorph.refl (ℝ × ℝ)) := by
    have hw : IsReducedWord (k := 0) ![3] := by unfold IsReducedWord; decide +kernel
    let e : Fin 3 ≃ (_ : Fin 1) × (Fin (0 + 1) × Fin horizontalCompanion.rank) :=
      { toFun := fun i => ⟨0, (0, i)⟩
        invFun := fun x => x.2.2
        left_inv := fun i => rfl
        right_inv := fun x => by
          rcases x with ⟨c, i, b⟩
          obtain rfl : c = 0 := Subsingleton.elim _ _
          obtain rfl : i = 0 := Fin.ext (Nat.lt_one_iff.1 i.isLt)
          rfl }
    refine ⟨torusChange_examples.1, fun _ => 0, fun _ => ![3],
      CurveUniqueness.wordTypeD (fun _ => ![3]) (fun _ => hw)
        fun _ => horizontalCompanion.monodromy,
      fun _ => ⟨hw, ⟨fun _ => horizontalCompanion.curve, 0,
        horizontalCompanion.isImmersed.1.1.comp continuous_snd,
        fun _ _ => horizontalCompanion.isImmersed.1.2, rfl, fun t => ?_⟩⟩,
      fun _ => rfl, rfl, isHomotopyEquivalent_of_equiv e ?_ ?_⟩
    · simp [horizontalCompanion, straightCurve, straight, wordCurve, wordVertex, stepVector,
        latticePoint, Prod.ext_iff, show (3 : ZMod 4) ≠ 0 by decide,
        show (3 : ZMod 4) ≠ 1 by decide, show (3 : ZMod 4) ≠ 2 by decide]
      linarith [Int.floor_add_fract t]
    · show ∀ i : Fin 3, (((![3] : Fin 1 → ZMod 4) 0).val : ZMod 2) + 1 = companionTypeD.idem i
      decide +kernel
    · show ∀ i j : Fin 3, Matrix.blockDiagonal'
        (fun _ : Fin 1 => wordArrows ![3] horizontalCompanion.monodromy) (e i) (e j) = _
      intro i j
      exact (Matrix.blockDiagonal'_apply_eq _ _ _ _).trans
        (by fin_cases i <;> fin_cases j <;> decide +kernel)
  exact ⟨key, isTypeDOfCurves_of_isIsomorphic (fun _ => reversed_isIsomorphic _) key⟩

/-- The diagonal curve with the local system of order seven. -/
def diagonalCompanion : DecoratedCurve where
  curve := diagonal.curve
  rank := 3
  monodromy := companion
  rank_pos := by norm_num
  isImmersed := diagonal.isImmersed

/-- Six generators, three on each of `α` and `β`, with `δ` equal to `ρ₃` plus `ρ₁` times the
inverse of the automorphism. -/
def diagonalCompanionTypeD : TypeD (Fin 2 × Fin 3) where
  idem x := (x.1.val : ZMod 2)
  δ x y := if x.1 = 0 ∧ y.1 = 1 then (if x.2 = y.2 then ρ {3} else 0) +
      (if (!![1, 1, 0; 0, 0, 1; 1, 0, 0] : Matrix _ _ (ZMod 2)) y.2 x.2 = 1 then ρ {1} else 0)
    else 0
  idem_mul_δ_mul_idem := by decide +kernel
  δ_mul_δ := by decide +kernel

/-- Value. Of the two arcs of a step to the right and a step up only the last one carries the
automorphism, by its inverse as it is followed backwards. -/
theorem wordArrows_companion (x y : Fin 2 × Fin 3) :
    wordArrows (k := 1) ![3, 2] companion x y = diagonalCompanionTypeD.δ x y := by
  obtain ⟨a, p⟩ := x
  obtain ⟨b, q⟩ := y
  fin_cases a <;> fin_cases b <;> fin_cases p <;> fin_cases q <;> decide +kernel

/-- Value. A curve of two crossings has two arcs, and the monodromy of rank three enters on one of
them only, by its inverse as that arc is followed backwards, the other one carrying the identity. -/
theorem diagonalCompanion_isTypeDOfCurves :
    IsTypeDOfCurves diagonalCompanionTypeD (fun _ : Fin 1 => diagonalCompanion)
      (Homeomorph.refl (ℝ × ℝ)) := by
  have hw : IsReducedWord (k := 1) ![3, 2] := by unfold IsReducedWord; decide +kernel
  have hfree : IsFreelyHomotopic diagonal.curve (wordCurve ![3, 2]) := by
    refine PuncturedTorus.isFreelyHomotopic_trans
      (PuncturedTorus.isFreelyHomotopic_add diagonal.isImmersed.1 (0, -1)) ?_
    have hseg : ∀ t : ℝ, -1 ≤ (wordCurve ![3, 2] t).2 - (wordCurve ![3, 2] t).1 ∧
        (wordCurve ![3, 2] t).2 - (wordCurve ![3, 2] t).1 ≤ 0 := fun t => by
      have h1 := Int.fract_nonneg (2 * t : ℝ)
      have h2 := (Int.fract_lt_one (2 * t : ℝ)).le
      norm_num [wordCurve, wordVertex, stepVector, Fin.sum_univ_succ, Finset.sum_filter,
        show (3 : ZMod 4) ≠ 0 by decide, show (3 : ZMod 4) ≠ 1 by decide,
        show (3 : ZMod 4) ≠ 2 by decide, show (2 : ZMod 4) ≠ 0 by decide,
        show (2 : ZMod 4) ≠ 1 by decide]
      rcases Int.emod_two_eq_zero_or_one ⌊(2 * t : ℝ)⌋ with he | he <;>
        norm_num [he, show (3 : ZMod 4) ≠ 0 by decide, show (3 : ZMod 4) ≠ 1 by decide,
          show (3 : ZMod 4) ≠ 2 by decide, show (2 : ZMod 4) ≠ 0 by decide,
          show (2 : ZMod 4) ≠ 1 by decide, show Fin.last 1 = (1 : Fin 2) by rfl] <;>
        linarith
    obtain ⟨hc, ⟨q, hq⟩, ha⟩ := PuncturedTorus.isClosedCurve_wordCurve (k := 1) ![3, 2]
    refine PuncturedTorus.isFreelyHomotopic_of_segment (p := (1, 1)) (by
      simp only [diagonal]; fun_prop) hc
      (fun t => by simp [diagonal, latticePoint, Prod.ext_iff]; ring) (fun t => ?_) ?_
    · rw [hq, show q = (1, 1) from ?_]
      have h0 := hq 0
      norm_num [wordCurve, wordVertex, stepVector, Fin.sum_univ_succ, Finset.sum_filter,
        latticePoint, Prod.ext_iff, show (3 : ZMod 4) ≠ 0 by decide,
        show (3 : ZMod 4) ≠ 1 by decide, show (3 : ZMod 4) ≠ 2 by decide,
        show (2 : ZMod 4) ≠ 0 by decide, show (2 : ZMod 4) ≠ 1 by decide] at h0
      ext <;> [exact_mod_cast (by linarith : (q.1 : ℝ) = 1);
        exact_mod_cast (by linarith : (q.2 : ℝ) = 1)]
    · intro t u hu r hr
      rcases eq_or_lt_of_le hu.2 with rfl | hu'
      · exact ha t r (by simpa using hr)
      · have e1 := congrArg Prod.fst hr
        have e2 := congrArg Prod.snd hr
        simp [diagonal, latticePoint] at e1 e2
        obtain ⟨g1, g2⟩ := hseg t
        have l1 : (-1 : ℝ) < (r.2 - r.1 : ℤ) := by push_cast; nlinarith [hu.1]
        have l2 : ((r.2 - r.1 : ℤ) : ℝ) < 0 := by push_cast; nlinarith [hu.1]
        have l1' : (-1 : ℤ) < r.2 - r.1 := by exact_mod_cast l1
        have l2' : r.2 - r.1 < 0 := by exact_mod_cast l2
        omega
  let e : Fin 2 × Fin 3 ≃ (_ : Fin 1) × (Fin (1 + 1) × Fin diagonalCompanion.rank) :=
    { toFun := fun x => ⟨0, x⟩
      invFun := fun x => x.2
      left_inv := fun x => rfl
      right_inv := fun ⟨c, x⟩ => by obtain rfl : c = 0 := Subsingleton.elim _ _; rfl }
  refine ⟨torusChange_examples.1, fun _ => 1, fun _ => ![3, 2],
    CurveUniqueness.wordTypeD (fun _ => ![3, 2]) (fun _ => hw)
      fun _ => diagonalCompanion.monodromy,
    fun _ => ⟨hw, hfree⟩, fun _ => rfl, rfl, isHomotopyEquivalent_of_equiv e ?_ ?_⟩
  · show ∀ x : Fin 2 × Fin 3,
      (((![3, 2] : Fin 2 → ZMod 4) x.1).val : ZMod 2) + 1 = diagonalCompanionTypeD.idem x
    decide +kernel
  · show ∀ x y : Fin 2 × Fin 3, Matrix.blockDiagonal'
      (fun _ : Fin 1 => wordArrows ![3, 2] diagonalCompanion.monodromy) (e x) (e y) = _
    exact fun x y => (Matrix.blockDiagonal'_apply_eq _ _ _ _).trans (wordArrows_companion x y)

/-- Law. The type D structure of a collection in a parametrisation is well defined up to homotopy
equivalence: neither the choice of words nor that of their first letters matters. -/
theorem isHomotopyEquivalent_of_isTypeDOfCurves {G G' : Type*} [Fintype G] [DecidableEq G]
    [Fintype G'] [DecidableEq G'] {N : TypeD G} {N' : TypeD G'} {r : ℕ}
    {C : Fin r → DecoratedCurve} {H : ℝ × ℝ ≃ₜ ℝ × ℝ} (h : IsTypeDOfCurves N C H)
    (h' : IsTypeDOfCurves N' C H) : N.IsHomotopyEquivalent N' := by
  obtain ⟨k, w, hw, hwc, heq⟩ := CurveUniqueness.exists_wordTypeD h
  obtain ⟨l, u, hu, huc, heq'⟩ := CurveUniqueness.exists_wordTypeD h'
  choose pos hletter hpos using fun c => CurveUniqueness.exists_pos_of_parallel (hw c) (hu c) true
    (PuncturedTorus.isFreelyHomotopic_trans (PuncturedTorus.isFreelyHomotopic_symm (hwc c)) (huc c))
  let sum : ∀ b, ((c : {c : Fin r // id c = b}) → Fin (C c).rank → ZMod 2) ≃ₗ[ZMod 2]
      (Fin (C b).rank → ZMod 2) := fun b =>
    { toFun := fun f => f ⟨b, rfl⟩
      map_add' := fun f g => rfl
      map_smul' := fun a f => rfl
      invFun := fun v c => Eq.recOn (motive := fun x _ => Fin (C x).rank → ZMod 2)
        (show b = (c : Fin r) from c.2.symm) v
      left_inv := fun f => funext fun ⟨c, hc⟩ => by subst hc; rfl
      right_inv := fun v => rfl }
  let F : CurveUniqueness.WordFold w (fun c => (C c).monodromy) u (fun c => (C c).monodromy) :=
    { image := id
      dir := fun _ => true
      pos := pos
      letter := hletter
      pos_add_one := hpos
      mark := fun c => (pos c).symm (Fin.last _)
      pos_mark := fun c => (pos c).apply_symm_apply _
      sum := sum
      sum_single := fun b c v => by
        obtain ⟨c, rfl⟩ := c
        simp [sum] }
  exact CurveExistence.isHomotopyEquivalent_trans heq (CurveExistence.isHomotopyEquivalent_trans
    (F.isHomotopyEquivalent hw hu _ (fun _ => rfl) rfl _ (fun _ => rfl) rfl)
    (CurveExistence.isHomotopyEquivalent_symm heq'))

/-- A non-example: the structure of the local system of order seven is not that of the trivial
system of rank three on the same curve. -/
theorem companion_not_isTypeDOfCurves_trivial :
    ¬ IsTypeDOfCurves companionTypeD
      (fun _ : Fin 1 => straightCurve (1, 0) (Or.inl rfl) 3 (by norm_num) 1)
      (Homeomorph.refl (ℝ × ℝ)) := fun h => by
  have hp : ∀ (Φ : GL (Fin 3) (ZMod 2)),
      ¬ (straightCurve (1, 0) (Or.inl rfl) 3 (by norm_num) Φ).IsProperPower := fun Φ => by
    rintro ⟨δ, n, hn, hδ, hh⟩
    exact isPrimitive_of_displacement (γ := straight (1, 0)) (1, 0) (Or.inl rfl)
      (by simp [straight]) δ n hn hδ.1 hh
  have hne : ∀ C : Fin 1 → DecoratedCurve,
      Pairwise fun a b => ¬ CurveUniqueness.IsParallel (C a).curve (C b).curve := fun C a b hab =>
    absurd (Subsingleton.elim a b) hab
  obtain ⟨σ, hσ⟩ := CurveUniqueness.exists_equiv_of_isTypeDOfCurves
    (C := fun _ : Fin 1 => horizontalCompanion) (fun _ => hp companion) (hne _) (fun _ => hp 1)
    (hne _) companion_isTypeDOfCurves.1 h
  obtain ⟨Λ, ⟨-, hΛ⟩ | ⟨-, hΛ⟩⟩ := hσ 0 <;>
  · have hfix : ∀ v : Fin 3 → ZMod 2,
        (companion : Matrix (Fin 3) (Fin 3) (ZMod 2)).mulVec v = v := fun v => by
      exact Λ.injective ((hΛ v).trans (Matrix.one_mulVec _))
    exact absurd (hfix ![1, 0, 0]) (by decide +kernel)

/-- A curve of one step with a local system of rank one has one generator, with `ρ₁₂` in `ι₀` for
a horizontal step and `ρ₂₃` in `ι₁` for a vertical one. -/
theorem isTypeDOfCurves_of_step {c : DecoratedCurve} (hr : c.rank = 1) {H : ℝ × ℝ ≃ₜ ℝ × ℝ}
    (hH : IsTorusChange H) (d : ZMod 4)
    (hc : IsFreelyHomotopic (fun t => H.symm (c.curve t)) (wordCurve (k := 0) ![d]))
    {N : TypeD (Fin 1)} (hi : N.idem 0 = (d.val : ZMod 2) + 1)
    (hδ : N.δ 0 0 = if (d.val : ZMod 2) = 1 then ρ {1, 2} else ρ {2, 3}) :
    IsTypeDOfCurves N (fun _ : Fin 1 => c) H := by
  obtain ⟨γ, n, Φ, hn, h1⟩ := c
  dsimp only at hr hc
  subst hr
  have hw : ∀ d : ZMod 4, IsReducedWord (k := 0) ![d] := by unfold IsReducedWord; decide +kernel
  have hΦ : ∀ (d : ZMod 4) (Φ : GL (Fin 1) (ZMod 2)), wordArrows (k := 0) ![d] Φ (0, 0) (0, 0) =
      if (d.val : ZMod 2) = 1 then ρ {1, 2} else ρ {2, 3} := by
    decide +kernel
  let e : Fin 1 ≃ (_ : Fin 1) × (Fin (0 + 1) × Fin 1) :=
    { toFun := fun i => ⟨0, (0, i)⟩
      invFun := fun x => x.2.2
      left_inv := fun i => rfl
      right_inv := fun x => by
        rcases x with ⟨c, i, b⟩
        obtain rfl : c = 0 := Subsingleton.elim _ _
        obtain rfl : i = 0 := Fin.ext (Nat.lt_one_iff.1 i.isLt)
        rfl }
  refine ⟨hH, fun _ => 0, fun _ => ![d],
    CurveUniqueness.wordTypeD (fun _ => ![d]) (fun _ => hw d) fun _ => Φ,
    fun _ => ⟨hw d, hc⟩, fun _ => rfl, rfl, isHomotopyEquivalent_of_equiv e (fun i => ?_)
      fun i j => ?_⟩
  · obtain rfl := Subsingleton.elim i 0
    exact hi.symm
  · obtain rfl := Subsingleton.elim i 0
    obtain rfl := Subsingleton.elim j 0
    rw [hδ, ← hΦ d Φ]
    exact Matrix.blockDiagonal'_apply_eq (fun _ : Fin 1 => wordArrows ![d] Φ) 0 _ _

open CurveUniqueness StatementNotions.TypeDGenerators in
/-- Homotopy equivalent structures with one generator are equal. -/
theorem eq_of_isHomotopyEquivalent_one {N N' : TypeD (Fin 1)} (h : N.IsHomotopyEquivalent N') :
    N.idem 0 = N'.idem 0 ∧ N.δ 0 0 = N'.δ 0 0 := by
  have hup : ∀ M : TypeD (Fin 1), IsStrictlyUpper M := fun M a b k => by
    have h1 := congrArg (diagonalEntry k) (congrFun (congrFun M.δ_mul_δ a) b)
    rw [Subsingleton.elim a 0, Subsingleton.elim b 0, Matrix.mul_apply, Fin.sum_univ_one,
      map_mul] at h1
    rw [Subsingleton.elim a 0, Subsingleton.elim b 0]
    exact mul_self_eq_zero.1 h1
  obtain ⟨e, he⟩ := exists_generator_equiv (hup N) (hup N') h
  have hi : N.idem 0 = N'.idem 0 := by rw [← he 0]; exact congrArg _ (Subsingleton.elim _ _)
  refine ⟨hi, Subtype.ext (Matrix.ext fun k l => ?_)⟩
  by_cases hk : N.idem 0 = sideIdem k ∧ N.idem 0 = sideIdem l
  swap
  · rw [coe_apply_eq_zero_of_isCompatible isCompatible_δ hk,
      coe_apply_eq_zero_of_isCompatible isCompatible_δ (hi ▸ hk)]
  rcases eq_or_ne k l with rfl | hkl
  · rw [hup N, hup N']
  obtain rfl : l = k + 2 := by
    have := hk.1.symm.trans hk.2
    clear hk
    revert k l
    decide
  obtain ⟨F, F', hF, -, hd⟩ := exists_conj_of_idem_eq (hup N) (hup N') h (k := k)
    (fun x => by rw [Subsingleton.elim x 0, hk.1]) (fun x => by rw [Subsingleton.elim x 0, ← hi, hk.1])
  have h1 := congrFun (congrFun hF 0) 0
  have h2 := congrFun (congrFun hd 0) 0
  simp only [Matrix.mul_apply, Fin.sum_univ_one, Matrix.one_apply_eq, Matrix.map_apply] at h1 h2
  rw [mul_comm] at h2
  exact mul_left_cancel₀ (left_ne_zero_of_mul_eq_one h1) h2

/-- Examples of the source, the solid tori.  Among the structures with one generator the horizontal
curve with a local system of rank one has just the one in `ι₀` with the differential `ρ₁₂`, and the
vertical curve just the one in `ι₁` with `ρ₂₃`. -/
theorem straight_isTypeDOfCurves_iff {c : DecoratedCurve} (hr : c.rank = 1) (N : TypeD (Fin 1)) :
    ((c.curve = fun t => (1 / 2 + t, 1 / 2)) →
      (IsTypeDOfCurves N (fun _ : Fin 1 => c) (Homeomorph.refl (ℝ × ℝ)) ↔
        N.idem 0 = 0 ∧ N.δ 0 0 = ρ {1, 2})) ∧
      ((c.curve = fun t => (1 / 2, 1 / 2 + t)) →
        (IsTypeDOfCurves N (fun _ : Fin 1 => c) (Homeomorph.refl (ℝ × ℝ)) ↔
          N.idem 0 = 1 ∧ N.δ 0 0 = ρ {2, 3})) := by
  have key : ∀ (d : ZMod 4) (M : TypeD (Fin 1)), c.curve = wordCurve (k := 0) ![d] →
      M.idem 0 = (d.val : ZMod 2) + 1 →
      (M.δ 0 0 = if (d.val : ZMod 2) = 1 then ρ {1, 2} else ρ {2, 3}) →
      (IsTypeDOfCurves N (fun _ : Fin 1 => c) (Homeomorph.refl (ℝ × ℝ)) ↔
        N.idem 0 = M.idem 0 ∧ N.δ 0 0 = M.δ 0 0) := fun d M hd hM hM' => by
    have hc : IsFreelyHomotopic (fun t => (Homeomorph.refl (ℝ × ℝ)).symm (c.curve t))
        (wordCurve (k := 0) ![d]) := by
      show IsFreelyHomotopic c.curve _
      rw [← hd]
      exact PuncturedTorus.isFreelyHomotopic_refl c.isImmersed.1
    exact ⟨fun h => eq_of_isHomotopyEquivalent_one (isHomotopyEquivalent_of_isTypeDOfCurves h
        (isTypeDOfCurves_of_step hr torusChange_examples.1 d hc hM hM')),
      fun h => isTypeDOfCurves_of_step hr torusChange_examples.1 d hc (h.1.trans hM)
        (h.2.trans hM')⟩
  obtain ⟨M, hM, hM'⟩ : ∃ M : TypeD (Fin 1), M.idem 0 = 0 ∧ M.δ 0 0 = ρ {1, 2} :=
    ⟨TypeDTest.solid, rfl, rfl⟩
  obtain ⟨L, hL, hL'⟩ : ∃ L : TypeD (Fin 1), L.idem 0 = 1 ∧ L.δ 0 0 = ρ {2, 3} :=
    ⟨⟨fun _ => 1, !![ρ {2, 3}], fun x y => by fin_cases x; fin_cases y; decide +kernel,
      by decide +kernel⟩, rfl, rfl⟩
  refine ⟨fun hc => hM ▸ hM' ▸ key 3 M (hc.trans (funext fun t => ?_)) (hM.trans (by decide))
      (hM'.trans (by decide)),
    fun hc => hL ▸ hL' ▸ key 2 L (hc.trans (funext fun t => ?_)) (hL.trans (by decide))
      (hL'.trans (by decide))⟩
  · simp [wordCurve, wordVertex, stepVector, show (3 : ZMod 4) ≠ 0 by decide,
      show (3 : ZMod 4) ≠ 1 by decide, show (3 : ZMod 4) ≠ 2 by decide, add_assoc]
  · simp [wordCurve, wordVertex, stepVector, show (2 : ZMod 4) ≠ 0 by decide,
      show (2 : ZMod 4) ≠ 1 by decide, add_assoc]

end TypeDStructures

end

end BorderedFloer.DecoratedCurveTest

namespace Supplements.DecoratedCurveTest

noncomputable section

open BorderedFloer BorderedFloer.DecoratedCurveTest

/-- The curve that runs twice along the torus, above the puncture the first time and below it the
second time. -/
def weaving (t : ℝ) : ℝ × ℝ := (2 * t, Real.cos (2 * Real.pi * t) / 4)

theorem weaving_add_one (t : ℝ) : weaving (t + 1) = weaving t + latticePoint (2, 0) := by
  simp [weaving, latticePoint, mul_add, Real.cos_add_two_pi]

theorem weaving_isImmersed : IsImmersedCurve weaving := by
  refine ⟨⟨by unfold weaving; fun_prop, ⟨(2, 0), weaving_add_one⟩, fun t p h => ?_⟩,
    by unfold weaving; fun_prop, fun t => ?_⟩
  · have h1 : 2 * t = (p.1 : ℝ) := congrArg Prod.fst h
    have h2 : Real.cos (2 * Real.pi * t) / 4 = (p.2 : ℝ) := congrArg Prod.snd h
    have h3 : |Real.cos (2 * Real.pi * t)| = 1 := by
      rw [show 2 * Real.pi * t = p.1 * Real.pi by rw [← h1]; ring, Real.abs_cos_int_mul_pi]
    rw [show Real.cos (2 * Real.pi * t) = ((4 * p.2 : ℤ) : ℝ) by push_cast; linarith] at h3
    rcases eq_or_eq_neg_of_abs_eq (by exact_mod_cast h3 : |4 * p.2| = 1) with h | h <;> omega
  · have h : HasDerivAt weaving (2 * 1, -Real.sin (2 * Real.pi * t) * (2 * Real.pi * 1) / 4) t :=
      ((hasDerivAt_id t).const_mul (2 : ℝ)).prodMk
        (((hasDerivAt_id t).const_mul (2 * Real.pi)).cos.div_const 4)
    rw [h.deriv]
    simp

/-- That curve with the trivial local system of rank one. -/
def weavingCurve : DecoratedCurve := ⟨weaving, 1, 1, one_pos, weaving_isImmersed⟩

/-- The map `(x, y) ↦ 4 y + i sin (π x)`. -/
def rowMap (z : ℝ × ℝ) : ℂ := toComplex (4 * z.2, Real.sin (Real.pi * z.1))

theorem rowMap_ne_zero {z : ℝ × ℝ} (h : ∀ p, z ≠ latticePoint p) : rowMap z ≠ 0 := fun e => by
  have e' := toComplex_eq_zero.1 e
  obtain ⟨n, hn⟩ := Real.sin_eq_zero_iff.1 (congrArg Prod.snd e')
  refine h (n, 0) (Prod.ext (mul_left_cancel₀ Real.pi_ne_zero ?_) ?_)
  · simp [latticePoint, ← hn, mul_comm]
  · simpa [latticePoint] using congrArg Prod.fst e'

/-- The weaving curve is no multiple of another curve: the two halves of a double curve differ by
a translation, so that their images under `rowMap` wind in opposite directions. -/
theorem weaving_not_isPeriodic : ¬ weavingCurve.IsPeriodic := by
  rintro ⟨δ, n, hn, hδ, h⟩
  obtain ⟨q, hq⟩ := hδ.1.2.1
  have hw : weaving 1 - weaving 0 = latticePoint (2, 0) := by
    rw [← zero_add (1 : ℝ), weaving_add_one, add_sub_cancel_left]
  have hd := hw.symm.trans ((displacement_regular h).trans (displacement_mul hδ.1 n))
  rw [← zero_add (1 : ℝ), hq, add_sub_cancel_left] at hd
  have hd1 : (2 : ℤ) = n * q.1 := by
    exact_mod_cast (by simpa [latticePoint] using congrArg Prod.fst hd : (2 : ℝ) = n * q.1)
  have hd2 : (0 : ℤ) = n * q.2 := by
    exact_mod_cast (by simpa [latticePoint] using congrArg Prod.snd hd : (0 : ℝ) = n * q.2)
  obtain rfl : n = 2 := by
    have : n ≤ 2 := by exact_mod_cast Int.le_of_dvd two_pos ⟨_, hd1⟩
    omega
  obtain rfl : q = (1, 0) := Prod.ext (by push_cast at hd1; simp; omega)
    (by push_cast at hd2; simp; omega)
  obtain ⟨F, p, hF, -, hc, h0, h1⟩ := h
  have hhalf : ∀ s, F 1 (s + 1 / 2) = F 1 s + latticePoint (1, 0) := fun s => by
    simp only [h1]
    rw [show ((2 : ℕ) : ℝ) * (s + 1 / 2) = (2 : ℕ) * s + 1 by push_cast; ring, hq]
    abel
  have hone : ∀ u ∈ Set.Icc (0 : ℝ) 1, F u 1 = F u 0 + latticePoint (2, 0) := fun u hu => by
    have h := displacement_eq (γ := weaving) (γ' := F u) ⟨fun s t => F (s * u) t, 0, by fun_prop,
      fun s hs => (hc _ ⟨mul_nonneg hs.1 hu.1, mul_le_one₀ hs.2 hu.1 hu.2⟩).1.2, by
        simp [h0, weavingCurve], fun t => by simp [latticePoint]⟩
    rw [← hw, h, add_sub_cancel]
  let c : ℝ → ℝ := fun x => max 0 (min 1 x)
  have hcI : ∀ x, c x ∈ Set.Icc (0 : ℝ) 1 := fun x =>
    ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩
  let K : ℝ × ℝ → ℂ := fun y =>
    rowMap (F (c y.1) (y.2 / 2)) * rowMap (F (c y.1) (y.2 / 2 + 1 / 2))
  have hK : Continuous K := by
    have hr : Continuous rowMap := continuous_toComplex.comp (by fun_prop)
    exact (hr.comp (hF.comp (by fun_prop : Continuous fun y : ℝ × ℝ => (c y.1, y.2 / 2)))).mul
      (hr.comp (hF.comp (by fun_prop : Continuous fun y : ℝ × ℝ => (c y.1, y.2 / 2 + 1 / 2))))
  have hK0 : ∀ y, K y ≠ 0 := fun y => mul_ne_zero (rowMap_ne_zero ((hc _ (hcI _)).1.2.2 _))
    (rowMap_ne_zero ((hc _ (hcI _)).1.2.2 _))
  refine winding_ne_of_homotopy (g := fun y => K y / ‖K y‖)
    (hK.div (by fun_prop) fun y => by simpa using hK0 y)
    (fun u _ t => div_ne_zero (hK0 _) (by simpa using hK0 _)) (fun u hu => ?_) (-1) 1
    (fun t => ?_) fun t => ?_
  · have hz : ∀ z, rowMap (z + latticePoint (2, 0)) = rowMap z := fun z => by
      simp [rowMap, latticePoint, mul_add, mul_comm Real.pi 2, Real.sin_add_two_pi]
    have : K (u, 1) = K (u, 0) := by
      simp only [K]
      norm_num
      rw [hone _ (hcI u), hz, mul_comm]
    rw [this]
  · have hr : ∀ s : ℝ, rowMap (weaving s) = Complex.exp (2 * Real.pi * Complex.I * s) := fun s => by
      apply Complex.ext <;>
        simp [rowMap, toComplex, weaving, Complex.exp_re, Complex.exp_im] <;> ring_nf
    have : K (0, t) = -1 * Complex.exp (2 * Real.pi * Complex.I * t) := by
      simp only [K, show c 0 = 0 by simp [c], h0, show weavingCurve.curve = weaving from rfl, hr,
        ← Complex.exp_add]
      rw [← Complex.exp_pi_mul_I, ← Complex.exp_add]
      push_cast
      ring_nf
    simp only [this, norm_mul, norm_neg, norm_one, one_mul]
    rw [show 2 * Real.pi * Complex.I * t = ((2 * Real.pi * t : ℝ) : ℂ) * Complex.I by
      push_cast; ring, Complex.norm_exp_ofReal_mul_I]
    simp
  · have hz : ∀ z, rowMap (z + latticePoint (1, 0)) = star (rowMap z) := fun z => by
      apply Complex.ext <;> simp [rowMap, toComplex, latticePoint, mul_add, Real.sin_add_pi]
    have : K (1, t) = (‖rowMap (F 1 (t / 2))‖ ^ 2 : ℝ) := by
      simp only [K, show c 1 = 1 by simp [c], hhalf, hz]
      rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    have h := hK0 (1, t)
    simp only [this] at h ⊢
    rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    exact div_self h

theorem weaving_selfIntersections : selfIntersections weaving = {(1 / 4, 3 / 4)} := by
  refine Set.Subset.antisymm ?_ (Set.singleton_subset_iff.2
    ⟨by norm_num, by norm_num, by norm_num, (-1, 0), ?_⟩)
  · rintro ⟨a, b⟩ ⟨h0, hab, hb, ⟨i, j⟩, h⟩
    dsimp only at h0 hab hb
    have h1 : 2 * a = 2 * b + i := congrArg Prod.fst h
    have h2 : Real.cos (2 * Real.pi * a) / 4 = Real.cos (2 * Real.pi * b) / 4 + j :=
      congrArg Prod.snd h
    have i1 : -2 < i := by exact_mod_cast (by linarith : (-2 : ℝ) < i)
    have i2 : i < 0 := by exact_mod_cast (by linarith : (i : ℝ) < 0)
    obtain rfl : i = -1 := by omega
    obtain rfl : b = a + 1 / 2 := by push_cast at h1; linarith
    rw [show 2 * Real.pi * (a + 1 / 2) = 2 * Real.pi * a + Real.pi by ring, Real.cos_add_pi] at h2
    have c1 := abs_le.1 (Real.abs_cos_le_one (2 * Real.pi * a))
    have j1 : -1 < j := by exact_mod_cast (by linarith : (-1 : ℝ) < j)
    have j2 : j < 1 := by exact_mod_cast (by linarith : (j : ℝ) < 1)
    obtain rfl : j = 0 := by omega
    have ha : 2 * Real.pi * a = Real.pi / 2 := by
      refine Real.injOn_cos ⟨by positivity, by nlinarith [Real.pi_pos]⟩
        ⟨by positivity, by linarith [Real.pi_pos]⟩ ?_
      rw [Real.cos_pi_div_two]
      push_cast at h2
      linarith
    obtain rfl : a = 1 / 4 := by
      have := Real.pi_pos
      field_simp at ha
      linarith
    norm_num
  · have h1 : Real.cos (2 * Real.pi * (1 / 4)) = 0 := by
      rw [show 2 * Real.pi * (1 / 4) = Real.pi / 2 by ring, Real.cos_pi_div_two]
    have h3 : Real.cos (2 * Real.pi * (3 / 4)) = 0 := by
      rw [show 2 * Real.pi * (3 / 4) = Real.pi / 2 + Real.pi by ring, Real.cos_add_pi,
        Real.cos_pi_div_two, neg_zero]
    simp only [weaving, h1, h3, latticePoint, Prod.ext_iff, Prod.fst_add, Prod.snd_add]
    norm_num

/-- Pulled tight curves may cross themselves: the weaving curve crosses itself once, as every curve
homotopic to it has to.  It is no multiple of another curve, so that it may stand in a reduced
collection. -/
theorem weaving_isPulledTight :
    weavingCurve.IsPulledTight ∧ selfIntersections weavingCurve.curve = {(1 / 4, 3 / 4)} ∧
      IsReducedCollection fun _ : Fin 1 => weavingCurve := by
  refine ⟨⟨fun x h => ?_, fun γ' hγ' h => ?_⟩, weaving_selfIntersections,
    fun _ => weaving_not_isPeriodic, fun a b hab => absurd (Subsingleton.elim a b) hab⟩
  · simpa [weavingCurve, weaving] using congrArg Prod.fst (displacement_eq h)
  · obtain ⟨q, hq⟩ := hγ'.1.2.1
    have h' : weaving 1 - weaving 0 = γ' 1 - γ' 0 := displacement_eq h
    rw [← zero_add (1 : ℝ), weaving_add_one, hq, add_sub_cancel_left, add_sub_cancel_left] at h'
    rw [show weavingCurve.curve = weaving from rfl, weaving_selfIntersections,
      Set.encard_singleton]
    exact Set.one_le_encard_iff_nonempty.2
      (selfIntersections_nonempty_of_double hγ'.1.1 fun t => (hq t).trans (by rw [h']))

end

end Supplements.DecoratedCurveTest
