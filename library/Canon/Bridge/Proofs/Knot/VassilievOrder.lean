/-
Vassiliev invariants and n-equivalence of knots in the two parts of the library.
-/
import Canon.Bridge.Proofs.Knot.Link
import Canon.Knot.FiniteType
import Canon.Knot.TripleProduct
import Canon.Lemmas.Knot.SingularKnotOfDoublePoints
import Canon.Lemmas.Vassiliev.SignedResolution
import Canon.Lemmas.Clasper.VassilievBridge
import Canon.Other.Proofs.FiniteType.Goussarov.NEquivalence
import Canon.Other.Proofs.Lemmas.FiniteType.Resolution.Basic
import Mathlib.Analysis.Calculus.ContDiff.RCLike

/-!
# Vassiliev invariants of knots of period `2π` and of period one

A singular link with one component and `k` double points in `ℝ³` is, after the change of
parameter `t ↦ 2πt`, a singular knot of period one with the same double points, and along the rays
through the corners of a positive unfolding run resolving families of it. As the resolutions of a
singular knot are unique up to isotopy, the two definitions of an invariant of order at most `d`
agree, and so do the two definitions of `d`-equivalence.

## Main results

* `Knot.Link.isVassilievOfOrderLE_iff_isVassiliev`: a function of knot types is a Vassiliev
  invariant of order at most `d` in one library exactly when it is one in the other.
* `Knot.Link.forall_isVassilievOfOrderLE_eq_iff_isNEquivalent`: knots not told apart by the
  invariants of order at most `d` are the `d`-equivalent knots.
-/

noncomputable section

open scoped ContDiff Manifold
open Function Finset Real

universe u

namespace Knot

/-- The two triple products are one determinant. -/
theorem tripleProduct_eq_other (x y z : (EuclideanSpace ℝ (Fin 3))) :
    Canon.tripleProduct x y z = tripleProduct x y z := by
  simp only [Canon.tripleProduct, tripleProduct, Matrix.det_fin_three, Matrix.of_apply,
    Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]

namespace MarkedSingularLink

variable {k : ℕ} (K : MarkedSingularLink (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1 k)

/-- Parameters of period one that differ by an integer are parameters of period `2π` of one
point of the circle. -/
theorem sameParam_two_pi_mul_iff (s t : ℝ) :
    SameParam ((0 : Fin 1), 2 * π * s) ((0 : Fin 1), 2 * π * t) ↔ (s : UnitAddCircle) = t := by
  have hπ : (2 * π) ≠ 0 := by positivity
  constructor
  · rintro ⟨-, m, hm⟩
    refine QuotientAddGroup.eq.mpr (AddSubgroup.mem_zmultiples_iff.mpr ⟨-m, ?_⟩)
    simp only at hm
    simp only [Int.cast_neg, zsmul_eq_mul, mul_one]
    apply mul_left_cancel₀ hπ
    linear_combination hm
  · intro h
    obtain ⟨m, hm⟩ := AddSubgroup.mem_zmultiples_iff.mp (QuotientAddGroup.eq.mp h)
    refine ⟨rfl, -m, ?_⟩
    simp only [zsmul_eq_mul, mul_one] at hm
    push_cast
    linear_combination (2 * π) * hm

/-- A change of speed keeps two velocities independent. -/
theorem linearIndependent_pair_smul {x y : (EuclideanSpace ℝ (Fin 3))} (h : LinearIndependent ℝ ![x,
    y]) {a : ℝ}
    (ha : a ≠ 0) : LinearIndependent ℝ ![a • x, a • y] := by
  rw [LinearIndependent.pair_iff] at h ⊢
  intro s t hst
  have h' := h (s * a) (t * a) (by rwa [mul_smul, mul_smul])
  exact ⟨(mul_eq_zero.1 h'.1).resolve_right ha, (mul_eq_zero.1 h'.2).resolve_right ha⟩

/-- The velocity of the period-one form of a singular link of one component. -/
theorem deriv_comp_two_pi_mul (t : ℝ) :
    deriv (fun s => K 0 (2 * π * s)) t = (2 * π) • deriv (K 0) (2 * π * t) :=
  deriv_comp_mul_left (2 * π) (K 0) t

/-- The points of space that are images of two different parameters of period one are the double
points of the singular link. -/
theorem exists_ne_iff_exists_branch (p : (EuclideanSpace ℝ (Fin 3))) :
    (∃ s t : ℝ, (s : UnitAddCircle) ≠ t ∧ K 0 (2 * π * s) = p ∧ K 0 (2 * π * t) = p) ↔
      ∃ j, K (K.branch j true).1 (K.branch j true).2 = p := by
  constructor
  · rintro ⟨s, t, hne, rfl, ht⟩
    obtain ⟨j, b, hs, -⟩ := K.exists_branch_of_eq (p := (0, 2 * π * s)) (q := (0, 2 * π * t))
      ht.symm fun h => hne ((sameParam_two_pi_mul_iff _ _).1 h)
    refine ⟨j, ?_⟩
    rw [K.apply_eq_of_sameParam hs]
    cases b
    · exact K.apply_branch j
    · rfl
  · rintro ⟨j, rfl⟩
    have hπ : (2 * π) ≠ 0 := by positivity
    have h0 : ∀ b, K.branch j b = ((0 : Fin 1), 2 * π * ((K.branch j b).2 / (2 * π))) := fun b =>
      Prod.ext (Subsingleton.elim _ _) (mul_div_cancel₀ _ hπ).symm
    refine ⟨(K.branch j true).2 / (2 * π), (K.branch j false).2 / (2 * π), fun h => ?_, ?_, ?_⟩
    · apply K.not_sameParam_branch j
      rw [h0 true, h0 false]
      exact (sameParam_two_pi_mul_iff _ _).2 h
    · rw [mul_div_cancel₀ _ hπ, Subsingleton.elim (K.branch j true).1 0]
    · rw [mul_div_cancel₀ _ hπ, K.apply_branch j, Subsingleton.elim (K.branch j false).1 0]

/-- A singular link with one component as a singular knot of period one, by the change of
parameter `t ↦ 2πt`. -/
def toPeriodOneSingularKnot : Canon.SingularKnot where
  toFun t := K 0 (2 * π * t)
  smooth := (K.contDiff 0).comp (contDiff_const.mul contDiff_id)
  periodic t := by
    simp only [mul_add, mul_one]
    exact K.periodic 0 _
  deriv_ne_zero t := by
    rw [deriv_comp_two_pi_mul]
    exact smul_ne_zero (by positivity) (K.deriv_ne_zero 0 _)
  eq_or_eq r s t h h' := by
    simpa only [sameParam_two_pi_mul_iff] using
      K.sameParam_or_of_eq (p := (0, 2 * π * r)) (q := (0, 2 * π * s)) (r := (0, 2 * π * t)) h h'
  transverse s t h hne := by
    have h1 := K.linearIndependent_velocity_of_eq (p := (0, 2 * π * s)) (q := (0, 2 * π * t)) h
      fun h => hne ((sameParam_two_pi_mul_iff _ _).1 h)
    rw [velocity_eq_deriv, velocity_eq_deriv] at h1
    rw [deriv_comp_two_pi_mul, deriv_comp_two_pi_mul]
    exact linearIndependent_pair_smul h1 (by positivity)
  finite_doublePoints :=
    (Set.finite_range fun j => K (K.branch j true).1 (K.branch j true).2).subset
      fun p hp => (K.exists_ne_iff_exists_branch p).1 hp

/-- The curve of the singular knot of period one. -/
@[simp] theorem toPeriodOneSingularKnot_toFun (t : ℝ) :
    K.toPeriodOneSingularKnot.toFun t = K 0 (2 * π * t) := rfl

/-- The double points of the singular knot of period one are those of the singular link. -/
theorem mem_doublePoints_toPeriodOne {p : (EuclideanSpace ℝ (Fin 3))} :
    p ∈ K.toPeriodOneSingularKnot.doublePoints ↔
      ∃ j, K (K.branch j true).1 (K.branch j true).2 = p :=
  Canon.SingularKnot.mem_doublePoints.trans (K.exists_ne_iff_exists_branch p)

/-- The numbering of the double points of the singular knot of period one. -/
def doublePointEquiv : Fin k ≃ K.toPeriodOneSingularKnot.doublePoints :=
  Equiv.ofBijective
    (fun j => ⟨K (K.branch j true).1 (K.branch j true).2,
      K.mem_doublePoints_toPeriodOne.2 ⟨j, rfl⟩⟩)
    ⟨fun _ _ h => (K.apply_branch_eq_iff).1 (congrArg Subtype.val h), fun p => by
      obtain ⟨j, hj⟩ := K.mem_doublePoints_toPeriodOne.1 p.2
      exact ⟨j, Subtype.ext hj⟩⟩

/-- The change of parameter does not change the number of double points. -/
theorem numDoublePoints_toPeriodOne : K.toPeriodOneSingularKnot.numDoublePoints = k := by
  rw [Canon.SingularKnot.numDoublePoints, ← Fintype.card_coe]
  exact (Fintype.card_congr K.doublePointEquiv).symm.trans (Fintype.card_fin k)

/-- A choice of one of two resolutions at each double point as a choice of signs. -/
def signsEquiv : (Fin k → Bool) ≃ (K.toPeriodOneSingularKnot.doublePoints → ℤˣ) :=
  Equiv.arrowCongr K.doublePointEquiv
    { toFun := fun b => if b then 1 else -1
      invFun := fun a => decide (a = 1)
      left_inv := fun b => by cases b <;> simp
      right_inv := fun a => by rcases Int.units_eq_one_or a with rfl | rfl <;> simp }

/-- The sign at the `j`-th double point. -/
theorem signsEquiv_apply (ε : Fin k → Bool) (j : Fin k) :
    K.signsEquiv ε (K.doublePointEquiv j) = if ε j then 1 else -1 := by
  simp [signsEquiv, Equiv.arrowCongr]

/-- The product of the signs of a corner is the sign of the number of its negative crossings. -/
theorem prod_signsEquiv (ε : Fin k → Bool) :
    ((∏ p, K.signsEquiv ε p : ℤˣ) : ℤ) =
      (-1) ^ (univ.filter fun j => ε j = false).card := by
  rw [Units.coe_prod, ← K.doublePointEquiv.prod_comp,
    ← Clasper.prod_sign_eq_neg_one_pow]
  refine Finset.prod_congr rfl fun j _ => ?_
  rw [signsEquiv_apply]
  cases ε j <;> rfl

/-- The alternating sum of the singular knot of period one is the alternating sum over the
corners, numbered by truth values. -/
theorem resolutionSum_toPeriodOne {A : Type*} [AddCommGroup A] (v : Canon.KnotType → A)
    (κ : (K.toPeriodOneSingularKnot.doublePoints → ℤˣ) → Canon.KnotType) :
    K.toPeriodOneSingularKnot.resolutionSum κ v =
      ∑ ε : Fin k → Bool,
        (-1 : ℤ) ^ (univ.filter fun j => ε j = false).card • v (κ (K.signsEquiv ε)) := by
  classical
  rw [Canon.SingularKnot.resolutionSum]
  refine (Fintype.sum_equiv K.signsEquiv _ _ fun ε => ?_).symm
  rw [← prod_signsEquiv]

variable {K} {F : (Fin k → ℝ) → Fin 1 → ℝ → (EuclideanSpace ℝ (Fin 3))}

/-- Along a vector `w` the two branches at the `j`-th double point of an unfolding separate at
first order as the `j`-th coordinate of `w` tells. -/
theorem IsUnfolding.deriv_separation (hF : K.IsUnfolding F) (w : Fin k → ℝ) (j : Fin k) :
    deriv (fun u : ℝ => F (u • w) (K.branch j true).1 (K.branch j true).2 -
        F (u • w) (K.branch j false).1 (K.branch j false).2) 0 =
      w j • (velocity (𝓡 3)
          (fun s => F (update 0 j s) (K.branch j true).1 (K.branch j true).2) 0 -
        velocity (𝓡 3)
          (fun s => F (update 0 j s) (K.branch j false).1 (K.branch j false).2) 0) := by
  set g : (Fin k → ℝ) → (EuclideanSpace ℝ (Fin 3)) := fun u => F u (K.branch j true).1 (K.branch j
      true).2 -
    F u (K.branch j false).1 (K.branch j false).2
  have hd : ∀ b, ContDiff ℝ ∞ fun u : Fin k → ℝ => F u (K.branch j b).1 (K.branch j b).2 :=
    fun b => (hF.isCurveUnfolding.1 (K.branch j b).1).comp (contDiff_id.prodMk contDiff_const)
  have hg : HasFDerivAt g (fderiv ℝ g 0) 0 :=
    (((hd true).sub (hd false)).differentiable (by simp) 0).hasFDerivAt
  have hzero : ∀ u : Fin k → ℝ, u j = 0 → g u = 0 := fun u hu =>
    sub_eq_zero.2 ((hF.eq_iff u _ _).2
      (Or.inr ⟨j, true, hu, SameParam.refl _, SameParam.refl _⟩))
  have hline : ∀ u : Fin k → ℝ, HasDerivAt (fun s : ℝ => g (s • u)) (fderiv ℝ g 0 u) 0 := by
    intro u
    have h1 : HasDerivAt (fun s : ℝ => s • u) u 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).smul_const u
    exact hg.comp_hasDerivAt_of_eq (0 : ℝ) h1 (by simp)
  have hoff : fderiv ℝ g 0 (w - w j • Pi.single j 1) = 0 :=
    (hline _).unique ((hasDerivAt_const (0 : ℝ) (0 : (EuclideanSpace ℝ (Fin
        3)))).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun s => hzero _ (by simp)))
  have haxis : deriv (fun s => g (update 0 j s)) 0 = fderiv ℝ g 0 (Pi.single j 1) := by
    have e : (fun s : ℝ => g (update 0 j s)) = fun s : ℝ => g (s • Pi.single j 1) := by
      funext s
      congr 1
      funext l
      rcases eq_or_ne l j with rfl | hl
      · simp
      · simp [hl]
    rw [e]
    exact (hline _).deriv
  have hsplit : fderiv ℝ g 0 w = w j • fderiv ℝ g 0 (Pi.single j 1) := by
    rw [map_sub, map_smul, sub_eq_zero] at hoff
    exact hoff
  have hupd : ∀ b, DifferentiableAt ℝ
      (fun s => F (update (0 : Fin k → ℝ) j s) (K.branch j b).1 (K.branch j b).2) 0 := fun b =>
    ((hd b).comp (contDiff_update ∞ (0 : Fin k → ℝ) j)).differentiable (by simp) 0
  rw [velocity_eq_deriv, velocity_eq_deriv, ← deriv_fun_sub (hupd true) (hupd false)]
  change deriv (fun u : ℝ => g (u • w)) 0 = _
  rw [(hline w).deriv, hsplit, ← haxis]

/-- A member of an unfolding takes the same value at parameters of one point of the circles. -/
private theorem IsUnfolding.apply_eq_of_sameParam (hF : K.IsUnfolding F) (u : Fin k → ℝ)
    {p q : Fin 1 × ℝ} (h : SameParam p q) : F u p.1 p.2 = F u q.1 q.2 :=
  (hF.eq_iff u p q).2 (Or.inl h)

/-- The corner of a positive unfolding with the signs `ε` is a resolution with these signs of
the singular knot of period one: the ray to the corner is a resolving family. -/
theorem IsUnfolding.isResolution_link (hF : K.IsUnfolding F)
    (hpos : ∀ (u : Fin k → ℝ) (j : Fin k), u j = 0 → 0 < tripleProduct
      (velocity (𝓡 3) (F u (K.branch j true).1) (K.branch j true).2)
      (velocity (𝓡 3) (F u (K.branch j false).1) (K.branch j false).2)
      (velocity (𝓡 3) (fun s => F (update u j s) (K.branch j true).1 (K.branch j true).2) 0 -
        velocity (𝓡 3) (fun s => F (update u j s) (K.branch j false).1 (K.branch j false).2) 0))
    (ε : Fin k → Bool) :
    K.toPeriodOneSingularKnot.IsResolution (K.signsEquiv ε)
      (hF.link (fun j => if ε j then 1 else -1)
        (IsUnfolding.corner_ne_zero ε)).toPeriodOneKnot.type := by
  set w : Fin k → ℝ := fun j => if ε j then 1 else -1 with hw
  refine ⟨fun u t => F (u • w) 0 (2 * π * t), ⟨?_, ?_, fun u hu => ?_, ?_⟩, _, ?_, rfl⟩
  · exact (hF.isCurveUnfolding.1 0).comp
      ((contDiff_fst.smul contDiff_const).prodMk (contDiff_const.mul contDiff_snd))
  · funext t
    change F ((0 : ℝ) • w) 0 (2 * π * t) = _
    rw [zero_smul, hF.apply_zero]
    rfl
  · have hne : ∀ j, (u • w) j ≠ 0 := fun j =>
      mul_ne_zero hu.1.ne' (IsUnfolding.corner_ne_zero ε j)
    exact ⟨(hF.link _ hne).toPeriodOneKnot,
      funext fun t => Link.toPeriodOneKnot_curve _ t⟩
  · intro p s t hs ht hne
    obtain ⟨l, rfl⟩ := K.doublePointEquiv.surjective p
    obtain ⟨j, b, h1, h2⟩ := K.exists_branch_of_eq (p := (0, 2 * π * s)) (q := (0, 2 * π * t))
      (hs.trans ht.symm) fun h => hne ((sameParam_two_pi_mul_iff _ _).1 h)
    have hjl : l = j := by
      refine (K.apply_branch_eq_iff (b := true) (b' := b)).1 ?_
      rw [← K.apply_eq_of_sameParam h1]
      exact hs.symm
    subst hjl
    have hv : ∀ {r : ℝ} {c : Bool}, SameParam ((0 : Fin 1), 2 * π * r) (K.branch l c) →
        deriv K.toPeriodOneSingularKnot.toFun r =
          (2 * π) • velocity (𝓡 3) (F 0 (K.branch l c).1) (K.branch l c).2 := by
      intro r c h
      change deriv (fun r => K 0 (2 * π * r)) r = _
      rw [deriv_comp_two_pi_mul, ← velocity_eq_deriv, K.velocity_eq_of_sameParam h,
        show F 0 (K.branch l c).1 = K (K.branch l c).1 from funext (hF.apply_zero _)]
    have hsep : (fun u : ℝ => F (u • w) 0 (2 * π * s) - F (u • w) 0 (2 * π * t)) =
        fun u : ℝ => F (u • w) (K.branch l b).1 (K.branch l b).2 -
          F (u • w) (K.branch l !b).1 (K.branch l !b).2 := funext fun u => congrArg₂ (· - ·)
        (hF.apply_eq_of_sameParam _ h1) (hF.apply_eq_of_sameParam _ h2)
    have hsign : ((K.signsEquiv ε (K.doublePointEquiv l) : ℤ) : ℝ) = w l := by
      rw [signsEquiv_apply, hw]
      by_cases h : ε l <;> simp [h]
    have hw2 : w l * w l = 1 := by rw [hw]; by_cases h : ε l <;> simp [h]
    have hfin : ∀ x : ℝ, 0 < x → 0 < w l * ((2 * π) ^ 2 * w l * x) := fun x hx => by
      rw [show w l * ((2 * π) ^ 2 * w l * x) = w l * w l * ((2 * π) ^ 2 * x) by ring, hw2, one_mul]
      positivity
    have hscale : ∀ (x y z : (EuclideanSpace ℝ (Fin 3))) (a : ℝ),
        Canon.tripleProduct ((2 * π) • x) ((2 * π) • y) (a • z) =
          (2 * π) ^ 2 * a * tripleProduct x y z := by
      intro x y z a
      rw [tripleProduct_eq_other, tripleProduct, tripleProduct]
      simp [Matrix.det_fin_three]
      ring
    have hpos' := hpos 0 l rfl
    rw [hsign, hsep, hv h1, hv h2]
    cases b
    · rw [show (fun u : ℝ => F (u • w) (K.branch l false).1 (K.branch l false).2 -
          F (u • w) (K.branch l !false).1 (K.branch l !false).2) =
        fun u => -(F (u • w) (K.branch l true).1 (K.branch l true).2 -
          F (u • w) (K.branch l false).1 (K.branch l false).2) from
        funext fun u => (neg_sub _ _).symm, deriv.fun_neg, hF.deriv_separation,
        Bool.not_false, Canon.tripleProduct_swap, hscale]
      exact hfin _ hpos'
    · rw [Bool.not_true, hF.deriv_separation, hscale]
      exact hfin _ hpos'
  · funext t
    change _ = F ((1 : ℝ) • w) 0 (2 * π * t)
    rw [one_smul]
    exact Link.toPeriodOneKnot_curve _ t

/-- Every singular knot of period one is the period-one form of a singular link with one
component. -/
theorem exists_toPeriodOneSingularKnot_eq (S : Canon.SingularKnot) :
    ∃ (k : ℕ) (K : MarkedSingularLink (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1 k),
      K.toPeriodOneSingularKnot = S
        := by
  set γ : Fin 1 → ℝ → (EuclideanSpace ℝ (Fin 3)) := fun _ t => S.toFun ((2 * π)⁻¹ * t) with hγ
  have hπ : (2 * π) ≠ 0 := by positivity
  have hd : ∀ t, deriv (γ 0) t = (2 * π)⁻¹ • deriv S.toFun ((2 * π)⁻¹ * t) := fun t =>
    deriv_comp_mul_left _ S.toFun t
  have hc : ∀ p : Fin 1 × ℝ, p = (0, 2 * π * ((2 * π)⁻¹ * p.2)) := fun p =>
    Prod.ext (Subsingleton.elim _ _) (mul_inv_cancel_left₀ hπ _).symm
  have hsame : ∀ p q : Fin 1 × ℝ, SameParam p q ↔
      (((2 * π)⁻¹ * p.2 : ℝ) : UnitAddCircle) = ((2 * π)⁻¹ * q.2 : ℝ) := fun p q => by
    rw [← sameParam_two_pi_mul_iff, ← hc, ← hc]
  obtain ⟨k, K, hK⟩ := exists_of_forall_doublePoint γ
    (fun _ => S.smooth.comp (contDiff_const.mul contDiff_id))
    (fun _ t => by
      simp only [hγ, mul_add]
      rw [inv_mul_cancel₀ hπ]
      exact S.periodic _)
    (fun i t => by
      rw [Subsingleton.elim i 0, hd]
      exact smul_ne_zero (inv_ne_zero hπ) (S.deriv_ne_zero _))
    (fun p q h hne => by
      rw [hsame] at hne
      refine ⟨?_, fun r hr => ?_⟩
      · rw [Subsingleton.elim p.1 0, Subsingleton.elim q.1 0, hd, hd]
        exact MarkedSingularLink.linearIndependent_pair_smul (S.transverse _ _ h hne)
          (inv_ne_zero hπ)
      · simp only [hsame]
        rcases S.eq_or_eq _ _ _ hr (hr.trans h) with h1 | h1 | h1
        · exact Or.inl h1
        · exact Or.inr h1
        · exact absurd h1 hne)
  refine ⟨k, K, ?_⟩
  obtain ⟨f, h₁, h₂, h₃, h₄, h₅, h₆⟩ := S
  have hf : (fun t => K 0 (2 * π * t)) = f := funext fun t => by
    rw [hK]
    exact congrArg f (inv_mul_cancel_left₀ hπ t)
  subst hf
  rfl

end MarkedSingularLink

namespace Link

/-- Every knot of period one has the type of the period-one form of a knot of period `2π`. -/
theorem exists_toPeriodOneKnot_type_eq (L : Canon.Knot) :
    ∃ K : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1, K.toPeriodOneKnot.type = L.type := by
  refine ⟨ofPeriodOne L.1 (finCongr L.2.symm), Canon.Knot.type_eq_of_curve_eq ?_⟩
  funext t
  rw [toPeriodOneKnot_curve, ofPeriodOne_apply,
    inv_mul_cancel_left₀ (by positivity : (2 * π) ≠ 0), Canon.Knot.curve_apply]

/-- A function of knot types is an invariant of order at most `d` on singular knots of period one
exactly when it is one on singular links of period `2π` with one component. -/
theorem isVassilievOfOrderLE_iff_isVassiliev {A : Type*} [AddCommGroup A] (d : ℕ)
    (v : Canon.KnotType → A) :
    IsVassilievOfOrderLE d (fun L : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1 => v
        L.toPeriodOneKnot.type) ↔
      Canon.IsVassiliev (d : ℤ) v := by
  constructor
  · intro h S hS κ hκ
    obtain ⟨k, K, rfl⟩ := MarkedSingularLink.exists_toPeriodOneSingularKnot_eq S
    rw [K.numDoublePoints_toPeriodOne, Nat.cast_lt] at hS
    obtain ⟨F, hF, hfr⟩ := Clasper.exists_isUnfolding_isPositiveFrame finrank_euclideanSpace_fin
      (Manifold.Orientation.euclidean 3) K
    have hpos := fun u j hu =>
      (Clasper.isPositiveFrame_euclidean_iff_tripleProduct _ _ _ _).1 (hfr u j hu)
    rw [K.resolutionSum_toPeriodOne, ← h.2 k K _ hS hF.isUnsignedResolution]
    exact Finset.sum_congr rfl fun ε _ => by
      rw [(hκ _).unique (hF.isResolution_link hpos ε)]
  · intro h
    refine (isVassilievOfOrderLE_iff_forall_pos d _).2
      ⟨fun L L' e => congrArg v (type_toPeriodOneKnot_eq_iff.2 e),
        fun k K F T hk hF hpos hT => ?_⟩
    set κ := fun σ => (hF.link (fun j => if K.signsEquiv.symm σ j then 1 else -1)
      (MarkedSingularLink.IsUnfolding.corner_ne_zero _)).toPeriodOneKnot.type
    have hκ : ∀ σ, K.toPeriodOneSingularKnot.IsResolution σ (κ σ) := fun σ => by
      have h := hF.isResolution_link hpos (K.signsEquiv.symm σ)
      rwa [Equiv.apply_symm_apply] at h
    rw [← h _ (by rw [K.numDoublePoints_toPeriodOne]; exact_mod_cast hk) κ hκ,
      K.resolutionSum_toPeriodOne]
    refine Finset.sum_congr rfl fun ε _ => ?_
    simp only [κ, Equiv.symm_apply_apply]
    congr 3
    exact congrArg _ (Link.ext fun i t => hT ε i t)

/-- The alternating sums over resolutions of more than `d` double points are killed by every
invariant of order at most `d`. -/
theorem closure_resolutionSum_le_ker {A : Type*} [AddCommGroup A] {d : ℤ}
    {v : Canon.KnotType → A} (hv : Canon.IsVassiliev d v) :
    AddSubgroup.closure {x | ∃ (S : Canon.SingularKnot)
      (κ : (S.doublePoints → ℤˣ) → Canon.KnotType), d < S.numDoublePoints ∧
        (∀ ε, S.IsResolution ε (κ ε)) ∧ x = S.resolutionSum κ FreeAbelianGroup.of} ≤
      (FreeAbelianGroup.lift v).ker := by
  refine (AddSubgroup.closure_le _).2 ?_
  rintro x ⟨S, κ, hS, hκ, rfl⟩
  rw [SetLike.mem_coe, AddMonoidHom.mem_ker, Canon.SingularKnot.resolutionSum, map_sum,
    ← hv S hS κ hκ, Canon.SingularKnot.resolutionSum]
  simp only [map_zsmul, FreeAbelianGroup.lift_apply_of]

/-- An additive map keeps the order of an invariant. -/
theorem isVassiliev_map {A : Type*} [AddCommGroup A] {B : Type*} [AddCommGroup B] {d : ℤ}
    {v : Canon.KnotType → A} (hv : Canon.IsVassiliev d v) (φ : A →+ B) :
    Canon.IsVassiliev d fun κ => φ (v κ) := by
  intro S hS κ hκ
  rw [← map_zero φ, ← hv S hS κ hκ, Canon.SingularKnot.resolutionSum,
    Canon.SingularKnot.resolutionSum, map_sum]
  exact Finset.sum_congr rfl fun ε _ => (map_zsmul φ _ _).symm

/-- Invariants with values in a group of one universe decide `d`-equivalence. -/
theorem isNEquivalent_iff_forall_isVassiliev {d : ℕ} {K K' : Canon.Knot} :
    Canon.IsNEquivalent d K K' ↔ ∀ (A : Type u) [AddCommGroup A] (v : Canon.KnotType → A),
      Canon.IsVassiliev (d : ℤ) v → v K.type = v K'.type := by
  let W : AddSubgroup (FreeAbelianGroup Canon.KnotType) :=
    AddSubgroup.closure {x | ∃ (S : Canon.SingularKnot)
      (κ : (S.doublePoints → ℤˣ) → Canon.KnotType), (d : ℤ) < S.numDoublePoints ∧
        (∀ ε, S.IsResolution ε (κ ε)) ∧ x = S.resolutionSum κ FreeAbelianGroup.of}
  let Q := FreeAbelianGroup Canon.KnotType ⧸ W
  have hQ : Canon.IsVassiliev (d : ℤ)
      fun κ => (QuotientAddGroup.mk (FreeAbelianGroup.of κ) : Q) := by
    intro S hS κ hκ
    have hmem : S.resolutionSum κ FreeAbelianGroup.of ∈ W :=
      AddSubgroup.subset_closure ⟨S, κ, hS, hκ, rfl⟩
    rw [← (show QuotientAddGroup.mk' W (S.resolutionSum κ FreeAbelianGroup.of) = (0 : Q) from
      (QuotientAddGroup.eq_zero_iff _).2 hmem),
      Canon.SingularKnot.resolutionSum, Canon.SingularKnot.resolutionSum, map_sum]
    exact Finset.sum_congr rfl fun ε _ =>
      (map_zsmul (QuotientAddGroup.mk' W) _ (FreeAbelianGroup.of (κ ε))).symm
  constructor
  · intro h A _ v hv
    have h0 := closure_resolutionSum_le_ker hv (QuotientAddGroup.eq_iff_sub_mem.1 (h Q _ hQ))
    rwa [AddMonoidHom.mem_ker, map_sub, FreeAbelianGroup.lift_apply_of,
      FreeAbelianGroup.lift_apply_of, sub_eq_zero] at h0
  · intro h A _ v hv
    have h1 := h (ULift.{u} Q) _
      (isVassiliev_map hQ AddEquiv.ulift.symm.toAddMonoidHom)
    have h2 : FreeAbelianGroup.of K.type - FreeAbelianGroup.of K'.type ∈ W :=
      QuotientAddGroup.eq_iff_sub_mem.1 (congrArg ULift.down h1)
    have h0 := closure_resolutionSum_le_ker hv h2
    rwa [AddMonoidHom.mem_ker, map_sub, FreeAbelianGroup.lift_apply_of,
      FreeAbelianGroup.lift_apply_of, sub_eq_zero] at h0

/-- Two knots that no invariant of order at most `d` tells apart are `d`-equivalent, and
conversely. -/
theorem forall_isVassilievOfOrderLE_eq_iff_isNEquivalent {d : ℕ} {L L' : Link (𝓡 3) (EuclideanSpace
    ℝ (Fin 3)) 1} :
    (∀ (A : Type u) [AddCommGroup A] (v : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1 → A),
        IsVassilievOfOrderLE d v → v L = v L') ↔
      Canon.IsNEquivalent d L.toPeriodOneKnot L'.toPeriodOneKnot := by
  rw [isNEquivalent_iff_forall_isVassiliev.{u}]
  constructor
  · intro h A _ v hv
    exact h A _ ((isVassilievOfOrderLE_iff_isVassiliev d v).2 hv)
  · intro h A _ v hv
    classical
    set w : Canon.KnotType → A := fun κ =>
      if e : ∃ M : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1, M.toPeriodOneKnot.type = κ then v
          e.choose else 0
    have hw : ∀ M : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1, w M.toPeriodOneKnot.type = v M := fun M
        => by
      have e : ∃ N : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1, N.toPeriodOneKnot.type =
          M.toPeriodOneKnot.type := ⟨M, rfl⟩
      simp only [w, dif_pos e]
      exact hv.1 _ _ (type_toPeriodOneKnot_eq_iff.1 e.choose_spec)
    rw [← hw L, ← hw L']
    refine h A w ((isVassilievOfOrderLE_iff_isVassiliev d w).1 ?_)
    simpa only [hw] using hv

end Link

end Knot
