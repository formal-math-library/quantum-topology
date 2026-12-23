import Canon.BMW.MinusTrace
import Canon.Lemmas.BMW.KauffmanTrace
import Canon.Lemmas.BMW.MinusPlus
import Canon.Lemmas.BMW.MinusTrace
import Canon.Lemmas.BMW.MinusTraceComm
import Canon.Lemmas.LinkPoly.KauffmanExistence
import Mathlib.Analysis.Complex.Basic

/-!
# The Markov trace and the adjoint at complex parameters

For complex `r`, `q` with `q - q⁻¹` and the loop value not zero the Markov trace on the tower
`D_n(r, q)` exists: it is the trace of Kauffman's invariant, carried over by the change of
variables `g ↦ i g`, `e ↦ -e`. When `r` and `q` lie on the unit circle the assignment
`g ↦ g⁻¹`, `e ↦ e` extends to a conjugate-linear anti-involution, for which the trace sends
adjoints to conjugates.

## Main results

* `BWMAlgebra.exists_isMarkovTrace`: existence.
* `BWMAlgebra.adjointMap`: the anti-involution, with `BWMAlgebra.adjointMap_adjointMap` and
  `BWMAlgebra.IsMarkovTrace.map_adjointMap`.
-/

open ComplexConjugate

namespace BWMAlgebra

/-- The values of a Markov family of the plus form at the inclusions. -/
theorem markovFamily_apply_incl {R : Type*} [CommRing R] {a z : Rˣ}
    {τ : ∀ n, BMWAlgebraB R a z n →ₗ[R] R} (hτ : BMWAlgebraB.IsMarkovFamily a z τ) {m n : ℕ}
    (h : m ≤ n) (x : BMWAlgebraB R a z m) : τ n (BMWAlgebraB.incl a z h x) = τ m x := by
  induction n, h using Nat.le_induction with
  | base =>
    congr 1
    have h : (BMWAlgebraB.incl a z (le_refl m)) = AlgHom.id R _ :=
      BMWAlgebraB.algHom_ext a z (fun i => BMWAlgebraB.incl_g a z _ i)
        (fun i => BMWAlgebraB.incl_e a z _ i)
    exact AlgHom.congr_fun h x
  | succ n h ih =>
    rw [← BMWAlgebraB.incl_incl a z h (Nat.le_succ n), hτ.tower, ih]

/-- **Existence of the Markov trace** on the tower `D_n(r, q)` over the complex numbers. -/
theorem exists_isMarkovTrace (r q : ℂˣ) (hq : (q : ℂ) - (q : ℂ)⁻¹ ≠ 0)
    (hd : loopValue (r : ℂ) q ≠ 0) :
    ∃ tr : ∀ n : ℕ, BWMAlgebra ℂ r (loopValue (r : ℂ) q) ((q : ℂ)⁻¹ - q) n →ₗ[ℂ] ℂ,
      IsMarkovTrace r q tr := by
  set d := loopValue (r : ℂ) q with hd'
  set z₀ := (q : ℂ)⁻¹ - q with hz₀
  have hz₀0 : z₀ ≠ 0 := by
    intro h; apply hq; rw [hz₀] at h; linear_combination -h
  let j : ℂˣ := Units.mk0 Complex.I Complex.I_ne_zero
  have hj : (j : ℂ) * j = -1 := Complex.I_mul_I
  let a : ℂˣ := j * r
  let z : ℂˣ := j * Units.mk0 z₀ hz₀0
  have hlam : j⁻¹ * a = r := inv_mul_cancel_left _ _
  have hz : ((j⁻¹ * z : ℂˣ) : ℂ) = z₀ := by simp [z]
  have hdel : -BMWAlgebraB.delta a z = d := by
    rw [BMWAlgebraB.delta_eq_div, hd', loopValue]
    have h1 : (a : ℂ) + (a : ℂ)⁻¹ = Complex.I * ((r : ℂ) - (r : ℂ)⁻¹) := by
      simp only [a, Units.val_mul, Units.val_mk0, j, mul_inv, Complex.inv_I]
      ring
    rw [h1, show (z : ℂ) = Complex.I * z₀ by rfl, mul_div_mul_left _ _ Complex.I_ne_zero, hz₀,
      ← neg_sub (q : ℂ), div_neg]
    ring
  have hrel : ∀ n, Relations r d z₀
      (fun i : Fin (n - 1) => j • BMWAlgebraB.g a z i) (fun i => -BMWAlgebraB.e a z i) := by
    intro n
    simpa only [hlam, hdel, hz] using relations_plus (n := n) a z j hj
  let ρ : ∀ n, BWMAlgebra ℂ r d z₀ n →ₐ[ℂ] BMWAlgebraB ℂ a z n := fun n => lift (hrel n)
  have hρincl : ∀ {m n : ℕ} (h : m ≤ n) (x : BWMAlgebra ℂ r d z₀ m),
      ρ n (incl r d z₀ h x) = BMWAlgebraB.incl a z h (ρ m x) := by
    intro m n h x
    refine AlgHom.congr_fun (φ₁ := (ρ n).comp (incl r d z₀ h))
      (φ₂ := (BMWAlgebraB.incl a z h).comp (ρ m)) (algHom_ext (fun i => ?_) fun i => ?_) x
    · simp [ρ, Units.smul_def, BMWAlgebraB.incl_g]
    · simp [ρ, BMWAlgebraB.incl_e]
  have hdelta : BMWAlgebraB.delta a z ≠ 0 := by
    intro h; apply hd; rw [← hdel, h, neg_zero]
  obtain ⟨Λ, hΛ⟩ := LinkPoly.exists_isKauffmanLambda a (z : ℂ) (BMWAlgebraB.delta a z) (by
    rw [BMWAlgebraB.delta, sub_add_cancel, mul_comm, Units.inv_mul_cancel_right])
  obtain ⟨τ, hτ, -⟩ := BMWAlgebraB.exists_isMarkovFamily_of_isKauffmanLambda hdelta hΛ
  have hone : ∀ n, τ n 1 = 1 := by
    intro n
    rcases n with _ | n
    · rw [← hτ.tower 0 1, map_one]; exact hτ.one
    · have h := markovFamily_apply_incl hτ (Nat.le_add_left 1 n) 1
      rwa [map_one, hτ.one] at h
  have hval : ∀ n (x : BMWAlgebraB ℂ a z (n + 1)),
      τ (n + 2) (BMWAlgebraB.incl a z (Nat.le_succ (n + 1)) x *
          ρ (n + 2) (g (n := n + 2) r d z₀ (Fin.last n) : BWMAlgebra ℂ r d z₀ (n + 2))) =
        (r : ℂ) / d * τ (n + 1) x ∧
      τ (n + 2) (BMWAlgebraB.incl a z (Nat.le_succ (n + 1)) x *
          ρ (n + 2) (e (n := n + 2) r d z₀ (Fin.last n))) = 1 / d * τ (n + 1) x := by
    intro n x
    have h1 := hτ.mul_g n x
    have h2 := hτ.mul_e n x
    simp only [smul_eq_mul] at h1 h2
    constructor
    · simp only [ρ, lift_g, Units.val_smul, Units.smul_def, mul_smul_comm, map_smul, smul_eq_mul]
      have hI : (j : ℂ) * (a : ℂ) = -(r : ℂ) := by
        simp only [a, Units.val_mul, ← mul_assoc, hj, neg_one_mul]
      rw [← hdel, div_mul_eq_mul_div, eq_div_iff (neg_ne_zero.2 hdelta)]
      linear_combination (-(j : ℂ)) * h1 + (-τ (n + 1) x) * hI
    · simp only [ρ, lift_e, mul_neg, map_neg]
      rw [← hdel, div_mul_eq_mul_div, eq_div_iff (neg_ne_zero.2 hdelta)]
      linear_combination h2
  refine ⟨fun n => τ n ∘ₗ (ρ n).toLinearMap, ⟨?_, ?_, ?_, ?_, ?_⟩⟩
  · intro n x y
    simp only [LinearMap.comp_apply, AlgHom.toLinearMap_apply, map_mul]
    exact hτ.comm n _ _
  · intro n
    simp only [LinearMap.comp_apply, AlgHom.toLinearMap_apply, map_one, hone]
  rotate_left 2
  · intro n A B χ hχ
    show τ (n + 2) (ρ (n + 2) (incl r d z₀ (Nat.le_succ (n + 1)) A * χ *
      incl r d z₀ (Nat.le_succ (n + 1)) B)) =
        τ (n + 1) (ρ (n + 1) (A * B)) * τ (n + 2) (ρ (n + 2) χ)
    rw [map_mul (ρ (n + 2)), map_mul (ρ (n + 2)), map_mul (ρ (n + 1)), hρincl, hρincl]
    have key : ∀ c, (∀ x, τ (n + 2) (BMWAlgebraB.incl a z (Nat.le_succ (n + 1)) x * ρ (n + 2) χ) =
        c * τ (n + 1) x) →
        τ (n + 2) (BMWAlgebraB.incl a z (Nat.le_succ (n + 1)) (ρ (n + 1) A) * ρ (n + 2) χ *
          BMWAlgebraB.incl a z (Nat.le_succ (n + 1)) (ρ (n + 1) B)) =
          τ (n + 1) (ρ (n + 1) A * ρ (n + 1) B) * τ (n + 2) (ρ (n + 2) χ) := by
      intro c hc
      have h1 := hc 1
      rw [map_one, one_mul, hone, mul_one] at h1
      rw [hτ.comm, ← mul_assoc, ← map_mul, hc, h1, hτ.comm (n + 1), mul_comm]
    rcases hχ with rfl | rfl | rfl
    · exact key _ fun x => (hval n x).1
    · exact key _ fun x => (hval n x).2
    · exact key 1 fun x => by rw [map_one, mul_one, one_mul, hτ.tower]
  all_goals
    intro n i
    have hi : i.val + 2 ≤ n := by have := i.isLt; omega
    have hlast : Fin.castLE (Nat.sub_le_sub_right hi 1) (Fin.last i.val : Fin (i.val + 2 - 1)) =
        i := Fin.ext rfl
    obtain ⟨h1, h2⟩ := hval i.val 1
    simp only [map_one, one_mul, hone, mul_one] at h1 h2
    simp only [LinearMap.comp_apply, AlgHom.toLinearMap_apply]
  · conv_lhs => rw [← hlast]
    rw [← incl_g r d z₀ hi, hρincl, markovFamily_apply_incl hτ hi]
    exact h1
  · conv_lhs => rw [← hlast]
    rw [← incl_e r d z₀ hi, hρincl, markovFamily_apply_incl hτ hi]
    exact h2

section Adjoint

/-- The opposite algebra with the conjugate action of the scalars, the target of the adjoint. -/
def Twist (A : Type*) : Type _ := Aᵐᵒᵖ

variable {A : Type*} [Ring A] [Algebra ℂ A]

/-- The ring structure of the opposite algebra. -/
instance : Ring (Twist A) := inferInstanceAs (Ring Aᵐᵒᵖ)

/-- The conjugate action of the scalars. -/
noncomputable instance : Algebra ℂ (Twist A) :=
  RingHom.toAlgebra' ((algebraMap ℂ Aᵐᵒᵖ).comp (starRingEnd ℂ))
    fun c x => Algebra.commutes (R := ℂ) (A := Aᵐᵒᵖ) (conj c) x

/-- An element of the algebra, read in the twisted opposite algebra. -/
def Twist.mk (x : A) : Twist A := MulOpposite.op x

/-- The element underlying one of the twisted opposite algebra. -/
def Twist.out (x : Twist A) : A := MulOpposite.unop x

/-- The scalars act on the twisted opposite algebra by their conjugates. -/
theorem Twist.smul_mk (c : ℂ) (x : A) : c • Twist.mk x = Twist.mk (conj c • x) := by
  rw [Algebra.smul_def]
  change (algebraMap ℂ Aᵐᵒᵖ) (conj c) * MulOpposite.op x = MulOpposite.op (conj c • x)
  rw [← Algebra.smul_def, MulOpposite.op_smul]

variable {r q : ℂˣ} (hr : conj (r : ℂ) = (r : ℂ)⁻¹) (hqc : conj (q : ℂ) = (q : ℂ)⁻¹)
  (hq : (q : ℂ) - (q : ℂ)⁻¹ ≠ 0) {n : ℕ}

omit hr hqc in
/-- The parameters satisfy `λ⁻¹ - λ = z (δ - 1)`. -/
theorem inv_sub_eq_mul_loopValue (hq : (q : ℂ) - (q : ℂ)⁻¹ ≠ 0) :
    ((r⁻¹ : ℂˣ) : ℂ) - r = ((q : ℂ)⁻¹ - q) * (loopValue (r : ℂ) q - 1) := by
  rw [Units.val_inv_eq_inv_val, loopValue, add_sub_cancel_right,
    show ((q : ℂ)⁻¹ - q) = -((q : ℂ) - (q : ℂ)⁻¹) by ring, neg_mul, mul_div_cancel₀ _ hq, neg_sub]

include hr hqc hq in
/-- The inverse crossings and the cups over caps satisfy the relations in the twisted opposite
algebra. -/
theorem relations_twist (n : ℕ) :
    Relations r (loopValue (r : ℂ) q) ((q : ℂ)⁻¹ - q)
      (fun i : Fin (n - 1) =>
        (⟨Twist.mk ((g r (loopValue (r : ℂ) q) ((q : ℂ)⁻¹ - q) i)⁻¹ :
            (BWMAlgebra ℂ r (loopValue (r : ℂ) q) ((q : ℂ)⁻¹ - q) n)ˣ).val,
          Twist.mk (g r (loopValue (r : ℂ) q) ((q : ℂ)⁻¹ - q) i :
            (BWMAlgebra ℂ r (loopValue (r : ℂ) q) ((q : ℂ)⁻¹ - q) n)ˣ).val,
          congrArg MulOpposite.op (Units.mul_inv _), congrArg MulOpposite.op (Units.inv_mul _)⟩ :
          (Twist (BWMAlgebra ℂ r (loopValue (r : ℂ) q) ((q : ℂ)⁻¹ - q) n))ˣ))
      (fun i => Twist.mk (e r (loopValue (r : ℂ) q) ((q : ℂ)⁻¹ - q) i)) := by
  have hR := relations (n := n) r (loopValue (r : ℂ) q) ((q : ℂ)⁻¹ - q)
  have hmul : ∀ x y : BWMAlgebra ℂ r (loopValue (r : ℂ) q) ((q : ℂ)⁻¹ - q) n,
      Twist.mk x * Twist.mk y = Twist.mk (y * x) := fun _ _ => rfl
  have hconjd : conj (loopValue (r : ℂ) q) = loopValue (r : ℂ) q := by
    simp only [loopValue, map_add, map_div₀, map_sub, map_inv₀, hr, hqc, _root_.map_one, inv_inv]
    rw [← neg_sub (r : ℂ), ← neg_sub (q : ℂ), neg_div_neg_eq]
  have hrinv : conj ((r⁻¹ : ℂˣ) : ℂ) = (r : ℂ) := by
    rw [Units.val_inv_eq_inv_val, map_inv₀, hr, inv_inv]
  have hconjz : conj ((q : ℂ)⁻¹ - q) = -((q : ℂ)⁻¹ - q) := by
    rw [map_sub, map_inv₀, hqc, inv_inv, neg_sub]
  refine ⟨fun i => ?_, fun i k h => ?_, fun i k h => ?_, fun i k h => ?_, fun i k h => ?_,
    fun i k h => ?_, fun i k h => ?_, fun i k h => ?_, fun i => ?_, fun i => ?_, fun i => ?_,
    fun i k h => ?_⟩
  · rw [hmul, Twist.smul_mk, hconjd, hR.e_mul_e]
  · simp only [hmul]
    congr 1
    have h' : g r (loopValue (r : ℂ) q) ((q : ℂ)⁻¹ - q) i * g r (loopValue (r : ℂ) q)
        ((q : ℂ)⁻¹ - q) k * g r (loopValue (r : ℂ) q) ((q : ℂ)⁻¹ - q) i =
        g r (loopValue (r : ℂ) q) ((q : ℂ)⁻¹ - q) k * g r (loopValue (r : ℂ) q) ((q : ℂ)⁻¹ - q) i *
            g r (loopValue (r : ℂ) q) ((q : ℂ)⁻¹ - q) k := Units.ext (hR.braid i k h)
    have h'' := congrArg (fun u : (BWMAlgebra ℂ r (loopValue (r : ℂ) q) ((q : ℂ)⁻¹ - q) n)ˣ =>
        ((u⁻¹ : (BWMAlgebra ℂ r (loopValue (r : ℂ) q) ((q : ℂ)⁻¹ - q) n)ˣ) : BWMAlgebra ℂ r
        (loopValue (r : ℂ) q) ((q : ℂ)⁻¹ - q) n)) h'
    simpa only [mul_inv_rev, Units.val_mul, mul_assoc] using h''
  · simp only [hmul]
    congr 1
    exact (Commute.units_inv_right (Commute.units_inv_left (hR.g_comm i k h))).symm.eq
  · simp only [hmul]
    congr 1
    exact (Commute.units_inv_left (hR.g_e_comm i k h)).symm.eq
  · simp only [hmul, hR.e_comm i k h]
  · simp only [hmul, ← mul_assoc, hR.e_e_e i k h]
  · simp only [hmul]
    congr 1
    rw [← mul_assoc, e_mul_inv_of_dist (i := i) (j := k) r (loopValue (r : ℂ) q) ((q : ℂ)⁻¹ - q) h,
      Units.mul_inv_cancel_right]
  · simp only [hmul]
    congr 1
    rw [inv_mul_e_of_dist (i := i) (j := k) r (loopValue (r : ℂ) q) ((q : ℂ)⁻¹ - q) h, mul_assoc
        (g r (loopValue (r : ℂ) q) ((q : ℂ)⁻¹ - q) i : BWMAlgebra ℂ r (loopValue (r : ℂ) q)
        ((q : ℂ)⁻¹ - q) n),
      Units.inv_mul_cancel_left]
  · show Twist.mk ((g r (loopValue (r : ℂ) q) ((q : ℂ)⁻¹ - q) i)⁻¹ :
      (BWMAlgebra ℂ r (loopValue (r : ℂ) q) ((q : ℂ)⁻¹ - q) n)ˣ).val -
      Twist.mk (g r (loopValue (r : ℂ) q) ((q : ℂ)⁻¹ - q) i :
      (BWMAlgebra ℂ r (loopValue (r : ℂ) q) ((q : ℂ)⁻¹ - q) n)ˣ).val =
      ((q : ℂ)⁻¹ - q) • (Twist.mk (e r (loopValue (r : ℂ) q) ((q : ℂ)⁻¹ - q) i) - 1)
    have hsub : Twist.mk (e r (loopValue (r : ℂ) q) ((q : ℂ)⁻¹ - q) i) - 1 = Twist.mk
        (e r (loopValue (r : ℂ) q) ((q : ℂ)⁻¹ - q) i - 1) := rfl
    rw [hsub, Twist.smul_mk, hconjz, neg_smul, ← hR.skein i, neg_sub]
    rfl
  · simp only [hmul, Twist.smul_mk, hrinv]
    congr 1
    rw [Units.mul_inv_eq_iff_eq_mul, smul_mul_assoc, hR.e_mul_g, smul_smul,
      Units.mul_inv, one_smul]
  · simp only [hmul, Twist.smul_mk, hrinv]
    congr 1
    rw [Units.inv_mul_eq_iff_eq_mul, mul_smul_comm, hR.g_mul_e, smul_smul, Units.mul_inv,
      one_smul]
  · simp only [hmul, Twist.smul_mk, hr]
    congr 1
    rw [g_inv_eq, ← mul_assoc, mul_sub, mul_smul_comm, mul_sub, mul_one, sub_mul, hR.e_g_e i k h,
      smul_mul_assoc, sub_mul, hR.e_e_e i k h, hR.e_mul_e,
      show (r : ℂ)⁻¹ = (r : ℂ) + ((q : ℂ)⁻¹ - q) * (loopValue (r : ℂ) q - 1) by
        rw [← inv_sub_eq_mul_loopValue hq, Units.val_inv_eq_inv_val]; ring]
    module

/-- **The adjoint**: the conjugate-linear anti-involution with `g ↦ g⁻¹` and `e ↦ e`. -/
noncomputable def adjointMap (n : ℕ) : BWMAlgebra ℂ r (loopValue (r : ℂ) q) ((q : ℂ)⁻¹ - q) n →
    BWMAlgebra ℂ r (loopValue (r : ℂ) q) ((q : ℂ)⁻¹ - q) n :=
  fun x => Twist.out (lift (relations_twist hr hqc hq n) x)

/-- The adjoint of a sum. -/
theorem adjointMap_add (x y : BWMAlgebra ℂ r (loopValue (r : ℂ) q) ((q : ℂ)⁻¹ - q) n) :
    adjointMap hr hqc hq n (x + y) = adjointMap hr hqc hq n x + adjointMap hr hqc hq n y :=
  congrArg Twist.out (map_add _ x y)

/-- The adjoint of a product. -/
theorem adjointMap_mul (x y : BWMAlgebra ℂ r (loopValue (r : ℂ) q) ((q : ℂ)⁻¹ - q) n) :
    adjointMap hr hqc hq n (x * y) = adjointMap hr hqc hq n y * adjointMap hr hqc hq n x :=
  congrArg Twist.out (map_mul _ x y)

/-- The adjoint is conjugate-linear. -/
theorem adjointMap_smul (c : ℂ) (x : BWMAlgebra ℂ r (loopValue (r : ℂ) q) ((q : ℂ)⁻¹ - q) n) :
    adjointMap hr hqc hq n (c • x) = conj c • adjointMap hr hqc hq n x := by
  show Twist.out _ = _
  rw [map_smul]
  exact congrArg Twist.out (Twist.smul_mk c _)

/-- The adjoint of a crossing. -/
theorem adjointMap_g (i : Fin (n - 1)) :
    adjointMap hr hqc hq n (g r (loopValue (r : ℂ) q) ((q : ℂ)⁻¹ - q) i : BWMAlgebra ℂ r
        (loopValue (r : ℂ) q) ((q : ℂ)⁻¹ - q) n) =
        ((g r (loopValue (r : ℂ) q) ((q : ℂ)⁻¹ - q) i)⁻¹ :
        (BWMAlgebra ℂ r (loopValue (r : ℂ) q) ((q : ℂ)⁻¹ - q) n)ˣ) :=
  congrArg Twist.out (lift_g (relations_twist hr hqc hq n) i)

/-- The adjoint of the inverse of a crossing. -/
theorem adjointMap_g_inv (i : Fin (n - 1)) :
    adjointMap hr hqc hq n ((g r (loopValue (r : ℂ) q) ((q : ℂ)⁻¹ - q) i)⁻¹ :
        (BWMAlgebra ℂ r (loopValue (r : ℂ) q) ((q : ℂ)⁻¹ - q) n)ˣ) =
        (g r (loopValue (r : ℂ) q) ((q : ℂ)⁻¹ - q) i : BWMAlgebra ℂ r (loopValue (r : ℂ) q)
        ((q : ℂ)⁻¹ - q) n) :=
  congrArg Twist.out (lift_g_inv (relations_twist hr hqc hq n) i)

/-- The adjoint of a cup over a cap. -/
theorem adjointMap_e (i : Fin (n - 1)) :
    adjointMap hr hqc hq n (e r (loopValue (r : ℂ) q) ((q : ℂ)⁻¹ - q) i) = e r
        (loopValue (r : ℂ) q) ((q : ℂ)⁻¹ - q) i :=
  congrArg Twist.out (lift_e (relations_twist hr hqc hq n) i)

/-- The adjoint fixes the unit. -/
theorem adjointMap_one : adjointMap hr hqc hq n 1 = 1 :=
  congrArg Twist.out (map_one (lift (relations_twist hr hqc hq n)))

/-- The adjoint of a scalar. -/
theorem adjointMap_algebraMap (c : ℂ) :
    adjointMap hr hqc hq n (algebraMap ℂ (BWMAlgebra ℂ r (loopValue (r : ℂ) q) ((q : ℂ)⁻¹ - q) n)
        c) = algebraMap ℂ (BWMAlgebra ℂ r (loopValue (r : ℂ) q) ((q : ℂ)⁻¹ - q) n) (conj c) := by
  rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one, adjointMap_smul,
    adjointMap_one]

/-- The adjoint is an involution. -/
theorem adjointMap_adjointMap (x : BWMAlgebra ℂ r (loopValue (r : ℂ) q) ((q : ℂ)⁻¹ - q) n) :
    adjointMap hr hqc hq n (adjointMap hr hqc hq n x) = x := by
  induction x using BWMAlgebra.induction with
  | halg c => rw [adjointMap_algebraMap, adjointMap_algebraMap, Complex.conj_conj]
  | hg i => rw [adjointMap_g, adjointMap_g_inv]
  | hginv i => rw [adjointMap_g_inv, adjointMap_g]
  | he i => rw [adjointMap_e, adjointMap_e]
  | hadd x y hx hy => rw [adjointMap_add, adjointMap_add, hx, hy]
  | hmul x y hx hy => rw [adjointMap_mul, adjointMap_mul, hx, hy]

/-- The adjoint commutes with the maps of the tower. -/
theorem adjointMap_incl {m : ℕ} (h : m ≤ n)
    (x : BWMAlgebra ℂ r (loopValue (r : ℂ) q) ((q : ℂ)⁻¹ - q) m) :
    adjointMap hr hqc hq n (incl r (loopValue (r : ℂ) q) ((q : ℂ)⁻¹ - q) h x) = incl r
        (loopValue (r : ℂ) q) ((q : ℂ)⁻¹ - q) h (adjointMap hr hqc hq m x) := by
  induction x using BWMAlgebra.induction with
  | halg c => simp only [AlgHom.commutes, adjointMap_algebraMap]
  | hg i => simp only [incl_g, adjointMap_g, incl_g_inv]
  | hginv i => simp only [incl_g, adjointMap_g_inv, incl_g_inv]
  | he i => simp only [incl_e, adjointMap_e]
  | hadd x y hx hy => simp only [map_add, adjointMap_add, hx, hy]
  | hmul x y hx hy => simp only [map_mul, adjointMap_mul, hx, hy]

/-- **The trace sends adjoints to conjugates.** -/
theorem IsMarkovTrace.map_adjointMap (hd : loopValue (r : ℂ) q ≠ 0)
    {tr : ∀ n : ℕ, BWMAlgebra ℂ r (loopValue (r : ℂ) q) ((q : ℂ)⁻¹ - q) n →ₗ[ℂ] ℂ}
        (h : IsMarkovTrace r q tr) (n : ℕ)
        (x : BWMAlgebra ℂ r (loopValue (r : ℂ) q) ((q : ℂ)⁻¹ - q) n) :
    tr n (adjointMap hr hqc hq n x) = conj (tr n x) := by
  let σ : ∀ n : ℕ, BWMAlgebra ℂ r (loopValue (r : ℂ) q) ((q : ℂ)⁻¹ - q) n →ₗ[ℂ] ℂ := fun n =>
    { toFun := fun x => conj (tr n (adjointMap hr hqc hq n x))
      map_add' := fun x y => by rw [adjointMap_add, map_add, map_add]
      map_smul' := fun c x => by
        rw [adjointMap_smul, map_smul, RingHom.id_apply, smul_eq_mul, map_mul, Complex.conj_conj,
          smul_eq_mul] }
  have hσ : ∀ n x, σ n x = conj (tr n (adjointMap hr hqc hq n x)) := fun _ _ => rfl
  have hconjd : conj (loopValue (r : ℂ) q) = loopValue (r : ℂ) q := by
    simp only [loopValue, map_add, map_div₀, map_sub, map_inv₀, hr, hqc, _root_.map_one, inv_inv]
    rw [← neg_sub (r : ℂ), ← neg_sub (q : ℂ), neg_div_neg_eq]
  have hginv : ∀ (n : ℕ) (A : BWMAlgebra ℂ r (loopValue (r : ℂ) q) ((q : ℂ)⁻¹ - q) (n + 1)),
      tr (n + 2) (incl r (loopValue (r : ℂ) q) ((q : ℂ)⁻¹ - q) (Nat.le_succ (n + 1)) A *
        ((g (n := n + 2) r (loopValue (r : ℂ) q) ((q : ℂ)⁻¹ - q) (Fin.last n))⁻¹ :
            (BWMAlgebra ℂ r (loopValue (r : ℂ) q) ((q : ℂ)⁻¹ - q) (n + 2))ˣ)) =
      tr (n + 1) A * ((r : ℂ)⁻¹ / (loopValue (r : ℂ) q)) := by
    intro n A
    rw [g_inv_eq, mul_sub, mul_smul_comm, mul_sub, mul_one, map_sub, map_smul, map_sub,
      h.map_incl_mul_g, h.map_incl_mul_e, h.map_incl, smul_eq_mul]
    have h1 := inv_sub_eq_mul_loopValue (r := r) hq
    rw [Units.val_inv_eq_inv_val] at h1
    have h2 : ∀ T R Z d : ℂ, d ≠ 0 →
        T * (R / d) - Z * (T * (1 / d) - T) = T * ((R + Z * (d - 1)) / d) := by
      intro T R Z d hd; field_simp; ring
    rw [h2 _ _ _ _ hd, show (r : ℂ) + ((q : ℂ)⁻¹ - q) * (loopValue (r : ℂ) q - 1) = (r : ℂ)⁻¹ by
        linear_combination -h1]
  have hS : IsMarkovTrace r q σ := by
    refine ⟨fun n x y => ?_, fun n => ?_, fun n i => ?_, fun n i => ?_, fun n A B χ hχ => ?_⟩
    · rw [hσ, hσ, adjointMap_mul, adjointMap_mul, h.map_mul_comm]
    · rw [hσ, adjointMap_one, h.map_one, _root_.map_one]
    · rw [hσ, adjointMap_g, h.map_g_inv hq hd, map_div₀, map_inv₀, hr, inv_inv, hconjd]
    · rw [hσ, adjointMap_e, h.map_e, map_div₀, _root_.map_one, hconjd]
    · rw [hσ, hσ, hσ, adjointMap_mul, adjointMap_mul, adjointMap_mul, adjointMap_incl,
        adjointMap_incl, ← map_mul (starRingEnd ℂ)]
      congr 1
      rcases hχ with rfl | rfl | rfl
      · rw [adjointMap_g, h.map_g_inv hq hd, ← mul_assoc, h.map_mul_comm, ← mul_assoc,
          ← map_mul, hginv, h.map_mul_comm (n + 1)]
      · rw [adjointMap_e, ← mul_assoc, h.map_mul_comm, ← mul_assoc, ← map_mul, h.map_incl_mul_e,
          h.map_e, h.map_mul_comm (n + 1)]
      · rw [adjointMap_one, one_mul, ← map_mul, h.map_incl, h.map_one, mul_one]
  have := congrFun (h.eq hS) n
  have h2 := LinearMap.congr_fun this x
  rw [hσ] at h2
  rw [h2, Complex.conj_conj]

end Adjoint

end BWMAlgebra
