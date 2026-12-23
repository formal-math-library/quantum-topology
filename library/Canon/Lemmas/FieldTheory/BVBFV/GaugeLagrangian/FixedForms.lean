/-
The forms fixed by the homotopy of a gauge fixing.
-/
import Canon.Lemmas.FieldTheory.BVBFV.GaugeLagrangian.Homotopy
import Canon.Lemmas.FieldTheory.BVBFV.GaugeLagrangian.InteriorPairing

/-!
# The fixed forms of a gauge fixing

The propagator of a gauge fixing is the kernel of an operator `K` on forms.  The forms `a` with
`K d a = a` that vanish on `∂₁M`, and the forms `b` with `K* d b = b` that vanish on `∂₂M`, make up
the gauge-fixing Lagrangian.  They are orthogonal to each other and to the representatives, and no
closed form but zero is among them.

## Main definitions

* `BVBFV.GaugeFixing.fixedA`, `BVBFV.GaugeFixing.fixedB`: the two kinds of fixed forms.

## Main results

* `BVBFV.GaugeFixing.wedgeIntegral_repB_fixedA`: they are orthogonal to the representatives.
* `BVBFV.GaugeFixing.wedgeIntegral_fixedB_fixedA`: they are orthogonal to each other.
* `BVBFV.GaugeFixing.fixedA_eq_of_dim_one`, `BVBFV.GaugeFixing.fixedB_eq_of_dim_one`: in dimension
  one they depend on the representatives alone.

This file contains lemmas and auxiliary definitions only.
-/

open Set Filter Module Manifold
open scoped Manifold ContDiff Topology

set_option maxSynthPendingDepth 3

noncomputable section

namespace BVBFV

variable {n : ℕ} {P : PolarisedManifold n} {p q : ℕ}

/-- The pairing through a kernel sees only the interior points. -/
theorem kernelPairing_congr (η : P.PairForm n) {b b' : P.PointForm q} {a a' : P.PointForm p}
    (hb : ∀ x, (𝓡∂ (n + 1)).IsInteriorPoint x → b x = b' x)
    (ha : ∀ x, (𝓡∂ (n + 1)).IsInteriorPoint x → a x = a' x) :
    kernelPairing P η b a = kernelPairing P η b' a' := by
  let E := EuclideanSpace ℝ (Fin (n + 1))
  refine (configurationIntegral_congr fun x y _ _ hx w => ?_).2
  exact congrArg₂ (fun (β : E [⋀^Fin q]→L[ℝ] ℝ) (α : E [⋀^Fin p]→L[ℝ] ℝ) =>
    (wedgeValue (valueList (kernelData P η) (kernelFactors P (fun _ => β) fun _ => α) x y) w : ℂ))
      (hb _ (hx 0)) (ha _ (hx 1))

/-- The pairing vanishes if one of its three factors does. -/
theorem kernelPairing_eq_zero (η : P.PairForm n) (b : P.PointForm q) (a : P.PointForm p) {r : ℕ}
    (h : ∀ x y, (⟨r, 0⟩ : HomForm (ConfigurationVector n 2 0)) ∈
      valueList (kernelData P η) (kernelFactors P b a) x y) : kernelPairing P η b a = 0 := by
  refine (configurationIntegral_congr (F' := fun _ _ _ => (0 : ℂ) * 0)
    fun x y _ _ _ w => ?_).2.trans ((configurationIntegral_mul_left _ _ _ _).trans (zero_mul _))
  rw [wedgeValue_eq_zero_of_mem (h x y), Complex.ofReal_zero, zero_mul]

/-- The pairing with zero in the first place. -/
theorem kernelPairing_zero_left (η : P.PairForm n) (a : P.PointForm p) :
    kernelPairing P η (0 : P.PointForm q) a = 0 :=
  kernelPairing_eq_zero η _ _ fun _ _ => List.mem_cons_self

/-- The pairing with zero in the second place. -/
theorem kernelPairing_zero_right (η : P.PairForm n) (b : P.PointForm q) :
    kernelPairing P η b (0 : P.PointForm p) = 0 :=
  kernelPairing_eq_zero η _ _ fun _ _ =>
    List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)

namespace GaugeFixing

variable (g : GaugeFixing P)

/-- The forms `a` vanishing on `∂₁M` with `K d a = a`, for the operator `K` whose kernel is the
propagator: `∫ b ∧ K d a = ∫ b ∧ a` for the forms `b` vanishing on `∂₂M`. -/
def fixedA (p : ℕ) : Set (P.PointForm p) :=
  {a | a ∈ relativeForms (𝓡∂ (n + 1)) P.M (𝓡 n) P.incl P.aPart p ∧ ∀ q, p + q = n + 1 →
    ∀ b ∈ relativeForms (𝓡∂ (n + 1)) P.M (𝓡 n) P.incl P.bPart q,
      (-1) ^ ((n + 1) * p) * kernelPairing P g.propagator b (Manifold.extDeriv (𝓡∂ (n + 1)) a) =
        P.wedgeIntegral b a}

/-- The forms `b` vanishing on `∂₂M` with `K* d b = b`, for the adjoint `K*` of the operator whose
kernel is the propagator. -/
def fixedB (q : ℕ) : Set (P.PointForm q) :=
  {b | b ∈ relativeForms (𝓡∂ (n + 1)) P.M (𝓡 n) P.incl P.bPart q ∧ ∀ p, p + q = n + 1 →
    ∀ a ∈ relativeForms (𝓡∂ (n + 1)) P.M (𝓡 n) P.incl P.aPart p,
      -(-1) ^ (n * p) * kernelPairing P g.propagator (Manifold.extDeriv (𝓡∂ (n + 1)) b) a =
        P.wedgeIntegral b a}

/-- The representatives have dual bases. -/
theorem exists_dualBases (hpq : p + q = n + 1) :
    ∃ (k : ℕ) (e : Basis (Fin k) ℝ (P.cohomologyA p)) (f : Basis (Fin k) ℝ (P.cohomologyB q)),
      ∀ i j, P.wedgeIntegral (g.repB q (f i)).1.1 (g.repA p (e j)).1.1 =
        if i = j then 1 else 0 := by
  obtain rfl : q = n + 1 - p := by omega
  obtain ⟨k, e, f, h, -⟩ := g.isPropagator.2.2.2.1
  exact ⟨_, e ⟨p, by omega⟩, f ⟨p, by omega⟩, h ⟨p, by omega⟩⟩

variable {g} {b : P.PointForm q} {a : P.PointForm p}

/-- The product of the signs of the homotopy and of `K`. -/
theorem homotopy_sign (hpq : p + q = n + 1) :
    (-1 : ℂ) ^ (q + n) * (-1) ^ ((n + 1) * p) = -(-1) ^ (n * p) := by
  rw [← pow_add, show q + n + (n + 1) * p = n * p + (2 * n + 1) by rw [Nat.succ_mul]; omega,
    pow_add, Odd.neg_one_pow ⟨n, rfl⟩, mul_neg_one]

/-- A smooth form orthogonal to a basis of representatives is orthogonal to all of them. -/
theorem wedgeIntegral_repB_eq_zero (ha : IsSmoothForm (𝓡∂ (n + 1)) a) {ι : Type*}
    (f : Basis ι ℝ (P.cohomologyB q)) (h : ∀ i, P.wedgeIntegral (g.repB q (f i)).1.1 a = 0)
    (y : P.cohomologyB q) : P.wedgeIntegral (g.repB q y).1.1 a = 0 := by
  let L : P.cohomologyB q →ₗ[ℝ] ℝ :=
    { toFun := fun y => P.wedgeIntegral (g.repB q y).1.1 a
      map_add' := fun y y' => (congrArg (fun β : P.closedB q => P.wedgeIntegral β.1.1 a)
        (map_add (g.repB q) y y')).trans
          (P.wedgeIntegral_add_left (g.repB q y).1.2.1 (g.repB q y').1.2.1 ha)
      map_smul' := fun c y => (congrArg (fun β : P.closedB q => P.wedgeIntegral β.1.1 a)
        (map_smul (g.repB q) c y)).trans (integral_wedgeForms_smul_left P.orientation c _ a) }
  have hL : L = 0 := f.ext fun i => h i
  exact LinearMap.congr_fun hL y

/-- **The fixed forms are orthogonal to the representatives.** -/
theorem wedgeIntegral_repB_fixedA (hpq : p + q = n + 1) (ha : a ∈ g.fixedA p)
    (y : P.cohomologyB q) : P.wedgeIntegral (g.repB q y).1.1 a = 0 := by
  obtain ⟨k, e, f, h⟩ := g.exists_dualBases hpq
  refine wedgeIntegral_repB_eq_zero ha.1.1 f (fun j => ?_) y
  have hW := kernelPairing_homotopy g.isPropagator (g.classA_repA p) (g.classB_repB q)
    (g.repB q (f j)).1.2 ha.1 hpq h
  have hf := ha.2 q hpq (g.repB q (f j)).1.1 (g.repB q (f j)).1.2
  have hsum : ∑ i, P.wedgeIntegral (g.repB q (f j)).1.1 (g.repA p (e i)).1.1 *
      P.wedgeIntegral (g.repB q (f i)).1.1 a = P.wedgeIntegral (g.repB q (f j)).1.1 a :=
    (Finset.sum_congr rfl fun i _ => congrArg (· * _) (h j i)).trans (by simp)
  rw [hsum, sub_self, Complex.ofReal_zero, mul_zero, P.extDeriv_eq_zero (g.repB q (f j)),
    kernelPairing_zero_left, zero_add] at hW
  rw [(mul_eq_zero.1 hW).resolve_left (pow_ne_zero _ (by norm_num)), mul_zero] at hf
  exact_mod_cast hf.symm

/-- The homotopy on two forms of which one is orthogonal to the representatives. -/
theorem homotopy_of_orthogonal (hpq : p + q = n + 1)
    (hb : b ∈ relativeForms (𝓡∂ (n + 1)) P.M (𝓡 n) P.incl P.bPart q)
    (ha : a ∈ relativeForms (𝓡∂ (n + 1)) P.M (𝓡 n) P.incl P.aPart p)
    (h0 : ∀ x y, P.wedgeIntegral b (g.repA p x).1.1 * P.wedgeIntegral (g.repB q y).1.1 a = 0) :
    kernelPairing P g.propagator (Manifold.extDeriv (𝓡∂ (n + 1)) b) a + (-1) ^ (q + n) *
        kernelPairing P g.propagator b (Manifold.extDeriv (𝓡∂ (n + 1)) a) =
      -(-1) ^ (n * p) * P.wedgeIntegral b a := by
  obtain ⟨k, e, f, h⟩ := g.exists_dualBases hpq
  refine (kernelPairing_homotopy g.isPropagator (g.classA_repA p) (g.classB_repB q) hb ha hpq
    h).trans ?_
  rw [Finset.sum_eq_zero fun i _ => h0 (e i) (f i), sub_zero]

/-- **The forms fixed by `K d` are orthogonal to those fixed by `K* d`.** -/
theorem wedgeIntegral_fixedB_fixedA (hpq : p + q = n + 1) (hb : b ∈ g.fixedB q)
    (ha : a ∈ g.fixedA p) : P.wedgeIntegral b a = 0 := by
  have hW := homotopy_of_orthogonal hpq hb.1 ha.1 fun x y => by
    rw [wedgeIntegral_repB_fixedA hpq ha, mul_zero]
  have key : ∀ {X Y B r s u : ℂ}, X + r * Y = -u * B → s * Y = B → -u * X = B → r * s = -u →
      u * u = 1 → s * s = 1 → B = 0 := fun {X Y B r s u} hW h1 h2 hs hu hv => by
    rw [show X = -u * B by linear_combination -u * h2 - X * hu,
      show Y = s * B by linear_combination s * h1 - Y * hv] at hW
    linear_combination -u * hW + u * B * hs - B * hu
  exact_mod_cast key hW (ha.2 q hpq b hb.1) (hb.2 p hpq a ha.1) (homotopy_sign hpq)
    (pow_mul_pow_eq_one _ (by norm_num)) (pow_mul_pow_eq_one _ (by norm_num))

/-- **A closed form fixed by `K d` is zero at the interior points.** -/
theorem apply_eq_zero_of_mem_fixedA (hpq : p + q = n + 1) (ha : a ∈ g.fixedA p)
    (hd : Manifold.extDeriv (𝓡∂ (n + 1)) a = 0) {x : P.M}
    (hx : (𝓡∂ (n + 1)).IsInteriorPoint x) : a x = 0 :=
  apply_eq_zero_of_forall_wedgeIntegral (by omega : q + p = n + 1) ha.1.1 P.bPart (fun b hb => by
    have h := ha.2 q hpq b hb
    rw [hd, kernelPairing_zero_right, mul_zero] at h
    exact_mod_cast h.symm) hx

section OneDimensional

variable {P : PolarisedManifold 0} {g g' : GaugeFixing P} {b : P.PointForm q} {a : P.PointForm p}

/-- In dimension one two gauge fixings with the same representatives pair derivatives alike. -/
theorem kernelPairing_eq_of_dim_one (hA : g.repA = g'.repA) (hB : g.repB = g'.repB)
    (hpq : p + q = 0 + 1) (hb : b ∈ relativeForms (𝓡∂ (0 + 1)) P.M (𝓡 0) P.incl P.bPart q)
    (ha : a ∈ relativeForms (𝓡∂ (0 + 1)) P.M (𝓡 0) P.incl P.aPart p) :
    kernelPairing P g.propagator (Manifold.extDeriv (𝓡∂ (0 + 1)) b) a =
        kernelPairing P g'.propagator (Manifold.extDeriv (𝓡∂ (0 + 1)) b) a ∧
      kernelPairing P g.propagator b (Manifold.extDeriv (𝓡∂ (0 + 1)) a) =
        kernelPairing P g'.propagator b (Manifold.extDeriv (𝓡∂ (0 + 1)) a) := by
  obtain ⟨k, e, f, h⟩ := g.exists_dualBases hpq
  have h1 := kernelPairing_homotopy g.isPropagator (g.classA_repA p) (g.classB_repB q) hb ha hpq h
  rw [hA, hB] at h
  have h2 := kernelPairing_homotopy g'.isPropagator (g'.classA_repA p) (g'.classB_repB q) hb ha
    hpq h
  rw [hA, hB] at h1
  have h3 := h1.trans h2.symm
  have h0 : ∀ {r : ℕ}, 1 ≤ r → ∀ c : P.PointForm (r + 1), c = 0 := fun hr c =>
    eq_zero_of_finrank_lt (I := 𝓡∂ (0 + 1)) (by rw [finrank_euclideanSpace_fin]; omega) c
  by_cases hq : 1 ≤ q
  · rw [h0 hq (Manifold.extDeriv (𝓡∂ (0 + 1)) b), kernelPairing_zero_left,
      kernelPairing_zero_left] at h3 ⊢
    simp only [zero_add] at h3
    exact ⟨rfl, mul_left_cancel₀ (pow_ne_zero _ (by norm_num)) h3⟩
  · rw [h0 (by omega : 1 ≤ p) (Manifold.extDeriv (𝓡∂ (0 + 1)) a), kernelPairing_zero_right,
      kernelPairing_zero_right] at h3 ⊢
    simp only [mul_zero, add_zero] at h3
    exact ⟨h3, rfl⟩

/-- **In dimension one the forms fixed by `K d` depend on the representatives alone.** -/
theorem fixedA_eq_of_dim_one (hA : g.repA = g'.repA) (hB : g.repB = g'.repB) (p : ℕ) :
    g.fixedA p = g'.fixedA p :=
  Set.ext fun _ => and_congr_right fun ha => forall₂_congr fun _ hpq => forall₂_congr fun _ hb => by
    rw [(kernelPairing_eq_of_dim_one hA hB hpq hb ha).2]

/-- **In dimension one the forms fixed by `K* d` depend on the representatives alone.** -/
theorem fixedB_eq_of_dim_one (hA : g.repA = g'.repA) (hB : g.repB = g'.repB) (q : ℕ) :
    g.fixedB q = g'.fixedB q :=
  Set.ext fun _ => and_congr_right fun hb => forall₂_congr fun _ hpq => forall₂_congr fun _ ha => by
    rw [(kernelPairing_eq_of_dim_one hA hB hpq hb ha).1]

end OneDimensional

end GaugeFixing

end BVBFV
