/-
Elements of the algebra acting on the constant polynomial.
-/
import Canon.Lemmas.DAHA.TypeA.Stable.Basic

/-!
# The algebra on the constant polynomial

An element `H` and the element `(H 1)(X)` have the same image of `1` after `τ₋`, because `τ₋`
fixes the `T_i` and `π`.

## Main definitions

* `DAHA.TypeA.minusTwist c`: the map `f ↦ τ₋(f(X)) 1`.

## Main results

* `DAHA.TypeA.polynomialRep_ofLaurent`: `f(X)` acts by multiplication.
* `DAHA.TypeA.polynomialRep_tauMinus_apply_one`: `τ₋(H) 1 = τ₋((H 1)(X)) 1`.
* `DAHA.TypeA.polynomialRep_yLaurent_of_eigen`: `f(Y)` on a joint eigenvector.
-/

noncomputable section

namespace DAHA.TypeA

variable {K : Type*} [Field K] {n : ℕ} {q e v : Kˣ}

/-- The action of `X_(j+1)` is multiplication by the variable. -/
theorem polynomialRep_x (j : Fin (n + 1)) (g : Laurent K n) :
    scaledRep n q e v (x j : (ScaledAlgebra n q e v)ˣ) g = mon (eps j) * g := by
  obtain ⟨hx, -, ht⟩ := polynomialRep_units n q e v
  show (Units.map (scaledRep n q e v : ScaledAlgebra n q e v →* Module.End K (Laurent K n))
    (x j)).val g = _
  rw [x, Words.map_lift, show (_ ∘ tUnit) = heckeUnit v from funext ht, hx,
    lift_apply v j (Nat.le_of_lt_succ j.2)]

/-- `f(X)` acts by multiplication by `f`. -/
theorem polynomialRep_ofLaurent (f g : Laurent K n) :
    scaledRep n q e v (scaledOfLaurent f) g = f * g := by
  refine LinearMap.congr_fun (g := LinearMap.mulLeft K f) ?_ g
  refine AlgHom.congr_fun (φ₁ := (scaledRep n q e v).comp scaledOfLaurent)
    (φ₂ := _root_.Algebra.lmul K (Laurent K n)) ?_ f
  refine laurent_algHom_ext fun j => LinearMap.ext fun g => ?_
  simp only [AlgHom.comp_apply, ofLaurent_mon_eps, polynomialRep_x]
  rfl

/-- `{H f(X)}` is the value of `H f`. -/
theorem evaluation_mul_ofLaurent (H : ScaledAlgebra n q e v) (f : Laurent K n) :
    scaledEvaluation n q e v (H * scaledOfLaurent f) = evalRho v (scaledRep n q e v H f) := by
  show evalRho v (scaledRep n q e v (H * scaledOfLaurent f) 1) = _
  rw [map_mul, Module.End.mul_apply, polynomialRep_ofLaurent, mul_one]

/-- The map `f ↦ τ₋(f(X)) 1`. -/
def minusTwist (c : Kˣ) : Laurent K n →ₗ[K] Laurent K n :=
  LinearMap.applyₗ (1 : Laurent K n) ∘ₗ (scaledRep n q e v).toLinearMap ∘ₗ
    (minusEquiv c : ScaledAlgebra n q e v ≃ₐ[K] ScaledAlgebra n q e v).toLinearMap ∘ₗ
      (scaledOfLaurent (K := K) (n := n) (q := q) (e := e) (v := v)).toLinearMap

/-- `τ₋(H) 1 = τ₋((H 1)(X)) 1`. -/
theorem polynomialRep_tauMinus_apply_one (c : Kˣ) (H : ScaledAlgebra n q e v) :
    scaledRep n q e v (minusEquiv c H) 1 =
      minusTwist (q := q) (e := e) (v := v) c (scaledRep n q e v H 1) := by
  refine AddMonoidAlgebra.ext (Finsupp.ext fun b => ?_)
  let ℓ : ScaledAlgebra n q e v →ₗ[K] K :=
    (Finsupp.lapply b ∘ₗ (AddMonoidAlgebra.coeffLinearEquiv K).toLinearMap) ∘ₗ
      LinearMap.applyₗ (1 : Laurent K n) ∘ₗ (scaledRep n q e v).toLinearMap ∘ₗ
        (minusEquiv c : ScaledAlgebra n q e v ≃ₐ[K] ScaledAlgebra n q e v).toLinearMap
  obtain ⟨-, hup, hut⟩ := polynomialRep_units n q e v
  have hT : ∀ (a : ScaledAlgebra n q e v) (i : ℕ), i < n →
      ℓ (a * (tUnit i : (ScaledAlgebra n q e v)ˣ)) = v * ℓ a := fun a i hi => by
    have h : minusEquiv (n := n) (q := q) (e := e) (v := v) c (tUnit i : (ScaledAlgebra n q e v)ˣ) =
        ((tUnit i : (ScaledAlgebra n q e v)ˣ) : ScaledAlgebra n q e v) :=
      congrArg Units.val ((xHom_apply c).2.2 i)
    have h1 : scaledRep n q e v (tUnit i : (ScaledAlgebra n q e v)ˣ) 1 = (v : K) • 1 :=
      ((LinearMap.congr_fun (congrArg Units.val (hut i)) 1).trans (heckeUnit_apply v hi 1)).trans
        (demazureLusztig_apply_one v _)
    simp [ℓ, h, h1]
  have hp : ∀ a, ℓ (a * (piUnit : (ScaledAlgebra n q e v)ˣ)) = ℓ a := fun a => by
    have h : minusEquiv (n := n) (q := q) (e := e) (v := v) c (piUnit : (ScaledAlgebra n q e v)ˣ) =
        ((piUnit : (ScaledAlgebra n q e v)ˣ) : ScaledAlgebra n q e v) :=
      congrArg Units.val (xHom_apply c).2.1
    have h1 : scaledRep n q e v (piUnit : (ScaledAlgebra n q e v)ˣ) 1 = 1 :=
      (LinearMap.congr_fun (congrArg Units.val hup) 1).trans (map_one (scaledShift q e))
    simp [ℓ, h, h1]
  have h := apply_mul_ofLaurent ℓ hT hp H 1 1
  rw [map_one, mul_one, one_mul, one_mul] at h
  simpa [ℓ, minusTwist] using h

/-- The twist intertwines an element with its image under `τ₋`. -/
theorem minusTwist_apply (c : Kˣ) (H : ScaledAlgebra n q e v) (f : Laurent K n) :
    minusTwist (q := q) (e := e) (v := v) c (scaledRep n q e v H f) =
      scaledRep n q e v (minusEquiv c H)
        (minusTwist (q := q) (e := e) (v := v) c f) := by
  have h := polynomialRep_tauMinus_apply_one (q := q) (e := e) (v := v) c (H * scaledOfLaurent f)
  rw [map_mul, map_mul, Module.End.mul_apply, map_mul, Module.End.mul_apply,
    polynomialRep_ofLaurent, mul_one] at h
  exact h.symm

/-- A function of the `Y` on a joint eigenvector is its value at the eigenvalues. -/
theorem polynomialRep_yLaurent_of_eigen {z : Fin (n + 1) → Kˣ} {f : Laurent K n}
    (hf : ∀ j : Fin (n + 1),
      scaledRep n q e v (y j : (ScaledAlgebra n q e v)ˣ) f = (z j : K) • f)
    (χ : Laurent K n →ₐ[K] K) (hχ : ∀ j, χ (mon (eps j)) = z j) (b : Laurent K n) :
    scaledRep n q e v (yLaurent b) f = χ b • f := by
  induction b using AddMonoidAlgebra.induction_linear with
  | zero => simp
  | add a b ha hb => simp [ha, hb, add_smul]
  | single a c =>
    let H : AddSubgroup (Exponent n) :=
      { carrier := {a | scaledRep n q e v (yLaurent (mon a)) f = χ (mon a) • f}
        zero_mem' := by simp [mon_zero]
        add_mem' := fun {a b} ha hb => by
          simp only [Set.mem_ofPred_eq, ← mon_mul, map_mul, Module.End.mul_apply] at *
          rw [hb, map_smul, ha, smul_smul, mul_comm]
        neg_mem' := fun {a} ha => by
          have hinv : χ (mon a) * χ (mon (-a)) = 1 := by
            rw [← map_mul, mon_mul, add_neg_cancel, mon_zero, map_one]
          simp only [Set.mem_ofPred_eq] at *
          have h := congrArg (scaledRep n q e v (yLaurent (mon (-a)))) ha
          rw [← Module.End.mul_apply, ← map_mul, ← map_mul, mon_mul, neg_add_cancel, mon_zero,
            map_one, map_one, Module.End.one_apply, map_smul] at h
          conv_rhs => rw [h, smul_smul, mul_comm, hinv, one_smul] }
    have hgen : ∀ j, eps j ∈ H := fun j => by
      show scaledRep n q e v (yLaurent (mon (eps j))) f = χ (mon (eps j)) • f
      rw [yLaurent_mon_eps, hχ, hf]
    have ha : a ∈ H := by
      rw [show a = ∑ j, a j • eps j from funext fun k => by simp [eps, Pi.single_apply]]
      exact AddSubgroup.sum_mem _ fun j _ => AddSubgroup.zsmul_mem _ (hgen j) _
    rw [show (AddMonoidAlgebra.single a c : Laurent K n) = c • mon a by
      simp [mon, AddMonoidAlgebra.smul_single]]
    simp only [map_smul, LinearMap.smul_apply, show _ = _ from ha, smul_eq_mul, mul_smul]

end DAHA.TypeA
