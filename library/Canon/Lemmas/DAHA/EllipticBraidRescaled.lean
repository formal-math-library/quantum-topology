/-
Jordan's double affine Hecke algebra in Cherednik's normalisation.
-/
import Canon.Topology.EllipticBraid.Presentation
import Mathlib.Tactic.Ring

/-!
# Rescaled generators of `H_n(q, t)`

In `EllipticBraid.DAHA k n q t` put `T'_i = q T_i`, `X'_i = q^(2i) X_i` and `Y'_i = q^(2i) Y_i`.
Then `(T'_i - t)(T'_i + t⁻¹) = 0`, `T'_i X'_i T'_i = X'_{i+1}`, `T'_i Y'_i T'_i = Y'_{i+1}` and the
cross relation carries the parameter: `X'_0 Y'_1 = q⁻² Y'_1 X'_0 T'_0²`. So the parameter `q` of
the quadratic relation is that of the `q`-dependent cross relation of the other normalisation.
-/

namespace EllipticBraid.DAHA

variable {k : Type*} [CommRing k] {n : ℕ} (q t : kˣ)

private theorem mk_eq {a b : FreeGroup (Generator n)}
    (h : TorusBraidGroup.rel a b ∈ TorusBraidGroup.relators n) :
    PresentedGroup.mk (TorusBraidGroup.relators n) a = PresentedGroup.mk _ b := by
  have := PresentedGroup.one_of_mem h
  rwa [TorusBraidGroup.rel, map_mul, map_inv, mul_inv_eq_one] at this

/-- The relations of the rescaled generators, with `q` in the cross relation. -/
theorem rescaled_relations (i : Fin (n - 1)) (a b : Fin n) (ha : (a : ℕ) = i)
    (hb : (b : ℕ) = i + 1) :
    let T := (q : k) • ofGroup k n q t (TorusBraidGroup.T i)
    let X : Fin n → DAHA k n q t := fun j =>
      (q : k) ^ (2 * (j : ℕ)) • ofGroup k n q t (TorusBraidGroup.X j)
    let Y : Fin n → DAHA k n q t := fun j =>
      (q : k) ^ (2 * (j : ℕ)) • ofGroup k n q t (TorusBraidGroup.Y j)
    (T - algebraMap k _ (t : k)) * (T + algebraMap k _ ((t⁻¹ : kˣ) : k)) = 0 ∧
      T * X a * T = X b ∧ T * Y a * T = Y b ∧
      ((i : ℕ) = 0 → X a * Y b = (((q ^ 2)⁻¹ : kˣ) : k) • (Y b * X a * (T * T))) := by
  intro T X Y
  have hq := RingQuot.mkAlgHom_rel k (s := DAHA.Rel k n q t) ⟨i, rfl, rfl⟩
  simp only [map_mul, map_sub, map_add, AlgHom.commutes, map_zero] at hq
  have hX : (TorusBraidGroup.T i * TorusBraidGroup.X a * TorusBraidGroup.T i : TorusBraidGroup n) =
      TorusBraidGroup.X b := by
    have h := mk_eq (n := n)
      (Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inl ⟨i, a, b, ha, hb, Or.inl rfl⟩)
    simp only [map_mul] at h
    exact h
  have hY : (TorusBraidGroup.T i * TorusBraidGroup.Y a * TorusBraidGroup.T i : TorusBraidGroup n) =
      TorusBraidGroup.Y b := by
    have h := mk_eq (n := n)
      (Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inl ⟨i, a, b, ha, hb, Or.inr rfl⟩)
    simp only [map_mul] at h
    exact h
  refine ⟨?_, ?_, ?_, fun hi => ?_⟩
  · have e₁ : T - algebraMap k _ (t : k) = (q : k) •
        (ofGroup k n q t (TorusBraidGroup.T i) - algebraMap k _ ((q⁻¹ * t : kˣ) : k)) := by
      simp [T, smul_sub, Algebra.algebraMap_eq_smul_one, smul_smul, ← mul_assoc]
    have e₂ : T + algebraMap k _ ((t⁻¹ : kˣ) : k) = (q : k) •
        (ofGroup k n q t (TorusBraidGroup.T i) + algebraMap k _ ((q⁻¹ * t⁻¹ : kˣ) : k)) := by
      simp [T, smul_add, Algebra.algebraMap_eq_smul_one, smul_smul, ← mul_assoc]
    rw [e₁, e₂, smul_mul_smul_comm]
    refine (congrArg (((q : k) * q) • ·) hq).trans ?_
    exact Algebra.smul_def _ (0 : DAHA k n q t) |>.trans (mul_zero _)
  · simp only [T, X, smul_mul_smul_comm, ← map_mul, hX, ha, hb]
    exact congrArg (· • _) (by ring)
  · simp only [T, Y, smul_mul_smul_comm, ← map_mul, hY, ha, hb]
    exact congrArg (· • _) (by ring)
  · have h := mk_eq (n := n)
      (Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inl
        ⟨i, a, b, hi, by omega, by omega, rfl⟩)
    simp only [map_mul, map_pow] at h
    simp only [T, X, Y, smul_mul_smul_comm, smul_smul, ← map_mul, ha, hb, hi]
    rw [show (TorusBraidGroup.X a * TorusBraidGroup.Y b : TorusBraidGroup n) =
      TorusBraidGroup.Y b * TorusBraidGroup.X a * (TorusBraidGroup.T i * TorusBraidGroup.T i) from
        h.trans (by rw [pow_two]; rfl)]
    refine congrArg (· • _) ?_
    rw [show (q : k) ^ (2 * (0 + 1)) * (q : k) ^ (2 * 0) * ((q : k) * q) =
      ((q ^ 2 * q ^ 2 : kˣ) : k) by push_cast; ring, ← Units.val_mul, inv_mul_cancel_left]
    push_cast
    ring

end EllipticBraid.DAHA
