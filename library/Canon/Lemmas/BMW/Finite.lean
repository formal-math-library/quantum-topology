import Canon.Lemmas.BMW.MarkovFamily
import Mathlib.RingTheory.Finiteness.Prod
import Mathlib.RingTheory.TensorProduct.Finite

/-!
# The Birman–Murakami–Wenzl algebras are finitely generated modules

`BMWAlgebraB.finite`: over any commutative ring of coefficients the algebra on `n` strands is a
finitely generated module. On at most one strand the algebra consists of scalars; the algebra on
`n + 2` strands is spanned by the products `u * c * v`, where `u` and `v` come from the algebra
on `n + 1` strands and `c` is `1`, the last crossing generator or the last cup–cap generator
(`BMWAlgebraB.mem_lastSpan`), so it is the image of three copies of the tensor square of the
algebra on `n + 1` strands.
-/

namespace BMWAlgebraB

universe u

section Finite

variable {R : Type u} [CommRing R] (a z : Rˣ)

/-- The algebra on at most one strand is a finite module: it consists of scalars. -/
theorem finite_of_le_one {n : ℕ} (hn : n ≤ 1) : Module.Finite R (BMWAlgebraB R a z n) :=
  Module.Finite.of_surjective (Algebra.linearMap R (BMWAlgebraB R a z n))
    (exists_algebraMap_eq_of_le_one a z hn)

/-- The Birman–Murakami–Wenzl algebra on `n` strands is a finitely generated module over its
ring of coefficients: by `BMWAlgebraB.mem_lastSpan` the algebra on `n + 2` strands is spanned by
the products `u * c * v` with `u`, `v` in a finite spanning set of the algebra on `n + 1`
strands and `c` one of `1`, the last crossing generator and the last cup–cap generator. -/
theorem finite (n : ℕ) : Module.Finite R (BMWAlgebraB R a z n) := by
  induction n with
  | zero => exact finite_of_le_one a z (Nat.zero_le 1)
  | succ n ih =>
    rcases n with _ | n
    · exact finite_of_le_one a z le_rfl
    · let B : BMWAlgebraB R a z (n + 2) → (BMWAlgebraB R a z (n + 1) →ₗ[R]
          BMWAlgebraB R a z (n + 1) →ₗ[R] BMWAlgebraB R a z (n + 2)) := fun c =>
        LinearMap.mk₂ R
          (fun u v => incl a z (Nat.le_succ (n + 1)) u * c * incl a z (Nat.le_succ (n + 1)) v)
          (fun u u' v => by rw [map_add, add_mul, add_mul])
          (fun r u v => by rw [map_smul, smul_mul_assoc, smul_mul_assoc])
          (fun u v v' => by rw [map_add, mul_add])
          (fun r u v => by rw [map_smul, mul_smul_comm])
      have hB : ∀ c u v, B c u v =
          incl a z (Nat.le_succ (n + 1)) u * c * incl a z (Nat.le_succ (n + 1)) v :=
        fun c u v => rfl
      let Φ : (TensorProduct R (BMWAlgebraB R a z (n + 1)) (BMWAlgebraB R a z (n + 1)) ×
          TensorProduct R (BMWAlgebraB R a z (n + 1)) (BMWAlgebraB R a z (n + 1)) ×
          TensorProduct R (BMWAlgebraB R a z (n + 1)) (BMWAlgebraB R a z (n + 1))) →ₗ[R]
          BMWAlgebraB R a z (n + 2) :=
        (TensorProduct.lift (B 1)).coprod ((TensorProduct.lift (B (gLast a z n))).coprod
          (TensorProduct.lift (B (eLast a z n))))
      refine Module.Finite.of_surjective Φ fun x => ?_
      have hx : x ∈ lastSpan a z n := mem_lastSpan a z n x
      have hle : lastSpan a z n ≤ LinearMap.range Φ := by
        refine Submodule.span_le.mpr ?_
        rintro _ ⟨u, v, c, hc, rfl⟩
        rcases hc with rfl | rfl | rfl
        · refine ⟨(TensorProduct.tmul R u v, 0, 0), ?_⟩
          simp only [Φ, LinearMap.coprod_apply, TensorProduct.lift.tmul, map_zero, add_zero, hB]
        · refine ⟨(0, TensorProduct.tmul R u v, 0), ?_⟩
          simp only [Φ, LinearMap.coprod_apply, TensorProduct.lift.tmul, map_zero, add_zero,
            zero_add, hB]
        · refine ⟨(0, 0, TensorProduct.tmul R u v), ?_⟩
          simp only [Φ, LinearMap.coprod_apply, TensorProduct.lift.tmul, map_zero, zero_add, hB]
      exact hle hx

end Finite

end BMWAlgebraB
