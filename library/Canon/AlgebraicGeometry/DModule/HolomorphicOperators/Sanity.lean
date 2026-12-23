import Canon.AlgebraicGeometry.DModule.HolomorphicOperators
import Canon.Lemmas.ComplementaryLemmas.Holomorphic.Line

noncomputable section

namespace ComplementaryLemmas.Holomorphic.OperatorTests

open CategoryTheory Opposite TopologicalSpace DerivedGeometry Line
open scoped Manifold

section General

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {H : Type} [TopologicalSpace H]
  (I : ModelWithCorners ℂ E H) {M : Type} [TopologicalSpace M] [ChartedSpace H M]

/-- Multiplication by a holomorphic function is a differential operator. -/
theorem exists_multiplication {U : Opens M} (f : Functions I M U) :
    ∃ P : (operatorSheaf I M).obj.obj (op U), ∀ (V : Opens M) (h : V ≤ U) (g : Functions I M V),
      P.1 ⟨V, h⟩ g = restrictFunctions I h f * g :=
  ⟨⟨fun V => LinearMap.mulLeft ℂ (restrictFunctions I V.2 f),
    fun _ _ h g => map_mul (restrictFunctions I h) _ g,
    fun _ _ => ⟨⊤, trivial, 0, fun _ _ => IsDifferentialOperatorLE.lsmul _⟩⟩, fun _ _ _ => rfl⟩

end General

/-- Differentiation is a differential operator: some operator that is not zero kills the
constants. -/
theorem exists_ne_zero_apply_one :
    ∃ P : (operatorSheaf 𝓘(ℂ) ℂ).obj.obj (op (⊤ : Opens ℂ)), P ≠ 0 ∧ P.1 ⟨⊤, le_rfl⟩ 1 = 0 :=
  ⟨partialOp ⊤, fun h => one_ne_zero (α := ℂ) (by
    have h1 := congrArg (fun Q : Op ⊤ => Q.app le_rfl (coord ⊤) ⟨0, trivial⟩) h
    rwa [partialOp_app, derivative_coord] at h1), (derivative ⊤).map_one_eq_zero⟩

/-- The operators on an open subset of the line do not commute: `(d/dz) z - z (d/dz) = 1`. -/
theorem exists_mul_sub_mul_eq_one (U : Opens ℂ) :
    ∃ P Z : (operatorSheaf 𝓘(ℂ) ℂ).obj.obj (op U),
      (∀ (f : Functions 𝓘(ℂ) ℂ U) (z : U), Z.1 ⟨U, le_rfl⟩ f z = z * f z) ∧ P * Z - Z * P = 1 :=
  ⟨partialOp U, mulOp U (coord U), fun _ _ => rfl, sub_eq_of_eq_add' (partialOp_mul_coord U)⟩

/-- Near every point of the complex line an operator is a finite sum of functions times powers of
`d/dz`, and it determines the functions. -/
theorem exists_restrictOperators_eq_sum {U : Opens ℂ}
    (Q : (operatorSheaf 𝓘(ℂ) ℂ).obj.obj (op U)) {x : ℂ} (hx : x ∈ U) :
    ∃ (V : Opens ℂ) (h : V ≤ U) (_ : x ∈ V) (n : ℕ) (a : ℕ → Functions 𝓘(ℂ) ℂ V),
      restrictOperators 𝓘(ℂ) h Q = ∑ i ∈ Finset.range n, mulOp V (a i) * partialOp V ^ i ∧
        ∀ b : ℕ → Functions 𝓘(ℂ) ℂ V,
          restrictOperators 𝓘(ℂ) h Q = ∑ i ∈ Finset.range n, mulOp V (b i) * partialOp V ^ i →
            ∀ i < n, a i = b i := by
  obtain ⟨W, hW, n, hn⟩ := Q.2.2 x hx
  have h : HasOrderLE (U := U ⊓ W) n (restrictOperators 𝓘(ℂ) inf_le_left Q) := fun V hV =>
    hn ⟨V, hV.trans inf_le_left⟩ (hV.trans inf_le_right)
  obtain ⟨a, ha⟩ := h.exists_eq_sum
  exact ⟨U ⊓ W, inf_le_left, ⟨hx, hW⟩, n + 1, a, ha, fun b hb =>
    eq_of_sum_eq_sum (ha.symm.trans hb)⟩

/-- An operator of order at most `n` maps the functions that vanish at the origin to order `n + 1`
to functions that vanish there. -/
theorem apply_coord_pow_mul {V : Opens ℂ} (h0 : (0 : ℂ) ∈ V) {n : ℕ} {Q : Fn V →ₗ[ℂ] Fn V}
    (hQ : IsDifferentialOperatorLE (Fn V) n Q) (g : Fn V) :
    Q (coord V ^ (n + 1) * g) ⟨0, h0⟩ = 0 := by
  have h (f : Fn V) : (coord V * f) ⟨0, h0⟩ = 0 := zero_mul (f ⟨0, h0⟩)
  induction n generalizing Q with
  | zero =>
    rw [zero_add, pow_one]
    exact (congrArg (fun f : Fn V => f ⟨0, h0⟩) (hQ (coord V) g)).trans (h _)
  | succ n ih =>
    have h1 := ih (hQ (coord V))
    rw [pow_succ', mul_assoc]
    have h2 : Q (coord V * (coord V ^ (n + 1) * g)) =
        scalarCommutator Q (coord V) (coord V ^ (n + 1) * g) +
          coord V * Q (coord V ^ (n + 1) * g) := by
      rw [scalarCommutator_apply, smul_eq_mul, smul_eq_mul, sub_add_cancel]
    rw [h2]
    exact (congrArg₂ (· + ·) h1 (h _)).trans (add_zero 0)

/-- An operator has finite order near the origin: it maps all high powers of the coordinate to
functions that vanish there. -/
theorem exists_forall_apply_pow :
    ∀ Q : (operatorSheaf 𝓘(ℂ) ℂ).obj.obj (op (⊤ : Opens ℂ)), ∃ n : ℕ, ∀ m > n,
      ∀ f : Functions 𝓘(ℂ) ℂ (⊤ : Opens ℂ),
        (∀ z, f z = (z : ℂ) ^ m) → Q.1 ⟨⊤, le_rfl⟩ f ⟨0, trivial⟩ = 0 := by
  intro Q
  obtain ⟨W, hW, n, hn⟩ := Q.2.2 0 trivial
  refine ⟨n, fun m hm f hf => ?_⟩
  have h1 := apply_coord_pow_mul hW (hn ⟨W, le_top⟩ le_rfl) (coord W ^ (m - (n + 1)))
  have h2 : coord W ^ (n + 1) * coord W ^ (m - (n + 1)) = restrictFunctions 𝓘(ℂ) le_top f := by
    rw [← pow_add, Nat.add_sub_cancel' hm]
    exact ContMDiffMap.ext fun z => (hf ⟨z, trivial⟩).symm
  rw [h2, ← Q.2.1 ⟨⊤, le_rfl⟩ ⟨W, le_top⟩ le_top] at h1
  exact h1

end ComplementaryLemmas.Holomorphic.OperatorTests

end
