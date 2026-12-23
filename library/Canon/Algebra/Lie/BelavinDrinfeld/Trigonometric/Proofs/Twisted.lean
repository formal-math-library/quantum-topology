import Canon.Lemmas.Lie.TrigonometricRMatrix.TwistedSolution
import Canon.Lemmas.Lie.TypeATwoRoots
import Canon.Lemmas.LieSuper.SlTrace.Simple

/-!
# The classification of trigonometric solutions needs the twisted diagrams: the case of `sl₃`

Without the twisted diagrams, the classification would say that every nondegenerate trigonometric
solution of the classical Yang–Baxter equation for a simple Lie algebra is equivalent to the
solution of a triple on the extended diagram.  This fails for the traceless matrices of size three.

The witness.  For a primitive cube root of unity `ζ` let `P` be the matrix with the entries `1`,
`ζ`, `ζ²` on the antidiagonal.  The automorphism `A x = -P xᵀ P⁻¹` has order six and fixes only the
multiples of `diag (1, 0, -1)`.  With the components `t_j` of the Casimir tensor along the
eigenspaces of `A` for the powers of `exp (2 π i / 6)`, the map
`r u = t₀ / 2 + (exp u - 1)⁻¹ ∑ exp (j u / 6) t_j`, the sum over `0 ≤ j < 6`, is a nondegenerate
trigonometric solution with `r (u + 2 π i) = (A ⊗ 1) (r u)`.

If it were equivalent to the solution of a triple, then `A` would lie on an entire family of
automorphisms through the identity and so would fix an image of a Cartan subalgebra, which has
dimension two.  With the solutions of the triples of all Coxeter automorphisms, of which `A` is
one, the list is complete: `LieAlgebra.BelavinDrinfeld.trigonometric_classification_proved`.

## Main results

* `FurtherTheorems.TwistedTrigonometric.trigonometric_classification_without_twists_refuted`: the
  negation of this exhaustion, which leaves out the source's twisted diagrams.
-/

noncomputable section

open TensorProduct Module Set Complex
open LieAlgebra LieAlgebra.IsKilling LieAlgebra.BelavinDrinfeld
open LieAlgebra.SpecialLinear (sl)

namespace FurtherTheorems.TwistedTrigonometric

attribute [local instance 100] LieRing.ofAssociativeRing

section Twist

variable {ζ : ℂ} (hζ : ζ ^ 3 = 1)

/-- For a cube root of unity `ζ` the automorphism `x ↦ - P xᵀ P⁻¹` of the traceless matrices of size
three, where `P` has the powers of `ζ` on the antidiagonal. -/
def twist : sl (Fin 3) ℂ →ₗ⁅ℂ⁆ sl (Fin 3) ℂ where
  toFun x := ⟨.of fun i j ↦ -(ζ ^ (i + 2 * j : ℕ) * x.1 j.rev i.rev), by
    have hx : Matrix.trace x.1 = 0 := x.2
    change Matrix.trace (_ : Matrix (Fin 3) (Fin 3) ℂ) = 0
    rw [← neg_eq_zero, ← hx, Matrix.trace, Matrix.trace,
      ← Equiv.sum_comp Fin.revPerm fun i ↦ x.1.diag i, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Matrix.diag_apply, Matrix.of_apply, neg_neg, show (i + 2 * i : ℕ) = 3 * i by ring, pow_mul,
      hζ, one_pow, one_mul, Matrix.diag_apply, Fin.revPerm_apply]⟩
  map_add' x y := Subtype.ext <| by ext i j; simp; ring
  map_smul' c x := Subtype.ext <| by ext i j; simp; ring
  map_lie' {x y} := Subtype.ext <| by
    have key : ∀ (x y : sl (Fin 3) ℂ) (i j : Fin 3),
        ∑ k : Fin 3, -(ζ ^ (i + 2 * k : ℕ) * x.1 k.rev i.rev) *
            -(ζ ^ (k + 2 * j : ℕ) * y.1 j.rev k.rev) =
          ζ ^ (i + 2 * j : ℕ) * ∑ k, y.1 j.rev k * x.1 k i.rev := fun x y i j ↦ by
      rw [← Equiv.sum_comp Fin.revPerm fun k ↦ y.1 j.rev k * x.1 k i.rev, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [neg_mul_neg, mul_mul_mul_comm, ← pow_add, show (i + 2 * k + (k + 2 * j) : ℕ) =
        i + 2 * j + 3 * k by ring, pow_add, pow_mul ζ 3, hζ, one_pow, mul_one, Fin.revPerm_apply,
        mul_comm (x.1 _ _)]
    ext i j
    change -(ζ ^ (i + 2 * j : ℕ) * (x.1 * y.1 - y.1 * x.1) j.rev i.rev) =
      (_ * _ - _ * _ : Matrix (Fin 3) (Fin 3) ℂ) i j
    simp only [Matrix.sub_apply, Matrix.mul_apply, Matrix.of_apply, key]
    ring

/-- The square of the automorphism scales the entries. -/
theorem twist_twist (x : sl (Fin 3) ℂ) (i j : Fin 3) :
    (twist hζ (twist hζ x)).1 i j = ζ ^ (j + 2 * i : ℕ) * x.1 i j := by
  change -(ζ ^ (i + 2 * j : ℕ) * -(ζ ^ (j.rev + 2 * i.rev : ℕ) * x.1 i.rev.rev j.rev.rev)) = _
  rw [Fin.rev_rev, Fin.rev_rev, mul_neg, neg_neg, ← mul_assoc, ← pow_add]
  congr 1
  refine pow_eq_pow_of_modEq ?_ hζ
  fin_cases i <;> fin_cases j <;> decide

end Twist

/-- There is an automorphism of order six of the traceless matrices of size three whose fixed
vectors are multiples of one diagonal matrix. -/
theorem exists_automorphism : ∃ A : sl (Fin 3) ℂ ≃ₗ⁅ℂ⁆ sl (Fin 3) ℂ,
    (A : sl (Fin 3) ℂ →ₗ[ℂ] sl (Fin 3) ℂ) ^ 6 = 1 ∧
      ∀ x, A x = x → x.1 = x.1 0 0 • Matrix.diagonal ![1, 0, -1] := by
  obtain ⟨ζ, hζ⟩ : ∃ ζ : ℂ, IsPrimitiveRoot ζ 3 := ⟨_, Complex.isPrimitiveRoot_exp 3 (by norm_num)⟩
  have h3 := hζ.pow_eq_one
  set f := twist h3
  have h6 : ∀ x, f (f (f (f (f (f x))))) = x := fun x ↦ Subtype.ext <| by
    ext i j
    rw [twist_twist, twist_twist, twist_twist, ← mul_assoc, ← mul_assoc, ← pow_add, ← pow_add,
      show (j + 2 * i + (j + 2 * i) + (j + 2 * i) : ℕ) = 3 * (j + 2 * i) by ring, pow_mul, h3,
      one_pow, one_mul]
  have hb : Function.Bijective f := Function.bijective_iff_has_inverse.2
    ⟨fun x ↦ f (f (f (f (f x)))), h6, h6⟩
  refine ⟨LieEquiv.ofBijective f hb, LinearMap.ext h6, fun x (hx : f x = x) ↦ ?_⟩
  have hoff : ∀ i j : Fin 3, ¬ 3 ∣ (j + 2 * i : ℕ) → x.1 i j = 0 := fun i j hij ↦ by
    have h := twist_twist h3 x i j
    rw [hx, hx] at h
    by_contra h0
    exact hij (hζ.dvd_of_pow_eq_one _ (mul_right_cancel₀ h0 (h.symm.trans (one_mul _).symm)))
  have hdiag : ∀ i : Fin 3, -x.1 i.rev i.rev = x.1 i i := fun i ↦ by
    have h : -(ζ ^ (i + 2 * i : ℕ) * x.1 i.rev i.rev) = x.1 i i :=
      congrArg (fun y : sl (Fin 3) ℂ ↦ y.1 i i) hx
    rwa [show (i + 2 * i : ℕ) = 3 * i by ring, pow_mul, h3, one_pow, one_mul] at h
  have h1 : x.1 1 1 = 0 := neg_eq_self.1 (hdiag 1)
  ext i j
  rcases eq_or_ne i j with rfl | hij
  · fin_cases i
    · simp
    · simpa using h1
    · simpa using (hdiag 2).symm
  · rw [hoff i j (by revert i j; decide)]
    simp [hij]

/-- **Exhaustion without the twisted diagrams is false**: not every nondegenerate trigonometric
solution for a simple Lie algebra is equivalent to the solution of a triple on its extended diagram.

Route: the standard solution of the automorphism of `exists_automorphism` has it as monodromy
(`exists_solution`); the monodromy of a solution equivalent to that of a triple lies on an entire
family through the identity (`exists_path_of_isHolomorphicallyEquivalent`), and then fixes an image
of a Cartan subalgebra (`exists_forall_mem_map_eq`). -/
theorem trigonometric_classification_without_twists_refuted :
    ¬ ∀ (g : Type) [LieRing g] [LieAlgebra ℂ g] [FiniteDimensional ℂ g] [IsSimple ℂ g]
        (B : LinearMap.BilinForm ℂ g), B.Nondegenerate → B.IsSymm → B.lieInvariant g →
      ∀ (H : LieSubalgebra ℂ g) [H.IsCartanSubalgebra] (b : (rootSystem H).Base) (θ : H.root)
        (hθ : ∀ β : H.root, b.height β ≤ b.height θ) (E F : Option b.support → g),
        (∀ o, E o ∈ rootSpace H (extendedSimpleRoot b θ hθ o) ∧
          F o ∈ rootSpace H (-extendedSimpleRoot b θ hθ o) ∧ B (E o) (F o) = 1) →
      ∀ r : ℂ → g ⊗[ℂ] g, IsDifferenceYangBaxterSolution r univ → IsNondegenerateOn r univ →
        IsTrigonometric r →
        ∃ (T : BelavinDrinfeldTriple (H.dualForm B) (extendedSimpleRoot b θ hθ))
          (e : Dual ℂ H → g) (ϑ : rootSubalgebra (extendedSimpleRoot b θ hθ) T.source ≃ₗ⁅ℂ⁆
            rootSubalgebra (extendedSimpleRoot b θ hθ) T.target) (r₀ : H ⊗[ℂ] H),
          IsNormalisedRootVectors B H e ∧ IsTripleIsomorphism T E F ϑ ∧
            IsCompatibleCartanPart T r₀ ∧
            IsHolomorphicallyEquivalent r (trigonometricRMatrix T e ϑ r₀) := by
  intro h
  have hs : IsSimple ℂ (sl (Fin 3) ℂ) := SlTrace.isSimple_sl 1
  obtain ⟨A, h6, hfix⟩ := exists_automorphism
  have hcomm : ∀ x y, A x = x → A y = y → ⁅x, y⁆ = 0 := fun x y hx hy ↦ Subtype.ext <| by
    change x.1 * y.1 - y.1 * x.1 = 0
    rw [hfix x hx, hfix y hy, Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul,
      smul_comm, sub_self]
  obtain ⟨H, bas, -⟩ := TypeATwo.exists_sl_three_basis
  have := bas.isCartanSubalgebra
  refine not_forall_exists_triple A (by norm_num) h6 hcomm bas.base (fun φ ↦ ?_)
    (h (sl (Fin 3) ℂ))
  by_contra! hφ
  let f : H →ₗ[ℂ] ℂ := Matrix.entryLinearMap ℂ ℂ 0 0 ∘ₗ (sl (Fin 3) ℂ).incl.toLinearMap ∘ₗ
    (φ : sl (Fin 3) ℂ →ₗ[ℂ] sl (Fin 3) ℂ) ∘ₗ H.incl.toLinearMap
  have hf : Function.Injective f := (injective_iff_map_eq_zero f).2 fun x hx ↦ by
    have h := hfix _ (hφ x x.2)
    rw [show (φ x).1 0 0 = 0 from hx, zero_smul] at h
    exact Subtype.ext (φ.injective ((Subtype.ext h).trans (map_zero φ).symm))
  have hle := LinearMap.finrank_le_finrank_of_injective hf
  have hge := bas.linearIndependent_baseSupp.fintype_card_le_finrank
  rw [Subspace.dual_finrank_eq, Fintype.card_fin] at hge
  rw [Module.finrank_self] at hle
  omega

end FurtherTheorems.TwistedTrigonometric

end
