/-
Restriction along a morphism of p-DG algebras as a module of homomorphisms.
-/
import Canon.Algebra.PDG.Restrict

/-!
# Restriction is `HOM_A(A_B, -)`

A morphism `φ : B → A` of p-DG algebras makes the left ideal `A φ(1)` a p-DG bimodule over `A` and
`B`. For a p-DG module `M` over `A`, evaluation at `φ(1)` identifies the `A`-linear maps from it to
`M` with the restriction `φ(1) M`: degrees, the action of `B` and the differential agree.
-/

namespace Checks.RestrictionHom

universe u

variable {k : Type u} [CommRing k] {p : ℕ} {δ : ℤ} {A B : PDG.Alg k p δ} (φ : PDG.AlgHom B A)

/-- The bimodule `A_B`: the left ideal of the idempotent `φ(1)`. -/
def ideal : Submodule A.carrier A.carrier :=
  A.carrier ∙ φ.toNonUnitalAlgHom 1

/-- The ideal holds the elements fixed by `φ(1)` on the right. -/
theorem mem_ideal {x : A.carrier} : x ∈ ideal φ ↔ x * φ.toNonUnitalAlgHom 1 = x := by
  refine Submodule.mem_span_singleton.trans ⟨?_, fun h => ⟨x, h⟩⟩
  rintro ⟨a, rfl⟩
  rw [smul_eq_mul, mul_assoc, φ.map_one_mul]

/-- `B` acts on the ideal from the right and the differential keeps it. -/
theorem ideal_stable {x : A.carrier} (hx : x ∈ ideal φ) (b : B.carrier) :
    x * φ.toNonUnitalAlgHom b ∈ ideal φ ∧ A.d x ∈ ideal φ := by
  refine ⟨(mem_ideal φ).2 (by rw [mul_assoc, ← map_mul, mul_one]), (mem_ideal φ).2 ?_⟩
  conv_rhs => rw [← (mem_ideal φ).1 hx, A.isPDGAlgebra.leibniz, φ.d_map_one, mul_zero, add_zero]

/-- **Restriction is `HOM_A(A_B, -)`.** Evaluation at `φ(1)` is a bijection from the `A`-linear maps
`A φ(1) → M` to `φ(1) M`. A map raises degrees by `n` exactly when its value has degree `n`, the
action `(b f) x = f (x φ(b))` becomes that of `B` on `φ(1) M`, and `∂ f = ∂ ∘ f - f ∘ ∂` becomes the
differential. -/
theorem exists_equiv (M : PDG.Mod A) :
    ∃ e : (ideal φ →ₗ[A.carrier] M.carrier) ≃+ (M.restrict φ).carrier,
      (∀ f, (e f).1 = f ⟨φ.toNonUnitalAlgHom 1, (mem_ideal φ).2 (φ.map_one_mul 1)⟩) ∧
      (∀ f n, (∀ i, ∀ x : ideal φ, x.1 ∈ A.grading i → f x ∈ M.grading (i + n)) ↔
        e f ∈ (M.restrict φ).grading n) ∧
      (∀ f g b, (∀ x : ideal φ, g x = f ⟨x.1 * φ.toNonUnitalAlgHom b, (ideal_stable φ x.2 b).1⟩) →
        e g = b • e f) ∧
      ∀ f g, (∀ x : ideal φ, g x = M.d (f x) - f ⟨A.d x.1, (ideal_stable φ x.2 1).2⟩) →
        e g = (M.restrict φ).d (e f) := by
  let u : ideal φ := ⟨φ.toNonUnitalAlgHom 1, (mem_ideal φ).2 (φ.map_one_mul 1)⟩
  have hu : ∀ (f : ideal φ →ₗ[A.carrier] M.carrier) (x : ideal φ), f x = x.1 • f u := fun f x => by
    rw [← map_smul]
    exact congrArg f (Subtype.ext ((mem_ideal φ).1 x.2).symm)
  let e : (ideal φ →ₗ[A.carrier] M.carrier) ≃+ (M.restrict φ).carrier :=
    { toFun := fun f => ⟨f u, (hu f u).symm⟩
      invFun := fun m => (LinearMap.toSpanSingleton A.carrier M.carrier m.1).comp (ideal φ).subtype
      left_inv := fun f => LinearMap.ext fun x => (hu f x).symm
      right_inv := fun m => Subtype.ext m.2
      map_add' := fun f g => rfl }
  refine ⟨e, fun _ => rfl, fun f n => ⟨fun h => ?_, fun h i x hx => ?_⟩, fun f g b h => ?_,
    fun f g h => ?_⟩
  · have := h 0 u (φ.map_mem 0 1 B.isPDGAlgebra.graded.one_mem)
    rwa [zero_add] at this
  · rw [hu]
    exact M.smul_mem hx h
  · refine Subtype.ext ((h u).trans ((hu f _).trans ?_))
    show (φ.toNonUnitalAlgHom 1 * φ.toNonUnitalAlgHom b) • f u = φ.toNonUnitalAlgHom b • f u
    rw [φ.map_one_mul]
  · refine Subtype.ext ((h u).trans ?_)
    show M.d (f u) - f ⟨A.d (φ.toNonUnitalAlgHom 1), _⟩ = M.d (f u)
    rw [hu f ⟨A.d (φ.toNonUnitalAlgHom 1), _⟩]
    show M.d (f u) - A.d (φ.toNonUnitalAlgHom 1) • f u = M.d (f u)
    rw [φ.d_map_one, zero_smul, sub_zero]

end Checks.RestrictionHom
