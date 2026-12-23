/-
Algebras from bilinear products on modules.
-/
import Canon.RingTheory.Poisson.DeformationQuantization
import Mathlib.Algebra.Algebra.Basic
import Mathlib.Tactic.Abel

/-!
# Algebras from bilinear products

An associative unital bilinear product on a module makes it an algebra, commutative with the
product; a quotient that respects the product is the image of an algebra homomorphism, and a
bracket on it with the laws of a Poisson bracket gives a Poisson algebra.

## Main results

* `LinearMap.exists_algebra_of_bilinear`, `exists_commAlgebra_of_bilinear`: the algebras.
* `LinearMap.exists_poissonQuotient`: the Poisson algebra of a commutative quotient.
-/

universe u v

namespace LinearMap

variable {R : Type v} [CommRing R]

/-- An associative bilinear product with a unit makes a module an algebra. -/
theorem exists_algebra_of_bilinear {M : Type u} [AddCommGroup M] [Module R M]
    (mul : M →ₗ[R] M →ₗ[R] M) (one : M) (hassoc : ∀ a b c, mul (mul a b) c = mul a (mul b c))
    (hone : ∀ a, mul one a = a ∧ mul a one = a) :
    ∃ (A : Type u) (_ : Ring A) (_ : Algebra R A) (e : M ≃ₗ[R] A),
      (∀ a b, e (mul a b) = e a * e b) ∧ e one = 1 := by
  let : Ring M :=
    { ‹AddCommGroup M› with
      mul := fun a b => mul a b
      one := one
      left_distrib := fun a b c => map_add (mul a) b c
      right_distrib := fun a b c => mul.map_add₂ a b c
      zero_mul := fun a => mul.map_zero₂ a
      mul_zero := fun a => map_zero (mul a)
      mul_assoc := hassoc
      one_mul := fun a => (hone a).1
      mul_one := fun a => (hone a).2 }
  let : Algebra R M := Algebra.ofModule (fun r a b => mul.map_smul₂ r a b) fun r a b =>
    map_smul (mul a) r b
  exact ⟨M, _, _, LinearEquiv.refl R M, fun _ _ => rfl, rfl⟩

/-- An associative, commutative bilinear product with a unit makes a module a commutative
algebra. -/
theorem exists_commAlgebra_of_bilinear {M : Type u} [AddCommGroup M] [Module R M]
    (mul : M →ₗ[R] M →ₗ[R] M) (one : M) (hassoc : ∀ a b c, mul (mul a b) c = mul a (mul b c))
    (hcomm : ∀ a b, mul a b = mul b a) (hone : ∀ a, mul one a = a) :
    ∃ (A : Type u) (_ : CommRing A) (_ : Algebra R A) (e : M ≃ₗ[R] A),
      (∀ a b, e (mul a b) = e a * e b) ∧ e one = 1 := by
  let : CommRing M :=
    { ‹AddCommGroup M› with
      mul := fun a b => mul a b
      one := one
      left_distrib := fun a b c => map_add (mul a) b c
      right_distrib := fun a b c => mul.map_add₂ a b c
      zero_mul := fun a => mul.map_zero₂ a
      mul_zero := fun a => map_zero (mul a)
      mul_assoc := hassoc
      mul_comm := hcomm
      one_mul := hone
      mul_one := fun a => (hcomm a one).trans (hone a) }
  let : Algebra R M := Algebra.ofModule (fun r a b => mul.map_smul₂ r a b) fun r a b =>
    map_smul (mul a) r b
  exact ⟨M, _, _, LinearEquiv.refl R M, fun _ _ => rfl, rfl⟩

/-- The classical limit of a product: when the reduction modulo `t` of an associative product is
commutative and carries a bracket with the laws of a Poisson bracket, the module is an algebra
with a homomorphism onto a Poisson algebra, linearly the quotient. -/
theorem exists_poissonQuotient {M : Type u} [AddCommGroup M] [Module R M] {t : R}
    (mul : M →ₗ[R] M →ₗ[R] M) (one : M) (hassoc : ∀ a b c, mul (mul a b) c = mul a (mul b c))
    (hone : ∀ a, mul one a = a ∧ mul a one = a)
    (hdiv : ∀ x y, ∃ z, mul x y - mul y x = t • z)
    (mulC br : (M ⧸ range (t • (LinearMap.id : M →ₗ[R] M))) →ₗ[R]
      (M ⧸ range (t • (LinearMap.id : M →ₗ[R] M))) →ₗ[R] M ⧸ range (t • (LinearMap.id : M →ₗ[R] M)))
    (hmulC : ∀ x y, mulC ((range (t • LinearMap.id)).mkQ x) ((range (t • LinearMap.id)).mkQ y) =
      (range (t • LinearMap.id)).mkQ (mul x y))
    (hbr : ∀ x y z, mul x y - mul y x = t • z →
      br ((range (t • LinearMap.id)).mkQ x) ((range (t • LinearMap.id)).mkQ y) =
        (range (t • LinearMap.id)).mkQ z)
    (hcomm : ∀ a b, mulC a b = mulC b a) (hassocC : ∀ a b c, mulC (mulC a b) c = mulC a (mulC b c))
    (honeC : ∀ a, mulC ((range (t • LinearMap.id)).mkQ one) a = a) (hself : ∀ a, br a a = 0)
    (hjac : ∀ a b c, br a (br b c) + br b (br c a) + br c (br a b) = 0)
    (hleib : ∀ a b c, br a (mulC b c) = mulC (br a b) c + mulC b (br a c)) :
    ∃ (A : Type u) (_ : Ring A) (_ : Algebra R A) (e : M ≃ₗ[R] A)
      (C : Type u) (_ : CommRing C) (_ : Algebra R C)
      (f : (M ⧸ range (t • (LinearMap.id : M →ₗ[R] M))) ≃ₗ[R] C)
      (π : A →ₐ[R] C) (P : PoissonAlgebra R C),
      (∀ a b, e (mul a b) = e a * e b) ∧ e one = 1 ∧
      (∀ a b, f (mulC a b) = f a * f b) ∧ f ((range (t • LinearMap.id)).mkQ one) = 1 ∧
      (∀ x, π (e x) = f ((range (t • LinearMap.id)).mkQ x)) ∧
      (∀ a b, P.bracket (f a) (f b) = f (br a b)) ∧
      (∀ a b : A, ∃ z, a * b - b * a = t • z) ∧ Function.Surjective π ∧
      (∀ a, π a = 0 ↔ ∃ b, a = t • b) ∧
      ∀ a b z, a * b - b * a = t • z → P.bracket (π a) (π b) = π z := by
  obtain ⟨A, _, _, e, he, he1⟩ := exists_algebra_of_bilinear mul one hassoc hone
  obtain ⟨C, _, _, f, hf, hf1⟩ := exists_commAlgebra_of_bilinear mulC
    ((range (t • LinearMap.id)).mkQ one) hassocC hcomm honeC
  let π : A →ₐ[R] C := AlgHom.ofLinearMap
    (f.toLinearMap ∘ₗ (range (t • LinearMap.id)).mkQ ∘ₗ e.symm.toLinearMap)
    (by
      simp only [coe_comp, LinearEquiv.coe_coe, Function.comp_apply]
      rw [← he1, e.symm_apply_apply, hf1])
    fun a b => by
      simp only [coe_comp, LinearEquiv.coe_coe, Function.comp_apply]
      rw [show a * b = e (mul (e.symm a) (e.symm b)) by simp [he], e.symm_apply_apply, ← hmulC, hf]
  have hπ : ∀ x, π (e x) = f ((range (t • LinearMap.id)).mkQ x) := fun x => by
    simp [π]
  have hswap : ∀ a b, br a b = -br b a := fun a b => by
    have := hself (a + b)
    simp only [map_add, add_apply, hself, zero_add, add_zero] at this
    exact eq_neg_of_add_eq_zero_right this
  let P : PoissonAlgebra R C :=
    { bracket := (br.compl₁₂ f.symm.toLinearMap f.symm.toLinearMap).compr₂ f.toLinearMap
      bracket_self := fun a => by simp [hself]
      jacobi := fun a b c => by
        simp only [compr₂_apply, compl₁₂_apply, LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply,
          ← map_add]
        refine congrArg f ?_
        have h := hjac (f.symm a) (f.symm b) (f.symm c)
        rw [hswap (f.symm c) (f.symm a), map_neg, hswap (f.symm c) (br (f.symm a) (f.symm b))] at h
        rw [← sub_eq_zero, ← h]
        abel
      leibniz := fun a b c => by
        simp only [compr₂_apply, compl₁₂_apply, LinearEquiv.coe_coe]
        rw [show b * c = f (mulC (f.symm b) (f.symm c)) by simp [hf], f.symm_apply_apply, hleib,
          map_add, hf, hf, f.apply_symm_apply, f.apply_symm_apply] }
  have hP : ∀ a b, P.bracket (f a) (f b) = f (br a b) := fun a b => by simp [P]
  refine ⟨A, _, _, e, C, _, _, f, π, P, he, he1, hf, hf1, hπ, hP, fun a b => ?_, fun c => ?_,
    fun a => ?_, fun a b z hz => ?_⟩
  · obtain ⟨z, hz⟩ := hdiv (e.symm a) (e.symm b)
    refine ⟨e z, ?_⟩
    have := congrArg e hz
    simpa [he] using this
  · obtain ⟨x, hx⟩ := (range (t • LinearMap.id)).mkQ_surjective (f.symm c)
    exact ⟨e x, by rw [hπ, hx, f.apply_symm_apply]⟩
  · obtain ⟨x, rfl⟩ := e.surjective a
    rw [hπ, f.map_eq_zero_iff, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
    refine ⟨?_, ?_⟩
    · rintro ⟨y, rfl⟩
      exact ⟨e y, by simp⟩
    · rintro ⟨b, hb⟩
      exact ⟨e.symm b, e.injective (by simp [hb])⟩
  · obtain ⟨x, rfl⟩ := e.surjective a
    obtain ⟨y, rfl⟩ := e.surjective b
    obtain ⟨w, rfl⟩ := e.surjective z
    rw [hπ, hπ, hπ, hP, hbr x y w (e.injective (by simp [he, hz]))]

end LinearMap
