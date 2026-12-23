import Canon.AlgebraicGeometry.Group.Reductive
import Mathlib.RingTheory.Norm.Transitivity
import Mathlib.RingTheory.Trace.Basic

/-!
# The universal cocharacter of an induced torus

For a finite Galois extension `E` of `L`, the universal cocharacter of the torus `R_{E/L} 𝔾_m`
exists, is natural, and is the only one.
-/

open TensorProduct

noncomputable section

namespace ComplementaryLemmas.Kottwitz

section Unique

variable {L E : Type} [Field L] [Field E] [Algebra L E]

section Component

variable (A : Type) [CommRing A] [Algebra L A] [Algebra E A] [IsScalarTower L E A]

/-- The component at `σ` of an element of `E ⊗_L A`, for an `E`-algebra `A`. -/
abbrev component (σ : E ≃ₐ[L] E) : E ⊗[L] A →ₐ[L] A :=
  Algebra.TensorProduct.productMap ((IsScalarTower.toAlgHom L E A).comp σ.toAlgHom) (AlgHom.id L A)

theorem component_tmul (σ : E ≃ₐ[L] E) (e : E) (a : A) :
    component A σ (e ⊗ₜ a) = algebraMap E A (σ e) * a :=
  Algebra.TensorProduct.productMap_apply_tmul _ _ e a

open Classical in
/-- The universal cocharacter has the component `a` at the identity and `1` elsewhere. -/
theorem component_universal [FiniteDimensional L E] [IsGalois L E]
    {μ : ∀ (R : Type) [CommRing R] [Algebra L R] [Algebra E R] [IsScalarTower L E R],
      Rˣ →* (E ⊗[L] R)ˣ} (hμ : AlgebraicTorus.IsUniversalCocharacter μ) (σ : E ≃ₐ[L] E) (a : Aˣ) :
    component A σ (μ A a : E ⊗[L] A) = if σ = 1 then (a : A) else 1 := by
  by_cases hσ : σ = 1
  · subst hσ
    rw [if_pos rfl]
    exact (hμ A a).1
  · rw [if_neg hσ]
    exact (hμ A a).2 σ hσ

end Component

variable [FiniteDimensional L E] [IsGalois L E] {A : Type} [CommRing A] [Algebra L A] [Algebra E A]
  [IsScalarTower L E A]

theorem eq_zero_of_component {w : E ⊗[L] A} (h : ∀ σ, component A σ w = 0) : w = 0 := by
  classical
  let b := Module.finBasis L E
  let T (j) : E ⊗[L] A →ₗ[L] A := TensorProduct.lid L A ∘ₗ
    ((Algebra.traceForm L E).flip (b.traceDual j)).rTensor A
  have h1 (j) (w : E ⊗[L] A) :
      T j w = ∑ σ : E ≃ₐ[L] E, algebraMap E A (σ (b.traceDual j)) * component A σ w := by
    induction w using TensorProduct.induction_on with
    | zero => simp only [map_zero, mul_zero, Finset.sum_const_zero]
    | add x y hx hy => simp only [map_add, hx, hy, mul_add, Finset.sum_add_distrib]
    | tmul e a =>
      simp only [component_tmul, ← mul_assoc, ← map_mul, ← Finset.sum_mul]
      rw [← map_sum, ← trace_eq_sum_automorphisms, ← IsScalarTower.algebraMap_apply,
        ← Algebra.smul_def, mul_comm]
      rfl
  have h2 (w : E ⊗[L] A) : w = ∑ j, b j ⊗ₜ T j w := by
    induction w using TensorProduct.induction_on with
    | zero => simp only [map_zero, TensorProduct.tmul_zero, Finset.sum_const_zero]
    | add x y hx hy =>
      conv_lhs => rw [hx, hy]
      simp only [map_add, TensorProduct.tmul_add, Finset.sum_add_distrib]
    | tmul e a =>
      have hT (j) : b j ⊗ₜ[L] T j (e ⊗ₜ a) = (b.repr e j • b j) ⊗ₜ a := by
        rw [TensorProduct.smul_tmul]
        conv_rhs => rw [← b.traceDual_traceDual, Module.Basis.traceDual_repr_apply]
        rw [b.traceDual_traceDual]
        rfl
      rw [Finset.sum_congr rfl fun j _ => hT j, ← TensorProduct.sum_tmul, b.sum_repr]
  rw [h2 w]
  refine Finset.sum_eq_zero fun j _ => ?_
  rw [h1, Finset.sum_eq_zero fun σ _ => by rw [h σ, mul_zero], TensorProduct.tmul_zero]

/-- An element of `E ⊗_L A` is determined by its components. -/
theorem component_ext {u v : E ⊗[L] A} (h : ∀ σ, component A σ u = component A σ v) : u = v :=
  sub_eq_zero.1 (eq_zero_of_component fun σ => by rw [map_sub, h σ, sub_self])

variable {μ : ∀ (R : Type) [CommRing R] [Algebra L R] [Algebra E R] [IsScalarTower L E R],
  Rˣ →* (E ⊗[L] R)ˣ} (hμ : AlgebraicTorus.IsUniversalCocharacter μ)

include hμ

/-- The universal cocharacter is natural. -/
theorem map_universal {B : Type} [CommRing B] [Algebra L B] [Algebra E B] [IsScalarTower L E B]
    (φ : A →ₐ[E] B) (a : Aˣ) :
    Units.map (Algebra.TensorProduct.map (AlgHom.id L E) (φ.restrictScalars L) :
      E ⊗[L] A →* E ⊗[L] B) (μ A a) = μ B (Units.map (φ : A →* B) a) := by
  classical
  refine Units.ext (component_ext fun σ => ?_)
  have h (w : E ⊗[L] A) : component B σ (Algebra.TensorProduct.map (AlgHom.id L E)
      (φ.restrictScalars L) w) = φ (component A σ w) := by
    induction w using TensorProduct.induction_on with
    | zero => simp only [map_zero]
    | add x y hx hy => simp only [map_add, hx, hy]
    | tmul e a =>
      rw [Algebra.TensorProduct.map_tmul, component_tmul, component_tmul, map_mul,
        AlgHom.commutes]
      rfl
  refine (h _).trans ?_
  rw [component_universal _ hμ, component_universal _ hμ]
  split
  · rfl
  · exact map_one φ

/-- In `E ⊗_L E` the element `x ⊗ 1` is the product of the conjugates of the universal
cocharacter at `x`. -/
theorem includeLeft_eq_prod (x : Eˣ) :
    Units.map ((Algebra.TensorProduct.includeLeft : E →ₐ[L] E ⊗[L] E) : E →* E ⊗[L] E) x =
      ∏ σ : E ≃ₐ[L] E, Units.map (Algebra.TensorProduct.map (AlgHom.id L E) σ.toAlgHom :
        E ⊗[L] E →* E ⊗[L] E) (μ E x) := by
  classical
  refine Units.ext (component_ext fun τ => ?_)
  have h (σ : E ≃ₐ[L] E) (w : E ⊗[L] E) : component E τ (Algebra.TensorProduct.map (AlgHom.id L E)
      σ.toAlgHom w) = σ (component E (σ⁻¹ * τ) w) := by
    induction w using TensorProduct.induction_on with
    | zero => simp only [map_zero]
    | add x y hx hy => simp only [map_add, hx, hy]
    | tmul e a =>
      rw [Algebra.TensorProduct.map_tmul, component_tmul, component_tmul, map_mul]
      exact congrArg (· * σ a) (σ.apply_symm_apply _).symm
  rw [Units.coe_prod, map_prod, Finset.prod_eq_single τ]
  · refine (component_tmul E τ (x : E) 1).trans ?_
    refine Eq.trans ?_ (h τ _).symm
    rw [inv_mul_cancel, component_universal _ hμ, if_pos rfl, mul_one]
    rfl
  · intro σ _ hσ
    refine (h σ _).trans ?_
    rw [component_universal _ hμ, if_neg fun e => hσ (inv_mul_eq_one.1 e), map_one]
  · exact fun h => (h (Finset.mem_univ _)).elim

end Unique

section Exists

variable (L E : Type) [Field L] [Field E] [Algebra L E] [FiniteDimensional L E] [IsGalois L E]

open Classical in
theorem sum_conj_mul_traceDual (σ : E ≃ₐ[L] E) :
    ∑ j, σ (Module.finBasis L E j) * (Module.finBasis L E).traceDual j =
      if σ = 1 then 1 else 0 := by
  let b := Module.finBasis L E
  let M : Matrix (E ≃ₐ[L] E) (Fin (Module.finrank L E)) E := .of fun σ j => σ (b j)
  let N : Matrix (Fin (Module.finrank L E)) (E ≃ₐ[L] E) E := .of fun j σ => σ (b.traceDual j)
  have hNM : N * M = 1 := by
    ext i j
    have h : ∑ σ : E ≃ₐ[L] E, σ (b.traceDual i) * σ (b j) =
        algebraMap L E (Algebra.trace L E (b.traceDual i * b j)) := by
      simp only [← map_mul, trace_eq_sum_automorphisms]
    refine (Matrix.mul_apply).trans (h.trans ?_)
    rw [b.trace_traceDual_mul, Matrix.one_apply]
    split <;> simp_all [eq_comm]
  have hMN : M * N = 1 := by
    refine (Matrix.mul_eq_one_comm_of_equiv (Fintype.equivOfCardEq ?_)).1 hNM
    rw [Fintype.card_fin, ← Nat.card_eq_fintype_card, IsGalois.card_aut_eq_finrank]
  have := congrFun (congrFun hMN σ) 1
  exact (Matrix.mul_apply).symm.trans (this.trans Matrix.one_apply)

variable (A : Type) [CommRing A] [Algebra L A] [Algebra E A] [IsScalarTower L E A]

/-- The idempotent of `E ⊗_L A` with component `1` at the identity and `0` elsewhere. -/
def idempotent : E ⊗[L] A :=
  ∑ j, Module.finBasis L E j ⊗ₜ algebraMap E A ((Module.finBasis L E).traceDual j)

open Classical in
theorem component_idempotent (σ : E ≃ₐ[L] E) :
    component A σ (idempotent L E A) = if σ = 1 then 1 else 0 := by
  simp only [idempotent, map_sum, component_tmul, ← map_mul]
  rw [← map_sum, sum_conj_mul_traceDual]
  split
  · exact map_one _
  · exact map_zero _

/-- The universal cocharacter of `R_{E/L} 𝔾_m`. -/
def universal (A : Type) [CommRing A] [Algebra L A] [Algebra E A] [IsScalarTower L E A] :
    Aˣ →* (E ⊗[L] A)ˣ :=
  MonoidHom.toHomUnits
    { toFun a := 1 + idempotent L E A * (1 ⊗ₜ (a : A) - 1)
      map_one' := by
        rw [Units.val_one, ← Algebra.TensorProduct.one_def, sub_self, mul_zero, add_zero]
      map_mul' a b := component_ext fun σ => by
        classical
        simp only [map_mul, map_add, map_sub, map_one, component_idempotent, component_tmul,
          Units.val_mul, one_mul]
        split
        · ring
        · ring }

/-- The universal cocharacter exists. -/
theorem isUniversalCocharacter_universal :
    AlgebraicTorus.IsUniversalCocharacter (universal L E) := by
  classical
  intro A _ _ _ _ a
  have h (σ : E ≃ₐ[L] E) : component A σ (universal L E A a : E ⊗[L] A) =
      if σ = 1 then (a : A) else 1 := by
    refine (map_add _ _ _).trans ?_
    simp only [map_mul, map_sub, map_one, component_idempotent, component_tmul, one_mul]
    split <;> ring
  exact ⟨(h 1).trans (if_pos rfl), fun σ hσ => (h σ).trans (if_neg hσ)⟩

end Exists

end ComplementaryLemmas.Kottwitz
