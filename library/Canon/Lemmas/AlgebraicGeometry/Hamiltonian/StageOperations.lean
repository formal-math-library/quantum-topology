/-
Compatibility of reduction in stages with brackets, actions and comoment maps.
-/
import Canon.Lemmas.AlgebraicGeometry.Hamiltonian.Stages

/-!
# Operations on an iterated reduction

A map `σ` given on a subalgebra of `A ⊗ C` by the formula `ρ ∘ (π ⊗ 1)` of reduction in stages
respects every operation that `π` and `ρ` respect.  The rebracketing `(A ⊗ B) ⊗ C ≅ (B ⊗ C) ⊗ A`
respects the brackets.

## Main definitions

* `IsStageMap φ π ρ σ`: `σ` is given by `ρ ∘ (π ⊗ 1)`.
* `TensorProduct.rotate`: the rebracketing.

## Main results

* `IsStageMap.apply_map`, `IsStageMap.apply_bracket`, `IsStageMap.apply_eq`: the compatibility.
* `HamiltonianAction.exists_swap`: interchanging the factors of a reduction of a product.
-/

noncomputable section

open TensorProduct HopfAlgebra RightComodule

section StageMap

variable {A C S U Z : Type} [CommRing A] [Algebra ℂ A] [CommRing C] [Algebra ℂ C] [CommRing S]
  [Algebra ℂ S] [CommRing U] [Algebra ℂ U] [CommRing Z] [Algebra ℂ Z]
  {S₁ : Subalgebra ℂ (A ⊗[ℂ] C)} {S₂ : Subalgebra ℂ (U ⊗[ℂ] C)}

/-- The map `σ` is `ρ ∘ (π ⊗ 1)` read through `φ ⊗ 1`. -/
def IsStageMap (φ : S →ₐ[ℂ] A) (π : S →ₐ[ℂ] U) (ρ : S₂ →ₐ[ℂ] Z) (σ : S₁ →ₐ[ℂ] Z) : Prop :=
  ∀ x : S₁, ∃ y, Algebra.TensorProduct.map φ (AlgHom.id ℂ C) y = x.1 ∧
    ∀ y', Algebra.TensorProduct.map φ (AlgHom.id ℂ C) y' = x.1 →
      ∃ z : S₂, (z : U ⊗[ℂ] C) = Algebra.TensorProduct.map π (AlgHom.id ℂ C) y' ∧ σ x = ρ z

variable {φ : S →ₐ[ℂ] A} {π : S →ₐ[ℂ] U} {ρ : S₂ →ₐ[ℂ] Z} {σ : S₁ →ₐ[ℂ] Z}

/-- The value at an element with a given preimage. -/
theorem IsStageMap.apply_eq (h : IsStageMap φ π ρ σ) (x : S₁) (y : S ⊗[ℂ] C) (z : S₂)
    (hy : Algebra.TensorProduct.map φ (AlgHom.id ℂ C) y = x.1)
    (hz : (z : U ⊗[ℂ] C) = Algebra.TensorProduct.map π (AlgHom.id ℂ C) y) : σ x = ρ z := by
  obtain ⟨_, -, h'⟩ := h x
  obtain ⟨z', hz', hσ⟩ := h' y hy
  rw [hσ, show z' = z from Subtype.ext (hz'.trans hz.symm)]

/-- A stage map respects compatible operators. -/
theorem IsStageMap.apply_map (h : IsStageMap φ π ρ σ) {f : A →ₐ[ℂ] A} {f' : U →ₐ[ℂ] U}
    (hf : ∀ s, ∃ r, φ r = f (φ s) ∧ π r = f' (π s)) (g : C →ₐ[ℂ] C) {k : Z → Z}
    (hρ : ∀ z : S₂, ∃ r : S₂,
      (r : U ⊗[ℂ] C) = Algebra.TensorProduct.map f' g z.1 ∧ ρ r = k (ρ z))
    (x x' : S₁) (hx : (x' : A ⊗[ℂ] C) = Algebra.TensorProduct.map f g x.1) :
    σ x' = k (σ x) := by
  obtain ⟨y, hy, hyσ⟩ := h x
  obtain ⟨z, hz, hσ⟩ := hyσ y hy
  obtain ⟨y', hy₁, hy₂⟩ := TensorProduct.exists_lift_map hf g y
  obtain ⟨r, hr₁, hr₂⟩ := hρ z
  rw [hy, ← hx] at hy₁
  rw [← hz, ← hr₁] at hy₂
  rw [hσ, ← hr₂, h.apply_eq x' y' r hy₁ hy₂.symm]

/-- A stage map respects brackets. -/
theorem IsStageMap.apply_bracket (h : IsStageMap φ π ρ σ) {P : PoissonAlgebra ℂ A}
    {Q : PoissonAlgebra ℂ U} (R : PoissonAlgebra ℂ C) {b : Z → Z → Z}
    (hb : ∀ s s', ∃ r, φ r = P.bracket (φ s) (φ s') ∧ π r = Q.bracket (π s) (π s'))
    (hρ : ∀ z z' : S₂, ∃ r : S₂,
      (r : U ⊗[ℂ] C) = (Q.tensorProduct R).bracket z.1 z'.1 ∧ ρ r = b (ρ z) (ρ z'))
    (x x' x'' : S₁) (hx : (x'' : A ⊗[ℂ] C) = (P.tensorProduct R).bracket x.1 x'.1) :
    σ x'' = b (σ x) (σ x') := by
  obtain ⟨y, hy, hyσ⟩ := h x
  obtain ⟨z, hz, hσ⟩ := hyσ y hy
  obtain ⟨y', hy', hyσ'⟩ := h x'
  obtain ⟨z', hz', hσ'⟩ := hyσ' y' hy'
  obtain ⟨w, hw₁, hw₂⟩ := TensorProduct.exists_lift_bracket R hb y y'
  obtain ⟨r, hr₁, hr₂⟩ := hρ z z'
  rw [hy, hy', ← hx] at hw₁
  rw [← hz, ← hz', ← hr₁] at hw₂
  rw [hσ, hσ', ← hr₂, h.apply_eq x'' w r hw₁ hw₂.symm]

end StageMap

namespace TensorProduct

variable (A B C : Type) [CommRing A] [Algebra ℂ A] [CommRing B] [Algebra ℂ B] [CommRing C]
  [Algebra ℂ C]

/-- The rebracketing `(A ⊗ B) ⊗ C ≅ (B ⊗ C) ⊗ A`. -/
def rotate : (A ⊗[ℂ] B) ⊗[ℂ] C ≃ₐ[ℂ] (B ⊗[ℂ] C) ⊗[ℂ] A :=
  (Algebra.TensorProduct.assoc ℂ ℂ ℂ A B C).trans (Algebra.TensorProduct.comm ℂ A (B ⊗[ℂ] C))

variable {A B C}

/-- Rebracketing a pure tensor. -/
@[simp]
theorem rotate_tmul (a : A) (b : B) (c : C) : rotate A B C ((a ⊗ₜ b) ⊗ₜ c) = (b ⊗ₜ c) ⊗ₜ a := by
  simp [rotate]

/-- Rebracketing commutes with factorwise maps. -/
theorem rotate_map (f : A →ₐ[ℂ] A) (g : B →ₐ[ℂ] B) (h : C →ₐ[ℂ] C) (z : (A ⊗[ℂ] B) ⊗[ℂ] C) :
    rotate A B C (Algebra.TensorProduct.map (Algebra.TensorProduct.map f g) h z) =
      Algebra.TensorProduct.map (Algebra.TensorProduct.map g h) f (rotate A B C z) := by
  induction z using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul u c =>
    induction u using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy => simp only [add_tmul, map_add, hx, hy]
    | tmul a b => simp

/-- Rebracketing respects the brackets. -/
theorem rotate_bracket (P : PoissonAlgebra ℂ A) (Q : PoissonAlgebra ℂ B) (R : PoissonAlgebra ℂ C)
    (z w : (A ⊗[ℂ] B) ⊗[ℂ] C) :
    rotate A B C (((P.tensorProduct Q).tensorProduct R).bracket z w) =
      ((Q.tensorProduct R).tensorProduct P).bracket (rotate A B C z) (rotate A B C w) := by
  induction z using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => simp only [map_add, LinearMap.add_apply, hx, hy]
  | tmul u c =>
    induction u using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy => simp only [add_tmul, map_add, LinearMap.add_apply, hx, hy]
    | tmul a b =>
      induction w using TensorProduct.induction_on with
      | zero => simp
      | add x y hx hy => simp only [map_add, hx, hy]
      | tmul u' c' =>
        induction u' using TensorProduct.induction_on with
        | zero => simp
        | add x y hx hy => simp only [add_tmul, map_add, hx, hy]
        | tmul a' b' =>
          simp only [PoissonAlgebra.tensorProduct, PoissonAlgebra.tensorProductBracket_tmul,
            Algebra.TensorProduct.tmul_mul_tmul, add_tmul, map_add, rotate_tmul]
          abel

end TensorProduct

namespace HamiltonianAction

variable {A : Type} [CommRing A] [Algebra ℂ A] {P : PoissonAlgebra ℂ A} {B Z : Type}
  [CommRing B] [Algebra ℂ B] {Q : PoissonAlgebra ℂ B} [CommRing Z] [Algebra ℂ Z]
  {G : ComplexAlgebraicGroup} [Algebra.Smooth ℂ G.functions]

/-- Interchanging the factors of a reduction of a product. -/
theorem exists_swap (a : HamiltonianAction P G) (b : HamiltonianAction Q G)
    {ρ : (a.tensor b).isAlgebraCoaction.invariantSubalgebra →ₐ[ℂ] Z}
    (hρ : IsInvariantQuotient (a.tensor b).isAlgebraCoaction.invariantSubalgebra
      (a.tensor b).zeroFibreIdeal ρ) :
    ∃ ρ' : (b.tensor a).isAlgebraCoaction.invariantSubalgebra →ₐ[ℂ] Z,
      IsInvariantQuotient (b.tensor a).isAlgebraCoaction.invariantSubalgebra
        (b.tensor a).zeroFibreIdeal ρ' ∧
      ∀ z, ∃ w : (a.tensor b).isAlgebraCoaction.invariantSubalgebra,
        (w : A ⊗[ℂ] B) = Algebra.TensorProduct.comm ℂ B A z.1 ∧ ρ' z = ρ w := by
  let c := Algebra.TensorProduct.comm ℂ B A
  have hact : ∀ g z, c ((b.tensor a).act g z) = (a.tensor b).act g (c z) := fun g z ↦ by
    rw [tensor_act, tensor_act]
    induction z using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy => simp only [map_add, hx, hy]
    | tmul u v => simp [c]
  have hmem : ∀ z, c z ∈ (a.tensor b).isAlgebraCoaction.invariantSubalgebra ↔
      z ∈ (b.tensor a).isAlgebraCoaction.invariantSubalgebra := fun z ↦ by
    refine ⟨fun h ↦ (b.tensor a).mem_invariants fun g ↦ c.injective ?_,
      fun h ↦ (a.tensor b).mem_invariants fun g ↦ ?_⟩
    · rw [hact, act_eq_reynolds, reynolds_point_of_mem_invariants (a.tensor b).coaction g h]
    · rw [← hact, act_eq_reynolds, reynolds_point_of_mem_invariants (b.tensor a).coaction g h]
  have hI : ∀ z, c z ∈ (a.tensor b).zeroFibreIdeal ↔ z ∈ (b.tensor a).zeroFibreIdeal := by
    have : (b.tensor a).zeroFibreIdeal.map c.toRingEquiv.toRingHom =
        (a.tensor b).zeroFibreIdeal := by
      rw [zeroFibreIdeal, Ideal.map_span, ← Set.range_comp]
      exact congrArg (Ideal.span ∘ Set.range) (funext fun ξ ↦ by simp [c, add_comm])
    intro z
    rw [← this]
    exact Ideal.apply_mem_of_equiv_iff (f := c.toRingEquiv)
  let φ : (b.tensor a).isAlgebraCoaction.invariantSubalgebra ≃ₐ[ℂ]
      (a.tensor b).isAlgebraCoaction.invariantSubalgebra :=
    AlgEquiv.ofBijective ((c.toAlgHom.comp (Subalgebra.val _)).codRestrict _
        fun z ↦ (hmem z.1).mpr z.2)
      ⟨fun x y h ↦ Subtype.ext (c.injective (congrArg Subtype.val h)),
        fun w ↦ ⟨⟨c.symm w.1, (hmem _).mp (by rw [c.apply_symm_apply]; exact w.2)⟩,
          Subtype.ext (c.apply_symm_apply _)⟩⟩
  exact ⟨ρ.comp φ.toAlgHom, hρ.comp φ fun z ↦ hI z.1, fun z ↦ ⟨φ z, rfl, rfl⟩⟩

end HamiltonianAction
