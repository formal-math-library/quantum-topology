import Canon.AlgebraicTopology.TQFT.OpenClosed.Cardy
import Canon.CategoryTheory.Monoidal.Symmetric.Super
import Canon.RingTheory.Frobenius.Basic

open DirectSum OpenClosedTFT

noncomputable section

universe v w

namespace OpenClosedCardySanity

section Fermion

variable {R V : Type*} [CommRing R] [AddCommGroup V] [Module R V]

/-- `F` acts as `n` on states of degree `n`.
Catalogue: qt-def-fermion-number-operator. -/
theorem fermionNumber_of_mem (𝒱 : ℤ → Submodule R V) [Decomposition 𝒱] {n : ℤ} {x : V}
    (hx : x ∈ 𝒱 n) : fermionNumber 𝒱 x = (n : R) • x := by
  have h : decomposeLinearEquiv 𝒱 x = lof R ℤ (fun i => 𝒱 i) n ⟨x, hx⟩ := by
    rw [decomposeLinearEquiv_apply, decompose_of_mem 𝒱 hx]; rfl
  simp only [fermionNumber, LinearMap.comp_apply, LinearEquiv.coe_coe, h, toModule_lof,
    LinearMap.smul_apply, Submodule.subtype_apply]

/-- Degenerate case: states of degree `0` have fermion number `0`.
Catalogue: qt-def-fermion-number-operator. -/
theorem fermionNumber_of_mem_zero (𝒱 : ℤ → Submodule R V) [Decomposition 𝒱] {x : V}
    (hx : x ∈ 𝒱 0) : fermionNumber 𝒱 x = 0 := by
  rw [fermionNumber_of_mem 𝒱 hx, Int.cast_zero, zero_smul]

variable (𝒱 : ZMod 2 → Submodule R V) [Decomposition 𝒱]

/-- `(-1)^F` acts as `(-1)^i` on states of degree `i`.
Catalogue: qt-not-fermion-number-operator. -/
lemma fermionParity_of_mem {i : ZMod 2} {x : V} (hx : x ∈ 𝒱 i) :
    fermionParity 𝒱 x = (-1 : R) ^ i.val • x := by
  have h : decomposeLinearEquiv 𝒱 x = lof R (ZMod 2) (fun i => 𝒱 i) i ⟨x, hx⟩ := by
    rw [decomposeLinearEquiv_apply, decompose_of_mem 𝒱 hx]; rfl
  simp only [fermionParity, LinearMap.comp_apply, LinearEquiv.coe_coe, h, toModule_lof,
    LinearMap.smul_apply, Submodule.subtype_apply]

/-- `(-1)^F` is the identity on even states.
Catalogue: qt-not-fermion-number-operator. -/
theorem fermionParity_of_mem_zero {x : V} (hx : x ∈ 𝒱 0) : fermionParity 𝒱 x = x := by
  rw [fermionParity_of_mem 𝒱 hx, ZMod.val_zero, pow_zero, one_smul]

/-- `(-1)^F` is `-1` on odd states.
Catalogue: qt-not-fermion-number-operator. -/
theorem fermionParity_of_mem_one {x : V} (hx : x ∈ 𝒱 1) : fermionParity 𝒱 x = -x := by
  have h1 : (1 : ZMod 2).val = 1 := rfl
  rw [fermionParity_of_mem 𝒱 hx, h1, pow_one, neg_one_smul]

/-- `(-1)^F` is an involution.
Catalogue: qt-not-fermion-number-operator. -/
theorem fermionParity_mul_self : fermionParity 𝒱 * fermionParity 𝒱 = 1 := by
  ext x
  induction x using Decomposition.inductionOn 𝒱 with
  | zero => simp
  | homogeneous m =>
    rw [Module.End.mul_apply, fermionParity_of_mem 𝒱 m.2, map_smul, fermionParity_of_mem 𝒱 m.2,
      smul_smul, ← mul_pow, neg_one_mul, neg_neg, one_pow, one_smul, Module.End.one_apply]
  | add x y hx hy => simp only [map_add, hx, hy]

variable [Module.Free R V] [Module.Finite R V]

/-- The Witten index of a purely even space is its dimension.
Catalogue: qt-def-witten-index. -/
theorem wittenIndex_of_even (h : ∀ x, x ∈ 𝒱 0) : wittenIndex 𝒱 = Module.finrank R V := by
  have hP : fermionParity 𝒱 = LinearMap.id :=
    LinearMap.ext fun x => fermionParity_of_mem_zero 𝒱 (h x)
  rw [wittenIndex, hP, LinearMap.trace_id]

/-- The Witten index of a purely odd space is minus its dimension (not its dimension).
Catalogue: qt-def-witten-index. -/
theorem wittenIndex_of_odd (h : ∀ x, x ∈ 𝒱 1) : wittenIndex 𝒱 = -(Module.finrank R V : R) := by
  have hP : fermionParity 𝒱 = -LinearMap.id :=
    LinearMap.ext fun x => by rw [fermionParity_of_mem_one 𝒱 (h x)]; rfl
  rw [wittenIndex, hP, map_neg, LinearMap.trace_id]

end Fermion

/-- An element of `ZMod 2` is `0` or `1`. -/
lemma zmod_two_cases : ∀ i : ZMod 2, i = 0 ∨ i = 1 := by decide

/-- Agreement with `DirectSum.superParity` (`x ↦ x₀ - x₁`, the parity automorphism of
`Canon.CategoryTheory.Monoidal.Symmetric.Super`) over a field: the two involutions are equal.
Catalogue: qt-not-fermion-number-operator. -/
theorem superParity_eq_fermionParity {k V : Type*} [Field k] [AddCommGroup V] [Module k V]
    (𝒱 : ZMod 2 → Submodule k V) [Decomposition 𝒱] : superParity 𝒱 = fermionParity 𝒱 := by
  refine LinearMap.ext fun x => ?_
  induction x using Decomposition.inductionOn 𝒱 with
  | zero => simp only [map_zero]
  | @homogeneous i m =>
    rw [superParity_apply, fermionParity_of_mem 𝒱 m.2]
    rcases zmod_two_cases i with rfl | rfl
    · rw [decompose_of_mem_same 𝒱 m.2, decompose_of_mem_ne 𝒱 m.2 zero_ne_one, sub_zero,
        ZMod.val_zero, pow_zero, one_smul]
    · have h1 : (1 : ZMod 2).val = 1 := rfl
      rw [decompose_of_mem_ne 𝒱 m.2 one_ne_zero, decompose_of_mem_same 𝒱 m.2, zero_sub, h1,
        pow_one, neg_one_smul]
  | add x y hx hy => rw [map_add, map_add, hx, hy]

/-- Agreement with `LinearMap.parityInvolution` (`π₀ - π₁`, the grading involution of
`Canon.RingTheory.Frobenius.Basic`) over any commutative ring: the two involutions are equal.
Catalogue: qt-not-fermion-number-operator. -/
theorem parityInvolution_eq_fermionParity {K V : Type*} [CommRing K] [AddCommGroup V]
    [Module K V] (𝒱 : ZMod 2 → Submodule K V) [Decomposition 𝒱] :
    LinearMap.parityInvolution 𝒱 = fermionParity 𝒱 := by
  refine LinearMap.ext fun x => ?_
  induction x using Decomposition.inductionOn 𝒱 with
  | zero => simp only [map_zero]
  | @homogeneous i m =>
    rw [fermionParity_of_mem 𝒱 m.2]
    simp only [LinearMap.parityInvolution, LinearMap.sub_apply, LinearMap.comp_apply,
      LinearEquiv.coe_coe, decomposeLinearEquiv_apply, ← DirectSum.apply_eq_component,
      Submodule.subtype_apply]
    rcases zmod_two_cases i with rfl | rfl
    · rw [decompose_of_mem_same 𝒱 m.2, decompose_of_mem_ne 𝒱 m.2 zero_ne_one, sub_zero,
        ZMod.val_zero, pow_zero, one_smul]
    · have h1 : (1 : ZMod 2).val = 1 := rfl
      rw [decompose_of_mem_ne 𝒱 m.2 one_ne_zero, decompose_of_mem_same 𝒱 m.2, zero_sub, h1,
        pow_one, neg_one_smul]
  | add x y hx hy => rw [map_add, map_add, hx, hy]

/-- Agreement with `LinearMap.superTrace` (`Canon.RingTheory.Frobenius.Basic`): the Witten index
is the supertrace of the identity.
Catalogue: qt-def-witten-index. -/
theorem wittenIndex_eq_superTrace_id {K V : Type*} [CommRing K] [AddCommGroup V] [Module K V]
    (𝒱 : ZMod 2 → Submodule K V) [Decomposition 𝒱] :
    wittenIndex 𝒱 = LinearMap.superTrace 𝒱 LinearMap.id := by
  rw [LinearMap.superTrace, LinearMap.comp_apply, LinearMap.mulLeft_apply,
    ← Module.End.one_eq_id, mul_one, parityInvolution_eq_fermionParity, wittenIndex]

variable {L : Type w} {M : Type v} [AddCommGroup M] [Module ℂ M] {H : L → L → Type v}
  [∀ a b, AddCommGroup (H a b)] [∀ a b, Module ℂ (H a b)]

set_option hygiene false in
/-- The inclusion of the sector `H_ab` in `H_o`. -/
local notation "ι[" a ", " b "]" => lof ℂ (L × L) (fun p => H p.1 p.2) (a, b)

/-- `Φ_ab(ψ₁, ψ₂)` on the sectors `ℂ` with `B` multiplication is multiplication by `ψ₁ψ₂`: both
arguments enter, `Φ(2, 3) 1 = 6`.
Catalogue: qt-def-the-endomorphism-ab-1-2-of-a-boundary-sector. -/
theorem cardyEndomorphism_mul :
    cardyEndomorphism (H := fun _ _ : Unit => ℂ) (fun _ _ _ => LinearMap.mul ℂ ℂ) () () 2 3 1 =
      6 := by
  simp [cardyEndomorphism]; norm_num

section Data

variable (𝒢 : ∀ a b, ZMod 2 → Submodule ℂ (H a b)) (𝒱 : ZMod 2 → Submodule ℂ M)
  [∀ a b, Decomposition (𝒢 a b)] [Decomposition 𝒱] {C : M →ₗ[ℂ] M →ₗ[ℂ] M} {one : M}

/-- `Φ_ab(|0_a⟩, |0_b⟩)` is the identity of `H_ab`.
Catalogue: qt-def-the-endomorphism-ab-1-2-of-a-boundary-sector. -/
theorem cardyEndomorphism_vacuum (D : BoundaryData 𝒢 𝒱 C one) (a b : L) :
    cardyEndomorphism D.B a b (D.vacuum a) (D.vacuum b) = LinearMap.id := by
  ext ψ
  simp [cardyEndomorphism, D.vacuum_mul, D.mul_vacuum]

/-- The bulk unit acts on every sector as the identity through `e(a)`.
Catalogue: qt-def-abstract-boundary-data-of-an-open-closed-topological-field-t. -/
theorem boundaryData_e_one_mul (D : BoundaryData 𝒢 𝒱 C one) (a b : L) (ψ : H a b) :
    D.B a a b (D.e a one) ψ = ψ := by
  rw [D.e_one, D.vacuum_mul]

/-- A label whose vacuum is `0` carries no open strings: every `H_ab` is zero.
Catalogue: qt-def-abstract-boundary-data-of-an-open-closed-topological-field-t. -/
theorem boundaryData_eq_zero_of_vacuum_eq_zero (D : BoundaryData 𝒢 𝒱 C one) (a b : L)
    (h : D.vacuum a = 0) (ψ : H a b) : ψ = 0 := by
  rw [← D.vacuum_mul a b ψ, h, map_zero, LinearMap.zero_apply]

/-- Non-instance: the boundary metric of a nonzero sector is never zero.
Catalogue: qt-def-abstract-boundary-data-of-an-open-closed-topological-field-t. -/
theorem boundaryData_ρ_ne_zero (D : BoundaryData 𝒢 𝒱 C one) (a b : L) [Nontrivial (H a b)] :
    D.ρ a b ≠ 0 :=
  (D.ρ_nondegenerate a b).1.ne_zero

/-- (2.3) with an even argument: `ρ(ab)(ψ₁, ψ₂) = ρ(ba)(ψ₂, ψ₁)` for `ψ₁` even and any `ψ₂`; the
sign `(-1)^{|ψ₁||ψ₂|}` is a product of degrees, not `(-1)^{|ψ₁|+|ψ₂|}`.
Catalogue: qt-def-abstract-boundary-data-of-an-open-closed-topological-field-t. -/
theorem boundaryData_ρ_comm_of_mem_zero (D : BoundaryData 𝒢 𝒱 C one) (a b : L) {ψ₁ : H a b}
    (hψ₁ : ψ₁ ∈ 𝒢 a b 0) (ψ₂ : H b a) : D.ρ a b ψ₁ ψ₂ = D.ρ b a ψ₂ ψ₁ := by
  induction ψ₂ using Decomposition.inductionOn (𝒢 b a) with
  | zero => simp only [map_zero, LinearMap.zero_apply]
  | @homogeneous j ψ =>
    rw [D.ρ_comm a b 0 j ψ₁ ψ hψ₁ ψ.2, ZMod.val_zero, zero_mul, pow_zero, one_mul]
  | add x y hx hy => simp only [map_add, LinearMap.add_apply, hx, hy]

/-- Degenerate case: with no labels there is boundary data over any bulk data.
Catalogue: qt-def-abstract-boundary-data-of-an-open-closed-topological-field-t. -/
theorem nonempty_boundaryData_of_isEmpty [IsEmpty L] : Nonempty (BoundaryData 𝒢 𝒱 C one) :=
  ⟨{ B := fun a => isEmptyElim a, ρ := fun a => isEmptyElim a, e := fun a => isEmptyElim a,
     vacuum := fun a => isEmptyElim a, ρDeg := fun a => isEmptyElim a,
     B_mem := fun a => isEmptyElim a, B_assoc := fun a => isEmptyElim a,
     vacuum_mul := fun a => isEmptyElim a, mul_vacuum := fun a => isEmptyElim a,
     ρ_nondegenerate := fun a => isEmptyElim a, ρ_eq_zero := fun a => isEmptyElim a,
     ρ_comm := fun a => isEmptyElim a, ρ_cyclic := fun a => isEmptyElim a,
     e_mem := fun a => isEmptyElim a, e_one := fun a => isEmptyElim a,
     e_mul := fun a => isEmptyElim a, e_comm := fun a => isEmptyElim a }⟩

/-- (3.3) on arbitrary states, through the decompositions `φ = φ₀ + φ₁` of the bulk and of `H_ab`:
`B(ψ, e(b)φ) = B(e(a)φ₀, ψ) + B(e(a)φ₁, (-1)^F ψ)`. So `e(a)φ₀` commutes with every `ψ`, and
`e(a)φ₁` commutes with even and anticommutes with odd `ψ`.
Catalogue: qt-def-abstract-boundary-data-of-an-open-closed-topological-field-t. -/
theorem boundaryData_e_comm_decompose (D : BoundaryData 𝒢 𝒱 C one) (a b : L) (φ : M)
    (ψ : H a b) :
    D.B a b b ψ (D.e b φ) = D.B a a b (D.e a (decompose 𝒱 φ 0)) ψ +
      D.B a a b (D.e a (decompose 𝒱 φ 1)) (fermionParity (𝒢 a b) ψ) := by
  induction φ using Decomposition.inductionOn 𝒱 with
  | zero => simp only [map_zero, decompose_zero, DirectSum.zero_apply, ZeroMemClass.coe_zero,
      LinearMap.zero_apply, add_zero]
  | @homogeneous i φ =>
    induction ψ using Decomposition.inductionOn (𝒢 a b) with
    | zero => simp only [map_zero, LinearMap.zero_apply, add_zero]
    | @homogeneous j ψ =>
      rw [D.e_comm a b i j φ ψ φ.2 ψ.2, fermionParity_of_mem (𝒢 a b) ψ.2, map_smul]
      rcases zmod_two_cases i with rfl | rfl
      · simp only [decompose_of_mem_same 𝒱 φ.2, decompose_of_mem_ne 𝒱 φ.2 zero_ne_one, map_zero,
          LinearMap.zero_apply, smul_zero, add_zero, ZMod.val_zero, zero_mul, pow_zero, one_smul]
      · have h1 : (1 : ZMod 2).val = 1 := rfl
        simp only [decompose_of_mem_ne 𝒱 φ.2 one_ne_zero, decompose_of_mem_same 𝒱 φ.2, map_zero,
          LinearMap.zero_apply, zero_add, h1, one_mul]
    | add ψ ψ' h h' => simp only [map_add, LinearMap.add_apply, h, h']; abel
  | add φ φ' h h' =>
    simp only [map_add, LinearMap.add_apply, h, h', decompose_add, DirectSum.add_apply,
      Submodule.coe_add]
    abel

/-- Non-instance: the degenerate grading `⊥` of a nonzero space is not a decomposition,
so it cannot be given to `BoundaryData` / `AlgebraicData` (it would make every graded law vacuous).
Catalogue: qt-def-abstract-boundary-data-of-an-open-closed-topological-field-t. -/
theorem isEmpty_decomposition_bot {V : Type*} [AddCommGroup V] [Module ℂ V] [Nontrivial V] :
    IsEmpty (Decomposition fun _ : ZMod 2 => (⊥ : Submodule ℂ V)) := by
  refine ⟨fun _ => ?_⟩
  obtain ⟨x, hx⟩ := exists_ne (0 : V)
  have hall : ∀ y : V, y = 0 := fun y => by
    induction y using Decomposition.inductionOn fun _ : ZMod 2 => (⊥ : Submodule ℂ V) with
    | zero => rfl
    | homogeneous m => exact (Submodule.mem_bot ℂ).1 m.2
    | add y z hy hz => rw [hy, hz, add_zero]
  exact hx (hall x)

/-- `tr_{H_ab}((-1)^F Φ_ab(|0_a⟩, |0_b⟩))` is the Witten index of `H_ab` (right side of (77)).
Catalogue: qt-def-the-endomorphism-ab-1-2-of-a-boundary-sector. -/
theorem trace_cardyEndomorphism_vacuum (D : BoundaryData 𝒢 𝒱 C one) (a b : L) :
    LinearMap.trace ℂ (H a b)
      (fermionParity (𝒢 a b) ∘ₗ cardyEndomorphism D.B a b (D.vacuum a) (D.vacuum b)) =
      wittenIndex (𝒢 a b) := by
  rw [cardyEndomorphism_vacuum, LinearMap.comp_id, wittenIndex]

/-- The standard topological Cardy relation (77): `η(|a⟩_B, |b⟩_B)` is the Witten index of `H_ab`.
Catalogue: qt-def-open-closed-topological-quantum-field-theory-2. -/
theorem algebraicData_cardy_vacuum {η : M →ₗ[ℂ] M →ₗ[ℂ] ℂ} (T : AlgebraicData 𝒢 𝒱 C one η)
    (a b : L) : η (T.f a (T.vacuum a)) (T.f b (T.vacuum b)) = wittenIndex (𝒢 a b) :=
  (T.cardy a b (T.vacuum a) (T.vacuum b)).symm.trans
    (trace_cardyEndomorphism_vacuum 𝒢 𝒱 T.toBoundaryData a b)

/-- (1) through the decomposition of the bulk space: if `H` has no odd states, the bulk product
`C` is commutative.
Catalogue: qt-def-open-closed-topological-quantum-field-theory-2. -/
theorem algebraicData_C_comm_of_odd_eq_bot {η : M →ₗ[ℂ] M →ₗ[ℂ] ℂ}
    (T : AlgebraicData 𝒢 𝒱 C one η) (h : 𝒱 1 = ⊥) (φ₁ φ₂ : M) : C φ₁ φ₂ = C φ₂ φ₁ := by
  have hev : ∀ φ : M, φ ∈ 𝒱 0 := by
    intro φ
    induction φ using Decomposition.inductionOn 𝒱 with
    | zero => exact zero_mem _
    | @homogeneous i m =>
      rcases zmod_two_cases i with rfl | rfl
      · exact m.2
      · have hm : (m : M) = 0 := (Submodule.mem_bot ℂ).1 (h.le m.2)
        exact hm ▸ zero_mem _
    | add x y hx hy => exact add_mem hx hy
  rw [T.C_comm 0 0 φ₁ φ₂ (hev φ₁) (hev φ₂), ZMod.val_zero, zero_mul, pow_zero, one_smul]

/-- The boundary state `f(a)ψ` pairs with the bulk unit as `ψ` with the boundary vacuum:
`η(|0⟩, f(a)ψ) = ρ(a)(|0_a⟩, ψ)`.
Catalogue: qt-def-open-closed-topological-quantum-field-theory-2. -/
theorem algebraicData_η_one_f {η : M →ₗ[ℂ] M →ₗ[ℂ] ℂ} (T : AlgebraicData 𝒢 𝒱 C one η) (a : L)
    (ψ : H a a) : η one (T.f a ψ) = T.ρ a a (T.vacuum a) ψ := by
  rw [T.f_adjoint, T.e_one]

/-- (1) `η` identifies the finite-dimensional bulk `H` with its dual: every linear functional
`ℓ : H → ℂ` is `η(φ, -)` for some bulk state `φ`.
Catalogue: qt-def-open-closed-topological-quantum-field-theory-2. -/
theorem algebraicData_exists_η_eq {η : M →ₗ[ℂ] M →ₗ[ℂ] ℂ} (T : AlgebraicData 𝒢 𝒱 C one η)
    (ℓ : M →ₗ[ℂ] ℂ) : ∃ φ : M, η φ = ℓ := by
  have := T.finiteDimensionalBulk
  exact ⟨(LinearMap.BilinForm.toDual η T.η_nondegenerate).symm ℓ,
    (LinearMap.BilinForm.toDual η T.η_nondegenerate).apply_symm_apply ℓ⟩

variable [DecidableEq L]

/-- `B` on composable pure states. -/
lemma product_same (B : ∀ c b a, H c b →ₗ[ℂ] H b a →ₗ[ℂ] H c a) (a b c : L) (x : H a b)
    (y : H b c) : totalBoundaryProduct B (ι[a, b] x) (ι[b, c] y) = ι[a, c] (B a b c x y) := by
  simp only [totalBoundaryProduct, toModule_lof, LinearMap.flip_apply]
  rw [dif_pos trivial]
  rfl

/-- `B` on non-composable pure states. -/
lemma product_ne (B : ∀ c b a, H c b →ₗ[ℂ] H b a →ₗ[ℂ] H c a) (a b b' c : L) (hb : b ≠ b')
    (x : H a b) (y : H b' c) : totalBoundaryProduct B (ι[a, b] x) (ι[b', c] y) = 0 := by
  simp only [totalBoundaryProduct, toModule_lof, LinearMap.flip_apply]
  rw [dif_neg hb]
  rfl

/-- `Φ(ψ₁, ψ₂)` restricts to `Φ_ab(ψ₁, ψ₂)` on `H_ab` for diagonal pure states (75).
Catalogue: qt-def-cardy-constraint-2. -/
theorem totalCardyEndomorphism_lof (B : ∀ c b a, H c b →ₗ[ℂ] H b a →ₗ[ℂ] H c a) (a b : L)
    (ψ₁ : H a a) (ψ₂ : H b b) (ψ : H a b) :
    totalCardyEndomorphism B (ι[a, a] ψ₁) (ι[b, b] ψ₂) (ι[a, b] ψ) =
      ι[a, b] (cardyEndomorphism B a b ψ₁ ψ₂ ψ) := by
  rw [totalCardyEndomorphism, LinearMap.comp_apply, LinearMap.flip_apply, product_same,
    product_same]
  rfl

/-- `Φ(ψ₁^aa, ψ₂^bb)` kills every sector `H_cd` with `c ≠ a`.
Catalogue: qt-def-cardy-constraint-2. -/
theorem totalCardyEndomorphism_lof_of_ne (B : ∀ c b a, H c b →ₗ[ℂ] H b a →ₗ[ℂ] H c a)
    (a b c d : L) (h : a ≠ c) (ψ₁ : H a a) (ψ₂ : H b b) (ψ : H c d) :
    totalCardyEndomorphism B (ι[a, a] ψ₁) (ι[b, b] ψ₂) (ι[c, d] ψ) = 0 := by
  rw [totalCardyEndomorphism, LinearMap.comp_apply, product_ne B a a c d h, map_zero]

/-- The total `(-1)^F` is `-1` on odd states of every sector.
Catalogue: qt-def-cardy-constraint-2. -/
theorem totalFermionParity_lof_of_mem_one (a b : L) {ψ : H a b} (hψ : ψ ∈ 𝒢 a b 1) :
    totalFermionParity 𝒢 (ι[a, b] ψ) = -ι[a, b] ψ := by
  simp only [totalFermionParity, toModule_lof, LinearMap.comp_apply]
  rw [fermionParity_of_mem_one (𝒢 a b) hψ, map_neg]

/-- Degenerate case: with no labels the total Cardy constraint holds for any data.
Catalogue: qt-def-cardy-constraint-2. -/
theorem satisfiesTotalCardyConstraint_of_isEmpty [IsEmpty L]
    (B : ∀ c b a, H c b →ₗ[ℂ] H b a →ₗ[ℂ] H c a) (η : M →ₗ[ℂ] M →ₗ[ℂ] ℂ)
    (f : ∀ a, H a a →ₗ[ℂ] M) : SatisfiesTotalCardyConstraint 𝒢 B η f := by
  have hs : ∀ x y : TotalBoundarySpace H, x = y :=
    fun x y => DirectSum.ext_component ℂ fun p => (IsEmpty.false p.1).elim
  intro ψ₁ ψ₂
  have h₁ : ψ₁ = 0 := Subtype.ext (hs _ _)
  have hX : totalFermionParity 𝒢 ∘ₗ totalCardyEndomorphism B ψ₁ ψ₂ = 0 :=
    LinearMap.ext fun _ => hs _ _
  rw [hX, h₁, map_zero, map_zero, LinearMap.zero_apply, map_zero]

end Data

section Unit

variable {H : Unit → Unit → Type v} [∀ a b, AddCommGroup (H a b)] [∀ a b, Module ℂ (H a b)]
  (𝒢 : ∀ a b, ZMod 2 → Submodule ℂ (H a b)) [∀ a b, Decomposition (𝒢 a b)]

set_option hygiene false in
/-- The inclusion of the one sector in `H_o`. -/
local notation "ι₀" => lof ℂ (Unit × Unit) (fun p => H p.1 p.2) ((), ())

/-- With one label, `H_o ≃ H_**`. -/
def unitEquiv : TotalBoundarySpace H ≃ₗ[ℂ] H () () where
  __ := component ℂ (Unit × Unit) (fun p => H p.1 p.2) ((), ())
  invFun := lof ℂ (Unit × Unit) (fun p => H p.1 p.2) ((), ())
  left_inv y := DirectSum.ext_component ℂ fun p => by
    obtain rfl : p = ((), ()) := Subsingleton.elim _ _
    exact component.lof_self ..
  right_inv x := component.lof_self ..

/-- With one label every state is diagonal. -/
lemma mem_diagonalSubspace_unit (y : TotalBoundarySpace H) : y ∈ diagonalSubspace H :=
  Submodule.mem_iInf _ |>.2 fun _ => Submodule.mem_iInf _ |>.2 fun hp => absurd rfl hp

/-- Agreement with the sector form (64): with one label, the total Cardy constraint (74) is the
Cardy constraint of the one sector, with `(-1)^F` its grading involution.
Catalogue: qt-def-cardy-constraint-2. -/
theorem satisfiesTotalCardyConstraint_unit_iff (B : ∀ c b a, H c b →ₗ[ℂ] H b a →ₗ[ℂ] H c a)
    (η : M →ₗ[ℂ] M →ₗ[ℂ] ℂ) (f : ∀ a, H a a →ₗ[ℂ] M) :
    SatisfiesTotalCardyConstraint 𝒢 B η f ↔
      SatisfiesCardyConstraint B (fun a b => fermionParity (𝒢 a b)) η f := by
  have key : ∀ x y : H () (), LinearMap.trace ℂ _ (totalFermionParity 𝒢 ∘ₗ
      totalCardyEndomorphism B (ι₀ x) (ι₀ y)) =
      LinearMap.trace ℂ _ (fermionParity (𝒢 () ()) ∘ₗ cardyEndomorphism B () () x y) := by
    intro x y
    rw [← LinearMap.trace_conj' _ (unitEquiv (H := H))]
    congr 1
    refine LinearMap.ext fun z => ?_
    rw [LinearEquiv.conj_apply, LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.comp_apply]
    change component ℂ _ _ ((), ()) (totalFermionParity 𝒢
      (totalCardyEndomorphism B (ι₀ x) (ι₀ y) (ι₀ z))) = _
    rw [totalCardyEndomorphism_lof]
    simp only [totalFermionParity, toModule_lof, LinearMap.comp_apply, component.lof_self]
  have hψ : ∀ ψ : diagonalSubspace H,
      ψ = ⟨ι₀ (unitEquiv ψ), mem_diagonalSubspace_unit _⟩ := fun ψ =>
    Subtype.ext ((unitEquiv (H := H)).symm_apply_apply ψ).symm
  have hf : ∀ x : H () (), totalBoundaryBulkMap f ⟨ι₀ x, mem_diagonalSubspace_unit _⟩ =
      f () x := fun x => by
    rw [totalBoundaryBulkMap, LinearMap.domRestrict_apply]
    simp only [totalDiagonalMap, toModule_lof]
    rw [dif_pos trivial]
  constructor
  · intro h a b ψ₁ ψ₂
    have := h ⟨ι₀ ψ₁, mem_diagonalSubspace_unit _⟩ ⟨ι₀ ψ₂, mem_diagonalSubspace_unit _⟩
    rw [hf, hf, key] at this
    exact this.symm
  · intro h ψ₁ ψ₂
    rw [hψ ψ₁, hψ ψ₂, hf, hf]
    simp only
    rw [key]
    exact (h () () _ _).symm

end Unit

section Examples

/-- `ℂ^{1|1} = ℂ × ℂ`, with even line `ℂ × 0` and odd line `0 × ℂ`. -/
def superLine : ZMod 2 → Submodule ℂ (ℂ × ℂ) := fun i =>
  if i = 0 then LinearMap.ker (LinearMap.snd ℂ ℂ ℂ) else LinearMap.ker (LinearMap.fst ℂ ℂ ℂ)

/-- Even states of `ℂ^{1|1}`. -/
@[simp] lemma mem_superLine_zero {x : ℂ × ℂ} : x ∈ superLine 0 ↔ x.2 = 0 := by
  simp [superLine]

/-- Odd states of `ℂ^{1|1}`. -/
@[simp] lemma mem_superLine_one {x : ℂ × ℂ} : x ∈ superLine 1 ↔ x.1 = 0 := by
  simp [superLine]

/-- A homogeneous state of `ℂ^{1|1}`. -/
lemma superLine_cases {i : ZMod 2} {x : ℂ × ℂ} (hx : x ∈ superLine i) :
    (i = 0 ∧ x.2 = 0) ∨ (i = 1 ∧ x.1 = 0) := by
  rcases zmod_two_cases i with rfl | rfl
  exacts [Or.inl ⟨rfl, mem_superLine_zero.1 hx⟩, Or.inr ⟨rfl, mem_superLine_one.1 hx⟩]

/-- `superLine` is a decomposition. -/
lemma superLine_isInternal : IsInternal superLine := by
  have hu : (Set.univ : Set (ZMod 2)) = {0, 1} := by
    ext i; rcases zmod_two_cases i with rfl | rfl <;> simp
  refine (isInternal_submodule_iff_isCompl superLine zero_ne_one hu).2 ?_
  simpa [superLine, LinearMap.ker_snd, LinearMap.ker_fst] using LinearMap.isCompl_range_inl_inr

noncomputable instance : Decomposition superLine := superLine_isInternal.chooseDecomposition

/-- The Witten index of `ℂ^{1|1}` is its superdimension `1 - 1 = 0`, not its dimension `2`.
Catalogue: qt-def-witten-index. -/
theorem wittenIndex_superLine : wittenIndex superLine = 0 := by
  have hP : fermionParity superLine = LinearMap.prodMap LinearMap.id (-LinearMap.id) := by
    refine LinearMap.prod_ext (LinearMap.ext_ring ?_) (LinearMap.ext_ring ?_)
    · rw [LinearMap.comp_apply, LinearMap.inl_apply,
        fermionParity_of_mem_zero superLine (x := (1, 0)) (by simp)]
      simp
    · rw [LinearMap.comp_apply, LinearMap.inr_apply,
        fermionParity_of_mem_one superLine (x := (0, 1)) (by simp)]
      simp
  rw [wittenIndex, hP, LinearMap.trace_prodMap', map_neg, LinearMap.trace_id]
  simp

/-- `ℂ` purely even. -/
def evenLine : ZMod 2 → Submodule ℂ ℂ := fun i => if i = 0 then ⊤ else ⊥

/-- A homogeneous element of the even line is even or zero. -/
lemma evenLine_cases {i : ZMod 2} {x : ℂ} (hx : x ∈ evenLine i) : i = 0 ∨ x = 0 := by
  rcases zmod_two_cases i with rfl | rfl
  · exact Or.inl rfl
  · right; simpa [evenLine] using hx

/-- `evenLine` is a decomposition. -/
lemma evenLine_isInternal : IsInternal evenLine := by
  have hu : (Set.univ : Set (ZMod 2)) = {0, 1} := by
    ext i; rcases zmod_two_cases i with rfl | rfl <;> simp
  exact (isInternal_submodule_iff_isCompl evenLine zero_ne_one hu).2
    (by simpa [evenLine] using isCompl_top_bot)

noncomputable instance : Decomposition evenLine := evenLine_isInternal.chooseDecomposition

/-- The Grassmann algebra `Λ[θ]` on `ℂ × ℂ`, `(a + bθ)(c + dθ) = ac + (ad + bc)θ`. -/
def grassmannMul : (ℂ × ℂ) →ₗ[ℂ] (ℂ × ℂ) →ₗ[ℂ] (ℂ × ℂ) :=
  LinearMap.mk₂ ℂ (fun x y => (x.1 * y.1, x.1 * y.2 + x.2 * y.1))
    (fun _ _ _ => by ext <;> simp only [Prod.fst_add, Prod.snd_add] <;> ring)
    (fun _ _ _ => by ext <;> simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul] <;> ring)
    (fun _ _ _ => by ext <;> simp only [Prod.fst_add, Prod.snd_add] <;> ring)
    (fun _ _ _ => by ext <;> simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul] <;> ring)

/-- Unfolding `grassmannMul`. -/
@[simp] lemma grassmannMul_apply (x y : ℂ × ℂ) :
    grassmannMul x y = (x.1 * y.1, x.1 * y.2 + x.2 * y.1) := rfl

/-- The odd Berezin pairing `ρ(a + bθ, c + dθ) = ad + bc` (the `θ`-coefficient of the
product). -/
def berezinPairing : (ℂ × ℂ) →ₗ[ℂ] (ℂ × ℂ) →ₗ[ℂ] ℂ :=
  LinearMap.mk₂ ℂ (fun x y => x.1 * y.2 + x.2 * y.1)
    (fun _ _ _ => by simp only [Prod.fst_add, Prod.snd_add]; ring)
    (fun _ _ _ => by simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring)
    (fun _ _ _ => by simp only [Prod.fst_add, Prod.snd_add]; ring)
    (fun _ _ _ => by simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring)

/-- Unfolding `berezinPairing`. -/
@[simp] lemma berezinPairing_apply (x y : ℂ × ℂ) :
    berezinPairing x y = x.1 * y.2 + x.2 * y.1 := rfl

/-- `1 + 1 = 0` in `ZMod 2`. -/
lemma zmod_two_one_add_one : (1 + 1 : ZMod 2) = 0 := rfl

/-- `(1 : ZMod 2).val = 1`. -/
lemma zmod_two_val_one : (1 : ZMod 2).val = 1 := rfl

section Grassmann

variable {i j k : ZMod 2} {x y z : ℂ × ℂ}

/-- The product of `Λ[θ]` has degree zero. -/
lemma grassmannMul_mem (hx : x ∈ superLine i) (hy : y ∈ superLine j) :
    grassmannMul x y ∈ superLine (i + j) := by
  rcases superLine_cases hx with ⟨rfl, hx0⟩ | ⟨rfl, hx0⟩ <;>
    rcases superLine_cases hy with ⟨rfl, hy0⟩ | ⟨rfl, hy0⟩ <;>
    simp [zmod_two_one_add_one, hx0, hy0]

/-- The Berezin pairing is odd. -/
lemma berezinPairing_eq_zero (hx : x ∈ superLine i) (hy : y ∈ superLine j) (hij : i + j ≠ 1) :
    berezinPairing x y = 0 := by
  rcases superLine_cases hx with ⟨rfl, hx0⟩ | ⟨rfl, hx0⟩ <;>
    rcases superLine_cases hy with ⟨rfl, hy0⟩ | ⟨rfl, hy0⟩ <;>
    simp_all [zmod_two_one_add_one]

/-- The Berezin pairing is graded-commutative. -/
lemma berezinPairing_comm (hx : x ∈ superLine i) (hy : y ∈ superLine j) :
    berezinPairing x y = (-1) ^ (i.val * j.val) * berezinPairing y x := by
  rcases superLine_cases hx with ⟨rfl, hx0⟩ | ⟨rfl, hx0⟩ <;>
    rcases superLine_cases hy with ⟨rfl, hy0⟩ | ⟨rfl, hy0⟩ <;>
    simp [zmod_two_val_one, hx0, hy0, mul_comm]

/-- The Berezin pairing is graded-cyclic. -/
lemma berezinPairing_cyclic (hx : x ∈ superLine i) (hy : y ∈ superLine j)
    (hz : z ∈ superLine k) : berezinPairing x (grassmannMul y z) =
      (-1) ^ (i.val * (j + k).val) * berezinPairing y (grassmannMul z x) := by
  rcases superLine_cases hx with ⟨rfl, hx0⟩ | ⟨rfl, hx0⟩ <;>
    rcases superLine_cases hy with ⟨rfl, hy0⟩ | ⟨rfl, hy0⟩ <;>
    rcases superLine_cases hz with ⟨rfl, hz0⟩ | ⟨rfl, hz0⟩ <;>
    simp [zmod_two_val_one, zmod_two_one_add_one, hx0, hy0, hz0] <;> ring

end Grassmann

/-- Boundary data with one label over the bulk `ℂ` (purely even), with sector
`H_** = ℂ^{1|1} = Λ[θ]`, the product of `Λ[θ]`, the odd Berezin metric and `e(φ) = φ`. -/
def grassmannBoundaryData : BoundaryData (L := Unit) (H := fun _ _ => ℂ × ℂ)
    (fun _ _ => superLine) evenLine (LinearMap.mul ℂ ℂ) 1 where
  B _ _ _ := grassmannMul
  ρ _ _ := berezinPairing
  e _ := LinearMap.inl ℂ ℂ ℂ
  vacuum _ := (1, 0)
  ρDeg _ _ := 1
  B_mem _ _ _ _ _ _ _ hx hy := grassmannMul_mem hx hy
  B_assoc := by intro _ _ _ _ x y z; ext <;> simp <;> ring
  vacuum_mul := by intro _ _ x; ext <;> simp
  mul_vacuum := by intro _ _ x; ext <;> simp
  ρ_nondegenerate _ _ :=
    ⟨fun x hx => Prod.ext (by simpa using hx (0, 1)) (by simpa using hx (1, 0)),
      fun y hy => Prod.ext (by simpa using hy (0, 1)) (by simpa using hy (1, 0))⟩
  ρ_eq_zero _ _ _ _ _ _ hx hy hij := berezinPairing_eq_zero hx hy hij
  ρ_comm _ _ _ _ _ _ hx hy := berezinPairing_comm hx hy
  ρ_cyclic _ _ _ _ _ _ _ _ _ hx hy hz := berezinPairing_cyclic hx hy hz
  e_mem := by
    intro _ i φ hφ
    rcases evenLine_cases hφ with rfl | rfl
    · simp
    · show LinearMap.inl ℂ ℂ ℂ 0 ∈ superLine i
      rw [map_zero]
      exact zero_mem _
  e_one _ := rfl
  e_mul := by intro _ x y; ext <;> simp
  e_comm := by
    intro _ _ i j φ x hφ _
    rcases evenLine_cases hφ with rfl | rfl <;> ext <;> simp [mul_comm]

/-- Boundary data with one label and an odd sector: over the bulk `ℂ`, the sector
`H_** = ℂ^{1|1} = Λ[θ]` with the odd Berezin metric is boundary data; its odd state `θ ≠ 0`
squares to `0`, as graded commutativity forces.
Catalogue: qt-def-abstract-boundary-data-of-an-open-closed-topological-field-t. -/
theorem exists_boundaryData_odd_sector :
    ∃ D : BoundaryData (L := Unit) (H := fun _ _ => ℂ × ℂ) (fun _ _ => superLine) evenLine
      (LinearMap.mul ℂ ℂ) 1,
      D.ρDeg () () = 1 ∧ ∃ θ ∈ superLine 1, θ ≠ 0 ∧ D.B () () () θ θ = 0 :=
  ⟨grassmannBoundaryData, rfl, (0, 1), by simp, by simp,
    by simp [grassmannBoundaryData]⟩

/-- Boundary data with one label over the bulk `ℂ`, the sector `ℂ` (purely even), product
and metric multiplication, `e = id`. -/
def unitBoundaryData : BoundaryData (L := Unit) (H := fun _ _ => ℂ) (fun _ _ => evenLine)
    evenLine (LinearMap.mul ℂ ℂ) 1 where
  B _ _ _ := LinearMap.mul ℂ ℂ
  ρ _ _ := LinearMap.mul ℂ ℂ
  e _ := LinearMap.id
  vacuum _ := 1
  ρDeg _ _ := 0
  B_mem := by
    intro _ _ _ i j x y hx hy
    rcases evenLine_cases hx with rfl | rfl <;> rcases evenLine_cases hy with rfl | rfl <;>
      simp [evenLine]
  B_assoc := by intro _ _ _ _ x y z; simp [mul_assoc]
  vacuum_mul := by intro _ _ x; simp
  mul_vacuum := by intro _ _ x; simp
  ρ_nondegenerate _ _ :=
    ⟨fun x hx => by simpa using hx 1, fun y hy => by simpa using hy 1⟩
  ρ_eq_zero := by
    intro _ _ i j x y hx hy hij
    rcases evenLine_cases hx with rfl | rfl <;> rcases evenLine_cases hy with rfl | rfl <;>
      simp_all
  ρ_comm := by
    intro _ _ i j x y hx hy
    rcases evenLine_cases hx with rfl | rfl <;> rcases evenLine_cases hy with rfl | rfl <;>
      simp [mul_comm]
  ρ_cyclic := by
    intro _ _ _ i j k x y z hx hy hz
    rcases evenLine_cases hx with rfl | rfl <;> rcases evenLine_cases hy with rfl | rfl <;>
      rcases evenLine_cases hz with rfl | rfl <;> simp
    ring
  e_mem := by intro _ i φ hφ; exact hφ
  e_one _ := rfl
  e_mul := by intro _ x y; simp
  e_comm := by
    intro _ _ i j φ x hφ hx
    rcases evenLine_cases hφ with rfl | rfl <;> rcases evenLine_cases hx with rfl | rfl <;>
      simp [mul_comm]

/-- Algebraic data with one label over `unitBoundaryData`, the bulk metric multiplication,
`f = id`. -/
def unitAlgebraicData : AlgebraicData (L := Unit) (H := fun _ _ => ℂ) (fun _ _ => evenLine)
    evenLine (LinearMap.mul ℂ ℂ) 1 (LinearMap.mul ℂ ℂ) where
  toBoundaryData := unitBoundaryData
  ηDeg := 0
  C_mem := by
    intro i j x y hx hy
    rcases evenLine_cases hx with rfl | rfl <;> rcases evenLine_cases hy with rfl | rfl <;>
      simp [evenLine]
  C_assoc := by intro x y z; simp [mul_assoc]
  one_mul := by intro x; simp
  mul_one := by intro x; simp
  C_comm := by
    intro i j x y hx hy
    rcases evenLine_cases hx with rfl | rfl <;> rcases evenLine_cases hy with rfl | rfl <;>
      simp [mul_comm]
  η_nondegenerate := ⟨fun x hx => by simpa using hx 1, fun y hy => by simpa using hy 1⟩
  η_eq_zero := by
    intro i j x y hx hy hij
    rcases evenLine_cases hx with rfl | rfl <;> rcases evenLine_cases hy with rfl | rfl <;>
      simp_all
  η_comm := by
    intro i j x y hx hy
    rcases evenLine_cases hx with rfl | rfl <;> rcases evenLine_cases hy with rfl | rfl <;>
      simp [mul_comm]
  η_invariant := by intro x y z; simp [mul_assoc]
  finiteDimensionalBulk := inferInstance
  finiteDimensional _ _ := inferInstance
  f _ := LinearMap.id
  f_adjoint := by intro _ φ ψ; simp [unitBoundaryData]
  cardy := by
    intro _ _ ψ₁ ψ₂
    have hP : fermionParity evenLine = LinearMap.id :=
      LinearMap.ext fun x => fermionParity_of_mem_zero evenLine (by simp [evenLine])
    have hΦ : (LinearMap.mul ℂ ℂ).flip ψ₂ ∘ₗ LinearMap.mul ℂ ℂ ψ₁ = (ψ₁ * ψ₂) • LinearMap.id :=
      LinearMap.ext fun x => by simp; ring
    simp only [unitBoundaryData, hP, LinearMap.id_comp, hΦ, map_smul, LinearMap.trace_id,
      Module.finrank_self]
    simp

/-- Algebraic data with one label exist: the bulk and the one sector `ℂ`; the boundary state of
the label has `η(|*⟩_B, |*⟩_B) = 1`, the Witten index of `ℂ`.
Catalogue: qt-def-open-closed-topological-quantum-field-theory-2. -/
theorem exists_algebraicData_unit :
    ∃ T : AlgebraicData (L := Unit) (H := fun _ _ => ℂ) (fun _ _ => evenLine) evenLine
      (LinearMap.mul ℂ ℂ) 1 (LinearMap.mul ℂ ℂ),
      LinearMap.mul ℂ ℂ (T.f () (T.vacuum ())) (T.f () (T.vacuum ())) = 1 :=
  ⟨unitAlgebraicData, by simp [unitAlgebraicData, unitBoundaryData]⟩

/-- Non-instance: the `2 × 2` matrices with matrix multiplication and no odd part carry no
algebraic data, whatever the boundary data and bulk metric, since their product is not
commutative (through `algebraicData_C_comm_of_odd_eq_bot`).
Catalogue: qt-def-open-closed-topological-quantum-field-theory-2. -/
theorem isEmpty_algebraicData_matrix {L : Type} {H : L → L → Type} [∀ a b, AddCommGroup (H a b)]
    [∀ a b, Module ℂ (H a b)] (𝒢 : ∀ a b, ZMod 2 → Submodule ℂ (H a b))
    [∀ a b, Decomposition (𝒢 a b)] (𝒱 : ZMod 2 → Submodule ℂ (Matrix (Fin 2) (Fin 2) ℂ))
    [Decomposition 𝒱] (h : 𝒱 1 = ⊥) (η : Matrix (Fin 2) (Fin 2) ℂ →ₗ[ℂ] _ →ₗ[ℂ] ℂ) :
    IsEmpty (AlgebraicData 𝒢 𝒱 (LinearMap.mul ℂ _) 1 η) := by
  refine ⟨fun T => ?_⟩
  have := congrFun (congrFun (algebraicData_C_comm_of_odd_eq_bot 𝒢 𝒱 T h
    (Matrix.single 0 1 1) (Matrix.single 1 0 1)) 0) 0
  simp [Matrix.mul_apply, Matrix.single] at this

end Examples

section StructureConstants

variable {N P : Type*} [AddCommGroup N] [Module ℂ N] [AddCommGroup P] [Module ℂ P] {ι : Type*}

/-- Lowering the first index of a bilinear form on a basis expansion. -/
lemma repr_sum_left (b : Module.Basis ι ℂ N) (g : N →ₗ[ℂ] P →ₗ[ℂ] ℂ) (x : N) (y : P) :
    (b.repr x).sum (fun l c => c * g (b l) y) = g x y := by
  conv_rhs => rw [← b.linearCombination_repr x, Finsupp.linearCombination_apply]
  rw [map_finsuppSum, LinearMap.finsupp_sum_apply]
  refine Finsupp.sum_congr fun l _ => ?_
  rw [map_smul, LinearMap.smul_apply, smul_eq_mul]

/-- Lowering the second index of a bilinear form on a basis expansion. -/
lemma repr_sum_right (b : Module.Basis ι ℂ N) (g : P →ₗ[ℂ] N →ₗ[ℂ] ℂ) (y : P) (x : N) :
    (b.repr x).sum (fun l c => g y (b l) * c) = g y x := by
  conv_rhs => rw [← b.linearCombination_repr x, Finsupp.linearCombination_apply]
  rw [map_finsuppSum]
  refine Finsupp.sum_congr fun l _ => ?_
  rw [map_smul, smul_eq_mul, mul_comm]

variable {κ : L → L → Type*}

/-- (84): `C_ijk = η(C(φ_i, φ_j), φ_k)`.
Catalogue: qt-con-structure-constants-of-the-bulk-and-boundary-algebras-in-a-h. -/
theorem bulkLoweredStructureConst_eq (C : M →ₗ[ℂ] M →ₗ[ℂ] M) (η : M →ₗ[ℂ] M →ₗ[ℂ] ℂ)
    (φ : Module.Basis ι ℂ M) (i j k : ι) :
    bulkLoweredStructureConst C η φ i j k = η (C (φ i) (φ j)) (φ k) :=
  repr_sum_left φ η _ _

/-- (85): `B_αβγ(abc) = ρ(ac)(B(ψ^ab_α, ψ^bc_β), ψ^ca_γ)`.
Catalogue: qt-con-structure-constants-of-the-bulk-and-boundary-algebras-in-a-h. -/
theorem boundaryLoweredStructureConst_eq (B : ∀ c b a, H c b →ₗ[ℂ] H b a →ₗ[ℂ] H c a)
    (ρ : ∀ a b, H a b →ₗ[ℂ] H b a →ₗ[ℂ] ℂ) (ψ : ∀ a b, Module.Basis (κ a b) ℂ (H a b))
    (a b c : L) (α : κ a b) (β : κ b c) (γ : κ c a) :
    boundaryLoweredStructureConst B ρ ψ a b c α β γ =
      ρ a c (B a b c (ψ a b α) (ψ b c β)) (ψ c a γ) :=
  repr_sum_left (ψ a c) (ρ a c) _ _

/-- (86): `e_iα(a) = ρ(a)(e(a)φ_i, ψ^a_α)`.
Catalogue: qt-con-structure-constants-of-the-bulk-and-boundary-algebras-in-a-h. -/
theorem bulkBoundaryLoweredCoeff_eq (e : ∀ a, M →ₗ[ℂ] H a a)
    (ρ : ∀ a b, H a b →ₗ[ℂ] H b a →ₗ[ℂ] ℂ) (φ : Module.Basis ι ℂ M)
    (ψ : ∀ a b, Module.Basis (κ a b) ℂ (H a b)) (a : L) (i : ι) (α : κ a a) :
    bulkBoundaryLoweredCoeff e ρ φ ψ a i α = ρ a a (e a (φ i)) (ψ a a α) :=
  repr_sum_left (ψ a a) (ρ a a) _ _

/-- (69): if `f(a)` is adjoint to `e(a)` (63), then `f_iα(a) = e_iα(a)`.
Catalogue: qt-con-structure-constants-of-the-bulk-and-boundary-algebras-in-a-h. -/
theorem boundaryBulkLoweredCoeff_eq (e : ∀ a, M →ₗ[ℂ] H a a) (f : ∀ a, H a a →ₗ[ℂ] M)
    (η : M →ₗ[ℂ] M →ₗ[ℂ] ℂ) (ρ : ∀ a b, H a b →ₗ[ℂ] H b a →ₗ[ℂ] ℂ) (φ : Module.Basis ι ℂ M)
    (ψ : ∀ a b, Module.Basis (κ a b) ℂ (H a b)) (a : L)
    (h : ∀ (x : M) (y : H a a), η x (f a y) = ρ a a (e a x) y) (i : ι) (α : κ a a) :
    boundaryBulkLoweredCoeff η f φ ψ a i α = bulkBoundaryLoweredCoeff e ρ φ ψ a i α := by
  rw [bulkBoundaryLoweredCoeff_eq, ← h, boundaryBulkLoweredCoeff]
  exact repr_sum_right φ η _ _

end StructureConstants

section TwoBranes

/-- Two D-brane labels `a`, `b` (the label set `Λ` of §4.8 (2), with two elements). -/
inductive Brane : Type
  | a
  | b
  deriving DecidableEq

/-- The two labels are distinct, so the label set is not a point. -/
theorem Brane.a_ne_b : Brane.a ≠ Brane.b := by decide

/-- The two-point bulk `ℂ × ℂ` purely even. -/
def evenPlane : ZMod 2 → Submodule ℂ (ℂ × ℂ) := fun i => if i = 0 then ⊤ else ⊥

/-- A homogeneous element of the even plane is even or zero. -/
lemma evenPlane_cases {i : ZMod 2} {x : ℂ × ℂ} (hx : x ∈ evenPlane i) : i = 0 ∨ x = 0 := by
  rcases zmod_two_cases i with rfl | rfl
  · exact Or.inl rfl
  · right; simpa [evenPlane] using hx

/-- Every element of `ℂ × ℂ` is even for `evenPlane`. -/
lemma mem_evenPlane_zero (x : ℂ × ℂ) : x ∈ evenPlane 0 := by simp [evenPlane]

/-- `evenPlane` is a decomposition. -/
lemma evenPlane_isInternal : IsInternal evenPlane := by
  have hu : (Set.univ : Set (ZMod 2)) = {0, 1} := by
    ext i; rcases zmod_two_cases i with rfl | rfl <;> simp
  exact (isInternal_submodule_iff_isCompl evenPlane zero_ne_one hu).2
    (by simpa [evenPlane] using isCompl_top_bot)

noncomputable instance : Decomposition evenPlane := evenPlane_isInternal.chooseDecomposition

/-- The sum form `η((x₁, x₂), (y₁, y₂)) = x₁y₁ + x₂y₂` on the two-point bulk `ℂ × ℂ`, the
Frobenius form of the semisimple algebra `ℂ × ℂ` with both traces `1`. -/
def sumForm : (ℂ × ℂ) →ₗ[ℂ] (ℂ × ℂ) →ₗ[ℂ] ℂ :=
  LinearMap.mk₂ ℂ (fun x y => x.1 * y.1 + x.2 * y.2)
    (fun _ _ _ => by simp only [Prod.fst_add, Prod.snd_add]; ring)
    (fun _ _ _ => by simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring)
    (fun _ _ _ => by simp only [Prod.fst_add, Prod.snd_add]; ring)
    (fun _ _ _ => by simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring)

/-- Unfolding `sumForm`. -/
@[simp] lemma sumForm_apply (x y : ℂ × ℂ) : sumForm x y = x.1 * y.1 + x.2 * y.2 := rfl

/-- Boundary data with the two D-branes `a`, `b` over the two-point bulk `ℂ × ℂ` (purely even,
componentwise product, unit `(1, 1)`): every sector `H_ab = ℂ` (purely even), so the open string
algebra `H_o = ⊕ H_ab` is `End(ℂ²) = M₂(ℂ)` distributed over the two labels (the Vec example,
Chan–Paton rank one on each brane), with composition as the product `B`, the trace pairing
`ρ(ab)(ψ₁, ψ₂) = ψ₁ψ₂` and the bulk-boundary maps `e(a) = e(b) = pr₁`: both branes sit over the
first point of `Spec(ℂ × ℂ)`, the second point carries no brane.
Catalogue: qt-def-abstract-boundary-data-of-an-open-closed-topological-field-t. -/
def twoBraneBoundaryData : BoundaryData (L := Brane) (H := fun _ _ => ℂ) (fun _ _ => evenLine)
    evenPlane (LinearMap.mul ℂ (ℂ × ℂ)) 1 where
  B _ _ _ := LinearMap.mul ℂ ℂ
  ρ _ _ := LinearMap.mul ℂ ℂ
  e _ := LinearMap.fst ℂ ℂ ℂ
  vacuum _ := 1
  ρDeg _ _ := 0
  B_mem := by
    intro _ _ _ i j x y hx hy
    rcases evenLine_cases hx with rfl | rfl <;> rcases evenLine_cases hy with rfl | rfl <;>
      simp [evenLine]
  B_assoc := by intro _ _ _ _ x y z; simp [mul_assoc]
  vacuum_mul := by intro _ _ x; simp
  mul_vacuum := by intro _ _ x; simp
  ρ_nondegenerate _ _ :=
    ⟨fun x hx => by simpa using hx 1, fun y hy => by simpa using hy 1⟩
  ρ_eq_zero := by
    intro _ _ i j x y hx hy hij
    rcases evenLine_cases hx with rfl | rfl <;> rcases evenLine_cases hy with rfl | rfl <;>
      simp_all
  ρ_comm := by
    intro _ _ i j x y hx hy
    rcases evenLine_cases hx with rfl | rfl <;> rcases evenLine_cases hy with rfl | rfl <;>
      simp [mul_comm]
  ρ_cyclic := by
    intro _ _ _ i j k x y z hx hy hz
    rcases evenLine_cases hx with rfl | rfl <;> rcases evenLine_cases hy with rfl | rfl <;>
      rcases evenLine_cases hz with rfl | rfl <;> simp
    ring
  e_mem := by
    intro _ i φ hφ
    rcases evenPlane_cases hφ with rfl | rfl
    · simp [evenLine]
    · simp only [map_zero]; exact zero_mem _
  e_one _ := by simp
  e_mul := by intro _ x y; simp
  e_comm := by
    intro _ _ i j φ x hφ hx
    rcases evenPlane_cases hφ with rfl | rfl <;> rcases evenLine_cases hx with rfl | rfl <;>
      simp [mul_comm]

/-- The product of the two-brane data is not trivial: `B(abb)(2, 3) = 6` on the
off-diagonal sector `H_ab`, with the diagonal sector `H_bb` acting.
Catalogue: qt-def-abstract-boundary-data-of-an-open-closed-topological-field-t. -/
theorem twoBraneBoundaryData_B_two_three :
    twoBraneBoundaryData.B .a .b .b 2 3 = 6 := by
  norm_num [twoBraneBoundaryData]

/-- `e(a)` kills the second point of the bulk: `e(a)(0, 1) = 0`, so the bulk-boundary
map of the two-brane data is not injective (the second point of `Spec(ℂ × ℂ)` carries no brane).
Catalogue: qt-def-abstract-boundary-data-of-an-open-closed-topological-field-t. -/
theorem twoBraneBoundaryData_e_second_point : twoBraneBoundaryData.e .a (0, 1) = 0 := by
  simp [twoBraneBoundaryData]

/-- Algebraic data of an open-closed TFT with the two D-branes `a`, `b` over the two-point bulk
`(ℂ × ℂ, componentwise product, sum form η)`: `twoBraneBoundaryData` with the boundary-bulk maps
`f(a) = f(b) = inl`, adjoint to `e = pr₁` for the sum form, and the Cardy constraint (64) on every
pair of sectors: `tr_{H_ab}((-1)^F Φ_ab(ψ₁, ψ₂)) = ψ₁ψ₂ = η(f(a)ψ₁, f(b)ψ₂)`. The bulk has rank
two and the open string algebra `⊕ H_ab = M₂(ℂ)` rank four.
Catalogue: qt-def-open-closed-topological-quantum-field-theory-2. -/
def twoBraneAlgebraicData : AlgebraicData (L := Brane) (H := fun _ _ => ℂ) (fun _ _ => evenLine)
    evenPlane (LinearMap.mul ℂ (ℂ × ℂ)) 1 sumForm where
  toBoundaryData := twoBraneBoundaryData
  ηDeg := 0
  C_mem := by
    intro i j x y hx hy
    rcases evenPlane_cases hx with rfl | rfl <;> rcases evenPlane_cases hy with rfl | rfl <;>
      simp [evenPlane]
  C_assoc := by intro x y z; simp [mul_assoc]
  one_mul := by intro x; simp
  mul_one := by intro x; simp
  C_comm := by
    intro i j x y hx hy
    rcases evenPlane_cases hx with rfl | rfl <;> rcases evenPlane_cases hy with rfl | rfl <;>
      simp [mul_comm]
  η_nondegenerate :=
    ⟨fun x hx => Prod.ext (by simpa using hx (1, 0)) (by simpa using hx (0, 1)),
      fun y hy => Prod.ext (by simpa using hy (1, 0)) (by simpa using hy (0, 1))⟩
  η_eq_zero := by
    intro i j x y hx hy hij
    rcases evenPlane_cases hx with rfl | rfl <;> rcases evenPlane_cases hy with rfl | rfl <;>
      simp_all
  η_comm := by
    intro i j x y hx hy
    rcases evenPlane_cases hx with rfl | rfl <;> rcases evenPlane_cases hy with rfl | rfl <;>
      simp [mul_comm]
  η_invariant := by
    intro x y z
    simp only [sumForm_apply, LinearMap.mul_apply', Prod.fst_mul, Prod.snd_mul]
    ring
  finiteDimensionalBulk := inferInstance
  finiteDimensional _ _ := inferInstance
  f _ := LinearMap.inl ℂ ℂ ℂ
  f_adjoint := by intro _ φ ψ; simp [twoBraneBoundaryData]
  cardy := by
    intro _ _ ψ₁ ψ₂
    have hP : fermionParity evenLine = LinearMap.id :=
      LinearMap.ext fun x => fermionParity_of_mem_zero evenLine (by simp [evenLine])
    have hΦ : (LinearMap.mul ℂ ℂ).flip ψ₂ ∘ₗ LinearMap.mul ℂ ℂ ψ₁ = (ψ₁ * ψ₂) • LinearMap.id :=
      LinearMap.ext fun x => by simp; ring
    simp only [twoBraneBoundaryData, hP, LinearMap.id_comp, hΦ, map_smul, LinearMap.trace_id,
      Module.finrank_self]
    simp

/-- The Witten index of the purely even line `ℂ` is `1`.
Catalogue: qt-def-witten-index. -/
theorem wittenIndex_evenLine : wittenIndex evenLine = 1 := by
  rw [wittenIndex_of_even evenLine fun x => by simp [evenLine], Module.finrank_self, Nat.cast_one]

/-- Lazaroiu's topological Cardy relation (77) in the two-brane theory:
`η(|a⟩_B, |b⟩_B) = tr_{H_ab}(-1)^F = 1`, the Witten index of the sector `H_ab = ℂ`, with the two
boundary states `|a⟩_B = |b⟩_B = (1, 0)` the idempotent of the first point.
Catalogue: qt-def-open-closed-topological-quantum-field-theory-2. -/
theorem twoBraneAlgebraicData_cardy_vacuum :
    sumForm (twoBraneAlgebraicData.f .a (twoBraneAlgebraicData.vacuum .a))
      (twoBraneAlgebraicData.f .b (twoBraneAlgebraicData.vacuum .b)) = 1 := by
  rw [algebraicData_cardy_vacuum (fun _ _ => evenLine) evenPlane twoBraneAlgebraicData]
  exact wittenIndex_evenLine

/-- The boundary state of either brane is the idempotent `(1, 0)` of the first point, not
the bulk unit `(1, 1)`: `f` is not surjective.
Catalogue: qt-def-open-closed-topological-quantum-field-theory-2. -/
theorem twoBraneAlgebraicData_boundaryState :
    twoBraneAlgebraicData.f .a (twoBraneAlgebraicData.vacuum .a) = (1, 0) := by
  simp [twoBraneAlgebraicData, twoBraneBoundaryData]

/-- The inclusion of the sector `H_p = ℂ` of the two-brane data in `H_o = ℂ⁴`. -/
def braneSector (p : Brane × Brane) :
    ℂ →ₗ[ℂ] TotalBoundarySpace (fun _ _ : Brane => ℂ) :=
  lof ℂ (Brane × Brane) (fun _ => ℂ) p

/-- The open string algebra `H_o = M₂(ℂ)` of the two-brane data is not commutative:
`e_ab e_ba = e_aa ≠ e_bb = e_ba e_ab` for the units of the off-diagonal sectors (so the theory
is not a one-brane theory in disguise).
Catalogue: qt-def-abstract-boundary-data-of-an-open-closed-topological-field-t. -/
theorem twoBraneBoundaryData_totalBoundaryProduct_ne :
    totalBoundaryProduct twoBraneBoundaryData.B (braneSector (.a, .b) 1) (braneSector (.b, .a) 1)
      ≠ totalBoundaryProduct twoBraneBoundaryData.B (braneSector (.b, .a) 1)
        (braneSector (.a, .b) 1) := by
  intro h
  unfold braneSector at h
  rw [product_same, product_same] at h
  have := congrArg (component ℂ (Brane × Brane) (fun _ => ℂ) (.a, .a)) h
  rw [component.lof_self, component.of] at this
  simp [twoBraneBoundaryData] at this

/-- Boundary data with the two D-branes `a`, `b` over the bulk `ℂ` (purely even) and the odd
sectors `H_ab = ℂ^{1|1} = Λ[θ]` for every pair: the open string algebra is `Λ[θ] ⊗ M₂(ℂ)`, with
the Grassmann product, the odd Berezin metric (`deg ρ(ab) = 1`) and `e(a) = e(b) : φ ↦ φ · 1`.
Catalogue: qt-def-abstract-boundary-data-of-an-open-closed-topological-field-t. -/
def grassmannTwoBraneBoundaryData : BoundaryData (L := Brane) (H := fun _ _ => ℂ × ℂ)
    (fun _ _ => superLine) evenLine (LinearMap.mul ℂ ℂ) 1 where
  B _ _ _ := grassmannMul
  ρ _ _ := berezinPairing
  e _ := LinearMap.inl ℂ ℂ ℂ
  vacuum _ := (1, 0)
  ρDeg _ _ := 1
  B_mem _ _ _ _ _ _ _ hx hy := grassmannMul_mem hx hy
  B_assoc := by intro _ _ _ _ x y z; ext <;> simp <;> ring
  vacuum_mul := by intro _ _ x; ext <;> simp
  mul_vacuum := by intro _ _ x; ext <;> simp
  ρ_nondegenerate _ _ :=
    ⟨fun x hx => Prod.ext (by simpa using hx (0, 1)) (by simpa using hx (1, 0)),
      fun y hy => Prod.ext (by simpa using hy (0, 1)) (by simpa using hy (1, 0))⟩
  ρ_eq_zero _ _ _ _ _ _ hx hy hij := berezinPairing_eq_zero hx hy hij
  ρ_comm _ _ _ _ _ _ hx hy := berezinPairing_comm hx hy
  ρ_cyclic _ _ _ _ _ _ _ _ _ hx hy hz := berezinPairing_cyclic hx hy hz
  e_mem := by
    intro _ i φ hφ
    rcases evenLine_cases hφ with rfl | rfl
    · simp
    · show LinearMap.inl ℂ ℂ ℂ 0 ∈ superLine i
      rw [map_zero]
      exact zero_mem _
  e_one _ := rfl
  e_mul := by intro _ x y; ext <;> simp
  e_comm := by
    intro _ _ i j φ x hφ _
    rcases evenLine_cases hφ with rfl | rfl <;> ext <;> simp [mul_comm]

/-- The odd Grassmann two-brane data has an odd metric and an odd state `θ ∈ H_ab`,
`θ ≠ 0`, with `θ² = 0` in `H_aa` through `B(aba)`.
Catalogue: qt-def-abstract-boundary-data-of-an-open-closed-topological-field-t. -/
theorem grassmannTwoBraneBoundaryData_odd :
    grassmannTwoBraneBoundaryData.ρDeg .a .b = 1 ∧
      ∃ θ ∈ superLine 1, θ ≠ 0 ∧ grassmannTwoBraneBoundaryData.B .a .b .a θ θ = 0 :=
  ⟨rfl, (0, 1), by simp, by simp, by simp [grassmannTwoBraneBoundaryData]⟩

end TwoBranes

end OpenClosedCardySanity
