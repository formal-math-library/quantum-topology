import Canon.GroupTheory.Coxeter.WeylElement
import Canon.LinearAlgebra.RootSystem.Parabolic
import Mathlib.Algebra.Lie.OfAssociative
import Mathlib.LinearAlgebra.Matrix.Notation

noncomputable section

open Module TensorProduct

namespace RootPairing.Base

variable {ι R M N : Type*} [CommRing R] [AddCommGroup M] [Module R M] [AddCommGroup N]
  [Module R N] {P : RootPairing ι R M N} [CharZero R] (b : P.Base)

/-- `R(w)` and `R'(w)` together make up `R⁺`.
Catalogue: rt-def-inversion-set-weyl-coxeter-group-element. -/
theorem inversionSet_union_nonInversionSet (w : P.weylGroup) :
    b.inversionSet w ∪ b.nonInversionSet w = {i | b.IsPos i} := by
  ext i
  simp only [Set.mem_union, Set.mem_ofPred_eq, inversionSet, nonInversionSet]
  tauto

/-- `R(w)` and `R'(w)` are disjoint.
Catalogue: rt-def-inversion-set-weyl-coxeter-group-element. -/
theorem disjoint_inversionSet_nonInversionSet (w : P.weylGroup) :
    Disjoint (b.inversionSet w) (b.nonInversionSet w) :=
  Set.disjoint_left.2 fun _ h₁ h₂ ↦ h₁.2 h₂.2

/-- `R'(1) = R⁺`.
Catalogue: rt-def-inversion-set-weyl-coxeter-group-element. -/
theorem nonInversionSet_one : b.nonInversionSet 1 = {i | b.IsPos i} := by
  ext i
  simp [nonInversionSet]

/-- `β ∈ R'(w)` implies `w⁻¹β ∈ R'(w⁻¹)`.
Catalogue: rt-def-inversion-set-weyl-coxeter-group-element. -/
theorem weylGroupToPerm_mem_nonInversionSet_inv {w : P.weylGroup} {i : ι}
    (h : i ∈ b.nonInversionSet w) : P.weylGroupToPerm w⁻¹ i ∈ b.nonInversionSet w⁻¹ :=
  ⟨by simpa using h.2, by simpa using h.1⟩

/-- `R_π⁺` for `R_π = R` is `R⁺`.
Catalogue: rt-def-subgroup-w-positive-subset-r. -/
theorem positiveRootsIn_univ : b.positiveRootsIn Set.univ = {i | b.IsPos i} := by
  ext i
  simp [positiveRootsIn]

/-- `R_π⁺ ⊆ R_π`.
Catalogue: rt-def-subgroup-w-positive-subset-r. -/
theorem positiveRootsIn_subset (S : Set ι) : b.positiveRootsIn S ⊆ S := fun _ h ↦ h.1

/-- The negative `-β` of a positive root never lies in `R_π⁺`.
Catalogue: rt-def-subgroup-w-positive-subset-r. -/
theorem reflectionPerm_self_not_mem_positiveRootsIn (S : Set ι) {i : ι} (hi : b.IsPos i) :
    P.reflectionPerm i i ∉ b.positiveRootsIn S :=
  fun h ↦ (IsPos.neg_iff_not b i).1 h.2 hi

end RootPairing.Base

/-- `prod(x, y, 3) = x y x`.
Catalogue: rt-def-extended-weyl-group. -/
theorem Monoid.alternatingProduct_three {G : Type*} [Monoid G] (x y : G) :
    Monoid.alternatingProduct x y 3 = x * y * x := by
  simp [Monoid.alternatingProduct, mul_assoc]

/-- Monoid homomorphisms commute with `prod(x, y, n)`. -/
theorem Monoid.map_alternatingProduct {G H : Type*} [Monoid G] [Monoid H] (f : G →* H)
    (x y : G) (n : ℕ) :
    f (Monoid.alternatingProduct x y n) = Monoid.alternatingProduct (f x) (f y) n := by
  induction n generalizing x y with
  | zero => simp [Monoid.alternatingProduct]
  | succ n ih => simp [Monoid.alternatingProduct, ih]

/-- `prod(x, y, 2k) = (x y)^k`. -/
theorem Monoid.alternatingProduct_two_mul {G : Type*} [Monoid G] (x y : G) (k : ℕ) :
    Monoid.alternatingProduct x y (2 * k) = (x * y) ^ k := by
  induction k with
  | zero => simp [Monoid.alternatingProduct]
  | succ k ih =>
    rw [show 2 * (k + 1) = 2 * k + 1 + 1 by ring]
    simp only [Monoid.alternatingProduct, ih, pow_succ', mul_assoc]

/-- The braid relation `prod(x, y, m) = prod(y, x, m)` for involutions with
`(x y)^m = 1`. -/
theorem Monoid.alternatingProduct_comm_of_involutive {G : Type*} [Group G] (x y : G)
    (hx : x * x = 1) (hy : y * y = 1) (n : ℕ) (h : (x * y) ^ n = 1) :
    Monoid.alternatingProduct x y n = Monoid.alternatingProduct y x n := by
  have hyx : y * x = (x * y)⁻¹ := by
    rw [mul_inv_rev, inv_eq_of_mul_eq_one_right hx, inv_eq_of_mul_eq_one_right hy]
  obtain ⟨k, rfl | rfl⟩ := Nat.even_or_odd' n
  · rw [alternatingProduct_two_mul, alternatingProduct_two_mul, hyx, inv_pow]
    refine eq_inv_of_mul_eq_one_left ?_
    rwa [← pow_add, ← two_mul]
  · have h2 : (x * y) ^ (2 * k) = y * x := by
      rw [hyx]
      exact eq_inv_of_mul_eq_one_left (by rwa [← pow_succ])
    simp only [Monoid.alternatingProduct, alternatingProduct_two_mul]
    rw [hyx, inv_pow, mul_inv_eq_iff_eq_mul, mul_assoc, ← pow_add, ← two_mul, h2, ← mul_assoc,
      hy, one_mul]

namespace RootPairing.Base

variable {ι R M N : Type*} [CommRing R] [AddCommGroup M] [Module R M] [AddCommGroup N]
  [Module R N] {P : RootPairing ι R M N} [P.IsCrystallographic] (b : P.Base)

/-- `n_i ↦ s_i` extends to a homomorphism `V → W`: Tits' relations hold in the Weyl group.
Catalogue: rt-def-extended-weyl-group. -/
theorem exists_extendedWeylGroup_hom [CharZero R] :
    ∃ f : b.extendedWeylGroup →* P.weylGroup,
      ∀ i : b.support, f (PresentedGroup.of i) = weylGroup.ofIdx P i := by
  have hs (i : ι) : weylGroup.ofIdx P i * weylGroup.ofIdx P i = 1 :=
    Subtype.ext (mul_eq_one_iff_inv_eq.mpr (Equiv.reflection_inv P i))
  have hs2 (i : ι) : weylGroup.ofIdx P i ^ 2 = 1 := by rw [sq, hs]
  have h : ∀ r ∈ b.titsRelations,
      FreeGroup.lift (fun i : b.support ↦ weylGroup.ofIdx P i) r = 1 := by
    rintro r ⟨i, j, hr⟩
    simp only at hr
    rcases hr with rfl | rfl | rfl | rfl
    · simp [hs2]
    · simp [hs2]
    · rw [map_mul, map_inv, Monoid.map_alternatingProduct, Monoid.map_alternatingProduct,
        FreeGroup.lift_apply_of, FreeGroup.lift_apply_of,
        Monoid.alternatingProduct_comm_of_involutive _ _ (hs i) (hs j) _ (pow_orderOf_eq_one _),
        mul_inv_cancel]
    · simp [hs2]
  exact ⟨PresentedGroup.toGroup h, fun i ↦ PresentedGroup.toGroup.of h⟩

/-- In Tits' group `n_i⁴ = h_i² = 1`.
Catalogue: rt-def-extended-weyl-group. -/
theorem extendedWeylGroup_of_pow_four [CharZero R] (i : b.support) :
    (PresentedGroup.of i : b.extendedWeylGroup) ^ 4 = 1 := by
  have h := PresentedGroup.one_of_mem (rels := b.titsRelations)
    (x := (FreeGroup.of i ^ 2) ^ 2) ⟨i, i, by intro n m; exact Or.inr (Or.inl rfl)⟩
  rw [map_pow, map_pow, ← pow_mul] at h
  exact h

/-- In rank one (`Δ = {α_i}`) Tits' group is not the Weyl group: `h_i = n_i² ≠ 1`, shown by
`n_i ↦ 1 ∈ ℤ/4` (the relations hold there since `A_ii = 2` and `m_ii = 1`).
Catalogue: rt-def-extended-weyl-group. -/
theorem extendedWeylGroup_of_sq_ne_one [CharZero R] {i : ι} (hb : b.support = {i})
    (j : b.support) : (PresentedGroup.of j : b.extendedWeylGroup) ^ 2 ≠ 1 := by
  have hsub (k l : b.support) : k = l := by
    have hk : (k : ι) ∈ ({i} : Finset ι) := by rw [← hb]; exact k.2
    have hl : (l : ι) ∈ ({i} : Finset ι) := by rw [← hb]; exact l.2
    exact Subtype.ext ((Finset.mem_singleton.1 hk).trans (Finset.mem_singleton.1 hl).symm)
  have h : ∀ r ∈ b.titsRelations,
      FreeGroup.lift (fun _ : b.support ↦ Multiplicative.ofAdd (1 : ZMod 4)) r = 1 := by
    rintro r ⟨k, l, hr⟩
    simp only at hr
    obtain rfl := hsub k l
    rcases hr with rfl | rfl | rfl | rfl
    · simp
    · simp only [map_pow, FreeGroup.lift_apply_of]
      decide
    · simp
    · simp only [map_mul, map_inv, map_pow, map_zpow, FreeGroup.lift_apply_of,
        cartanMatrix_apply_same]
      decide
  intro hj
  have := congrArg (PresentedGroup.toGroup h) hj
  simp only [map_pow, PresentedGroup.toGroup.of, map_one] at this
  exact absurd this (by decide)

/-- For an empty base (`Δ = ∅`) Tits' group is trivial.
Catalogue: rt-def-extended-weyl-group. -/
theorem subsingleton_extendedWeylGroup [CharZero R] (hb : b.support = ∅) :
    Subsingleton b.extendedWeylGroup := by
  have : IsEmpty b.support := ⟨fun k ↦ by simpa [hb] using k.2⟩
  refine ⟨fun x y ↦ ?_⟩
  induction x using QuotientGroup.induction_on
  induction y using QuotientGroup.induction_on
  congr 1
  exact Subsingleton.elim _ _

end RootPairing.Base

namespace RootPairing

variable {ι M N : Type*} [AddCommGroup M] [AddCommGroup N] (P : RootPairing ι ℤ M N)
  (Γ : Type*) [AddCommGroup Γ]

/-- In `W_E`, `s_α (γ ⊗ λ) s_α⁻¹ = γ ⊗ (λ - ⟨α, λ⟩ α^∨)`.
Catalogue: rt-def-double-affine-weyl-group. -/
theorem doubleAffineWeylGroup_conj_ofIdx (i : ι) (γ : Γ) (n : N) :
    (SemidirectProduct.inr (weylGroup.ofIdx P i) *
        SemidirectProduct.inl (Multiplicative.ofAdd (γ ⊗ₜ n)) *
        SemidirectProduct.inr (weylGroup.ofIdx P i)⁻¹ : P.doubleAffineWeylGroup Γ) =
      SemidirectProduct.inl (Multiplicative.ofAdd (γ ⊗ₜ P.coreflection i n)) := by
  rw [← SemidirectProduct.inl_aut]
  congr 1
  show Multiplicative.ofAdd (LinearEquiv.lTensor Γ _ (γ ⊗ₜ n)) = _
  simp [weylGroup.ofIdx]

/-- For `π₁(E)` trivial, `W_E → W` is injective.
Catalogue: rt-def-double-affine-weyl-group. -/
theorem doubleAffineWeylGroup_rightHom_injective :
    Function.Injective (SemidirectProduct.rightHom : P.doubleAffineWeylGroup PUnit → _) := by
  have hs (t : PUnit ⊗[ℤ] N) : t = 0 :=
    TensorProduct.induction_on t rfl (fun γ n ↦ by rw [Subsingleton.elim γ 0, zero_tmul])
      fun _ _ h₁ h₂ ↦ by rw [h₁, h₂, add_zero]
  intro x y h
  exact SemidirectProduct.ext ((hs x.left.toAdd).trans (hs y.left.toAdd).symm) h

end RootPairing

namespace Matrix

/-- Type `A₂` has a connected Dynkin diagram: `1 — 2`.
Catalogue: rt-not-cartan-matrix-kac-moody-notation-nichols-algebras-cartan-typ. -/
theorem dynkinDiagram_A_two_adj : (CartanMatrix.A 2).dynkinDiagram.Adj 0 1 := by
  simp [dynkinDiagram, SimpleGraph.fromRel_adj, CartanMatrix.A]

/-- Type `A₁ × A₁` (diagonal Cartan matrix) has no edge.
Catalogue: rt-not-cartan-matrix-kac-moody-notation-nichols-algebras-cartan-typ. -/
theorem not_dynkinDiagram_diagonal_adj :
    ¬ (Matrix.diagonal fun _ : Fin 2 ↦ (2 : ℤ)).dynkinDiagram.Adj 0 1 := by
  simp [dynkinDiagram, SimpleGraph.fromRel_adj, Matrix.diagonal_apply]

/-- The generators `e_i` lie in `𝔫`.
Catalogue: rt-not-cartan-matrix-kac-moody-notation-nichols-algebras-cartan-typ. -/
theorem mem_kacMoodyPositivePart {I : Type*} [DecidableEq I] (R : Type*) [CommRing R]
    (A : Matrix I I ℤ) (i : I) :
    (LieSubmodule.Quotient.mk (FreeLieAlgebra.of R (CartanMatrix.Generators.E i)) :
      Matrix.ToLieAlgebra R A) ∈ kacMoodyPositivePart R A :=
  LieSubalgebra.subset_lieSpan ⟨i, rfl⟩

/-- For the empty Cartan matrix, `𝔫 = 0`.
Catalogue: rt-not-cartan-matrix-kac-moody-notation-nichols-algebras-cartan-typ. -/
theorem kacMoodyPositivePart_empty (R : Type*) [CommRing R] (A : Matrix (Fin 0) (Fin 0) ℤ) :
    kacMoodyPositivePart R A = ⊥ :=
  le_bot_iff.1 (LieSubalgebra.lieSpan_le.2 fun _ ⟨i, _⟩ ↦ i.elim0)

section sl2

attribute [local instance 100] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

open CartanMatrix in
/-- In `𝔤(A₁)` over `ℚ` (`A = (2)`), `f ∉ 𝔫`: the map `E ↦ e`, `F ↦ f`, `H ↦ h` to `𝔰𝔩₂ ⊆ 𝔤𝔩₂`
(`FreeLieAlgebra.lift`) kills the Serre relations and sends `𝔫` into `span {e}`.
Catalogue: rt-not-cartan-matrix-kac-moody-notation-nichols-algebras-cartan-typ. -/
theorem generatorF_notMem_kacMoodyPositivePart :
    (LieSubmodule.Quotient.mk (FreeLieAlgebra.of ℚ (Generators.F ())) :
      Matrix.ToLieAlgebra ℚ (fun _ _ : Unit ↦ (2 : ℤ))) ∉
      kacMoodyPositivePart ℚ (fun _ _ : Unit ↦ (2 : ℤ)) := by
  set A : Matrix Unit Unit ℤ := fun _ _ ↦ 2
  let e : Matrix (Fin 2) (Fin 2) ℚ := !![0, 1; 0, 0]
  let g : Generators Unit → Matrix (Fin 2) (Fin 2) ℚ
    | .H _ => !![1, 0; 0, -1]
    | .E _ => e
    | .F _ => !![0, 0; 1, 0]
  let ψ := FreeLieAlgebra.lift ℚ g
  have hψ (x : Generators Unit) : ψ (FreeLieAlgebra.of ℚ x) = g x :=
    FreeLieAlgebra.lift_of_apply _ _
  have hrel : Relations.toIdeal ℚ A ≤ ψ.ker := by
    refine LieSubmodule.lieSpan_le.2 ?_
    rintro _ (((((⟨⟨i, j⟩, rfl⟩ | ⟨⟨i, j⟩, rfl⟩) | ⟨⟨i, j⟩, rfl⟩) | ⟨⟨i, j⟩, rfl⟩) |
      ⟨⟨i, j⟩, rfl⟩) | ⟨⟨i, j⟩, rfl⟩) <;>
      simp [LieHom.mem_ker, Relations.HH, Relations.EF, Relations.HE, Relations.HF,
        Relations.adE, Relations.adF, hψ, g, e, A, Ring.lie_def] <;>
      ext i j <;> fin_cases i <;> fin_cases j <;> norm_num
  let T : LieSubalgebra ℚ (Matrix.ToLieAlgebra ℚ A) :=
    { carrier := {x | ∃ y, LieSubmodule.Quotient.mk y = x ∧ ψ y ∈ Submodule.span ℚ {e}}
      add_mem' := by
        rintro _ _ ⟨y₁, rfl, h₁⟩ ⟨y₂, rfl, h₂⟩
        exact ⟨y₁ + y₂, rfl, by rw [map_add]; exact add_mem h₁ h₂⟩
      zero_mem' := ⟨0, rfl, by rw [map_zero]; exact zero_mem _⟩
      smul_mem' := by
        rintro c _ ⟨y, rfl, h⟩
        exact ⟨c • y, rfl, by rw [map_smul]; exact Submodule.smul_mem _ c h⟩
      lie_mem' := by
        rintro _ _ ⟨y₁, rfl, h₁⟩ ⟨y₂, rfl, h₂⟩
        refine ⟨⁅y₁, y₂⁆, rfl, ?_⟩
        obtain ⟨c₁, hc₁⟩ := Submodule.mem_span_singleton.1 h₁
        obtain ⟨c₂, hc₂⟩ := Submodule.mem_span_singleton.1 h₂
        rw [LieHom.map_lie, ← hc₁, ← hc₂, smul_lie, lie_smul, lie_self, smul_zero, smul_zero]
        exact zero_mem _ }
  intro hF
  have hle : kacMoodyPositivePart ℚ A ≤ T := by
    refine LieSubalgebra.lieSpan_le.2 ?_
    rintro _ ⟨i, rfl⟩
    exact ⟨_, rfl, by rw [hψ]; exact Submodule.mem_span_singleton_self e⟩
  obtain ⟨y, hy, hyψ⟩ := hle hF
  have hmem : y - FreeLieAlgebra.of ℚ (Generators.F ()) ∈ Relations.toIdeal ℚ A := by
    rw [← LieSubmodule.Quotient.mk_eq_zero']
    exact (Submodule.Quotient.mk_sub _).trans (sub_eq_zero.2 hy)
  have h0 := hrel hmem
  rw [LieHom.mem_ker, map_sub, sub_eq_zero, hψ] at h0
  rw [h0] at hyψ
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.1 hyψ
  have := congrFun (congrFun hc 1) 0
  simp [e, g] at this

end sl2

variable {I : Type*} [DecidableEq I] (A : Matrix I I ℤ) {i j : I}

/-- Type `B₂`: `a_ij a_ji = 2` gives `m_ij = 4`.
Catalogue: rt-con-cartan-realization-crystallographic-coxeter-group. -/
theorem toCoxeterMatrix_of_mul_eq_two (h : i ≠ j) (hA : A i j * A j i = 2) :
    A.toCoxeterMatrix i j = 4 := by
  simp [toCoxeterMatrix, h, hA, -mul_eq_zero]

/-- Type `G₂`: `a_ij a_ji = 3` gives `m_ij = 6`.
Catalogue: rt-con-cartan-realization-crystallographic-coxeter-group. -/
theorem toCoxeterMatrix_of_mul_eq_three (h : i ≠ j) (hA : A i j * A j i = 3) :
    A.toCoxeterMatrix i j = 6 := by
  simp [toCoxeterMatrix, h, hA, -mul_eq_zero]

/-- Affine type `A₁⁽¹⁾`: `a_ij a_ji = 4` gives `m_ij = ∞` (Mathlib's `0`).
Catalogue: rt-con-cartan-realization-crystallographic-coxeter-group. -/
theorem toCoxeterMatrix_of_mul_eq_four (h : i ≠ j) (hA : A i j * A j i = 4) :
    A.toCoxeterMatrix i j = 0 := by
  simp [toCoxeterMatrix, h, hA, -mul_eq_zero]

end Matrix

namespace KacMoodyRootDatum

/-- The root datum of `SL₂`: `X = ℤ`, `α = 2`, `α^∨ = id`, `A = (2)`.
Catalogue: rt-con-cartan-realization-crystallographic-coxeter-group. -/
theorem nonempty_sl2 : Nonempty (KacMoodyRootDatum Unit ℤ) :=
  ⟨{ cartan := fun _ _ ↦ 2
     root := fun _ ↦ 2
     coroot := fun _ ↦ LinearMap.id
     coroot_root := fun _ _ ↦ rfl
     cartan_isGeneralizedCartan :=
       ⟨fun _ ↦ rfl, fun i j h ↦ absurd (Subsingleton.elim i j) h, fun _ _ ↦ Iff.rfl⟩ }⟩

/-- The Kac–Moody root datum of `SL₃` (type `A₂`), `G` semisimple simply connected: `I = {0, 1}`,
`X = X^*(T) = ℤ²` in the basis of fundamental weights, `A = (2 -1; -1 2)`, `α_j = Σ_i a_ij ϖ_i`
the `j`-th column of `A`, `α_i^∨` the `i`-th coordinate (`⟨ϖ_k, α_i^∨⟩ = δ_ik`).
Catalogue: rt-con-cartan-realization-crystallographic-coxeter-group. -/
def typeA2 : KacMoodyRootDatum (Fin 2) (Fin 2 → ℤ) where
  cartan := !![2, -1; -1, 2]
  root j := fun i ↦ !![2, -1; -1, 2] i j
  coroot i := LinearMap.proj i
  coroot_root i j := by fin_cases i <;> fin_cases j <;> rfl
  cartan_isGeneralizedCartan :=
    ⟨by decide, fun i j ↦ by fin_cases i <;> fin_cases j <;> decide,
      fun i j ↦ by fin_cases i <;> fin_cases j <;> decide⟩

/-- In type `A₂`, `a_12 a_21 = 1`, so `m_12 = 3`: the Weyl group is `S₃`.
Catalogue: rt-con-cartan-realization-crystallographic-coxeter-group. -/
theorem typeA2_toCoxeterMatrix : typeA2.cartan.toCoxeterMatrix 0 1 = 3 := by
  decide

/-- `𝔥_ℚ` for type `A₂`, built with its laws discharged, has Cartan matrix `(2 -1; -1 2)`.
Catalogue: rt-con-cartan-realization-crystallographic-coxeter-group. -/
theorem cartanMatrix_cartanRealization_typeA2 :
    (typeA2.cartanRealization ℚ).cartanMatrix = !![2, -1; -1, 2] := by
  ext s t
  fin_cases s <;> fin_cases t <;>
    simp [CoxeterMatrix.Realization.cartanMatrix, cartanRealization, typeA2]

/-- In `𝔥_ℚ` for type `A₂`, `α_1(1 ⊗ α_1^∨) = 2` and `α_1(1 ⊗ α_2^∨) = -1`.
Catalogue: rt-con-cartan-realization-crystallographic-coxeter-group. -/
theorem cartanRealization_typeA2_root :
    (typeA2.cartanRealization ℚ).root 0 ((1 : ℚ) ⊗ₜ LinearMap.proj 0) = 2 ∧
      (typeA2.cartanRealization ℚ).root 0 ((1 : ℚ) ⊗ₜ LinearMap.proj 1) = -1 := by
  simp [cartanRealization, typeA2]

variable {I X : Type*} [Finite I] [DecidableEq I] [AddCommGroup X] [Module.Free ℤ X]
  [Module.Finite ℤ X] (D : KacMoodyRootDatum I X) (k : Type*) [CommRing k]

/-- The Cartan matrix `(⟨α_s^∨, α_t⟩)` of `𝔥_k` is `A`.
Catalogue: rt-con-cartan-realization-crystallographic-coxeter-group. -/
theorem cartanMatrix_cartanRealization :
    (D.cartanRealization k).cartanMatrix = D.cartan.map (Int.cast : ℤ → k) := by
  ext s t
  simp [CoxeterMatrix.Realization.cartanMatrix, cartanRealization, D.coroot_root]

/-- `α_s ∈ V^*` is evaluation at the simple root: `α_s(1 ⊗ f) = f(α_s)`.
Catalogue: rt-con-cartan-realization-crystallographic-coxeter-group. -/
theorem cartanRealization_root_tmul (s : I) (f : Dual ℤ X) :
    (D.cartanRealization k).root s ((1 : k) ⊗ₜ f) = (f (D.root s) : k) := by
  simp [cartanRealization]

end KacMoodyRootDatum

namespace AlgebraicGeometry.Scheme

open CategoryTheory Limits

variable {X Y Z : Scheme} (π : X ⟶ Y) (U : X.Opens) (a : U.toScheme ⟶ U.toScheme)
  (ha : a ≫ U.ι ≫ π = U.ι ≫ π)

/-- The graph `(x, a x)` of the action on `g̃_reg` lies in `Γ_w`.
Catalogue: rt-con-closure-graph-w-w-w-acting-g-reg-restriction-w. -/
theorem lift_mem_graphClosure (x : U.toScheme) :
    pullback.lift U.ι (a ≫ U.ι) (by rw [Category.assoc, ha]) x ∈ graphClosure π U a ha :=
  subset_closure ⟨x, rfl⟩

/-- `Γ_w` is closed.
Catalogue: rt-con-closure-graph-w-w-w-acting-g-reg-restriction-w. -/
theorem isClosed_graphClosure : IsClosed (graphClosure π U a ha) := isClosed_closure

/-- With `g̃_reg` empty, `Γ_w` is empty.
Catalogue: rt-con-closure-graph-w-w-w-acting-g-reg-restriction-w. -/
theorem graphClosure_bot (a : (⊥ : X.Opens).toScheme ⟶ (⊥ : X.Opens).toScheme)
    (ha : a ≫ (⊥ : X.Opens).ι ≫ π = (⊥ : X.Opens).ι ≫ π) : graphClosure π ⊥ a ha = ∅ := by
  have : IsEmpty (⊥ : X.Opens).toScheme := ⟨fun ⟨_, h⟩ ↦ by simp at h⟩
  simp [graphClosure, Set.range_eq_empty]

/-- For `a = id`, `Γ_w` is the closure of the diagonal image of `U`.
Catalogue: rt-con-closure-graph-w-w-w-acting-g-reg-restriction-w. -/
theorem graphClosure_id : graphClosure π U (𝟙 _) (by rw [Category.id_comp]) =
    closure (Set.range fun x : U.toScheme ↦ pullback.diagonal π (U.ι x)) := by
  have h : pullback.lift U.ι (𝟙 _ ≫ U.ι) (by rw [Category.assoc, Category.id_comp]) =
      U.ι ≫ pullback.diagonal π := by
    apply pullback.hom_ext <;> simp only [Category.assoc, pullback.diagonal_fst,
      pullback.diagonal_snd, pullback.lift_fst, pullback.lift_snd, Category.comp_id,
      Category.id_comp]
  rw [graphClosure, h]
  rfl

/-- With `i` the identity of `X` (`Ñ = g̃`), `Γ'_w` is `Γ_w` with its reduced structure.
Catalogue: rt-con-closure-graph-w-w-w-acting-g-reg-restriction-w. -/
theorem graphClosureInter_id :
    graphClosureInter π U a ha (𝟙 X) =
      IdealSheafData.vanishingIdeal ⟨graphClosure π U a ha, isClosed_graphClosure π U a ha⟩ := by
  rw [graphClosureInter, Hom.ker_eq_bot_of_isIso, sup_bot_eq]

/-- For `Z = Ñ` empty, `Γ'_w` is the empty subscheme (ideal sheaf `⊤`).
Catalogue: rt-con-closure-graph-w-w-w-acting-g-reg-restriction-w. -/
theorem graphClosureInter_of_isEmpty (i : Z ⟶ X) [IsEmpty Z] :
    graphClosureInter π U a ha i = ⊤ := by
  have : IsEmpty (pullback (i ≫ π) (i ≫ π) : Scheme) :=
    ⟨fun x ↦ IsEmpty.false ((pullback.fst (i ≫ π) (i ≫ π)).base x)⟩
  rw [graphClosureInter, ker_eq_top_of_isEmpty, sup_top_eq]

end AlgebraicGeometry.Scheme
