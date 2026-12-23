import Canon.LinearAlgebra.RootSystem.GeneralizedCartan
import Canon.RepresentationTheory.Coxeter.Realization
import Mathlib.Algebra.Lie.SerreConstruction
import Mathlib.AlgebraicGeometry.IdealSheaf.Basic
import Mathlib.AlgebraicGeometry.Pullbacks
import Mathlib.AlgebraicGeometry.Restrict
import Mathlib.Combinatorics.SimpleGraph.Basic
import Mathlib.GroupTheory.PresentedGroup
import Mathlib.GroupTheory.SemidirectProduct
import Mathlib.LinearAlgebra.Dual.BaseChange
import Mathlib.LinearAlgebra.RootSystem.CartanMatrix
import Mathlib.RingTheory.TensorProduct.Finite
import Mathlib.RingTheory.TensorProduct.Free

noncomputable section
open Module TensorProduct

/-- `prod(x, y, n) = x y x y ⋯`, the alternating product of `n` factors starting with `x`.
See more: malle-spath-odd-degree, §3.B, unnumbered (proof of Lemma 3.11, citing [Ti66]).
Catalogue: rt-def-extended-weyl-group. -/
def Monoid.alternatingProduct {G : Type*} [Monoid G] (x y : G) : ℕ → G
  | 0 => 1
  | n + 1 => x * alternatingProduct y x n

namespace RootPairing.Base
variable {ι R M N : Type*} [CommRing R] [AddCommGroup M] [Module R M] [AddCommGroup N]
  [Module R N] {P : RootPairing ι R M N} (b : P.Base)

/-- `R'(w) = {β ∈ R⁺ : w⁻¹β > 0}`, the complement in `R⁺` of the inversion set `R(w)`.
See more: andersen-jantzen-soergel, §5.11, unnumbered.
Catalogue: rt-def-inversion-set-weyl-coxeter-group-element. -/
def nonInversionSet [CharZero R] (w : P.weylGroup) : Set ι :=
  {i | b.IsPos i ∧ b.IsPos (P.weylGroupToPerm w⁻¹ i)}

/-- `R_π⁺ = R_π ∩ R⁺`, the positive roots in a set `R_π` of roots.
See more: andersen-jantzen-soergel, §5.2.
Catalogue: rt-def-subgroup-w-positive-subset-r. -/
def positiveRootsIn [CharZero R] (S : Set ι) : Set ι := {i | i ∈ S ∧ b.IsPos i}

/-- Tits' relations on `n_i` (`i ∈ Δ`), `h_i = n_i²`: `h_i h_j = h_j h_i`, `h_i² = 1`,
`prod(n_i, n_j, m_ij) = prod(n_j, n_i, m_ij)` with `m_ij` the order of `s_i s_j` in `W`, and
`n_i h_j n_i⁻¹ = h_j h_i^{A_ij}` with `A_ij = ⟨α_i, α_j^∨⟩` the Cartan matrix. `R` has
characteristic zero, so that `A_ij` (Mathlib's `pairingIn ℤ`, a chosen integer lift) is determined.
See more: malle-spath-odd-degree, §3.B, unnumbered (proof of Lemma 3.11, citing [Ti66]).
Catalogue: rt-def-extended-weyl-group. -/
def titsRelations [CharZero R] [P.IsCrystallographic] : Set (FreeGroup b.support) :=
  {r | ∃ i j : b.support,
    let n := @FreeGroup.of b.support
    let m := orderOf (weylGroup.ofIdx P i * weylGroup.ofIdx P j)
    r = n i ^ 2 * n j ^ 2 * (n j ^ 2 * n i ^ 2)⁻¹ ∨ r = (n i ^ 2) ^ 2 ∨
    r = Monoid.alternatingProduct (n i) (n j) m * (Monoid.alternatingProduct (n j) (n i) m)⁻¹ ∨
    r = n i * n j ^ 2 * (n i)⁻¹ * (n j ^ 2 * (n i ^ 2) ^ b.cartanMatrix i j)⁻¹}

/-- Tits' extended Weyl group `V = ⟨n_i, h_i = n_i²⟩` of a base `Δ`, presented by `titsRelations`,
for a crystallographic root pairing over a ring `R` of characteristic zero.
See more: malle-spath-odd-degree, §3.B, unnumbered (proof of Lemma 3.11, citing [Ti66]).
Catalogue: rt-def-extended-weyl-group. -/
abbrev extendedWeylGroup [CharZero R] [P.IsCrystallographic] : Type _ :=
  PresentedGroup b.titsRelations

end RootPairing.Base

namespace RootPairing
variable {ι M N : Type*} [AddCommGroup M] [AddCommGroup N] (P : RootPairing ι ℤ M N)
  (Γ : Type*) [AddCommGroup Γ]

/-- The action of the Weyl group on `Γ ⊗ X_*(T)` through its action on cocharacters `N = X_*(T)`
(`s_α` acts by the coreflection `λ ↦ λ - ⟨α, λ⟩ α^∨`).
See more: ben-zvi-nadler-betti, §4.8, unnumbered.
Catalogue: rt-def-double-affine-weyl-group. -/
def weylGroupTensorAction : P.weylGroup →* MulAut (Multiplicative (Γ ⊗[ℤ] N)) where
  toFun w := AddEquiv.toMultiplicative
    (LinearEquiv.lTensor Γ (Equiv.coweightEquiv P P (w⁻¹ : P.weylGroup))).toAddEquiv
  map_one' := MulEquiv.ext fun x ↦ by
    show Multiplicative.ofAdd (LinearEquiv.lTensor Γ _ x.toAdd) = Multiplicative.ofAdd x.toAdd
    congr 1
    exact TensorProduct.induction_on x.toAdd (by simp only [map_zero]) (fun _ _ ↦ by
        simp only [inv_one, OneMemClass.coe_one, LinearEquiv.lTensor_tmul,
          Equiv.coweightEquiv_apply, Equiv.toHom_one, Hom.coweightMap_one, LinearMap.id_coe, id_eq])
      fun _ _ hs ht ↦ by simp only [map_add, hs, ht]
  map_mul' w₁ w₂ := MulEquiv.ext fun x ↦ by
    show Multiplicative.ofAdd (LinearEquiv.lTensor Γ _ x.toAdd) =
      Multiplicative.ofAdd (LinearEquiv.lTensor Γ _ (LinearEquiv.lTensor Γ _ x.toAdd))
    congr 1
    exact TensorProduct.induction_on x.toAdd (by simp only [map_zero]) (fun _ _ ↦ by
        simp only [mul_inv_rev, Subgroup.coe_mul, InvMemClass.coe_inv, Equiv.mul_eq_comp,
          Equiv.coweightEquiv_comp_toLin, Equiv.coweightEquiv_inv, LinearEquiv.lTensor_tmul,
          LinearEquiv.trans_apply, LinearEquiv.coe_inv])
      fun _ _ hs ht ↦ by simp only [map_add, hs, ht]

/-- The double affine Weyl group `W_E = (π₁(E) ⊗ π₁(T)) ⋊ W` for `Γ = π₁(E)` and the root
datum `P` of `(G, T)` (`π₁(T) = X_*(T) = N`), `W` acting on the second factor.
See more: ben-zvi-nadler-betti, §4.8, unnumbered.
Catalogue: rt-def-double-affine-weyl-group. -/
abbrev doubleAffineWeylGroup : Type _ :=
  SemidirectProduct (Multiplicative (Γ ⊗[ℤ] N)) P.weylGroup (P.weylGroupTensorAction Γ)

end RootPairing

namespace Matrix
variable {I : Type*} [DecidableEq I]

/-- The Dynkin diagram of `A` (`i ≠ j` joined iff `a_ij ≠ 0`); its connected components form `X`.
See more: andruskiewitsch-schneider-pointed-hopf, section 4, prose (standing notation).
Catalogue: rt-not-cartan-matrix-kac-moody-notation-nichols-algebras-cartan-typ. -/
def dynkinDiagram (A : Matrix I I ℤ) : SimpleGraph I := SimpleGraph.fromRel fun i j ↦ A i j ≠ 0

/-- `𝔫`, the Lie subalgebra of the Kac–Moody algebra `𝔤(A)` (Serre presentation) generated by the
`e_i`, i.e. spanned by the positive root spaces.
See more: andruskiewitsch-schneider-pointed-hopf, section 4, prose (standing notation).
Catalogue: rt-not-cartan-matrix-kac-moody-notation-nichols-algebras-cartan-typ. -/
def kacMoodyPositivePart (R : Type*) [CommRing R] (A : Matrix I I ℤ) :
    LieSubalgebra R (Matrix.ToLieAlgebra R A) :=
  LieSubalgebra.lieSpan R _ (Set.range fun i ↦
    (LieSubmodule.Quotient.mk (FreeLieAlgebra.of R (CartanMatrix.Generators.E i)) :
      Matrix.ToLieAlgebra R A))

/-- The Coxeter matrix of a generalized Cartan matrix: `m_ii = 1` and, for `i ≠ j`,
`m_ij = 2, 3, 4, 6` if `a_ij a_ji = 0, 1, 2, 3` and `m_ij = ∞` (Mathlib's `0`) otherwise.
See more: amrw-koszul-tilting, §2.1, unnumbered (prose).
Catalogue: rt-con-cartan-realization-crystallographic-coxeter-group. -/
def toCoxeterMatrix (A : Matrix I I ℤ) : CoxeterMatrix I where
  M := Matrix.of fun i j ↦ if i = j then 1 else
    if A i j * A j i = 0 then 2 else if A i j * A j i = 1 then 3 else
    if A i j * A j i = 2 then 4 else if A i j * A j i = 3 then 6 else 0
  isSymm := by
    ext i j; by_cases h : i = j
    · subst h; rfl
    · simp only [transpose_apply, of_apply, h, Ne.symm h, if_false, mul_comm (A j i)]
  diagonal i := by simp only [of_apply, ↓reduceIte]
  off_diagonal i j h := by simp only [of_apply, h, if_false]; split_ifs <;> omega

end Matrix

/-- A Kac–Moody root datum (Tits): a finitely generated free abelian group `X`, simple roots
`α_i ∈ X` and coroots `α_i^∨ ∈ Hom(X, ℤ)` (`i ∈ I` finite) with `α_i^∨(α_j) = a_ij` for a
generalized Cartan matrix `A` (`Matrix.IsGeneralizedCartan`).
See more: amrw-koszul-tilting, §2.1, unnumbered (prose).
Catalogue: rt-con-cartan-realization-crystallographic-coxeter-group. -/
structure KacMoodyRootDatum (I X : Type*) [Finite I] [AddCommGroup X] [Module.Free ℤ X]
    [Module.Finite ℤ X] where
  /-- The generalized Cartan matrix `A = (a_ij)`. -/
  cartan : Matrix I I ℤ
  /-- The simple root `α_i ∈ X`. -/
  root : I → X
  /-- The simple coroot `α_i^∨ ∈ Hom(X, ℤ)`. -/
  coroot : I → Dual ℤ X
  /-- The pairing of coroots with roots is the Cartan matrix: `α_i^∨(α_j) = a_ij`. -/
  coroot_root (i j : I) : coroot i (root j) = cartan i j
  /-- `A` is a generalized Cartan matrix. -/
  cartan_isGeneralizedCartan : cartan.IsGeneralizedCartan

namespace KacMoodyRootDatum
open CoxeterMatrix
variable {I X : Type*} [Finite I] [DecidableEq I] [AddCommGroup X] [Module.Free ℤ X]
  [Module.Finite ℤ X] (D : KacMoodyRootDatum I X) (k : Type*) [CommRing k]

/-- The realization `𝔥_k = (V, {α_s^∨}, {α_s})` of the Coxeter system of `A` over `k`:
`V = k ⊗_ℤ Hom(X, ℤ)`, `α_s^∨ = 1 ⊗ α_s^∨`, `α_s = id ⊗ ev_{α_s} ∈ V^*`. Its laws are proved here
for every Kac–Moody root datum: on `v + x α_s^∨ + y α_t^∨` the reflections act on `(x, y)` alone,
and for `a_st a_ts = 0, 1, 2, 3` the Coxeter relation and condition (3.3) reduce to the six
integer pairs `(a_st, a_ts)` a generalized Cartan matrix allows.
See more: amrw-koszul-tilting, §2.1, unnumbered (prose).
Catalogue: rt-con-cartan-realization-crystallographic-coxeter-group. -/
def cartanRealization : D.cartan.toCoxeterMatrix.Realization k (k ⊗[ℤ] Dual ℤ X) := by
  have hA := D.cartan_isGeneralizedCartan
  set c : I → k ⊗[ℤ] Dual ℤ X := fun s ↦ (1 : k) ⊗ₜ D.coroot s with hc
  set f : I → Dual k (k ⊗[ℤ] Dual ℤ X) := fun s ↦ Dual.baseChange k (Dual.eval ℤ X (D.root s))
    with hf
  have hp (s t : I) : f t (c s) = (D.cartan s t : k) := by
    simp only [hc, hf, Dual.baseChange_apply_tmul, Dual.eval_apply, D.coroot_root, zsmul_eq_mul,
      mul_one]
  have hs (s t : I) (v : k ⊗[ℤ] Dual ℤ X) (x y : k) :
      preReflection (c s) (f s) (v + x • c s + y • c t) =
        v + (-f s v - x - y * D.cartan t s) • c s + y • c t := by
    simp only [preReflection_apply, map_add, map_smul, hp, hA.diag]
    module
  have ht (s t : I) (v : k ⊗[ℤ] Dual ℤ X) (x y : k) :
      preReflection (c t) (f t) (v + x • c s + y • c t) =
        v + x • c s + (-f t v - x * D.cartan s t - y) • c t := by
    simp only [preReflection_apply, map_add, map_smul, hp, hA.diag]
    module
  have hfin (s t : I) (v : k ⊗[ℤ] Dual ℤ X) (x y : k) (hx : x = 0) (hy : y = 0) :
      v + x • c s + y • c t = v := by
    simp only [hx, hy, zero_smul, add_zero]
  have hv (s t : I) (v : k ⊗[ℤ] Dual ℤ X) : v = v + (0 : k) • c s + (0 : k) • c t := by
    simp only [zero_smul, add_zero]
  have hcases (s t : I) (h : s ≠ t) : (D.cartan s t = 0 ∧ D.cartan t s = 0) ∨
      (D.cartan s t = -1 ∧ D.cartan t s = -1) ∨ (D.cartan s t = -1 ∧ D.cartan t s = -2) ∨
      (D.cartan s t = -2 ∧ D.cartan t s = -1) ∨ (D.cartan s t = -1 ∧ D.cartan t s = -3) ∨
      (D.cartan s t = -3 ∧ D.cartan t s = -1) ∨ 4 ≤ D.cartan s t * D.cartan t s := by
    have h₁ := hA.nonpos s t h
    have h₂ := hA.nonpos t s h.symm
    have h₃ := hA.eq_zero_iff s t
    rcases h₁.lt_or_eq with h₁ | h₁
    · have h₄ : D.cartan t s < 0 := lt_of_le_of_ne h₂ fun h ↦ h₁.ne (h₃.2 h)
      have h₅ : -D.cartan s t ≤ D.cartan s t * D.cartan t s := by nlinarith
      have h₆ : -D.cartan t s ≤ D.cartan s t * D.cartan t s := by nlinarith
      by_contra hc
      simp only [not_or, not_le, not_and] at hc
      have : -4 < D.cartan s t := by omega
      have : -4 < D.cartan t s := by omega
      interval_cases (D.cartan s t) <;> interval_cases (D.cartan t s) <;> omega
    · exact Or.inl ⟨h₁, h₃.1 h₁⟩
  have hM (s t : I) (h : s ≠ t) : D.cartan.toCoxeterMatrix s t =
      if D.cartan s t * D.cartan t s = 0 then 2 else if D.cartan s t * D.cartan t s = 1 then 3
      else if D.cartan s t * D.cartan t s = 2 then 4
      else if D.cartan s t * D.cartan t s = 3 then 6 else 0 := by
    simp only [Matrix.toCoxeterMatrix, Matrix.of_apply, h, if_false]
  refine
    { coroot := c
      root := f
      root_coroot := fun s ↦ by rw [hp, hA.diag, Int.cast_ofNat]
      isLiftable := fun s t ↦ ?_
      twoColorQuantum_eq_zero := fun s t h hm ↦ ?_ }
  · refine LinearMap.ext fun v ↦ ?_
    obtain rfl | h := eq_or_ne s t
    · rw [D.cartan.toCoxeterMatrix.diagonal, pow_one, Module.End.mul_apply, Module.End.one_apply]
      exact involutive_preReflection (by rw [hp, hA.diag, Int.cast_ofNat]) v
    rw [Module.End.one_apply, hM s t h]
    rcases hcases s t h with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩ | h₄
    rotate_left 6
    · rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), pow_zero,
        Module.End.one_apply]
    all_goals
      rw [h₁, h₂]
      simp only [Int.reduceNeg, Int.reduceMul, Int.reduceEq, if_true, if_false, pow_succ,
        pow_zero, one_mul, Module.End.mul_apply]
      conv_lhs => rw [hv s t v]
      simp only [hs, ht]
      refine hfin s t v _ _ ?_ ?_ <;>
        simp only [h₁, h₂, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero] <;> ring
  · rw [hp, hp]
    rw [hM s t h] at hm ⊢
    rcases hcases s t h with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩ | h₄
    rotate_left 6
    · exact absurd (by rw [if_neg (by omega), if_neg (by omega), if_neg (by omega),
        if_neg (by omega)]) hm
    all_goals
      simp only [h₁, h₂, Int.reduceNeg, Int.reduceMul, Int.reduceEq, if_true, if_false,
        CoxeterMatrix.Realization.twoColorQuantum, Int.cast_neg, Int.cast_one, Int.cast_ofNat,
        Int.cast_zero, neg_neg, neg_zero, Prod.mk.injEq]
      constructor <;> ring

end KacMoodyRootDatum

namespace AlgebraicGeometry.Scheme
open CategoryTheory Limits
variable {X Y Z : Scheme} (π : X ⟶ Y) (U : X.Opens) (a : U.toScheme ⟶ U.toScheme)
  (ha : a ≫ U.ι ≫ π = U.ι ≫ π)

/-- `Γ_w ⊆ g̃ ×_g g̃`: the closure of the graph of the action `a` of `w` on the open
`U = g̃_reg` over `g` (`π : X = g̃ → Y = g`).
See more: Bezrukavnikov–Mirković, §1.1.1, unnumbered.
Catalogue: rt-con-closure-graph-w-w-w-acting-g-reg-restriction-w. -/
def graphClosure : Set (pullback π π : Scheme) :=
  closure (Set.range (pullback.lift U.ι (a ≫ U.ι) (by rw [Category.assoc, ha])))

/-- `Γ'_w = Γ_w ∩ Ñ²`, the scheme-theoretic intersection in `g̃ ×_g g̃` of the reduced closed
subscheme `Γ_w` with `Ñ² = Ñ ×_g Ñ` (the closed subscheme cut out by `i ×_g i` for
`i : Z = Ñ → X = g̃`), given by its ideal sheaf `I(Γ_w) + ker(i ×_g i)`; the subscheme itself is
`(graphClosureInter π U a ha i).subscheme`, with closed immersion `subschemeι`.
See more: bezrukavnikov-mirkovic-noncommutative-springer, §1.1.1, unnumbered.
Catalogue: rt-con-closure-graph-w-w-w-acting-g-reg-restriction-w. -/
def graphClosureInter (i : Z ⟶ X) : (pullback π π).IdealSheafData :=
  IdealSheafData.vanishingIdeal ⟨graphClosure π U a ha, isClosed_closure⟩ ⊔
    (pullback.map (i ≫ π) (i ≫ π) π π i i (𝟙 Y) (by simp only [Category.comp_id])
      (by simp only [Category.comp_id])).ker

end AlgebraicGeometry.Scheme
