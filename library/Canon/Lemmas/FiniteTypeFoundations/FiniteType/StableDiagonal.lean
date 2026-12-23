/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Module.PID
import Mathlib.Data.Matrix.ColumnRowPartitioned
import Mathlib.Data.Nat.Prime.Int
import Mathlib.LinearAlgebra.Matrix.BilinearForm
import Mathlib.LinearAlgebra.QuadraticForm.Basic
import Mathlib.NumberTheory.SmoothNumbers
import Mathlib.RingTheory.Localization.FractionRing

/-!
# Unimodular symmetric integer matrices are stably diagonal

A unimodular symmetric integer matrix becomes congruent to a diagonal matrix of signs after a
diagonal matrix of signs has been added to it.  This is the elementary half of the computation of
the Witt group of the integers: over the rational numbers a diagonal matrix opposite to the given
one is changed, prime after prime from the largest one down, into a matrix of signs.  At a prime
`p` the entries divisible by `p` carry an isotropic vector modulo `p`, because the given matrix is
unimodular, and such a vector lets one remove some of them.

## Main result

* `FiniteTypeFoundations.exists_stabilization_eq_diagonal`: the congruence.
-/

open Matrix Module

noncomputable section

namespace FiniteTypeFoundations

namespace StableDiagonal

section Lattice

variable {ι : Type*} [Fintype ι]

/-- An integer matrix is metabolic over the rational numbers: a rational subspace of at least half
the dimension is isotropic for it. -/
def IsRatMetabolic (S : Matrix ι ι ℤ) : Prop :=
  ∃ X : Submodule ℚ (ι → ℚ), Fintype.card ι ≤ 2 * finrank ℚ X ∧
    ∀ x ∈ X, x ⬝ᵥ S.map (Int.cast : ℤ → ℚ) *ᵥ x = 0

/-- A rational subspace contains the columns of an integer matrix with a left inverse, as many as
its dimension or more. -/
theorem exists_saturated_basis [DecidableEq ι] (X : Submodule ℚ (ι → ℚ)) :
    ∃ (r : ℕ) (B : Matrix ι (Fin r) ℤ) (C : Matrix (Fin r) ι ℤ), C * B = 1 ∧
      finrank ℚ X ≤ r ∧ ∀ y : Fin r → ℤ, (fun i => ((B *ᵥ y) i : ℚ)) ∈ X := by
  let c : (ι → ℤ) →ₗ[ℤ] (ι → ℚ) :=
    { toFun := fun x i => (x i : ℚ)
      map_add' := fun x y => by ext i; simp
      map_smul' := fun a x => by ext i; simp }
  let N : Submodule ℤ (ι → ℤ) := (X.restrictScalars ℤ).comap c
  have hN : ∀ x, x ∈ N ↔ c x ∈ X := fun x => Iff.rfl
  have : Module.IsTorsionFree ℤ ((ι → ℤ) ⧸ N) := by
    refine Module.IsTorsionFree.of_smul_eq_zero fun a x h => ?_
    obtain ⟨x, rfl⟩ := N.mkQ_surjective x
    rw [← map_smul, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] at h
    rcases eq_or_ne a 0 with ha | ha
    · exact Or.inl ha
    · refine Or.inr ((Submodule.Quotient.mk_eq_zero N).2 ?_)
      rw [hN] at h ⊢
      rw [map_smul, ← Int.cast_smul_eq_zsmul ℚ] at h
      simpa [smul_smul, Int.cast_ne_zero.2 ha] using X.smul_mem (a : ℚ)⁻¹ h
  obtain ⟨s, hs⟩ := Module.projective_lifting_property N.mkQ LinearMap.id N.mkQ_surjective
  let π : (ι → ℤ) →ₗ[ℤ] N :=
    (LinearMap.id - s ∘ₗ N.mkQ).codRestrict N fun x => by
      rw [← Submodule.Quotient.mk_eq_zero, ← Submodule.mkQ_apply]
      simpa [sub_eq_zero] using (LinearMap.congr_fun hs (N.mkQ x)).symm
  let b := Module.finBasis ℤ N
  let f : (Fin (finrank ℤ N) → ℤ) →ₗ[ℤ] (ι → ℤ) := N.subtype ∘ₗ b.equivFun.symm.toLinearMap
  let g : (ι → ℤ) →ₗ[ℤ] (Fin (finrank ℤ N) → ℤ) := b.equivFun.toLinearMap ∘ₗ π
  have hπ : ∀ x : N, π (x : ι → ℤ) = x := fun x => Subtype.ext (by
    change (x : ι → ℤ) - s (N.mkQ x) = x
    rw [Submodule.mkQ_apply, (Submodule.Quotient.mk_eq_zero N).2 x.2, map_zero, sub_zero])
  have hgf : g ∘ₗ f = LinearMap.id := by
    refine LinearMap.ext fun y => ?_
    change b.equivFun (π ((b.equivFun.symm y : N) : ι → ℤ)) = y
    rw [hπ, LinearEquiv.apply_symm_apply]
  refine ⟨finrank ℤ N, LinearMap.toMatrix' f, LinearMap.toMatrix' g, ?_, ?_, fun y => ?_⟩
  · rw [← LinearMap.toMatrix'_comp, hgf, LinearMap.toMatrix'_id]
  · have hX : X ≤ Submodule.span ℚ (Set.range fun j => c (b j : ι → ℤ)) := by
      intro x hx
      obtain ⟨⟨d, hd⟩, hint⟩ :=
        IsLocalization.exist_integer_multiples_of_finite (nonZeroDivisors ℤ) x
      choose z hz using hint
      have hd0 : (d : ℚ) ≠ 0 := Int.cast_ne_zero.2 (nonZeroDivisors.ne_zero hd)
      have hcz : c z = (d : ℚ) • x := by
        ext i
        change (z i : ℚ) = _
        simpa [Algebra.smul_def] using hz i
      have hzN : z ∈ N := by
        rw [hN, hcz]
        exact X.smul_mem _ hx
      have hsum : c z = ∑ j, (b.repr ⟨z, hzN⟩ j : ℚ) • c (b j : ι → ℤ) := by
        conv_lhs => rw [show z = ((⟨z, hzN⟩ : N) : ι → ℤ) from rfl, ← b.sum_repr ⟨z, hzN⟩]
        rw [Submodule.coe_sum, map_sum]
        exact Finset.sum_congr rfl fun j _ => by
          rw [SetLike.val_smul, map_smul, Int.cast_smul_eq_zsmul]
      have hxz : x = (d : ℚ)⁻¹ • c z := by
        rw [hcz, smul_smul, inv_mul_cancel₀ hd0, one_smul]
      rw [hxz, hsum]
      exact Submodule.smul_mem _ _ (Submodule.sum_mem _ fun j _ =>
        Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩))
    exact (Submodule.finrank_mono hX).trans ((finrank_range_le_card _).trans_eq
      (Fintype.card_fin _))
  · rw [← Matrix.toLin'_apply, Matrix.toLin'_toMatrix']
    exact (hN _).1 (b.equivFun.symm y).2

variable [DecidableEq ι]

omit [DecidableEq ι] in
theorem dotProduct_congr_mulVec {R κ : Type*} [CommRing R] [Fintype κ] (S : Matrix ι ι R)
    (B : Matrix ι κ R) (a b : κ → R) :
    (B *ᵥ a) ⬝ᵥ S *ᵥ (B *ᵥ b) = a ⬝ᵥ (Bᵀ * S * B) *ᵥ b := by
  rw [← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec a, vecMul_transpose]

/-- An integer matrix which is symmetric and metabolic over the rational numbers has a saturated
isotropic sublattice of at least half the rank. -/
theorem IsRatMetabolic.exists_isotropic {S : Matrix ι ι ℤ} (hS : IsRatMetabolic S)
    (hsymm : S.IsSymm) :
    ∃ (r : ℕ) (B : Matrix ι (Fin r) ℤ) (C : Matrix (Fin r) ι ℤ),
      C * B = 1 ∧ Fintype.card ι ≤ 2 * r ∧ Bᵀ * S * B = 0 := by
  obtain ⟨X, hX, hnull⟩ := hS
  obtain ⟨r, B, C, hCB, hr, hBX⟩ := exists_saturated_basis X
  refine ⟨r, B, C, hCB, hX.trans (by omega), ?_⟩
  have hy : ∀ y, (B *ᵥ y) ⬝ᵥ S *ᵥ (B *ᵥ y) = 0 := fun y => by
    have h := hnull _ (hBX y)
    simp only [dotProduct, mulVec, Matrix.map_apply] at h
    simp only [dotProduct, mulVec]
    exact_mod_cast h
  have hM : (Bᵀ * S * B).IsSymm := by
    simp [Matrix.IsSymm, Matrix.transpose_mul, hsymm.eq, Matrix.mul_assoc]
  have hdot := dotProduct_congr_mulVec S B
  ext i j
  have h := hy (Pi.single i 1 + Pi.single j 1)
  rw [hdot] at h
  have hi := hy (Pi.single i 1)
  have hj := hy (Pi.single j 1)
  rw [hdot] at hi hj
  simp only [mulVec_add, add_dotProduct, dotProduct_add, single_one_dotProduct,
    mulVec_single_one, Matrix.col_apply] at h hi hj ⊢
  rw [Matrix.zero_apply]
  have := hM.apply i j
  omega

/-- The vector found at a prime: an integer matrix which is singular modulo `p` and metabolic over
the rational numbers has an isotropic vector which is not divisible by `p` and lies in the radical
modulo `p`. -/
theorem IsRatMetabolic.exists_isotropic_radical {S : Matrix ι ι ℤ} (hS : IsRatMetabolic S)
    (hsymm : S.IsSymm) {p : ℕ} [Fact p.Prime] {k : ι → ZMod p} (hk : k ≠ 0)
    (hker : S.map (Int.castRingHom (ZMod p)) *ᵥ k = 0) :
    ∃ x : ι → ℤ, x ⬝ᵥ S *ᵥ x = 0 ∧ (∃ i, (x i : ZMod p) ≠ 0) ∧
      ∀ i, ((S *ᵥ x) i : ZMod p) = 0 := by
  obtain ⟨r, B, C, hCB, hr, hiso⟩ := hS.exists_isotropic hsymm
  set φ := Int.castRingHom (ZMod p)
  set B' := B.map φ
  set C' := C.map φ
  set S' := S.map φ
  have hCB' : C' * B' = 1 := by
    rw [← Matrix.map_mul, hCB, Matrix.map_one _ φ.map_zero φ.map_one]
  have hiso' : B'ᵀ * (S' * B') = 0 := by
    rw [← Matrix.transpose_map, ← Matrix.map_mul, ← Matrix.map_mul, ← Matrix.mul_assoc, hiso,
      Matrix.map_zero _ φ.map_zero]
  by_contra hne
  push Not at hne
  have hinj : Function.Injective (S' * B').mulVecLin := by
    rw [injective_iff_map_eq_zero]
    intro y hy
    choose z hz using fun j => ZMod.intCast_surjective (y j)
    have hzy : (fun j => (φ (z j))) = y := funext hz
    by_contra hy0
    obtain ⟨i, hi⟩ : ∃ i, φ ((B *ᵥ z) i) ≠ 0 := by
      by_contra! hall
      refine hy0 ?_
      have h0 : B' *ᵥ y = 0 := funext fun i => by
        rw [← hzy]
        exact (φ.map_mulVec B z i).symm.trans (hall i)
      have h1 := congrArg (C' *ᵥ ·) h0
      simpa [mulVec_mulVec, hCB'] using h1
    obtain ⟨j, hj⟩ := hne (B *ᵥ z) (by
      rw [dotProduct_congr_mulVec, hiso, zero_mulVec, dotProduct_zero]) ⟨i, hi⟩
    refine hj ?_
    have h2 := congrFun hy j
    rw [mulVecLin_apply, ← Matrix.map_mul, ← hzy] at h2
    rw [mulVec_mulVec]
    exact (φ.map_mulVec (S * B) z j).trans h2
  -- the image of `S' * B'` is the whole kernel of `B'ᵀ`
  have hrange : LinearMap.range (S' * B').mulVecLin = LinearMap.ker B'ᵀ.mulVecLin := by
    refine Submodule.eq_of_le_of_finrank_le (K := ZMod p) ?_ ?_
    · rintro _ ⟨y, rfl⟩
      rw [LinearMap.mem_ker, mulVecLin_apply, mulVecLin_apply, mulVec_mulVec, hiso', zero_mulVec]
    · have hsurj : Function.Surjective B'ᵀ.mulVecLin := fun y => ⟨C'ᵀ *ᵥ y, by
        rw [mulVecLin_apply, mulVec_mulVec, ← Matrix.transpose_mul, hCB', Matrix.transpose_one,
          one_mulVec]⟩
      have h := LinearMap.finrank_range_add_finrank_ker B'ᵀ.mulVecLin
      rw [LinearMap.range_eq_top.2 hsurj, finrank_top, Module.finrank_fintype_fun_eq_card,
        Module.finrank_fintype_fun_eq_card, Fintype.card_fin] at h
      rw [LinearMap.finrank_range_of_inj hinj, Module.finrank_fintype_fun_eq_card,
        Fintype.card_fin]
      omega
  -- hence the vector of the radical lies in the span of the columns of `B'`
  have hk0 : ∀ w, k ⬝ᵥ ((1 - C'ᵀ * B'ᵀ) *ᵥ w) = 0 := fun w => by
    have hw : (1 - C'ᵀ * B'ᵀ) *ᵥ w ∈ LinearMap.ker B'ᵀ.mulVecLin := by
      rw [LinearMap.mem_ker, mulVecLin_apply, mulVec_mulVec, Matrix.mul_sub, Matrix.mul_one,
        ← Matrix.mul_assoc, ← Matrix.transpose_mul, hCB', Matrix.transpose_one, Matrix.one_mul,
        sub_self, zero_mulVec]
    rw [← hrange] at hw
    obtain ⟨a, ha⟩ := hw
    have hkS : k ᵥ* S' = 0 := by
      rw [← mulVec_transpose, ← Matrix.transpose_map, hsymm.eq, hker]
    rw [← ha, mulVecLin_apply, dotProduct_mulVec, ← vecMul_vecMul, hkS, zero_vecMul,
      zero_dotProduct]
  have hkB : k = B' *ᵥ (C' *ᵥ k) := by
    refine sub_eq_zero.1 (funext fun i => ?_)
    have h := hk0 (Pi.single i 1)
    rw [dotProduct_mulVec, dotProduct_single_one] at h
    simpa [vecMul_sub, ← Matrix.transpose_mul, vecMul_transpose, mulVec_mulVec] using h
  have h0 : C' *ᵥ k = 0 := hinj (by
    rw [mulVecLin_apply, map_zero, ← mulVec_mulVec, ← hkB, hker])
  exact hk (by rw [hkB, h0, mulVec_zero])

end Lattice

/-- The sum of squares with the weights in a list. -/
def squareSum (l : List ℤ) (y : Fin l.length → ℚ) : ℚ :=
  ∑ i, (l.get i : ℚ) * y i ^ 2

theorem squareSum_cons (a : ℤ) (l : List ℤ) (y : Fin (a :: l).length → ℚ) :
    squareSum (a :: l) y = a * y 0 ^ 2 + squareSum l (Fin.tail y) :=
  Fin.sum_univ_succ _

/-- A weighted sum of squares maps injectively to another one with as many terms. -/
def Embeds (l l' : List ℤ) : Prop :=
  l.length = l'.length ∧ ∃ φ : (Fin l.length → ℚ) →ₗ[ℚ] (Fin l'.length → ℚ),
    Function.Injective φ ∧ ∀ y, squareSum l' (φ y) = squareSum l y

theorem Embeds.trans {l l' l'' : List ℤ} (h : Embeds l l') (h' : Embeds l' l'') :
    Embeds l l'' := by
  obtain ⟨e, φ, hφ, hq⟩ := h
  obtain ⟨e', ψ, hψ, hq'⟩ := h'
  exact ⟨e.trans e', ψ ∘ₗ φ, hψ.comp hφ, fun y => (hq' _).trans (hq y)⟩

theorem Embeds.cons (a : ℤ) {l l' : List ℤ} (h : Embeds l l') : Embeds (a :: l) (a :: l') := by
  obtain ⟨e, φ, hφ, hq⟩ := h
  let tail : (Fin (l.length + 1) → ℚ) →ₗ[ℚ] (Fin l.length → ℚ) := LinearMap.funLeft ℚ ℚ Fin.succ
  refine ⟨by simp [e], (Fin.consLinearEquiv ℚ fun _ : Fin (l'.length + 1) => ℚ).toLinearMap ∘ₗ
    (LinearMap.proj 0).prod (φ ∘ₗ tail), ?_, fun y => ?_⟩
  · intro y z hyz
    have hyz' : (Fin.cons (y 0) (φ (tail y)) : Fin (l'.length + 1) → ℚ) =
        Fin.cons (z 0) (φ (tail z)) := hyz
    obtain ⟨h0, h1⟩ := Fin.cons_inj.1 hyz'
    exact funext (Fin.cases h0 fun i => congrFun (hφ h1 : tail y = tail z) i)
  · rw [squareSum_cons, squareSum_cons]
    exact congrArg ((a : ℚ) * y 0 ^ 2 + ·) (hq (Fin.tail y))

/-- Two leading weights may be changed by an invertible substitution. -/
theorem embeds_two {a b c d : ℤ} (l : List ℤ) (α β γ δ : ℚ) (hdet : α * δ - β * γ ≠ 0)
    (hq : ∀ x y : ℚ, c * (α * x + β * y) ^ 2 + d * (γ * x + δ * y) ^ 2 =
      a * x ^ 2 + b * y ^ 2) :
    Embeds (a :: b :: l) (c :: d :: l) := by
  let φ : (Fin (l.length + 2) → ℚ) →ₗ[ℚ] (Fin (l.length + 2) → ℚ) :=
    { toFun := fun y => Fin.cons (α * y 0 + β * y 1)
        (Fin.cons (γ * y 0 + δ * y 1) (Fin.tail (Fin.tail y)))
      map_add' := fun y z => funext (Fin.cases (by simp; ring)
        (Fin.cases (by simp; ring) fun i => by simp [Fin.tail]))
      map_smul' := fun t y => funext (Fin.cases (by simp; ring)
        (Fin.cases (by simp; ring) fun i => by simp [Fin.tail])) }
  refine ⟨rfl, φ, ?_, fun y => ?_⟩
  · refine (injective_iff_map_eq_zero φ).2 fun (y : Fin (l.length + 2) → ℚ) hy => ?_
    have h0 : α * y 0 + β * y 1 = 0 := congrFun hy 0
    have h1 : γ * y 0 + δ * y 1 = 0 := congrFun hy 1
    have hx : (α * δ - β * γ) * y 0 = 0 := by linear_combination δ * h0 - β * h1
    have hy' : (α * δ - β * γ) * y 1 = 0 := by linear_combination α * h1 - γ * h0
    exact funext (Fin.cases ((mul_eq_zero.1 hx).resolve_left hdet)
      (Fin.cases ((mul_eq_zero.1 hy').resolve_left hdet)
        fun i => congrFun hy i.succ.succ))
  · simp only [squareSum_cons]
    have h := hq (y 0) ((Fin.tail y : Fin (l.length + 1) → ℚ) 0)
    rw [← add_assoc, ← add_assoc]
    exact congrArg₂ (· + ·) h rfl

theorem embeds_of_perm {l l' : List ℤ} (h : l.Perm l') : Embeds l l' := by
  induction h with
  | nil => exact ⟨rfl, LinearMap.id, Function.injective_id, fun _ => rfl⟩
  | cons a _ ih => exact ih.cons a
  | swap a b l => exact embeds_two l 0 1 1 0 (by norm_num) fun x y => by ring
  | trans _ _ ih ih' => exact ih.trans ih'

variable {n : ℕ}

/-- The orthogonal sum of an integer matrix and a diagonal matrix. -/
abbrev sumMatrix (L : Matrix (Fin n) (Fin n) ℤ) (l : List ℤ) :
    Matrix (Fin n ⊕ Fin l.length) (Fin n ⊕ Fin l.length) ℤ :=
  fromBlocks L 0 0 (diagonal l.get)

variable {L : Matrix (Fin n) (Fin n) ℤ}

theorem value_sumMatrix (l : List ℤ) (x : Fin n ⊕ Fin l.length → ℚ) :
    x ⬝ᵥ (sumMatrix L l).map (Int.cast : ℤ → ℚ) *ᵥ x =
      (x ∘ Sum.inl) ⬝ᵥ L.map (Int.cast : ℤ → ℚ) *ᵥ (x ∘ Sum.inl) +
        squareSum l (x ∘ Sum.inr) := by
  simp only [sumMatrix, fromBlocks_map, fromBlocks_mulVec, dotProduct, Fintype.sum_sum_type,
    Sum.elim_inl, Sum.elim_inr, Function.comp_apply, Matrix.map_zero _ Int.cast_zero,
    zero_mulVec, add_zero, zero_add, diagonal_map Int.cast_zero, mulVec_diagonal, squareSum]
  congr 1
  exact Finset.sum_congr rfl fun i _ => by ring

/-- The diagonal matrix of the multiset `m` is opposite to `L` over the rational numbers. -/
def IsOpposite (L : Matrix (Fin n) (Fin n) ℤ) (m : Multiset ℤ) : Prop :=
  ∃ l : List ℤ, (l : Multiset ℤ) = m ∧ IsRatMetabolic (sumMatrix L l)

theorem isRatMetabolic_of_embeds {l l' : List ℤ} (h : Embeds l l')
    (hl : IsRatMetabolic (sumMatrix L l)) : IsRatMetabolic (sumMatrix L l') := by
  obtain ⟨X, hX, hnull⟩ := hl
  obtain ⟨e, φ, hφ, hq⟩ := h
  let Φ : (Fin n ⊕ Fin l.length → ℚ) →ₗ[ℚ] (Fin n ⊕ Fin l'.length → ℚ) :=
    { toFun := fun x => Sum.elim (x ∘ Sum.inl) (φ (x ∘ Sum.inr))
      map_add' := fun x y => by
        ext (i | i)
        · rfl
        · exact congrFun (φ.map_add (x ∘ Sum.inr) (y ∘ Sum.inr)) i
      map_smul' := fun t x => by
        ext (i | i)
        · rfl
        · exact congrFun (φ.map_smul t (x ∘ Sum.inr)) i }
  have hinj : Function.Injective Φ := fun x y hxy => by
    have h0 : x ∘ Sum.inl = y ∘ Sum.inl := funext fun i => congrFun hxy (.inl i)
    have h1 : x ∘ Sum.inr = y ∘ Sum.inr := hφ (funext fun i => congrFun hxy (.inr i))
    exact funext (Sum.rec (congrFun h0) (congrFun h1))
  refine ⟨X.map Φ, ?_, ?_⟩
  · rw [← (Submodule.equivMapOfInjective Φ hinj X).finrank_eq]
    simpa [e] using hX
  · rintro _ ⟨x, hx, rfl⟩
    rw [value_sumMatrix, ← hnull x hx, value_sumMatrix, ← hq (x ∘ Sum.inr)]
    rfl

theorem value_cons_cons (a b : ℤ) (l : List ℤ) (x : Fin n ⊕ Fin (l.length + 2) → ℚ) :
    x ⬝ᵥ (sumMatrix L (a :: b :: l)).map (Int.cast : ℤ → ℚ) *ᵥ x =
      (x ∘ Sum.inl) ⬝ᵥ L.map (Int.cast : ℤ → ℚ) *ᵥ (x ∘ Sum.inl) + a * x (.inr 0) ^ 2 +
        b * x (.inr 1) ^ 2 + squareSum l fun i => x (.inr i.succ.succ) := by
  refine (value_sumMatrix (a :: b :: l) x).trans ?_
  rw [squareSum_cons, squareSum_cons, ← add_assoc, ← add_assoc]
  rfl

theorem isOpposite_coe {l : List ℤ} :
    IsOpposite L (l : Multiset ℤ) ↔ IsRatMetabolic (sumMatrix L l) :=
  ⟨fun ⟨_, hl, h⟩ => isRatMetabolic_of_embeds (embeds_of_perm (Multiset.coe_eq_coe.1 hl)) h,
    fun h => ⟨l, rfl, h⟩⟩

theorem IsOpposite.change {a b c d : ℤ} {m : Multiset ℤ} (α β γ δ : ℚ)
    (h : IsOpposite L (a ::ₘ b ::ₘ m)) (hdet : α * δ - β * γ ≠ 0)
    (hq : ∀ x y : ℚ, c * (α * x + β * y) ^ 2 + d * (γ * x + δ * y) ^ 2 =
      a * x ^ 2 + b * y ^ 2) :
    IsOpposite L (c ::ₘ d ::ₘ m) := by
  induction m using Quotient.inductionOn with
  | _ l =>
    exact (isOpposite_coe (l := c :: d :: l)).2 (isRatMetabolic_of_embeds
      (embeds_two l α β γ δ hdet hq) ((isOpposite_coe (l := a :: b :: l)).1 h))

/-- An opposite pair of weights can be added. -/
theorem IsOpposite.add_pair {m : Multiset ℤ} (a : ℤ) (h : IsOpposite L m) :
    IsOpposite L (a ::ₘ -a ::ₘ m) := by
  induction m using Quotient.inductionOn with
  | _ l =>
    obtain ⟨X, hX, hnull⟩ := (isOpposite_coe (l := l)).1 h
    refine (isOpposite_coe (l := a :: -a :: l)).2 ?_
    let Ψ : (Fin n ⊕ Fin l.length → ℚ) × ℚ →ₗ[ℚ] (Fin n ⊕ Fin (l.length + 2) → ℚ) :=
      { toFun := fun z => Sum.elim (z.1 ∘ Sum.inl) (Fin.cons z.2 (Fin.cons z.2 (z.1 ∘ Sum.inr)))
        map_add' := fun z w => funext (Sum.rec (fun _ => rfl)
          (Fin.cases rfl (Fin.cases rfl fun _ => rfl)))
        map_smul' := fun t z => funext (Sum.rec (fun _ => rfl)
          (Fin.cases rfl (Fin.cases rfl fun _ => rfl))) }
    have hinj : Function.Injective Ψ := fun z w hzw =>
      Prod.ext (funext (Sum.rec (fun i => congrFun hzw (.inl i))
        fun i => congrFun hzw (.inr i.succ.succ))) (congrFun hzw (.inr 0))
    let Ψ' : X × ℚ →ₗ[ℚ] (Fin n ⊕ Fin (l.length + 2) → ℚ) :=
      Ψ ∘ₗ X.subtype.prodMap LinearMap.id
    have hinj' : Function.Injective Ψ' :=
      hinj.comp (X.subtype_injective.prodMap Function.injective_id)
    refine ⟨LinearMap.range Ψ', ?_, ?_⟩
    · have h1 := (LinearMap.finrank_range_of_inj hinj').symm
      rw [Module.finrank_prod, Module.finrank_self] at h1
      simp only [Fintype.card_sum, Fintype.card_fin, List.length_cons] at hX ⊢
      exact (by omega : n + (l.length + 1 + 1) ≤ 2 * (finrank ℚ X + 1)).trans_eq
        (congrArg (2 * ·) h1)
    · rintro _ ⟨⟨⟨z₁, hz⟩, t⟩, rfl⟩
      let z := ((z₁, t) : (Fin n ⊕ Fin l.length → ℚ) × ℚ)
      change Ψ z ⬝ᵥ _ *ᵥ Ψ z = 0
      refine (value_cons_cons a (-a) l (Ψ z)).trans ?_
      rw [← hnull z.1 hz, value_sumMatrix, show Ψ z (.inr 0) = z.2 from rfl,
        show Ψ z (.inr 1) = z.2 from rfl, show Ψ z ∘ Sum.inl = z.1 ∘ Sum.inl from rfl,
        show (fun i => Ψ z (.inr (Fin.succ (Fin.succ i)))) = z.1 ∘ Sum.inr from rfl]
      push_cast
      ring

/-- An opposite pair of weights can be removed. -/
theorem IsOpposite.remove_pair {m : Multiset ℤ} {a : ℤ} (ha : a ≠ 0)
    (h : IsOpposite L (a ::ₘ -a ::ₘ m)) : IsOpposite L m := by
  induction m using Quotient.inductionOn with
  | _ l =>
    obtain ⟨X, hX, hnull⟩ := (isOpposite_coe (l := a :: -a :: l)).1 h
    refine (isOpposite_coe (l := l)).2 ?_
    let W := Fin n ⊕ Fin (l.length + 2) → ℚ
    let π : W →ₗ[ℚ] (Fin n ⊕ Fin l.length → ℚ) :=
      LinearMap.funLeft ℚ ℚ (Sum.map id fun i => i.succ.succ)
    let f : W →ₗ[ℚ] ℚ := LinearMap.proj (.inr 0) - LinearMap.proj (.inr 1)
    let X' : Submodule ℚ W := X
    let e : W := Sum.elim 0 (Fin.cons 1 (Fin.cons 1 0))
    have he0 : e (.inr 0) = 1 := rfl
    have he1 : e (.inr 1) = 1 := rfl
    have hval : ∀ z ∈ X', π z ⬝ᵥ (sumMatrix L l).map (Int.cast : ℤ → ℚ) *ᵥ π z +
        a * (z (.inr 0) ^ 2 - z (.inr 1) ^ 2) = 0 := fun z hz => by
      have h0 := (value_cons_cons a (-a) l z).symm.trans (hnull z hz)
      rw [value_sumMatrix, show π z ∘ Sum.inl = z ∘ Sum.inl from rfl,
        show π z ∘ Sum.inr = fun i => z (.inr i.succ.succ) from rfl]
      push_cast at h0
      linear_combination h0
    have hker : ∀ z : W, π z = 0 → f z = 0 → z = z (.inr 0) • e := fun z hπ hf => by
      refine funext (Sum.rec (fun i => ?_) (Fin.cases ?_ (Fin.cases ?_ fun j => ?_)))
      · exact (congrFun hπ (.inl i)).trans (mul_zero (z (.inr 0))).symm
      · exact (mul_one _).symm
      · exact ((sub_eq_zero.1 hf).symm).trans (mul_one _).symm
      · exact (congrFun hπ (.inr j)).trans (mul_zero (z (.inr 0))).symm
    have hdim : finrank ℚ X' ≤ finrank ℚ ((X' ⊓ LinearMap.ker f).map π) + 1 := by
      by_cases he : e ∈ X'
      · -- then `f` vanishes on `X'`, and the kernel of `π` there is the line of `e`
        have hf : X' ≤ LinearMap.ker f := fun z hz => by
          have h0 := hval z hz
          have h1 := hval (z + e) (X'.add_mem hz he)
          have hπe : π e = 0 := funext (Sum.rec (fun _ => rfl) fun _ => rfl)
          rw [map_add, hπe, add_zero, Pi.add_apply, Pi.add_apply, he0, he1] at h1
          have h2 : (a : ℚ) * (z (.inr 0) - z (.inr 1)) = 0 := by
            linear_combination (h1 - h0) / 2
          exact (mul_eq_zero.1 h2).resolve_left (Int.cast_ne_zero.2 ha)
        rw [inf_eq_left.2 hf, ← LinearMap.range_domRestrict]
        have h1 := LinearMap.finrank_range_add_finrank_ker (π.domRestrict X')
        have h2 : finrank ℚ (LinearMap.ker (π.domRestrict X')) ≤ 1 := by
          refine finrank_le_one ⟨⟨e, he⟩, funext (Sum.rec (fun _ => rfl) fun _ => rfl)⟩ ?_
          rintro ⟨⟨z, hz⟩, hzπ⟩
          exact ⟨z (.inr 0), Subtype.ext (Subtype.ext (hker z hzπ (hf hz)).symm)⟩
        omega
      · -- otherwise `π` is injective on the kernel of `f` in `X'`
        have hK : finrank ℚ X' ≤ finrank ℚ ↥(X' ⊓ LinearMap.ker f) + 1 := by
          have h1 := LinearMap.finrank_range_add_finrank_ker (f.domRestrict X')
          have h2 : finrank ℚ (LinearMap.range (f.domRestrict X')) ≤ 1 :=
            (Submodule.finrank_le _).trans_eq (Module.finrank_self ℚ)
          have h3 : finrank ℚ (LinearMap.ker (f.domRestrict X')) =
              finrank ℚ ↥(X' ⊓ LinearMap.ker f) := by
            rw [LinearMap.ker_domRestrict, ← Submodule.finrank_map_subtype_eq,
              Submodule.map_comap_subtype]
          omega
        refine hK.trans (Nat.add_le_add_right ?_ 1)
        rw [← LinearMap.range_domRestrict]
        refine (LinearMap.finrank_range_of_inj ?_).ge
        rw [injective_iff_map_eq_zero]
        rintro ⟨z, hzX, hzf⟩ hz
        refine Subtype.ext ((hker z hz hzf).trans ?_)
        by_contra hne
        refine he ?_
        have h1 : z (.inr 0) ≠ 0 := fun h0 => hne (by rw [h0, zero_smul]; rfl)
        rw [show e = (z (.inr 0))⁻¹ • z by
          conv_rhs => arg 2; rw [hker z hz hzf]
          rw [smul_smul, inv_mul_cancel₀ h1, one_smul]]
        exact X'.smul_mem _ hzX
    refine ⟨(X' ⊓ LinearMap.ker f).map π, ?_, ?_⟩
    · simp only [Fintype.card_sum, Fintype.card_fin, List.length_cons] at hX ⊢
      have h2 : n + (l.length + 1 + 1) ≤ 2 * finrank ℚ X' := hX
      omega
    · rintro _ ⟨z, ⟨hz, hzf⟩, rfl⟩
      have h0 := hval z hz
      have h1 : z (.inr 0) = z (.inr 1) := sub_eq_zero.1 hzf
      rwa [h1, sub_self, mul_zero, add_zero] at h0

/-- A leading weight may be changed by a square. -/
theorem IsOpposite.change_one {a c : ℤ} {m : Multiset ℤ} (t : ℚ) (ht : t ≠ 0)
    (h : IsOpposite L (a ::ₘ m)) (hc : (c : ℚ) * t ^ 2 = a) : IsOpposite L (c ::ₘ m) := by
  have h1 : IsOpposite L (a ::ₘ 1 ::ₘ -1 ::ₘ m) := by
    rw [Multiset.cons_swap a 1, Multiset.cons_swap a (-1)]
    exact h.add_pair 1
  have h2 := h1.change (c := c) (d := 1) t 0 0 1 (by simpa using ht) fun x y => by
    rw [← hc]; ring
  rw [Multiset.cons_swap c 1, Multiset.cons_swap c (-1)] at h2
  exact h2.remove_pair one_ne_zero

/-- Two weights with nonzero sum `s` give `s` and their product times `s`. -/
theorem IsOpposite.merge {a b s : ℤ} {m : Multiset ℤ} (hs : s ≠ 0) (hab : a + b = s)
    (h : IsOpposite L (a ::ₘ b ::ₘ m)) : IsOpposite L (s ::ₘ (a * b * s) ::ₘ m) := by
  have hs' : (s : ℚ) ≠ 0 := Int.cast_ne_zero.2 hs
  have hab' : (s : ℚ) = a + b := by exact_mod_cast hab.symm
  refine h.change (a / s) (b / s) (1 / s) (-1 / s) ?_ fun x y => ?_
  · rw [show (a / s : ℚ) * (-1 / s) - b / s * (1 / s) = -(1 / s) by
      field_simp; rw [hab']; ring]
    simpa using hs'
  · push_cast
    field_simp
    rw [hab']
    ring

section Prime

variable {p : ℕ} [hp : Fact p.Prime]

/-- An integer with all prime factors smaller than `p`. -/
abbrev IsSmall (p : ℕ) (v : ℤ) : Prop :=
  v.natAbs ∈ Nat.smoothNumbers p

/-- The weights `p r`. -/
abbrev scaled (p : ℕ) (R : Multiset ℕ) : Multiset ℤ :=
  R.map fun r : ℕ => (p : ℤ) * r

omit hp in
theorem IsSmall.mul {v w : ℤ} (hv : IsSmall p v) (hw : IsSmall p w) : IsSmall p (v * w) := by
  unfold IsSmall
  rw [Int.natAbs_mul]
  exact Nat.mul_mem_smoothNumbers hv hw

omit hp in
theorem IsSmall.ne_zero {v : ℤ} (hv : IsSmall p v) : v ≠ 0 :=
  Int.natAbs_ne_zero.1 (Nat.ne_zero_of_mem_smoothNumbers hv)

omit hp in
theorem IsSmall.neg {v : ℤ} (hv : IsSmall p v) : IsSmall p (-v) := by
  unfold IsSmall
  rwa [Int.natAbs_neg]

theorem IsSmall.cast_ne_zero {v : ℤ} (hv : IsSmall p v) : (v : ZMod p) ≠ 0 := fun h => by
  rw [ZMod.intCast_zmod_eq_zero_iff_dvd, Int.natCast_dvd] at h
  exact lt_irrefl p (Nat.mem_smoothNumbers'.1 hv p hp.out h)

omit hp in
theorem isSmall_of_lt {v : ℤ} (hv : v ≠ 0) (hlt : v.natAbs < p) : IsSmall p v :=
  Nat.mem_smoothNumbers_of_lt (Int.natAbs_pos.2 hv) hlt

/-- Multiples of `p` by congruent small integers differ by small weights. -/
theorem IsOpposite.move {v w d : ℤ} {m : Multiset ℤ} (hv : IsSmall p v) (hw : IsSmall p w)
    (hd : IsSmall p d) (hvw : v - w = p * d) (h : IsOpposite L ((p : ℤ) * v ::ₘ m)) :
    ∃ u : Multiset ℤ, (∀ a ∈ u, IsSmall p a) ∧ IsOpposite L ((p : ℤ) * w ::ₘ (u + m)) := by
  have hp0 : (p : ℤ) ≠ 0 := Int.natCast_ne_zero.2 hp.out.ne_zero
  have hp' : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.2 hp.out.ne_zero
  have h1 := h.add_pair (-d)
  rw [neg_neg] at h1
  have h2 := h1.change_one (c := -((p : ℤ) ^ 2 * d)) (1 / p) (by simpa using hp')
    (by push_cast; field_simp)
  rw [Multiset.cons_swap d, Multiset.cons_swap _ ((p : ℤ) * v)] at h2
  have h3 := h2.merge (s := (p : ℤ) * w) (mul_ne_zero hp0 hw.ne_zero)
    (by linear_combination (p : ℤ) * hvw)
  rw [Multiset.cons_swap] at h3
  have h4 := h3.change_one (c := -(v * w * d)) ((p : ℚ) ^ 2) (pow_ne_zero 2 hp')
    (by push_cast; ring)
  refine ⟨{-(v * w * d), d}, ?_, ?_⟩
  · intro a ha
    rcases Multiset.mem_cons.1 ha with rfl | ha
    · exact ((hv.mul hw).mul hd).neg
    · rwa [Multiset.mem_singleton.1 ha]
  · rw [Multiset.cons_swap] at h4
    simpa using h4

/-- A small multiple of `p` is congruent to a standard one up to small weights. -/
theorem IsOpposite.exists_standard (v : ℤ) : ∀ m : Multiset ℤ, IsSmall p v →
    IsOpposite L ((p : ℤ) * v ::ₘ m) → ∃ r : ℕ, 0 < r ∧ r < p ∧ (r : ZMod p) = v ∧
      ∃ u : Multiset ℤ, (∀ a ∈ u, IsSmall p a) ∧
        IsOpposite L ((p : ℤ) * r ::ₘ (u + m)) := by
  induction k : v.natAbs using Nat.strong_induction_on generalizing v with
  | _ k ih =>
  intro m hv h
  subst k
  have hp1 := hp.out.one_lt
  by_cases hlt : v.natAbs < p
  · rcases lt_or_gt_of_ne hv.ne_zero with hneg | hpos
    · obtain ⟨u, hu, h'⟩ := h.move (w := v + p) (d := -1) hv
        (isSmall_of_lt (by omega) (by omega)) (isSmall_of_lt (by omega) (by simpa using hp1))
        (by ring)
      lift v + p to ℕ using (by omega) with r hr
      exact ⟨r, by omega, by omega, by
        rw [← Int.cast_natCast (R := ZMod p), hr]; simp, u, hu, h'⟩
    · lift v to ℕ using hpos.le with r hr
      exact ⟨r, by omega, by omega, by simp, 0, by simp, by simpa using h⟩
  · push Not at hlt
    set N := v.natAbs
    -- two factors smaller than `p` with product at least `p`
    obtain ⟨d, q, hd, hq, hdq, hdvd⟩ : ∃ d q : ℕ, d < p ∧ q < p ∧ p ≤ d * q ∧ d * q ∣ N := by
      let s := N.divisors.filter (· < p)
      have hN0 : N ≠ 0 := Int.natAbs_ne_zero.2 hv.ne_zero
      have hs : s.Nonempty := ⟨1, by simp [s, hN0, hp1]⟩
      obtain ⟨hd, hdlt⟩ := Finset.mem_filter.1 (s.max'_mem hs)
      set d := s.max' hs
      obtain ⟨c, hc⟩ := Nat.dvd_of_mem_divisors hd
      have hc1 : c ≠ 1 := fun h1 => by rw [h1, mul_one] at hc; omega
      obtain ⟨q, hq, hqc⟩ := Nat.exists_prime_and_dvd hc1
      have hdq : d * q ∣ N := hc ▸ Nat.mul_dvd_mul_left d hqc
      refine ⟨d, q, hdlt, Nat.mem_smoothNumbers'.1 hv q hq ((dvd_mul_left q d).trans hdq), ?_,
        hdq⟩
      by_contra hlt'
      have := s.le_max' (d * q)
        (Finset.mem_filter.2 ⟨Nat.mem_divisors.2 ⟨hdq, hN0⟩, not_le.1 hlt'⟩)
      have hd0 : 0 < d := Nat.pos_of_mem_divisors hd
      nlinarith [hq.two_le]
    obtain ⟨k, hk⟩ : ((d * q : ℕ) : ℤ) ∣ v := Int.natCast_dvd.2 hdvd
    have hr0 : d * q % p ≠ 0 := fun h0 => by
      rcases hp.out.dvd_mul.1 (Nat.dvd_of_mod_eq_zero h0) with h1 | h1
      · rcases Nat.eq_zero_of_dvd_of_lt h1 hd with rfl
        simp at hdq; omega
      · rcases Nat.eq_zero_of_dvd_of_lt h1 hq with rfl
        simp at hdq; omega
    have hrlt : d * q % p < p := Nat.mod_lt _ hp.out.pos
    have hq0 : d * q / p ≠ 0 := by
      have := Nat.div_pos hdq hp.out.pos
      omega
    have hqlt : d * q / p < p := Nat.div_lt_of_lt_mul (Nat.mul_lt_mul'' hd hq)
    have hksmall : IsSmall p k :=
      Nat.mem_smoothNumbers_of_dvd hv (Int.natAbs_dvd_natAbs.2 ⟨_, hk.trans (mul_comm _ _)⟩)
    have hdiv : ((d * q : ℕ) : ℤ) = p * (d * q / p : ℕ) + (d * q % p : ℕ) := by
      exact_mod_cast (Nat.div_add_mod (d * q) p).symm
    have hwsmall : IsSmall p (k * (d * q % p : ℕ)) :=
      hksmall.mul (isSmall_of_lt (by omega) (by omega))
    obtain ⟨u, hu, h'⟩ := h.move (d := k * (d * q / p : ℕ)) hv hwsmall
      (hksmall.mul (isSmall_of_lt (Int.natCast_ne_zero.2 hq0) (by rwa [Int.natAbs_natCast])))
      (by rw [hk, hdiv]; ring)
    have hsmaller : (k * ((d * q % p : ℕ) : ℤ)).natAbs < N := by
      have hkpos : 0 < k.natAbs := Int.natAbs_pos.2 hksmall.ne_zero
      simp only [N, hk, Int.natAbs_mul, Int.natAbs_natCast]
      nlinarith
    obtain ⟨r, hr, hrp, hrw, u', hu', h''⟩ := ih _ hsmaller _ rfl _ hwsmall h'
    refine ⟨r, hr, hrp, ?_, u' + u, fun a ha => ?_, by rwa [add_assoc]⟩
    · rw [hrw, hk, hdiv]
      push_cast [ZMod.natCast_self]
      ring
    · exact (Multiset.mem_add.1 ha).elim (hu' a) (hu a)

/-- Standard weights with sum zero modulo `p` can be replaced by fewer ones. -/
theorem IsOpposite.exists_fewer (Z : Multiset ℕ) : ∀ (O : Multiset ℕ) (u : Multiset ℤ), Z ≠ 0 →
    (∀ r ∈ Z + O, 0 < r ∧ r < p) → (∀ a ∈ u, IsSmall p a) → (Z.sum : ZMod p) = 0 →
    IsOpposite L (scaled p (Z + O) + u) →
    ∃ R u', Multiset.card R < Multiset.card (Z + O) ∧ (∀ r ∈ R, 0 < r ∧ r < p) ∧
      (∀ a ∈ u', IsSmall p a) ∧ IsOpposite L (scaled p R + u') := by
  induction k : Multiset.card Z using Nat.strong_induction_on generalizing Z with
  | _ k ih =>
  intro O u hZ hR hu hsum h
  subst k
  have hp0 : (p : ℤ) ≠ 0 := Int.natCast_ne_zero.2 hp.out.ne_zero
  obtain ⟨a, ha⟩ := Multiset.exists_mem_of_ne_zero hZ
  obtain ⟨Z₁, rfl⟩ := Multiset.exists_cons_of_mem ha
  obtain ⟨har, hap⟩ := hR a (by simp)
  rcases Multiset.empty_or_exists_mem Z₁ with rfl | ⟨b, hb⟩
  · simp only [Multiset.sum_cons, Multiset.sum_zero, add_zero, ZMod.natCast_eq_zero_iff] at hsum
    exact absurd (Nat.le_of_dvd har hsum) (not_le.2 hap)
  obtain ⟨Z₂, rfl⟩ := Multiset.exists_cons_of_mem hb
  obtain ⟨hbr, hbp⟩ := hR b (by simp)
  simp only [scaled, Multiset.cons_add, Multiset.map_cons] at h
  rw [Multiset.cons_swap] at h
  have hasmall : IsSmall p (a : ℤ) := isSmall_of_lt (by omega) (by omega)
  have hone : IsSmall p (1 : ℤ) := isSmall_of_lt one_ne_zero (by simpa using hp.out.one_lt)
  obtain ⟨u', hu', h'⟩ := h.move (w := (b : ℤ) - p) (d := 1)
    (isSmall_of_lt (by omega) (by omega)) (isSmall_of_lt (by omega) (by omega)) hone (by ring)
  rw [Multiset.add_cons, Multiset.cons_swap] at h'
  by_cases hab : a + b = p
  · rw [show (p : ℤ) * ((b : ℤ) - p) = -((p : ℤ) * a) by rw [← hab]; push_cast; ring] at h'
    have h2 := h'.remove_pair (mul_ne_zero hp0 hasmall.ne_zero)
    refine ⟨Z₂ + O, u' + u, by simp, fun r hr => hR r (by simp [hr]), fun v hv => ?_, ?_⟩
    · exact (Multiset.mem_add.1 hv).elim (hu' v) (hu v)
    · rwa [add_left_comm]
  · set s : ℤ := (a : ℤ) + b - p with hs
    have hssmall : IsSmall p s := isSmall_of_lt (by omega) (by omega)
    have hbsmall : IsSmall p ((b : ℤ) - p) := isSmall_of_lt (by omega) (by omega)
    have h2 := h'.merge (s := (p : ℤ) * s) (mul_ne_zero hp0 hssmall.ne_zero) (by rw [hs]; ring)
    rw [Multiset.cons_swap] at h2
    have h3 := h2.change_one (c := (p : ℤ) * (a * (b - p) * s)) (p : ℚ)
      (Nat.cast_ne_zero.2 hp.out.ne_zero) (by push_cast; ring)
    obtain ⟨r₂, hr₂, hr₂p, -, u₂, hu₂, h4⟩ :=
      h3.exists_standard _ _ ((hasmall.mul hbsmall).mul hssmall)
    rw [Multiset.add_cons, Multiset.cons_swap] at h4
    obtain ⟨r₁, hr₁, hr₁p, hr₁s, u₁, hu₁, h5⟩ := h4.exists_standard _ _ hssmall
    obtain ⟨R, u'', hcard, hR', hu'', h6⟩ := ih (Multiset.card (r₁ ::ₘ Z₂)) (by simp) _ rfl
      (r₂ ::ₘ O) (u₁ + (u₂ + (u' + u))) (Multiset.cons_ne_zero)
      (fun r hr => by
        simp only [Multiset.cons_add, Multiset.add_cons, Multiset.mem_cons] at hr
        rcases hr with rfl | rfl | hr
        exacts [⟨hr₂, hr₂p⟩, ⟨hr₁, hr₁p⟩, hR r (by simp [hr])])
      (fun v hv => by
        simp only [Multiset.mem_add] at hv
        rcases hv with hv | hv | hv | hv
        exacts [hu₁ v hv, hu₂ v hv, hu' v hv, hu v hv])
      (by
        simp only [Multiset.sum_cons, Nat.cast_add] at hsum ⊢
        simp only [hr₁s, hs, Int.cast_sub, Int.cast_add, Int.cast_natCast, ZMod.natCast_self,
          sub_zero]
        linear_combination hsum)
      (by
        simp only [scaled, Multiset.cons_add, Multiset.add_cons, Multiset.map_cons] at h5 ⊢
        rw [Multiset.cons_swap]
        convert h5 using 3
        abel)
    exact ⟨R, u'', by simp at hcard ⊢; omega, hR', hu'', h6⟩

/-- Weights `p r` opposite to a unimodular matrix up to small weights carry a vector which is
isotropic modulo `p`. -/
theorem IsOpposite.exists_isotropic_pairs (hL : L.IsSymm) (hdet : IsUnit L.det) {R : Multiset ℕ}
    (hR0 : R ≠ 0) {u : Multiset ℤ} (hu : ∀ a ∈ u, IsSmall p a)
    (h : IsOpposite L (scaled p R + u)) :
    ∃ P : Multiset (ℕ × ℕ), P ≠ 0 ∧ P.map Prod.fst ≤ R ∧ (∀ x ∈ P, 0 < x.2 ∧ x.2 < p) ∧
      (((P.map fun x => x.1 * x.2 ^ 2).sum : ℕ) : ZMod p) = 0 := by
  obtain ⟨l, hl, hmet⟩ := h
  have hp0 : (p : ℤ) ≠ 0 := Int.natCast_ne_zero.2 hp.out.ne_zero
  -- the weights divisible by `p` are those of `R`
  let g : Fin l.length → ℕ := fun i => (l.get i / p).natAbs
  have hlR : ∀ i, (p : ℤ) ∣ l.get i → l.get i = p * g i := fun i hi => by
    have hmem : l.get i ∈ scaled p R + u := hl ▸ Multiset.mem_coe.2 (List.get_mem l i)
    rcases Multiset.mem_add.1 hmem with hm | hm
    · obtain ⟨r, -, hr⟩ := Multiset.mem_map.1 hm
      simp only [g, ← hr, Int.mul_ediv_cancel_left _ hp0, Int.natAbs_natCast]
    · exact absurd ((ZMod.intCast_zmod_eq_zero_iff_dvd _ p).2 hi) (hu _ hm).cast_ne_zero
  have hRg : R = ((Finset.univ.val.map l.get).filter ((p : ℤ) ∣ ·)).map
      fun a : ℤ => (a / (p : ℤ)).natAbs := by
    rw [show Finset.univ.val.map l.get = (l : Multiset ℤ) by
      simp [Fin.univ_def, List.map_get_finRange], hl, Multiset.filter_add]
    rw [Multiset.filter_eq_self.2 fun a ha => by
        obtain ⟨r, -, rfl⟩ := Multiset.mem_map.1 ha
        exact dvd_mul_right _ _,
      Multiset.filter_eq_nil.2 fun a ha hd =>
        (hu a ha).cast_ne_zero ((ZMod.intCast_zmod_eq_zero_iff_dvd a p).2 hd), add_zero,
      Multiset.map_map]
    exact (Multiset.map_id' R).symm.trans (Multiset.map_congr rfl fun r _ => by
      simp [Int.mul_ediv_cancel_left _ hp0])
  obtain ⟨i₀, hi₀⟩ : ∃ i, (p : ℤ) ∣ l.get i := by
    obtain ⟨r, hr⟩ := Multiset.exists_mem_of_ne_zero hR0
    have hmem : (p : ℤ) * r ∈ (l : Multiset ℤ) :=
      hl ▸ Multiset.mem_add.2 (Or.inl (Multiset.mem_map.2 ⟨r, hr, rfl⟩))
    obtain ⟨i, hi⟩ := List.get_of_mem (Multiset.mem_coe.1 hmem)
    exact ⟨i, hi ▸ dvd_mul_right _ _⟩
  set φ := Int.castRingHom (ZMod p)
  have hker : (sumMatrix L l).map φ *ᵥ Sum.elim 0 (Pi.single i₀ 1) = 0 := by
    ext (i | i)
    · simp [fromBlocks_map]
    · have h0 : φ (l.get i₀) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).2 hi₀
      rcases eq_or_ne i i₀ with rfl | hne
      · simpa [fromBlocks_map, fromBlocks_mulVec, diagonal_map, mulVec_diagonal, φ] using h0
      · simp [fromBlocks_map, diagonal_map, hne]
  obtain ⟨x, hx, ⟨j, hj⟩, hrad⟩ := hmet.exists_isotropic_radical
    (hL.fromBlocks Matrix.transpose_zero (Matrix.isSymm_diagonal _))
    (k := Sum.elim 0 (Pi.single i₀ 1)) (fun h0 => by simpa using congrFun h0 (.inr i₀)) hker
  set y := x ∘ Sum.inl
  set z := x ∘ Sum.inr
  -- the part on `L` is divisible by `p`
  have hy : ∀ i, (p : ℤ) ∣ y i := by
    have h0 : L.map φ *ᵥ (φ ∘ y) = 0 := funext fun i => by
      have h1 := hrad (.inl i)
      simp only [sumMatrix, fromBlocks_mulVec, Sum.elim_inl, zero_mulVec, add_zero] at h1
      exact (φ.map_mulVec L y i).symm.trans h1
    have hu' : IsUnit (L.map φ).det := by
      rw [← RingHom.mapMatrix_apply, ← RingHom.map_det]
      exact hdet.map φ
    have h2 := Matrix.eq_zero_of_mulVec_eq_zero hu'.ne_zero h0
    exact fun i => (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).1 (congrFun h2 i)
  -- so are the coordinates at the small weights
  have hz : ∀ i, ¬(p : ℤ) ∣ z i → (p : ℤ) ∣ l.get i := fun i hi => by
    have h1 := hrad (.inr i)
    simp only [sumMatrix, fromBlocks_mulVec, Sum.elim_inr, zero_mulVec, zero_add,
      mulVec_diagonal] at h1
    rw [ZMod.intCast_zmod_eq_zero_iff_dvd] at h1
    exact ((Nat.prime_iff_prime_int.1 hp.out).dvd_or_dvd h1).resolve_right hi
  let I := Finset.univ.filter fun i => ¬(p : ℤ) ∣ z i
  let c : Fin l.length → ℕ := fun i => ((z i : ZMod p)).val
  refine ⟨I.val.map fun i => (g i, c i), ?_, ?_, ?_, ?_⟩
  · rw [Ne, Multiset.map_eq_zero, Finset.val_eq_zero, Finset.filter_eq_empty_iff]
    intro hall
    cases j with
    | inl i => exact hj ((ZMod.intCast_zmod_eq_zero_iff_dvd _ p).2 (hy i))
    | inr i => exact hj ((ZMod.intCast_zmod_eq_zero_iff_dvd _ p).2
        (not_not.1 (hall (Finset.mem_univ i))))
  · rw [hRg, Multiset.filter_map, Multiset.map_map, Multiset.map_map]
    refine Multiset.map_le_map ?_
    exact Multiset.monotone_filter_right _ fun i hi => hz i hi
  · intro q hq
    obtain ⟨i, hi, rfl⟩ := Multiset.mem_map.1 hq
    have hne : (z i : ZMod p) ≠ 0 := fun h0 =>
      (Finset.mem_filter.1 (show i ∈ I from hi)).2
        ((ZMod.intCast_zmod_eq_zero_iff_dvd _ p).1 h0)
    exact ⟨Nat.pos_of_ne_zero fun h0 => hne ((ZMod.val_eq_zero _).1 h0), ZMod.val_lt _⟩
  · rw [Multiset.map_map]
    have hval : x ⬝ᵥ sumMatrix L l *ᵥ x = y ⬝ᵥ L *ᵥ y + ∑ i, l.get i * z i ^ 2 := by
      simp only [sumMatrix, fromBlocks_mulVec, dotProduct, Fintype.sum_sum_type, Sum.elim_inl,
        Sum.elim_inr, zero_mulVec, add_zero, zero_add, mulVec_diagonal, y, z, Function.comp_apply]
      congr 1
      exact Finset.sum_congr rfl fun i _ => by ring
    have hL2 : (p : ℤ) ^ 2 ∣ y ⬝ᵥ L *ᵥ y := by
      simp only [dotProduct, mulVec, Finset.mul_sum]
      refine Finset.dvd_sum fun i _ => Finset.dvd_sum fun i' _ => ?_
      rw [pow_two, mul_left_comm]
      exact dvd_mul_of_dvd_right (mul_dvd_mul (hy i) (hy i')) _
    have hrest : (p : ℤ) ^ 2 ∣ ∑ i ∈ Finset.univ.filter (fun i => ¬¬(p : ℤ) ∣ z i),
        l.get i * z i ^ 2 := Finset.dvd_sum fun i hi =>
      dvd_mul_of_dvd_right (pow_dvd_pow_of_dvd (not_not.1 (Finset.mem_filter.1 hi).2) 2) _
    have hsum : ∑ i ∈ I, l.get i * z i ^ 2 = p * ∑ i ∈ I, (g i : ℤ) * z i ^ 2 := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i hi => ?_
      rw [hlR i (hz i (Finset.mem_filter.1 hi).2), mul_assoc]
    have hdvd : (p : ℤ) ^ 2 ∣ p * ∑ i ∈ I, (g i : ℤ) * z i ^ 2 := by
      have h0 := hval.symm.trans hx
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i => ¬(p : ℤ) ∣ z i)] at h0
      rw [← hsum, show ∑ i ∈ I, l.get i * z i ^ 2 = -(y ⬝ᵥ L *ᵥ y) -
        ∑ i ∈ Finset.univ.filter (fun i => ¬¬(p : ℤ) ∣ z i), l.get i * z i ^ 2 by
          linear_combination h0]
      exact dvd_sub (dvd_neg.2 hL2) hrest
    rw [pow_two, mul_dvd_mul_iff_left hp0, ← ZMod.intCast_zmod_eq_zero_iff_dvd] at hdvd
    push_cast at hdvd
    rw [Nat.cast_multiset_sum, Multiset.map_map]
    refine Eq.trans ?_ hdvd
    rw [Finset.sum_eq_multiset_sum]
    refine congrArg Multiset.sum (Multiset.map_congr rfl fun i _ => ?_)
    simp only [Function.comp_apply, c, Nat.cast_mul, Nat.cast_pow, ZMod.natCast_zmod_val]

/-- An isotropic vector modulo `p` gives standard weights with sum zero. -/
theorem IsOpposite.exists_sum_eq (P : Multiset (ℕ × ℕ)) :
    ∀ (O : Multiset ℕ) (u : Multiset ℤ),
      (∀ x ∈ P, (0 < x.1 ∧ x.1 < p) ∧ 0 < x.2 ∧ x.2 < p) → (∀ a ∈ u, IsSmall p a) →
      IsOpposite L (scaled p (P.map Prod.fst + O) + u) →
      ∃ Z u', Multiset.card Z = Multiset.card P ∧ (∀ r ∈ Z, 0 < r ∧ r < p) ∧
        (∀ a ∈ u', IsSmall p a) ∧
        (Z.sum : ZMod p) = (((P.map fun x => x.1 * x.2 ^ 2).sum : ℕ) : ZMod p) ∧
        IsOpposite L (scaled p (Z + O) + u') := by
  induction P using Multiset.induction_on with
  | empty => exact fun O u _ hu h => ⟨0, u, rfl, by simp, hu, by simp, by simpa using h⟩
  | cons x P ih =>
    intro O u hP hu h
    obtain ⟨r, c⟩ := x
    obtain ⟨⟨hr, hrp⟩, hc, hcp⟩ := hP (r, c) (Multiset.mem_cons_self _ _)
    rw [Multiset.map_cons, Multiset.cons_add, ← Multiset.add_cons] at h
    obtain ⟨Z, u', hcard, hZ, hu', hsum, h'⟩ :=
      ih (r ::ₘ O) u (fun y hy => hP y (Multiset.mem_cons_of_mem hy)) hu h
    simp only [scaled, Multiset.add_cons, Multiset.map_cons, Multiset.cons_add] at h'
    have hc0 : (c : ℚ) ≠ 0 := Nat.cast_ne_zero.2 hc.ne'
    have h2 := h'.change_one (c := (p : ℤ) * (r * (c * c))) (1 / c) (by simpa using hc0)
      (by push_cast; field_simp)
    obtain ⟨r', hr', hr'p, hr's, u₁, hu₁, h3⟩ := h2.exists_standard _ _
      ((isSmall_of_lt (by omega) (by omega)).mul
        ((isSmall_of_lt (by omega) (by omega)).mul (isSmall_of_lt (by omega) (by omega))))
    refine ⟨r' ::ₘ Z, u₁ + u', by simp [hcard], fun q hq => ?_, fun a ha => ?_, ?_, ?_⟩
    · rcases Multiset.mem_cons.1 hq with rfl | hq
      exacts [⟨hr', hr'p⟩, hZ q hq]
    · exact (Multiset.mem_add.1 ha).elim (hu₁ a) (hu' a)
    · simp only [Multiset.sum_cons, Multiset.map_cons, Nat.cast_add, hr's, hsum]
      push_cast
      ring
    · simp only [scaled, Multiset.cons_add, Multiset.map_cons]
      rwa [add_left_comm] at h3

/-- All weights divisible by `p` can be removed. -/
theorem IsOpposite.exists_small (hL : L.IsSymm) (hdet : IsUnit L.det) (R : Multiset ℕ) :
    ∀ u : Multiset ℤ, (∀ r ∈ R, 0 < r ∧ r < p) → (∀ a ∈ u, IsSmall p a) →
      IsOpposite L (scaled p R + u) →
      ∃ u' : Multiset ℤ, (∀ a ∈ u', IsSmall p a) ∧ IsOpposite L u' := by
  induction k : Multiset.card R using Nat.strong_induction_on generalizing R with
  | _ k ih =>
  intro u hR hu h
  subst k
  rcases eq_or_ne R 0 with rfl | hR0
  · exact ⟨u, hu, by simpa [scaled] using h⟩
  obtain ⟨P, hP0, hPR, hP, hsum⟩ := h.exists_isotropic_pairs hL hdet hR0 hu
  obtain ⟨O, rfl⟩ := Multiset.le_iff_exists_add.1 hPR
  obtain ⟨Z, u₁, hcard, hZ, hu₁, hZsum, h1⟩ := h.exists_sum_eq P O u (fun x hx =>
    ⟨hR x.1 (Multiset.mem_add.2 (Or.inl (Multiset.mem_map_of_mem _ hx))), hP x hx⟩) hu
  obtain ⟨R', u₂, hlt, hR', hu₂, h2⟩ := h1.exists_fewer Z O u₁
    (by rw [← Multiset.card_pos, hcard, Multiset.card_pos]; exact hP0)
    (fun r hr => (Multiset.mem_add.1 hr).elim (hZ r) fun hr => hR r (Multiset.mem_add.2 (Or.inr hr)))
    hu₁ (hZsum.trans hsum)
  exact ih _ (by simpa [hcard] using hlt) R' rfl u₂ hR' hu₂ h2

/-- A weight with prime factors at most `p` is a standard one or a small one, up to small
weights. -/
theorem IsOpposite.exists_split (a : ℤ) : ∀ m : Multiset ℤ, IsSmall (p + 1) a →
    IsOpposite L (a ::ₘ m) → ∃ R u, (∀ r ∈ R, 0 < r ∧ r < p) ∧ (∀ b ∈ u, IsSmall p b) ∧
      IsOpposite L (scaled p R + u + m) := by
  induction k : a.natAbs using Nat.strong_induction_on generalizing a with
  | _ k ih =>
  intro m ha h
  subst k
  have hsmall : ∀ b : ℤ, b ∣ a → ¬(p : ℤ) ∣ b → IsSmall p b := fun b hb hnd =>
    Nat.mem_smoothNumbers'.2 fun q hq hqb => by
      have hlt := Nat.mem_smoothNumbers'.1 ha q hq (hqb.trans (Int.natAbs_dvd_natAbs.2 hb))
      have hne : q ≠ p := fun he => hnd (Int.natCast_dvd.2 (he ▸ hqb))
      omega
  by_cases hpa : (p : ℤ) ∣ a
  · obtain ⟨b, rfl⟩ := hpa
    by_cases hpb : (p : ℤ) ∣ b
    · obtain ⟨c, rfl⟩ := hpb
      have h' := h.change_one (c := c) (p : ℚ) (Nat.cast_ne_zero.2 hp.out.ne_zero)
        (by push_cast; ring)
      refine ih _ ?_ c rfl m (Nat.mem_smoothNumbers_of_dvd ha
        (Int.natAbs_dvd_natAbs.2 (dvd_mul_of_dvd_right (dvd_mul_left _ _) _))) h'
      simp only [Int.natAbs_mul, Int.natAbs_natCast]
      have hc : 0 < c.natAbs := Int.natAbs_pos.2 fun h0 =>
        Nat.ne_zero_of_mem_smoothNumbers ha (by simp [h0])
      nlinarith [hp.out.two_le, Nat.mul_le_mul_right c.natAbs hp.out.two_le]
    · obtain ⟨r, hr, hrp, -, u, hu, h'⟩ := h.exists_standard b m (hsmall b (dvd_mul_left _ _) hpb)
      exact ⟨{r}, u, by simpa using ⟨hr, hrp⟩, hu, by simpa [scaled] using h'⟩
  · exact ⟨0, {a}, by simp, by simpa using hsmall a dvd_rfl hpa, by simpa [scaled] using h⟩

/-- Weights with prime factors at most `p` can be replaced by small ones. -/
theorem IsOpposite.exists_small_of_succ (hL : L.IsSymm) (hdet : IsUnit L.det) {m : Multiset ℤ}
    (hm : ∀ a ∈ m, IsSmall (p + 1) a) (h : IsOpposite L m) :
    ∃ u : Multiset ℤ, (∀ a ∈ u, IsSmall p a) ∧ IsOpposite L u := by
  suffices hsuff : ∀ (m : Multiset ℤ) (R : Multiset ℕ) (u : Multiset ℤ),
      (∀ a ∈ m, IsSmall (p + 1) a) → (∀ r ∈ R, 0 < r ∧ r < p) → (∀ a ∈ u, IsSmall p a) →
      IsOpposite L (scaled p R + u + m) →
      ∃ u' : Multiset ℤ, (∀ a ∈ u', IsSmall p a) ∧ IsOpposite L u' from
    hsuff m 0 0 hm (by simp) (by simp) (by simpa [scaled] using h)
  clear hm h m
  intro m
  induction m using Multiset.induction_on with
  | empty => exact fun R u _ hR hu h => IsOpposite.exists_small hL hdet R u hR hu (by simpa using h)
  | cons a m ih =>
    intro R u hm hR hu h
    rw [Multiset.add_cons] at h
    obtain ⟨R₁, u₁, hR₁, hu₁, h'⟩ := h.exists_split a _ (hm a (Multiset.mem_cons_self _ _))
    refine ih (R₁ + R) (u₁ + u) (fun b hb => hm b (Multiset.mem_cons_of_mem hb))
      (fun r hr => (Multiset.mem_add.1 hr).elim (hR₁ r) (hR r))
      (fun b hb => (Multiset.mem_add.1 hb).elim (hu₁ b) (hu b)) ?_
    simp only [scaled, Multiset.map_add]
    convert h' using 1
    abel

end Prime

/-- A list of nonzero integers is opposite to a nonsingular symmetric matrix. -/
theorem exists_isOpposite (hL : L.IsSymm) (hdet : L.det ≠ 0) :
    ∃ m : Multiset ℤ, (∀ a ∈ m, a ≠ 0) ∧ IsOpposite L m := by
  set M := L.map (Int.cast : ℤ → ℚ)
  set B := Matrix.toBilin' M
  have hB : ∀ x y, B x y = x ⬝ᵥ M *ᵥ y := fun x y => Matrix.toBilin'_apply' M x y
  have hBs : LinearMap.IsSymm B := ⟨fun x y => by
    simp only [RingHom.id_apply, hB]
    rw [dotProduct_mulVec, ← mulVec_transpose, (hL.map _).eq, dotProduct_comm]⟩
  have : Invertible (2 : ℚ) := invertibleOfNonzero two_ne_zero
  obtain ⟨b, hb⟩ := LinearMap.BilinForm.exists_orthogonal_basis hBs
  have hdet' : M.det ≠ 0 := by
    rw [show M.det = (L.det : ℚ) from ((Int.castRingHom ℚ).map_det L).symm]
    exact Int.cast_ne_zero.2 hdet
  have hne : ∀ i, B (b i) (b i) ≠ 0 :=
    hb.not_isOrtho_basis_self_of_separatingLeft
      (LinearMap.BilinForm.nondegenerate_toBilin'_iff_det_ne_zero.2 hdet').1
  clear_value B
  let a : Fin (finrank ℚ (Fin n → ℚ)) → ℚ := fun i => -B (b i) (b i)
  let l : List ℤ := List.ofFn fun i => (a i).num * (a i).den
  let σ : Fin l.length ≃ Fin (finrank ℚ (Fin n → ℚ)) := finCongr List.length_ofFn
  have hl : ∀ i, l.get i = (a (σ i)).num * (a (σ i)).den := fun i => by simp [l, σ]; rfl
  refine ⟨(l : Multiset ℤ), fun v hv => ?_, isOpposite_coe.2 ?_⟩
  · obtain ⟨i, rfl⟩ := List.mem_ofFn.1 (Multiset.mem_coe.1 hv)
    exact mul_ne_zero (Rat.num_ne_zero.2 (neg_ne_zero.2 (hne i)))
      (Int.natCast_ne_zero.2 (a i).den_nz)
  let f : (Fin l.length → ℚ) →ₗ[ℚ] (Fin n → ℚ) :=
    { toFun := fun y => ∑ i, (y i * (a (σ i)).den) • b (σ i)
      map_add' := fun y z => by simp [add_mul, add_smul, Finset.sum_add_distrib]
      map_smul' := fun t y => by simp [Finset.smul_sum, smul_smul, mul_assoc] }
  let Γ : (Fin l.length → ℚ) →ₗ[ℚ] (Fin n ⊕ Fin l.length → ℚ) :=
    { toFun := fun y => Sum.elim (f y) y
      map_add' := fun y z => by
        rw [map_add]
        exact funext (Sum.rec (fun _ => rfl) fun _ => rfl)
      map_smul' := fun t y => by
        rw [map_smul]
        exact funext (Sum.rec (fun _ => rfl) fun _ => rfl) }
  refine ⟨LinearMap.range Γ, ?_, ?_⟩
  · have hΓ : Function.Injective Γ := fun y z h => funext fun i => congrFun h (.inr i)
    rw [LinearMap.finrank_range_of_inj hΓ]
    simp [l, two_mul]
  · rintro _ ⟨y, rfl⟩
    rw [value_sumMatrix, show Γ y ∘ Sum.inl = f y from rfl, show Γ y ∘ Sum.inr = y from rfl,
      ← hB, squareSum]
    have hf : B (f y) (f y) = ∑ i, (y i * (a (σ i)).den) ^ 2 * B (b (σ i)) (b (σ i)) := by
      rw [show f y = ∑ i, (y i * ((a (σ i)).den : ℚ)) • b (σ i) from rfl]
      simp only [map_sum, LinearMap.sum_apply, map_smul, LinearMap.smul_apply, smul_eq_mul]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.sum_eq_single i fun j _ hj => by
        simp [hb fun h => hj (σ.injective h)]]
      · ring
      · simp
    rw [hf, ← Finset.sum_add_distrib]
    refine Finset.sum_eq_zero fun i _ => ?_
    have h1 : ((a (σ i)).num : ℚ) = a (σ i) * (a (σ i)).den := (Rat.mul_den_eq_num _).symm
    rw [hl, Int.cast_mul, Int.cast_natCast, h1]
    simp only [a]
    ring

/-- A diagonal matrix of signs is opposite to a unimodular symmetric matrix. -/
theorem exists_isOpposite_signs (hL : L.IsSymm) (hdet : IsUnit L.det) :
    ∃ m : Multiset ℤ, (∀ a ∈ m, IsUnit a) ∧ IsOpposite L m := by
  obtain ⟨m, hm, h⟩ := exists_isOpposite hL hdet.ne_zero
  suffices hsuff : ∀ (N : ℕ) (m : Multiset ℤ), (∀ a ∈ m, IsSmall N a) → IsOpposite L m →
      ∃ u : Multiset ℤ, (∀ a ∈ u, IsUnit a) ∧ IsOpposite L u by
    refine hsuff ((m.map Int.natAbs).sum + 1) m (fun a ha => ?_) h
    exact Nat.mem_smoothNumbers_of_lt (Int.natAbs_pos.2 (hm a ha)) (Nat.lt_succ_of_le
      (Multiset.le_sum_of_mem (Multiset.mem_map_of_mem _ ha)))
  intro N
  induction N with
  | zero =>
    intro m hm h
    refine ⟨m, fun a ha => Int.isUnit_iff_natAbs_eq.2 ?_, h⟩
    simpa [IsSmall, Nat.smoothNumbers_zero] using hm a ha
  | succ N ih =>
    intro m hm h
    by_cases hN : N.Prime
    · have : Fact N.Prime := ⟨hN⟩
      obtain ⟨u, hu, hu'⟩ := h.exists_small_of_succ hL hdet hm
      exact ih u hu hu'
    · refine ih m (fun a ha => ?_) h
      simpa [IsSmall, Nat.smoothNumbers_succ hN] using hm a ha

section Metabolic

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {S : Matrix ι ι ℤ}

/-- A unimodular matrix with a saturated isotropic half is congruent to the standard matrix with
diagonal corner of zeros and ones. -/
theorem exists_standard_metabolic (hsymm : S.IsSymm) (hdet : IsUnit S.det) {r : ℕ}
    {B : Matrix ι (Fin r) ℤ} {C : Matrix (Fin r) ι ℤ} (hCB : C * B = 1)
    (hr : Fintype.card ι ≤ 2 * r) (hiso : Bᵀ * S * B = 0) :
    ∃ (c : Fin r → ℤ) (e : ι ≃ Fin r ⊕ Fin r) (P : Matrix (Fin r ⊕ Fin r) (Fin r ⊕ Fin r) ℤ),
      (∀ i, c i = 0 ∨ c i = 1) ∧
      Pᵀ * S.submatrix e.symm e.symm * P = fromBlocks 0 1 1 (diagonal c) := by
  obtain ⟨F₀, hSF⟩ : ∃ F₀ : Matrix ι (Fin r) ℤ, Bᵀ * S * F₀ = 1 := by
    refine ⟨S⁻¹ * Cᵀ, ?_⟩
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc S, Matrix.mul_nonsing_inv _ hdet, Matrix.one_mul,
      ← Matrix.transpose_mul, hCB, Matrix.transpose_one]
  set G := F₀ᵀ * S * F₀ with hGdef
  have hG : G.IsSymm := by simp [G, Matrix.IsSymm, Matrix.transpose_mul, hsymm.eq, Matrix.mul_assoc]
  -- subtract the upper triangular half of the corner
  let U : Matrix (Fin r) (Fin r) ℤ :=
    Matrix.of fun i j => if i < j then -G i j else if i = j then -(G i i / 2) else 0
  obtain ⟨F, hF⟩ : ∃ F, F = F₀ + B * U := ⟨_, rfl⟩
  let c : Fin r → ℤ := fun i => G i i % 2
  have hBF : Bᵀ * S * F = 1 := by
    rw [hF, Matrix.mul_add, hSF, ← Matrix.mul_assoc, hiso, Matrix.zero_mul, add_zero]
  have hFB : Fᵀ * S * B = 1 := by
    simpa [Matrix.transpose_mul, hsymm.eq, Matrix.mul_assoc] using congrArg Matrix.transpose hBF
  have hFF : Fᵀ * S * F = diagonal c := by
    have h1 : Fᵀ * S * F = G + U + Uᵀ := by
      calc Fᵀ * S * F = Fᵀ * S * F₀ + Fᵀ * S * B * U := by
            conv_lhs => arg 2; rw [hF]
            rw [Matrix.mul_add, ← Matrix.mul_assoc]
        _ = F₀ᵀ * S * F₀ + Uᵀ * (Bᵀ * S * F₀) + U := by
            rw [hFB, Matrix.one_mul, hF, Matrix.transpose_add, Matrix.add_mul, Matrix.add_mul,
              Matrix.transpose_mul]
            simp only [Matrix.mul_assoc]
        _ = G + U + Uᵀ := by
            rw [hSF, Matrix.mul_one, ← hGdef]
            abel
    ext i j
    rw [h1]
    have hs : G j i = G i j := hG.apply i j
    rcases lt_trichotomy i j with hij | hij | hij
    · simp [U, hij, hij.ne, hij.not_gt, hij.ne']
    · subst hij
      simp only [U, c, Matrix.add_apply, Matrix.transpose_apply, Matrix.of_apply, lt_irrefl,
        if_false, if_true, diagonal_apply_eq]
      omega
    · simp [U, hij, hij.ne', hij.not_gt, hs]
  let Q : Matrix ι (Fin r ⊕ Fin r) ℤ := Matrix.fromCols B F
  let H : Matrix (Fin r ⊕ Fin r) (Fin r ⊕ Fin r) ℤ := fromBlocks 0 1 1 (diagonal c)
  have hQ : Qᵀ * S * Q = H := by
    simp only [Q, H, transpose_fromCols, fromRows_mul, mul_fromCols, hiso, hBF, hFB, hFF,
      fromCols_fromRows_eq_fromBlocks]
  -- the two halves fill the lattice
  have hinj : Function.Injective Q.mulVecLin := by
    have hH : fromBlocks (-diagonal c) 1 1 0 * H = 1 := by
      simp [H, fromBlocks_multiply]
    refine Function.LeftInverse.injective (g := fun v => (fromBlocks (-diagonal c) 1 1 0 * Qᵀ * S) *ᵥ v)
      fun y => ?_
    simp only [mulVecLin_apply, mulVec_mulVec, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc Qᵀ, hQ, hH, one_mulVec]
  have hcard : Fintype.card ι = r + r := by
    have h1 := LinearMap.finrank_le_finrank_of_injective hinj
    simp only [Module.finrank_fintype_fun_eq_card, Fintype.card_sum, Fintype.card_fin] at h1
    omega
  let e : ι ≃ Fin r ⊕ Fin r :=
    (Fintype.equivFinOfCardEq hcard).trans finSumFinEquiv.symm
  refine ⟨c, e, Q.submatrix e.symm id, fun i => Int.emod_two_eq_zero_or_one _, ?_⟩
  rw [Matrix.transpose_submatrix, submatrix_mul_equiv, submatrix_mul_equiv, submatrix_id_id]
  exact hQ

end Metabolic

/-- Adding an identity block to a standard metabolic matrix gives a diagonal of signs. -/
theorem exists_diagonalizing {r : ℕ} (c : Fin r → ℤ) (hc : ∀ i, c i = 0 ∨ c i = 1) :
    ∃ P : Matrix ((Fin r ⊕ Fin r) ⊕ Fin r) ((Fin r ⊕ Fin r) ⊕ Fin r) ℤ,
      Pᵀ * fromBlocks (fromBlocks 0 1 1 (diagonal c)) 0 0 (diagonal fun _ => 1) * P =
        diagonal fun i => ((Sum.elim (fun _ => 1) (fun _ => -1) i : ℤˣ) : ℤ) := by
  let d : Fin r → ℤ := fun i => 1 - c i
  -- the columns are `(d, c, d)`, `(0, d, c - d)` and `(1, -1, d)`
  refine ⟨fromBlocks (fromBlocks (diagonal d) 0 (diagonal c) (diagonal d))
    (fromRows 1 (-1)) (fromCols (diagonal d) (diagonal fun i => c i - d i)) (diagonal d), ?_⟩
  ext ((i | i) | i) ((j | j) | j)
  all_goals
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Fintype.sum_sum_type, fromBlocks_apply₁₁,
      fromBlocks_apply₁₂, fromBlocks_apply₂₁, fromBlocks_apply₂₂, fromRows_apply_inl,
      fromRows_apply_inr, fromCols_apply_inl, fromCols_apply_inr, Matrix.neg_apply,
      Matrix.one_apply, Matrix.zero_apply, diagonal_apply, Sum.elim_inl, Sum.elim_inr,
      Sum.inl.injEq, Sum.inr.injEq, reduceCtorEq, if_false, ite_mul, mul_ite, zero_mul, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, if_true, Finset.sum_const_zero, neg_ite, mul_neg, neg_mul, neg_zero, add_zero, zero_add, mul_one,
      one_mul, Units.val_one, Units.val_neg]
    rcases eq_or_ne i j with rfl | hij
    · rcases hc i with h | h <;> simp [d, h]
    · simp [hij]

end StableDiagonal

open StableDiagonal in
/-- A unimodular symmetric integer matrix becomes congruent to a diagonal matrix of signs after a
diagonal matrix of signs has been added to it. -/
theorem exists_stabilization_eq_diagonal {n : ℕ} (L : Matrix (Fin n) (Fin n) ℤ) (hL : L.IsSymm)
    (hdet : IsUnit L.det) :
    ∃ (k : ℕ) (s : Fin k → ℤˣ) (P : Matrix (Fin n ⊕ Fin k) (Fin n ⊕ Fin k) ℤ)
      (t : Fin n ⊕ Fin k → ℤˣ), IsUnit P.det ∧
      Pᵀ * fromBlocks L 0 0 (diagonal fun i => (s i : ℤ)) * P = diagonal fun i => (t i : ℤ) := by
  obtain ⟨_, hu, l, rfl, hmet⟩ := exists_isOpposite_signs hL hdet
  let s₀ : Fin l.length → ℤˣ := fun i => (hu _ (Multiset.mem_coe.2 (List.get_mem l i))).unit
  have hs₀ : ∀ i, (s₀ i : ℤ) = l.get i := fun i => IsUnit.unit_spec _
  have hS : (sumMatrix L l).IsSymm :=
    hL.fromBlocks Matrix.transpose_zero (Matrix.isSymm_diagonal _)
  have hSdet : IsUnit (sumMatrix L l).det := by
    rw [sumMatrix, det_fromBlocks_zero₂₁, det_diagonal]
    exact hdet.mul (IsUnit.prod_iff.2 fun i _ => hu _ (Multiset.mem_coe.2 (List.get_mem l i)))
  obtain ⟨r, B, C, hCB, hr, hiso⟩ := hmet.exists_isotropic hS
  obtain ⟨c, e, P₁, hc, hP₁⟩ := exists_standard_metabolic hS hSdet hCB hr hiso
  obtain ⟨P₂, hP₂⟩ := exists_diagonalizing c hc
  -- re-index by `Fin n ⊕ Fin (l.length + r)`
  let ε : Fin n ⊕ Fin (l.length + r) ≃ (Fin r ⊕ Fin r) ⊕ Fin r :=
    ((Equiv.sumCongr (Equiv.refl _) finSumFinEquiv.symm).trans
      (Equiv.sumAssoc _ _ _).symm).trans (Equiv.sumCongr e (Equiv.refl _))
  let s : Fin (l.length + r) → ℤˣ := Fin.append s₀ fun _ => 1
  let M := fromBlocks ((sumMatrix L l).submatrix e.symm e.symm) 0 0
    (diagonal fun _ : Fin r => (1 : ℤ))
  have hne : ∀ i j, Fin.castAdd r (i : Fin l.length) ≠ Fin.natAdd l.length j := fun i j h => by
    have := congrArg Fin.val h
    simp only [Fin.val_castAdd, Fin.val_natAdd] at this
    omega
  have hM : fromBlocks L 0 0 (diagonal fun i => (s i : ℤ)) = M.submatrix ε ε := by
    ext (i | i) (j | j)
    · simp [M, ε]
    · refine Fin.addCases (fun j => ?_) (fun j => ?_) j <;> simp [M, ε]
    · refine Fin.addCases (fun i => ?_) (fun i => ?_) i <;> simp [M, ε]
    · refine Fin.addCases (fun i => ?_) (fun i => ?_) i <;>
        refine Fin.addCases (fun j => ?_) (fun j => ?_) j <;>
        simp [M, ε, s, diagonal_apply, Matrix.one_apply, hs₀, hne, fun i j => (hne i j).symm]
  let P := fromBlocks P₁ 0 0 (1 : Matrix (Fin r) (Fin r) ℤ) * P₂
  let t : (Fin r ⊕ Fin r) ⊕ Fin r → ℤˣ := Sum.elim (fun _ => 1) fun _ => -1
  have hP : Pᵀ * M * P = diagonal fun i => (t i : ℤ) := by
    simp only [P, Matrix.transpose_mul, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc M, ← Matrix.mul_assoc (fromBlocks P₁ 0 0 1)ᵀ]
    rw [show (fromBlocks P₁ 0 0 1)ᵀ * (M * fromBlocks P₁ 0 0 1) =
      fromBlocks (fromBlocks 0 1 1 (diagonal c)) 0 0 (diagonal fun _ => 1) by
        simp [M, fromBlocks_transpose, fromBlocks_multiply, ← hP₁, Matrix.mul_assoc],
      ← Matrix.mul_assoc, hP₂]
  refine ⟨l.length + r, s, P.submatrix ε ε, t ∘ ε, ?_, ?_⟩
  · rw [Matrix.det_submatrix_equiv_self]
    have h := congrArg Matrix.det hP
    rw [Matrix.det_mul, det_diagonal] at h
    exact isUnit_of_mul_isUnit_right (h ▸ IsUnit.prod_iff.2 fun i _ => (t i).isUnit)
  · rw [hM, Matrix.transpose_submatrix, submatrix_mul_equiv, submatrix_mul_equiv, hP,
      submatrix_diagonal_equiv]
    rfl

end FiniteTypeFoundations
