import Canon.Lemmas.ComplementaryLemmas.ShimuraClassical.UnitarySplitting
import Mathlib.LinearAlgebra.Matrix.PosDef

/-!
# Uniqueness of the signature of an involution of the second kind

Let `F₀` be a field, `K` a totally complex quadratic extension and `A` a central simple algebra over
`K` with an involution. At a real place `v` of `F₀` where the involution is the adjoint of `I_{r,s}`
on `A ⊗_{F₀,v} ℝ = M_{r+s}(ℂ)`, the numbers `r` and `s` are unique up to order.
-/

open TensorProduct Module Matrix

namespace ComplementaryLemmas.ShimuraClassical

section Inertia

open scoped ComplexOrder in
/-- If `Aᴴ A = Cᴴ C + t` with `t > 0`, then `A` has at least as many rows as columns. -/
theorem card_le_of_conjTranspose_mul_self {k m n : Type*} [Fintype k] [Fintype m] [Fintype n]
    [DecidableEq n] {A : Matrix m n ℂ} {C : Matrix k n ℂ} {t : ℝ} (ht : 0 < t)
    (h : Aᴴ * A = Cᴴ * C + t • 1) : Fintype.card n ≤ Fintype.card m := by
  have h1 : PosDef (Aᴴ * A) := h ▸ PosDef.posSemidef_add (posSemidef_conjTranspose_mul_self C)
    (PosDef.one.smul ht)
  rw [← rank_of_isUnit _ h1.isUnit, rank_conjTranspose_mul_self]
  exact A.rank_le_card_height

variable {r s r' s' : ℕ}

/-- **Inertia.** If `Pᴴ I_{r',s'} P = l I_{r,s}` with a real number `l ≠ 0` and `r + s = r' + s'`,
then `(r, s)` is `(r', s')` or `(s', r')`. -/
theorem eq_or_eq_of_form {P : Matrix (Fin r' ⊕ Fin s') (Fin r ⊕ Fin s) ℂ} {l : ℝ} (hl : l ≠ 0)
    (hn : r + s = r' + s')
    (h : Pᴴ * diagonal (Sum.elim 1 (-1)) * P = l • diagonal (Sum.elim 1 (-1))) :
    r = r' ∧ s = s' ∨ r = s' ∧ s = r' := by
  have hD : ∀ a b : ℕ, (diagonal (Sum.elim 1 (-1)) : Matrix (Fin a ⊕ Fin b) (Fin a ⊕ Fin b) ℂ) =
      fromBlocks 1 0 0 (-1) := fun a b => by
    rw [← diagonal_one, ← diagonal_one, diagonal_neg, fromBlocks_diagonal]
    rfl
  rw [hD, hD, ← fromBlocks_toBlocks P, fromBlocks_conjTranspose, fromBlocks_multiply,
    fromBlocks_multiply, fromBlocks_smul, fromBlocks_inj] at h
  obtain ⟨h1, -, -, h2⟩ := h
  simp only [Matrix.mul_one, Matrix.mul_zero, add_zero, zero_add, Matrix.mul_neg, Matrix.neg_mul,
    smul_neg] at h1 h2
  rw [← sub_eq_add_neg, sub_eq_iff_eq_add] at h1 h2
  rcases hl.lt_or_gt with hl | hl
  · have h3 := card_le_of_conjTranspose_mul_self (t := -l) (A := P.toBlocks₂₁) (C := P.toBlocks₁₁)
      (neg_pos.2 hl) (by rw [h1, neg_smul]; abel)
    have h4 := card_le_of_conjTranspose_mul_self (t := -l) (A := P.toBlocks₁₂) (C := P.toBlocks₂₂)
      (neg_pos.2 hl) (by rw [h2, neg_smul]; abel)
    simp only [Fintype.card_fin] at h3 h4
    omega
  · have h3 := card_le_of_conjTranspose_mul_self (t := l) (A := P.toBlocks₁₁) (C := P.toBlocks₂₁)
      hl (by rw [h1]; abel)
    have h4 := card_le_of_conjTranspose_mul_self (t := l) (A := P.toBlocks₂₂) (C := P.toBlocks₁₂)
      hl (by rw [h2]; abel)
    simp only [Fintype.card_fin] at h3 h4
    omega

end Inertia

variable {K A : Type*} [Field K] [Ring A] [StarRing A] [Algebra K A] [IsSimpleRing A]
  [Algebra.IsCentral K A] [FiniteDimensional K A] {r s r' s' : ℕ}

/-- Two representations of `A` by complex matrices that are the same embedding on `K` and carry the
involution to the adjoints of `I_{r,s}` and of `I_{r',s'}` have the same signature up to order. -/
theorem signature_eq_of_rep [Nonempty (Fin r ⊕ Fin s)] [Nonempty (Fin r' ⊕ Fin s')] {τ : K →+* ℂ}
    {ρ : A →+* Matrix (Fin r ⊕ Fin s) (Fin r ⊕ Fin s) ℂ}
    {ρ' : A →+* Matrix (Fin r' ⊕ Fin s') (Fin r' ⊕ Fin s') ℂ}
    (h1 : ∀ k, ρ (algebraMap K A k) = τ k • 1) (h1' : ∀ k, ρ' (algebraMap K A k) = τ k • 1)
    (hs : Submodule.span ℂ (Set.range ρ) = ⊤) (hs' : Submodule.span ℂ (Set.range ρ') = ⊤)
    (h2 : ∀ a, ρ (star a) = diagonal (Sum.elim 1 (-1)) * (ρ a)ᴴ * diagonal (Sum.elim 1 (-1)))
    (h2' : ∀ a, ρ' (star a) = diagonal (Sum.elim 1 (-1)) * (ρ' a)ᴴ * diagonal (Sum.elim 1 (-1))) :
    r = r' ∧ s = s' ∨ r = s' ∧ s = r' := by
  have hn := card_sq_eq_finrank h1 hs
  have hn' := card_sq_eq_finrank h1' hs'
  obtain ⟨P, Q, hPQ, hQP, hP⟩ := exists_conj_of_complexMatrixRep hn hn' ρ ρ' h1 h1'
  have hD : ∀ {p q : ℕ}, (diagonal (Sum.elim 1 (-1)) : Matrix (Fin p ⊕ Fin q) (Fin p ⊕ Fin q) ℂ) *
      diagonal (Sum.elim 1 (-1)) = 1 := fun {p q} => by
    rw [diagonal_mul_diagonal, ← diagonal_one]
    congr 1
    funext i
    rcases i with i | i <;> simp
  have hDH : ∀ {p q : ℕ}, (diagonal (Sum.elim 1 (-1)) : Matrix (Fin p ⊕ Fin q) (Fin p ⊕ Fin q) ℂ)ᴴ =
      diagonal (Sum.elim 1 (-1)) := fun {p q} => by
    rw [diagonal_conjTranspose]
    congr 1
    funext i
    rcases i with i | i <;> simp
  have hadj : ∀ {p q : ℕ} {φ : A → Matrix (Fin p ⊕ Fin q) (Fin p ⊕ Fin q) ℂ},
      (∀ a, φ (star a) = diagonal (Sum.elim 1 (-1)) * (φ a)ᴴ * diagonal (Sum.elim 1 (-1))) →
      ∀ a, (φ (star a))ᴴ * diagonal (Sum.elim 1 (-1)) = diagonal (Sum.elim 1 (-1)) * φ a :=
    fun h a => by
      rw [h, conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose, hDH,
        Matrix.mul_assoc, Matrix.mul_assoc, hD, Matrix.mul_one]
  obtain ⟨μ, hμ⟩ := exists_eq_smul_of_intertwining (H := Pᴴ * diagonal (Sum.elim 1 (-1)) * P) hs hD
    (hadj h2) fun a => by
      rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, ← conjTranspose_mul, ← hP, conjTranspose_mul,
        Matrix.mul_assoc _ᴴ, hadj h2', Matrix.mul_assoc, Matrix.mul_assoc, hP]
      simp only [Matrix.mul_assoc]
  have hμ1 : (μ.re : ℂ) = μ := by
    have h := congrArg conjTranspose hμ
    rw [conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose, hDH, ← Matrix.mul_assoc,
      hμ, conjTranspose_smul, hDH] at h
    have h3 := congrArg (· * diagonal (Sum.elim 1 (-1))) h
    simp only [smul_mul_assoc, hD] at h3
    exact Complex.conj_eq_iff_re.1 (smul_left_injective ℂ one_ne_zero h3).symm
  refine eq_or_eq_of_form (P := P) (l := μ.re) (fun h => ?_) ?_ ?_
  · rw [← hμ1, h, Complex.ofReal_zero, zero_smul] at hμ
    have h3 := congrArg (fun X => Qᴴ * X * Q * diagonal (Sum.elim 1 (-1))) hμ
    have h4 : Qᴴ * Pᴴ = 1 := by rw [← conjTranspose_mul, hPQ, conjTranspose_one]
    simp only [Matrix.mul_zero, Matrix.zero_mul, Matrix.mul_assoc] at h3
    rw [← Matrix.mul_assoc P, hPQ, Matrix.one_mul, hD, Matrix.mul_one, h4] at h3
    exact one_ne_zero h3
  · have h := hn.trans hn'.symm
    simpa using h
  · rw [hμ, ← Complex.coe_smul, hμ1]

omit [StarRing A] [IsSimpleRing A] [Algebra.IsCentral K A] [FiniteDimensional K A] in
/-- If the values of a representation of `A` by complex matrices span all matrices, then it is a
complex embedding on `K`. -/
theorem exists_embedding_of_span {N : Type*} [Fintype N] [DecidableEq N] [Nonempty N]
    {ρ : A →+* Matrix N N ℂ} (hs : Submodule.span ℂ (Set.range ρ) = ⊤) :
    ∃ τ : K →+* ℂ, ∀ k, ρ (algebraMap K A k) = τ k • 1 := by
  have h : ∀ k, ∃ z : ℂ, algebraMap ℂ (Matrix N N ℂ) z = ρ (algebraMap K A k) := fun k => by
    refine Algebra.mem_bot.1 (Algebra.IsCentral.out (Subalgebra.mem_center_iff.2 fun M => ?_))
    have hM : M ∈ Submodule.span ℂ (Set.range ρ) := hs ▸ trivial
    induction hM using Submodule.span_induction with
    | mem _ h =>
      obtain ⟨a, rfl⟩ := h
      rw [← map_mul, ← map_mul, Algebra.commutes]
    | zero => rw [zero_mul, mul_zero]
    | add x y _ _ hx hy => rw [add_mul, mul_add, hx, hy]
    | smul z x _ hx => rw [smul_mul_assoc, mul_smul_comm, hx]
  choose τ hτ using h
  have hi := FaithfulSMul.algebraMap_injective ℂ (Matrix N N ℂ)
  exact ⟨{ toFun := τ
           map_one' := hi (by rw [hτ, map_one, map_one, map_one])
           map_mul' := fun x y => hi (by rw [hτ, map_mul, map_mul, map_mul, hτ, hτ])
           map_zero' := hi (by rw [hτ, map_zero, map_zero, map_zero])
           map_add' := fun x y => hi (by rw [hτ, map_add, map_add, map_add, hτ, hτ]) },
    fun k => (hτ k).symm.trans (Algebra.algebraMap_eq_smul_one _)⟩

variable {F₀ : Type*} [Field F₀] [Algebra F₀ K] [Algebra F₀ A] [IsScalarTower F₀ K A] [Algebra ℚ A]

omit [StarRing A] [IsSimpleRing A] [Algebra.IsCentral K A] [FiniteDimensional K A] in
/-- A factor `Φ` of `A ⊗ ℝ` at the real place `v` of `F₀` restricts to a representation of `A` whose
values span all matrices and that is on `K` an extension of `v`. -/
theorem exists_embedding_of_factor {N : Type*} [Fintype N] [DecidableEq N] [Nonempty N]
    {v : F₀ →+* ℝ} {Φ : A ⊗[ℚ] ℝ →+* Matrix N N ℂ}
    (h1 : ∀ (c : F₀) (t : ℝ), Φ (algebraMap F₀ A c ⊗ₜ t) = algebraMap ℝ _ (v c * t))
    (hs : Function.Surjective Φ) :
    Submodule.span ℂ (Set.range (Φ.comp Algebra.TensorProduct.includeLeftRingHom)) = ⊤ ∧
      ∃ τ : K →+* ℂ, (∀ x, τ (algebraMap F₀ K x) = (v x : ℂ)) ∧
        ∀ k, Φ (algebraMap K A k ⊗ₜ 1) = τ k • 1 := by
  have h2 : ∀ (a : A) (t : ℝ), Φ (a ⊗ₜ t) = (t : ℂ) • Φ (a ⊗ₜ 1) := fun a t => by
    have h := h1 1 t
    rw [map_one, map_one, one_mul] at h
    rw [← mul_one a, ← one_mul t, ← Algebra.TensorProduct.tmul_mul_tmul, map_mul, h, one_mul,
      mul_one, ← Algebra.commutes, ← Algebra.smul_def, Complex.coe_smul]
  have h3 : Submodule.span ℂ (Set.range (Φ.comp Algebra.TensorProduct.includeLeftRingHom)) = ⊤ := by
    refine eq_top_iff.2 fun M _ => ?_
    obtain ⟨y, rfl⟩ := hs M
    induction y using TensorProduct.induction_on with
    | zero => rw [map_zero]; exact Submodule.zero_mem _
    | tmul a t => rw [h2]; exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨a, rfl⟩)
    | add y z hy hz => rw [map_add]; exact add_mem (hy trivial) (hz trivial)
  obtain ⟨τ, hτ⟩ := exists_embedding_of_span (K := K) h3
  refine ⟨h3, τ, fun x => FaithfulSMul.algebraMap_injective ℂ (Matrix N N ℂ) ?_, hτ⟩
  rw [Algebra.algebraMap_eq_smul_one, ← hτ, ← IsScalarTower.algebraMap_apply]
  exact (h1 x 1).trans (by rw [mul_one]; rfl)

/-- **Uniqueness of the signature.** Let `K` be a totally complex quadratic extension of `F₀` and
`A` a central simple algebra over `K` with an involution. If `Φ` and `Φ'` are the factor of `A ⊗ ℝ`
at the real place `v` of `F₀` and carry the involution to the adjoints of `I_{r,s}` and `I_{r',s'}`,
then `r` and `s` are `r'` and `s'` up to order. -/
theorem signature_unique [NumberField.IsTotallyComplex K] (hK : finrank F₀ K = 2) {v : F₀ →+* ℝ}
    {Φ : A ⊗[ℚ] ℝ →+* Matrix (Fin r ⊕ Fin s) (Fin r ⊕ Fin s) ℂ}
    {Φ' : A ⊗[ℚ] ℝ →+* Matrix (Fin r' ⊕ Fin s') (Fin r' ⊕ Fin s') ℂ}
    (h1 : ∀ (c : F₀) (t : ℝ), Φ (algebraMap F₀ A c ⊗ₜ t) = algebraMap ℝ _ (v c * t))
    (h1' : ∀ (c : F₀) (t : ℝ), Φ' (algebraMap F₀ A c ⊗ₜ t) = algebraMap ℝ _ (v c * t))
    (h2 : ∀ a : A, Φ (star a ⊗ₜ 1) =
      diagonal (Sum.elim 1 (-1)) * (Φ (a ⊗ₜ 1))ᴴ * diagonal (Sum.elim 1 (-1)))
    (h2' : ∀ a : A, Φ' (star a ⊗ₜ 1) =
      diagonal (Sum.elim 1 (-1)) * (Φ' (a ⊗ₜ 1))ᴴ * diagonal (Sum.elim 1 (-1)))
    (hs : Function.Surjective Φ) (hs' : Function.Surjective Φ') (h0 : r + s ≠ 0)
    (h0' : r' + s' ≠ 0) : r = r' ∧ s = s' ∨ r = s' ∧ s = r' := by
  have hne : ∀ {p q : ℕ}, p + q ≠ 0 → Nonempty (Fin p ⊕ Fin q) := fun {p q} h => by
    rw [← Fintype.card_pos_iff, Fintype.card_sum, Fintype.card_fin, Fintype.card_fin]
    exact Nat.pos_of_ne_zero h
  have := hne h0
  have := hne h0'
  obtain ⟨h3, τ, hτ, h4⟩ := exists_embedding_of_factor (K := K) h1 hs
  obtain ⟨h3', τ', hτ', h4'⟩ := exists_embedding_of_factor (K := K) h1' hs'
  rcases eq_or_eq_conj_of_extension hK hτ hτ' with rfl | rfl
  · exact signature_eq_of_rep (ρ := Φ.comp Algebra.TensorProduct.includeLeftRingHom)
      (ρ' := Φ'.comp Algebra.TensorProduct.includeLeftRingHom) h4 h4' h3 h3' h2 h2'
  · let σ : Matrix (Fin r' ⊕ Fin s') (Fin r' ⊕ Fin s') ℂ →+* Matrix (Fin r' ⊕ Fin s') _ ℂ :=
      (starRingEnd ℂ).mapMatrix
    have hσ : Function.Surjective σ := fun M => ⟨σ M, ext fun i j => Complex.conj_conj (M i j)⟩
    have h5 := (exists_embedding_of_factor (K := K) (Φ := σ.comp Φ') (fun c t => (congrArg σ
      (h1' c t)).trans (map_algebraMap _ _ (map_zero _) (Complex.conj_ofReal _))) (hσ.comp hs')).1
    refine signature_eq_of_rep (ρ := Φ.comp Algebra.TensorProduct.includeLeftRingHom)
      (ρ' := (σ.comp Φ').comp Algebra.TensorProduct.includeLeftRingHom)
      h4 (fun k => (congrArg σ (h4' k)).trans ?_) h3 h5 h2 fun a => (congrArg σ (h2' a)).trans ?_
    · rw [smul_one_eq_diagonal, smul_one_eq_diagonal]
      exact (diagonal_map (map_zero _)).trans
        (congrArg diagonal (funext fun _ => Complex.conj_conj _))
    · have hD : σ (diagonal (Sum.elim 1 (-1))) = diagonal (Sum.elim 1 (-1)) := by
        refine (diagonal_map (map_zero _)).trans (congrArg diagonal (funext fun i => ?_))
        rcases i with i | i <;> simp
      rw [map_mul, map_mul, hD]
      rfl

end ComplementaryLemmas.ShimuraClassical
