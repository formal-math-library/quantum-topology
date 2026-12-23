import Canon.Algebra.Central.Involution
import Canon.Lemmas.ComplementaryLemmas.ShimuraClassical.RealSplitting
import Canon.Lemmas.ComplementaryLemmas.ShimuraClassical.UnitaryPlace

/-!
# Algebras with an involution of the second kind at the real places

Let `F₀` be a totally real number field, `K` a totally complex quadratic extension and `A` a central
simple algebra over `K` with an involution of the second kind. Then `A ⊗ ℝ` is the product of the
matrix algebras `M_{rᵥ+sᵥ}(ℂ)` over the real places `v` of `F₀`, the involution is the adjoint of
`I_{rᵥ,sᵥ}`, and `F₀` acts on the factor at `v` through `v`.
-/

open TensorProduct Module Matrix

namespace ComplementaryLemmas.ShimuraClassical

section Conjugation

variable {F₀ K : Type*} [Field F₀] [Field K] [Algebra F₀ K]

/-- Every real embedding `v` of `F₀` extends to a complex embedding of an algebraic extension `K`.
-/
theorem exists_extension [Algebra.IsAlgebraic F₀ K] (v : F₀ →+* ℝ) :
    ∃ τ : K →+* ℂ, ∀ x, τ (algebraMap F₀ K x) = (v x : ℂ) := by
  let := (Complex.ofRealHom.comp v).toAlgebra
  exact ⟨(IsAlgClosed.lift : K →ₐ[F₀] ℂ), fun x => (IsAlgClosed.lift : K →ₐ[F₀] ℂ).commutes x⟩

/-- Let `K` be a totally complex quadratic extension of `F₀`. The extensions of a real embedding of
`F₀` to `K` are two complex conjugate embeddings. -/
theorem eq_or_eq_conj_of_extension [NumberField.IsTotallyComplex K] (h2 : finrank F₀ K = 2)
    {v : F₀ →+* ℝ} {τ τ' : K →+* ℂ} (hτ : ∀ x, τ (algebraMap F₀ K x) = (v x : ℂ))
    (hτ' : ∀ x, τ' (algebraMap F₀ K x) = (v x : ℂ)) :
    τ' = τ ∨ τ' = (starRingEnd ℂ).comp τ := by
  classical
  let := (Complex.ofRealHom.comp v).toAlgebra
  have : FiniteDimensional F₀ K := FiniteDimensional.of_finrank_pos (by omega)
  let τ₁ : K →ₐ[F₀] ℂ := { τ with commutes' := hτ }
  let τ₂ : K →ₐ[F₀] ℂ := { τ' with commutes' := hτ' }
  let τ₃ : K →ₐ[F₀] ℂ := { (starRingEnd ℂ).comp τ with
    commutes' := fun x => (congrArg (starRingEnd ℂ) (hτ x)).trans (Complex.conj_ofReal _) }
  have h13 : τ₁ ≠ τ₃ := fun h => NumberField.IsTotallyComplex.complexEmbedding_not_isReal τ
    (RingHom.ext fun x => (DFunLike.congr_fun h x).symm)
  have h := card_algHom_le_finrank F₀ K ℂ
  rw [Nat.card_eq_fintype_card] at h
  by_contra! h23
  have h3 : ({τ₁, τ₂, τ₃} : Finset (K →ₐ[F₀] ℂ)).card = 3 := Finset.card_eq_three.2
    ⟨_, _, _, fun h => h23.1 (RingHom.ext fun x => (DFunLike.congr_fun h x).symm), h13,
      fun h => h23.2 (RingHom.ext fun x => DFunLike.congr_fun h x), rfl⟩
  have := Finset.card_le_univ ({τ₁, τ₂, τ₃} : Finset (K →ₐ[F₀] ℂ))
  omega

/-- Let `K` be a totally complex quadratic extension of `F₀`. An automorphism `c ≠ 1` of `K` over
`F₀` is complex conjugation for every embedding that extends a real embedding of `F₀`. -/
theorem conj_of_extension [NumberField.IsTotallyComplex K] (h2 : finrank F₀ K = 2) {v : F₀ →+* ℝ}
    {τ : K →+* ℂ} (hτ : ∀ x, τ (algebraMap F₀ K x) = (v x : ℂ)) {c : K →+* K}
    (hc : ∀ x, c (algebraMap F₀ K x) = algebraMap F₀ K x) (hc1 : c ≠ RingHom.id K) (k : K) :
    τ (c k) = starRingEnd ℂ (τ k) :=
  (eq_or_eq_conj_of_extension (τ' := τ.comp c) h2 hτ fun x => (congrArg τ (hc x)).trans (hτ x)).elim
    (fun h => absurd (RingHom.ext fun x => τ.injective (DFunLike.congr_fun h x)) hc1)
    fun h => DFunLike.congr_fun h k

end Conjugation

section Centre

variable {K A : Type*} [Field K] [Ring A] [StarRing A] [Nontrivial A] [Algebra K A]
  [Algebra.IsCentral K A]

/-- An involution of a central algebra over `K` induces an automorphism of `K`. -/
theorem exists_star_algebraMap :
    ∃ c : K →+* K, ∀ k, star (algebraMap K A k) = algebraMap K A (c k) := by
  have h : ∀ k, ∃ k', algebraMap K A k' = star (algebraMap K A k) := fun k =>
    Algebra.mem_bot.1 <| Algebra.IsCentral.out <| Subalgebra.mem_center_iff.2 fun a => by
      rw [← star_star a, ← star_mul, ← star_mul, Algebra.commutes]
  choose c hc using h
  have hi := FaithfulSMul.algebraMap_injective K A
  exact ⟨{ toFun := c
           map_one' := hi (by rw [hc, map_one, star_one])
           map_mul' := fun x y => hi (by
            rw [hc, map_mul, map_mul, hc, hc, star_mul, ← hc y, Algebra.commutes])
           map_zero' := hi (by rw [hc, map_zero, star_zero])
           map_add' := fun x y => hi (by rw [hc, map_add, map_add, hc, hc, star_add]) },
    fun k => (hc k).symm⟩

end Centre

/-- If the values of `ρ : A → M_N(ℂ)` span over `ℂ` and `ρ` is on `K` a complex embedding, then they
span over `ℝ`. -/
theorem span_real_eq_top {K A N : Type*} [Field K] [NumberField.IsTotallyComplex K] [Ring A]
    [Algebra K A] [Fintype N] [DecidableEq N] {τ : K →+* ℂ} {ρ : A →+* Matrix N N ℂ}
    (h1 : ∀ k, ρ (algebraMap K A k) = τ k • 1)
    (hs : Submodule.span ℂ (Set.range ρ) = ⊤) : Submodule.span ℝ (Set.range ρ) = ⊤ := by
  obtain ⟨k, hk⟩ : ∃ k, (τ k).im ≠ 0 := by
    by_contra! h
    exact NumberField.IsTotallyComplex.complexEmbedding_not_isReal τ
      (RingHom.ext fun x => Complex.conj_eq_iff_im.2 (h x))
  have hz : ∀ z : ℂ, ∃ x y : ℝ, z = x + y * τ k := fun z =>
    ⟨z.re - z.im / (τ k).im * (τ k).re, z.im / (τ k).im, by
      apply Complex.ext <;> simp [hk]⟩
  have hall : ∀ M ∈ Submodule.span ℂ (Set.range ρ), ∀ z : ℂ,
      z • M ∈ Submodule.span ℝ (Set.range ρ) := fun M hM => by
    induction hM using Submodule.span_induction with
    | mem _ h =>
      obtain ⟨a, rfl⟩ := h
      intro z
      obtain ⟨x, y, rfl⟩ := hz z
      have h3 := Submodule.add_mem (Submodule.span ℝ (Set.range ρ))
        (Submodule.smul_mem _ x (Submodule.subset_span ⟨a, rfl⟩))
        (Submodule.smul_mem _ y (Submodule.subset_span ⟨algebraMap K A k * a, rfl⟩))
      convert h3 using 1
      rw [map_mul, h1, smul_mul_assoc, one_mul, add_smul, mul_smul, Complex.coe_smul,
        Complex.coe_smul]
    | zero => intro z; rw [smul_zero]; exact Submodule.zero_mem _
    | add x y _ _ hx hy => intro z; rw [smul_add]; exact Submodule.add_mem _ (hx z) (hy z)
    | smul w x _ hx => intro z; rw [smul_smul]; exact hx _
  exact eq_top_iff.2 fun M _ => one_smul ℂ M ▸ hall M (hs ▸ trivial) 1

section Splitting

variable {F₀ K A : Type*} [Field F₀] [NumberField F₀] [NumberField.IsTotallyReal F₀] [Field K]
  [Algebra F₀ K] [NumberField.IsTotallyComplex K] [Ring A] [StarRing A] [Algebra F₀ A] [Algebra K A]
  [IsScalarTower F₀ K A] [Algebra ℚ A] [FiniteDimensional K A]

/-- Let `ρᵥ : A → M_{rᵥ+sᵥ}(ℂ)` be representations of `A`, one for each real place `v` of `F₀`, that
are on `K` an extension of `v`, whose values span all matrices, and that carry the involution to `x
↦ I_{r,s} xᴴ I_{r,s}`. Then `A ⊗ ℝ = ∏ᵥ M_{rᵥ+sᵥ}(ℂ)`, `F₀` acts through `v`, and the involution is
the adjoint of `I_{r,s}`. -/
theorem exists_splitting_of_rep (h2 : finrank F₀ K = 2) {r s : (F₀ →+* ℝ) → ℕ}
    {τ : (F₀ →+* ℝ) → K →+* ℂ} (hτ : ∀ v x, τ v (algebraMap F₀ K x) = (v x : ℂ))
    (ρ : ∀ v, A →+* Matrix (Fin (r v) ⊕ Fin (s v)) (Fin (r v) ⊕ Fin (s v)) ℂ)
    (h1 : ∀ v k, ρ v (algebraMap K A k) = τ v k • 1)
    (hs : ∀ v, Submodule.span ℂ (Set.range (ρ v)) = ⊤)
    (hn : ∀ v, (r v + s v) ^ 2 = finrank K A)
    (hstar : ∀ v a, ρ v (star a) =
      diagonal (Sum.elim 1 (-1)) * (ρ v a)ᴴ * diagonal (Sum.elim 1 (-1))) :
    ∃ φ : A ⊗[ℚ] ℝ ≃ₐ[ℚ] ∀ v, Matrix (Fin (r v) ⊕ Fin (s v)) (Fin (r v) ⊕ Fin (s v)) ℂ,
      (∀ x t v, φ (algebraMap F₀ A x ⊗ₜ t) v = (v x * t) • 1) ∧
      ∀ a t v, φ (star a ⊗ₜ t) v =
        diagonal (Sum.elim 1 (-1)) * (φ (a ⊗ₜ t) v)ᴴ * diagonal (Sum.elim 1 (-1)) := by
  have : FiniteDimensional F₀ K := FiniteDimensional.of_finrank_pos (by omega)
  have hreal : ∀ v x, ρ v (algebraMap F₀ A x) = v x • 1 := fun v x => by
    rw [IsScalarTower.algebraMap_apply F₀ K A, h1, hτ, Complex.coe_smul]
  have : FiniteDimensional F₀ A := FiniteDimensional.trans F₀ K A
  have hd : ∀ v, finrank ℝ (Matrix (Fin (r v) ⊕ Fin (s v)) (Fin (r v) ⊕ Fin (s v)) ℂ) =
      finrank F₀ A := fun v => by
    rw [← finrank_mul_finrank F₀ K A, h2, finrank_matrix, Fintype.card_sum, Fintype.card_fin,
      Fintype.card_fin, ← sq, hn, Complex.finrank_real_complex, mul_comm]
  let φ := AlgEquiv.ofBijective (realExtension (RingHom.pi ρ))
    (bijective_realExtension_pi ρ hreal (fun v => span_real_eq_top (h1 v) (hs v)) hd)
  have hφ : ∀ a t v, φ (a ⊗ₜ t) v = t • ρ v a := fun a t v =>
    congrFun (realExtension_tmul (RingHom.pi ρ) a t) v
  refine ⟨φ, fun x t v => ?_, fun a t v => ?_⟩
  · rw [hφ, hreal, smul_smul, mul_comm]
  · rw [hφ, hφ, hstar, conjTranspose_smul, star_trivial, Matrix.mul_smul, Matrix.smul_mul]

/-- **Involutions of the second kind over the real numbers.** For a totally real number field `F₀`,
a totally complex quadratic extension `K` and a central simple algebra `A` over `K` with an
involution of the second kind there are numbers `rᵥ`, `sᵥ` with `(rᵥ + sᵥ)² = [A : K]`, one pair for
each real place `v` of `F₀`, and an isomorphism of `A ⊗ ℝ` with the product of the matrix algebras
`M_{rᵥ+sᵥ}(ℂ)` that is `v` on `F₀` and carries the involution to `x ↦ I_{r,s} xᴴ I_{r,s}`. -/
theorem exists_unitarySplitting [IsSimpleRing A] [Algebra.IsCentral K A] (h2 : finrank F₀ K = 2)
    (hA : IsOfAlbertType F₀ A .A) :
    ∃ (r s : (F₀ →+* ℝ) → ℕ)
      (φ : A ⊗[ℚ] ℝ ≃ₐ[ℚ] ∀ v, Matrix (Fin (r v) ⊕ Fin (s v)) (Fin (r v) ⊕ Fin (s v)) ℂ),
      (∀ v, (r v + s v) ^ 2 = finrank K A) ∧
      (∀ x t v, φ (algebraMap F₀ A x ⊗ₜ t) v = (v x * t) • 1) ∧
      ∀ a t v, φ (star a ⊗ₜ t) v =
        diagonal (Sum.elim 1 (-1)) * (φ (a ⊗ₜ t) v)ᴴ * diagonal (Sum.elim 1 (-1)) := by
  have : FiniteDimensional F₀ K := FiniteDimensional.of_finrank_pos (by omega)
  obtain ⟨c, hc⟩ := exists_star_algebraMap (K := K) (A := A)
  have hi := FaithfulSMul.algebraMap_injective K A
  have hcF : ∀ x, c (algebraMap F₀ K x) = algebraMap F₀ K x := fun x => hi <| by
    rw [← hc, ← IsScalarTower.algebraMap_apply, hA.1]
  have hc1 : c ≠ RingHom.id K := by
    rintro rfl
    obtain ⟨z, hz, hz1⟩ := hA.2 1 (one_mem _) IsIdempotentElem.one (star_one A) one_ne_zero
    obtain ⟨k, rfl⟩ := Algebra.mem_bot.1 (Algebra.IsCentral.out
      (Subalgebra.mem_center_iff.2 (Subalgebra.mem_center_iff.1 hz) : z ∈ Subalgebra.center K A))
    exact hz1 (by rw [one_mul, hc, RingHom.id_apply])
  have hex : ∀ v : F₀ →+* ℝ, ∃ τ : K →+* ℂ, ∀ x, τ (algebraMap F₀ K x) = (v x : ℂ) :=
    exists_extension
  choose τ hτ using hex
  choose r s ρ h1 hs hn hstar using fun v =>
    exists_unitaryRep (A := A) hc (conj_of_extension h2 (hτ v) hcF hc1)
  obtain ⟨φ, h3, h4⟩ := exists_splitting_of_rep h2 hτ ρ h1 hs hn hstar
  exact ⟨r, s, φ, hn, h3, h4⟩

end Splitting

end ComplementaryLemmas.ShimuraClassical
