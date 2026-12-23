import Canon.Algebra.Central.Involution
import Canon.Lemmas.ComplementaryLemmas.ShimuraClassical.UnitarySplitting
import Mathlib.Algebra.QuadraticAlgebra.Basic

/-!
# Matrix algebras with the involution of a diagonal hermitian form

Let `K = F(√δ)` be a quadratic extension of a totally real number field `F` with `δ` negative at
every real place. The algebra `Mₙ(K)` with the involution `x ↦ D x̄ᵀ D⁻¹`, `D = diag(d₁, …, dₙ)`
with `dᵢ` in `F`, is of the second kind, and its signature at a real place `v` is the signature of
`v(D)`.
-/

open Matrix Module

noncomputable section

namespace ComplementaryLemmas.ShimuraClassical

/-- `Mₙ(K)`, `K = F(√δ)`, with the involution `x ↦ D x̄ᵀ D⁻¹`, `D = diag(d)`. -/
def FormAlgebra {F n : Type} [Field F] (δ : F) (_ : n → Fˣ) : Type :=
  Matrix n n (QuadraticAlgebra F δ 0)

namespace FormAlgebra

variable {F n : Type} [Field F] [Fintype n] [DecidableEq n] (δ : F) (d : n → Fˣ)

instance : Ring (FormAlgebra δ d) := inferInstanceAs (Ring (Matrix n n (QuadraticAlgebra F δ 0)))

instance : Algebra F (FormAlgebra δ d) :=
  inferInstanceAs (Algebra F (Matrix n n (QuadraticAlgebra F δ 0)))

/-- Conjugation of `F(√δ)` is `F`-linear. -/
theorem star_smul (δ c : F) (z : QuadraticAlgebra F δ 0) : star (c • z) = c • star z := by
  ext <;> simp

instance : StarRing (FormAlgebra δ d) where
  star x i j := ((d i / d j : Fˣ) : F) • star (x j i)
  star_involutive x := by
    funext i j
    change ((d i / d j : Fˣ) : F) • star (((d j / d i : Fˣ) : F) • star (x i j)) = x i j
    rw [star_smul, star_star, smul_smul, ← Units.val_mul, div_mul_div_cancel, div_self',
      Units.val_one, one_smul]
  star_mul x y := by
    funext i j
    change ((d i / d j : Fˣ) : F) • star (∑ k, x j k * y k i) =
      ∑ k, ((d i / d k : Fˣ) : F) • star (y k i) * ((d k / d j : Fˣ) : F) • star (x j k)
    rw [star_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [star_mul, smul_mul_smul_comm, ← Units.val_mul, div_mul_div_cancel]
  star_add x y := by
    funext i j
    change ((d i / d j : Fˣ) : F) • star (x j i + y j i) =
      ((d i / d j : Fˣ) : F) • star (x j i) + ((d i / d j : Fˣ) : F) • star (y j i)
    rw [star_add, smul_add]

/-- The entries of `x★`. -/
theorem star_apply (x : FormAlgebra δ d) (i j : n) :
    star x i j = ((d i / d j : Fˣ) : F) • star (x j i) :=
  rfl

section Quadratic

variable [Fact (∀ r, r ^ 2 ≠ δ + 0 * r)]

instance : Algebra (QuadraticAlgebra F δ 0) (FormAlgebra δ d) :=
  inferInstanceAs (Algebra (QuadraticAlgebra F δ 0) (Matrix n n (QuadraticAlgebra F δ 0)))

instance : IsScalarTower F (QuadraticAlgebra F δ 0) (FormAlgebra δ d) :=
  inferInstanceAs (IsScalarTower F (QuadraticAlgebra F δ 0) (Matrix n n (QuadraticAlgebra F δ 0)))

instance : FiniteDimensional (QuadraticAlgebra F δ 0) (FormAlgebra δ d) :=
  inferInstanceAs (Module.Finite (QuadraticAlgebra F δ 0) (Matrix n n (QuadraticAlgebra F δ 0)))

instance [Nonempty n] : IsSimpleRing (FormAlgebra δ d) :=
  inferInstanceAs (IsSimpleRing (Matrix n n (QuadraticAlgebra F δ 0)))

instance : Algebra.IsCentral (QuadraticAlgebra F δ 0) (FormAlgebra δ d) :=
  inferInstanceAs (Algebra.IsCentral (QuadraticAlgebra F δ 0)
    (Matrix n n (QuadraticAlgebra F δ 0)))

instance [CharZero F] : Algebra ℚ (FormAlgebra δ d) :=
  inferInstanceAs (Algebra ℚ (Matrix n n (QuadraticAlgebra F δ 0)))

/-- The involution is conjugation on `K`. -/
theorem star_algebraMap (k : QuadraticAlgebra F δ 0) :
    star (algebraMap _ (FormAlgebra δ d) k) = algebraMap _ (FormAlgebra δ d) (star k) := by
  have h : ∀ (k : QuadraticAlgebra F δ 0) i j, algebraMap _ (FormAlgebra δ d) k i j =
      if i = j then k else 0 := fun k i j => Matrix.algebraMap_matrix_apply
  funext i j
  rw [star_apply, h, h]
  rcases eq_or_ne i j with rfl | hij
  · rw [if_pos rfl, if_pos rfl, div_self', Units.val_one, one_smul]
  · rw [if_neg hij, if_neg hij.symm, star_zero, smul_zero]

/-- The involution of a diagonal hermitian form is of the second kind. -/
theorem isOfAlbertType [CharZero F] [Nonempty n] : IsOfAlbertType F (FormAlgebra δ d) .A := by
  have hi := FaithfulSMul.algebraMap_injective (QuadraticAlgebra F δ 0) (FormAlgebra δ d)
  refine ⟨fun c => ?_, fun e he hee hse he0 => ?_⟩
  · rw [IsScalarTower.algebraMap_apply F (QuadraticAlgebra F δ 0) (FormAlgebra δ d),
      star_algebraMap]
    congr 1
    ext <;> simp
  · obtain ⟨k, rfl⟩ := Algebra.mem_bot.1 (Algebra.IsCentral.out (Subalgebra.mem_center_iff.2
      (Subalgebra.mem_center_iff.1 he) : e ∈ Subalgebra.center (QuadraticAlgebra F δ 0) _))
    have hk : k = 1 := by
      have h1 : k * k = k := hi (by rw [map_mul]; exact hee)
      exact mul_left_cancel₀ (fun h => he0 (by rw [h, map_zero])) (h1.trans (mul_one k).symm)
    subst hk
    refine ⟨algebraMap (QuadraticAlgebra F δ 0) _ QuadraticAlgebra.omega,
      Subalgebra.mem_center_iff.2 fun x => (Algebra.commutes _ x).symm, fun h => ?_⟩
    rw [map_one, one_mul, star_algebraMap] at h
    have h1 := congrArg QuadraticAlgebra.im (hi h)
    simp only [QuadraticAlgebra.im_star, QuadraticAlgebra.omega_im] at h1
    norm_num at h1

/-- `F(√δ)` is totally complex when `δ` is negative at every real place of `F`. -/
theorem isTotallyComplex (hδ : ∀ v : F →+* ℝ, v δ < 0) :
    NumberField.IsTotallyComplex (QuadraticAlgebra F δ 0) where
  isComplex w := by
    by_contra h
    let ψ := (NumberField.InfinitePlace.isReal_iff.1
      (NumberField.InfinitePlace.not_isComplex_iff_isReal.1 h)).embedding
    have h1 := hδ (ψ.comp (algebraMap F _))
    have h2 : algebraMap F (QuadraticAlgebra F δ 0) δ =
        QuadraticAlgebra.omega * QuadraticAlgebra.omega := by
      rw [QuadraticAlgebra.omega_mul_omega_eq_mk]
      rfl
    rw [RingHom.comp_apply, h2, map_mul] at h1
    exact h1.not_ge (mul_self_nonneg _)

variable {δ} in
/-- At a real place `v`, the algebra `Mₙ(K)` with the involution of `diag(d)` has a representation
by complex matrices that carries the involution to the adjoint of `I_{r,s}`, where `r` and `s` are
the numbers of positive and negative `v(dᵢ)`. -/
theorem exists_rep {v : F →+* ℝ} {τ : QuadraticAlgebra F δ 0 →+* ℂ}
    (hτ : ∀ x, τ (algebraMap F _ x) = (v x : ℂ)) (hc : ∀ k, τ (star k) = starRingEnd ℂ (τ k)) :
    ∃ ρ : FormAlgebra δ d →+* Matrix
        (Fin (Fintype.card {i // 0 < v (d i)}) ⊕ Fin (Fintype.card {i // ¬ 0 < v (d i)}))
        (Fin (Fintype.card {i // 0 < v (d i)}) ⊕ Fin (Fintype.card {i // ¬ 0 < v (d i)})) ℂ,
      (∀ k, ρ (algebraMap (QuadraticAlgebra F δ 0) _ k) = τ k • 1) ∧
      Submodule.span ℂ (Set.range ρ) = ⊤ ∧
      ∀ a, ρ (star a) = diagonal (Sum.elim 1 (-1)) * (ρ a)ᴴ * diagonal (Sum.elim 1 (-1)) := by
  let e : Fin (Fintype.card {i // 0 < v (d i)}) ⊕ Fin (Fintype.card {i // ¬ 0 < v (d i)}) ≃ n :=
    (Equiv.sumCongr (Fintype.equivFin _).symm (Fintype.equivFin _).symm).trans (Equiv.sumCompl _)
  let w : n → ℂ := fun i => (Real.sqrt |v (d i)| : ℝ)
  have hw : ∀ i, w i ≠ 0 := fun i => by simp [w]
  let ρ : FormAlgebra δ d →+* Matrix
      (Fin (Fintype.card {i // 0 < v (d i)}) ⊕ Fin (Fintype.card {i // ¬ 0 < v (d i)}))
      (Fin (Fintype.card {i // 0 < v (d i)}) ⊕ Fin (Fintype.card {i // ¬ 0 < v (d i)})) ℂ :=
    { toFun := fun x i j => w (e j) / w (e i) * τ (x (e i) (e j))
      map_one' := by
        ext i j
        change _ * τ ((1 : Matrix n n (QuadraticAlgebra F δ 0)) (e i) (e j)) = _
        rcases eq_or_ne i j with rfl | h
        · simp [hw]
        · simp [h]
      map_mul' := fun x y => by
        ext i j
        change _ * τ (∑ k, x (e i) k * y k (e j)) = ∑ k, w (e k) / w (e i) * τ (x (e i) (e k)) *
          (w (e j) / w (e k) * τ (y (e k) (e j)))
        rw [map_sum, Finset.mul_sum, ← e.sum_comp]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [map_mul]
        field_simp [hw (e i), hw (e k)]
      map_zero' := by
        ext i j
        change _ * τ 0 = _
        simp
      map_add' := fun x y => by
        ext i j
        change _ * τ (x (e i) (e j) + y (e i) (e j)) = _ * τ _ + _ * τ _
        rw [map_add, mul_add] }
  have hρ : ∀ x i j, ρ x i j = w (e j) / w (e i) * τ (x (e i) (e j)) := fun _ _ _ => rfl
  refine ⟨ρ, fun k => ?_, eq_top_iff.2 fun M _ => ?_, fun a => ?_⟩
  · ext i j
    have h : algebraMap _ (FormAlgebra δ d) k (e i) (e j) = if e i = e j then k else 0 :=
      Matrix.algebraMap_matrix_apply
    rw [hρ, h, Matrix.smul_apply, Matrix.one_apply]
    rcases eq_or_ne i j with rfl | hij
    · simp [hw]
    · simp [hij]
  · rw [Matrix.matrix_eq_sum_single M]
    refine Submodule.sum_mem _ fun i _ => Submodule.sum_mem _ fun j _ => ?_
    let E : FormAlgebra δ d := fun a b => if e i = a ∧ e j = b then 1 else 0
    have h : Matrix.single i j (M i j) = (M i j * (w (e i) / w (e j))) • ρ E := by
      ext a b
      have hE : E (e a) (e b) = if i = a ∧ j = b then 1 else 0 := by simp [E]
      rw [Matrix.smul_apply, hρ, hE, Matrix.single, Matrix.of_apply]
      split_ifs with hab
      · obtain ⟨rfl, rfl⟩ := hab
        rw [map_one, smul_eq_mul]
        field_simp [hw (e i), hw (e j)]
      · rw [map_zero, mul_zero, smul_zero]
    rw [h]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, rfl⟩)
  · let σ : n → ℂ := fun i => if 0 < v (d i) then 1 else -1
    have hσ : ∀ i, (Sum.elim 1 (-1) i : ℂ) = σ (e i) := by
      rintro (i | i)
      · exact (if_pos ((Fintype.equivFin {i // 0 < v (d i)}).symm i).2).symm
      · exact (if_neg ((Fintype.equivFin {i // ¬ 0 < v (d i)}).symm i).2).symm
    have hd : ∀ i, (v (d i) : ℂ) = σ i * (w i * w i) := fun i => by
      have h1 : w i * w i = (|v (d i)| : ℝ) := by
        rw [← Complex.ofReal_mul, Real.mul_self_sqrt (abs_nonneg _)]
      rw [h1]
      rcases lt_or_ge 0 (v (d i)) with h | h
      · simp [σ, h, abs_of_pos h]
      · simp [σ, h.not_gt, abs_of_nonpos h]
    have hσσ : ∀ i, σ i * σ i = 1 := fun i => by simp only [σ]; split_ifs <;> simp
    have hσ0 : ∀ i, σ i ≠ 0 := fun i h => by simpa [h] using hσσ i
    have hws : ∀ i, star (w i) = w i := fun i => Complex.conj_ofReal _
    ext i j
    have h1 : τ (((d (e i) / d (e j) : Fˣ) : F) • star (a (e j) (e i))) =
        σ (e i) * (w (e i) * w (e i)) / (σ (e j) * (w (e j) * w (e j))) *
          star (τ (a (e j) (e i))) := by
      rw [Algebra.smul_def, map_mul, hτ, hc, ← hd, ← hd, Units.val_div_eq_div_val, map_div₀,
        Complex.ofReal_div]
      rfl
    rw [mul_diagonal, diagonal_mul, conjTranspose_apply, hρ, hρ, hσ, hσ, star_apply, h1, star_mul',
      star_div₀, hws, hws]
    field_simp [hw (e i), hw (e j), hσ0 (e j)]
    linear_combination (-σ (e i) * star (τ (a (e j) (e i)))) * hσσ (e j)

end Quadratic

end FormAlgebra

end ComplementaryLemmas.ShimuraClassical
