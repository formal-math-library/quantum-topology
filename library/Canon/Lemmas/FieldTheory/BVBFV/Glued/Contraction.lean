/-
Contracting functions of finite rank against multilinear functions.
-/
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.Multilinear.Basic
import Mathlib.Analysis.Complex.Basic

/-!
# Contraction of functions of finite rank

A function of `β i ∈ A i` is of finite rank for pairings `P i` of `A i` with `B i` when it is a
finite sum `∑ c t ∏ P i (β i) (J t i)`.  If no vector of `B i` pairs to zero with all of `A i`,
the sum `∑ c t M (J t)` for a multilinear `M` does not depend on the representation.

## Main results

* `BVBFV.sum_mul_apply_eq_of_rep`: independence of the representation.
* `BVBFV.pairedValue`: the common value, linear in the function.
-/

open Function

noncomputable section

namespace BVBFV

variable {ι : Type*} [Fintype ι] {A B : ι → Type*}
  [∀ i, AddCommGroup (A i)] [∀ i, Module ℝ (A i)] [∀ i, AddCommGroup (B i)] [∀ i, Module ℝ (B i)]
  (P : ∀ i, A i →ₗ[ℝ] B i →ₗ[ℝ] ℝ)

/-- The function `Λ` is `∑ c t ∏ P i (β i) (J t i)`. -/
def IsProductRep (Λ : (∀ i, A i) → ℂ) {τ : Type} [Fintype τ] (c : τ → ℂ) (J : τ → ∀ i, B i) :
    Prop :=
  ∀ β, Λ β = ∑ t, c t * ∏ i, (P i (β i) (J t i) : ℂ)

/-- The function `Λ` has some representation of finite rank. -/
def IsRepresentable (Λ : (∀ i, A i) → ℂ) : Prop :=
  ∃ (T : ℕ) (c : Fin T → ℂ) (J : Fin T → ∀ i, B i), IsProductRep P Λ c J

variable {P}

/-- **A representation of zero contracts to zero** with every multilinear function. -/
theorem sum_mul_apply_eq_zero (hP : ∀ i w, (∀ a, P i a w = 0) → w = 0) {τ : Type} [Fintype τ]
    (c : τ → ℂ) (J : τ → ∀ i, B i) (h : ∀ β : ∀ i, A i, ∑ t, c t * ∏ i, (P i (β i) (J t i) : ℂ) = 0)
    (M : MultilinearMap ℝ B ℂ) : ∑ t, c t * M (J t) = 0 := by
  classical
  have hbasis : ∀ i, ∃ (r : ℕ) (e : Fin r → B i) (β : Fin r → A i),
      ∀ t, J t i = ∑ a, P i (β a) (J t i) • e a := by
    intro i
    set W : Submodule ℝ (B i) := Submodule.span ℝ (Set.range fun t => J t i)
    have : FiniteDimensional ℝ W := FiniteDimensional.span_of_finite ℝ (Set.finite_range _)
    set Q : W →ₗ[ℝ] A i →ₗ[ℝ] ℝ := (P i).flip ∘ₗ W.subtype
    have hQ : Injective Q := LinearMap.ker_eq_bot.1 <| LinearMap.ker_eq_bot'.2 fun w hw =>
      Subtype.ext (hP i w fun a => LinearMap.congr_fun hw a)
    let e := Module.finBasis ℝ W
    choose β hβ using fun a => LinearMap.flip_surjective_iff₁.2 hQ (e.coord a)
    refine ⟨Module.finrank ℝ W, fun a => (e a : B i), β, fun t => ?_⟩
    let w : W := ⟨J t i, Submodule.subset_span ⟨t, rfl⟩⟩
    have hco : ∀ a, P i (β a) (J t i) = e.repr w a := fun a => LinearMap.congr_fun (hβ a) w
    have he := congrArg Subtype.val (e.sum_repr w)
    simp only [Submodule.coe_sum, Submodule.coe_smul] at he
    simp only [hco]
    exact he.symm
  choose r e β hJ using hbasis
  have hexp : ∀ t, M (J t) =
      ∑ s : ∀ i, Fin (r i), (∏ i, P i (β i (s i)) (J t i)) • M fun i => e i (s i) := by
    intro t
    conv_lhs => rw [show J t = fun i => ∑ a, P i (β i a) (J t i) • e i a from funext (hJ · t)]
    rw [M.map_sum]
    exact Finset.sum_congr rfl fun s _ => M.map_smul_univ _ _
  simp only [hexp, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun s _ => ?_
  have := h fun i => β i (s i)
  calc ∑ t, c t * ((∏ i, P i (β i (s i)) (J t i)) • M fun i => e i (s i))
      = (∑ t, c t * ∏ i, (P i (β i (s i)) (J t i) : ℂ)) * M fun i => e i (s i) := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun t _ => ?_
        rw [Complex.real_smul, Complex.ofReal_prod]
        ring
    _ = 0 := by rw [this, zero_mul]

/-- **Two representations of one function contract alike.** -/
theorem sum_mul_apply_eq_of_rep (hP : ∀ i w, (∀ a, P i a w = 0) → w = 0) {Λ : (∀ i, A i) → ℂ}
    {τ σ : Type} [Fintype τ] [Fintype σ] {c : τ → ℂ} {J : τ → ∀ i, B i} {c' : σ → ℂ}
    {J' : σ → ∀ i, B i} (h : IsProductRep P Λ c J) (h' : IsProductRep P Λ c' J')
    (M : MultilinearMap ℝ B ℂ) : ∑ t, c t * M (J t) = ∑ t, c' t * M (J' t) := by
  have := sum_mul_apply_eq_zero hP (Sum.elim c fun t => -c' t) (Sum.elim J J') (fun β => by
    rw [Fintype.sum_sum_type]
    simp only [Sum.elim_inl, Sum.elim_inr, neg_mul, Finset.sum_neg_distrib]
    rw [← h β, ← h' β, add_neg_cancel]) M
  simpa [← sub_eq_add_neg, sub_eq_zero] using this

/-- A representation indexed by any finite type gives one indexed by an initial segment. -/
theorem IsProductRep.isRepresentable {Λ : (∀ i, A i) → ℂ} {τ : Type} [Fintype τ] {c : τ → ℂ}
    {J : τ → ∀ i, B i} (h : IsProductRep P Λ c J) : IsRepresentable P Λ := by
  refine ⟨Fintype.card τ, c ∘ (Fintype.equivFin τ).symm, J ∘ (Fintype.equivFin τ).symm, fun β => ?_⟩
  rw [h β]
  exact ((Fintype.equivFin τ).symm.sum_comp fun t => c t * ∏ i, (P i (β i) (J t i) : ℂ)).symm

open Classical in
/-- The contraction of a function of finite rank with a multilinear function, by any
representation; zero when there is none. -/
def pairedValue (P : ∀ i, A i →ₗ[ℝ] B i →ₗ[ℝ] ℝ) (Λ : (∀ i, A i) → ℂ)
    (M : MultilinearMap ℝ B ℂ) : ℂ :=
  if h : IsRepresentable P Λ then
    ∑ t, h.choose_spec.choose t * M (h.choose_spec.choose_spec.choose t)
  else 0

/-- **The contraction is computed by any representation.** -/
theorem pairedValue_eq (hP : ∀ i w, (∀ a, P i a w = 0) → w = 0) {Λ : (∀ i, A i) → ℂ} {τ : Type}
    [Fintype τ] {c : τ → ℂ} {J : τ → ∀ i, B i} (h : IsProductRep P Λ c J)
    (M : MultilinearMap ℝ B ℂ) : pairedValue P Λ M = ∑ t, c t * M (J t) := by
  rw [pairedValue, dif_pos h.isRepresentable]
  exact sum_mul_apply_eq_of_rep hP h.isRepresentable.choose_spec.choose_spec.choose_spec h M

/-- A finite linear combination of functions of finite rank is of finite rank, and contracts
accordingly. -/
theorem pairedValue_sum (hP : ∀ i w, (∀ a, P i a w = 0) → w = 0) {σ : Type} [Fintype σ]
    (a : σ → ℂ) {Λ : σ → (∀ i, A i) → ℂ} (h : ∀ s, IsRepresentable P (Λ s)) :
    IsRepresentable P (fun β => ∑ s, a s * Λ s β) ∧
      ∀ M, pairedValue P (fun β => ∑ s, a s * Λ s β) M = ∑ s, a s * pairedValue P (Λ s) M := by
  choose T c J hJ using h
  have hr : IsProductRep P (fun β => ∑ s, a s * Λ s β)
      (fun x : Σ s, Fin (T s) => a x.1 * c x.1 x.2) fun x => J x.1 x.2 := fun β => by
    show ∑ s, a s * Λ s β = _
    rw [Fintype.sum_sigma]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [hJ s β, Finset.mul_sum]
    exact Finset.sum_congr rfl fun t _ => (mul_assoc _ _ _).symm
  refine ⟨hr.isRepresentable, fun M => ?_⟩
  rw [pairedValue_eq hP hr, Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [pairedValue_eq hP (hJ s), Finset.mul_sum]
  exact Finset.sum_congr rfl fun t _ => mul_assoc _ _ _

/-- The contraction of a sum of two functions of finite rank. -/
theorem pairedValue_add (hP : ∀ i w, (∀ a, P i a w = 0) → w = 0) {Λ Λ' : (∀ i, A i) → ℂ}
    (h : IsRepresentable P Λ) (h' : IsRepresentable P Λ') :
    IsRepresentable P (fun β => Λ β + Λ' β) ∧
      ∀ M, pairedValue P (fun β => Λ β + Λ' β) M = pairedValue P Λ M + pairedValue P Λ' M := by
  have hs := pairedValue_sum hP (fun _ : Bool => 1) (Λ := fun s => cond s Λ Λ')
    (fun s => by cases s <;> assumption)
  simpa using hs

/-- The zero function contracts to zero. -/
theorem pairedValue_zero (hP : ∀ i w, (∀ a, P i a w = 0) → w = 0) :
    IsRepresentable P (fun _ => 0) ∧ ∀ M, pairedValue P (fun _ => 0) M = 0 := by
  have h : IsProductRep P (fun _ => 0) (Fin.elim0 : Fin 0 → ℂ) Fin.elim0 := fun β => by simp
  exact ⟨h.isRepresentable, fun M => by simp [pairedValue_eq hP h M]⟩

omit [Fintype ι] in
/-- A constant, seen on functions of no variable. -/
theorem isProductRep_of_isEmpty [IsEmpty ι] [Fintype ι] (z : ℂ) :
    IsProductRep P (fun _ => z) (fun _ : Fin 1 => z) (fun _ i => isEmptyElim i) := fun β => by
  simp

/-- **Splitting off one variable.**  A linear form in the `i₀`-th variable times a function of the
others contracts to the contraction of the latter with `M` at the representing vector. -/
theorem pairedValue_insert {k : ℕ} {A B : Fin (k + 1) → Type*}
    [∀ i, AddCommGroup (A i)] [∀ i, Module ℝ (A i)] [∀ i, AddCommGroup (B i)]
    [∀ i, Module ℝ (B i)] {P : ∀ i, A i →ₗ[ℝ] B i →ₗ[ℝ] ℝ}
    (hP : ∀ i w, (∀ a, P i a w = 0) → w = 0) (i₀ : Fin (k + 1)) (w : B i₀)
    {Λ' : (∀ j, A (i₀.succAbove j)) → ℂ}
    (h : IsRepresentable (fun j => P (i₀.succAbove j)) Λ') :
    IsRepresentable P (fun β => (P i₀ (β i₀) w : ℂ) * Λ' fun j => β (i₀.succAbove j)) ∧
      ∀ (M : MultilinearMap ℝ B ℂ) (M' : MultilinearMap ℝ (fun j => B (i₀.succAbove j)) ℂ) (a : ℂ),
        (∀ J, M (i₀.insertNth w J) = a * M' J) →
          pairedValue P (fun β => (P i₀ (β i₀) w : ℂ) * Λ' fun j => β (i₀.succAbove j)) M =
            a * pairedValue (fun j => P (i₀.succAbove j)) Λ' M' := by
  obtain ⟨T, c, J, hJ⟩ := h
  have hr : IsProductRep P (fun β => (P i₀ (β i₀) w : ℂ) * Λ' fun j => β (i₀.succAbove j)) c
      fun t => i₀.insertNth w (J t) := fun β => by
    show (P i₀ (β i₀) w : ℂ) * _ = _
    rw [hJ, Finset.mul_sum]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [Fin.prod_univ_succAbove _ i₀]
    simp only [Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove]
    ring
  refine ⟨hr.isRepresentable, fun M M' a hM => ?_⟩
  rw [pairedValue_eq hP hr, pairedValue_eq (fun j => hP _) hJ, Finset.mul_sum]
  exact Finset.sum_congr rfl fun t _ => by rw [hM]; ring

end BVBFV
