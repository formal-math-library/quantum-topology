/-
Degrees of the elements of a weighted grid complex over a polynomial ring.
-/
import Canon.Lemmas.Dowlin.CommuteDegree
import Canon.Lemmas.Dowlin.ModelCube
import Canon.Lemmas.Dowlin.PairList

/-!
# Degrees in weighted grid complexes

With a grading `γ` of the states, variables of degree `-2` and weights that are homogeneous
polynomials, `Grid.stateProj γ d` keeps at every state `x` the monomials `U^e` with
`γ x - 2 |e| = d`.  A map with homogeneous entries shifts these projections
(`Grid.map_stateProj`); for a count of rectangles it is enough that every coefficient is
homogeneous of the right degree (`Grid.rectCount_stateProj`).

## Main declarations

* `Grid.stateProj`, `Grid.map_stateProj`, `Grid.rectCount_stateProj`.
* `Grid.IsShifted`: maps that shift the degrees.
* `Grid.exists_isHomogeneous_cellWeight`: the weight of a 2-chain is homogeneous.
* `Grid.pentMap_stateProj`.
-/

open Finset MvPolynomial Dowlin

namespace Grid

variable {n : ℕ} {σ : Type} [Fintype σ] {ι κ : Type*}

/-- The part of degree `d` of an element, for the grading `γ` of the states. -/
noncomputable def stateProj (γ : ι → ℤ) (d : ℤ) :
    (ι →₀ MvPolynomial σ ℚ) →+ (ι →₀ MvPolynomial σ ℚ) :=
  Finsupp.liftAddHom fun x =>
    (Finsupp.singleAddHom x).comp (degreePart (γ x - d)).toAddMonoidHom

/-- The value of `stateProj` on a multiple of a state. -/
@[simp]
theorem stateProj_single (γ : ι → ℤ) (d : ℤ) (x : ι)
    (c : MvPolynomial σ ℚ) :
    stateProj γ d (Finsupp.single x c) = Finsupp.single x (degreePart (γ x - d) c) := by
  simp [stateProj]

/-- The entries of `stateProj`. -/
@[simp]
theorem stateProj_apply (γ : ι → ℤ) (d : ℤ)
    (v : ι →₀ MvPolynomial σ ℚ) (y : ι) :
    stateProj γ d v y = degreePart (γ y - d) (v y) := by
  classical
  induction v using Finsupp.induction_linear with
  | zero => simp
  | add u w hu hw => simp [hu, hw]
  | single x c =>
    rw [stateProj_single, Finsupp.single_apply, Finsupp.single_apply]
    split_ifs with h <;> simp [h]

/-- A homogeneous polynomial of degree `k` lowers the degree by `2 k`. -/
theorem isDegree_stateProj (γ : ι → ℤ) {f : MvPolynomial σ ℚ} {k : ℕ}
    (hf : f.IsHomogeneous k) : IsDegree (stateProj (σ := σ) γ) f (k : ℤ) := by
  intro d v
  refine Finsupp.ext fun y => ?_
  simp only [stateProj_apply, Finsupp.smul_apply, smul_eq_mul, degreePart_mul hf]
  congr 3
  ring

/-- **A linear map with homogeneous entries shifts the degree.** -/
theorem map_stateProj {γ : ι → ℤ} {γ' : κ → ℤ} {δ : ℤ}
    (f : (ι →₀ MvPolynomial σ ℚ) →ₗ[MvPolynomial σ ℚ]
      (κ →₀ MvPolynomial σ ℚ))
    (hf : ∀ x y, f (Finsupp.single x 1) y = 0 ∨
      ∃ k : ℕ, (f (Finsupp.single x 1) y).IsHomogeneous k ∧ γ' y - 2 * k = γ x + δ)
    (d : ℤ) (v : ι →₀ MvPolynomial σ ℚ) :
    stateProj γ' (d + δ) (f v) = f (stateProj γ d v) := by
  induction v using Finsupp.induction_linear with
  | zero => simp
  | add u w hu hw => simp [hu, hw]
  | single x c =>
    rw [stateProj_single, ← Finsupp.smul_single_one x c,
      ← Finsupp.smul_single_one x (degreePart _ c), f.map_smul, f.map_smul]
    refine Finsupp.ext fun y => ?_
    simp only [stateProj_apply, Finsupp.smul_apply, smul_eq_mul]
    rcases hf x y with h | ⟨k, hk, he⟩
    · simp [h]
    · rw [mul_comm, degreePart_mul hk, mul_comm]
      congr 3
      linarith

/-- A count of rectangles whose coefficients are homogeneous shifts the degree. -/
theorem rectCount_stateProj (S : SignAssignment n) {γ γ' : Equiv.Perm (Fin n) → ℤ} {δ : ℤ}
    (c : EmptyRectB n → MvPolynomial σ ℚ)
    (hc : ∀ r, c r = 0 ∨ ∃ k : ℕ, (c r).IsHomogeneous k ∧ γ' r.tgt - 2 * k = γ r.src + δ)
    (d : ℤ) (v : Equiv.Perm (Fin n) →₀ MvPolynomial σ ℚ) :
    stateProj γ' (d + δ) (rectCount S c v) = rectCount S c (stateProj γ d v) := by
  classical
  refine map_stateProj _ (fun x y => ?_) d v
  rw [rectCount_single, Finsupp.finsetSum_apply]
  by_cases h : ∃ r : EmptyRectB n, r.src = x ∧ r.tgt = y ∧ c r ≠ 0
  · obtain ⟨r₀, h₁, h₂, h₃⟩ := h
    obtain ⟨k, hk, he⟩ := (hc r₀).resolve_left h₃
    refine Or.inr ⟨k, IsHomogeneous.sum _ _ _ fun r hr => ?_, by rw [← h₁, ← h₂, he]⟩
    rw [Finsupp.smul_apply, Finsupp.single_apply]
    split_ifs with ht
    · by_cases h0 : c r = 0
      · rw [h0, smul_zero]
        exact isHomogeneous_zero _ _ _
      · obtain ⟨l, hl, he'⟩ := (hc r).resolve_left h0
        rw [(mem_filter.1 hr).2, ht] at he'
        rw [h₁, h₂] at he
        obtain rfl : l = k := by omega
        exact (homogeneousSubmodule σ ℚ l).toAddSubgroup.zsmul_mem hl _
    · rw [smul_zero]
      exact isHomogeneous_zero _ _ _
  · refine Or.inl (sum_eq_zero fun r hr => ?_)
    rw [Finsupp.smul_apply, Finsupp.single_apply]
    split_ifs with ht
    · rw [not_not.1 fun h0 => h ⟨r, (mem_filter.1 hr).2, ht, h0⟩, smul_zero]
    · rw [smul_zero]

omit [Fintype σ] in
/-- The weight of a 2-chain without negative multiplicities is homogeneous. -/
theorem exists_isHomogeneous_cellWeight {w : Fin n × Fin n → MvPolynomial σ ℚ} {d : Fin n × Fin n → ℕ}
    (hw : ∀ p, (w p).IsHomogeneous (d p)) {C : Fin n × Fin n → ℤ} (hC : ∀ p, 0 ≤ C p) :
    ∃ k : ℕ, (cellWeight w C).IsHomogeneous k ∧
      (k : ℤ) = cellDegree (fun p => (d p : ℤ)) C := by
  refine ⟨∑ p, d p * (C p).toNat, IsHomogeneous.prod _ _ _ fun p _ => (hw p).pow _, ?_⟩
  rw [cellDegree, Nat.cast_sum]
  exact sum_congr rfl fun p _ => by rw [Nat.cast_mul, Int.toNat_of_nonneg (hC p)]

/-- The map `f` shifts the degrees by `δ`. -/
def IsShifted (γ : ι → ℤ) (γ' : κ → ℤ) (δ : ℤ)
    (f : (ι →₀ MvPolynomial σ ℚ) →ₗ[MvPolynomial σ ℚ] (κ →₀ MvPolynomial σ ℚ)) : Prop :=
  ∀ d v, stateProj γ' (d + δ) (f v) = f (stateProj γ d v)

section Shifted

variable {υ : Type*} {γ : ι → ℤ} {γ' : κ → ℤ} {γ'' : υ → ℤ} {δ δ' : ℤ}
  {f g : (ι →₀ MvPolynomial σ ℚ) →ₗ[MvPolynomial σ ℚ] (κ →₀ MvPolynomial σ ℚ)}

/-- Shifts add along composites. -/
theorem IsShifted.comp {h : (κ →₀ MvPolynomial σ ℚ) →ₗ[MvPolynomial σ ℚ] (υ →₀ MvPolynomial σ ℚ)}
    (hh : IsShifted γ' γ'' δ' h) (hf : IsShifted γ γ' δ f) :
    IsShifted γ γ'' (δ + δ') (h ∘ₗ f) :=
  fun d v => by rw [LinearMap.comp_apply, ← add_assoc, hh, hf, LinearMap.comp_apply]

/-- The negative keeps the shift. -/
theorem IsShifted.neg (hf : IsShifted γ γ' δ f) : IsShifted γ γ' δ (-f) :=
  fun d v => by simp [hf d v]

/-- A homogeneous factor of degree `k` lowers the shift by `2 k`. -/
theorem IsShifted.smul (hf : IsShifted γ γ' δ f) {a : MvPolynomial σ ℚ} {k : ℕ}
    (ha : a.IsHomogeneous k) : IsShifted γ γ' (δ - 2 * k) (a • f) := fun d v => by
  rw [LinearMap.smul_apply, show d + (δ - 2 * k) = d + δ - 2 * (k : ℤ) by ring,
    isDegree_stateProj γ' ha, hf, LinearMap.smul_apply]

/-- The shift of a map can be rewritten. -/
theorem IsShifted.of_eq (hf : IsShifted γ γ' δ f) (h : δ = δ') : IsShifted γ γ' δ' f := h ▸ hf

/-- The identity shifts by zero. -/
theorem isShifted_id : IsShifted (σ := σ) γ γ 0 LinearMap.id := fun d v => by simp

/-- Powers of a map of shift zero have shift zero. -/
theorem IsShifted.pow {f : Module.End (MvPolynomial σ ℚ) (ι →₀ MvPolynomial σ ℚ)}
    (hf : IsShifted γ γ 0 f) (i : ℕ) : IsShifted γ γ 0 (f ^ i) := by
  induction i with
  | zero => exact isShifted_id
  | succ i ih => exact (ih.comp hf).of_eq (add_zero 0)

/-- Sums over a finite set keep the shift. -/
theorem isShifted_sum {α : Type*} {s : Finset α}
    {F : α → ((ι →₀ MvPolynomial σ ℚ) →ₗ[MvPolynomial σ ℚ] (κ →₀ MvPolynomial σ ℚ))}
    (h : ∀ a ∈ s, IsShifted γ γ' δ (F a)) : IsShifted γ γ' δ (∑ a ∈ s, F a) := fun d v => by
  simp only [LinearMap.coe_sum, Finset.sum_apply, map_sum]
  exact sum_congr rfl fun a ha => h a ha d v

end Shifted

/-- A map of a commutation has degree zero, for the grading that it transports. -/
theorem pentMap_stateProj (T : SignAssignment n) {w : Fin n × Fin n → MvPolynomial σ ℚ}
    {d : Fin n × Fin n → ℕ} (hw : ∀ p, (w p).IsHomogeneous (d p)) {i j ra : Fin n}
    (hij : (i : ℕ) + 1 = j) (hbal : ∑ ρ, (d (i, ρ) : ℤ) = ∑ ρ, (d (j, ρ) : ℤ))
    {γ : Equiv.Perm (Fin n) → ℤ} (hγ : ∀ r : EmptyRectB n,
      γ r.tgt = γ r.src - 2 + 2 * cellDegree (fun p => (d p : ℤ)) r.rect.chain)
    (e : ℤ) (v : Equiv.Perm (Fin n) →₀ MvPolynomial σ ℚ) :
    stateProj (pentDegree (fun p => (d p : ℤ)) i j ra γ) e (pentMap T w i j ra v) =
      pentMap T w i j ra (stateProj γ e v) := by
  have h := rectCount_stateProj T (γ := γ) (δ := 0)
    (γ' := pentDegree (fun p => (d p : ℤ)) i j ra γ)
    (fun r => if PentCond j ra r.rect then
      -(sideSign j r.rect : MvPolynomial σ ℚ) * cellWeight w (pentChain j i ra r.rect) else 0)
    (fun r => ?_) e v
  · rw [add_zero] at h
    exact h
  by_cases hp : PentCond j ra r.rect
  · right
    obtain ⟨k, hk, he⟩ :=
      exists_isHomogeneous_cellWeight hw (fun p => pentChain_nonneg j i ra r.rect p)
    refine ⟨k, ?_, by rw [pentDegree_tgt_of_pentCond hij hbal hγ r hp, he]; ring⟩
    rw [if_pos hp]
    simpa using ((isHomogeneous_C σ ((-(sideSign j r.rect : ℤ) : ℤ) : ℚ)).mul hk)
  · exact Or.inl (if_neg hp)

end Grid
