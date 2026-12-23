/-
Tests for the operator product coefficients of primary fields.
-/
import Canon.Algebra.Vertex.Virasoro.OPE
import Canon.Lemmas.Virasoro.BosonPair
import Canon.Lemmas.Virasoro.FermionPair
import Canon.Lemmas.Virasoro.ProductPrimary

/-!
# Tests for operator product coefficients

* The coordinates on the primary states are the only ones up to descendants, and they commute
  with `L_0`: in `φ(z, z̄)|β⟩` a primary state `|γ⟩` occurs at the exponents
  `(h_γ - h - h_β, h̄_γ - h̄ - h̄_β)` only.
* The vacuum has weights zero and is a unit: `C_{1β}^γ = δ_{βγ}` and `C_{α1}^γ = δ_{αγ}`.
* Example: the chiral theory `L(1, 0) ⊗ A` of central charges `(1, 0)` for a finite-dimensional
  algebra `A` with unit, whose coefficients are the structure constants of `A`.
* For `A` the group algebra of `ℤ/3` this theory is local, its coefficients are symmetric and
  associative; fields that commute at exponent zero have symmetric coefficients.
* Exchanging two fields turns `z` into `-z` in the component along a primary state; at weights zero
  the coefficients are symmetric, so the candidate with `C_{12}^0 = 5` is a theory exactly when
  `C_{21}^0 = 5`.
* Example with nonzero weights: `n` copies of an irreducible module of weight `μ²/2` and the field
  of weight zero that mixes them.
* Example with central charges `(1, 1)` and both weights nonzero, and the theory of the identity
  field on `L(1, 0) ⊗ L(1, 0)`.
* Example with nonzero exponents: the vacuum and a charged state of weight `μ²/2` of a free boson,
  whose field has `C_{11}^0 = 1` at the power `z^{-μ²}`; for `μ = 1` at the power `z^{-1}`. It is
  a theory only for integral `μ²`.
* Example with antisymmetric coefficients: two fermions of weights `(1/2, 0)` and `(0, 1/2)` and
  their product of weights `(1/2, 1/2)`.
* Non-examples: the zero space carries no theory; the zero state is never primary.
-/

noncomputable section

namespace VirasoroAlgebra

namespace OPETest

variable {Λ H : Type*} [AddCommGroup H] [Module ℂ H]
  [LieRingModule (VirasoroAlgebra × VirasoroAlgebra) H]
  [LieModule ℂ (VirasoroAlgebra × VirasoroAlgebra) H]
  {hw hwbar : Λ → ℝ} {st : Λ → H} {φ : Λ → ℝ → ℝ → Module.End ℂ H} {one : Λ}

theorem pair_smul_lie (c : ℂ) (x : VirasoroAlgebra × VirasoroAlgebra) (v : H) :
    ⁅c • x, v⁆ = c • ⁅x, v⁆ :=
  smul_lie c x v

theorem lie_zero_L_neg (n : ℤ) : ⁅L 0, L (-n)⁆ = (n : ℂ) • L (-n) := by
  rw [lie_L_L_eq_add]
  simp only [zero_sub, neg_neg, zero_add, neg_eq_zero]
  split_ifs with h
  · subst h
    simp
  · simp

omit [LieModule ℂ (VirasoroAlgebra × VirasoroAlgebra) H] in
theorem mem_descendant_left {n : ℤ} (hn : 0 < n) (v : H) :
    ⁅((L (-n), 0) : VirasoroAlgebra × VirasoroAlgebra), v⁆ ∈ descendantSpace H :=
  Submodule.subset_span ⟨n, hn, v, Or.inl rfl⟩

omit [LieModule ℂ (VirasoroAlgebra × VirasoroAlgebra) H] in
theorem mem_descendant_right {n : ℤ} (hn : 0 < n) (v : H) :
    ⁅((0, L (-n)) : VirasoroAlgebra × VirasoroAlgebra), v⁆ ∈ descendantSpace H :=
  Submodule.subset_span ⟨n, hn, v, Or.inr rfl⟩

omit [LieModule ℂ (VirasoroAlgebra × VirasoroAlgebra) H] in
/-- The coordinate of a primary state is that state's indicator. -/
theorem primaryCoord_state (S : IsPrimarySpectrum hw hwbar st) (α : Λ) :
    primaryCoord S (st α) = Finsupp.single α 1 := by
  have hm : st α ∈ Submodule.span ℂ (Set.range st) := Submodule.subset_span ⟨α, rfl⟩
  rw [primaryCoord, LinearMap.comp_apply, Submodule.projectionOnto_apply_left _ ⟨st α, hm⟩]
  exact S.linearIndependent.repr_eq_single α _ rfl

omit [LieModule ℂ (VirasoroAlgebra × VirasoroAlgebra) H] in
/-- A descendant has no primary component. -/
theorem primaryCoord_descendant (S : IsPrimarySpectrum hw hwbar st) {x : H}
    (hx : x ∈ descendantSpace H) : primaryCoord S x = 0 := by
  rw [primaryCoord, LinearMap.comp_apply,
    (Submodule.projectionOnto_apply_eq_zero_iff _).2 hx, map_zero]

omit [LieModule ℂ (VirasoroAlgebra × VirasoroAlgebra) H] in
/-- Every state is its primary components plus a descendant. -/
theorem sub_combination_mem (S : IsPrimarySpectrum hw hwbar st) (x : H) :
    x - Finsupp.linearCombination ℂ st (primaryCoord S x) ∈ descendantSpace H := by
  rw [← Submodule.projectionOnto_apply_eq_zero_iff S.isCompl, map_sub,
    primaryCoord, LinearMap.comp_apply,
    S.linearIndependent.linearCombination_repr, sub_eq_zero]
  exact (Submodule.projectionOnto_apply_left _ _).symm

omit [LieModule ℂ (VirasoroAlgebra × VirasoroAlgebra) H] in
/-- The primary components are the only coefficients with this property. -/
theorem primaryCoord_unique (S : IsPrimarySpectrum hw hwbar st) (x : H) (f : Λ →₀ ℂ)
    (h : x - Finsupp.linearCombination ℂ st f ∈ descendantSpace H) :
    primaryCoord S x = f := by
  have h0 := primaryCoord_descendant S h
  rw [map_sub, sub_eq_zero] at h0
  rw [h0]
  have h1 := LinearMap.congr_fun (show primaryCoord S ∘ₗ Finsupp.linearCombination ℂ st =
    LinearMap.id from Finsupp.lhom_ext fun a b => by
      rw [LinearMap.comp_apply, Finsupp.linearCombination_single, map_smul,
        primaryCoord_state, Finsupp.smul_single, smul_eq_mul, mul_one, LinearMap.id_apply]) f
  exact h1

/-- An element of `Vir × Vir` that keeps the descendants and has the primary states as eigenvectors
acts on the primary components by the eigenvalues. -/
theorem primaryCoord_lie (S : IsPrimarySpectrum hw hwbar st) (X : VirasoroAlgebra × VirasoroAlgebra)
    (w : Λ → ℝ) (hX : ∀ α, ⁅X, st α⁆ = (w α : ℂ) • st α)
    (hd : ∀ y ∈ descendantSpace H, ⁅X, y⁆ ∈ descendantSpace H) (x : H) (γ : Λ) :
    primaryCoord S ⁅X, x⁆ γ = (w γ : ℂ) * primaryCoord S x γ := by
  have hf : ∀ f : Λ →₀ ℂ, primaryCoord S ⁅X, Finsupp.linearCombination ℂ st f⁆ γ =
      (w γ : ℂ) * f γ := by
    intro f
    induction f using Finsupp.induction_linear with
    | zero => simp
    | add f g hf hg =>
      rw [map_add, lie_add, map_add, Finsupp.add_apply, hf, hg, Finsupp.add_apply]
      ring
    | single a b =>
      rw [Finsupp.linearCombination_single, lie_smul, hX, map_smul, map_smul,
        primaryCoord_state, Finsupp.smul_single, Finsupp.smul_single, smul_eq_mul, smul_eq_mul,
        mul_one]
      by_cases hag : a = γ
      · subst hag; rw [Finsupp.single_eq_same, Finsupp.single_eq_same]; ring
      · rw [Finsupp.single_eq_of_ne' hag, Finsupp.single_eq_of_ne' hag, mul_zero]
  have h0 := primaryCoord_descendant S (hd _ (sub_combination_mem S x))
  rw [lie_sub, map_sub, sub_eq_zero] at h0
  rw [h0]
  exact hf _

/-- `L_0` and `L̄_0` keep the descendants. -/
theorem lie_zero_mem_descendantSpace {y : H} (hy : y ∈ descendantSpace H) :
    ⁅((L 0, 0) : VirasoroAlgebra × VirasoroAlgebra), y⁆ ∈ descendantSpace H ∧
      ⁅((0, L 0) : VirasoroAlgebra × VirasoroAlgebra), y⁆ ∈ descendantSpace H := by
  induction hy using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨n, hn, v, rfl | rfl⟩ := hy
    · have hb : ⁅((L 0, 0) : VirasoroAlgebra × VirasoroAlgebra),
          ((L (-n), 0) : VirasoroAlgebra × VirasoroAlgebra)⁆ =
          ((n : ℂ)) • ((L (-n), 0) : VirasoroAlgebra × VirasoroAlgebra) := by
        simp [lie_zero_L_neg]
      have hb' : ⁅((0, L 0) : VirasoroAlgebra × VirasoroAlgebra),
          ((L (-n), 0) : VirasoroAlgebra × VirasoroAlgebra)⁆ = 0 := by
        simp [Prod.ext_iff]
      constructor
      · rw [leibniz_lie, hb, pair_smul_lie]
        exact add_mem (Submodule.smul_mem _ _ (mem_descendant_left hn v))
          (mem_descendant_left hn _)
      · rw [leibniz_lie, hb', zero_lie, zero_add]
        exact mem_descendant_left hn _
    · have hb : ⁅((0, L 0) : VirasoroAlgebra × VirasoroAlgebra),
          ((0, L (-n)) : VirasoroAlgebra × VirasoroAlgebra)⁆ =
          ((n : ℂ)) • ((0, L (-n)) : VirasoroAlgebra × VirasoroAlgebra) := by
        simp [lie_zero_L_neg]
      have hb' : ⁅((L 0, 0) : VirasoroAlgebra × VirasoroAlgebra),
          ((0, L (-n)) : VirasoroAlgebra × VirasoroAlgebra)⁆ = 0 := by
        simp [Prod.ext_iff]
      constructor
      · rw [leibniz_lie, hb', zero_lie, zero_add]
        exact mem_descendant_right hn _
      · rw [leibniz_lie, hb, pair_smul_lie]
        exact add_mem (Submodule.smul_mem _ _ (mem_descendant_right hn v))
          (mem_descendant_right hn _)
  | zero => rw [lie_zero, lie_zero]; exact ⟨zero_mem _, zero_mem _⟩
  | add a b _ _ ha hb => rw [lie_add, lie_add]; exact ⟨add_mem ha.1 hb.1, add_mem ha.2 hb.2⟩
  | smul t a _ ha =>
    rw [lie_smul, lie_smul]
    exact ⟨Submodule.smul_mem _ _ ha.1, Submodule.smul_mem _ _ ha.2⟩

/-- In `ψ(z, z̄)|β⟩` the primary state `|γ⟩` occurs only at the powers
`z^{h_γ - k - h_β} z̄^{h̄_γ - k̄ - h̄_β}`. -/
theorem coord_field_eq_zero (S : IsPrimarySpectrum hw hwbar st) {ψ : ℝ → ℝ → Module.End ℂ H}
    {k kbar : ℝ} (hψ : IsPrimaryField ψ k kbar) (β γ : Λ) {a b : ℝ}
    (hab : a ≠ hw γ - k - hw β ∨ b ≠ hwbar γ - kbar - hwbar β) :
    primaryCoord S (ψ a b (st β)) γ = 0 := by
  rcases hab with ha | hb
  · have h0 := LinearMap.congr_fun (hψ 0 a b).1 (st β)
    simp only [LinearMap.sub_apply, Module.End.mul_apply, LieModule.toEnd_apply_apply,
      LinearMap.smul_apply, Int.cast_zero, sub_zero, zero_add, mul_one, (S.2.1 β).1,
      map_smul] at h0
    have h1 := congrArg (fun y => primaryCoord S y γ) h0
    simp only [map_sub, map_smul, Finsupp.sub_apply, Finsupp.smul_apply, smul_eq_mul,
      primaryCoord_lie S _ hw (fun α => (S.2.1 α).1)
        (fun y hy => (lie_zero_mem_descendantSpace hy).1)] at h1
    have h2 : (((hw γ - k - hw β - a : ℝ)) : ℂ) * primaryCoord S (ψ a b (st β)) γ = 0 := by
      push_cast at h1 ⊢
      linear_combination h1
    rcases mul_eq_zero.1 h2 with h3 | h3
    · exact absurd (sub_eq_zero.1 (Complex.ofReal_eq_zero.1 h3)).symm ha
    · exact h3
  · have h0 := LinearMap.congr_fun (hψ 0 a b).2 (st β)
    simp only [LinearMap.sub_apply, Module.End.mul_apply, LieModule.toEnd_apply_apply,
      LinearMap.smul_apply, Int.cast_zero, sub_zero, zero_add, mul_one, (S.2.1 β).2,
      map_smul] at h0
    have h1 := congrArg (fun y => primaryCoord S y γ) h0
    simp only [map_sub, map_smul, Finsupp.sub_apply, Finsupp.smul_apply, smul_eq_mul,
      primaryCoord_lie S _ hwbar (fun α => (S.2.1 α).2)
        (fun y hy => (lie_zero_mem_descendantSpace hy).2)] at h1
    have h2 : (((hwbar γ - kbar - hwbar β - b : ℝ)) : ℂ) *
        primaryCoord S (ψ a b (st β)) γ = 0 := by
      push_cast at h1 ⊢
      linear_combination h1
    rcases mul_eq_zero.1 h2 with h3 | h3
    · exact absurd (sub_eq_zero.1 (Complex.ofReal_eq_zero.1 h3)).symm hb
    · exact h3

/-- The expansion: the component of `|γ⟩` in `φ_α(z, z̄)|β⟩` is the one term
`C_{αβ}^γ z^{h_γ-h_α-h_β} z̄^{h̄_γ-h̄_α-h̄_β}`. -/
theorem coord_field (hT : IsPrimaryFieldTheory hw hwbar st φ one) (α β γ : Λ) (a b : ℝ) :
    primaryCoord hT.1 (φ α a b (st β)) γ =
      if a = hw γ - hw α - hw β ∧ b = hwbar γ - hwbar α - hwbar β then opeCoeff hT α β γ
      else 0 := by
  split_ifs with h
  · obtain ⟨rfl, rfl⟩ := h; rfl
  · exact coord_field_eq_zero _ (hT.2.1 α) β γ (by tauto)

/-- Where `C_{αβ}^γ` does not vanish, the component along `|γ⟩` of `φ_α(z, z̄)φ_β(0)|0⟩`, the
single-valued function `C_{αβ}^γ z^s |z|^{2b}` with `b = h̄_γ - h̄_α - h̄_β`, is that of the other
order with `z` turned into `-z`, up to the sign of two half-integer spins. -/
theorem opeCoeff_swap (hT : IsPrimaryFieldTheory hw hwbar st φ one) (α β γ : Λ)
    (hC : opeCoeff hT α β γ ≠ 0) :
    ∃ s σα σβ : ℤ, 2 * (hw α - hwbar α) = σα ∧ 2 * (hw β - hwbar β) = σβ ∧
      hw γ - hw α - hw β - (hwbar γ - hwbar α - hwbar β) = s ∧ ∀ z : ℂ, z ≠ 0 →
        opeCoeff hT α β γ * z ^ s * (‖z‖ ^ (2 * (hwbar γ - hwbar α - hwbar β)) : ℝ) =
          (-1 : ℂ) ^ (σα * σβ) * (opeCoeff hT β α γ * (-z) ^ s *
            (‖-z‖ ^ (2 * (hwbar γ - hwbar α - hwbar β)) : ℝ)) := by
  obtain ⟨σ, hσ, h⟩ := hT.2.2.2.2 hT.1
  obtain ⟨s, hs, e⟩ := h α β γ hC
  refine ⟨s, σ α, σ β, hσ α, hσ β, hs, fun z _ => ?_⟩
  rw [norm_neg, show (-z : ℂ) = -1 * z by ring, mul_zpow, show opeCoeff hT α β γ =
    (-1 : ℂ) ^ (s + σ α * σ β) * opeCoeff hT β α γ from e, zpow_add₀ (by norm_num)]
  ring

/-- The translation coefficients are those of an exponential: `L_{-1}` sends the coefficient of
`z^m z̄^n` to `m + 1` times that of `z^{m+1} z̄^n`. -/
theorem lie_translationCoeff (v : H) (m n : ℕ) :
    ⁅((L (-1), 0) : VirasoroAlgebra × VirasoroAlgebra), translationCoeff v m n⁆ =
      ((m + 1 : ℕ) : ℂ) • translationCoeff v ((m + 1 : ℕ) : ℝ) n := by
  simp only [translationCoeff, Nat.floor_natCast, and_self, if_true, lie_smul, smul_smul,
    pow_succ', Module.End.mul_apply, LieModule.toEnd_apply_apply, Nat.factorial_succ]
  congr 1
  have h1 : (m.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.2 m.factorial_ne_zero
  have h2 : (n.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.2 n.factorial_ne_zero
  push_cast
  field_simp

theorem lie_one_neg_one : ⁅L 1, L (-1)⁆ = (2 : ℂ) • L 0 := by
  rw [lie_L_L_eq_add]
  norm_num

/-- The vacuum is killed by `L_{-1}`. -/
theorem lie_neg_one_one (hT : IsPrimaryFieldTheory hw hwbar st φ one) :
    ⁅((L (-1), 0) : VirasoroAlgebra × VirasoroAlgebra), st one⁆ = 0 := by
  have h := hT.2.2.2.1 one 1 0
  rw [hT.2.2.1, if_neg (by norm_num)] at h
  simpa [translationCoeff] using h.symm

/-- The vacuum is killed by `L̄_{-1}`. -/
theorem lie_neg_one_one_bar (hT : IsPrimaryFieldTheory hw hwbar st φ one) :
    ⁅((0, L (-1)) : VirasoroAlgebra × VirasoroAlgebra), st one⁆ = 0 := by
  have h := hT.2.2.2.1 one 0 1
  rw [hT.2.2.1, if_neg (by norm_num)] at h
  simpa [translationCoeff] using h.symm

/-- A state killed by `L_{-1}` and `L_1` is killed by `L_0`, so the vacuum has weight zero. -/
theorem weight_one (hT : IsPrimaryFieldTheory hw hwbar st φ one) : hw one = 0 := by
  have hb : ⁅((L 1, 0) : VirasoroAlgebra × VirasoroAlgebra),
      ((L (-1), 0) : VirasoroAlgebra × VirasoroAlgebra)⁆ =
      (2 : ℂ) • ((L 0, 0) : VirasoroAlgebra × VirasoroAlgebra) := by
    simp [lie_one_neg_one]
  have h := leibniz_lie ((L 1, 0) : VirasoroAlgebra × VirasoroAlgebra)
    ((L (-1), 0) : VirasoroAlgebra × VirasoroAlgebra) (st one)
  rw [lie_neg_one_one hT, lie_zero, (hT.1.2.2.1 _ 1 one_pos).1, lie_zero, add_zero, hb,
    pair_smul_lie, (hT.1.2.1 _).1, smul_smul] at h
  have h2 := (smul_eq_zero.1 h.symm).resolve_right (hT.1.linearIndependent.ne_zero one)
  simpa using h2

/-- The vacuum has antiholomorphic weight zero. -/
theorem weightBar_one (hT : IsPrimaryFieldTheory hw hwbar st φ one) : hwbar one = 0 := by
  have hb : ⁅((0, L 1) : VirasoroAlgebra × VirasoroAlgebra),
      ((0, L (-1)) : VirasoroAlgebra × VirasoroAlgebra)⁆ =
      (2 : ℂ) • ((0, L 0) : VirasoroAlgebra × VirasoroAlgebra) := by
    simp [lie_one_neg_one]
  have h := leibniz_lie ((0, L 1) : VirasoroAlgebra × VirasoroAlgebra)
    ((0, L (-1)) : VirasoroAlgebra × VirasoroAlgebra) (st one)
  rw [lie_neg_one_one_bar hT, lie_zero, (hT.1.2.2.1 _ 1 one_pos).2, lie_zero, add_zero, hb,
    pair_smul_lie, (hT.1.2.1 _).2, smul_smul] at h
  have h2 := (smul_eq_zero.1 h.symm).resolve_right (hT.1.linearIndependent.ne_zero one)
  simpa using h2

/-- `C_{1β}^γ = δ_{βγ}`. -/
theorem opeCoeff_one_left [DecidableEq Λ] (hT : IsPrimaryFieldTheory hw hwbar st φ one)
    (β γ : Λ) : opeCoeff hT one β γ = if β = γ then 1 else 0 := by
  classical
  rw [opeCoeff, coupling, hT.2.2.1, weight_one hT, weightBar_one hT]
  by_cases hbg : β = γ
  · subst hbg
    simp [primaryCoord_state]
  · split_ifs with h
    · rw [Module.End.one_apply, primaryCoord_state, Finsupp.single_eq_of_ne' hbg]
    · simp

/-- `C_{α1}^γ = δ_{αγ}`. -/
theorem opeCoeff_one_right [DecidableEq Λ] (hT : IsPrimaryFieldTheory hw hwbar st φ one)
    (α γ : Λ) : opeCoeff hT α one γ = if α = γ then 1 else 0 := by
  classical
  rw [opeCoeff, coupling, weight_one hT, weightBar_one hT, sub_zero, sub_zero]
  generalize hA : hw γ - hw α = a, hB : hwbar γ - hwbar α = b
  rw [hT.2.2.2.1, translationCoeff]
  by_cases hag : α = γ
  · subst hag
    rw [sub_self] at hA hB
    subst hA
    subst hB
    simp [primaryCoord_state]
  rw [if_neg hag]
  split_ifs with hab
  · rw [map_smul, Finsupp.smul_apply]
    rcases hm : ⌊a⌋₊ with _ | m
    · rcases hn : ⌊b⌋₊ with _ | n
      · simp [primaryCoord_state, hag]
      · rw [pow_zero, Module.End.one_apply, pow_succ', Module.End.mul_apply,
          LieModule.toEnd_apply_apply, primaryCoord_descendant _ (mem_descendant_right one_pos _)]
        simp
    · rw [pow_succ', Module.End.mul_apply, LieModule.toEnd_apply_apply,
        primaryCoord_descendant _ (mem_descendant_left one_pos _)]
      simp
  · simp

omit [LieModule ℂ (VirasoroAlgebra × VirasoroAlgebra) H] in
/-- The zero state is never primary. -/
theorem state_ne_zero (S : IsPrimarySpectrum hw hwbar st) (α : Λ) : st α ≠ 0 :=
  S.linearIndependent.ne_zero α

/-- The zero space carries no theory: it has no vacuum. -/
theorem not_isPrimaryFieldTheory_of_subsingleton [Subsingleton H] :
    ¬ IsPrimaryFieldTheory hw hwbar st φ one :=
  fun hT => state_ne_zero hT.1 one (Subsingleton.elim _ _)

section Example

open ChiralMultiplicity

variable (μ : ℝ) {n : ℕ}

/-- The primary states `|0⟩ ⊗ e_i`, all of weights `(μ²/2, 0)`, form a spectrum. -/
theorem isPrimarySpectrum_states :
    IsPrimarySpectrum (fun _ : Fin n => μ ^ 2 / 2) (fun _ => 0) (states μ) :=
  ⟨⟨1, 0, fun x =>
      ⟨lie_C_left μ x, (ChiralMultiplicity.lie_right μ C x).trans (zero_smul ℂ x).symm⟩⟩,
    fun i => ⟨lie_zero_states μ i, by
      rw [ChiralMultiplicity.lie_right, Complex.ofReal_zero, zero_smul]⟩,
    fun i k hk => ⟨lie_pos_states μ i k hk, ChiralMultiplicity.lie_right μ _ _⟩,
    linearIndependent_states μ, isCompl_states μ, lieSpan_states μ⟩

/-- The central charges of this state space are `(1, 0)` and no others. -/
theorem centralCharge_eq {hw hwbar : Fin 1 → ℝ} {st : Fin 1 → Space 0 1}
    (S : IsPrimarySpectrum hw hwbar st) :
    ⁅((C, 0) : VirasoroAlgebra × VirasoroAlgebra), st 0⁆ = (1 : ℂ) • st 0 ∧
      ⁅((0, C) : VirasoroAlgebra × VirasoroAlgebra), st 0⁆ = 0 ∧
      ∀ c cbar : ℂ, (∀ x : Space 0 1,
        ⁅((C, 0) : VirasoroAlgebra × VirasoroAlgebra), x⁆ = c • x ∧
          ⁅((0, C) : VirasoroAlgebra × VirasoroAlgebra), x⁆ = cbar • x) → c = 1 ∧ cbar = 0 := by
  refine ⟨lie_C_left 0 _, ChiralMultiplicity.lie_right 0 C _, fun c cbar h => ?_⟩
  have hne := state_ne_zero S 0
  have h1 := (h (st 0)).1
  have h2 := (h (st 0)).2
  rw [lie_C_left] at h1
  rw [ChiralMultiplicity.lie_right, ← zero_smul ℂ (st 0)] at h2
  exact ⟨(smul_left_injective ℂ hne h1).symm, (smul_left_injective ℂ hne h2).symm⟩

/-- Zero states are not a spectrum of this space. -/
theorem not_isPrimarySpectrum_zero :
    ¬ IsPrimarySpectrum (fun _ : Fin 1 => (0 : ℝ)) (fun _ => 0) (fun _ => (0 : Space 0 1)) :=
  fun S => state_ne_zero S 0 rfl

theorem primaryCoord_apply (v : Space μ n) (k : Fin n) :
    primaryCoord (isPrimarySpectrum_states μ) v k = component μ v k := by
  have h := sub_combination_mem (isPrimarySpectrum_states μ) v
  have h0 : component μ (v - Finsupp.linearCombination ℂ (states μ)
      (primaryCoord (isPrimarySpectrum_states μ) v)) = 0 :=
    component_eq_zero_of_mem_lowering μ h
  rw [map_sub, component_combination, sub_eq_zero] at h0
  exact (congrFun h0 k).symm

/-- At weights `(μ²/2, 0)`, also for `μ ≠ 0`, the coupling of the field `1 ⊗ A` of weight zero is
the matrix of `A`. -/
theorem coupling_mixing (A : (Fin n → ℂ) →ₗ[ℂ] (Fin n → ℂ)) (β γ : Fin n) :
    coupling (isPrimarySpectrum_states μ) (mixing μ A) 0 0 β γ = A (Pi.single β 1) γ := by
  rw [coupling, primaryCoord_apply]
  simp only [sub_zero, sub_self]
  rw [states, mixing_zero_tmul, component_tmul, vacuumCoeff_vacuum, one_smul, unitVec,
    LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply]

/-- A spectrum may have a primary state of weight `1/2`. -/
theorem exists_spectrum_weight_half :
    ∃ (hw hwbar : Fin 1 → ℝ) (st : Fin 1 → Space 1 1),
      IsPrimarySpectrum hw hwbar st ∧ hw 0 = 1 / 2 :=
  ⟨_, _, _, isPrimarySpectrum_states 1, by norm_num⟩

/-- The identity field, of weights zero, couples every primary state to itself only, whatever
its weights. -/
theorem coupling_id {Λ : Type} {H : Type} [AddCommGroup H] [Module ℂ H]
    [LieRingModule (VirasoroAlgebra × VirasoroAlgebra) H]
    [LieModule ℂ (VirasoroAlgebra × VirasoroAlgebra) H] [DecidableEq Λ]
    {hw hwbar : Λ → ℝ} {st : Λ → H} (S : IsPrimarySpectrum hw hwbar st) (β γ : Λ) :
    coupling S (fun a b => if a = 0 ∧ b = 0 then 1 else 0) 0 0 β γ = if β = γ then 1 else 0 := by
  classical
  rw [coupling]
  by_cases hbg : β = γ
  · subst hbg
    simp [primaryCoord_state]
  · split_ifs with h
    · rw [Module.End.one_apply, primaryCoord_state, Finsupp.single_eq_of_ne' hbg]
    · simp

/-- Every antiholomorphic lowering mode gives descendants. -/
theorem lie_bar_mem_descendantSpace {H : Type} [AddCommGroup H] [Module ℂ H]
    [LieRingModule (VirasoroAlgebra × VirasoroAlgebra) H]
    [LieModule ℂ (VirasoroAlgebra × VirasoroAlgebra) H] (v : H) :
    ⁅((0, L (-2)) : VirasoroAlgebra × VirasoroAlgebra), v⁆ ∈ descendantSpace H :=
  mem_descendant_right two_pos v

end Example

section Product

/-- The state `|μ⟩ ⊗ |ν⟩`, of weights `(μ²/2, ν²/2)`, is a spectrum of central charges `(1, 1)`. -/
theorem isPrimarySpectrum_product (μ ν : ℝ) :
    IsPrimarySpectrum (fun _ : Fin 1 => μ ^ 2 / 2) (fun _ => ν ^ 2 / 2)
      (fun _ => ProductPrimary.state μ ν) :=
  ⟨⟨1, 1, ProductPrimary.lie_C μ ν⟩, fun _ => ProductPrimary.lie_zero_state μ ν,
    fun _ k hk => ProductPrimary.lie_pos_state μ ν k hk,
    ProductPrimary.linearIndependent_state μ ν, ProductPrimary.isCompl_state μ ν,
    ProductPrimary.lieSpan_state μ ν⟩

/-- A spectrum may have a primary state of weights `(1/2, 2)`. -/
theorem exists_spectrum_weights :
    ∃ (hw hwbar : Fin 1 → ℝ) (st : Fin 1 → ProductPrimary.Space 1 2),
      IsPrimarySpectrum hw hwbar st ∧ hw 0 = 1 / 2 ∧ hwbar 0 = 2 :=
  ⟨_, _, _, isPrimarySpectrum_product 1 2, by norm_num, by norm_num⟩

/-- The identity field on `L(1, 0) ⊗ L(1, 0)` is a theory with one primary field, of central
charges `(1, 1)`, and `C_{00}^0 = 1`. -/
theorem exists_vacuum_theory :
    ∃ (φ : Fin 1 → ℝ → ℝ → Module.End ℂ (ProductPrimary.Space 0 0))
      (hT : IsPrimaryFieldTheory (fun _ => (0 : ℝ) ^ 2 / 2) (fun _ => (0 : ℝ) ^ 2 / 2)
        (fun _ => ProductPrimary.state 0 0) φ 0),
      opeCoeff hT 0 0 0 = 1 := by
  let φ : Fin 1 → ℝ → ℝ → Module.End ℂ (ProductPrimary.Space 0 0) := fun _ a b =>
    if a = 0 ∧ b = 0 then 1 else 0
  have hL : ⁅((L (-1), 0) : VirasoroAlgebra × VirasoroAlgebra), ProductPrimary.state 0 0⁆ = 0 := by
    rw [ProductPrimary.state, ProductPrimary.lie_left]
    have h : ⁅L (-1), FockQuotient.vacuum (((0 : ℝ)) : ℂ)⁆ = 0 := by
      rw [Complex.ofReal_zero]
      exact FockQuotient.lie_L_vacuum le_rfl
    rw [h, OuterTensor.zero_tmul]
  have hL' : ⁅((0, L (-1)) : VirasoroAlgebra × VirasoroAlgebra), ProductPrimary.state 0 0⁆ = 0 := by
    rw [ProductPrimary.state, ProductPrimary.lie_right]
    have h : ⁅L (-1), FockQuotient.vacuum (((0 : ℝ)) : ℂ)⁆ = 0 := by
      rw [Complex.ofReal_zero]
      exact FockQuotient.lie_L_vacuum le_rfl
    rw [h, OuterTensor.tmul_zero]
  have hf : IsPrimaryField (H := ProductPrimary.Space 0 0)
      (fun a b => if a = 0 ∧ b = 0 then 1 else 0) 0 0 := by
    intro m a b
    dsimp only
    constructor
    · by_cases h : (a - m) = 0 ∧ b = 0
      · rw [if_pos h, h.1]
        by_cases h' : a = 0 <;> simp [h', h.2]
      · rw [if_neg h, smul_zero]
        split_ifs <;> simp
    · by_cases h : a = 0 ∧ (b - m) = 0
      · rw [if_pos h, h.2]
        by_cases h' : b = 0 <;> simp [h', h.1]
      · rw [if_neg h, smul_zero]
        split_ifs <;> simp
  have hT : IsPrimaryFieldTheory (fun _ => (0 : ℝ) ^ 2 / 2) (fun _ => (0 : ℝ) ^ 2 / 2)
      (fun _ => ProductPrimary.state 0 0) φ 0 := by
    refine ⟨isPrimarySpectrum_product 0 0, fun _ => by simpa using hf, fun a b => rfl,
      fun _ a b => ?_, fun _ => ⟨fun _ => 0, fun _ => by simp, fun α β γ _ => ⟨0, by simp, by
        rw [Subsingleton.elim α β]; simp⟩⟩⟩
    change (if a = 0 ∧ b = 0 then (1 : Module.End ℂ (ProductPrimary.Space 0 0)) else 0)
      (ProductPrimary.state 0 0) = translationCoeff (ProductPrimary.state 0 0) a b
    rw [translationCoeff]
    by_cases hab : a = 0 ∧ b = 0
    · obtain ⟨rfl, rfl⟩ := hab
      simp
    · rw [if_neg hab, LinearMap.zero_apply]
      split_ifs with hn
      · rcases hB : ⌊b⌋₊ with _ | k
        · rcases hA : ⌊a⌋₊ with _ | j
          · rw [hA, hB, Nat.cast_zero] at hn
            exact absurd hn hab
          · rw [pow_zero, Module.End.one_apply, pow_succ, Module.End.mul_apply,
              LieModule.toEnd_apply_apply, hL, map_zero, smul_zero]
        · rw [pow_succ _ k, Module.End.mul_apply, LieModule.toEnd_apply_apply,
            hL', map_zero, map_zero, smul_zero]
      · rfl
  exact ⟨φ, hT, (opeCoeff_one_left hT 0 0).trans (if_pos rfl)⟩

end Product

section Algebra

open ChiralMultiplicity

/-- For a commutative product on `ℂ^(n+1)` with unit `e_0`, given by left multiplications,
`L(1, 0) ⊗ A` is a theory of primary fields. -/
theorem isPrimaryFieldTheory_product {n : ℕ}
    (P : Fin (n + 1) → (Fin (n + 1) → ℂ) →ₗ[ℂ] (Fin (n + 1) → ℂ))
    (h0 : P 0 = LinearMap.id) (h1 : ∀ i, P i (Pi.single 0 1) = Pi.single i 1)
    (hc : ∀ i j, P i (Pi.single j 1) = P j (Pi.single i 1)) :
    IsPrimaryFieldTheory (fun _ => (0 : ℝ) ^ 2 / 2) (fun _ => 0) (states 0)
      (fun i => mixing 0 (P i)) 0 := by
  refine ⟨isPrimarySpectrum_states 0, fun i => ?_, fun a b => ?_, fun i a b => ?_,
    fun _ => ⟨fun _ => 0, fun _ => by simp, fun α β γ _ => ⟨0, by simp, ?_⟩⟩⟩
  · simpa using isPrimaryField_mixing 0 (P i)
  · dsimp only
    rw [mixing, h0]
    split_ifs
    · exact onSecond_id 0
    · rfl
  · have hL : ∀ j, ⁅((L (-1), 0) : VirasoroAlgebra × VirasoroAlgebra),
        states (n := n + 1) 0 j⁆ = 0 := fun j => by
      rw [states, ChiralMultiplicity.lie_left]
      have h : ⁅L (-1), FockQuotient.vacuum (((0 : ℝ)) : ℂ)⁆ = 0 := by
        rw [Complex.ofReal_zero]
        exact FockQuotient.lie_L_vacuum le_rfl
      rw [h, OuterTensor.zero_tmul]
    change mixing 0 (P i) a b (states 0 0) = translationCoeff (states 0 i) a b
    rw [mixing, translationCoeff]
    by_cases hab : a = 0 ∧ b = 0
    · obtain ⟨rfl, rfl⟩ := hab
      simp only [and_self, if_true, Nat.floor_zero, Nat.cast_zero, pow_zero]
      simp only [Nat.factorial_zero, mul_one, Nat.cast_one, inv_one, one_smul,
        Module.End.one_apply]
      have h := mixing_zero_tmul (μ := 0) (P i)
        (FockQuotient.vacuum (((0 : ℝ)) : ℂ)) (unitVec 0)
      rw [mixing, if_pos ⟨rfl, rfl⟩] at h
      rw [states, h, unitVec, LinearEquiv.apply_symm_apply, h1 i]
      rfl
    · rw [if_neg hab, LinearMap.zero_apply]
      split_ifs with hn
      · rcases hB : ⌊b⌋₊ with _ | k
        · rcases hA : ⌊a⌋₊ with _ | j
          · rw [hA, hB, Nat.cast_zero] at hn
            exact absurd hn hab
          · rw [pow_zero, Module.End.one_apply, pow_succ, Module.End.mul_apply,
              LieModule.toEnd_apply_apply, hL, map_zero, smul_zero]
        · rw [pow_succ _ k, Module.End.mul_apply, LieModule.toEnd_apply_apply,
            ChiralMultiplicity.lie_right, map_zero, map_zero, smul_zero]
      · rfl
  · have hC : ∀ i j, coupling (isPrimarySpectrum_states (n := n + 1) 0) (mixing 0 (P i))
        ((0 : ℝ) ^ 2 / 2) 0 j γ = P i (Pi.single j 1) γ := fun i j => by
      simpa using coupling_mixing 0 (P i) j γ
    dsimp only
    rw [hC α β, hC β α, hc α β]
    simp

/-- The coefficients of `L(1, 0) ⊗ A` are the structure constants of `A`. -/
theorem opeCoeff_product {n : ℕ}
    (P : Fin (n + 1) → (Fin (n + 1) → ℂ) →ₗ[ℂ] (Fin (n + 1) → ℂ))
    (h0 : P 0 = LinearMap.id) (h1 : ∀ i, P i (Pi.single 0 1) = Pi.single i 1)
    (hc : ∀ i j, P i (Pi.single j 1) = P j (Pi.single i 1))
    (α β γ : Fin (n + 1)) :
    opeCoeff (isPrimaryFieldTheory_product P h0 h1 hc) α β γ = P α (Pi.single β 1) γ := by
  have h := coupling_mixing 0 (P α) β γ
  simpa [opeCoeff, coupling] using h

/-- If the fields of `α` and `β` commute at exponent zero and the weights of `γ` are the sums of
theirs, then `C_{αβ}^γ = C_{βα}^γ`. -/
theorem opeCoeff_comm_of_commute {Λ H : Type} [AddCommGroup H] [Module ℂ H]
    [LieRingModule (VirasoroAlgebra × VirasoroAlgebra) H]
    [LieModule ℂ (VirasoroAlgebra × VirasoroAlgebra) H] {hw hwbar : Λ → ℝ} {st : Λ → H}
    {φ : Λ → ℝ → ℝ → Module.End ℂ H} {one : Λ} (hT : IsPrimaryFieldTheory hw hwbar st φ one)
    {α β γ : Λ} (h : hw γ = hw α + hw β) (hbar : hwbar γ = hwbar α + hwbar β)
    (hc : Commute (φ α 0 0) (φ β 0 0)) : opeCoeff hT α β γ = opeCoeff hT β α γ := by
  have hstate : ∀ x, φ x 0 0 (st one) = st x := fun x => by
    rw [hT.2.2.2.1 x 0 0, translationCoeff]
    simp
  have key : φ α 0 0 (st β) = φ β 0 0 (st α) := by
    rw [← hstate β, ← hstate α, ← Module.End.mul_apply, ← Module.End.mul_apply, hc.eq]
  simp only [opeCoeff, coupling, h, hbar, add_sub_cancel_left, add_sub_cancel_right, sub_self,
    key]

theorem commute_onSecond {n : ℕ} {A B : (Fin n → ℂ) →ₗ[ℂ] (Fin n → ℂ)}
    (h : A ∘ₗ B = B ∘ₗ A) : Commute (onSecond 0 A) (onSecond 0 B) :=
  LinearMap.ext fun v => by
    induction v using space_induction with
    | zero => rw [map_zero, map_zero]
    | tmul m w =>
      change onSecond 0 A (onSecond 0 B (OuterTensor.tmul m w)) =
        onSecond 0 B (onSecond 0 A (OuterTensor.tmul m w))
      rw [onSecond, onSecond]
      change OuterTensor.tmul m (val.symm (A (val (val.symm (B (val w)))))) =
        OuterTensor.tmul m (val.symm (B (val (val.symm (A (val w))))))
      rw [LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply, ← LinearMap.comp_apply, h,
        LinearMap.comp_apply]
    | add p q hp hq => rw [map_add, map_add, hp, hq]

/-- A local theory: for the group algebra of `ℤ/3` all modes of any two fields commute, so the
fields commute at every two points. Its coefficients are the fusion rules `δ_{γ, α+β}`; they are
symmetric in the lower labels, and the two orders of a triple product agree. -/
theorem exists_local_theory :
    ∃ (hw hwbar : Fin 3 → ℝ) (φ : Fin 3 → ℝ → ℝ → Module.End ℂ (Space 0 3))
      (hT : IsPrimaryFieldTheory hw hwbar (states 0) φ 0),
      (∀ α β a b a' b', Commute (φ α a b) (φ β a' b')) ∧
      (∀ α β γ, opeCoeff hT α β γ = if γ = α + β then 1 else 0) ∧
      (∀ α β γ, opeCoeff hT α β γ = opeCoeff hT β α γ) ∧
      ∀ α β γ ε, ∑ δ, opeCoeff hT β γ δ * opeCoeff hT α δ ε =
        ∑ δ, opeCoeff hT α β δ * opeCoeff hT δ γ ε := by
  let P : Fin 3 → (Fin 3 → ℂ) →ₗ[ℂ] (Fin 3 → ℂ) := fun i => LinearMap.funLeft ℂ ℂ fun k => k - i
  have h0 : P 0 = LinearMap.id :=
    LinearMap.ext fun x => funext fun k => by simp [P, LinearMap.funLeft]
  have h1 : ∀ i, P i (Pi.single 0 1) = Pi.single i 1 := fun i => funext fun k => by
    simp [P, Pi.single_apply, LinearMap.funLeft_apply, sub_eq_zero]
  have hs : ∀ i j, P i (Pi.single j 1) = P j (Pi.single i 1) := fun i j => funext fun k => by
    simp [P, Pi.single_apply, LinearMap.funLeft_apply, sub_eq_iff_eq_add', add_comm]
  have hP := isPrimaryFieldTheory_product P h0 h1 hs
  have hC : ∀ α β γ, opeCoeff hP α β γ = if γ = α + β then 1 else 0 := fun α β γ => by
    rw [opeCoeff_product P h0 h1 hs]
    simp [P, Pi.single_apply, LinearMap.funLeft_apply, sub_eq_iff_eq_add']
  have hc : ∀ i j, P i ∘ₗ P j = P j ∘ₗ P i := fun i j =>
    LinearMap.ext fun x => funext fun k => by
      simp [P, LinearMap.funLeft_apply, sub_right_comm]
  refine ⟨_, _, _, hP, fun α β a b a' b' => ?_, hC, fun α β γ => ?_, fun α β γ ε => ?_⟩
  · dsimp only [mixing]
    split_ifs
    exacts [commute_onSecond (hc α β), Commute.zero_right _, Commute.zero_left _,
      Commute.zero_left _]
  · rw [hC, hC, add_comm α β]
  · calc _ = ∑ δ, (if δ = β + γ then (1 : ℂ) else 0) * (if ε = α + δ then 1 else 0) :=
          Finset.sum_congr rfl fun δ _ => by rw [hC, hC]
      _ = ∑ δ, (if δ = α + β then (1 : ℂ) else 0) * (if ε = δ + γ then 1 else 0) := by
          simp only [ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, if_true,
            add_assoc]
      _ = _ := Finset.sum_congr rfl fun δ _ => by rw [hC, hC]


/-- The left multiplications of `e_0 = 1`, `e_1`, `e_2` with `e_1 e_2 = 5 e_0`, `e_2 e_1 = b e_0`
and the other products of `e_1`, `e_2` zero. -/
def fiveProduct (b : ℂ) (i : Fin 3) : (Fin 3 → ℂ) →ₗ[ℂ] (Fin 3 → ℂ) :=
  if i = 0 then LinearMap.id else
    Matrix.toLin' (if i = 1 then !![0, 0, 5; 1, 0, 0; 0, 0, 0] else !![0, b, 0; 0, 0, 0; 1, 0, 0])

/-- In some theory of three labels `C_{12}^0 = C_{21}^0 = 5` and `C_{12}^1 = 0`: the place of the
third label matters. -/
theorem exists_opeCoeff_five :
    ∃ (hw hwbar : Fin 3 → ℝ) (φ : Fin 3 → ℝ → ℝ → Module.End ℂ (Space 0 3))
      (hT : IsPrimaryFieldTheory hw hwbar (states 0) φ 0),
      (∀ i, hw i = 0 ∧ hwbar i = 0) ∧ φ 1 0 0 (states 0 2) = (5 : ℂ) • states 0 0 ∧
        opeCoeff hT 1 2 0 = 5 ∧ opeCoeff hT 2 1 0 = 5 ∧ opeCoeff hT 1 2 1 = 0 := by
  have h1 : ∀ i, fiveProduct 5 i (Pi.single 0 1) = Pi.single i 1 := fun i => by
    fin_cases i <;> ext j <;> fin_cases j <;>
      simp [fiveProduct, Matrix.toLin'_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  have hs : ∀ i j, fiveProduct 5 i (Pi.single j 1) = fiveProduct 5 j (Pi.single i 1) := fun i j => by
    fin_cases i <;> fin_cases j <;> ext k <;> fin_cases k <;>
      simp [fiveProduct, Matrix.toLin'_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  have hP := isPrimaryFieldTheory_product (fiveProduct 5) (if_pos rfl) h1 hs
  have hC : ∀ α β γ, opeCoeff hP α β γ = fiveProduct 5 α (Pi.single β 1) γ :=
    opeCoeff_product (fiveProduct 5) (if_pos rfl) h1 hs
  refine ⟨_, _, _, hP, fun i => ⟨by norm_num, rfl⟩, ?_, ?_, ?_, ?_⟩
  · rw [states, mixing_zero_tmul, unitVec, LinearEquiv.apply_symm_apply, states]
    rw [show fiveProduct 5 1 (Pi.single 2 1) = (5 : ℂ) • Pi.single 0 1 by
      ext j; fin_cases j <;>
        simp [fiveProduct, Matrix.toLin'_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_three],
      map_smul]
    exact TensorProduct.tmul_smul _ _ _
  all_goals
    refine (hC _ _ _).trans ?_
    simp [fiveProduct, Matrix.toLin'_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_three]

/-- With `C_{21}^0 = b ≠ 5 = C_{12}^0`, also for `b = -5`, the same fields of weight zero are not
local, so they are no theory. -/
theorem not_isPrimaryFieldTheory_fiveProduct {b : ℂ} (hb : b ≠ 5) :
    ¬ IsPrimaryFieldTheory (fun _ => (0 : ℝ) ^ 2 / 2) (fun _ => 0) (states 0)
      (fun i => mixing 0 (fiveProduct b i)) 0 := by
  intro hT
  obtain ⟨σ, hσ, h⟩ := hT.2.2.2.2 hT.1
  have hσ0 : ∀ i, σ i = 0 := fun i => by
    have := hσ i
    norm_num at this
    exact_mod_cast this.symm
  have hC : ∀ α β γ, coupling hT.1 (mixing 0 (fiveProduct b α)) ((0 : ℝ) ^ 2 / 2) 0 β γ =
      fiveProduct b α (Pi.single β 1) γ := fun α β γ => by
    simpa using coupling_mixing 0 (fiveProduct b α) β γ
  have h12 : coupling hT.1 (mixing 0 (fiveProduct b 1)) ((0 : ℝ) ^ 2 / 2) 0 2 0 = 5 := by
    rw [hC]
    simp [fiveProduct, Matrix.toLin'_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  obtain ⟨s, hs, e⟩ := h 1 2 0 (by rw [h12]; norm_num)
  norm_num at hs
  have hs0 : s = 0 := by exact_mod_cast hs.symm
  rw [hC, hC, hσ0, hσ0, hs0] at e
  simp [fiveProduct, Matrix.toLin'_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_three] at e
  exact hb e.symm

end Algebra

section ChargedPair

open BosonPair

variable (μ : ℝ)

/-- The vacuum and the charged state of weight `(μ²/2, 0)` form a spectrum. -/
theorem isPrimarySpectrum_bosonPair : IsPrimarySpectrum (weight μ) (fun _ => 0) (state μ) :=
  ⟨⟨1, 0, fun x => ⟨(BosonPair.lie_C_left μ x).trans (one_smul ℂ x).symm,
      (BosonPair.lie_right μ C x).trans (zero_smul ℂ x).symm⟩⟩,
    fun i => ⟨BosonPair.lie_zero_state μ i, by
      rw [BosonPair.lie_right, Complex.ofReal_zero, zero_smul]⟩,
    fun i _ hk => ⟨BosonPair.lie_pos_state μ i hk, BosonPair.lie_right μ _ _⟩,
    linearIndependent_state μ, BosonPair.isCompl_state μ, BosonPair.lieSpan_state μ⟩

/-- The fields of the pair: the identity and the charged field. -/
def pairField : Fin 2 → ℝ → ℝ → Module.End ℂ (BosonPair.Space μ) :=
  ![fun a b => if a = 0 ∧ b = 0 then 1 else 0, charged μ]

/-- The vacuum of the pair is killed by `L_{-1}`. -/
theorem lie_neg_one_state_zero :
    ⁅((L (-1), 0) : VirasoroAlgebra × VirasoroAlgebra), state μ 0⁆ = 0 := by
  have h : ⁅L (-1), vac 0⁆ = 0 := poly_injective 0 (by
    rw [poly_lie, map_zero, poly_vac, Complex.ofReal_zero,
      Virasoro.Oscillator.L_neg_one_apply_one, zero_smul])
  simp [state, lie_mk, h]

/-- Powers of `L_{-1}` act in the second sector. -/
theorem toEnd_pow_state_one (j : ℕ) :
    ((LieModule.toEnd ℂ (VirasoroAlgebra × VirasoroAlgebra) (BosonPair.Space μ) (L (-1), 0)) ^ j)
        (state μ 1) =
      BosonPair.mk μ
        (0, ((LieModule.toEnd ℂ VirasoroAlgebra (Sector μ) (L (-1))) ^ j) (vac μ)) := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [pow_succ', Module.End.mul_apply, ih, LieModule.toEnd_apply_apply, lie_mk, lie_zero,
      pow_succ', Module.End.mul_apply, LieModule.toEnd_apply_apply]

/-- The coordinates of a state of the pair are its constant terms. -/
theorem primaryCoord_bosonPair (x : BosonPair.Space μ) (γ : Fin 2) :
    primaryCoord (isPrimarySpectrum_bosonPair μ) x γ = component μ x γ := by
  have h := component_eq_zero_of_mem_lowering μ
    (sub_combination_mem (isPrimarySpectrum_bosonPair μ) x)
  rw [map_sub, component_combination, sub_eq_zero] at h
  exact (congrFun h γ).symm

/-- The couplings of the pair are those of the charges `0` and `1` modulo `2`. -/
theorem coupling_bosonPair (α β γ : Fin 2) :
    coupling (isPrimarySpectrum_bosonPair μ) (pairField μ α) (weight μ α) 0 β γ =
      if γ = α + β then 1 else 0 := by
  rw [coupling, primaryCoord_bosonPair]
  fin_cases α
  · fin_cases β <;> fin_cases γ <;>
      simp [pairField, weight, state, component_mk, constantTerm_vac] <;>
      split_ifs <;> simp [component_mk, constantTerm_vac]
  · fin_cases β <;> fin_cases γ
    all_goals
      simp only [pairField, state, weight, charged_mk, component_mk, map_zero, sub_zero,
        Fin.zero_eta, Fin.mk_one, Matrix.cons_val_zero, Matrix.cons_val_one, if_true]
    · simp
    · rw [show μ ^ 2 / 2 - μ ^ 2 / 2 = ((0 : ℤ) : ℝ) by simp, atInt_intCast,
        show between 0 μ 0 (vac 0) = vac μ from by simpa using between_vac μ 0]
      simp [constantTerm_vac]
    · rw [show 0 - μ ^ 2 / 2 - μ ^ 2 / 2 + μ ^ 2 = ((0 : ℤ) : ℝ) by simp; ring, atInt_intCast,
        between_back_zero]
      simp [constantTerm_vac]
    · simp

/-- The pair with its two fields is a theory of primary fields when `μ²` is an integer. -/
theorem isPrimaryFieldTheory_bosonPair (hμ : ∃ n : ℤ, μ ^ 2 = n) :
    IsPrimaryFieldTheory (weight μ) (fun _ => 0) (state μ) (pairField μ) 0 := by
  refine ⟨isPrimarySpectrum_bosonPair μ, fun i => ?_, fun a b => rfl, fun i a b => ?_,
    fun _ => ?_⟩
  · fin_cases i
    · intro m a b
      dsimp only [pairField, weight, Matrix.cons_val_zero]
      constructor
      · by_cases h : (a - m) = 0 ∧ b = 0
        · simp only [Fin.zero_eta, Matrix.cons_val_zero, h.1]
          by_cases h' : a = 0 <;> simp [h', h.2]
        · simp only [Fin.zero_eta, Matrix.cons_val_zero, if_neg h, smul_zero]
          split_ifs <;> simp
      · by_cases h : a = 0 ∧ (b - m) = 0
        · simp only [Fin.zero_eta, Matrix.cons_val_zero, h.2]
          by_cases h' : b = 0 <;> simp [h', h.1]
        · simp only [Fin.zero_eta, Matrix.cons_val_zero, if_neg h, smul_zero]
          split_ifs <;> simp
    · exact isPrimaryField_charged μ
  · rw [translationCoeff]
    fin_cases i
    · simp only [pairField, Fin.zero_eta, Matrix.cons_val_zero]
      by_cases hab : a = 0 ∧ b = 0
      · obtain ⟨rfl, rfl⟩ := hab
        simp
      · rw [if_neg hab, LinearMap.zero_apply]
        split_ifs with hn
        · rcases hB : ⌊b⌋₊ with _ | k
          · rcases hA : ⌊a⌋₊ with _ | j
            · rw [hA, hB, Nat.cast_zero] at hn
              exact absurd hn hab
            · rw [pow_zero, Module.End.one_apply, pow_succ, Module.End.mul_apply,
                LieModule.toEnd_apply_apply, lie_neg_one_state_zero, map_zero, smul_zero]
          · rw [pow_succ _ k, Module.End.mul_apply, LieModule.toEnd_apply_apply,
              BosonPair.lie_right, map_zero, map_zero, smul_zero]
        · rfl
    · have hc : charged μ a b (state μ 0) =
          if b = 0 then BosonPair.mk μ (0, atInt (between 0 μ) a (vac 0)) else 0 := by
        rw [show state μ 0 = BosonPair.mk μ (vac 0, 0) from rfl, charged_mk, map_zero]
      change charged μ a b (state μ 0) = _
      rw [hc]
      by_cases hn : a = ⌊a⌋₊ ∧ b = ⌊b⌋₊
      · rw [if_pos hn]
        obtain ⟨m, rfl⟩ : ∃ m : ℕ, a = m := ⟨_, hn.1⟩
        obtain ⟨k, rfl⟩ : ∃ k : ℕ, b = k := ⟨_, hn.2⟩
        rw [Nat.floor_natCast, Nat.floor_natCast]
        rcases k with _ | k
        · rw [Nat.cast_zero, if_pos rfl, pow_zero, Module.End.one_apply, Nat.factorial_zero,
            mul_one, Fin.mk_one, toEnd_pow_state_one, ← between_vac, ← map_smul, Prod.smul_mk,
            smul_zero, inv_smul_smul₀ (Nat.cast_ne_zero.2 m.factorial_ne_zero),
            ← Int.cast_natCast (R := ℝ) m, atInt_intCast]
        · rw [if_neg (Nat.cast_ne_zero.2 k.succ_ne_zero), pow_succ _ k, Module.End.mul_apply,
            LieModule.toEnd_apply_apply, BosonPair.lie_right, map_zero, map_zero, smul_zero]
      · rw [if_neg hn]
        split_ifs with hb
        · subst hb
          by_cases ha : (⌊a⌋ : ℝ) = a
          · have hneg : ⌊a⌋ < 0 := by
              by_contra hge
              refine hn ⟨?_, by simp⟩
              rw [← ha, show ((⌊a⌋ : ℤ) : ℝ) = ((⌊a⌋.toNat : ℕ) : ℝ) by
                exact_mod_cast (Int.toNat_of_nonneg (by omega)).symm, Nat.floor_natCast]
            rw [atInt, if_pos ha, between_vac_of_neg μ hneg, Prod.mk_zero_zero, map_zero]
          · rw [atInt, if_neg ha, LinearMap.zero_apply, Prod.mk_zero_zero, map_zero]
        · rfl
  · obtain ⟨n, hn⟩ := hμ
    refine ⟨![0, n], fun i => ?_, fun α β γ hC => ?_⟩
    · fin_cases i <;> simp [weight, hn]
      ring
    rw [coupling_bosonPair] at hC ⊢
    rw [coupling_bosonPair, add_comm β α]
    have hγ : γ = α + β := by by_contra h; exact hC (if_neg h)
    subst hγ
    refine ⟨if α = 1 ∧ β = 1 then -n else 0, ?_, ?_⟩
    · fin_cases α <;> fin_cases β <;> simp [weight, hn]
      ring
    · have he : Even (-n + n * n) := by
        rw [show -n + n * n = (n - 1) * (n - 1 + 1) by ring]
        exact Int.even_mul_succ_self _
      fin_cases α <;> fin_cases β <;> simp [he.neg_one_zpow]

/-- For `μ² ∉ ℤ` the pair is no theory: the spin `μ²/2` of the charged field is neither an integer
nor a half-integer and the field is not local with itself. -/
theorem not_isPrimaryFieldTheory_bosonPair (hμ : ∀ n : ℤ, μ ^ 2 ≠ n) :
    ¬ IsPrimaryFieldTheory (weight μ) (fun _ => 0) (state μ) (pairField μ) 0 := fun hT => by
  obtain ⟨σ, hσ, -⟩ := hT.2.2.2.2 hT.1
  refine hμ (σ 1) ?_
  rw [← hσ 1]
  simp [weight]
  ring

/-- In the theory of the pair the weights are `(0, 0)` and `(μ²/2, 0)`, the product of the
charged field with itself has the leading term `z^{-μ²} |0⟩`, so `C_{11}^0 = 1` at the exponent
`h_0 - h_1 - h_1 = -μ²`, and `C_{11}^1 = 0`. -/
theorem opeCoeff_bosonPair (hμ : ∃ n : ℤ, μ ^ 2 = n) :
    weight μ 0 = 0 ∧ weight μ 1 = μ ^ 2 / 2 ∧
      pairField μ 1 (-μ ^ 2) 0 (state μ 1) = state μ 0 ∧
      opeCoeff (isPrimaryFieldTheory_bosonPair μ hμ) 1 1 0 = 1 ∧
      opeCoeff (isPrimaryFieldTheory_bosonPair μ hμ) 1 1 1 = 0 := by
  have hterm : ∀ x : ℝ, pairField μ 1 x 0 (state μ 1) =
      BosonPair.mk μ (atInt (between μ 0) (x + μ ^ 2) (vac μ), 0) := fun x => by
    rw [show state μ 1 = BosonPair.mk μ (0, vac μ) from rfl,
      show pairField μ 1 = charged μ from rfl, charged_mk, if_pos rfl, map_zero]
  have h0 : pairField μ 1 (-μ ^ 2) 0 (state μ 1) = state μ 0 := by
    rw [hterm, neg_add_cancel, show atInt (between μ 0) (0 : ℝ) = between μ 0 0 by
      simpa using atInt_intCast (between μ 0) 0, between_back_zero]
    rfl
  refine ⟨rfl, rfl, h0, ?_, ?_⟩
  · rw [opeCoeff, coupling, show weight μ 0 - weight μ 1 - weight μ 1 = -μ ^ 2 by
      simp [weight]; ring, sub_zero, sub_zero, h0, primaryCoord_state, Finsupp.single_eq_same]
  · rw [opeCoeff, coupling, sub_zero, sub_zero, hterm]
    set v := atInt (between μ 0) (weight μ 1 - weight μ 1 - weight μ 1 + μ ^ 2) (vac μ)
    have h := sub_combination_mem (isPrimarySpectrum_bosonPair μ) (BosonPair.mk μ (v, 0))
    have h1 := component_eq_zero_of_mem_lowering μ h
    rw [map_sub, component_combination, sub_eq_zero, component_mk] at h1
    simpa using (congrFun h1 1).symm

/-- A theory with a field of weight `1/2` and a coefficient `1` at the power `z^{-1}`: the
exponent is that of all three weights, `h_γ - h_α - h_β = 0 - 1/2 - 1/2`. -/
theorem exists_opeCoeff_weight_half :
    ∃ (φ : Fin 2 → ℝ → ℝ → Module.End ℂ (BosonPair.Space 1))
      (hT : IsPrimaryFieldTheory (weight 1) (fun _ => 0) (state 1) φ 0),
      weight 1 1 = 1 / 2 ∧ φ 1 (-1) 0 (state 1 1) = state 1 0 ∧ opeCoeff hT 1 1 0 = 1 := by
  have hμ : ∃ n : ℤ, (1 : ℝ) ^ 2 = n := ⟨1, by norm_num⟩
  obtain ⟨-, h1, h2, h3, -⟩ := opeCoeff_bosonPair 1 hμ
  exact ⟨_, isPrimaryFieldTheory_bosonPair 1 hμ, by rw [h1]; norm_num,
    by simpa using h2, h3⟩

end ChargedPair

section Fermions

open FermionPair

/-- The weights of the first copy on the four states of two chiral halves. -/
def leftWeight (p : Fin 2 × Fin 2) : ℝ := BosonPair.weight 1 p.1

/-- The weights of the second copy. -/
def rightWeight (p : Fin 2 × Fin 2) : ℝ := BosonPair.weight 1 p.2

/-- The states of the two halves form a spectrum of central charges `(1, 1)`. -/
theorem isPrimarySpectrum_fermions :
    IsPrimarySpectrum leftWeight rightWeight (FermionPair.state 1) :=
  ⟨⟨1, 1, FermionPair.lie_C_space 1⟩, fun p => (FermionPair.lie_state 1 p).1,
    fun p => (FermionPair.lie_state 1 p).2, FermionPair.linearIndependent_state 1,
    FermionPair.isCompl_state 1, FermionPair.lieSpan_state 1⟩

/-- The coupling of two fields of the halves: `(-1)^{p₂ q₁}` along `p + q`, else zero. -/
theorem coupling_fermions (p q r : Fin 2 × Fin 2) :
    coupling isPrimarySpectrum_fermions (FermionPair.field 1 p) (leftWeight p) (rightWeight p)
      q r = if r = p + q then (-1) ^ ((p.2 : ℕ) * q.1) else 0 := by
  have hc : ∀ x, primaryCoord isPrimarySpectrum_fermions x r = FermionPair.component 1 x r :=
    fun x => by
      have h := FermionPair.component_eq_zero_of_mem_lowering 1
        (sub_combination_mem isPrimarySpectrum_fermions x)
      rw [map_sub, FermionPair.component_combination, sub_eq_zero] at h
      exact (congrFun h r).symm
  have hp : ∀ (j : ℕ) i, (parity 1 ^ j) (chiralState 1 i) =
      ((-1 : ℂ) ^ (j * i)) • chiralState 1 i := fun j i => by
    induction j with
    | zero => simp
    | succ j ih =>
      rw [pow_succ', Module.End.mul_apply, ih, map_smul, parity_chiralState, smul_smul,
        ← pow_add]
      congr 2
      ring
  rw [coupling, hc, FermionPair.state, field_tmul, component_tmul, hp, map_smul, map_smul,
    Pi.smul_apply, smul_eq_mul, leftWeight, leftWeight, leftWeight, rightWeight, rightWeight,
    rightWeight, chiralComponent_chiralField, chiralComponent_chiralField]
  obtain ⟨r1, r2⟩ := r
  simp only [Prod.ext_iff, Prod.fst_add, Prod.snd_add]
  split_ifs <;> simp_all

/-- Translations of a pure tensor translate the two factors. -/
theorem translationCoeff_tmul (v w : Chiral 1) (a b : ℝ) :
    translationCoeff (OuterTensor.tmul v w : FermionPair.Space 1) a b =
      OuterTensor.tmul
        (if a = ⌊a⌋₊ then (⌊a⌋₊.factorial : ℂ)⁻¹ •
          ((LieModule.toEnd ℂ VirasoroAlgebra (Chiral 1) (L (-1))) ^ ⌊a⌋₊) v else 0)
        (if b = ⌊b⌋₊ then (⌊b⌋₊.factorial : ℂ)⁻¹ •
          ((LieModule.toEnd ℂ VirasoroAlgebra (Chiral 1) (L (-1))) ^ ⌊b⌋₊) w else 0) := by
  have hr : ∀ n, ((LieModule.toEnd ℂ (VirasoroAlgebra × VirasoroAlgebra) (FermionPair.Space 1)
      (0, L (-1))) ^ n) (OuterTensor.tmul v w) = OuterTensor.tmul v
        (((LieModule.toEnd ℂ VirasoroAlgebra (Chiral 1) (L (-1))) ^ n) w) := fun n => by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [pow_succ', Module.End.mul_apply, ih, LieModule.toEnd_apply_apply, FermionPair.lie_right,
        pow_succ', Module.End.mul_apply, LieModule.toEnd_apply_apply]
  have hl : ∀ n (u : Chiral 1),
      ((LieModule.toEnd ℂ (VirasoroAlgebra × VirasoroAlgebra) (FermionPair.Space 1)
        (L (-1), 0)) ^ n) (OuterTensor.tmul v u) = OuterTensor.tmul
          (((LieModule.toEnd ℂ VirasoroAlgebra (Chiral 1) (L (-1))) ^ n) v) u := fun n u => by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [pow_succ', Module.End.mul_apply, ih, LieModule.toEnd_apply_apply, FermionPair.lie_left,
        pow_succ', Module.End.mul_apply, LieModule.toEnd_apply_apply]
  rw [translationCoeff, hr, hl]
  by_cases ha : a = ⌊a⌋₊
  · by_cases hb : b = ⌊b⌋₊
    · rw [if_pos ⟨ha, hb⟩, if_pos ha, if_pos hb, FermionPair.smul_tmul, FermionPair.tmul_smul,
        smul_smul, Nat.cast_mul, mul_inv]
    · rw [if_neg fun h => hb h.2, if_neg hb, OuterTensor.tmul_zero]
  · rw [if_neg fun h => ha h.1, if_neg ha, OuterTensor.zero_tmul]

/-- Two fermions and their product are a theory of primary fields. -/
theorem isPrimaryFieldTheory_fermions :
    IsPrimaryFieldTheory leftWeight rightWeight (FermionPair.state 1) (FermionPair.field 1)
      (0, 0) := by
  refine ⟨isPrimarySpectrum_fermions, FermionPair.isPrimaryField_field 1, fun a b => ?_,
    fun p a b => ?_, fun _ => ⟨fun p => (p.1 : ℤ) - (p.2 : ℤ), fun p => ?_, fun p q r hC => ?_⟩⟩
  · refine LinearMap.ext fun x => ?_
    induction x using FermionPair.space_induction with
    | zero => simp
    | tmul v w =>
      rw [field_tmul]
      simp only [chiralField, Matrix.cons_val_zero, Fin.val_zero, pow_zero, Module.End.one_apply]
      split_ifs with ha hb hc hd <;> simp_all [OuterTensor.zero_tmul, OuterTensor.tmul_zero]
    | add u v hu hv => rw [map_add, map_add, hu, hv]
  · rw [FermionPair.state, FermionPair.state, translationCoeff_tmul, field_tmul]
    congr 1
    · have h0 : (parity (1 : ℝ) ^ (p.2 : ℕ)) (chiralState 1 0) = chiralState 1 0 := by
        obtain ⟨i, j⟩ := p
        fin_cases j <;> simp [parity_chiralState]
      rw [h0, chiralField_vacuum]
    · rw [chiralField_vacuum]
  · obtain ⟨i, j⟩ := p
    fin_cases i <;> fin_cases j <;> norm_num [leftWeight, rightWeight, BosonPair.weight]
  · rw [coupling_fermions] at hC ⊢
    rw [coupling_fermions, add_comm q p]
    have hr : r = p + q := by by_contra h; exact hC (if_neg h)
    subst hr
    rw [if_pos rfl]
    obtain ⟨i, j⟩ := p
    obtain ⟨k, l⟩ := q
    refine ⟨-((i : ℕ) * (k : ℕ) : ℤ) + ((j : ℕ) * (l : ℕ) : ℤ), ?_, ?_⟩
    · fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases l <;>
        norm_num [leftWeight, rightWeight, BosonPair.weight,
          show (1 + 1 : Fin 2) = 0 from rfl]
    · fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases l <;> norm_num

/-- In the theory of a left moving and a right moving fermion `ψ`, `ψ̄` the field `ε` of weights
`(1/2, 1/2)` occurs in `ψ ψ̄` and in `ψ̄ ψ` with opposite signs. -/
theorem exists_antisymmetric_theory :
    ∃ (φ : Fin 2 × Fin 2 → ℝ → ℝ → Module.End ℂ (FermionPair.Space 1))
      (hT : IsPrimaryFieldTheory (fun p : Fin 2 × Fin 2 => BosonPair.weight 1 p.1)
        (fun p : Fin 2 × Fin 2 => BosonPair.weight 1 p.2) (FermionPair.state 1) φ (0, 0)),
      φ (0, 1) 0 0 (FermionPair.state 1 (1, 0)) = -FermionPair.state 1 (1, 1) ∧
        opeCoeff hT (1, 0) (0, 1) (1, 1) = 1 ∧ opeCoeff hT (0, 1) (1, 0) (1, 1) = -1 := by
  refine ⟨_, isPrimaryFieldTheory_fermions, ?_, (coupling_fermions _ _ _).trans ?_,
    (coupling_fermions _ _ _).trans ?_⟩
  · have hv : BosonPair.between 0 1 0 (BosonPair.vac 0) = BosonPair.vac 1 := by
      simpa using BosonPair.between_vac 1 0
    have h0 : BosonPair.atInt (BosonPair.between 0 1) (0 : ℝ) = BosonPair.between 0 1 0 := by
      simpa using BosonPair.atInt_intCast (BosonPair.between 0 1) 0
    rw [FermionPair.state, field_tmul]
    simp [chiralField, parity_chiralState]
    simp [chiralState, vertex_mk, h0, hv, FermionPair.state, OuterTensor.tmul,
      TensorProduct.neg_tmul]
    rfl
  all_goals norm_num

end Fermions

end OPETest

end VirasoroAlgebra

end
