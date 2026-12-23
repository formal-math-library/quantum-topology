import Canon.Lemmas.ComplementaryLemmas.Majorana.Virasoro

/-!
# The sectors of a free fermion as universal modules

Operators on a space that satisfy the relations of the modes of a free fermion in a sector, and a
vector that the positive ones kill, determine a linear map from the states of the sector.
-/

noncomputable section

namespace ComplementaryLemmas.SpinField

open MajoranaFermion

variable {M : Type*} [AddCommGroup M] [Module ℂ M] {s : FermionSector} {b : ℤ → Module.End ℂ M}

section Algebra

variable {A : Type*} [Ring A] [Algebra ℂ A] {b : ℤ → A}

/-- Elements with the anticommutators of the modes square to the quadratic form of the modes. -/
theorem linearCombination_mul_self
    (hb : ∀ j k, b j * b k + b k * b j = if j + k + s.shift = 0 then 1 else 0) (v : ℤ →₀ ℂ) :
    Finsupp.linearCombination ℂ b v * Finsupp.linearCombination ℂ b v =
      algebraMap ℂ A (modeForm s v) := by
  have h : ∀ w, Finsupp.linearCombination ℂ b v * Finsupp.linearCombination ℂ b w +
      Finsupp.linearCombination ℂ b w * Finsupp.linearCombination ℂ b v =
        algebraMap ℂ A (QuadraticMap.polar (modeForm s) v w) := fun w => by
    induction v using Finsupp.induction_linear with
    | zero => simp
    | add x y hx hy =>
      simp only [map_add, add_mul, mul_add, QuadraticMap.polar_add_left, ← hx, ← hy]
      abel
    | single j c =>
      induction w using Finsupp.induction_linear with
      | zero => simp
      | add x y hx hy =>
        simp only [map_add, add_mul, mul_add, QuadraticMap.polar_add_right, ← hx, ← hy]
        abel
      | single k d =>
        have e : ∀ (i : ℤ) (x : ℂ), Finsupp.single i x = x • Finsupp.single i 1 := fun i x => by
          simp
        rw [e j c, e k d, QuadraticMap.polar_smul_left, QuadraticMap.polar_smul_right,
          Majorana.polar_modeForm_single, map_smul, map_smul, Finsupp.linearCombination_single,
          Finsupp.linearCombination_single, one_smul, one_smul, smul_mul_smul_comm,
          smul_mul_smul_comm, mul_comm d c, ← smul_add, hb, Algebra.algebraMap_eq_smul_one]
        split_ifs <;> simp [mul_smul]
  have h2 := h v
  rw [← two_smul ℂ, QuadraticMap.polar_self, nsmul_eq_mul, map_mul] at h2
  refine smul_right_injective A (two_ne_zero (α := ℂ)) (h2.trans ?_)
  simp [Algebra.smul_def]

/-- The homomorphism from the mode algebra of a sector that the images of the modes determine. -/
def liftModes (hb : ∀ j k, b j * b k + b k * b j = if j + k + s.shift = 0 then 1 else 0) :
    ModeAlgebra s →ₐ[ℂ] A :=
  CliffordAlgebra.lift (modeForm s) ⟨Finsupp.linearCombination ℂ b, linearCombination_mul_self hb⟩

@[simp] theorem liftModes_mode
    (hb : ∀ j k, b j * b k + b k * b j = if j + k + s.shift = 0 then 1 else 0) (k : ℤ) :
    liftModes hb (mode s k) = b k := by
  rw [liftModes, mode, CliffordAlgebra.lift_ι_apply, Finsupp.linearCombination_single, one_smul]

end Algebra

variable (hb : ∀ j k, b j * b k + b k * b j = if j + k + s.shift = 0 then 1 else 0) {m : M}
  (hm : ∀ k, 0 < 2 * k + s.shift → b k m = 0)

/-- The linear map from the states of a sector that sends the vacuum to `m` and the modes to the
operators `b`. -/
def liftSector : SectorSpace s →ₗ[ℂ] M :=
  ((annihilatorIdeal s).restrictScalars ℂ).liftQ
      (LinearMap.applyₗ m ∘ₗ (liftModes hb).toLinearMap) (fun x hx => by
        rw [Submodule.restrictScalars_mem] at hx
        change liftModes hb x m = 0
        induction hx using Submodule.span_induction with
        | mem x hx =>
          obtain ⟨k, hk, rfl⟩ := hx
          rw [liftModes_mode, hm k hk]
        | zero => rw [map_zero, LinearMap.zero_apply]
        | add x y _ _ hx hy => rw [map_add, LinearMap.add_apply, hx, hy, add_zero]
        | smul a x _ hx => rw [smul_eq_mul, map_mul, Module.End.mul_apply, hx, map_zero]) ∘ₗ
    (Submodule.Quotient.restrictScalarsEquiv ℂ (annihilatorIdeal s)).symm.toLinearMap

/-- The vacuum goes to `m`. -/
theorem liftSector_vacuum : liftSector hb hm (vacuum s) = m := by
  change liftModes hb 1 m = m
  rw [map_one, Module.End.one_apply]

/-- The modes go to the operators. -/
theorem liftSector_mode_smul (k : ℤ) (v : SectorSpace s) :
    liftSector hb hm (mode s k • v) = b k (liftSector hb hm v) := by
  obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ v
  change liftModes hb (mode s k * x) m = b k (liftModes hb x m)
  rw [map_mul, liftModes_mode, Module.End.mul_apply]

end ComplementaryLemmas.SpinField
