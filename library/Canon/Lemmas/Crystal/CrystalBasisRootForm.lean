/-
Crystal bases of the root lattice form of an integrable highest weight module.
-/
import Canon.Crystal.CrystalBasis
import Canon.Lemmas.Crystal.CrystalBasisImage
import Canon.Lemmas.Crystal.CrystalBasisString
import Canon.Lemmas.Crystal.IntegrableUq
import Canon.Lemmas.Crystal.ModuleCrystalBasis
import Canon.Lemmas.Crystal.HighestWeight
import Canon.Lemmas.Crystal.KashiwaraModule
import Canon.Lemmas.Crystal.Loop.Output
import Canon.Lemmas.Crystal.Loop.Residues
import Canon.Lemmas.Crystal.TwoStrings
import Canon.Lemmas.QuantumGroup.IntegrableBridge

/-!
# Crystal bases of the root lattice form of `V(λ)`

The facts on the crystal bases, in the sense of `QuantumGroup.IsCrystalBasis`, of the root lattice
form `QuantumGroup.IntegrableModule.RootForm C n` of the module `V(λ)`: the pair `(L(λ), B(λ))`
is one for every lattice datum, it is the only one with the class of `v_λ`, and the pairs that
fail.  They are stated for a lattice `L` and a set `B` of classes in `L / q L`, or for the lattice
and the crystal of the root lattice form, so that they pass to the lattice and the crystal of
`QuantumGroup.IntegrableModule W lam hlam`, which has the same space and the same operators.

## Main results

* `QuantumGroup.IntegrableModule.RootForm.LoopOutput.isCrystalBasis_uqModule`: `(L(λ), B(λ))` is
  a crystal basis over the quantum group of every lattice datum.
* `QuantumGroup.IntegrableModule.RootForm.isCrystalBasis_iff_eq_crystalLattice`: it is the only
  crystal basis of `V(λ)` with the class of `v_λ`.
* `QuantumGroup.IntegrableModule.RootForm.eq_span_string_of_isCrystalBasis`,
  `eq_crystalLattice_of_uqIsCrystalBasis`: strings and uniqueness.
* `QuantumGroup.IntegrableModule.RootForm.not_isCrystalBasis_bot`, `not_isCrystalBasis_empty`,
  `not_isCrystalBasis_union_neg`, `not_isCrystalBasis_singleton`,
  `not_isCrystalBasis_prod_of_mem`: pairs that are not crystal bases.
-/

namespace QuantumGroup

namespace IntegrableModule.RootForm

open IntegrableModule (vector_ne_zero weightSpace_le_uq_weightSpace uqModule
  uqModule_isScalarTower)

open scoped Pointwise

variable {I : Type*} {C : CartanDatum I}

/-- `(L(λ), B(λ))` is a crystal basis of `V(λ)` over the quantum group of every lattice datum `R`
with a weight `wt` such that `wt (α_i) = d_i n_i`: Kashiwara's operators do not depend on the
lattice datum, and each space `V(λ)_{λ - ν}` lies in a weight space of the torus. -/
theorem LoopOutput.isCrystalBasis_uqModule (h : LoopOutput C) (n : I → ℕ) {Λ : Type*}
    [AddCommGroup Λ] (R : LatticeDatum C Λ) {wt : Λ →+ ℤ}
    (hwt : ∀ i, wt (R.root i) = (C.d i : ℤ) * n i) :
    letI := uqModule C n R hwt
    haveI := uqModule_isScalarTower C n R hwt
    IsCrystalBasis R (Carrier C n) (crystalLattice C n) (crystal C n) := by
  let _ := uqModule C n R hwt
  have _ := uqModule_isScalarTower C n R hwt
  rw [isCrystalBasis_iff_ambient, image_toAmbient_crystal]
  have hE : Uq.kashiwaraE (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero) R (Carrier C n) =
      kashiwaraE C n :=
    funext fun i => kashiwaraE_uqModule_congr C n R (RootDatum.rootLattice C) hwt
      (rootWeight_root C n) i
  have hF : Uq.kashiwaraF (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero) R (Carrier C n) =
      kashiwaraF C n :=
    funext fun i => kashiwaraF_uqModule_congr C n R (RootDatum.rootLattice C) hwt
      (rootWeight_root C n) i
  rw [hE, hF]
  exact (h.basis n).mono_weight fun ν =>
    ⟨wt - ν.sum fun j k => (k : ℤ) • R.pairing j, weightSpace_le_uq_weightSpace C n R hwt ν⟩

variable (C) (n : I → ℕ)

/-- The lattice of every crystal basis of `V(λ)` is, for every `i`, the `A₀`-span of the vectors
`F_i^(m) u`, where `u` is a weight vector of the lattice that is killed by `E_i`, of a weight
whose value on the simple root `α_i` is `d i * l`, and `0 ≤ m ≤ l`. -/
theorem eq_span_string_of_isCrystalBasis
    {L : Submodule Crystal.regularAtZero (IntegrableModule.RootForm C n)}
    {B : Set (↥L ⧸ Submodule.comap L.subtype ((RatFunc.X : RatFunc ℚ) • L))}
    (h : IsCrystalBasis (RootDatum.rootLattice C) (IntegrableModule.RootForm C n) L B) (i : I) :
    L = Submodule.span Crystal.regularAtZero
      {y : IntegrableModule.RootForm C n | ∃ (m l : ℕ) (wt : (I →₀ ℤ) →+ ℤ)
          (u : IntegrableModule.RootForm C n),
        m ≤ l ∧ wt ((RootDatum.rootLattice C).root i) = (C.d i : ℤ) * l ∧ u ∈ L ∧
        u ∈ QuantumGroup.weightSpace (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero)
          (RootDatum.rootLattice C) (IntegrableModule.RootForm C n) wt ∧
        Uq.E (RatFunc ℚ) (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero)
          (RootDatum.rootLattice C) i • u = 0 ∧
        y = Uq.dividedF (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero)
          (RootDatum.rootLattice C) (IntegrableModule.RootForm C n) i m u} :=
  h.eq_span_string i (isTypeOne C n) (exists_E_pow_smul_eq_zero C n i)
    (exists_F_pow_smul_eq_zero C n i)

/-- A crystal basis `(L, B)` of `V(λ)` with the class of `v_λ` in `B` is `(L(λ), B(λ))`: the
lattices are equal, and an element has its class in `B` exactly when it has its class in
`B(λ)`. -/
theorem eq_crystalLattice_of_uqIsCrystalBasis
    {L : Submodule Crystal.regularAtZero (IntegrableModule.RootForm C n)}
    {B : Set (↥L ⧸ Submodule.comap L.subtype ((RatFunc.X : RatFunc ℚ) • L))}
    (h : IsCrystalBasis (RootDatum.rootLattice C) (IntegrableModule.RootForm C n) L B)
    (hB : ∃ x : L, (x : IntegrableModule.RootForm C n) = vector C n ∧
      Submodule.Quotient.mk x ∈ B) :
    L = crystalLattice C n ∧
      ∀ (x : L) (y : crystalLattice C n), (x : IntegrableModule.RootForm C n) = y →
        (Submodule.Quotient.mk x ∈ B ↔ Submodule.Quotient.mk y ∈ crystal C n) :=
  eq_crystalLattice_of_image_toAmbient n ((loopOutput C).basis n)
    (isCrystalBasis_iff_ambient.mp h) hB

/-- The crystal bases of `V(λ)`: a pair `(L, B)` with the class of `v_λ` in `B` is a crystal basis
exactly when it is `(L(λ), B(λ))`, that is, when the lattices are equal and an element has its class
in `B` exactly when it has its class in `B(λ)`. -/
theorem isCrystalBasis_iff_eq_crystalLattice
    {L : Submodule Crystal.regularAtZero (IntegrableModule.RootForm C n)}
    {B : Set (↥L ⧸ Submodule.comap L.subtype ((RatFunc.X : RatFunc ℚ) • L))}
    (hB : ∃ x : L, (x : IntegrableModule.RootForm C n) = vector C n ∧
      Submodule.Quotient.mk x ∈ B) :
    IsCrystalBasis (RootDatum.rootLattice C) (IntegrableModule.RootForm C n) L B ↔
      L = crystalLattice C n ∧
        ∀ (x : L) (y : crystalLattice C n), (x : IntegrableModule.RootForm C n) = y →
          (Submodule.Quotient.mk x ∈ B ↔ Submodule.Quotient.mk y ∈ crystal C n) := by
  refine ⟨fun h => eq_crystalLattice_of_uqIsCrystalBasis C n h hB, ?_⟩
  rintro ⟨rfl, h⟩
  obtain rfl : B = crystal C n := Set.ext fun b => by
    obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ b
    exact h x x rfl
  exact (loopOutput C).uqIsCrystalBasis n

/-- The zero lattice with the empty set is not a crystal basis of `V(λ)`: the lattice of a
crystal basis spans the module over `ℚ(q)`. -/
theorem not_isCrystalBasis_bot :
    ¬ IsCrystalBasis (RootDatum.rootLattice C) (IntegrableModule.RootForm C n)
      (⊥ : Submodule Crystal.regularAtZero (IntegrableModule.RootForm C n)) ∅ := by
  intro h
  obtain ⟨S, -, hS, hL⟩ := h.lattice
  have h1 : vector C n ∈ Submodule.span (RatFunc ℚ) S := hS ▸ Submodule.mem_top
  have h2 : Submodule.span (RatFunc ℚ) S ≤ ⊥ := Submodule.span_le.mpr fun x hx => by
    have hx' : x ∈ (⊥ : Submodule Crystal.regularAtZero (IntegrableModule.RootForm C n)) :=
      hL ▸ Submodule.subset_span hx
    rw [(Submodule.mem_bot _).mp hx']
    exact zero_mem _
  exact vector_ne_zero C n ((Submodule.mem_bot _).mp (h2 h1))

/-- The class of `v_λ` in `L(λ) / q L(λ)` is a member of `B(λ)`. -/
theorem mk_mem_crystal_of_eq_vector (x : crystalLattice C n)
    (hx : (x : IntegrableModule.RootForm C n) = vector C n) :
    Submodule.Quotient.mk x ∈ crystal C n := by
  rw [mk_mem_crystal_iff, hx]
  exact mk_vector_mem_crystalImage C n

/-- `L(λ)` with the empty set is not a crystal basis of `V(λ)`: the class of `v_λ` is not zero,
so the empty set does not span `L(λ) / q L(λ)`. -/
theorem not_isCrystalBasis_empty :
    ¬ IsCrystalBasis (RootDatum.rootLattice C) (IntegrableModule.RootForm C n)
      (crystalLattice C n) ∅ := by
  intro h
  have h1 : Submodule.Quotient.mk
      (⟨vector C n, vector_mem_crystalLattice C n⟩ : crystalLattice C n) ∈
      Submodule.span ℚ (∅ : Set (↥(crystalLattice C n) ⧸
        Submodule.comap (crystalLattice C n).subtype
          ((RatFunc.X : RatFunc ℚ) • crystalLattice C n))) := by
    rw [h.basis_span]
    exact Submodule.mem_top
  rw [Submodule.span_empty, Submodule.mem_bot] at h1
  exact (mk_mem_crystal_of_eq_vector C n ⟨vector C n, vector_mem_crystalLattice C n⟩ rfl).1 h1

/-- `L(λ)` with the union of `B(λ)` and `-B(λ)` is not a crystal basis of `V(λ)`: the class of
`v_λ` and its negative are two members with sum zero. -/
theorem not_isCrystalBasis_union_neg :
    ¬ IsCrystalBasis (RootDatum.rootLattice C) (IntegrableModule.RootForm C n)
      (crystalLattice C n) (crystal C n ∪ -crystal C n) := fun h =>
  IsCrystalBasis.neg_notMem h
    (Or.inl (mk_mem_crystal_of_eq_vector C n ⟨vector C n, vector_mem_crystalLattice C n⟩ rfl))
    (Or.inr (Set.mem_neg.mpr (by
      rw [neg_neg]
      exact mk_mem_crystal_of_eq_vector C n ⟨vector C n, vector_mem_crystalLattice C n⟩ rfl)))

/-- When `n i ≥ 1`, `L(λ)` with the class of `v_λ` alone is not a crystal basis of `V(λ)`: `f̃_i`
sends the class of `v_λ` to the class of `θ_i v_λ`, which is neither zero nor the class of
`v_λ`. -/
theorem not_isCrystalBasis_singleton (i : I) (hi : 1 ≤ n i) (x : crystalLattice C n)
    (hx : (x : IntegrableModule.RootForm C n) = vector C n) :
    ¬ IsCrystalBasis (RootDatum.rootLattice C) (IntegrableModule.RootForm C n)
      (crystalLattice C n) {Submodule.Quotient.mk x} := by
  obtain rfl : x = ⟨vector C n, vector_mem_crystalLattice C n⟩ := Subtype.ext hx
  intro h
  have h1 := h.f_basis i ⟨vector C n, vector_mem_crystalLattice C n⟩ rfl
  have e : Uq.kashiwaraF (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero)
      (RootDatum.rootLattice C) (IntegrableModule.RootForm C n) i (vector C n) =
      LusztigAlgebraB.theta C i • vector C n := kashiwaraF_vector C n i
  have h2 := mk_dividedPower_theta_smul_vector_ne C n i hi one_ne_zero
  have h3 := dividedPower_theta_smul_vector_not_mem_smul_crystalLattice C n i hi
  rw [dividedPower_one] at h2 h3
  rw [dividedPower_zero, one_smul] at h2
  rw [Set.mem_singleton_iff, Crystal.mk_eq_mk_iff, Crystal.mk_eq_zero_iff] at h1
  simp only [e] at h1
  rcases h1 with h1 | h1
  · exact h2 h1
  · exact h3 ((Submodule.Quotient.mk_eq_zero _).mp h1)

/-- `(L(λ), -B(λ))` is a crystal basis of `V(λ)`, and the class of `v_λ` is not one of its
members. -/
theorem isCrystalBasis_neg_crystal :
    IsCrystalBasis (RootDatum.rootLattice C) (IntegrableModule.RootForm C n) (crystalLattice C n)
        (-crystal C n) ∧
      ∀ x : crystalLattice C n, (x : IntegrableModule.RootForm C n) = vector C n →
        Submodule.Quotient.mk x ∉ -crystal C n :=
  ⟨IsCrystalBasis.neg ((loopOutput C).uqIsCrystalBasis n), fun x hx h =>
    IsCrystalBasis.neg_notMem ((loopOutput C).uqIsCrystalBasis n)
      (mk_mem_crystal_of_eq_vector C n x hx) (Set.mem_neg.mp h)⟩

/-- On `V(λ) × V(μ)` with `n i ≥ 1`, no crystal basis with the lattice `L(λ) × L(μ)` has both the
class of `(v_λ, 0)` and the class of `(θ_i v_λ, v_μ)` among its members: `ẽ_i` sends
`(θ_i v_λ, v_μ)` to `(v_λ, 0)`, and `f̃_i` sends `(v_λ, 0)` to `(θ_i v_λ, 0)`, whose class is
another one. -/
theorem not_isCrystalBasis_prod_of_mem (m : I → ℕ) (i : I) (hi : 1 ≤ n i)
    {L₁ : Submodule Crystal.regularAtZero (IntegrableModule.RootForm C n)}
    {L₂ : Submodule Crystal.regularAtZero (IntegrableModule.RootForm C m)}
    (h₁ : L₁ = crystalLattice C n) (h₂ : L₂ = crystalLattice C m)
    {B : Set (↥(L₁.prod L₂) ⧸
      Submodule.comap (L₁.prod L₂).subtype ((RatFunc.X : RatFunc ℚ) • L₁.prod L₂))}
    (x y : ↥(L₁.prod L₂))
    (hx : (x : IntegrableModule.RootForm C n × IntegrableModule.RootForm C m) = (vector C n, 0))
    (hy : (y : IntegrableModule.RootForm C n × IntegrableModule.RootForm C m) =
      (LusztigAlgebraB.theta C i • vector C n, vector C m))
    (hxB : Submodule.Quotient.mk x ∈ B) (hyB : Submodule.Quotient.mk y ∈ B) :
    ¬ IsCrystalBasis (RootDatum.rootLattice C)
      (IntegrableModule.RootForm C n × IntegrableModule.RootForm C m) (L₁.prod L₂) B := by
  subst h₁ h₂
  intro h
  have e2 := (h.f_eq_iff i x y hxB hyB).mpr
    (congrArg Submodule.Quotient.mk (Subtype.ext (by
      change Uq.kashiwaraE _ _ _ i
        (y : IntegrableModule.RootForm C n × IntegrableModule.RootForm C m) = x
      rw [hy, kashiwaraE_prod_theta_smul_vector C n m i hi, hx])))
  rw [Crystal.mk_eq_mk_iff, Submodule.Quotient.eq] at e2
  refine prod_theta_smul_vector_sub_not_mem C n m i ?_
  rw [← kashiwaraF_prod_vector_zero C n m i, ← hx, ← hy]
  exact e2

end IntegrableModule.RootForm

end QuantumGroup
