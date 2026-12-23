/-
The cohomology of a graded factorization is that of its quotient by the ideal of the variables.
-/
import Canon.Lemmas.Checks.MatrixFactorization.HomPairs
import Canon.MatrixFactorization.Cohomology
import Mathlib.RingTheory.MvPolynomial.Ideal

/-!
# The cohomology of `M / 𝔪M`

The cohomology of a graded factorization `M` is that of the complex `M / 𝔪M` of rational vector
spaces, where `𝔪` is the ideal of the variables.  The library writes it in the basis of `M`, by the
constant terms of the differential.

## Main definitions

* `Checks.FactorizationCohomology.residue`: the constant terms of the coordinates.

## Main results

* `Checks.FactorizationCohomology.exists_quotient_equiv`: the complex of the library is `M / 𝔪M`.
* `Checks.FactorizationCohomology.exists_class`: the cohomology consists of the classes of the
  elements of `M` that are cocycles modulo `𝔪M`, and two classes agree exactly when the elements
  differ by a coboundary modulo `𝔪M`.
-/

open MatrixFactorization MvPolynomial

namespace Checks.FactorizationCohomology

open GradedHoms

variable {ι : Type} {n : ℕ} {w : MvPolynomial ι ℚ} (M : GradedFactorization ι n w)

/-- The constant terms of the coordinates of an element of a factorization. -/
noncomputable def residue :
    M.carrier →ₛₗ[(constantCoeff : MvPolynomial ι ℚ →+* ℚ)] (M.Gen →₀ ℚ) where
  toFun x := (M.basis.repr x).mapRange constantCoeff (map_zero _)
  map_add' x y := by rw [map_add]; exact Finsupp.mapRange_add (map_add _) _ _
  map_smul' p x := by
    ext g
    simp

/-- The submodule `𝔪M` for the ideal `𝔪` of the variables. -/
noncomputable abbrev varsPart : Submodule (MvPolynomial ι ℚ) M.carrier := idealOfVars ι ℚ • ⊤

variable {M}

/-- The entries of the vector of constant terms. -/
theorem residue_apply (x : M.carrier) (g : M.Gen) :
    residue M x g = constantCoeff (M.basis.repr x g) := rfl

/-- A polynomial lies in the ideal of the variables when its constant term vanishes. -/
theorem mem_idealOfVars_iff {p : MvPolynomial ι ℚ} : p ∈ idealOfVars ι ℚ ↔ constantCoeff p = 0 := by
  rw [← pow_one (idealOfVars ι ℚ), mem_pow_idealOfVars_iff']
  refine ⟨fun h => h 0 (by simp), fun h x hx => ?_⟩
  rw [(Finsupp.degree_eq_zero_iff x).1 (Nat.lt_one_iff.1 hx)]
  exact h

/-- The constant terms of the coordinates of `x` vanish exactly when `x` lies in `𝔪M`. -/
theorem residue_eq_zero_iff {x : M.carrier} : residue M x = 0 ↔ x ∈ varsPart M := by
  constructor
  · intro h
    rw [← M.basis.linearCombination_repr x, Finsupp.linearCombination_apply]
    refine Submodule.sum_mem _ fun g _ => Submodule.smul_mem_smul (mem_idealOfVars_iff.2 ?_)
      Submodule.mem_top
    exact DFunLike.congr_fun h g
  · intro h
    refine Submodule.smul_induction_on h (fun p hp y _ => ?_) fun y z hy hz => ?_
    · rw [map_smulₛₗ, mem_idealOfVars_iff.1 hp, zero_smul]
    · rw [map_add, hy, hz, add_zero]

/-- The differential of the library is the one that `d` induces on the constant terms. -/
theorem residue_d (x : M.carrier) : residue M (M.d x) = M.dBar (residue M x) := by
  classical
  have h : (residue M).comp M.d = M.dBar.comp (residue M) := M.basis.ext fun g => by
    have hg : residue M (M.basis g) = Finsupp.single g 1 := by
      ext h
      rw [residue_apply, M.basis.repr_self, Finsupp.single_apply, Finsupp.single_apply]
      split_ifs <;> simp
    rw [LinearMap.comp_apply, LinearMap.comp_apply, hg, GradedFactorization.dBar, reduce,
      Finsupp.linearCombination_single, one_smul]
    rfl
  exact LinearMap.congr_fun h x

/-- The combinations of basis elements of parity `ε` and degree `j` are the constant terms of the
elements of `M^ε` of degree `j`. -/
theorem mem_homogeneousPart_iff {ε : ZMod 2} {j : ℤ} {v : M.Gen →₀ ℚ} :
    v ∈ M.homogeneousPart ε j ↔ ∃ x ∈ part M ε, x ∈ degreePart M j ∧ residue M x = v := by
  rw [GradedFactorization.homogeneousPart, Finsupp.mem_supported]
  constructor
  · intro hv
    have hv' : ∀ g, v g ≠ 0 → M.parity g = ε ∧ M.deg g = j := fun g hg =>
      hv (Finsupp.mem_support_iff.2 hg)
    refine ⟨M.basis.repr.symm (v.mapRange C (map_zero _)), mem_part_iff.2 fun g hg => ?_,
      fun g => ?_, ?_⟩
    · have h0 : v g = 0 := by_contra fun h => hg (hv' g h).1
      simp [h0]
    · rw [LinearEquiv.apply_symm_apply, Finsupp.mapRange_apply]
      by_cases h0 : v g = 0
      · rw [h0, map_zero]
        exact .zero _
      · rw [(hv' g h0).2, sub_self]
        exact isWeightedHomogeneous_C _ _
    · ext g
      simp [residue_apply]
  · rintro ⟨x, hx, hj, rfl⟩ g hg
    have hg' : residue M x g ≠ 0 := Finsupp.mem_support_iff.1 hg
    refine ⟨by_contra fun h => hg' (by rw [residue_apply, mem_part_iff.1 hx g h, map_zero]), ?_⟩
    have h0 := hj g hg'
    rw [map_zero] at h0
    exact (sub_eq_zero.1 h0.symm).symm

/-- Every vector consists of the constant terms of some element. -/
theorem residue_surjective : Function.Surjective (residue M) := fun v =>
  ⟨M.basis.repr.symm (v.mapRange C (map_zero _)), by ext g; simp [residue_apply]⟩

/-- **The complex of which the library takes the cohomology is `M / 𝔪M`**, with the differential
that `d` induces; the elements of parity `ε` and degree `j` of the two complexes correspond. -/
theorem exists_quotient_equiv : ∃ e : (M.carrier ⧸ varsPart M) ≃+ (M.Gen →₀ ℚ),
    (∀ (p : MvPolynomial ι ℚ) x, e (p • x) = constantCoeff p • e x) ∧
    (∀ x, e (Submodule.Quotient.mk (M.d x)) = M.dBar (e (Submodule.Quotient.mk x))) ∧
    ∀ ε j v, v ∈ M.homogeneousPart ε j ↔
      ∃ x ∈ part M ε, x ∈ degreePart M j ∧ e (Submodule.Quotient.mk x) = v := by
  let f := (varsPart M).liftQ (residue M) fun x hx => residue_eq_zero_iff.2 hx
  have hf : Function.Bijective f := by
    refine ⟨(injective_iff_map_eq_zero f).2 fun x hx => ?_, fun v => ?_⟩
    · obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ x
      exact (Submodule.Quotient.mk_eq_zero _).2 (residue_eq_zero_iff.1 hx)
    · obtain ⟨x, rfl⟩ := residue_surjective v
      exact ⟨Submodule.Quotient.mk x, rfl⟩
  exact ⟨AddEquiv.ofBijective f hf, fun p x => map_smulₛₗ f p x, residue_d,
    fun _ _ _ => mem_homogeneousPart_iff⟩

/-- **The cohomology of a graded factorization.**  An element `x` of `M^ε` of degree `j` that is a
cocycle modulo `𝔪M` has a class, every class of the parity `ε` and the degree `j` arises, and two
elements have the same class exactly when they differ by a coboundary modulo `𝔪M`. -/
theorem exists_class (ε : ZMod 2) (j : ℤ) :
    ∃ c : {x : M.carrier // x ∈ part M ε ∧ x ∈ degreePart M j ∧ M.d x ∈ varsPart M} →
      M.cohomology ε j, Function.Surjective c ∧
        ∀ x y, c x = c y ↔ ∃ z, (x : M.carrier) - y - M.d z ∈ varsPart M := by
  refine ⟨fun x => Submodule.Quotient.mk ⟨residue M x, ?_, mem_homogeneousPart_iff.2
    ⟨x, x.2.1, x.2.2.1, rfl⟩⟩, fun v => ?_, fun x y => ?_⟩
  · rw [SetLike.mem_coe, LinearMap.mem_ker, ← residue_d]
    exact residue_eq_zero_iff.2 x.2.2.2
  · obtain ⟨⟨v, hv, hv'⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ v
    obtain ⟨x, hx, hj, rfl⟩ := mem_homogeneousPart_iff.1 hv'
    exact ⟨⟨x, hx, hj, residue_eq_zero_iff.1 ((residue_d x).trans hv)⟩, rfl⟩
  · rw [Submodule.Quotient.eq]
    constructor
    · rintro ⟨u, hu⟩
      obtain ⟨z, rfl⟩ := residue_surjective u
      refine ⟨z, residue_eq_zero_iff.1 ?_⟩
      rw [map_sub, map_sub, residue_d, hu]
      exact sub_self _
    · rintro ⟨z, hz⟩
      refine ⟨residue M z, ?_⟩
      have h := residue_eq_zero_iff.2 hz
      rw [map_sub, map_sub, residue_d, sub_eq_zero] at h
      exact h.symm

end Checks.FactorizationCohomology
