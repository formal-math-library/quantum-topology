/-
The unipotent class of GL(2) in the modified kernel of the trace formula.
-/
import Mathlib.LinearAlgebra.Matrix.IsDiag
import Mathlib.MeasureTheory.Group.FundamentalDomain
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.Topology.Algebra.Group.Matrix
import Mathlib.Topology.UrysohnsLemma

/-!
# The unipotent class of `GL(2)`

Let `A` be a locally compact ring, for instance the ring of adeles of the rational numbers, and let
`u a` be the upper triangular unipotent matrix with the entry `a`.  In the modified kernel of the
Borel subgroup the unipotent class enters through the identity alone, and the kernel is the integral
of `f (x⁻¹ (u a) y)` over `a`.

## Main results

* `ComplementaryLemmas.ModifiedKernel.eq_one_of_isDiag`: the identity is the only diagonal matrix in the
  unipotent class.
* `ComplementaryLemmas.ModifiedKernel.exists_integral_ne`: for the lower triangular unipotent matrix `γ`,
  which is not in the Levi subgroup, the integral of `f (c⁻¹ γ n c)` differs from that of `f (γ n)`
  for a suitable continuous `f` with compact support.
* `ComplementaryLemmas.ModifiedKernel.map_mul_eq`: a Haar measure on `A` is invariant under multiplication
  by the units of a subring with a fundamental domain of finite measure (the product formula).
* `ComplementaryLemmas.ModifiedKernel.integral_borel`: the kernel of the Borel subgroup is invariant under
  the rational upper triangular matrices.
-/

namespace ComplementaryLemmas.ModifiedKernel

open Matrix Matrix.GeneralLinearGroup MeasureTheory Topology

/-- The identity is the only diagonal matrix over a reduced ring with `(g - 1) ^ 2 = 0`. -/
theorem eq_one_of_isDiag {R : Type*} [CommRing R] [IsReduced R] {g : GL (Fin 2) R}
    (hd : (g : Matrix (Fin 2) (Fin 2) R).IsDiag)
    (hu : ((g : Matrix (Fin 2) (Fin 2) R) - 1) ^ 2 = 0) : g = 1 := by
  ext i j
  rcases eq_or_ne i j with rfl | hij
  · have h0 : ((g : Matrix (Fin 2) (Fin 2) R) i i - 1) ^ 2 = 0 := by
      have h := congrFun (congrFun hu i) i
      rw [pow_two, Matrix.mul_apply, Fintype.sum_eq_single i fun k hk => ?_] at h
      · simpa [pow_two] using h
      · rw [Matrix.sub_apply, hd hk.symm, Matrix.one_apply_ne hk.symm, sub_zero, zero_mul]
    have h1 := pow_eq_zero_iff (n := 2) two_ne_zero |>.1 h0
    simpa [sub_eq_zero] using h1
  · rw [hd hij, Units.val_one, Matrix.one_apply_ne hij]

/-- The lower triangular unipotent matrix with the entry `1`. -/
def lowerUnipotent (A : Type*) [CommRing A] : GL (Fin 2) A :=
  ⟨!![1, 0; 1, 1], !![1, 0; -1, 1], by simp [one_fin_two], by simp [one_fin_two]⟩

section Topological

variable {A : Type*} [CommRing A] [TopologicalSpace A] [IsTopologicalRing A] [T2Space A]
  [LocallyCompactSpace A] [MeasurableSpace A] [BorelSpace A]

/-- Outside the Levi subgroup the integral over the unipotent radical depends on the representative:
for `γ` lower triangular and `c` upper triangular, the integral of `f (c⁻¹ γ n c)` is not that of
`f (γ n)`. -/
theorem exists_integral_ne [Nontrivial A] (ν : Measure A) [IsFiniteMeasureOnCompacts ν]
    [ν.IsOpenPosMeasure] : ∃ f : GL (Fin 2) A → ℝ, Continuous f ∧ HasCompactSupport f ∧
      ∫ a, f ((upperRightHom 1)⁻¹ * lowerUnipotent A * upperRightHom a * upperRightHom 1) ∂ν ≠
        ∫ a, f (lowerUnipotent A * upperRightHom a) ∂ν := by
  have : LocallyCompactSpace (Matrix (Fin 2) (Fin 2) A) :=
    inferInstanceAs (LocallyCompactSpace (Fin 2 → Fin 2 → A))
  have hU : IsClosed {g : GL (Fin 2) A | g 0 0 = 0} :=
    isClosed_eq (Units.continuous_val.matrix_elem 0 0) continuous_const
  have hd : Disjoint {lowerUnipotent A} {g : GL (Fin 2) A | g 0 0 = 0} := by
    rw [Set.disjoint_singleton_left]
    exact one_ne_zero
  obtain ⟨f, hf1, hf0, hfc, hfI⟩ :=
    exists_continuous_one_zero_of_isCompact isCompact_singleton hU hd
  refine ⟨f, f.continuous, hfc, ?_⟩
  have h0 : ∀ a : A, f ((upperRightHom 1)⁻¹ * lowerUnipotent A * upperRightHom a *
      upperRightHom 1) = 0 := fun a => hf0 (by
    rw [← AddChar.map_neg_eq_inv]
    show ((upperRightHom (-1 : A) * lowerUnipotent A * upperRightHom a * upperRightHom 1 :
      GL (Fin 2) A) : Matrix (Fin 2) (Fin 2) A) 0 0 = 0
    simp [lowerUnipotent, Matrix.mul_apply, Fin.sum_univ_two])
  have hcl : IsClosedEmbedding fun a : A => lowerUnipotent A * upperRightHom a :=
    (Homeomorph.mulLeft (lowerUnipotent A)).isClosedEmbedding.comp
      (Function.LeftInverse.isClosedEmbedding (f := fun g : GL (Fin 2) A => g 0 1)
        (fun a => by simp) (Units.continuous_val.matrix_elem 0 1)
        continuous_upperRightHom)
  have hpos := (f.continuous.comp hcl.continuous).integral_pos_of_hasCompactSupport_nonneg_nonzero
    (μ := ν) (x := 0) (hfc.comp_isClosedEmbedding hcl) (fun a => (hfI _).1) (by
      have : f (lowerUnipotent A * upperRightHom 0) = 1 := by
        rw [AddChar.map_zero_eq_one, mul_one]
        exact hf1 rfl
      rw [Function.comp_apply, this]
      exact one_ne_zero)
  simp only [h0, integral_zero]
  exact hpos.ne

omit [T2Space A] in
/-- Multiplication by a unit that preserves a subgroup with a fundamental domain of finite measure
preserves the Haar measure.  For the rational numbers in their ring of adeles this is the product
formula. -/
theorem map_mul_eq [SecondCountableTopology A] (ν : Measure A) [ν.IsAddHaarMeasure]
    {Γ : AddSubgroup A} [Countable Γ] {D : Set A} (hD : IsAddFundamentalDomain Γ D ν)
    (h0 : ν D ≠ 0) (htop : ν D ≠ ⊤) (q : Aˣ) (hq : ∀ a, (q : A) * a ∈ Γ ↔ a ∈ Γ) :
    ν.map ((q : A) * ·) = ν := by
  have hcont : ∀ r : Aˣ, Continuous (AddAut.mulLeft r : A ≃+ A) := fun r =>
    continuous_const_mul (r : A)
  have hHaar : ∀ r : Aˣ, (ν.map ((r : A) * ·)).IsAddHaarMeasure := fun r =>
    (AddAut.mulLeft r : A ≃+ A).isAddHaarMeasure_map ν (hcont r) (hcont r⁻¹)
  have hsc : ∀ r : Aˣ, ν.map ((r : A) * ·) =
      Measure.addHaarScalarFactor (ν.map ((r : A) * ·)) ν • ν := fun r => by
    have := hHaar r
    exact Measure.isAddLeftInvariant_eq_smul _ ν
  have hqm : Measure.QuasiMeasurePreserving ((AddAut.mulLeft q : A ≃+ A).toEquiv.symm) ν ν := by
    refine ⟨(hcont q⁻¹).measurable, ?_⟩
    show ν.map ((↑(q⁻¹) : A) * ·) ≪ ν
    rw [hsc q⁻¹]
    exact Measure.smul_absolutelyContinuous
  have hmem : ∀ g : Γ, (↑(q⁻¹) : A) * g ∈ Γ := fun g => by
    rw [← hq, Units.mul_inv_cancel_left]
    exact g.2
  let e : Γ ≃ Γ :=
    { toFun := fun g => ⟨_, hmem g⟩
      invFun := fun g => ⟨(q : A) * g, (hq _).2 g.2⟩
      left_inv := fun g => Subtype.ext (Units.mul_inv_cancel_left _ _)
      right_inv := fun g => Subtype.ext (Units.inv_mul_cancel_left _ _) }
  have hD' := hD.image_of_equiv (AddAut.mulLeft q : A ≃+ A).toEquiv hqm e fun g x => by
    show (q : A) * ((↑(q⁻¹) : A) * g + x) = g + (q : A) * x
    rw [mul_add, Units.mul_inv_cancel_left]
  have h1 : (ν.map ((q : A) * ·)) ((AddAut.mulLeft q : A ≃+ A).toEquiv '' D) = ν D := by
    refine ((Homeomorph.smul q).toMeasurableEquiv.map_apply _).trans (congrArg ν ?_)
    exact Set.preimage_image_eq D (AddAut.mulLeft q : A ≃+ A).injective
  rw [hsc q, Measure.smul_apply, ← hD.measure_eq hD'] at h1
  have h2 : Measure.addHaarScalarFactor (ν.map ((q : A) * ·)) ν = 1 := by
    have h3 : (Measure.addHaarScalarFactor (ν.map ((q : A) * ·)) ν : ENNReal) * ν D = 1 * ν D := by
      rw [one_mul]
      exact h1
    exact_mod_cast (ENNReal.mul_left_inj h0 htop).1 h3
  rw [hsc q, h2, one_smul]

omit [T2Space A] [LocallyCompactSpace A] in
/-- The kernel of the Borel subgroup is invariant under upper triangular matrices whose quotient of
diagonal entries preserves the measure. -/
theorem integral_borel (ν : Measure A) {p : GL (Fin 2) A} {α δ : Aˣ} (h00 : p 0 0 = α)
    (h11 : p 1 1 = δ) (h10 : p 1 0 = 0) (hν : ν.map (((δ * α⁻¹ : Aˣ) : A) * ·) = ν)
    (f : GL (Fin 2) A → ℂ) (x y : GL (Fin 2) A) :
    ∫ a, f ((p * x)⁻¹ * upperRightHom a * (p * y)) ∂ν = ∫ a, f (x⁻¹ * upperRightHom a * y) ∂ν := by
  have hp (a : A) :
      upperRightHom a * p = p * upperRightHom (((δ * α⁻¹ : Aˣ) : A) * a) := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two, h00, h11, h10]
    rw [add_comm, mul_right_comm, mul_left_comm, Units.mul_inv, mul_one, mul_comm]
  have h := integral_map_equiv (μ := ν) (Homeomorph.smul (δ * α⁻¹)).toMeasurableEquiv
    fun a => f (x⁻¹ * upperRightHom a * y)
  rw [show ν.map (Homeomorph.smul (δ * α⁻¹)).toMeasurableEquiv = ν from hν] at h
  rw [h]
  congr 1
  ext a
  rw [_root_.mul_inv_rev, mul_assoc, mul_assoc, ← mul_assoc _ p, hp, ← mul_assoc p⁻¹,
    ← mul_assoc p⁻¹, inv_mul_cancel, one_mul, ← mul_assoc]
  rfl

section Radical

variable [MeasurableSpace (GL (Fin 2) A)] [BorelSpace (GL (Fin 2) A)] {N : Subgroup (GL (Fin 2) A)}

/-- The measure on the unipotent radical `N` that a measure on `A` gives. -/
noncomputable def radicalMeasure (ν : Measure A) (hN : ∀ a : A, upperRightHom a ∈ N) : Measure N :=
  ν.map fun a => ⟨upperRightHom a, hN a⟩

omit [LocallyCompactSpace A] in
/-- The parametrisation of the unipotent radical by `A` is a measurable embedding. -/
theorem measurableEmbedding_radical (hN : ∀ a : A, upperRightHom a ∈ N) :
    MeasurableEmbedding fun a : A => (⟨upperRightHom a, hN a⟩ : N) :=
  (Function.LeftInverse.isClosedEmbedding (f := fun g : N => (g : GL (Fin 2) A) 0 1)
    (fun a => by simp) ((Units.continuous_val.matrix_elem 0 1).comp continuous_subtype_val)
    (continuous_upperRightHom.subtype_mk hN)).measurableEmbedding

omit [LocallyCompactSpace A] in
/-- An integral over the unipotent radical is one over `A`. -/
theorem integral_radicalMeasure (ν : Measure A) (hN : ∀ a : A, upperRightHom a ∈ N) (φ : N → ℂ) :
    ∫ n, φ n ∂radicalMeasure ν hN = ∫ a, φ ⟨upperRightHom a, hN a⟩ ∂ν :=
  (measurableEmbedding_radical hN).integral_map φ

omit [LocallyCompactSpace A] in
/-- The measure on the unipotent radical is invariant under translations from both sides. -/
theorem map_radicalMeasure (ν : Measure A) [ν.IsAddLeftInvariant]
    (hN : ∀ a : A, upperRightHom a ∈ N) (hN' : ∀ g ∈ N, ∃ a : A, upperRightHom a = g) (g : N) :
    (radicalMeasure ν hN).map (g * ·) = radicalMeasure ν hN ∧
      (radicalMeasure ν hN).map (· * g) = radicalMeasure ν hN := by
  obtain ⟨g, hg⟩ := g
  obtain ⟨b, rfl⟩ := hN' g hg
  have hm := (measurableEmbedding_radical hN).measurable
  constructor
  · rw [radicalMeasure, Measure.map_map (measurable_const_mul _) hm]
    conv_rhs => rw [← map_add_left_eq_self ν b, Measure.map_map hm (measurable_const_add b)]
    exact congrArg (ν.map ·) (funext fun a => Subtype.ext (AddChar.map_add_eq_mul _ b a).symm)
  · rw [radicalMeasure, Measure.map_map (measurable_mul_const _) hm]
    conv_rhs => rw [← map_add_left_eq_self ν b, Measure.map_map hm (measurable_const_add b)]
    exact congrArg (ν.map ·) (funext fun a => Subtype.ext
      ((AddChar.map_add_eq_mul _ a b).symm.trans (congrArg _ (add_comm a b))))

end Radical

end Topological

end ComplementaryLemmas.ModifiedKernel
