/-
Tests for the linearised operator at a Nahm pole and its ellipticity in the edge calculus.
-/
import Canon.Gauge.NahmPole.Linearisation
import Canon.Gauge.NahmPole.Linearisation.Witnesses.RootPole
import Canon.Lemmas.FurtherTheory.NahmPole.ScaledLinearization
import Canon.Lemmas.Gauge.NahmPole.EdgeElliptic
import Canon.Lemmas.Gauge.NahmPole.HalfSpaceModel
import Canon.Lemmas.Gauge.NahmPole.PrincipalCasimir
import Canon.Lemmas.Gauge.NahmPole.StarFrame
import Canon.Lemmas.Gauge.SU2
import Canon.Lemmas.Gauge.SimpleGroup

/-!
# Tests for the linearised operator

* In every chart the operator is the linear part of the equations that define solutions, and it is
  linear in the jets.  Its gauge component on `(a, 0)` is minus the linearised `D_μ φ^μ` on
  `(0, a)`, Christoffel terms included, and on `(0, ϕ)` it is that equation on `(ϕ, 0)`.
* On the half space, at the pole `Φ = y⁻¹ ∑ tₐ dxᵃ` of `SU(2)`, the gauge component on
  `ϕ = t₂ dx⁰` is `-y⁻¹ t₃`, the equation `d_A ⋆ φ` on `a = t₂ dx⁰` is `y⁻¹ [t₂, t₁]`.
* At the zero fields `L` is `d + d*` in flat coordinates, with the six values of the star; at
  the pole `⋆ d_A ϕ` gives `-∂_y ϕ₀` on `dx¹ ∧ dx²`, and the indicial roots `-1` and `1` have the
  eigenvectors `t₁ dx⁰ - t₂ dx¹` in `a` and in `ϕ`, while `0` is no root on that pattern.
* `L₀ = y L`, also named `KapustinWitten.scaledLinearization`, is elliptic uniformly degenerate at
  fields with a Nahm pole, in particular there, and at the zero fields, there with smooth
  coefficients; it is not at fields with the worse singularity `y⁻² t₁ dx⁰`.
* There are solutions with a Nahm pole at which the term of order zero of `L₀` is continuous and not
  differentiable at `y = 0`, so the notion cannot ask for smooth terms of order zero by default.
* On the boundary `L₀` is the limit from the interior: at the pole it is the zero order
  coefficient, the indicial operator at exponent zero, which is not zero; at the zero fields it
  is zero.
* `L₀` of a linear pair takes derivatives of `a` as those of `a`; the zero operator is not
  elliptic.
* Of the operators `yᵏ (d + d*)` and their parts along some of the coordinate directions exactly
  `y (d + d*)` is elliptic uniformly degenerate.
-/

noncomputable section

namespace KapustinWitten.LinearisationSanity

open Set Filter Module
open scoped Manifold ContDiff Bundle Topology Matrix.Norms.Frobenius

set_option maxSynthPendingDepth 3

universe w

section General

variable {W : Type*} [TopologicalSpace W] [ChartedSpace (EuclideanHalfSpace 4) W]
  [IsManifold (𝓡∂ 4) ∞ W] {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸] {G : Submonoid 𝔸}
  {P : Gauge.MatrixBundle.{w} (𝓡∂ 4) W G}

/-- In every chart the operator is the linear part, at the fields, of the left sides of the
equations of `KapustinWitten.IsSolution`: the two-forms. -/
theorem linearizationAt_eq_linear_part
    (g : Bundle.ContMDiffRiemannianMetric (𝓡∂ 4) ∞ (EuclideanSpace ℝ (Fin 4))
      (fun x : W => TangentSpace (𝓡∂ 4) x))
    (F : Fields P) (φ : OpenPartialHomeomorph W (EuclideanHalfSpace 4)) (i : P.ι) (z : Coord)
    (j : OneJet 𝔸 × OneJet 𝔸) (a b : Fin 4) :
    (jetEquations (gram g φ z) (divCoeff (gram g φ) (domain φ) z) (jet (F.connectionIn φ i) z + j.1)
          (jet (F.higgsIn φ i) z + j.2)).1 a b -
        (jetEquations (gram g φ z) (divCoeff (gram g φ) (domain φ) z)
          (jet (F.connectionIn φ i) z - j.1) (jet (F.higgsIn φ i) z - j.2)).1 a b =
      (2 : ℝ) • (linearization g F φ i z j).1 a b := by
  simp only [jetEquations, linearization, jetLinearization, starTwo, jet, Prod.fst_add,
    Prod.snd_add, Prod.fst_sub, Prod.snd_sub, Pi.add_apply, Pi.sub_apply, mul_add, add_mul,
    mul_sub, sub_mul, smul_add, smul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib, two_smul]
  abel

/-- The same for the equation `D_μ φ^μ = 0`. -/
theorem linearizationAt_eq_linear_part_divergence
    (g : Bundle.ContMDiffRiemannianMetric (𝓡∂ 4) ∞ (EuclideanSpace ℝ (Fin 4))
      (fun x : W => TangentSpace (𝓡∂ 4) x))
    (F : Fields P) (φ : OpenPartialHomeomorph W (EuclideanHalfSpace 4)) (i : P.ι) (z : Coord)
    (j : OneJet 𝔸 × OneJet 𝔸) :
    (jetEquations (gram g φ z) (divCoeff (gram g φ) (domain φ) z) (jet (F.connectionIn φ i) z + j.1)
          (jet (F.higgsIn φ i) z + j.2)).2 -
        (jetEquations (gram g φ z) (divCoeff (gram g φ) (domain φ) z)
          (jet (F.connectionIn φ i) z - j.1) (jet (F.higgsIn φ i) z - j.2)).2 =
      (2 : ℝ) • (linearization g F φ i z j).2.1 := by
  simp only [jetEquations, linearization, jetLinearization, divergence, jet,
    Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub, Pi.add_apply, Pi.sub_apply, mul_add,
    add_mul, mul_sub, sub_mul, smul_add, smul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    two_smul]
  abel

/-- The operator is linear in the jets. -/
theorem linearizationAt_linear
    (g : Bundle.ContMDiffRiemannianMetric (𝓡∂ 4) ∞ (EuclideanSpace ℝ (Fin 4))
      (fun x : W => TangentSpace (𝓡∂ 4) x))
    (F : Fields P) (φ : OpenPartialHomeomorph W (EuclideanHalfSpace 4)) (i : P.ι) (z : Coord)
    (r : ℝ) (j j' : OneJet 𝔸 × OneJet 𝔸) :
    linearization g F φ i z (r • j + j') =
      r • linearization g F φ i z j + linearization g F φ i z j' := by
  simp only [linearization, linearization_add, linearization_smul]

/-- The gauge component on `(a, 0)` is minus the equation `D_μ φ^μ` linearised on `(0, a)`, in
every chart, metric and fields: both are the covariant divergence of `a`. -/
theorem linearizationAt_gauge_eq_neg
    (g : Bundle.ContMDiffRiemannianMetric (𝓡∂ 4) ∞ (EuclideanSpace ℝ (Fin 4))
      (fun x : W => TangentSpace (𝓡∂ 4) x))
    (F : Fields P) (φ : OpenPartialHomeomorph W (EuclideanHalfSpace 4)) (i : P.ι) (z : Coord)
    (j : OneJet 𝔸) :
    (linearization g F φ i z (j, 0)).2.2 = -(linearization g F φ i z (0, j)).2.1 := by
  simp [linearization, jetLinearization]

/-- The gauge component on `(0, ϕ)` is the equation `D_μ φ^μ` linearised on `(ϕ, 0)`, in every
chart, metric and fields: both are `[ϕ_μ, Φ^μ]`, where the metric raises the index. -/
theorem linearizationAt_gauge_eq_swap
    (g : Bundle.ContMDiffRiemannianMetric (𝓡∂ 4) ∞ (EuclideanSpace ℝ (Fin 4))
      (fun x : W => TangentSpace (𝓡∂ 4) x))
    (F : Fields P) (φ : OpenPartialHomeomorph W (EuclideanHalfSpace 4)) (i : P.ι) (z : Coord)
    (j : OneJet 𝔸) :
    (linearization g F φ i z (0, j)).2.2 = (linearization g F φ i z (j, 0)).2.1 := by
  have h : ((gram g φ z)⁻¹).IsSymm := by
    refine Matrix.IsSymm.inv ?_
    ext μ ν
    exact g.symm _ _ _
  simp only [linearization, jetLinearization, divergence, Prod.fst_zero, Prod.snd_zero,
    Pi.zero_apply, smul_zero, mul_zero, zero_mul, sub_self, add_zero, Finset.sum_const_zero,
    zero_add, ← Finset.sum_neg_distrib, ← smul_neg, neg_sub]
  rw [Finset.sum_comm]
  simp only [h.apply]

/-- That the operator `L₀ = y L` of the fields is elliptic uniformly degenerate is the same as
`IsEdgeElliptic` of the fields. -/
theorem isEllipticUniformlyDegenerate_iff_isEdgeElliptic
    (g : Bundle.ContMDiffRiemannianMetric (𝓡∂ 4) ∞ (EuclideanSpace ℝ (Fin 4))
      (fun x : W => TangentSpace (𝓡∂ 4) x))
    (o : Manifold.Orientation (𝓡∂ 4) W) (F : Fields P) :
    IsEllipticUniformlyDegenerate P o (scaledLinearization g F) ↔ IsEdgeElliptic g o F :=
  FurtherTheory.isEllipticUniformlyDegenerate_scaledLinearization_iff

/-- At fields with a Nahm pole `y L` is elliptic uniformly degenerate. -/
theorem isEdgeElliptic_of_nahmPole [FiniteDimensional ℝ 𝔸]
    {g : Bundle.ContMDiffRiemannianMetric (𝓡∂ 4) ∞ (EuclideanSpace ℝ (Fin 4))
      (fun x : W => TangentSpace (𝓡∂ 4) x)}
    {o : Manifold.Orientation (𝓡∂ 4) W} {t : Fin 3 → 𝔸} {F : Fields P}
    (hlie : ∀ X ∈ Submodule.span ℝ (Gauge.lieAlgebra G),
      ∀ Y ∈ Submodule.span ℝ (Gauge.lieAlgebra G),
        X * Y - Y * X ∈ Submodule.span ℝ (Gauge.lieAlgebra G))
    (hpole : IsNahmPole g o t F) : IsEdgeElliptic g o F :=
  isEdgeElliptic_of_isNahmPole hlie hpole

end General

open SU2Rep HalfSpace

/-- The group of the examples. -/
abbrev group : Submonoid (Matrix (Fin 2) (Fin 2) ℂ) := Matrix.specialUnitaryGroup (Fin 2) ℂ

/-- For real-valued fields on the half space, of any metric, the gauge component on `(a, 0)` is
minus the linearised `D_μ φ^μ` on `(0, a)`; so it keeps the Christoffel term of the metric. -/
theorem linearizationAt_gauge_halfSpace :
    ∀ (g : Bundle.ContMDiffRiemannianMetric (𝓡∂ 4) ∞ (EuclideanSpace ℝ (Fin 4))
        (fun x : Half => TangentSpace (𝓡∂ 4) x)) (F : Fields (bundle (⊤ : Submonoid ℝ)))
      (φ : OpenPartialHomeomorph Half (EuclideanHalfSpace 4))
      (i : (bundle (⊤ : Submonoid ℝ)).ι) (z : Coord) (j : OneJet ℝ),
      (linearization g F φ i z (j, 0)).2.2 = -(linearization g F φ i z (0, j)).2.1 :=
  linearizationAt_gauge_eq_neg

/-- The halved standard basis of `su(2)`. -/
def triple : Fin 3 → Matrix (Fin 2) (Fin 2) ℂ :=
  ![su2Mat (1 / 2) 0 0, su2Mat 0 (1 / 2) 0, su2Mat 0 0 (1 / 2)]

/-- The members of the triple lie in the Lie algebra. -/
theorem triple_mem (a : Fin 3) : triple a ∈ Submodule.span ℝ (Gauge.lieAlgebra group) :=
  Submodule.subset_span (by fin_cases a <;> exact Gauge.su2Mat_mem_lieAlgebra _ _ _)

/-- The members of the triple satisfy `[t₂, t₁] = -t₃`. -/
theorem triple_commutator : triple 1 * triple 0 - triple 0 * triple 1 = -triple 2 := by
  simp only [triple, Matrix.cons_val_zero, Matrix.cons_val_one]
  rw [Gauge.su2Mat_commutator]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [su2Mat]

/-- The relations of the triple. -/
theorem triple_relations : triple 0 * triple 1 - triple 1 * triple 0 = triple 2 ∧
    triple 1 * triple 2 - triple 2 * triple 1 = triple 0 ∧
      triple 2 * triple 0 - triple 0 * triple 2 = triple 1 := by
  refine ⟨?_, ?_, ?_⟩ <;> simp only [triple, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val] <;> rw [Gauge.su2Mat_commutator] <;> ext i j <;>
    fin_cases i <;> fin_cases j <;> simp [su2Mat]

/-- The Lie algebra of the group is closed under commutators. -/
theorem commutator_mem_span : ∀ X ∈ Submodule.span ℝ (Gauge.lieAlgebra group),
    ∀ Y ∈ Submodule.span ℝ (Gauge.lieAlgebra group),
      X * Y - Y * X ∈ Submodule.span ℝ (Gauge.lieAlgebra group) := fun X hX Y hY =>
  have hcl : IsClosed (group : Set (Matrix (Fin 2) (Fin 2) ℂ)) :=
    Gauge.isCompact_specialUnitaryGroup.isClosed
  Submodule.subset_span (Gauge.commutator_mem_lieAlgebra hcl
    ((Gauge.mem_span_lieAlgebra_iff hcl).1 hX) ((Gauge.mem_span_lieAlgebra_iff hcl).1 hY))

/-- The third member of the triple is not zero. -/
theorem triple_two_ne_zero : triple 2 ≠ 0 := fun h => by
  simpa [triple, su2Mat, Complex.ext_iff] using congrFun (congrFun h 0) 1

/-- The second member of the triple is not zero. -/
theorem triple_one_ne_zero : triple 1 ≠ 0 := fun h => by
  simpa [triple, su2Mat, Complex.ext_iff] using congrFun (congrFun h 0) 1

/-- The Nahm pole fields on the half space. -/
def poleFields : Fields (bundle group) :=
  fields (fun z => (z 3)⁻¹ • (Fin.snoc triple 0 : Fin 4 → Matrix (Fin 2) (Fin 2) ℂ))
    (((contDiff_apply ℝ ℝ (3 : Fin 4)).contDiffOn.inv fun z hz => ne_of_gt hz).smul
      contDiffOn_const)
    fun z μ => Submodule.smul_mem _ _ (by
      induction μ using Fin.lastCases with
      | last =>
        rw [Fin.snoc_last]
        exact Submodule.zero_mem _
      | cast a => simpa using triple_mem a)

/-- Fields with the singularity `y⁻² t₁ dx⁰`. -/
def wildFields : Fields (bundle group) :=
  fields (fun z => ((z 3)⁻¹ * (z 3)⁻¹) •
      (Pi.single 0 (triple 0) : Fin 4 → Matrix (Fin 2) (Fin 2) ℂ))
    (((((contDiff_apply ℝ ℝ (3 : Fin 4)).contDiffOn.inv fun z hz => ne_of_gt hz).mul
      ((contDiff_apply ℝ ℝ (3 : Fin 4)).contDiffOn.inv fun z hz => ne_of_gt hz))).smul
      contDiffOn_const)
    fun z μ => Submodule.smul_mem _ _ (by
      by_cases h : μ = 0
      · subst h
        simpa using triple_mem 0
      · simp [h])

/-- The zero fields. -/
def zeroFields : Fields (bundle group) :=
  fields (fun _ => 0) contDiffOn_const fun _ _ => Submodule.zero_mem _

/-- The value of the gauge component at the pole on `ϕ = t₂ dx⁰`. -/
theorem linearizationAt_pole_gauge {z : Coord} (hz : 0 < z 3) :
    (linearization metric poleFields chart PUnit.unit z
      ((0, 0), (Pi.single 0 (triple 1), 0))).2.2 = -((z 3)⁻¹ • triple 2) := by
  simp only [linearization, poleFields]
  rw [higgsIn_fields hz, connectionIn_fields, gram_chart hz.le]
  simp [jetLinearization, divergence, Matrix.one_apply, Fin.snoc, Fin.sum_univ_four, Fin.castLT]
  rw [← smul_sub, triple_commutator, smul_neg]

/-- The value of the second equation at the pole on `a = t₂ dx⁰`. -/
theorem linearizationAt_pole_coulomb {z : Coord} (hz : 0 < z 3) :
    (linearization metric poleFields chart PUnit.unit z
      ((Pi.single 0 (triple 1), 0), (0, 0))).2.1 = -((z 3)⁻¹ • triple 2) := by
  simp only [linearization, poleFields]
  rw [higgsIn_fields hz, connectionIn_fields, gram_chart hz.le]
  simp [jetLinearization, divergence, Matrix.one_apply, Fin.snoc, Fin.sum_univ_four, Fin.castLT]
  rw [← smul_sub, triple_commutator, smul_neg]

/-- The two-form at the pole on a jet of `a` whose only derivative is `∂_y a_0 = t₂`: its
component on `dy ∧ dx⁰` is `t₂`, as the first index of a jet is that of the derivative. -/
theorem linearizationAt_pole_curl {z : Coord} (hz : 0 < z 3) :
    (linearization metric poleFields chart PUnit.unit z
      ((0, Pi.single 3 (Pi.single 0 (triple 1))), (0, 0))).1 3 0 = triple 1 := by
  simp only [linearization, poleFields]
  rw [higgsIn_fields hz, connectionIn_fields, gram_chart hz.le]
  simp [jetLinearization, starTwo]

/-- At the zero fields, in flat coordinates, the operator is `d + d*`. Its two-form is `da + ⋆ dϕ`
with `(⋆ω)₀₁ = ω₂₃` and its cyclic companions. -/
theorem linearizationAt_zero_values {z : Coord} (hz : 0 < z 3)
    (a ϕ : OneJet (Matrix (Fin 2) (Fin 2) ℂ)) :
    (linearization metric zeroFields chart PUnit.unit z (a, ϕ)).1 0 1 =
        a.2 0 1 - a.2 1 0 + (ϕ.2 2 3 - ϕ.2 3 2) ∧
      (linearization metric zeroFields chart PUnit.unit z (a, ϕ)).1 1 2 =
        a.2 1 2 - a.2 2 1 + (ϕ.2 0 3 - ϕ.2 3 0) ∧
      (linearization metric zeroFields chart PUnit.unit z (a, ϕ)).1 2 0 =
        a.2 2 0 - a.2 0 2 + (ϕ.2 1 3 - ϕ.2 3 1) := by
  simp only [linearization, zeroFields]
  rw [higgsIn_fields hz, connectionIn_fields, gram_chart hz.le]
  simp only [jetLinearization, Pi.zero_apply, zero_mul, mul_zero, sub_zero, add_zero]
  have hω : ∀ μ ν : Fin 4, (fun κ l => ϕ.2 κ l - ϕ.2 l κ) ν μ =
      -(fun κ l => ϕ.2 κ l - ϕ.2 l κ) μ ν := fun μ ν => (neg_sub _ _).symm
  obtain ⟨-, -, -, s12, s20, s01⟩ := starTwo_one_values hω
  exact ⟨by rw [s01], by rw [s12], by rw [s20]⟩

/-- The components of the same two-form with `dy`. -/
theorem linearizationAt_zero_values_normal {z : Coord} (hz : 0 < z 3)
    (a ϕ : OneJet (Matrix (Fin 2) (Fin 2) ℂ)) :
    (linearization metric zeroFields chart PUnit.unit z (a, ϕ)).1 0 3 =
        a.2 0 3 - a.2 3 0 + (ϕ.2 1 2 - ϕ.2 2 1) ∧
      (linearization metric zeroFields chart PUnit.unit z (a, ϕ)).1 1 3 =
        a.2 1 3 - a.2 3 1 + (ϕ.2 2 0 - ϕ.2 0 2) ∧
      (linearization metric zeroFields chart PUnit.unit z (a, ϕ)).1 2 3 =
        a.2 2 3 - a.2 3 2 + (ϕ.2 0 1 - ϕ.2 1 0) := by
  simp only [linearization, zeroFields]
  rw [higgsIn_fields hz, connectionIn_fields, gram_chart hz.le]
  simp only [jetLinearization, Pi.zero_apply, zero_mul, mul_zero, sub_zero, add_zero]
  have hω : ∀ μ ν : Fin 4, (fun κ l => ϕ.2 κ l - ϕ.2 l κ) ν μ =
      -(fun κ l => ϕ.2 κ l - ϕ.2 l κ) μ ν := fun μ ν => (neg_sub _ _).symm
  obtain ⟨s03, s13, s23, -⟩ := starTwo_one_values hω
  exact ⟨by rw [s03], by rw [s13], by rw [s23]⟩

/-- The scalars of the operator at the zero fields are the divergence of `ϕ` and minus that of
`a`. -/
theorem linearizationAt_zero_values_divergence {z : Coord} (hz : 0 < z 3)
    (a ϕ : OneJet (Matrix (Fin 2) (Fin 2) ℂ)) :
    (linearization metric zeroFields chart PUnit.unit z (a, ϕ)).2.1 =
        ϕ.2 0 0 + ϕ.2 1 1 + ϕ.2 2 2 + ϕ.2 3 3 ∧
      (linearization metric zeroFields chart PUnit.unit z (a, ϕ)).2.2 =
        -(a.2 0 0 + a.2 1 1 + a.2 2 2 + a.2 3 3) := by
  simp only [linearization, zeroFields]
  rw [higgsIn_fields hz, connectionIn_fields, gram_chart hz.le, divCoeff_chart hz.le]
  simp [jetLinearization, divergence, Matrix.one_apply, Fin.sum_univ_four]

/-- The star term at the pole: a jet of `ϕ` whose only derivative is `∂_y ϕ₀ = t₂` gives the
two-form the component `-t₂` on `dx¹ ∧ dx²`. -/
theorem linearizationAt_pole_star {z : Coord} (hz : 0 < z 3) :
    (linearization metric poleFields chart PUnit.unit z
      ((0, 0), (0, Pi.single 3 (Pi.single 0 (triple 1))))).1 1 2 = -triple 1 := by
  simp only [linearization, poleFields]
  rw [higgsIn_fields hz, connectionIn_fields, gram_chart hz.le]
  simp only [jetLinearization]
  rw [(starTwo_one_values fun μ ν => by abel).2.2.2.1]
  simp

/-- The pattern `t₁ dx⁰ - t₂ dx¹`. -/
def tracelessPattern : Fin 4 → Matrix (Fin 2) (Fin 2) ℂ := ![triple 0, -triple 1, 0, 0]

/-- A skew two-form with six vanishing components vanishes. -/
theorem twoForm_eq_zero {v : Fin 4 → Fin 4 → Matrix (Fin 2) (Fin 2) ℂ}
    (hv : ∀ μ ν, v ν μ = -v μ ν) (h01 : v 0 1 = 0) (h12 : v 1 2 = 0) (h20 : v 2 0 = 0)
    (h03 : v 0 3 = 0) (h13 : v 1 3 = 0) (h23 : v 2 3 = 0) : v = 0 := by
  have h0 : ∀ μ, v μ μ = 0 := fun μ => (smul_eq_zero.1 (show (2 : ℝ) • v μ μ = 0 by
    rw [two_smul]; exact eq_neg_iff_add_eq_zero.1 (hv μ μ))).resolve_left two_ne_zero
  funext μ ν
  fin_cases μ <;> fin_cases ν <;>
    simp [h0, h01, h12, h20, h03, h13, h23, hv 0 1, hv 1 2, hv 2 0, hv 0 3, hv 1 3, hv 2 3]

/-- `-1` is an indicial root: at the pole `L` kills `a = y⁻¹ (t₁ dx⁰ - t₂ dx¹)`, read on its jet. -/
theorem linearizationAt_pole_root_neg_one {z : Coord} (hz : 0 < z 3) :
    linearization metric poleFields chart PUnit.unit z
      (((z 3)⁻¹ • tracelessPattern, Pi.single 3 (-((z 3)⁻¹ * (z 3)⁻¹) • tracelessPattern)),
        (0, 0)) = 0 := by
  obtain ⟨r01, r12, r20⟩ := triple_relations
  simp only [linearization, poleFields]
  rw [higgsIn_fields hz, connectionIn_fields, gram_chart hz.le, divCoeff_chart hz.le]
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · simp only [jetLinearization]
    refine twoForm_eq_zero (fun μ ν => ?_) ?_ ?_ ?_ ?_ ?_ ?_
    · rw [starTwo_swap 1 _ μ ν]; abel
    · rw [(starTwo_one_values fun μ ν => by abel).2.2.2.2.2]
      simp [tracelessPattern, Fin.snoc, Fin.castLT]
    · rw [(starTwo_one_values fun μ ν => by abel).2.2.2.1]
      simp [tracelessPattern, Fin.snoc, Fin.castLT]
    · rw [(starTwo_one_values fun μ ν => by abel).2.2.2.2.1]
      simp [tracelessPattern, Fin.snoc, Fin.castLT]
    · rw [(starTwo_one_values fun μ ν => by abel).1]
      simp [tracelessPattern, Fin.snoc, Fin.castLT]
      linear_combination (norm := module) (-((z 3)⁻¹ * (z 3)⁻¹)) • r12
    · rw [(starTwo_one_values fun μ ν => by abel).2.1]
      simp [tracelessPattern, Fin.snoc, Fin.castLT]
      linear_combination (norm := module) ((z 3)⁻¹ * (z 3)⁻¹) • r20
    · rw [(starTwo_one_values fun μ ν => by abel).2.2.1]
      simp [tracelessPattern, Fin.snoc, Fin.castLT]
      module
  · simp [jetLinearization, divergence, Fin.sum_univ_four, Matrix.one_apply, tracelessPattern,
      Fin.snoc, Fin.castLT, smul_smul]
  · simp [jetLinearization, divergence, Fin.sum_univ_four, Matrix.one_apply, tracelessPattern,
      Fin.snoc, Fin.castLT, smul_smul]

/-- `1` is an indicial root: at the pole `L` kills `ϕ = y (t₁ dx⁰ - t₂ dx¹)`, read on its jet. -/
theorem linearizationAt_pole_root_one {z : Coord} (hz : 0 < z 3) :
    linearization metric poleFields chart PUnit.unit z
      ((0, 0), (z 3 • tracelessPattern, Pi.single 3 tracelessPattern)) = 0 := by
  obtain ⟨r01, r12, r20⟩ := triple_relations
  have h : z 3 ≠ 0 := hz.ne'
  simp only [linearization, poleFields]
  rw [higgsIn_fields hz, connectionIn_fields, gram_chart hz.le, divCoeff_chart hz.le]
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · simp only [jetLinearization]
    refine twoForm_eq_zero (fun μ ν => ?_) ?_ ?_ ?_ ?_ ?_ ?_
    · rw [starTwo_swap 1 _ μ ν]; abel
    · rw [(starTwo_one_values fun μ ν => by abel).2.2.2.2.2]
      simp [tracelessPattern, Fin.snoc, Fin.castLT, smul_smul, h]
      abel
    · rw [(starTwo_one_values fun μ ν => by abel).2.2.2.1]
      simp [tracelessPattern, Fin.snoc, Fin.castLT, smul_smul, h]
      linear_combination (norm := module) r12
    · rw [(starTwo_one_values fun μ ν => by abel).2.2.2.2.1]
      simp [tracelessPattern, Fin.snoc, Fin.castLT, smul_smul, h]
      linear_combination (norm := module) -r20
    · rw [(starTwo_one_values fun μ ν => by abel).1]
      simp [tracelessPattern, Fin.snoc, Fin.castLT]
    · rw [(starTwo_one_values fun μ ν => by abel).2.1]
      simp [tracelessPattern, Fin.snoc, Fin.castLT]
    · rw [(starTwo_one_values fun μ ν => by abel).2.2.1]
      simp [tracelessPattern, Fin.snoc, Fin.castLT]
  · simp [jetLinearization, divergence, Fin.sum_univ_four, Matrix.one_apply, tracelessPattern,
      Fin.snoc, Fin.castLT, smul_smul, h]
  · simp [jetLinearization, divergence, Fin.sum_univ_four, Matrix.one_apply, tracelessPattern,
      Fin.snoc, Fin.castLT, smul_smul, h]

/-- The infinitesimal gauge variation `(D ξ, [φ, ξ])` with `ξ = y t₃` of the Nahm pole solution
satisfies the linearised equations, and its gauge condition is the positive `-∑ [φ, [φ, ξ]]`,
here `(2 / y) t₃`. -/
theorem linearizationAt_pole_gauge_variation {z : Coord} (hz : 0 < z 3) :
    linearization metric poleFields chart PUnit.unit z
      ((Pi.single 3 (triple 2), 0), (![-triple 1, triple 0, 0, 0], 0)) =
        (0, 0, (2 * (z 3)⁻¹) • triple 2) := by
  obtain ⟨r01, r12, r20⟩ := triple_relations
  simp only [linearization, poleFields]
  rw [higgsIn_fields hz, connectionIn_fields, gram_chart hz.le, divCoeff_chart hz.le]
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · simp only [jetLinearization]
    refine twoForm_eq_zero (fun μ ν => ?_) ?_ ?_ ?_ ?_ ?_ ?_
    · rw [starTwo_swap 1 _ μ ν]; abel
    · rw [(starTwo_one_values fun μ ν => by abel).2.2.2.2.2]
      simp [Fin.snoc, Fin.castLT]
    · rw [(starTwo_one_values fun μ ν => by abel).2.2.2.1]
      simp [Fin.snoc, Fin.castLT]
    · rw [(starTwo_one_values fun μ ν => by abel).2.2.2.2.1]
      simp [Fin.snoc, Fin.castLT]
    · rw [(starTwo_one_values fun μ ν => by abel).1]
      simp [Fin.snoc, Fin.castLT]
    · rw [(starTwo_one_values fun μ ν => by abel).2.1]
      simp [Fin.snoc, Fin.castLT]
    · rw [(starTwo_one_values fun μ ν => by abel).2.2.1]
      simp [Fin.snoc, Fin.castLT]
  · simp [jetLinearization, divergence, Fin.sum_univ_four, Matrix.one_apply, Fin.snoc,
      Fin.castLT]
  · simp [jetLinearization, divergence, Fin.sum_univ_four, Matrix.one_apply, Fin.snoc,
      Fin.castLT]
    linear_combination (norm := module) (z 3)⁻¹ • r01 + (z 3)⁻¹ • r01

/-- The same pattern of degree zero is not killed: `0` is no root on it. -/
theorem linearizationAt_pole_root_zero {z : Coord} (hz : 0 < z 3) :
    (linearization metric poleFields chart PUnit.unit z
      ((tracelessPattern, 0), (0, 0))).1 0 3 = -((z 3)⁻¹ • triple 0) := by
  simp only [linearization, poleFields]
  rw [higgsIn_fields hz, connectionIn_fields, gram_chart hz.le]
  simp only [jetLinearization]
  rw [(starTwo_one_values fun μ ν => by abel).1]
  simp [tracelessPattern, Fin.snoc, Fin.castLT]
  linear_combination (norm := module) -(z 3)⁻¹ • triple_relations.2.1

/-- The pole fields have a Nahm pole. -/
theorem isNahmPole_poleFields : IsNahmPole metric HalfSpace.orientation triple poleFields := by
  refine ⟨⟨triple_mem, triple_relations⟩, 1, one_pos, fun _ => by norm_num,
    fun x _ => ⟨chart, PUnit.unit, 1, 1, fun _ => 1, 0,
    ⟨by simp [chart], isOrientedChart_chart, isProductChart_chart, subset_univ _⟩,
    ⟨contDiffOn_const, contDiffOn_const,
      fun z _ => ⟨group.one_mem, group.one_mem, by simp, by simp⟩⟩,
    ⟨fun _ _ => contDiffOn_const, fun z hz => ⟨by simp, ?_⟩⟩, fun z _ hpos μ => ?_,
    fun ℓ _ z₀ _ _ => ⟨fun a => ?_, ?_⟩⟩⟩
  · rw [domain_chart] at hz
    ext a b
    simp [gram_chart hz, Matrix.one_apply]
  · rw [poleFields, connectionIn_fields, higgsIn_fields hpos]
    refine ⟨by simp, le_of_eq ?_⟩
    rw [zero_mul, norm_eq_zero]
    induction μ using Fin.lastCases with
    | last =>
      rw [Pi.smul_apply, Fin.snoc_last, Fin.snoc_last]
      simp
    | cast a => simp [Matrix.one_apply]
  · refine tendsto_const_nhds.congr' (Eventually.of_forall fun z => ?_)
    simp only [Pi.one_apply, one_mul, mul_one, fderiv_one, Pi.zero_apply, zero_apply, add_zero]
    exact ((congrArg ℓ (congrFun connectionIn_fields _)).trans (map_zero ℓ)).symm
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with z hz
    rw [poleFields, higgsIn_fields hz.2]
    simp [Fin.snoc]

/-- At the pole `y L` is elliptic uniformly degenerate. -/
theorem isEdgeElliptic_poleFields : IsEdgeElliptic metric HalfSpace.orientation poleFields :=
  isEdgeElliptic_of_isNahmPole commutator_mem_span isNahmPole_poleFields

/-- The zero fields have the Nahm pole of the zero triple. -/
theorem isEdgeElliptic_zeroFields : IsEdgeElliptic metric HalfSpace.orientation zeroFields := by
  refine isEdgeElliptic_of_isNahmPole (t := 0) commutator_mem_span
    ⟨⟨fun _ => zero_mem _, by simp, by simp, by simp⟩, 1, one_pos, fun _ => by norm_num,
    fun x _ => ⟨chart, PUnit.unit, 1, 1,
    fun _ => 1, 0, ⟨by simp [chart], isOrientedChart_chart, isProductChart_chart, subset_univ _⟩,
    ⟨contDiffOn_const, contDiffOn_const,
      fun z _ => ⟨group.one_mem, group.one_mem, by simp, by simp⟩⟩,
    ⟨fun _ _ => contDiffOn_const, fun z hz => ⟨by simp, ?_⟩⟩, fun z _ hpos μ => ?_,
    fun ℓ _ z₀ _ _ => ⟨fun a => ?_, ?_⟩⟩⟩
  · rw [domain_chart] at hz
    ext a b
    simp [gram_chart hz, Matrix.one_apply]
  · rw [zeroFields, connectionIn_fields, higgsIn_fields hpos]
    refine ⟨by simp, le_of_eq ?_⟩
    rw [zero_mul, norm_eq_zero]
    induction μ using Fin.lastCases with
    | last =>
      rw [Fin.snoc_last]
      simp
    | cast a => simp
  · refine tendsto_const_nhds.congr' (Eventually.of_forall fun z => ?_)
    simp only [Pi.one_apply, one_mul, mul_one, fderiv_one, Pi.zero_apply, zero_apply, add_zero]
    exact ((congrArg ℓ (congrFun connectionIn_fields _)).trans (map_zero ℓ)).symm
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with z hz
    rw [zeroFields, higgsIn_fields hz.2]
    simp

/-- With the singularity `y⁻² t₁ dx⁰` the operator `y L` is not uniformly degenerate. -/
theorem not_isEdgeElliptic_wildFields :
    ¬ IsEdgeElliptic metric HalfSpace.orientation wildFields := by
  intro h
  obtain ⟨a, b, -, hb, heq⟩ :=
    h.exists_coefficients (i := PUnit.unit) isOrientedChart_chart (subset_univ _)
  set p : (Fin 4 → Matrix (Fin 2) (Fin 2) ℂ) × (Fin 4 → Matrix (Fin 2) (Fin 2) ℂ) :=
    (0, Pi.single 0 (triple 1)) with hp
  have hpV : p ∈ fieldValues group := fun ν => by
    refine ⟨Submodule.zero_mem _, ?_⟩
    by_cases hν : ν = 0
    · subst hν
      simpa [hp] using triple_mem 1
    · simp [hp, hν]
  have hs : ∀ s : ℝ, 0 < s → s • (b (Pi.single 3 s) p).2.2 = -triple 2 := fun s hs => by
    have hz : 0 < (Pi.single 3 s : Coord) 3 := by simpa using hs
    have e := heq (Pi.single 3 s) (by rw [domain_chart]; exact hz.le) hz p hpV 0
      (fun _ ν => ⟨Submodule.zero_mem _, Submodule.zero_mem _⟩)
    have e' := congrArg (fun v => s • v.2.2) e
    simp only [Pi.zero_apply, smul_zero, map_zero, Finset.sum_const_zero, zero_add] at e'
    rw [← e']
    simp only [linearization, wildFields]
    rw [higgsIn_fields hz, connectionIn_fields, gram_chart hz.le]
    simp [hp, jetLinearization, divergence, Matrix.one_apply, ← smul_sub, smul_smul, hs.ne',
      ← triple_commutator, Fin.sum_univ_four]
  have hc : ContinuousOn (fun z => (b z p).2.2) (domain chart) :=
    (continuous_snd.comp continuous_snd).comp_continuousOn (hb.clm_apply continuousOn_const)
  have hmap : Tendsto (fun s : ℝ => (Pi.single 3 s : Coord)) (𝓝[>] 0) (𝓝[domain chart] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · refine tendsto_pi_nhds.2 fun μ => ?_
      by_cases hμ : μ = 3
      · subst hμ
        simp only [Pi.single_eq_same, Pi.zero_apply]
        exact tendsto_id.mono_left nhdsWithin_le_nhds
      · simp [hμ]
    · filter_upwards [self_mem_nhdsWithin] with s (hs : 0 < s)
      rw [domain_chart]
      simpa using hs.le
  have h1 := (hc 0 (by simp [domain_chart])).tendsto.comp hmap
  have h2 := (tendsto_id.mono_left nhdsWithin_le_nhds).smul h1
  rw [zero_smul] at h2
  have h3 : Tendsto (fun s : ℝ => s • (b (Pi.single 3 s) p).2.2) (𝓝[>] 0) (𝓝 (-triple 2)) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with s h
    exact (hs s h).symm
  exact triple_two_ne_zero (neg_eq_zero.1 (tendsto_nhds_unique h3 h2))

/-- The operator `L₀ = y L` of the Nahm pole solution is elliptic uniformly degenerate. -/
theorem isEllipticUniformlyDegenerate_poleFields :
    IsEllipticUniformlyDegenerate (bundle group) HalfSpace.orientation
      (scaledLinearization metric poleFields) :=
  FurtherTheory.isEllipticUniformlyDegenerate_scaledLinearization_iff.2 isEdgeElliptic_poleFields

/-- A coefficient of class `C^l` is one of class `C^k` for `k ≤ l`. -/
theorem isEllipticUniformlyDegenerate_of_le {W : Type*} [TopologicalSpace W]
    [ChartedSpace (EuclideanHalfSpace 4) W] [IsManifold (𝓡∂ 4) ∞ W] {𝔸 : Type*} [NormedRing 𝔸]
    [NormedAlgebra ℝ 𝔸] {G : Submonoid 𝔸} {P : Gauge.MatrixBundle.{w} (𝓡∂ 4) W G}
    {o : Manifold.Orientation (𝓡∂ 4) W} {L₀ : OpenPartialHomeomorph W (EuclideanHalfSpace 4) →
      P.ι → (Coord → fieldValues G) → Coord → Target 𝔸} {k l : ℕ∞ω} (hkl : k ≤ l)
    (h : IsEllipticUniformlyDegenerate P o L₀ l) : IsEllipticUniformlyDegenerate P o L₀ k :=
  fun φ hφ i hi =>
    have ⟨L, ⟨hm, a, b, ha, hb, hL⟩, hLe⟩ := h φ hφ i hi
    ⟨L, ⟨hm, a, b, ha, hb.of_le hkl, hL⟩, hLe⟩

/-- The one-form with components zero is zero. -/
theorem oneForm_zero (x : interiorOpens Half) (v : Fin 1 → EuclideanSpace ℝ (Fin 4)) :
    oneForm (𝔸 := Matrix (Fin 2) (Fin 2) ℂ) (fun _ => 0) x v = 0 := by
  simp [oneForm_apply]

/-- The operator `L₀ = y L` of the zero fields is `y (d + d*)`, which is elliptic uniformly
degenerate with smooth coefficients. -/
theorem isEllipticUniformlyDegenerate_zeroFields_smooth :
    IsEllipticUniformlyDegenerate (bundle group) HalfSpace.orientation
      (scaledLinearization metric zeroFields) ∞ := fun φ hφ i hi => by
  obtain ⟨L, ⟨hm, a, b, ha, hb, hb', hL, hbij⟩, hLe⟩ := isEdgeElliptic_zeroFields φ hφ i hi
  -- the zero order coefficient is `y` times that of the two divergences
  let c : fieldValues group → Coord → Target (Matrix (Fin 2) (Fin 2) ℂ) := fun v z =>
    z 3 • jetLinearization (gram metric φ z) (divCoeff (gram metric φ) (domain φ) z) 0 0
      ((v.1.1, fun _ => 0), (v.1.2, fun _ => 0))
  have hc : ∀ v, ContDiffOn ℝ ∞ (c v) (domain φ) := fun v =>
    (contDiff_apply ℝ ℝ (3 : Fin 4)).contDiffOn.smul (contDiffOn_jetLinearization
      (contDiffOn_sqrt_det metric hφ) (contDiffOn_gram_inv metric hφ)
      (contDiffOn_divCoeff metric hφ) (fun _ => contDiffOn_const) (fun _ => contDiffOn_const) _)
  have key : ∀ v, ∀ z ∈ domain φ, 0 < z 3 → b z v = c v z := fun v z hz hy => by
    have e := (congrArg Subtype.val (hL (fun _ => v) z hz hy (differentiableAt_const v))).symm.trans
      (hLe (fun _ => v) z hz hy (differentiableAt_const v))
    have hA : zeroFields.connectionIn φ i z = 0 := funext fun μ => by
      simp only [Fields.connectionIn, component, Pi.zero_apply]
      split_ifs <;> rfl
    have hΦ : zeroFields.higgsIn φ i z = 0 := funext fun μ => by
      simp only [Fields.higgsIn, component, Pi.zero_apply]
      split_ifs with h
      · exact oneForm_zero _ _
      · rfl
    simpa [c, linearization, hA, hΦ] using e
  have hb₀ : ContDiffOn ℝ ∞ b (domain φ) := contDiffOn_equationValues fun v =>
    (hc v).congr fun z hz => by
      have := FurtherTheory.nhdsWithin_pos_neBot hz
      refine tendsto_nhds_unique_of_eventuallyEq (l := 𝓝[domain φ ∩ {w | 0 < w 3}] z)
        (((continuous_subtype_val.comp_continuousOn (hb.continuousOn.clm_apply
          (continuousOn_const (c := v)))) z hz).mono inter_subset_left)
        (((hc v).continuousOn z hz).mono inter_subset_left) ?_
      filter_upwards [self_mem_nhdsWithin] with w hw using key v w hw.1 hw.2
  exact ⟨L, ⟨hm, a, b, ha, hb₀, hb', hL, hbij⟩, fun u z hz hy hu =>
    (hLe u z hz hy hu).trans (FurtherTheory.scaledLinearization_of_pos u hy).symm⟩

/-- By default too the operator of the zero fields is elliptic uniformly degenerate. -/
theorem isEllipticUniformlyDegenerate_zeroFields :
    IsEllipticUniformlyDegenerate (bundle group) HalfSpace.orientation
      (scaledLinearization metric zeroFields) :=
  isEllipticUniformlyDegenerate_of_le zero_le isEllipticUniformlyDegenerate_zeroFields_smooth

/-- **At a solution with a Nahm pole the term of order zero need not be smooth**: for every compact
simple group and principal triple there is one on the half space whose operator `L₀ = y L` is
elliptic uniformly degenerate, but not with a term of order zero of class `C¹` up to `y = 0`.  That
term is the sum of `√y [t₃, ·]` and the one of a pole. -/
theorem exists_isEllipticUniformlyDegenerate_not_smooth {n : Type} [Fintype n] [DecidableEq n]
    {G : Submonoid (Matrix n n ℂ)} (hG : Gauge.IsCompactSimpleUnitaryGroup G)
    {t : Fin 3 → Matrix n n ℂ} (ht : Gauge.IsPrincipalTriple G t) :
    ∃ F : Fields (bundle G), IsSolution metric HalfSpace.orientation F ∧
      IsNahmPole metric HalfSpace.orientation t F ∧
      IsEllipticUniformlyDegenerate (bundle G) HalfSpace.orientation
        (scaledLinearization metric F) ∧
      ¬ IsEllipticUniformlyDegenerate (bundle G) HalfSpace.orientation
        (scaledLinearization metric F) 1 :=
  have hpole := RootPole.isNahmPole_rootFields hG ht
  have hm := fun X => Gauge.mem_span_lieAlgebra_iff (X := X) hG.isClosed
  ⟨RootPole.rootFields hG ht, RootPole.isSolution_rootFields hG ht, hpole,
    FurtherTheory.isEllipticUniformlyDegenerate_scaledLinearization_iff.2
      (isEdgeElliptic_of_isNahmPole (fun X hX Y hY => (hm _).2 (Gauge.commutator_mem_lieAlgebra
        hG.isClosed ((hm X).1 hX) ((hm Y).1 hY))) hpole),
    fun h => RootPole.not_exists_smooth hG ht _
      (h chart isOrientedChart_chart PUnit.unit (subset_univ _))⟩

/-- That of the fields `y⁻² t₁ dx⁰` is not. -/
theorem not_isEllipticUniformlyDegenerate_wildFields :
    ¬ IsEllipticUniformlyDegenerate (bundle group) HalfSpace.orientation
      (scaledLinearization metric wildFields) := fun h =>
  not_isEdgeElliptic_wildFields
    (FurtherTheory.isEllipticUniformlyDegenerate_scaledLinearization_iff.1 h)

/-- The constant pair `a = 0`, `ϕ = t₂ dx⁰`. -/
def constantPair : fieldValues group :=
  ⟨(0, Pi.single 0 (triple 1)), fun ν => ⟨Submodule.zero_mem _, by
    by_cases h : ν = 0
    · subst h; simpa using triple_mem 1
    · simp [h]⟩⟩

/-- On it the gauge component of `L₀` at the pole is `-t₃` at every height: the factor `y`
removes the pole. -/
theorem scaledLinearization_pole_gauge {z : Coord} (hz : 0 < z 3) :
    (scaledLinearization metric poleFields chart PUnit.unit (fun _ => constantPair) z).2.2 =
      -triple 2 := by
  have h := linearizationAt_pole_gauge hz
  simp only [scaledLinearization, if_pos hz, fderiv_fun_const]
  refine (congrArg (fun X => z 3 • X) h).trans ?_
  rw [smul_neg, smul_smul, mul_inv_cancel₀ hz.ne', one_smul]

/-- The constant pair `a = t₂ dx⁰`, `ϕ = 0`. -/
def connectionPair : fieldValues group :=
  ⟨(Pi.single 0 (triple 1), 0), fun ν => ⟨by
    by_cases h : ν = 0
    · subst h; simpa using triple_mem 1
    · simp [h], Submodule.zero_mem _⟩⟩

/-- On `a = y t₂ dx⁰` the component of `L₀` at the pole on `dy ∧ dx⁰` is `y t₂`: derivatives of
`a` enter as those of `a`. -/
theorem scaledLinearization_pole_curl {z : Coord} (hz : 0 < z 3) :
    (scaledLinearization metric poleFields chart PUnit.unit (fun w => w 3 • connectionPair) z).1 3 0
      = z 3 • triple 1 := by
  have hd : ∀ v : Coord, ((fderiv ℝ (fun w : Coord => w 3 • connectionPair) z v :
      fieldValues group) : (Fin 4 → Matrix (Fin 2) (Fin 2) ℂ) × (Fin 4 → Matrix (Fin 2) (Fin 2) ℂ))
        = v 3 • (Pi.single 0 (triple 1), 0) := fun v => by
    erw [HasFDerivAt.fderiv ((hasFDerivAt_apply (𝕜 := ℝ) (F' := fun _ : Fin 4 => ℝ) 3 z).smul_const
      connectionPair)]
    rfl
  simp only [scaledLinearization, if_pos hz, linearization, poleFields]
  rw [higgsIn_fields hz, connectionIn_fields, gram_chart hz.le]
  simp only [jetLinearization, Prod.smul_fst, Pi.smul_apply]
  rw [starTwo_swap 1 _ 0 3, (starTwo_one_values fun μ ν => by abel).1]
  erw [hd, hd, hd, hd]
  simp [connectionPair, Fin.snoc, Fin.castLT]

/-- At fields with a Nahm pole the operator `L₀` extends to the boundary: there its value is
linear and continuous in the value of the pair, and is the limit from `y > 0` on every `C¹` pair. -/
theorem scaledLinearization_boundary_of_nahmPole
    {W : Type*} [TopologicalSpace W] [ChartedSpace (EuclideanHalfSpace 4) W]
    [IsManifold (𝓡∂ 4) ∞ W] {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸] {G : Submonoid 𝔸}
    [FiniteDimensional ℝ 𝔸] {P : Gauge.MatrixBundle.{w} (𝓡∂ 4) W G}
    {g : Bundle.ContMDiffRiemannianMetric (𝓡∂ 4) ∞ (EuclideanSpace ℝ (Fin 4))
      (fun x : W => TangentSpace (𝓡∂ 4) x)}
    {o : Manifold.Orientation (𝓡∂ 4) W} {t : Fin 3 → 𝔸} {F : Fields P}
    (hlie : ∀ X ∈ Submodule.span ℝ (Gauge.lieAlgebra G),
      ∀ Y ∈ Submodule.span ℝ (Gauge.lieAlgebra G),
        X * Y - Y * X ∈ Submodule.span ℝ (Gauge.lieAlgebra G))
    (hpole : IsNahmPole g o t F) {φ : OpenPartialHomeomorph W (EuclideanHalfSpace 4)}
    (hφ : IsOrientedChart o φ) {i : P.ι} (hi : φ.source ⊆ P.baseSet i) :
    ∃ b : Coord → fieldValues G →L[ℝ] Target 𝔸,
      ContinuousOn b (domain φ) ∧ ∀ z ∈ domain φ, z 3 = 0 → ∀ u : Coord → fieldValues G,
        scaledLinearization g F φ i u z = b z (u z) ∧
          (ContDiff ℝ 1 u → Tendsto (scaledLinearization g F φ i u)
            (𝓝[domain φ ∩ {w | 0 < w 3}] z) (𝓝 (scaledLinearization g F φ i u z))) :=
  let ⟨b, hb, h⟩ :=
    FurtherTheory.exists_boundaryCoefficient (isEdgeElliptic_of_isNahmPole hlie hpole) hφ hi
  ⟨fun z => (b z).comp (fieldValues G).subtypeL, hb.clm_comp continuousOn_const, h⟩

/-- At the pole, what the interior values on a constant pair all have is had by the value at a
boundary point. -/
theorem scaledLinearization_pole_boundary {X : Type*} [TopologicalSpace X] [T2Space X]
    {f : Target (Matrix (Fin 2) (Fin 2) ℂ) → X} (hf : Continuous f) (p : fieldValues group) {x : X}
    (hx : ∀ w : Coord, 0 < w 3 →
      f (scaledLinearization metric poleFields chart PUnit.unit (fun _ => p) w) = x)
    {z : Coord} (hz : z 3 = 0) :
    f (scaledLinearization metric poleFields chart PUnit.unit (fun _ => p) z) = x := by
  have hd : z ∈ domain chart := mem_domain_chart.2 hz.ge
  obtain ⟨b, -, hb⟩ := scaledLinearization_boundary_of_nahmPole commutator_mem_span
    isNahmPole_poleFields isOrientedChart_chart (i := PUnit.unit) (subset_univ _)
  have := FurtherTheory.nhdsWithin_pos_neBot (φ := chart) hd
  refine tendsto_nhds_unique ((hf.tendsto _).comp ((hb z hd hz fun _ => p).2 contDiff_const))
    (tendsto_const_nhds.congr' ?_)
  filter_upwards [self_mem_nhdsWithin] with w hw
  exact (hx w hw.2).symm

/-- At the boundary `L₀` at the pole is not zero: on the constant `ϕ = t₂ dx⁰` its gauge component
is `-t₃`, as at every height. -/
theorem scaledLinearization_pole_gauge_boundary {z : Coord} (hz : z 3 = 0) :
    (scaledLinearization metric poleFields chart PUnit.unit (fun _ => constantPair) z).2.2 =
        -triple 2 ∧
      scaledLinearization metric poleFields chart PUnit.unit (fun _ => constantPair) z ≠ 0 := by
  have h : (scaledLinearization metric poleFields chart PUnit.unit (fun _ => constantPair) z).2.2 =
      -triple 2 :=
    scaledLinearization_pole_boundary (f := fun v => v.2.2) (by fun_prop) constantPair
      (fun w hw => scaledLinearization_pole_gauge hw) hz
  exact ⟨h, fun h0 => triple_two_ne_zero (neg_eq_zero.1 (h.symm.trans (by rw [h0]; rfl)))⟩

/-- The pair `a = t₁ dx⁰ - t₂ dx¹`, `ϕ = 0`. -/
def tracelessPair : fieldValues group :=
  ⟨(tracelessPattern, 0), fun ν => ⟨by
    fin_cases ν
    exacts [triple_mem 0, neg_mem (triple_mem 1), zero_mem _, zero_mem _], zero_mem _⟩⟩

/-- The indicial operator at the exponent zero is the value of `L₀` at the boundary: on
`a = t₁ dx⁰ - t₂ dx¹` its component on `dx⁰ ∧ dy` is `-t₁`, so zero is no root on that pattern. -/
theorem scaledLinearization_pole_indicial {z : Coord} (hz : z 3 = 0) :
    (scaledLinearization metric poleFields chart PUnit.unit (fun _ => tracelessPair) z).1 0 3 =
      -triple 0 := by
  refine scaledLinearization_pole_boundary (f := fun v => v.1 0 3) (by fun_prop) tracelessPair
    (fun w hw => ?_) hz
  have h := linearizationAt_pole_root_zero hw
  simp only [scaledLinearization, if_pos hw, fderiv_fun_const]
  refine (congrArg (fun X => w 3 • X) h).trans ?_
  rw [smul_neg, smul_smul, mul_inv_cancel₀ hw.ne', one_smul]

/-- At the zero fields, in flat coordinates, `L` has no zero order part, so `L₀` vanishes on the
boundary. -/
theorem scaledLinearization_zeroFields_boundary {z : Coord} (hz : z 3 = 0)
    (u : Coord → fieldValues group) :
    scaledLinearization metric zeroFields chart PUnit.unit u z = 0 := by
  refine FurtherTheory.scaledLinearization_of_tendsto u (mem_domain_chart.2 hz.ge) hz
    (tendsto_const_nhds.congr' ?_)
  filter_upwards [self_mem_nhdsWithin] with w hw
  have hw' : 0 < w 3 := hw.2
  simp only [linearization, zeroFields]
  rw [higgsIn_fields hw', connectionIn_fields, gram_chart hw'.le, divCoeff_chart hw'.le]
  simp [jetLinearization, divergence, starTwo, funext_iff, Prod.ext_iff]

/-- With the singularity `y⁻²` the operator does not extend: on `ϕ = t₂ dx⁰` it has no limit at
the boundary, so its value there is zero, as it is off the chart. -/
theorem scaledLinearization_junk {z : Coord} (hz : z 3 = 0) :
    scaledLinearization metric wildFields chart PUnit.unit (fun _ => constantPair) z = 0 ∧
      ∀ w : Coord, w 3 < 0 → scaledLinearization metric poleFields chart PUnit.unit
        (fun _ => constantPair) w = 0 := by
  refine ⟨FurtherTheory.scaledLinearization_of_not_tendsto _ hz fun v hv => ?_, fun w hw => ?_⟩
  · have := FurtherTheory.nhdsWithin_pos_neBot (φ := chart) (mem_domain_chart.2 hz.ge)
    have hy : Tendsto (fun w : Coord => w 3) (𝓝[domain chart ∩ {w | 0 < w 3}] z) (𝓝 0) := by
      simpa [hz] using ((continuous_apply 3).tendsto z).mono_left nhdsWithin_le_nhds
    have h := hy.smul (((continuous_snd.comp continuous_snd).tendsto v).comp hv)
    rw [zero_smul] at h
    refine triple_two_ne_zero (neg_eq_zero.1 (tendsto_nhds_unique
      (tendsto_const_nhds.congr' ?_) h))
    filter_upwards [self_mem_nhdsWithin] with w hw
    have hw' : 0 < w 3 := hw.2
    simp only [Function.comp_apply, linearization, wildFields]
    rw [higgsIn_fields hw', connectionIn_fields, gram_chart hw'.le]
    simp [constantPair, jetLinearization, divergence, Matrix.one_apply, ← smul_sub, smul_smul,
      hw'.ne', ← triple_commutator, Fin.sum_univ_four]
  · have hd : w ∉ domain chart := fun h => (mem_domain_chart.1 h).not_gt hw
    simp only [scaledLinearization, if_neg hw.le.not_gt, hd, false_and, if_false]

/-- With no connection, flat coefficients and constant values the linearisation is homogeneous in
the one-form `Φ`. -/
theorem jetLinearization_constant_smul_higgs (r : ℝ) (Φ : Fin 4 → Matrix (Fin 2) (Fin 2) ℂ)
    (p : (Fin 4 → Matrix (Fin 2) (Fin 2) ℂ) × (Fin 4 → Matrix (Fin 2) (Fin 2) ℂ)) :
    jetLinearization 1 0 0 (r • Φ) ((p.1, 0), (p.2, 0)) =
      r • jetLinearization 1 0 0 Φ ((p.1, 0), (p.2, 0)) := by
  refine Prod.ext (funext₂ fun μ ν => ?_) (Prod.ext ?_ ?_) <;>
    simp [jetLinearization, divergence, starTwo, ← smul_sub, ← Finset.smul_sum, smul_comm _ r] <;>
    module

/-- The boundary value at the pole on any constant pair `p`: the zero order coefficient at
`y = 0` is the algebraic part of the linearisation at `Φ = ∑ tₐ dxᵃ`, with no derivatives. -/
theorem scaledLinearization_pole_boundary_value (p : fieldValues group) {z : Coord} (hz : z 3 = 0) :
    scaledLinearization metric poleFields chart PUnit.unit (fun _ => p) z =
      jetLinearization 1 0 0 (Fin.snoc triple 0 : Fin 4 → Matrix (Fin 2) (Fin 2) ℂ)
        ((p.1.1, 0), (p.1.2, 0)) := by
  refine FurtherTheory.scaledLinearization_of_tendsto _ (mem_domain_chart.2 hz.ge) hz
    (tendsto_const_nhds.congr' ?_)
  filter_upwards [self_mem_nhdsWithin] with w hw
  have hw' : 0 < w 3 := hw.2
  simp only [linearization, poleFields]
  rw [higgsIn_fields hw', connectionIn_fields, gram_chart hw'.le, divCoeff_chart hw'.le]
  refine ((congrArg (fun X => w 3 • X) (jetLinearization_constant_smul_higgs (w 3)⁻¹
    (Fin.snoc triple 0) p.1)).trans ?_).symm
  rw [smul_smul, mul_inv_cancel₀ hw'.ne', one_smul]

/-- The boundary value sees the fields: on the same pair it is not the same at the pole as at the
zero fields. -/
theorem scaledLinearization_pole_ne_zeroFields_boundary :
    scaledLinearization metric poleFields chart PUnit.unit (fun _ => constantPair) 0 ≠
      scaledLinearization metric zeroFields chart PUnit.unit (fun _ => constantPair) 0 := by
  rw [scaledLinearization_zeroFields_boundary rfl]
  exact (scaledLinearization_pole_gauge_boundary rfl).2

/-- The zero operator is not elliptic uniformly degenerate: its symbol is zero. -/
theorem not_isEllipticUniformlyDegenerate_zero :
    ¬ IsEllipticUniformlyDegenerate (bundle group) HalfSpace.orientation fun _ _ _ _ => 0 := by
  intro h
  obtain ⟨L, ⟨-, a, b, -, -, -, heq, hbij⟩, hL⟩ :=
    h chart isOrientedChart_chart PUnit.unit (subset_univ _)
  set z : Coord := Pi.single 3 1 with hzdef
  have hz : z ∈ domain chart := by rw [domain_chart]; simp [hzdef]
  have hy : 0 < z 3 := by simp [hzdef]
  have hd := (hasFDerivAt_apply (𝕜 := ℝ) (F' := fun _ : Fin 4 => ℝ) 0 z).smul_const connectionPair
  have h0 : a 0 z connectionPair = 0 := by
    have e := heq _ z hz hy hd.differentiableAt
    rw [Subtype.ext (hL _ z hz hy hd.differentiableAt) (a2 := (0 : equationValues group))] at e
    erw [hd.fderiv] at e
    simpa [Fin.sum_univ_four, hzdef] using e.symm
  have hne : connectionPair ≠ 0 := fun hc => triple_one_ne_zero (by
    simpa [connectionPair] using congrArg (fun p : fieldValues group => p.1.1 0) hc)
  exact hne ((hbij z hz (Pi.single 0 1) (by simp)).injective
    (show (∑ μ, (Pi.single 0 1 : Fin 4 → ℝ) μ • a μ z connectionPair) =
      ∑ μ, (Pi.single 0 1 : Fin 4 → ℝ) μ • a μ z 0 by simp [h0]))

/-- The symbol of `d + d*` for the flat metric on the covector `dxᵘ`, between the value spaces. -/
def flatSymbol (μ : Fin 4) : fieldValues group →L[ℝ] equationValues group :=
  LinearMap.toContinuousLinearMap
    { toFun := fun p => ⟨linearisationSymbol 1 (Pi.single μ 1) p, linearisationSymbol_mem _ _ _ p.2⟩
      map_add' := fun _ _ => Subtype.ext (linearisationSymbol_add _ _ _ _)
      map_smul' := fun _ _ => Subtype.ext (linearisationSymbol_smul _ _ _ _) }

/-- The operator `u ↦ yᵏ ∑ σ(dxᵘ) ∂ᵤ u` on functions of the coordinates, the sum being over the
directions in `D`; for all four directions it is `yᵏ (d + d*)` for the flat metric. -/
def flatOperator (k : ℕ) (D : Finset (Fin 4)) (u : Coord → fieldValues group) (z : Coord) :
    Target (Matrix (Fin 2) (Fin 2) ℂ) :=
  (∑ μ ∈ D, flatSymbol μ (z 3 ^ k • fderiv ℝ u z (Pi.single μ 1)) : equationValues group)

/-- The flat symbol is invertible on every covector that is not zero. -/
theorem bijective_flatSymbol {ξ : Fin 4 → ℝ} (hξ : ξ ≠ 0) :
    Function.Bijective fun p => ∑ μ, ξ μ • flatSymbol μ p := by
  have h : ∀ p : fieldValues group, ((∑ μ, ξ μ • flatSymbol μ p : equationValues group) :
      Target (Matrix (Fin 2) (Fin 2) ℂ)) = linearisationSymbol 1 ξ p := fun p => by
    rw [linearisationSymbol_eq_sum]
    simp [flatSymbol]
  have hbij := bijOn_linearisationSymbol (𝔸 := Matrix (Fin 2) (Fin 2) ℂ) (g := 1)
    Matrix.PosDef.one hξ (Submodule.span ℝ (Gauge.lieAlgebra group))
  constructor
  · intro p q hpq
    refine Subtype.ext (hbij.injOn p.2 q.2 ?_)
    rw [← h, ← h]
    exact congrArg Subtype.val hpq
  · rintro ⟨w, hw⟩
    obtain ⟨p, hp, hpw⟩ := hbij.surjOn hw
    exact ⟨⟨p, hp⟩, Subtype.ext ((h _).trans hpw)⟩

/-- A map between the value spaces whose combination along `dxᵘ` is injective is not zero on
`connectionPair`. -/
theorem apply_connectionPair_ne_zero {a : Fin 4 → fieldValues group →L[ℝ] equationValues group}
    {μ : Fin 4} (h : Function.Injective fun p => ∑ ν, (Pi.single μ 1 : Fin 4 → ℝ) ν • a ν p) :
    a μ connectionPair ≠ 0 := fun h0 => by
  have hp : connectionPair = 0 := h (by
    simp only [map_zero, smul_zero, Finset.sum_const_zero]
    rw [Fintype.sum_eq_single μ fun ν hν => by rw [Pi.single_eq_of_ne hν, zero_smul], h0,
      smul_zero])
  exact triple_one_ne_zero (by
    simpa [connectionPair] using congrArg (fun p : fieldValues group => p.1.1 0) hp)

/-- The derivative of `v ↦ (vᵘ - zᵘ) p` along `∂ᵥ`. -/
theorem fderiv_sub_smul (μ ν : Fin 4) (z : Coord) (p : fieldValues group) :
    DifferentiableAt ℝ (fun v : Coord => (v μ - z μ) • p) z ∧
      fderiv ℝ (fun v : Coord => (v μ - z μ) • p) z (Pi.single ν 1) = if ν = μ then p else 0 := by
  have hd := ((hasFDerivAt_apply (𝕜 := ℝ) (F' := fun _ : Fin 4 => ℝ) μ z).sub_const
    (z μ)).smul_const p
  refine ⟨hd.differentiableAt, ?_⟩
  erw [hd.fderiv]
  show (Pi.single ν 1 : Coord) μ • p = _
  by_cases h : ν = μ
  · rw [if_pos h, h, Pi.single_eq_same, one_smul]
  · rw [if_neg h, Pi.single_eq_of_ne (Ne.symm h), zero_smul]

/-- The half line of the points with coordinates `(0, 0, 0, s)` runs to the origin in the chart. -/
theorem tendsto_single_chart :
    Tendsto (fun s : ℝ => (Pi.single 3 s : Coord)) (𝓝[>] 0) (𝓝[domain chart] 0) := by
  refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
  · refine tendsto_pi_nhds.2 fun μ => ?_
    by_cases hμ : μ = 3
    · subst hμ
      simp only [Pi.single_eq_same, Pi.zero_apply]
      exact tendsto_id.mono_left nhdsWithin_le_nhds
    · simp [hμ]
  · filter_upwards [self_mem_nhdsWithin] with s (hs : 0 < s)
    rw [domain_chart]
    simpa using hs.le

/-- Of the operators `yᵏ (d + d*)` and their parts along some of the directions, only `y (d + d*)`
is elliptic uniformly degenerate. Without the factor `y` the coefficients do not extend to `y = 0`,
with a higher power the symbol vanishes there, and without one of the directions it is not
invertible. -/
theorem isEllipticUniformlyDegenerate_flatOperator_iff (k : ℕ) (D : Finset (Fin 4)) :
    IsEllipticUniformlyDegenerate (bundle group) HalfSpace.orientation
      (fun _ _ => flatOperator k D) ↔ k = 1 ∧ D = Finset.univ := by
  constructor
  · intro h
    obtain ⟨L, ⟨-, a, b, ha, -, -, heq, hbij⟩, hL⟩ :=
      h chart isOrientedChart_chart PUnit.unit (subset_univ _)
    have key : ∀ (μ : Fin 4) (s : ℝ), 0 < s → s • a μ (Pi.single 3 s) connectionPair =
        if μ ∈ D then s ^ k • flatSymbol μ connectionPair else 0 := by
      intro μ s hs
      set z : Coord := Pi.single 3 s with hzdef
      have hy' : z 3 = s := by simp [hzdef]
      have hy : 0 < z 3 := hy' ▸ hs
      have hz : z ∈ domain chart := by rw [domain_chart]; exact hy.le
      have hd := fun ν => fderiv_sub_smul μ ν z connectionPair
      have e := Subtype.ext ((heq _ z hz hy (hd 0).1) ▸ hL _ z hz hy (hd 0).1)
      have h1 : ∑ ν, a ν z (z 3 • fderiv ℝ (fun v : Coord => (v μ - z μ) • connectionPair) z
          (Pi.single ν 1)) + b z ((z μ - z μ) • connectionPair) = s • a μ z connectionPair := by
        simp only [(hd _).2, hy', sub_self, zero_smul, map_zero, add_zero]
        rw [Fintype.sum_eq_single μ fun ν hν => by rw [if_neg hν, smul_zero, map_zero], if_pos rfl,
          map_smul]
      have h2 : ∑ ν ∈ D, flatSymbol ν (z 3 ^ k • fderiv ℝ
          (fun v : Coord => (v μ - z μ) • connectionPair) z (Pi.single ν 1)) =
            if μ ∈ D then s ^ k • flatSymbol μ connectionPair else 0 := by
        simp only [(hd _).2, hy']
        split_ifs with h
        · rw [Finset.sum_eq_single_of_mem μ h fun ν _ hν => by rw [if_neg hν, smul_zero, map_zero],
            if_pos rfl, map_smul]
        · refine Finset.sum_eq_zero fun ν hν => ?_
          rw [if_neg (ne_of_mem_of_not_mem hν h), smul_zero, map_zero]
      exact h1.symm.trans (e.trans h2)
    have hD : ∀ μ, μ ∈ D := fun μ => by
      by_contra h
      have e := key μ 1 one_pos
      rw [if_neg h, one_smul] at e
      exact apply_connectionPair_ne_zero
        (hbij (Pi.single 3 1) (by rw [domain_chart]; simp) (Pi.single μ 1) (by simp)).injective e
    refine ⟨?_, Finset.eq_univ_of_forall hD⟩
    have h0 : (0 : Coord) ∈ domain chart := by simp [domain_chart]
    have hlim := (((ha 0).continuousOn.clm_apply
      (continuousOn_const (c := connectionPair))) 0 h0).tendsto.comp tendsto_single_chart
    have hid : Tendsto (fun s : ℝ => s) (𝓝[>] 0) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
    have hs : ∀ s : ℝ, 0 < s → s • a 0 (Pi.single 3 s) connectionPair =
        s ^ k • flatSymbol 0 connectionPair := fun s hs => by rw [key 0 s hs, if_pos (hD 0)]
    obtain _ | _ | k := k
    · have h1 : Tendsto (fun s : ℝ => s • a 0 (Pi.single 3 s) connectionPair) (𝓝[>] 0)
          (𝓝 (flatSymbol 0 connectionPair)) := tendsto_const_nhds.congr' (by
        filter_upwards [self_mem_nhdsWithin] with s h
        rw [hs s h, pow_zero, one_smul])
      have h2 := hid.smul hlim
      rw [zero_smul] at h2
      exact absurd (tendsto_nhds_unique h1 h2)
        (apply_connectionPair_ne_zero (bijective_flatSymbol (by simp)).injective)
    · rfl
    · have h1 : Tendsto (fun s : ℝ => a 0 (Pi.single 3 s) connectionPair) (𝓝[>] 0) (𝓝 0) := by
        have h2 := (hid.pow (k + 1)).smul_const (flatSymbol 0 connectionPair)
        rw [zero_pow k.succ_ne_zero, zero_smul] at h2
        refine h2.congr' ?_
        filter_upwards [self_mem_nhdsWithin] with s h
        refine smul_right_injective _ (ne_of_gt (mem_Ioi.1 h)) ?_
        show s • s ^ (k + 1) • _ = s • _
        rw [hs s h, smul_smul, ← pow_succ']
      exact absurd (tendsto_nhds_unique hlim h1)
        (apply_connectionPair_ne_zero (hbij 0 h0 (Pi.single 0 1) (by simp)).injective)
  · rintro ⟨rfl, rfl⟩ φ hφ i -
    refine ⟨fun u z => ∑ μ, flatSymbol μ (z 3 • fderiv ℝ u z (Pi.single μ 1)), ⟨hφ.1,
      fun μ _ => flatSymbol μ, 0, fun _ => contDiffOn_const, contDiffOn_const, contDiffOn_const,
      fun u z _ _ _ => (add_zero _).symm, fun z _ ξ hξ => bijective_flatSymbol hξ⟩,
      fun u z _ _ _ => ?_⟩
    simp only [flatOperator, pow_one]

end KapustinWitten.LinearisationSanity

end
