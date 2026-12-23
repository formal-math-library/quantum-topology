import Canon.FieldTheory.BVBFV.TorsionHalfDensity
import Canon.Lemmas.FieldTheory.BVBFV.Berezinian
import Canon.Lemmas.FieldTheory.BVBFV.IntervalClasses
import Canon.Lemmas.FieldTheory.BVBFV.PeriodsAgree
import Canon.Lemmas.FieldTheory.BVBFV.PhaseGluing
import Canon.Lemmas.FieldTheory.BVBFV.TorsionHalfDensity
import Canon.Lemmas.FurtherNotions.BVBFV.IntervalTorsion
import Canon.Lemmas.QuantisationTheory.BVBFV.GluedState.TorsionBases
import Canon.Lemmas.FieldTheoryResults.BVBFV.State

/-!
# Tests for the torsion half-density

On the interval the torsion relative to both ends is `|c|` in the basis `c dt`, relative to one end
it is `1` and relative to none it is `|c|⁻¹` in the basis `c`.  The phase has the exponents of the
Betti numbers `β₀`, `β₁`, `β₂`.  The interval has a torsion half-density, which need not be real;
neither a constant function of bases nor the half-density with the inverse torsion is one.  It is the
torsion of the states of perturbative theories on cohomological residual fields.
-/

noncomputable section

namespace BVBFV.TorsionHalfDensitySanity

open scoped Manifold ContDiff Matrix
open Module Manifold MeasureTheory IntervalModel IntervalEdge Gauge.IsReidemeisterTorsion

set_option maxSynthPendingDepth 3

/-! ### The torsion of the interval -/

/-- The faces outside both ends: the edge. -/
theorem relativeFaces_both :
    relativeFaces both edge = ({Finset.univ} : Finset (Finset (Fin 2))) := by
  classical
  ext s
  refine (mem_filter_faces_iff Set.univ s).trans ?_
  simp only [Set.mem_univ, not_true_eq_false, and_false, exists_false, or_false,
    Finset.mem_singleton]

/-- The faces outside the left end. -/
theorem relativeFaces_mixed :
    relativeFaces mixed edge = ({{1}, Finset.univ} : Finset (Finset (Fin 2))) := by
  classical
  ext s
  refine (mem_filter_faces_iff ({Sum.inl 0} : Set Ends) s).trans ?_
  simp [Fin.exists_fin_two, or_comm]

/-- The faces outside no end: all of them. -/
theorem relativeFaces_none :
    relativeFaces none edge = ({{0}, {1}, Finset.univ} : Finset (Finset (Fin 2))) := by
  classical
  ext s
  refine (mem_filter_faces_iff ∅ s).trans ?_
  simp [Fin.exists_fin_two, or_comm, or_left_comm]

/-- The integral of `c dt` over the edge is `c`. -/
theorem facePeriod_dt (c : ℝ) (s : Finset (Fin 2)) (hs : s.card = 1 + 1) :
    facePeriod (P := both) (q := 1) edge (c • IntervalForms.dt) s = c := by
  have hmem : s ∈ edge.faces ∧ s.card = 1 + 1 := ⟨Finset.card_pos.1 (by omega), hs⟩
  obtain rfl : s = Finset.univ := Finset.eq_univ_of_card s (by rw [hs, Fintype.card_fin])
  unfold facePeriod
  erw [dif_pos hmem]
  refine (integral_const_mul c _).trans ((congrArg (c * ·) (setIntegral_dt ?_)).trans (mul_one c))
  intro x hx
  show (facePoint (Finset.univ : Finset (Fin 2)) hs _) 1 = x 0
  have he : ∀ i, ((Finset.univ : Finset (Fin 2)).orderIsoOfFin hs i : Fin 2) = i := by
    intro i
    rw [Finset.coe_orderIsoOfFin_apply]
    exact congrFun (Finset.orderEmbOfFin_unique hs (f := id) (fun _ => Finset.mem_univ _)
      strictMono_id).symm i
  simp only [facePoint, he, dif_pos hx, affineSimplex.toStdSimplex]
  simp

/-- The integral of the constant `c` over a vertex is `c`. -/
theorem facePeriod_const (c : ℝ) (s : Finset (Fin 2)) (hs : s.card = 0 + 1) :
    facePeriod (P := none) (q := 0) edge (c • IntervalForms.ofFun fun _ => 1) s = c := by
  have hmem : s ∈ edge.faces ∧ s.card = 0 + 1 := ⟨Finset.card_pos.1 (by omega), hs⟩
  unfold facePeriod
  erw [dif_pos hmem]
  refine Eq.trans ?_ (setIntegral_point c)
  exact setIntegral_congr_fun (Set.toFinite (affineSimplex 0)).measurableSet fun x _ => mul_one c

open Manifold.DeRhamPeriods AlgebraicTopology in
/-- **The integrals over the simplices are the periods of de Rham classes**, in every degree: over a
relative cycle of a triangulation of class `C¹` they add up to the value of the class of the form
on this cycle. -/
theorem sum_facePeriod_eq_evalChain {n q : ℕ} {P : PolarisedManifold n} {T : TriangulationB P.M}
    (hT : T.IsOfClass (𝓡∂ (n + 1)) 1) (α : P.closedA q) (a : Face (relativeFaces P T) q →₀ ℤ)
    (ha : T.faceChain (relativeFaces_subset T) q a ∈ relativeCycles P.M (P.incl '' P.aPart) q) :
    a.sum (fun s m => (m : ℝ) * facePeriod T α.1.1 s.1) =
      relativeCohomology.evalChain ℝ ℝ (T.faceChain (relativeFaces_subset T) q a) ha
        ((isBoundaryEmbedding_incl P).deRhamEquiv P.isClopen_aPart q (P.classA q α)) :=
  periodsAgree hT q α a ha

/-- **Relative to both ends the torsion in the basis `c dt` is `|c|`.** -/
theorem isRelativeTorsion_both {c : ℝ} (hc : c ≠ 0) :
    IsRelativeTorsion both (basesBoth hc) |c| := by
  obtain ⟨hz, hd, hv⟩ := torsion_both relativeFaces_both hc
    (Z := fun p => Matrix.of fun _ _ => c) fun _ _ => rfl
  refine ⟨edge, fun p => Matrix.of fun _ _ => c, isOfClass_edge,
    exists_simplex_subset Set.univ, fun p => ⟨fun m => hz p m, fun j => ?_⟩, hd, hv.symm⟩
  rcases p with _ | _ | p
  · exact j.elim0
  · refine ⟨c • IntervalForms.closedDt Set.univ, ((both.classA 1).map_smul c
      (IntervalForms.closedDt Set.univ)).trans (basesBoth_apply hc j).symm, 0, fun a => ?_⟩
    rw [Matrix.mulVec_zero]
    exact ((add_zero _).trans (facePeriod_dt c a.1.1 a.1.2.2)).symm
  · exact j.elim0

/-- **Relative to one end the torsion is one.** -/
theorem isRelativeTorsion_mixed : IsRelativeTorsion mixed basesOne 1 := by
  obtain ⟨hz, hd, hv⟩ := torsion_one (v := (1 : Fin 2)) relativeFaces_mixed
    (Z := fun p => Matrix.of fun _ j => (0 : ℝ))
  exact ⟨edge, _, isOfClass_edge, exists_simplex_subset _,
    fun p => ⟨fun m => hz p m, fun j => j.elim0⟩, hd, hv.symm⟩

/-- **Relative to no end the torsion in the basis `c` is `|c|⁻¹`.** -/
theorem isRelativeTorsion_none {c : ℝ} (hc : c ≠ 0) :
    IsRelativeTorsion none (basesNone hc) |c|⁻¹ := by
  obtain ⟨hz, hd, hv⟩ := torsion_none relativeFaces_none hc
    (Z := fun p => Matrix.of fun _ _ => c) fun _ _ => rfl
  refine ⟨edge, fun p => Matrix.of fun _ _ => c, isOfClass_edge,
    exists_simplex_subset ∅, fun p => ⟨fun m => hz p m, fun j => ?_⟩, hd, hv.symm⟩
  rcases p with _ | p
  · refine ⟨c • IntervalForms.closedOne rfl, ((none.classA 0).map_smul c
      (IntervalForms.closedOne rfl)).trans (basesNone_apply hc j).symm, 0, fun a => ?_⟩
    rw [Matrix.mulVec_zero]
    exact ((add_zero _).trans (facePeriod_const c a.1.1 a.1.2.2)).symm
  · rcases p with _ | p <;> exact j.elim0

/-- The torsion is positive and does not depend on the triangulation. -/
theorem isRelativeTorsion_pos_and_unique {n : ℕ} {P : PolarisedManifold n} {k : ℕ → ℕ}
    {h : ∀ p, Basis (Fin (k p)) ℝ (P.cohomologyA p)} {t t' : ℝ} (ht : IsRelativeTorsion P h t)
    (ht' : IsRelativeTorsion P h t') : 0 < t ∧ t = t' :=
  ⟨ht.pos, ht.unique ht'⟩

/-- **In the basis `2 dt` the inverse number is not the torsion.** -/
theorem not_isRelativeTorsion_inverse :
    ¬ IsRelativeTorsion both (basesBoth (two_ne_zero (α := ℝ))) (1 / 2) := fun h => by
  have h' := (isRelativeTorsion_both (two_ne_zero (α := ℝ))).unique h
  norm_num at h'

/-! ### The phase -/

/-- Without classes the phase is one. -/
theorem phase_zero (d : ℕ) (ħ : ℝ) : phase d ħ 0 = 1 := by
  simp [phase, phaseExponent]

/-- One class of degree zero. -/
theorem phase_degree_zero (ħ : ℝ) :
    phase 1 ħ (Pi.single 0 1) = ((2 * Real.pi * ħ : ℝ) : ℂ) ^ (-(1 / 4) : ℂ) *
      (-Complex.I * ħ) ^ (1 / 4 : ℂ) := by
  simp [phase, phaseExponent, Finset.sum_range_succ]

/-- One class of top degree on a curve. -/
theorem phase_degree_one (ħ : ℝ) :
    phase 1 ħ (Pi.single 1 1) = ((2 * Real.pi * ħ : ℝ) : ℂ) ^ (1 / 4 : ℂ) *
      (-Complex.I * ħ) ^ (3 / 4 : ℂ) := by
  simp [phase, phaseExponent, Finset.sum_range_succ]
  norm_num

/-- One class of degree two in dimension three. -/
theorem phase_degree_two (ħ : ℝ) :
    phase 3 ħ (Pi.single 2 1) = ((2 * Real.pi * ħ : ℝ) : ℂ) ^ (-(5 / 4) : ℂ) *
      (-Complex.I * ħ) ^ (-(3 / 4) : ℂ) := by
  simp [phase, phaseExponent, Finset.sum_range_succ]
  norm_num

/-- The phase is multiplicative in the Betti numbers. -/
theorem phase_add (d : ℕ) {ħ : ℝ} (hħ : 0 < ħ) (β β' : ℕ → ℕ) :
    phase d ħ (β + β') = phase d ħ β * phase d ħ β' := by
  have h1 : ((2 * Real.pi * ħ : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.2 (mul_ne_zero (mul_ne_zero two_ne_zero Real.pi_ne_zero) hħ.ne')
  have h2 : -Complex.I * ħ ≠ 0 :=
    mul_ne_zero (neg_ne_zero.2 Complex.I_ne_zero) (Complex.ofReal_ne_zero.2 hħ.ne')
  have h : ∀ e, phaseExponent d (β + β') e = phaseExponent d β e + phaseExponent d β' e :=
    fun e => by simp [phaseExponent, mul_add, Finset.sum_add_distrib]
  rw [phase, h, h, Complex.cpow_add _ _ h1, Complex.cpow_add _ _ h2, phase, phase]
  ring

/-- The phase does not vanish. -/
theorem phase_ne_zero (d : ℕ) {ħ : ℝ} (hħ : 0 < ħ) (β : ℕ → ℕ) : phase d ħ β ≠ 0 :=
  mul_ne_zero ((Complex.cpow_ne_zero_iff).2 (Or.inl (Complex.ofReal_ne_zero.2
      (mul_ne_zero (mul_ne_zero two_ne_zero Real.pi_ne_zero) hħ.ne'))))
    ((Complex.cpow_ne_zero_iff).2 (Or.inl
      (mul_ne_zero (neg_ne_zero.2 Complex.I_ne_zero) (Complex.ofReal_ne_zero.2 hħ.ne'))))

/-- **The phase for every shift `k` of the fields**, with both exponents written out. -/
theorem phase_eq (d : ℕ) (ħ : ℝ) (β : ℕ → ℕ) (k : ℕ) :
    phase d ħ β k = ((2 * Real.pi * ħ : ℝ) : ℂ) ^
        (∑ j ∈ Finset.range (d + 1), ((-1) ^ k / 4 + 1 / 2 * j * (-1) ^ (j + 1)) * (β j : ℂ)) *
      (Complex.exp (-(Real.pi * Complex.I / 2)) * ħ) ^
        ∑ j ∈ Finset.range (d + 1), (-(-1) ^ k / 4 + 1 / 2 * j * (-1) ^ (j + 1)) * (β j : ℂ) := by
  have hI : Complex.exp (-(Real.pi * Complex.I / 2)) = -Complex.I := by
    rw [Complex.exp_neg, mul_div_right_comm, Complex.exp_pi_div_two_mul_I, Complex.inv_I]
  rw [hI]
  induction k using Nat.twoStepInduction with
  | zero => simp [phase, phaseExponent, neg_div]
  | one => simp [phase, phaseExponent, neg_div]
  | more k h _ => simpa [phase, pow_add] using h

/-- For fields of even shift the quarters change sign. -/
theorem phase_degree_zero_even (ħ : ℝ) :
    phase 1 ħ (Pi.single 0 1) 2 = ((2 * Real.pi * ħ : ℝ) : ℂ) ^ (1 / 4 : ℂ) *
      (-Complex.I * ħ) ^ (-(1 / 4) : ℂ) := by
  simp [phase, phaseExponent, Finset.sum_range_succ]

/-- **The phases glue.**  The interval with one end of each kind is made of one without `A`-end and
one with two; the seam has one pair of odd fields, whose integral is `i / ħ`, and the phase of the
whole is one. -/
theorem phase_interval_glue {ħ : ℝ} (hħ : 0 < ħ) :
    phase 1 ħ bettiNone * phase 1 ħ bettiBoth * (Complex.I / ħ) = phase 1 ħ bettiOne := by
  have h := phase_mul_phase (d := 1) (k₁ := bettiNone) (k₂ := bettiBoth) (k := bettiOne)
    (r := Pi.single 0 1) (fun j hj => by interval_cases j <;> rfl) rfl hħ
  simpa [Finset.sum_filter] using h

/-! ### The half-density -/

/-- **There is exactly one**, on a manifold with a triangulation adapted to `∂₁M`: the half-density
`T_M`. -/
theorem existsUnique_isTorsionHalfDensity {n : ℕ} {P : PolarisedManifold n}
    {T₀ : TriangulationB P.M} (hT₀ : T₀.IsOfClass (𝓡∂ (n + 1)) 1)
    (hcov : ∀ x ∈ P.incl '' P.aPart,
      ∃ s ∈ faces T₀, x ∈ T₀.simplex s ∧ T₀.simplex s ⊆ P.incl '' P.aPart) (ħ : ℝ) :
    ∃! T, IsTorsionHalfDensity P ħ T :=
  let ⟨T, hT⟩ := exists_isTorsionHalfDensity_of_triangulation hT₀ hcov
  ⟨T, hT, fun _ hT' => hT'.eq hT⟩

/-- **Its value is `ξ τ(M, ∂₁M)` at every basis** made of bases of `H(M, ∂₁M)` and the dual bases
for the integration pairing, not at one of them alone. -/
theorem isTorsionHalfDensity_apply {n : ℕ} {P : PolarisedManifold n}
    {b : ∀ g h, ResidualFields P g →ₗ[ℝ] ResidualFields P h →ₗ[ℝ] ℝ} (hb : IsResidualPairing P b)
    {ħ : ℝ} {T : GradedBasis (ResidualFields P) → ℂ} (hT : IsTorsionHalfDensity P ħ T)
    {k : ℕ → ℕ} {hA : ∀ p, Basis (Fin (k p)) ℝ (P.cohomologyA p)}
    {hB : ∀ p, Fin (k p) → P.cohomologyB (n + 1 - p)} (hdual : ∀ p ≤ n + 1, ∀ i j,
      b ((n : ℤ) - 1 - (n + 1 - p : ℕ)) (1 - p) (residualB P (n + 1 - p) (hB p i))
        (residualA P p (hA p j)) = if i = j then 1 else 0)
    {e : GradedBasis (ResidualFields P)} (he : IsMadeOf (fun p => hA p) hB e) {t : ℝ}
    (ht : IsRelativeTorsion P hA t) : T e = phase (n + 1) ħ k * t := by
  obtain rfl := hb.eq_residualPairing P
  exact hT.apply_eq hdual he ht

/-- The half-density with the value `ξ |c|` at the basis of `c dt` and its dual. -/
def intervalDensity {c : ℝ} (hc : c ≠ 0) (ħ : ℝ) :
    GradedBasis (ResidualFields both) → ℂ :=
  fun e => |berezinian (gradedBasisBoth hc) e| ^ (1 / 2 : ℝ) • (phase 1 ħ bettiBoth * (|c| : ℝ))

/-- **The interval has a torsion half-density.** -/
theorem isTorsionHalfDensity_interval {c : ℝ} (hc : c ≠ 0) (ħ : ℝ) :
    IsTorsionHalfDensity both ħ (intervalDensity hc ħ) := by
  have hfin := finite_setOf_nontrivial_residualFields both
  refine ⟨isHalfDensity_extend hfin _ _, _, isResidualPairing_residualPairing both, bettiBoth, basesBoth hc, dualBoth c, gradedBasisBoth hc,
    |c|, residualPairing_dualBoth hc, (exists_gradedBasis_both hc).choose_spec,
    isRelativeTorsion_both hc, ?_⟩
  show |berezinian _ _| ^ (1 / 2 : ℝ) • _ = _
  rw [berezinian_self hfin, abs_one, Real.one_rpow, one_smul]

/-- With ends of both kinds the half-density is the constant one. -/
theorem isTorsionHalfDensity_mixed (ħ : ℝ) :
    IsTorsionHalfDensity mixed ħ fun _ => 1 := by
  have hs := subsingleton_residualFields_mixed
  have hi : ∀ g, IsEmpty (Fin (finrank ℝ (ResidualFields mixed g))) := fun g => by
    rw [finrank_zero_of_subsingleton]
    infer_instance
  let e : GradedBasis (ResidualFields mixed) := fun g =>
    haveI := hi g
    Basis.empty _
  refine ⟨fun e e' => ?_, _, isResidualPairing_residualPairing mixed, bettiOne, basesOne, fun _ i => i.elim0, e, 1,
    fun p _ i => i.elim0, fun g v => ⟨fun ⟨i, _⟩ => (hi g).elim i, ?_⟩,
    isRelativeTorsion_mixed, ?_⟩
  · have h : berezinian e e' = 1 := finprod_eq_one_of_forall_eq_one fun g => by
      have := hi g
      simp
    rw [h, abs_one, Real.one_rpow, one_smul]
  · rintro (⟨p, -, i, -⟩ | ⟨p, -, i, -⟩) <;> exact i.elim0
  · rw [show phase (0 + 1) ħ bettiOne = 1 from phase_zero 1 ħ, Complex.ofReal_one, mul_one]

/-- Doubling the basis in degree zero doubles the Berezinian. -/
theorem exists_berezinian_eq_two (e : GradedBasis (ResidualFields both)) :
    ∃ e' : GradedBasis (ResidualFields both), berezinian e e' = 2 := by
  let two : ℝˣ := Units.mk0 2 two_ne_zero
  obtain ⟨e₀, he₀⟩ := exists_gradedBasis_both (one_ne_zero (α := ℝ))
  have hrank : finrank ℝ (ResidualFields both 0) = 1 := by
    have hmem : ∀ i, e₀ 0 i = residualA both 1 (basesBoth one_ne_zero 1 (0 : Fin 1)) := fun i => by
      rcases (he₀ 0 (e₀ 0 i)).1 ⟨i, rfl⟩ with ⟨p, hp, j, hj⟩ | ⟨p, hp, j, hj⟩
      · obtain rfl : p = 1 := by have := congrArg Sigma.fst hj; simp only at this; omega
        rw [Subsingleton.elim (α := Fin 1) j 0] at hj
        exact eq_of_heq (Sigma.mk.inj hj).2
      · have := congrArg Sigma.fst hj
        simp only at this
        omega
    obtain ⟨i, -⟩ := (he₀ (1 - ((1 : ℕ) : ℤ)) _).2
      (Or.inl ⟨1, le_rfl, (0 : Fin 1), rfl⟩)
    have hsub : Subsingleton (Fin (finrank ℝ (ResidualFields both 0))) :=
      ⟨fun i j => (e₀ 0).injective ((hmem i).trans (hmem j).symm)⟩
    refine le_antisymm ?_ (Fin.pos i)
    exact (Fintype.card_fin _).symm.le.trans (Fintype.card_le_one_iff_subsingleton.2 hsub)
  refine ⟨Function.update e 0 ((e 0).unitsSMul fun _ => two), ?_⟩
  rw [berezinian, finprod_eq_single _ (0 : ℤ) fun g hg => by
    rw [Function.update_of_ne hg, Basis.det_self, one_zpow]]
  rw [Function.update_self, Basis.det_unitsSMul_self, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin, hrank]
  simp [two]

/-- **A constant function of bases is not a torsion half-density.** -/
theorem not_isTorsionHalfDensity_constant :
    ¬ IsTorsionHalfDensity both 1
      fun _ => phase 1 1 bettiBoth * ((1 : ℝ) : ℂ) := by
  rintro ⟨h, -⟩
  obtain ⟨e', he'⟩ := exists_berezinian_eq_two (gradedBasisBoth (one_ne_zero (α := ℝ)))
  have h' := h (gradedBasisBoth (one_ne_zero (α := ℝ))) e'
  simp only [he', Complex.real_smul] at h'
  have hne : phase 1 1 bettiBoth * ((1 : ℝ) : ℂ) ≠ 0 :=
    mul_ne_zero (phase_ne_zero 1 one_pos _) (by simp)
  have h2 : ((|(2 : ℝ)| ^ (1 / 2 : ℝ) : ℝ) : ℂ) = 1 :=
    mul_right_cancel₀ hne (by rw [one_mul]; exact h'.symm)
  rw [Complex.ofReal_eq_one] at h2
  have h3 : (1 : ℝ) < |(2 : ℝ)| ^ (1 / 2 : ℝ) :=
    Real.one_lt_rpow (by norm_num) (by norm_num)
  linarith

/-- There is one torsion half-density on the interval: that of the basis `2 dt` is that of `dt`. -/
theorem intervalDensity_eq {ħ : ℝ} :
    intervalDensity (two_ne_zero (α := ℝ)) ħ = intervalDensity (one_ne_zero (α := ℝ)) ħ :=
  (isTorsionHalfDensity_interval _ ħ).eq (isTorsionHalfDensity_interval _ ħ)

/-- **The half-density with the inverse torsion is not one.** -/
theorem not_isTorsionHalfDensity_inverse :
    ¬ IsTorsionHalfDensity both 1 fun e =>
      |berezinian (gradedBasisBoth (two_ne_zero (α := ℝ))) e| ^ (1 / 2 : ℝ) •
        (phase 1 1 bettiBoth / ((|(2 : ℝ)| : ℝ) : ℂ)) := by
  intro h
  have hfin := finite_setOf_nontrivial_residualFields both
  have h' := h.apply_eq (residualPairing_dualBoth (two_ne_zero (α := ℝ)))
    (exists_gradedBasis_both _).choose_spec (isRelativeTorsion_both (two_ne_zero (α := ℝ)))
  change |berezinian (gradedBasisBoth _) (gradedBasisBoth _)| ^ (1 / 2 : ℝ) • _ = _ at h'
  rw [berezinian_self hfin, abs_one, Real.one_rpow, one_smul, show (0 + 1) = 1 from rfl] at h'
  have hne : phase 1 1 bettiBoth ≠ 0 := phase_ne_zero 1 one_pos _
  norm_num at h'
  field_simp at h'
  norm_num at h'

/-- **The phase counts**: at `ħ = 1` the half-density of the interval without ends in the
`A`-representation has a value that is not real. -/
theorem exists_isTorsionHalfDensity_im_ne_zero :
    ∃ T e, IsTorsionHalfDensity none 1 T ∧ (T e).im ≠ 0 :=
  FurtherNotions.BVBFV.exists_isTorsionHalfDensity_im_ne_zero

/-- The half-density with the value `ξ |c|⁻¹` at the basis of `c` and `a dt`. -/
def noneDensity {c a : ℝ} (hc : c ≠ 0) (ha : a ≠ 0) (ħ : ℝ) :
    GradedBasis (ResidualFields none) → ℂ :=
  fun e => |berezinian (gradedBasisNone hc ha) e| ^ (1 / 2 : ℝ) •
    (phase 1 ħ bettiNone * (|c|⁻¹ : ℝ))

/-- **Without ends in the `A`-representation too the interval has one.** -/
theorem isTorsionHalfDensity_none {c : ℝ} (hc : c ≠ 0) (ħ : ℝ) :
    IsTorsionHalfDensity none ħ
      (noneDensity hc (neg_ne_zero.2 (inv_ne_zero hc)) ħ) := by
  have hfin := finite_setOf_nontrivial_residualFields none
  refine ⟨isHalfDensity_extend hfin _ _, _, isResidualPairing_residualPairing none, bettiNone, basesNone hc, dualNone (-c⁻¹),
    gradedBasisNone hc (neg_ne_zero.2 (inv_ne_zero hc)), |c|⁻¹, residualPairing_dualNone hc,
    (exists_gradedBasis_none hc (neg_ne_zero.2 (inv_ne_zero hc))).choose_spec,
    isRelativeTorsion_none hc, ?_⟩
  show |berezinian _ _| ^ (1 / 2 : ℝ) • _ = _
  rw [berezinian_self hfin, abs_one, Real.one_rpow, one_smul]

/-- The dual classes matter: with twice the dual class it is another half-density. -/
theorem not_isTorsionHalfDensity_none_scaled :
    ¬ IsTorsionHalfDensity none 1
      (noneDensity (one_ne_zero (α := ℝ)) (show (-2 : ℝ) ≠ 0 by norm_num) 1) := by
  intro h
  have ha : -(1 : ℝ)⁻¹ ≠ 0 := neg_ne_zero.2 (inv_ne_zero one_ne_zero)
  have h' := h.apply_eq (residualPairing_dualNone (one_ne_zero (α := ℝ)))
    (exists_gradedBasis_none (one_ne_zero (α := ℝ)) ha).choose_spec
    (isRelativeTorsion_none (one_ne_zero (α := ℝ)))
  change |berezinian _ (gradedBasisNone _ ha)| ^ (1 / 2 : ℝ) • _ = _ at h'
  rw [berezinian_gradedBasisNone, show (0 + 1) = 1 from rfl, Complex.real_smul] at h'
  have hne : phase 1 1 bettiNone * ((|(1 : ℝ)|⁻¹ : ℝ) : ℂ) ≠ 0 :=
    mul_ne_zero (phase_ne_zero 1 one_pos _) (by simp)
  have h2 := mul_right_cancel₀ hne (h'.trans (one_mul _).symm)
  rw [Complex.ofReal_eq_one] at h2
  have h3 : |(-(1 : ℝ)⁻¹) / -2| ^ (1 / 2 : ℝ) < 1 :=
    Real.rpow_lt_one (abs_nonneg _) (by norm_num) (by norm_num)
  linarith

/-! ### The torsion of a perturbative state -/

open FieldTheoryResults.BVBFV QuantisationTheory.BVBFV in
/-- **The torsion of the states of perturbative theories.**  On cohomological residual fields, with
one component, the torsion `z ħ ^ e` of a state is this half-density: up to signs the coordinates
make a basis of the residual fields, and `T_M` has the value `z ħ ^ e` there. -/
theorem exists_isTorsionHalfDensity_eq_of_hasTorsion {n : ℕ} {P : PolarisedManifold n}
    {gf : GaugeFixing P} {c : ResidualBases gf} {z : ℂ} {e : ℤ}
    (h : (ResidualSpace.ofBases c).HasTorsion (hbarMonomial z e)) :
    ∃ a : GradedBasis (ResidualFields P),
      (∀ g j, ∃ y ε, |ε| = (1 : ℝ) ∧ c.coordinateVector y = ⟨g, ε • a g j⟩) ∧
        ∀ ħ : ℝ, 0 < ħ → ∃ T, IsTorsionHalfDensity P ħ T ∧ T a = z * (ħ : ℂ) ^ e := by
  have hf : (ResidualSpace.ofBases c).IsTorsionFactor Unit (HahnSeries.single e z) := by
    obtain ⟨z', e', hze, h'⟩ := hasTorsion_iff.1 h
    rw [← laurentHom_hbarMonomial, hze, laurentHom_hbarMonomial]
    exact h'
  have hz := Supplements.ResidualTorsion.ne_zero_of_isTorsionFactor hf
  obtain ⟨T, ⟨k, b, t, m, w, hb, ht, rfl, hv⟩, hT⟩ := isTorsionFactor_iff.1
    ((isTorsionFactor_ofBases_iff Unit).1 hf)
  rw [Fintype.card_unit, pow_one, eq_comm, single_eq_single_iff hz] at hT
  obtain ⟨rfl, rfl⟩ := hT
  obtain ⟨a, -, ha, hD⟩ := GluedState.exists_torsionBasis c hb ht
  exact ⟨a, ha, fun ħ hħ => let ⟨D, hD, hval⟩ := hD ħ; ⟨D, hD, hval.trans (hv ħ hħ).symm⟩⟩

end BVBFV.TorsionHalfDensitySanity

end
