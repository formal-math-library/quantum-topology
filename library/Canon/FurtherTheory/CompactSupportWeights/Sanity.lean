/-
Tests for the weight filtration on cohomology with compact supports.
-/
import Canon.AlgebraicGeometry.Analytic.ComplexPoints.Sanity
import Canon.AlgebraicGeometry.Grassmannian.WeightFiltration.Deligne.Sanity
import Canon.FurtherTheory.CompactSupportWeights
import Canon.Lemmas.FurtherTheory.CompactSupportWeights.Basic
import Canon.Lemmas.FurtherTheory.CompactSupportWeights.Point
import Canon.Lemmas.FurtherTheory.CompactSupportWeights.Punctured
import Canon.Lemmas.FurtherTheory.ProjectiveLine.RiemannSphere
import Canon.Lemmas.Grassmannian.CoframeSection
import Canon.Lemmas.Grassmannian.ProjectiveLine
import Canon.Lemmas.SingularCohomology.Chains
import Mathlib.Analysis.Convex.Contractible

/-!
# Tests for the weight filtration on cohomology with compact supports

* The weights of `H_c^i` are at most `i`.
* The projective line is regular over the one-point compactification of the affine line, and
  carrying the point at infinity along is what makes a class of `H_c^2(𝔸¹)` have weight two and
  no less.
* Complex conjugation of the projective line is continuous and not regular, neither as a map to the
  compactified affine line nor as a map to the projective line, whose global functions are constant;
  the constant map to infinity is regular.
* A point has a class in `H_c^0` of weight zero.
* The punctured line has a class in `H_c^1` of weight zero, so weights can lie below the degree.
* Weights are functorial along maps of one-point compactifications that preserve regularity.
* For a closed subset of a product of Grassmannians the weights with compact supports are at
  most those of its weight filtration.
* A smooth projective variety is pure.
-/

namespace FurtherTheory.CompactSupportWeightsSanity

open CategoryTheory MvPolynomial AlgebraicTopology AlgebraicGeometry Module Set Filter Topology
open ComplexPointsSanity (line coordinate ofCoordinate lineHomeomorph)
open Analytification.Sanity (affineLine eval_affineLinePoint)

noncomputable section

attribute [local instance] Grassmannian.classicalTopology

/-- The weights of the cohomology with compact supports in degree `i` are at most `i`. -/
theorem weight_le_degree {X : Scheme.{0}} (π : X ⟶ Spec (.of ℂ)) [IsSeparated π]
    [LocallyOfFiniteType π] [QuasiCompact π] {i k : ℕ} (h : i ≤ k) :
    compactSupportWeightFiltration π i k = ⊤ :=
  compactSupportWeightFiltration_eq_top π h

instance : LocallyOfFiniteType (affineLine (K := ℂ)) := by
  rw [HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)]
  exact RingHom.finiteType_algebraMap.2 inferInstance

instance : LocallyCompactSpace (analyticPoints line) :=
  lineHomeomorph.isClosedEmbedding.locallyCompactSpace

instance : T2Space (analyticPoints line) :=
  lineHomeomorph.isEmbedding.t2Space

/-- The inverse of a number, with the point at infinity for that of zero. -/
def invInfty : ℂ → OnePoint ℂ :=
  Function.update (fun w : ℂ => ((w⁻¹ : ℂ) : OnePoint ℂ)) 0 OnePoint.infty

theorem invInfty_of_ne {w : ℂ} (h : w ≠ 0) : invInfty w = ((w⁻¹ : ℂ) : OnePoint ℂ) :=
  Function.update_of_ne h _ _

theorem invInfty_zero : invInfty 0 = OnePoint.infty :=
  Function.update_self _ _ _

theorem continuous_invInfty : Continuous invInfty := by
  refine continuous_iff_continuousAt.2 fun w => ?_
  by_cases hw : w = 0
  · subst hw
    refine continuousAt_update_same.2 (OnePoint.tendsto_coe_infty.comp ?_)
    rw [coclosedCompact_eq_cocompact, ← Metric.cobounded_eq_cocompact]
    exact tendsto_inv₀_nhdsNE_zero
  · exact (OnePoint.continuous_coe.continuousAt.comp (continuousAt_inv₀ hw)).congr_of_eventuallyEq
      ((eventually_ne_nhds hw).mono fun _ h => invInfty_of_ne h)

/-- The point of the compactified plane with homogeneous coordinates `[a : b]`. -/
def ratio (p : ℂ × ℂ) : OnePoint ℂ :=
  if p.1 = 0 then OnePoint.infty else ((p.2 / p.1 : ℂ) : OnePoint ℂ)

theorem continuousAt_ratio {p : ℂ × ℂ} (hp : p.1 ≠ 0 ∨ p.2 ≠ 0) : ContinuousAt ratio p := by
  by_cases h1 : p.1 = 0
  · have h2 : p.2 ≠ 0 := hp.resolve_left (not_not.2 h1)
    refine (continuous_invInfty.continuousAt.comp
      (continuous_fst.continuousAt.div continuous_snd.continuousAt h2)).congr_of_eventuallyEq ?_
    filter_upwards [(continuous_snd.continuousAt (x := p)).eventually_ne h2] with q hq
    show ratio q = invInfty (q.1 / q.2)
    by_cases hq1 : q.1 = 0
    · rw [ratio, if_pos hq1, hq1, zero_div, invInfty_zero]
    · rw [ratio, if_neg hq1, invInfty_of_ne (div_ne_zero hq1 hq), inv_div]
  · refine (OnePoint.continuous_coe.continuousAt.comp
      (continuous_snd.continuousAt.div continuous_fst.continuousAt h1)).congr_of_eventuallyEq ?_
    filter_upwards [(continuous_fst.continuousAt (x := p)).eventually_ne h1] with q hq
    exact if_neg hq

/-- The projective line. -/
abbrev projectiveLine : Grassmannian.SmoothProjectiveVariety :=
  Grassmannian.WeightFiltrationSanity.projectiveSpace 1

/-- The homogeneous coordinates of a coframe. -/
def homCoord (φ : Fin 1 → Dual ℂ (Fin 2 → ℂ)) : ℂ × ℂ :=
  (φ 0 (Pi.single 0 1), φ 0 (Pi.single 1 1))

theorem apply_eq_homCoord (φ : Fin 1 → Dual ℂ (Fin 2 → ℂ)) (v : Fin 2 → ℂ) :
    φ 0 v = v 0 * (homCoord φ).1 + v 1 * (homCoord φ).2 := by
  conv_lhs => rw [show v = v 0 • Pi.single 0 1 + v 1 • Pi.single 1 1 by
    ext k; fin_cases k <;> simp]
  simp [homCoord]

variable {W : Grassmannian ℂ (Fin 2 → ℂ) 1} {φ φ' : Fin 1 → Dual ℂ (Fin 2 → ℂ)}

theorem homCoord_ne_zero (h : W.IsCoframe φ) : (homCoord φ).1 ≠ 0 ∨ (homCoord φ).2 ≠ 0 := by
  obtain ⟨v, hv⟩ := h.exists_dual
  by_contra! h0
  have h1 := hv 0 0
  rw [apply_eq_homCoord, h0.1, h0.2] at h1
  simp at h1

theorem ratio_homCoord_eq (h : W.IsCoframe φ) (h' : W.IsCoframe φ') :
    ratio (homCoord φ') = ratio (homCoord φ) := by
  obtain ⟨c, hc⟩ := h.pluckerCoord_proportional h'
  have hc' : homCoord φ' = c • homCoord φ := by
    have e : ∀ v, φ' 0 v = c * φ 0 v := fun v => by
      simpa [Grassmannian.pluckerCoord] using hc fun _ => v
    ext <;> simp [homCoord, e]
  have hc0 : c ≠ 0 := by
    rintro rfl
    exact (homCoord_ne_zero h').elim (fun h => h (by simp [hc'])) fun h => h (by simp [hc'])
  rw [hc', ratio, ratio]
  by_cases h1 : (homCoord φ).1 = 0
  · simp [h1]
  · simp [h1, hc0, mul_div_mul_left]

/-- The point of the compactified affine line given by a point of the projective line. -/
def toCompactification (z : projectiveLine.points) : OnePoint (analyticPoints line) :=
  lineHomeomorph.symm.onePointCongr (ratio (homCoord (Grassmannian.exists_isCoframe z.1.1).choose))

theorem toCompactification_eq (z : projectiveLine.points) {φ : Fin 1 → Dual ℂ (Fin 2 → ℂ)}
    (h : z.1.1.IsCoframe φ) :
    toCompactification z = lineHomeomorph.symm.onePointCongr (ratio (homCoord φ)) :=
  congrArg _ (ratio_homCoord_eq h (Grassmannian.exists_isCoframe z.1.1).choose_spec)

theorem continuous_toCompactification : Continuous toCompactification := by
  refine continuous_iff_continuousAt.2 fun z => ?_
  obtain ⟨N, σ, hN, hz, hσ, hcf⟩ := Grassmannian.exists_section_coframe z.1.1
  let A : projectiveLine.points → ℂ × ℂ := fun y => (σ y.1.1 0 0, σ y.1.1 0 1)
  have hy : Continuous fun y : projectiveLine.points => σ y.1.1 :=
    hσ.comp (continuous_fst.comp continuous_subtype_val)
  have hA : Continuous A :=
    Continuous.prodMk (Continuous.matrix_elem hy 0 0) (Continuous.matrix_elem hy 0 1)
  have key : ∀ W ∈ N, homCoord (Grassmannian.rowForms (Pi.basisFun ℂ (Fin 2)) (σ W)) =
      (σ W 0 0, σ W 0 1) := fun W _ => by
    simp [homCoord, Grassmannian.rowForms, Module.Basis.constr_apply_fintype,
      Pi.single_apply]
  have hne : (A z).1 ≠ 0 ∨ (A z).2 ≠ 0 := by
    have h := homCoord_ne_zero (hcf _ hz)
    rwa [key _ hz] at h
  refine ((lineHomeomorph.symm.onePointCongr.continuous.continuousAt).comp
    ((continuousAt_ratio hne).comp hA.continuousAt)).congr_of_eventuallyEq ?_
  filter_upwards [(hN.preimage (continuous_fst.comp continuous_subtype_val)).mem_nhds hz] with y hy
  exact (toCompactification_eq y (hcf _ hy)).trans (congrArg _ (congrArg ratio (key _ hy)))

theorem toCompactification_bijective : Function.Bijective toCompactification := by
  refine ⟨fun y z h => ?_, fun p => ?_⟩
  · obtain ⟨φ, hφ⟩ := Grassmannian.exists_isCoframe y.1.1
    obtain ⟨ψ, hψ⟩ := Grassmannian.exists_isCoframe z.1.1
    rw [toCompactification_eq y hφ, toCompactification_eq z hψ] at h
    have h' := lineHomeomorph.symm.onePointCongr.injective h
    have hcross : (homCoord φ).1 * (homCoord ψ).2 = (homCoord φ).2 * (homCoord ψ).1 := by
      by_cases h1 : (homCoord φ).1 = 0 <;> by_cases h2 : (homCoord ψ).1 = 0
      · simp [h1, h2]
      · simp [ratio, h1, h2] at h'
      · simp [ratio, h1, h2] at h'
      · simp [ratio, h1, h2] at h'
        field_simp at h'
        linear_combination -h'
    have hle : y.1.1 = z.1.1 := Grassmannian.ext <| SetLike.ext fun v => by
      rw [hφ.mem_iff, hψ.mem_iff, Fin.forall_fin_one, Fin.forall_fin_one, apply_eq_homCoord,
        apply_eq_homCoord]
      constructor <;> intro hv
      · rcases homCoord_ne_zero hφ with h1 | h1 <;> apply mul_left_cancel₀ h1
        · linear_combination (homCoord ψ).1 * hv + v 1 * hcross
        · linear_combination (homCoord ψ).2 * hv - v 0 * hcross
      · rcases homCoord_ne_zero hψ with h1 | h1 <;> apply mul_left_cancel₀ h1
        · linear_combination (homCoord φ).1 * hv - v 1 * hcross
        · linear_combination (homCoord φ).2 * hv + v 0 * hcross
    exact Subtype.ext (Prod.ext hle (Grassmannian.PairVarietySanity.eq_of_le fun x _ =>
      (Grassmannian.exists_isCoframe z.1.2).choose_spec.mem_iff.2 fun i => i.elim0))
  · obtain ⟨q, rfl⟩ := lineHomeomorph.symm.onePointCongr.surjective p
    obtain ⟨a, b, hab, hr⟩ : ∃ a b : ℂ, (a ≠ 0 ∨ b ≠ 0) ∧ ratio (a, b) = q := by
      induction q using OnePoint.rec with
      | infty => exact ⟨0, 1, Or.inr one_ne_zero, if_pos rfl⟩
      | coe t => exact ⟨1, t, Or.inl one_ne_zero, by simp [ratio]⟩
    obtain ⟨z₀⟩ := (Grassmannian.WeightFiltrationSanity.projectiveSpace_points.1 1)
    let A : Matrix (Fin 1) (Fin 2) ℂ := Matrix.of fun _ => ![a, b]
    have hrow : homCoord (Grassmannian.rowForms (Pi.basisFun ℂ (Fin 2)) A) = (a, b) := by
      simp [homCoord, A, Grassmannian.rowForms, Module.Basis.constr_apply_fintype, Pi.single_apply]
    obtain ⟨W, hW⟩ := Grassmannian.exists_isCoframe_rowForms (B := Pi.basisFun ℂ (Fin 2)) (A := A)
      (linearIndependent_unique_iff.2 fun h => by
        have h' : Grassmannian.rowForms (Pi.basisFun ℂ (Fin 2)) A 0 = 0 := h
        have h0 : homCoord (Grassmannian.rowForms (Pi.basisFun ℂ (Fin 2)) A) = 0 := by
          rw [homCoord, h']
          rfl
        rw [hrow, Prod.mk_eq_zero] at h0
        exact hab.elim (fun h => h h0.1) fun h => h h0.2)
    exact ⟨⟨(W, z₀.1.2), trivial⟩, by rw [toCompactification_eq _ hW, hrow, hr]⟩

/-- The Plücker coordinate at the `j`-th basis vector. -/
abbrev coordVar (j : Fin 2) :
    MvPolynomial ((Fin 1 → Fin 2 → ℂ) ⊕ (Fin 0 → Fin 2 → ℂ)) ℂ :=
  MvPolynomial.X (Sum.inl fun _ => Pi.single j 1)

theorem eval_coordVar (φ : Fin 1 → Dual ℂ (Fin 2 → ℂ)) (ψ : Fin 0 → Dual ℂ (Fin 2 → ℂ)) :
    MvPolynomial.eval (Grassmannian.pairCoord φ ψ) (coordVar 0) = (homCoord φ).1 ∧
      MvPolynomial.eval (Grassmannian.pairCoord φ ψ) (coordVar 1) = (homCoord φ).2 :=
  ⟨by simp [Grassmannian.pairCoord, Grassmannian.pluckerCoord, homCoord],
    by simp [Grassmannian.pairCoord, Grassmannian.pluckerCoord, homCoord]⟩

/-- The homogeneous form of degree `N` of a polynomial. -/
def homogenise (p : Polynomial ℂ) (N : ℕ) :
    MvPolynomial ((Fin 1 → Fin 2 → ℂ) ⊕ (Fin 0 → Fin 2 → ℂ)) ℂ :=
  ∑ j ∈ Finset.range (N + 1), MvPolynomial.C (p.coeff j) * coordVar 0 ^ (N - j) * coordVar 1 ^ j

theorem eval_homogenise {p : Polynomial ℂ} {N : ℕ} (hN : p.natDegree ≤ N)
    (φ : Fin 1 → Dual ℂ (Fin 2 → ℂ)) (ψ : Fin 0 → Dual ℂ (Fin 2 → ℂ))
    (h : (homCoord φ).1 ≠ 0) :
    MvPolynomial.eval (Grassmannian.pairCoord φ ψ) (homogenise p N) =
      (homCoord φ).1 ^ N * p.eval ((homCoord φ).2 / (homCoord φ).1) := by
  rw [Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le hN), homogenise, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j hj => ?_
  simp only [map_mul, map_pow, MvPolynomial.eval_C, eval_coordVar]
  rw [← Nat.sub_add_cancel (Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)), pow_add,
    Nat.add_sub_cancel, div_pow]
  field_simp

theorem toCompactification_eq_infty_iff (z : projectiveLine.points)
    {φ : Fin 1 → Dual ℂ (Fin 2 → ℂ)} (h : z.1.1.IsCoframe φ) :
    toCompactification z = OnePoint.infty ↔ (homCoord φ).1 = 0 := by
  rw [toCompactification_eq z h]
  by_cases h1 : (homCoord φ).1 = 0 <;> simp [ratio, h1]

theorem toCompactification_eq_coe (z : projectiveLine.points) {q : analyticPoints line}
    {φ : Fin 1 → Dual ℂ (Fin 2 → ℂ)} (h : z.1.1.IsCoframe φ) (hz : toCompactification z = q) :
    (homCoord φ).1 ≠ 0 ∧ coordinate q = (homCoord φ).2 / (homCoord φ).1 := by
  have h1 : (homCoord φ).1 ≠ 0 := fun h1 =>
    OnePoint.coe_ne_infty q (hz.symm.trans ((toCompactification_eq_infty_iff z h).2 h1))
  refine ⟨h1, ?_⟩
  rw [toCompactification_eq z h, ratio, if_neg h1] at hz
  simp only [Homeomorph.onePointCongr_apply, OnePoint.map_some, OnePoint.coe_eq_coe] at hz
  rw [← hz]
  exact lineHomeomorph.apply_symm_apply _

/-- A regular function on an open of the affine line is, near each of its points, a quotient of
two polynomials, in the multiplied form that holds at all points of the open. -/
theorem exists_quotient (V : (Spec (CommRingCat.of (Polynomial ℂ))).Opens)
    (s : Γ(Spec (CommRingCat.of (Polynomial ℂ)), V)) (q : analyticPoints line)
    (hq : ⊤ ≤ q.1 ⁻¹ᵁ V) :
    ∃ u v : Polynomial ℂ, v.eval (coordinate q) ≠ 0 ∧
      ∀ (q' : analyticPoints line) (h : ⊤ ≤ q'.1 ⁻¹ᵁ V),
        v.eval (coordinate q') * Scheme.ValuedPoints.eval (R := ℂ) s q' h =
          u.eval (coordinate q') := by
  let T : line.left.Opens := ⊤
  have hT : IsAffineOpen T := isAffineOpen_top (Spec (CommRingCat.of (Polynomial ℂ)))
  obtain ⟨g, hgV, hg⟩ := hT.exists_basicOpen_le (V := V)
    ⟨StatementNotions.SchemePoints.basePoint q,
      StatementNotions.SchemePoints.mem_pointsIn_iff.1 hq⟩ (by trivial)
  have := hT.isLocalization_basicOpen g
  obtain ⟨n, r, hr⟩ := IsLocalization.Away.surj g (line.left.presheaf.map (homOfLE hgV).op s)
  let e : Γ(line.left, T) → Polynomial ℂ :=
    fun f => (Scheme.ΓSpecIso (.of (Polynomial ℂ))).hom f
  have he : ∀ f (p : analyticPoints line) (h : p ∈ StatementNotions.SchemePoints.pointsIn T),
      StatementNotions.SchemePoints.evalHom p h f = (e f).eval (coordinate p) := by
    intro f p h
    rw [← StatementNotions.SchemePoints.eval_eq_evalHom,
      ← ComplexPointsSanity.ofCoordinate_coordinate p, ComplexPointsSanity.coordinate_ofCoordinate]
    exact (eval_affineLinePoint f _).trans (congrFun (Polynomial.coe_aeval_eq_eval _) _)
  refine ⟨e r * e g, e g ^ (n + 1), ?_, fun q' h => ?_⟩
  · rw [Polynomial.eval_pow]
    refine pow_ne_zero _ ?_
    rw [← he g q (fun _ _ => trivial)]
    exact (StatementNotions.SchemePoints.mem_pointsIn_basicOpen hT g q _).1
      (StatementNotions.SchemePoints.mem_pointsIn_iff.2 hg)
  · rw [Polynomial.eval_mul, Polynomial.eval_pow]
    by_cases h0 : (e g).eval (coordinate q') = 0
    · simp [h0]
    have hm : q' ∈ StatementNotions.SchemePoints.pointsIn (line.left.basicOpen g) :=
      (StatementNotions.SchemePoints.mem_pointsIn_basicOpen hT g q' fun _ _ => trivial).2
        (by rwa [he g q' (fun _ _ => trivial)])
    have h1 := congrArg (StatementNotions.SchemePoints.evalHom q' hm) hr
    have hres : ∀ f, StatementNotions.SchemePoints.evalHom q' hm
        (algebraMap Γ(line.left, T) Γ(line.left, line.left.basicOpen g) f) =
        (e f).eval (coordinate q') := fun f =>
      (StatementNotions.SchemePoints.evalHom_res (line.left.basicOpen_le g) q' hm f).trans (he f q' _)
    rw [map_mul, map_pow, hres, hres, StatementNotions.SchemePoints.evalHom_res,
      ← StatementNotions.SchemePoints.eval_eq_evalHom] at h1
    rw [← h1]
    ring

/-- The projective line is regular over the one-point compactification of the affine line. -/
theorem isRegularToOnePoint_toCompactification :
    IsRegularToOnePoint (affineLine (K := ℂ)) projectiveLine toCompactification := by
  refine ⟨⟨{coordVar 0}, fun W φ ψ hφ hψ => ?_⟩, fun y q hy V s hq => ?_⟩
  · simp only [Set.mem_singleton_iff, forall_eq]
    rw [(eval_coordVar φ ψ).1]
    constructor
    · rintro ⟨z, hz, rfl⟩
      exact (toCompactification_eq_infty_iff z hφ).1 hz
    · exact fun h => ⟨⟨W, trivial⟩, (toCompactification_eq_infty_iff ⟨W, trivial⟩ hφ).2 h, rfl⟩
  · obtain ⟨u, v, hv, huv⟩ := exists_quotient V s q hq
    refine ⟨homogenise u (max u.natDegree v.natDegree), homogenise v (max u.natDegree v.natDegree),
      fun φ ψ hφ _ => ?_, fun z q' hz h φ ψ hφ _ => ?_⟩
    · obtain ⟨h1, h2⟩ := toCompactification_eq_coe y hφ hy
      rw [eval_homogenise (le_max_right _ _) φ ψ h1, ← h2]
      exact mul_ne_zero (pow_ne_zero _ h1) hv
    · obtain ⟨h1, h2⟩ := toCompactification_eq_coe z hφ hz
      rw [eval_homogenise (le_max_right _ _) φ ψ h1, eval_homogenise (le_max_left _ _) φ ψ h1,
        ← h2, mul_assoc, huv q' h]

/-- The projective line as a truncation with one level over a point. -/
def lineTruncation : Grassmannian.SmoothTruncation pointPair 1 where
  obj _ := projectiveLine
  face _ _ _ := id
  isRegular_face _ _ _ := Grassmannian.PairVarietySanity.isRegularPairMap_id _
  continuous_face _ _ _ := continuous_id
  face_face _ _ _ _ _ _ := rfl
  toBase _ _ :=
    ⟨(Grassmannian.PairVarietySanity.fullPoint 0, Grassmannian.PairVarietySanity.fullPoint 0),
      trivial⟩
  isRegular_toBase _ := Grassmannian.PairVarietySanity.isRegularPairMap_const _ _ _
  continuous_toBase _ := continuous_const
  toBase_face _ _ _ _ := rfl

/-- The map of its realisation to the compactified affine line. -/
def lineAugmentation : C(lineTruncation.Realisation, OnePoint (analyticPoints line)) where
  toFun := Quot.lift (fun u => toCompactification u.2.1) fun u v h => by
    obtain ⟨p, hp, -⟩ := h
    exact absurd hp (by omega)
  continuous_toFun := continuous_quot_lift _
    (continuous_sigma fun _ => continuous_toCompactification.comp continuous_fst)

/-- The compactified affine line without its origin is contractible. -/
theorem subsingleton_compl_origin (n : ℕ) (hn : n ≠ 0) :
    Subsingleton (singularCohomologyB ℚ ↥({((0 : ℂ) : OnePoint ℂ)}ᶜ : Set (OnePoint ℂ)) ℚ n) := by
  let S : Set (OnePoint ℂ) := {((0 : ℂ) : OnePoint ℂ)}ᶜ
  let back : OnePoint ℂ → ℂ := fun p => p.elim 0 fun z => z⁻¹
  have hback : ∀ p ∈ S, ContinuousAt back p := by
    intro p hp
    induction p using OnePoint.rec with
    | infty =>
      rw [OnePoint.continuousAt_infty', coclosedCompact_eq_cocompact,
        ← Metric.cobounded_eq_cocompact]
      exact tendsto_inv₀_cobounded
    | coe z =>
      rw [OnePoint.continuousAt_coe]
      exact continuousAt_inv₀ fun h => hp (by subst h; rfl)
  have hmem : ∀ w, invInfty w ∈ S := fun w h => by
    by_cases hw : w = 0
    · subst hw
      rw [invInfty_zero] at h
      exact OnePoint.infty_ne_coe _ h
    · rw [invInfty_of_ne hw] at h
      exact inv_ne_zero hw (OnePoint.coe_injective h)
  let e : ℂ ≃ₜ S :=
    { toFun := fun w => ⟨invInfty w, hmem w⟩
      invFun := fun p => back p
      left_inv := fun w => by
        by_cases hw : w = 0
        · subst hw
          show back (invInfty 0) = 0
          rw [invInfty_zero]
          rfl
        · show back (invInfty w) = w
          rw [invInfty_of_ne hw]
          exact inv_inv w
      right_inv := fun ⟨p, hp⟩ => by
        refine Subtype.ext ?_
        show invInfty (back p) = p
        induction p using OnePoint.rec with
        | infty => exact invInfty_zero
        | coe z =>
          have hz : z ≠ 0 := fun h => hp (by subst h; rfl)
          exact (invInfty_of_ne (inv_ne_zero hz)).trans (by rw [inv_inv])
      continuous_toFun := continuous_invInfty.subtype_mk _
      continuous_invFun := continuous_iff_continuousAt.2 fun p =>
        (hback p p.2).comp continuous_subtype_val.continuousAt }
  have : ContractibleSpace S := e.symm.contractibleSpace
  exact subsingleton_singularCohomology_of_contractibleSpace ℚ S ℚ hn

/-- The affine line has a class in `H_c^2` of weight two and no less. -/
theorem affineLine_weight_two :
    compactSupportWeightFiltration
        (Spec.map (CommRingCat.ofHom (algebraMap ℂ (Polynomial ℂ)))) 2 1 ≠ ⊤ ∧
      compactSupportWeightFiltration
        (Spec.map (CommRingCat.ofHom (algebraMap ℂ (Polynomial ℂ)))) 2 2 = ⊤ := by
  refine ⟨fun htop => ?_, weight_le_degree _ le_rfl⟩
  have := (Grassmannian.isZariskiClosedPair_univ 2 1 0).compactSpace
  let E : projectiveLine.points ≃ₜ OnePoint (analyticPoints line) :=
    continuous_toCompactification.homeoOfEquivCompactToT2
      (f := Equiv.ofBijective _ toCompactification_bijective)
  have := Grassmannian.nontrivial_singularCohomology_two_projectiveLine
  obtain ⟨a, ha⟩ := exists_ne (0 : singularCohomologyB ℚ projectiveLine.points ℚ 2)
  let d := singularCohomologyB.map ℚ ℚ 2 (⟨E.symm, E.symm.continuous⟩ : C(_, _)) a
  let K : TopologicalSpace.Compacts (analyticPoints line) :=
    ⟨{ofCoordinate 0}, isCompact_singleton⟩
  have hK : singularCohomologyB.map ℚ ℚ 2
      ((ContinuousMap.id _).restrict (OnePoint.some '' (K : Set (analyticPoints line)))ᶜ) d =
        0 := by
    let S : Set (OnePoint ℂ) := {((0 : ℂ) : OnePoint ℂ)}ᶜ
    let L := lineHomeomorph.symm.onePointCongr
    let there : C(↥(OnePoint.some '' (K : Set (analyticPoints line)))ᶜ, S) :=
      ⟨fun p => ⟨L.symm p.1, fun h => p.2 ⟨ofCoordinate 0, rfl, by
        have h' := congrArg L (show L.symm p.1 = ((0 : ℂ) : OnePoint ℂ) from h)
        rw [L.apply_symm_apply] at h'
        exact h'.symm.trans (by simp)⟩⟩,
        (L.symm.continuous.comp continuous_subtype_val).subtype_mk _⟩
    let back : C(S, OnePoint (analyticPoints line)) :=
      ⟨fun p => L p.1, L.continuous.comp continuous_subtype_val⟩
    have hcomp : (ContinuousMap.id _).restrict
        (OnePoint.some '' (K : Set (analyticPoints line)))ᶜ = back.comp there :=
      ContinuousMap.ext fun p => (L.apply_symm_apply p.1).symm
    have := subsingleton_compl_origin 2 two_ne_zero
    rw [hcomp, singularCohomologyB.map_comp, LinearMap.comp_apply,
      Subsingleton.elim (singularCohomologyB.map ℚ ℚ 2 back d) 0, map_zero]
  obtain ⟨c, hc⟩ := exists_compactSupportToOnePoint_eq 2 K d hK
  have hc1 := (mem_compactSupportWeightFiltration_iff (affineLine (K := ℂ))).1
    (htop ▸ Submodule.mem_top : c ∈ compactSupportWeightFiltration (affineLine (K := ℂ)) 2 1)
    1 le_rfl lineTruncation lineAugmentation
    fun _ => ⟨_, isRegularToOnePoint_toCompactification, fun _ _ => rfl⟩
  let lev : C(projectiveLine.points, lineTruncation.Realisation) :=
    ⟨fun x => Quot.mk _ ⟨0, x, stdSimplex.vertex 0⟩,
      continuous_quot_mk.comp (continuous_sigmaMk.comp (continuous_id.prodMk continuous_const))⟩
  have h' := congrArg (singularCohomologyB.map ℚ ℚ 2 lev) hc1
  rw [hc, map_zero, ← LinearMap.comp_apply, ← singularCohomologyB.map_comp] at h'
  simp only [d] at h'
  rw [← LinearMap.comp_apply, ← singularCohomologyB.map_comp] at h'
  have hid : (⟨E.symm, E.symm.continuous⟩ : C(OnePoint (analyticPoints line),
      projectiveLine.points)).comp (lineAugmentation.comp lev) = ContinuousMap.id _ :=
    ContinuousMap.ext fun x => E.symm_apply_apply x
  rw [hid, singularCohomologyB.map_id, LinearMap.id_apply] at h'
  exact ha h'

/-- Complex conjugation of the projective line, read in the compactified affine line. -/
def conjToCompactification (z : projectiveLine.points) : OnePoint (analyticPoints line) :=
  lineHomeomorph.symm.onePointCongr (Complex.conjCLE.toHomeomorph.onePointCongr
    (lineHomeomorph.onePointCongr (toCompactification z)))

/-- Complex conjugation is continuous. -/
theorem continuous_conjToCompactification : Continuous conjToCompactification :=
  lineHomeomorph.symm.onePointCongr.continuous.comp
    (Complex.conjCLE.toHomeomorph.onePointCongr.continuous.comp
      (lineHomeomorph.onePointCongr.continuous.comp continuous_toCompactification))

/-- The point of the projective line with coordinate `t`. -/
def finitePoint (t : ℂ) : projectiveLine.points :=
  ⟨(Grassmannian.PairVarietySanity.linePoint t, Grassmannian.PairVarietySanity.topPoint), trivial⟩

/-- A map along which a regular function pulls back to the complex conjugate of the coordinate is
not regular: polynomials that agree with it on the real line do not on the imaginary line. -/
theorem not_isRegularToOnePoint_of_conj {X : Scheme.{0}} {π : X ⟶ Spec (.of ℂ)}
    {ε : projectiveLine.points → OnePoint (analyticPoints (Over.mk π))}
    {p : ℂ → analyticPoints (Over.mk π)} (hε : ∀ t, ε (finitePoint t) = p t) {V : X.Opens}
    (s : Γ(X, V)) (hV : ∀ t, p t ∈ StatementNotions.SchemePoints.pointsIn (X := Over.mk π) V)
    (hs : ∀ t, Scheme.ValuedPoints.eval s (p t) (hV t) = starRingEnd ℂ t) :
    ¬ IsRegularToOnePoint π projectiveLine ε := by
  rintro ⟨-, h⟩
  obtain ⟨P, Q, hQ, hPQ⟩ := h (finitePoint 0) _ (hε 0) V s (hV 0)
  obtain ⟨u, hu⟩ := Grassmannian.PairVarietySanity.eval_line P
  obtain ⟨v, hv⟩ := Grassmannian.PairVarietySanity.eval_line Q
  have key : ∀ t, v.eval t * starRingEnd ℂ t = u.eval t := fun t => by
    have e := hPQ (finitePoint t) _ (hε t) (hV t) _ _
      (Grassmannian.PairVarietySanity.isCoframe_linePoint t)
      (Grassmannian.PairVarietySanity.isCoframe_topPoint fun i => Fin.elim0 i)
    rwa [hu, hv, hs] at e
  have hreal : u = Polynomial.X * v :=
    Polynomial.eq_of_infinite_eval_eq _ _ <| Set.infinite_of_injective_forall_mem
      (f := fun r : ℝ => (r : ℂ)) Complex.ofReal_injective fun r => by
        show u.eval (r : ℂ) = _
        rw [← key, Complex.conj_ofReal, Polynomial.eval_mul, Polynomial.eval_X, mul_comm]
  have himag : v = 0 := by
    refine Polynomial.eq_zero_of_infinite_isRoot _ <| Set.infinite_of_injective_forall_mem
      (f := fun n : ℕ => ((n + 1 : ℕ) : ℂ) * Complex.I)
      (fun a b hab => by simpa using mul_right_cancel₀ Complex.I_ne_zero hab) fun n => ?_
    have e := key (((n + 1 : ℕ) : ℂ) * Complex.I)
    rw [hreal, Polynomial.eval_mul, Polynomial.eval_X, map_mul, Complex.conj_I,
      map_natCast] at e
    have e' : v.eval (((n + 1 : ℕ) : ℂ) * Complex.I) * (2 * ((n + 1 : ℕ) : ℂ) * Complex.I) = 0 := by
      linear_combination -e
    rcases mul_eq_zero.1 e' with h0 | h0
    · exact h0
    · exact absurd h0 (mul_ne_zero (mul_ne_zero two_ne_zero (Nat.cast_ne_zero.2 n.succ_ne_zero))
        Complex.I_ne_zero)
  exact hQ _ _ (Grassmannian.PairVarietySanity.isCoframe_linePoint 0)
    (Grassmannian.PairVarietySanity.isCoframe_topPoint fun i => Fin.elim0 i)
    (by rw [hv, himag, Polynomial.eval_zero])

/-- Complex conjugation takes the point with coordinate `t` to that with the conjugate one. -/
theorem conjToCompactification_finitePoint (t : ℂ) :
    conjToCompactification (finitePoint t) = ofCoordinate (starRingEnd ℂ t) := by
  rw [conjToCompactification, toCompactification_eq (finitePoint t)
    (Grassmannian.PairVarietySanity.isCoframe_linePoint t)]
  simp [ratio, homCoord, Grassmannian.PairVarietySanity.lineForm]
  rfl

/-- Complex conjugation is not regular. -/
theorem not_isRegularToOnePoint_conj :
    ¬ IsRegularToOnePoint (affineLine (K := ℂ)) projectiveLine conjToCompactification :=
  not_isRegularToOnePoint_of_conj conjToCompactification_finitePoint
    (V := ⊤) Analytification.Sanity.affineLineCoord (fun _ _ _ => trivial)
    fun _ => ComplexPointsSanity.coordinate_ofCoordinate _

/-- A continuous map of a smooth projective variety to the projective line need not be regular,
though the global functions of the projective line, being constant, pull back to constants: complex
conjugation of the line is an example. -/
theorem exists_continuous_not_regular_projectiveLine :
    ∃ (S : Grassmannian.SmoothProjectiveVariety)
      (ε : C(S.points, analyticPoints (Over.mk (AlgebraicGeometry.projectiveLine ℂ).hom))),
      ¬ IsRegularToOnePoint (AlgebraicGeometry.projectiveLine ℂ).hom S fun z => (ε z : OnePoint _) := by
  refine ⟨projectiveLine, ⟨fun z => StatementNotions.lineSphere
    (lineHomeomorph.onePointCongr (conjToCompactification z)), StatementNotions.lineSphere.continuous.comp
      (lineHomeomorph.onePointCongr.continuous.comp continuous_conjToCompactification)⟩, ?_⟩
  refine not_isRegularToOnePoint_of_conj
    (p := fun t => ((StatementNotions.lineHomeomorph 0).symm (starRingEnd ℂ t)).1)
    (V := StatementNotions.lineChart 0) (fun t => ?_) (StatementNotions.lineRatio 0)
    (fun t => ((StatementNotions.lineHomeomorph 0).symm _).2) fun t => ?_
  · refine congrArg OnePoint.some (?_ : StatementNotions.lineSphere
      (lineHomeomorph.onePointCongr (conjToCompactification (finitePoint t))) = _)
    rw [conjToCompactification_finitePoint, Homeomorph.onePointCongr_apply, OnePoint.map_some]
    exact congrArg (fun c : ℂ => StatementNotions.lineSphere c) (lineHomeomorph.apply_symm_apply _)
  · rw [StatementNotions.SchemePoints.eval_eq_evalHom]
    exact (StatementNotions.evalOrZero_of_mem _ _).symm.trans
      (StatementNotions.lineCoord_lineHomeomorph_symm 0 _)

/-- A continuous map of the projective line to the compactified affine line that sends a closed
subvariety to infinity need not be regular. -/
theorem exists_continuous_not_regular :
    ∃ (S : Grassmannian.SmoothProjectiveVariety)
      (ε : S.points → OnePoint (analyticPoints
        (Over.mk (Spec.map (CommRingCat.ofHom (algebraMap ℂ (Polynomial ℂ))))))),
      Continuous ε ∧
        Grassmannian.IsZariskiClosedPair (Subtype.val '' (ε ⁻¹' {OnePoint.infty})) ∧
        ¬ IsRegularToOnePoint (Spec.map (CommRingCat.ofHom (algebraMap ℂ (Polynomial ℂ)))) S ε := by
  refine ⟨projectiveLine, _, continuous_conjToCompactification, ?_, not_isRegularToOnePoint_conj⟩
  have h : conjToCompactification ⁻¹' {OnePoint.infty} =
      toCompactification ⁻¹' {OnePoint.infty} := by
    ext z
    simp only [Set.mem_preimage, Set.mem_singleton_iff, conjToCompactification]
    cases toCompactification z <;> simp
  rw [h]
  exact isRegularToOnePoint_toCompactification.1

/-- The constant map to the point at infinity is regular, whatever the variety. -/
theorem isRegularToOnePoint_infty {X : Scheme.{0}} (π : X ⟶ Spec (.of ℂ))
    (S : Grassmannian.SmoothProjectiveVariety) :
    IsRegularToOnePoint π S fun _ => OnePoint.infty := by
  refine ⟨?_, fun y q hy => absurd hy (OnePoint.infty_ne_coe q)⟩
  convert S.isZariskiClosed using 1
  exact (congrArg _ (preimage_const_of_mem rfl)).trans (Subtype.coe_image_univ _)

/-- The loop through infinity of the punctured line gives a class of `H_c^1` of weight zero. -/
theorem exists_weight_below_degree :
    ∃ (X : Scheme.{0}) (π : X ⟶ Spec (.of ℂ)) (_ : IsSeparated π) (_ : LocallyOfFiniteType π)
      (_ : QuasiCompact π) (c : compactSupportCohomology ℚ (analyticPoints (Over.mk π)) ℚ 1),
      c ≠ 0 ∧ c ∈ compactSupportWeightFiltration π 1 0 := by
  obtain ⟨c, -, hc, hW⟩ := PuncturedLine.exists_ne_zero_mem_weight_zero
  exact ⟨_, PuncturedLine.structureMap, inferInstance, inferInstance, inferInstance, c, hc, hW⟩

/-- A point has a non-zero class of degree zero, and its weight is zero. -/
theorem exists_weight_zero_point :
    ∃ c : compactSupportCohomology ℚ
        (analyticPoints (Over.mk (CompactSupportPoint.structureMap))) ℚ 0,
      c ≠ 0 ∧ c ∈ compactSupportWeightFiltration CompactSupportPoint.structureMap 0 0 :=
  CompactSupportPoint.exists_ne_zero_mem_weight_zero

/-- The punctured line, the complex numbers but zero, has a class in `H_c^1` that is not zero and
has weight zero. -/
theorem puncturedLine_weight_zero :
    ∃ c, c ≠ 0 ∧ c ∈ compactSupportWeightFiltration PuncturedLine.structureMap 1 0 := by
  obtain ⟨c, -, hc, hW⟩ := PuncturedLine.exists_ne_zero_mem_weight_zero
  exact ⟨c, hc, hW⟩

/-- Weights are functorial: along a map of one-point compactifications that carries regular maps
to regular maps, a class of weight at most `k` pulls back to one of weight at most `k`. -/
theorem weight_functorial {X Y : Scheme.{0}} (π : X ⟶ Spec (.of ℂ)) (π' : Y ⟶ Spec (.of ℂ))
    [IsSeparated π] [LocallyOfFiniteType π] [QuasiCompact π] [IsSeparated π']
    [LocallyOfFiniteType π'] [QuasiCompact π'] [T2Space (analyticPoints (Over.mk π))]
    [T2Space (analyticPoints (Over.mk π'))]
    (f : C(OnePoint (analyticPoints (Over.mk π')), OnePoint (analyticPoints (Over.mk π))))
    (hf : ∀ (S : Grassmannian.SmoothProjectiveVariety) (ε : S.points → _),
      IsRegularToOnePoint π' S ε → IsRegularToOnePoint π S (f ∘ ε))
    {i k : ℕ} {c : compactSupportCohomology ℚ (analyticPoints (Over.mk π)) ℚ i}
    {c' : compactSupportCohomology ℚ (analyticPoints (Over.mk π')) ℚ i}
    (hc : c ∈ compactSupportWeightFiltration π i k)
    (h : compactSupportToOnePoint _ i c' =
      singularCohomologyB.map ℚ ℚ i f (compactSupportToOnePoint _ i c)) :
    c' ∈ compactSupportWeightFiltration π' i k := by
  refine (mem_compactSupportWeightFiltration_iff π').2 fun r hr D g hg => ?_
  rw [h, ← LinearMap.comp_apply, ← singularCohomologyB.map_comp]
  exact (mem_compactSupportWeightFiltration_iff π).1 hc r hr D (f.comp g) fun p =>
    let ⟨ε, hε, hgε⟩ := hg p
    ⟨f ∘ ε, hf _ ε hε, fun x t => congrArg f (hgε x t)⟩

/-- Along a map of a closed subset `Z` of a product of two Grassmannians to the one-point
compactification that carries smooth projective varieties regularly, a class of weight at most
`k` pulls back to one that has weight at most `k` in the weight filtration of `Z`. -/
theorem weight_le_of_closed_subset {X : Scheme.{0}} (π : X ⟶ Spec (.of ℂ)) [IsSeparated π]
    [LocallyOfFiniteType π] [QuasiCompact π] [T2Space (analyticPoints (Over.mk π))] {n a b : ℕ}
    (Z : Set (Grassmannian ℂ (Fin n → ℂ) a × Grassmannian ℂ (Fin n → ℂ) b))
    (hZ : Grassmannian.IsZariskiClosedPair Z) (g : C(Z, OnePoint (analyticPoints (Over.mk π))))
    (hg : ∀ (S : Grassmannian.SmoothProjectiveVariety) (f : S.points → Z),
      Grassmannian.IsRegularPairMap S.points Z f → Continuous f →
        IsRegularToOnePoint π S (g ∘ f))
    {i k : ℕ} {c : compactSupportCohomology ℚ (analyticPoints (Over.mk π)) ℚ i}
    (hc : c ∈ compactSupportWeightFiltration π i k) :
    singularCohomologyB.map ℚ ℚ i g (compactSupportToOnePoint _ i c) ∈
      Module.Grassmannian.weightFiltration Z hZ i k := by
  rw [FurtherNotions.weightFiltration_ofPair]
  exact map_compactSupportWeightFiltration_le π Z hZ g hg i k (Submodule.mem_map_of_mem hc)

/-- A smooth projective variety is pure: a class of `H_c^i` that has a weight below `i` vanishes.
That the complex points of `X` are those of `S` is expressed by a homeomorphism under which the
regular maps to the two correspond. -/
theorem weight_smooth_projective {X : Scheme.{0}} (π : X ⟶ Spec (.of ℂ)) [IsSeparated π]
    [LocallyOfFiniteType π] [QuasiCompact π] (S : Grassmannian.SmoothProjectiveVariety)
    (e : analyticPoints (Over.mk π) ≃ₜ S.points)
    (he : ∀ (T : Grassmannian.SmoothProjectiveVariety) (f : T.points → analyticPoints (Over.mk π)),
      Continuous f → (IsRegularToOnePoint π T (fun x => (f x : OnePoint _)) ↔
        Grassmannian.IsRegularPairMap T.points S.points fun x => e (f x)))
    {i k : ℕ} (h : k < i) : compactSupportWeightFiltration π i k = ⊥ := by
  have := S.isZariskiClosed.compactSpace
  have : CompactSpace (analyticPoints (Over.mk π)) := e.symm.compactSpace
  have : IsSeparated (Over.mk π).hom := ‹IsSeparated π›
  have := StatementNotions.SchemePoints.t2Space_analyticPoints (X := Over.mk π)
  rw [compactSupportWeightFiltration_eq_comap π e S.isZariskiClosed he,
    Grassmannian.weightFiltration, ← FurtherNotions.weightFiltration_ofPair,
    FurtherNotions.DeligneWeightSanity.weightFiltration_smooth S h, Submodule.comap_bot,
    LinearMap.ker_eq_bot]
  exact (bijective_map_compactSupportToOnePoint e i).1

end

end FurtherTheory.CompactSupportWeightsSanity
