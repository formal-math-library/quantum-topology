/-
Tests for the Floer complex of a link with an arc and for the reduced and the unreduced singular
instanton homology of a link in the 3-sphere.
-/
import Canon.InstantonFloer.Frame.Sanity
import Canon.InstantonFloer.Homology.Sanity
import Canon.InstantonFloer.Natural
import Canon.InstantonFloer.Natural.TamePerturbation.Sanity
import Canon.InstantonFloer.TangentField.Sanity
import Canon.Lemmas.Alexander.LinkAbelianization
import Canon.Lemmas.GaugeAnalysis.HopfFlat.Generator
import Canon.Lemmas.GaugeAnalysis.InstantonChain.ChainClasses
import Canon.Lemmas.GaugeAnalysis.InstantonChain.TrajectoryEnds
import Canon.Lemmas.GaugeAnalysis.NaturalExamples
import Canon.Lemmas.GaugeAnalysis.NaturalExamples.UnreducedValue
import Canon.Lemmas.InstantonFloer.ComplexStructure
import Canon.Lemmas.InstantonFloer.EmptyComplement
import Canon.Lemmas.InstantonFloer.Framing
import Canon.Lemmas.InstantonFloer.GaugeRealPart
import Canon.Lemmas.InstantonFloer.GreatDisk
import Canon.Lemmas.InstantonFloer.SobolevSections.EmptyPart
import Canon.Lemmas.InstantonFloer.SobolevSections.Examples
import Canon.Lemmas.InstantonFloer.SobolevSections.Unperturbed
import Canon.Lemmas.InstantonFloer.SplitLink.Field
import Canon.Lemmas.FurtherNotions.HopfInstanton.HopfData
import Canon.Lemmas.FurtherProofs.SingularDetection.Unknot
import Canon.Lemmas.FurtherProofs.SingularForms.ExistsData
import Canon.Lemmas.FurtherProofs.SingularSigns.Slices
import Mathlib.Analysis.Matrix.PosDef

/-!
# Tests for the Floer complex and the reduced and unreduced singular instanton homology

* The vector field divided by its length: it has length one wherever the field is not zero and
  the metric is positive; for the cone metric of the Hopf link the left-invariant field `e₁` has
  length one already, for the round metric twice that field gives `e₁` back, and for four times
  the round metric it gives `e₁ / 2`.  The almost complex structure of the field divided by its
  length has square `-1`, for any metric and for the metric and the field of a link.
* The weighted Sobolev spaces: a section that is constant for `t ≤ 0` and zero afterwards lies in
  the spaces of all positive weights, and one that is constant for `t ≥ 0` lies in none; the
  operators on these spaces have on smooth sections with compact support the values of the
  differential operators.
* The complex: an oriented critical point is a critical point, and satisfies `F_β + ν = 0` for
  every 2-form `ν` that represents the derivative of the perturbation; the operator of a
  connection is its linearised operator for `t ≥ 0`; a framing has relative sign `1` to itself
  and `-1` to the framing with one equation reversed, so that reversing the orientation of a
  critical point changes the sign of its chain, and a trajectory changes its sign with the
  framing of its starting point; two pairs of framings for one critical point differ by the
  product of their relative signs in the chain group; gauge equivalent oriented critical points
  are equal there.
* Trajectories: the translates of a path have one orbit, a path and its reverse need not, the
  flat connections `0` and `θ` of the sphere are in one orbit, and the standard instanton, which
  is not flat in the middle, is not in that orbit; an orbit that carries an oriented critical
  point `p` to one chain has this chain as image of `p` and the opposite chain as image of `-p`,
  and an orbit that carries it to two chains has the image zero; the differential is the sum over
  the orbits, so that two orbits to one chain count twice and two orbits to opposite chains
  cancel; it is zero when no operator of a trajectory has index one.
* The complex of a link with an arc, for all auxiliary data: it is formed with a tame perturbation,
  which exists for every orbifold metric and every model; the chain group is the free abelian group
  on the gauge classes of critical points; a trajectory of index one has exactly one sign, only
  finitely many orbits count, the square of the differential is zero, and the homology does not
  depend on the data and the vector field.  When one trajectory of index one and sign `σ` leaves
  `p` for `q` and no other, the differential of `p` is `σ q`.
* The homology of an endomorphism: for the integers with `x ↦ 2 x` it is zero, since there are
  no cycles, and for pairs of integers with `(x, y) ↦ (y, 0)` it is zero, since every cycle is a
  boundary; with `(x, y) ↦ (2 y, 0)` it is a group of two elements; with the differential zero
  it is the group of chains.
* The complex over the empty set, where every connection is a critical point, any two are gauge
  equivalent and a framing is an invertible matrix: an oriented critical point has two orientations
  with opposite chains, and its chain group and its homology are infinite cyclic, so the relations
  neither kill an oriented critical point nor give it torsion, and no orbit carries a chain.
* The reduced and the unreduced group: they are the cycles of the differential of the complex of
  `K♮` and of `K♯` modulo boundaries, formed with a model connection with the holonomies of the
  singular bundle data; gauge equivalent cycles have the same class, and reversing the
  orientation of a critical point changes the sign of the class; a multiple of a cycle that is a
  boundary has class zero; both are zero without critical points and are the chain group when
  the differential is zero; neither changes when the vector field is multiplied by a positive
  constant; the unreduced group of `K` is the reduced group of `K ⊔ U` for the meridian disk of
  `U` in the ball.
* Invariance: the reduced group does not depend on the disk, the data, the field and the basepoint
  on a component, and is the same for isotopic links.
* The unknot: its reduced group is `ℤ` for all disks, data and fields.  For the hemisphere disk of
  the unknot of the 3-sphere the link `K♮` is the Hopf link of two great circles and `ω` a quarter
  circle between them; it has auxiliary data and a tangent field, no connection of the configuration
  space is reducible, and the trivial bundle gives no data.
* The empty link: its unreduced group is `ℤ` for all balls, data and fields, and the unreduced group
  of a link does not depend on them.
* The gradient of the perturbation is unique, so nothing is chosen in the complex.
* The construction: the singular set of `K♮` is `K` with the meridian and the radius, which
  meets `K` in the basepoint; that of `K♯` is `K` with a connected piece in a ball away from `K`,
  which for the empty link can be two circles of linking number one.
* The chain group: each oriented critical point has infinite order, and with one gauge class the
  group is `ℤ`, generated by either orientation; with zero differential the reduced and the
  unreduced group are free on the gauge classes; the coefficient of `∂ p` at `q` is the sign of a
  single trajectory.  For given borders at the ends transport has one sign.
* Complexes with one or two classes of critical points: with one class and no trajectory of index
  one the homology, reduced or unreduced, is infinite cyclic on the class of an orientation; with
  two classes joined by one trajectory it is zero, and by two of one sign it has torsion.
* A computed complex: for two unlinked circles with an arc between them there are auxiliary data
  and a tangent field; the chain group, the differential and the homology are zero.
-/

namespace SingularInstanton

namespace NaturalSanity

open scoped Manifold Quaternion ContDiff
open Metric

/-! ### The vector field divided by its length -/

section UnitField

variable (G : Gram) (v : Fin 3 → ℍ[ℝ] → ℝ)

/-- Where the vector field has positive length for the metric, the field divided by its length
has length one. -/
theorem unitField_length (x : ℍ[ℝ]) (h : 0 < ∑ b, ∑ c, G x b c * v b x * v c x) :
    ∑ b, ∑ c, G x b c * unitField G v b x * unitField G v c x = 1 := by
  have hs : Real.sqrt (∑ b, ∑ c, G x b c * v b x * v c x) ≠ 0 := (Real.sqrt_pos.2 h).ne'
  have h2 := Real.mul_self_sqrt h.le
  have e : ∀ b c, G x b c * unitField G v b x * unitField G v c x =
      G x b c * v b x * v c x / (Real.sqrt (∑ b, ∑ c, G x b c * v b x * v c x) *
        Real.sqrt (∑ b, ∑ c, G x b c * v b x * v c x)) := by
    intro b c
    show G x b c * (v b x / _) * (v c x / _) = _
    field_simp
  simp only [e, ← Finset.sum_div]
  rw [h2]
  exact div_self h.ne'

/-- A vector field of length one is its own quotient by its length. -/
theorem unitField_of_length_one (x : ℍ[ℝ]) (h : ∑ b, ∑ c, G x b c * v b x * v c x = 1)
    (a : Fin 3) : unitField G v a x = v a x := by
  unfold unitField
  rw [h, Real.sqrt_one, div_one]

/-- A positive multiple of a vector field has the same quotient by its length. -/
theorem unitField_smul (r : ℝ) (hr : 0 < r) (a : Fin 3) (x : ℍ[ℝ]) :
    unitField G (fun b y => r * v b y) a x = unitField G v a x := by
  unfold unitField
  have e : ∑ b, ∑ c, G x b c * (r * v b x) * (r * v c x) =
      r ^ 2 * ∑ b, ∑ c, G x b c * v b x * v c x := by
    simp only [Finset.mul_sum]
    exact Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun c _ => by ring
  rw [e, Real.sqrt_mul (sq_nonneg r), Real.sqrt_sq hr.le, mul_div_mul_left _ _ hr.ne']

/-- The quotient of the opposite field is the opposite of the quotient. -/
theorem unitField_neg (a : Fin 3) (x : ℍ[ℝ]) :
    unitField G (fun b y => -v b y) a x = -unitField G v a x := by
  unfold unitField
  have e : ∑ b, ∑ c, G x b c * -v b x * -v c x = ∑ b, ∑ c, G x b c * v b x * v c x :=
    Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun c _ => by ring
  rw [e, neg_div]

/-- The zero field stays zero. -/
theorem unitField_zero (a : Fin 3) (x : ℍ[ℝ]) : unitField G 0 a x = 0 := by
  simp [unitField]

/-- For the round metric, twice the left-invariant field `e₁` has the quotient `e₁`. -/
theorem unitField_round_two (a : Fin 3) (x : ℍ[ℝ]) :
    unitField 1 (fun b y => 2 * frameField 0 b y) a x =
      frameField 0 a x := by
  rw [unitField_smul 1 _ 2 two_pos]
  refine unitField_of_length_one 1 _ x ?_ a
  simp [frameField, Matrix.one_apply]

/-- For four times the round metric the left-invariant field `e₁` has length two, and its
quotient by its length is `e₁ / 2`: the length is that of the metric. -/
theorem unitField_four (a : Fin 3) (x : ℍ[ℝ]) :
    unitField (fun _ => (4 : ℝ) • (1 : Matrix (Fin 3) (Fin 3) ℝ)) (frameField 0) a x =
      frameField 0 a x / 2 := by
  unfold unitField
  have e : ∑ b, ∑ c, ((4 : ℝ) • (1 : Matrix (Fin 3) (Fin 3) ℝ)) b c * frameField 0 b x *
      frameField 0 c x = 2 ^ 2 := by
    simp [frameField, Matrix.one_apply]
    norm_num
  rw [e, Real.sqrt_sq (by norm_num)]

/-- For the cone metric of the Hopf link the left-invariant field `e₁`, along which `z₁ z₂` is
constant, has length one, so it is its own quotient by its length. -/
theorem unitField_coneMetric_hopfFn (a : Fin 3) (x : ℍ[ℝ]) :
    unitField (coneMetric hopfFn) (frameField 0) a x =
      frameField 0 a x := by
  refine unitField_of_length_one _ _ x ?_ a
  simp [frameField, OrbifoldSanity.coneMetric_hopfFn_apply_zero]

variable {n : ℕ} {Γ : ArcLink (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n} {A₀ : Form}

/-- For auxiliary data and a vector field tangent to the link, the field divided by its length
has length one for the metric at every point of the complement of the link and the arc: there
it gives the cylinder an almost complex structure. -/
theorem unitField_length_of_auxData (a : AuxData Γ A₀) (J : TangentField Γ.link) {x : ℍ[ℝ]}
    (hx : x ∈ Γ.complement) :
    ∑ b, ∑ c, a.metric x b c * unitField a.metric J.toFun b x * unitField a.metric J.toFun c x =
      1 := by
  refine unitField_length a.metric J.toFun x (HomologySanity.metric_pos a hx fun h => ?_)
  obtain ⟨b, hb⟩ := J.exists_ne_zero x hx.1
  exact hb (congrFun h b)

/-- Where the metric is symmetric with positive determinant and the vector field is not zero,
the complex structure of the field divided by its length has square `-1` on pairs of a function
and a 1-form. -/
theorem complexStructure_unitField_sq (G : Gram) (v : Fin 3 → ℍ[ℝ] → ℝ) (u : Pair) {x : ℍ[ℝ]}
    (hG : (G x).IsSymm) (hdet : 0 < (G x).det) (h : 0 < ∑ b, ∑ c, G x b c * v b x * v c x) :
    (complexStructure G (unitField G v) (complexStructure G (unitField G v) u)).1 x = -u.1 x ∧
      ∀ a, (complexStructure G (unitField G v) (complexStructure G (unitField G v) u)).2 a x =
        -u.2 a x :=
  complexStructure_complexStructure G (unitField G v) u x hG hdet (unitField_length G v x h)

/-- For auxiliary data and a vector field tangent to the link, the complex structure that
orients the Floer complex has square `-1` at every point of the complement of the link and the
arc: it is an almost complex structure of the cylinder. -/
theorem complexStructure_sq_of_auxData (a : AuxData Γ A₀) (J : TangentField Γ.link) (u : Pair)
    {x : ℍ[ℝ]} (hx : x ∈ Γ.complement) :
    (complexStructure a.metric (unitField a.metric J.toFun)
        (complexStructure a.metric (unitField a.metric J.toFun) u)).1 x = -u.1 x ∧
      ∀ b, (complexStructure a.metric (unitField a.metric J.toFun)
        (complexStructure a.metric (unitField a.metric J.toFun) u)).2 b x = -u.2 b x := by
  have hpos : (a.metric x).PosDef := by
    refine Matrix.PosDef.of_dotProduct_mulVec_pos (HomologySanity.metric_isSymm a hx) fun c hc => ?_
    have h := HomologySanity.metric_pos a hx hc
    simp only [dotProduct, Matrix.mulVec, star_trivial, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine lt_of_lt_of_eq h (Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_)
    rw [HomologySanity.metric_isSymm a hx |>.apply j i]
    ring
  refine complexStructure_unitField_sq a.metric J.toFun u (HomologySanity.metric_isSymm a hx)
    hpos.det_pos (HomologySanity.metric_pos a hx fun h => ?_)
  obtain ⟨b, hb⟩ := J.exists_ne_zero x hx.1
  exact hb (congrFun h b)

end UnitField

/-! ### The weighted Sobolev spaces -/

section Weighted

/-- A section that is `θ` for the times `t ≤ 0` and zero afterwards lies in the spaces of all
positive weights: it need not decay at `-∞`. -/
theorem toClass_step_mem_values {ε : ℝ} (hε : 0 < ε) :
    toClass (fun t => restrict (sphere 0 1) (thetaPair ((Set.Iic 0).indicator 1 t))) ∈
      (cylinderData (sphere 0 1) 1).values ε := by
  rw [toClass_theta_mem_values_iff (measurable_one.indicator measurableSet_Iic)]
  have h : MeasureTheory.IntegrableOn (fun t : ℝ => 3 * Real.exp (2 * ε * t)) (Set.Iic 0) :=
    (integrableOn_exp_mul_Iic (by positivity) 0).const_mul 3
  refine lt_of_eq_of_lt ?_ h.2
  rw [← MeasureTheory.lintegral_indicator measurableSet_Iic]
  refine MeasureTheory.lintegral_congr fun t => ?_
  by_cases ht : t ∈ Set.Iic (0 : ℝ)
  · rw [Set.indicator_of_mem ht, Set.indicator_of_mem ht, Pi.one_apply, one_pow, mul_one,
      Real.enorm_eq_ofReal (by positivity)]
  · simp [Set.indicator_of_notMem ht]

/-- What fails: a section that is `θ` for the times `t ≥ 0` does not decay at `+∞` and lies in no
space of positive weight. -/
theorem toClass_step_notMem_values {ε : ℝ} (hε : 0 < ε) :
    toClass (fun t => restrict (sphere 0 1) (thetaPair ((Set.Ici 0).indicator 1 t))) ∉
      (cylinderData (sphere 0 1) 1).values ε := by
  rw [toClass_theta_mem_values_iff (measurable_one.indicator measurableSet_Ici), not_lt, top_le_iff,
    ← top_le_iff]
  refine le_of_eq_of_le (b := ∫⁻ _ in Set.Ici (0 : ℝ), 1) (by simp) ?_
  rw [← MeasureTheory.lintegral_indicator measurableSet_Ici]
  refine MeasureTheory.lintegral_mono fun t => ?_
  by_cases ht : t ∈ Set.Ici (0 : ℝ)
  · rw [Set.indicator_of_mem ht, Set.indicator_of_mem ht, Pi.one_apply, one_pow, mul_one]
    refine ENNReal.one_le_ofReal.2 ?_
    have := Real.one_le_exp (x := 2 * ε * t) (mul_nonneg (by positivity) ht)
    linarith
  · simp [Set.indicator_of_notMem ht]

end Weighted

/-! ### The Floer complex -/

section Complex

variable (V : Set ℍ[ℝ]) (G : Gram) (A₀ : Form) (f : Form → ℝ) (v : Fin 3 → ℍ[ℝ] → ℝ)
  (θ : Form)

/-- An oriented critical point is a critical point. -/
theorem generator_mem_criticalSet (p : Generator V G A₀ f v θ) :
    p.1.1 ∈ criticalSet V G A₀ f :=
  ⟨p.2.1, p.2.2.1⟩

/-- Without critical points in the configuration space of the model there are no oriented ones. -/
theorem isEmpty_generator (h : criticalSet V G A₀ f = ∅) : IsEmpty (Generator V G A₀ f v θ) :=
  ⟨fun p => Set.eq_empty_iff_forall_notMem.1 h p.1.1 ⟨p.2.1, p.2.2.1⟩⟩

/-- Two pairs of framings for one critical point differ, in the chain group, by the product of
the relative signs of the framings of the base point and of the framings of the critical
point. -/
theorem mk_single_eq_relSign (p q : Generator V G A₀ f v θ) (h : p.1.1 = q.1.1) {s' s : ℤ}
    (hne : s' * s ≠ 0)
    (hs' : (cylinderData V G).HasRelSign (endOperator V G f v θ) p.1.2.1 q.1.2.1 s')
    (hs : (cylinderData V G).HasRelSign (endOperator V G f v q.1.1) p.1.2.2 q.1.2.2 s) :
    (QuotientAddGroup.mk (Finsupp.single p 1) : Chain V G A₀ f v θ) =
      QuotientAddGroup.mk (Finsupp.single q (s' * s)) := by
  rw [eq_comm, QuotientAddGroup.eq, neg_add_eq_sub]
  exact AddSubgroup.subset_closure (Or.inl ⟨p, q, s', s, h, hne, hs', hs, rfl⟩)

section Signs

variable (hN : (cylinderData V G).IsQuadratic (cylinderData V G).norm)
include hN

/-- The relative sign of a framing of the operator of a connection and the framing itself is
`1`: a framing gives one orientation, and the solutions that `Border.solve` chooses do not enter
the sign. -/
theorem hasRelSign_endOperator_self (β : Form) {o : Border PairPath PairPath}
    (ho : (cylinderData V G).IsFraming (endOperator V G f v β) o) :
    (cylinderData V G).HasRelSign (endOperator V G f v β) o o 1 :=
  ho.hasRelSign_self hN hN (transitionOperator_zero V G f v _ _)

/-- A framing of the operator of a connection with one equation reversed is a framing, and its
relative sign to the framing is `-1`: the operator has two orientations. -/
theorem hasRelSign_endOperator_negRow (β : Form) {o : Border PairPath PairPath}
    (ho : (cylinderData V G).IsFraming (endOperator V G f v β) o) (i : Fin o.n) :
    (cylinderData V G).IsFraming (endOperator V G f v β) (o.negRow i) ∧
      (cylinderData V G).HasRelSign (endOperator V G f v β) (o.negRow i) o (-1) :=
  ⟨ho.negRow i, ho.hasRelSign_negRow hN hN (transitionOperator_zero V G f v _ _) i⟩

/-- An oriented critical point with the orientation of the critical point reversed is minus the
oriented critical point in the chain group: the two orientations of a critical point `β` are
the two generators of `ℤΛ(β)`. -/
theorem mk_single_negRow (p : Generator V G A₀ f v θ) (i : Fin p.1.2.2.n) :
    ∃ q : Generator V G A₀ f v θ, q.1 = (p.1.1, p.1.2.1, p.1.2.2.negRow i) ∧
      (QuotientAddGroup.mk (Finsupp.single q 1) : Chain V G A₀ f v θ) =
        -QuotientAddGroup.mk (Finsupp.single p 1) := by
  have hneg := hasRelSign_endOperator_negRow V G f v hN p.1.1 p.2.2.2.2 i
  let q : Generator V G A₀ f v θ :=
    ⟨(p.1.1, p.1.2.1, p.1.2.2.negRow i), p.2.1, p.2.2.1, p.2.2.2.1, hneg.1⟩
  refine ⟨q, rfl, ?_⟩
  rw [mk_single_eq_relSign V G A₀ f v θ q p rfl (by norm_num)
    (hasRelSign_endOperator_self V G f v hN θ p.2.2.2.1) hneg.2, one_mul, Finsupp.single_neg]
  rfl

/-- An oriented critical point with the framing of the base point reversed is minus the oriented
critical point: `Λ(β)` is the product of the orientations at both ends. -/
theorem mk_single_negRow_base (p : Generator V G A₀ f v θ) (i : Fin p.1.2.1.n) :
    ∃ q : Generator V G A₀ f v θ, q.1 = (p.1.1, p.1.2.1.negRow i, p.1.2.2) ∧
      (QuotientAddGroup.mk (Finsupp.single q 1) : Chain V G A₀ f v θ) =
        -QuotientAddGroup.mk (Finsupp.single p 1) := by
  have hneg := hasRelSign_endOperator_negRow V G f v hN θ p.2.2.2.1 i
  let q : Generator V G A₀ f v θ :=
    ⟨(p.1.1, p.1.2.1.negRow i, p.1.2.2), p.2.1, p.2.2.1, hneg.1, p.2.2.2.2⟩
  refine ⟨q, rfl, ?_⟩
  rw [mk_single_eq_relSign V G A₀ f v θ q p rfl (by norm_num) hneg.2
    (hasRelSign_endOperator_self V G f v hN p.1.1 p.2.2.2.2), mul_one, Finsupp.single_neg]
  rfl

end Signs

/-- The equation of a critical point does not depend on the 2-form chosen to represent the
derivative of the perturbation: over an open subset of the sphere, every 2-form `ν` that
represents it satisfies `F_β + ν = 0` at an oriented critical point `β`. -/
theorem generator_curvature_add_variation {U : Set ℍ[ℝ]} (hU : IsOpen U)
    (hV : V = U ∩ sphere 0 1) (p : Generator V G A₀ f v θ) {ν : Form}
    (hν : IsVariation V f p.1.1 ν) (a : Fin 3) {x : ℍ[ℝ]} (hx : x ∈ V) :
    curvatureForm p.1.1 a x + ν a x = 0 := by
  rw [← PerturbationSanity.variation_eq hU hV hν]
  exact p.2.2.1 a x hx

/-- At the times `t ≥ 0` the operator of a connection `β` is the linearised operator of the
constant trajectory at `β`. -/
theorem endOperator_of_nonneg (β : Form) (u : PairPath) {t : ℝ} (ht : 0 ≤ t) :
    endOperator V G f v β u t = linearizedOperator V G f (fun _ => β) u t := by
  simp [endOperator, transitionOperator, linearizedOperator,
    Real.smoothTransition.zero_of_nonpos (neg_nonpos.2 ht)]

/-- Conjugation by the inverse of a gauge transformation undoes conjugation by it, where the
gauge transformation is not zero: the two maps along which a framing is carried are inverse to
one another. -/
theorem gaugeConj_inv_gaugeConj (g : ℍ[ℝ] → ℍ[ℝ]) (u : PairPath) (t : ℝ) {x : ℍ[ℝ]}
    (hx : g x ≠ 0) :
    (gaugeConj g⁻¹ (gaugeConj g u) t).1 x = (u t).1 x ∧
      ∀ a, (gaugeConj g⁻¹ (gaugeConj g u) t).2 a x = (u t).2 a x := by
  simp [gaugeConj, mul_assoc, hx]

/-- Conjugation by the constant gauge transformation `1` is the identity. -/
theorem gaugeConj_one : gaugeConj 1 = id := by
  funext u t
  simp [gaugeConj]

/-- Gauge equivalent oriented critical points, with the same framing of the base point, are
equal in the chain group. -/
theorem mk_single_eq_of_gauge (p q : Generator V G A₀ f v θ) {g : ℍ[ℝ] → ℍ[ℝ]}
    (hg : g ∈ gaugeGroup V) (hq : ∀ b, ∀ y ∈ V, q.1.1 b y = gaugeTransform g p.1.1 b y)
    (hθ : q.1.2.1 = p.1.2.1)
    (ho : q.1.2.2 = p.1.2.2.transport (gaugeConj g) (gaugeConj g⁻¹)) :
    (QuotientAddGroup.mk (Finsupp.single p 1) : Chain V G A₀ f v θ) =
      QuotientAddGroup.mk (Finsupp.single q 1) := by
  rw [eq_comm, QuotientAddGroup.eq, neg_add_eq_sub]
  exact AddSubgroup.subset_closure (Or.inr ⟨p, q, g, hg, hq, hθ, ho, rfl⟩)

/-! ### Trajectories and the differential -/

/-- A path lies in its orbit. -/
theorem mem_trajectoryOrbit_self (A : ℝ → Form) : A ∈ trajectoryOrbit V A :=
  ⟨fun _ => 1, HomologySanity.const_mem_gaugeGroup V norm_one, 0, fun t b x _ => by
    rw [add_zero]
    exact (FrameSanity.gaugeTransform_one (A t) b x).symm⟩

/-- All translates of a path have one orbit: a trajectory is counted once with its translates. -/
theorem trajectoryOrbit_translate (A : ℝ → Form) (c : ℝ) :
    trajectoryOrbit V (fun t => A (t + c)) = trajectoryOrbit V A := by
  ext A'
  constructor
  · rintro ⟨g, hg, d, h⟩
    exact ⟨g, hg, d + c, fun t b x hx => by simpa only [add_assoc] using h t b x hx⟩
  · rintro ⟨g, hg, d, h⟩
    exact ⟨g, hg, d - c, fun t b x hx => by
      rw [h t b x hx]; simp only [show t + (d - c) + c = t + d by ring]⟩

/-- On the sphere the constant paths at the zero connection and at `θ` are in one orbit: the
gauge transformation `x ↦ x` carries one to the other. -/
theorem theta_mem_trajectoryOrbit_zero :
    (fun _ a _ => imUnit a) ∈ trajectoryOrbit (sphere 0 1) (fun _ => 0) :=
  ⟨fun y => y, HomologySanity.id_mem_gaugeGroup subset_rfl, 0, fun _ a _ hx =>
    (TrajectorySanity.gaugeTransform_id_zero_eq_theta a (mem_sphere_zero_iff_norm.1 hx)).symm⟩

/-- What fails: the standard instanton, whose value at the time `0` is not flat, is not in the
orbit of the constant path at the zero connection. -/
theorem standardInstanton_notMem_trajectoryOrbit_zero :
    standardInstanton ∉ trajectoryOrbit (sphere 0 1) (fun _ => 0) := by
  rintro ⟨g, hg, c, h⟩
  have h1 := HomologySanity.curvatureForm_eq_of_gaugeGroup (B := (0 : Form))
    (B' := standardInstanton 0) hg (fun _ _ _ => differentiableAt_const _) (h 0) 0 (x := 1)
    norm_one
  rw [SingularInstanton.curvatureForm_zero, mul_zero, zero_mul,
    show standardInstanton 0 = fun b _ => Real.sigmoid (2 * 0) • imUnit b from rfl,
    curvatureForm_smul_imUnit, mul_zero, Real.sigmoid_zero] at h1
  exact smul_ne_zero (by norm_num) (imUnit_ne_zero 0) h1

/-- The direction of the time counts: on the sphere a path whose real part is the time and the
same path run backwards are not in one orbit. -/
theorem reverse_notMem_trajectoryOrbit :
    (fun t => fun _ _ => ((-t : ℝ) : ℍ[ℝ])) ∉
      trajectoryOrbit (sphere 0 1) (fun t _ _ => ((t : ℝ) : ℍ[ℝ])) := by
  rintro ⟨g, hg, c, h⟩
  have hx : ‖(1 : ℍ[ℝ])‖ = 1 := norm_one
  have h1 := congrArg (fun q : ℍ[ℝ] => q.re) (h 0 0 1 (mem_sphere_zero_iff_norm.2 hx))
  have h2 := congrArg (fun q : ℍ[ℝ] => q.re) (h 1 0 1 (mem_sphere_zero_iff_norm.2 hx))
  simp only [re_gaugeTransform hg.2 _ _ hx, Quaternion.re_coe] at h1 h2
  linarith

variable {V G A₀ f v θ}

/-- An orbit that carries a chain to one chain only has this chain as its image. -/
theorem trajectoryImage_eq {O : Set (ℝ → Form)} {c x : Chain V G A₀ f v θ}
    (hx : Carries V G A₀ f v θ O c x) (hu : ∀ y, Carries V G A₀ f v θ O c y → y = x) :
    trajectoryImage V G A₀ f v θ O c = x := by
  have h : ∃! y, Carries V G A₀ f v θ O c y := ⟨x, hx, hu⟩
  rw [trajectoryImage, dif_pos h]
  exact hu _ h.choose_spec.1

/-- An orbit that carries a chain to no chain has image zero. -/
theorem trajectoryImage_eq_zero {O : Set (ℝ → Form)} {c : Chain V G A₀ f v θ}
    (h : ∀ x, ¬ Carries V G A₀ f v θ O c x) : trajectoryImage V G A₀ f v θ O c = 0 := by
  rw [trajectoryImage, dif_neg fun h' => h _ h'.choose_spec.1]

/-- An orbit that carries a chain to two different chains has image zero. -/
theorem trajectoryImage_eq_zero_of_two {O : Set (ℝ → Form)} {c x y : Chain V G A₀ f v θ}
    (hx : Carries V G A₀ f v θ O c x) (hy : Carries V G A₀ f v θ O c y) (hne : x ≠ y) :
    trajectoryImage V G A₀ f v θ O c = 0 := by
  rw [trajectoryImage, dif_neg fun h => hne (h.unique hx hy)]

/-- The homomorphism of an orbit on the chain of an oriented critical point. -/
theorem trajectoryHom_mk_single (O : Set (ℝ → Form)) (p : Generator V G A₀ f v θ) :
    trajectoryHom V G A₀ f v θ O (QuotientAddGroup.mk (Finsupp.single p 1)) =
      trajectoryImage V G A₀ f v θ O (QuotientAddGroup.mk (Finsupp.single p 1)) := by
  simp [trajectoryHom]

/-- An orbit that carries the oriented critical point `p` to one chain `x` only carries the
opposite orientation of `p` to `-x`: its homomorphism is an isomorphism `ℤΛ(β₁) → ℤΛ(β₀)`. -/
theorem trajectoryHom_eq {O : Set (ℝ → Form)} {p : Generator V G A₀ f v θ}
    {x : Chain V G A₀ f v θ}
    (hx : Carries V G A₀ f v θ O (QuotientAddGroup.mk (Finsupp.single p 1)) x)
    (hu : ∀ y, Carries V G A₀ f v θ O (QuotientAddGroup.mk (Finsupp.single p 1)) y → y = x) :
    trajectoryHom V G A₀ f v θ O (QuotientAddGroup.mk (Finsupp.single p 1)) = x ∧
      trajectoryImage V G A₀ f v θ O (-QuotientAddGroup.mk (Finsupp.single p 1)) = -x :=
  ⟨(trajectoryHom_mk_single O p).trans (trajectoryImage_eq hx hu),
    by rw [trajectoryImage_neg, trajectoryImage_eq hx hu]⟩

/-- The differential is the sum of the homomorphisms of the orbits, when only those of a finite
set are not zero. -/
theorem boundary_eq_sum (s : Finset (Set (ℝ → Form)))
    (h : ∀ O ∉ s, trajectoryHom V G A₀ f v θ O = 0) :
    boundary V G A₀ f v θ = ∑ O ∈ s, trajectoryHom V G A₀ f v θ O :=
  finsum_eq_sum_of_support_subset _ fun O hO => by
    by_contra hs
    exact hO (h O (by simpa using hs))

/-- Two orbits that carry `p` to the chain `x` count twice, and two orbits that carry it to
opposite chains cancel. -/
theorem boundary_two_orbits {O O' : Set (ℝ → Form)} (hne : O ≠ O')
    (h : ∀ P, P ≠ O → P ≠ O' → trajectoryHom V G A₀ f v θ P = 0)
    (p : Generator V G A₀ f v θ) {x y : Chain V G A₀ f v θ}
    (hx : trajectoryHom V G A₀ f v θ O (QuotientAddGroup.mk (Finsupp.single p 1)) = x)
    (hy : trajectoryHom V G A₀ f v θ O' (QuotientAddGroup.mk (Finsupp.single p 1)) = y) :
    boundary V G A₀ f v θ (QuotientAddGroup.mk (Finsupp.single p 1)) = x + y ∧
      (y = x → boundary V G A₀ f v θ (QuotientAddGroup.mk (Finsupp.single p 1)) = 2 • x) ∧
      (y = -x → boundary V G A₀ f v θ (QuotientAddGroup.mk (Finsupp.single p 1)) = 0) := by
  classical
  have e : boundary V G A₀ f v θ (QuotientAddGroup.mk (Finsupp.single p 1)) = x + y := by
    rw [boundary_eq_sum {O, O'} fun P hP => by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hP
      exact h P hP.1 hP.2]
    rw [Finset.sum_pair hne, AddMonoidHom.add_apply, hx, hy]
  exact ⟨e, fun h' => by rw [e, h', two_nsmul], fun h' => by rw [e, h', add_neg_cancel]⟩

/-- The differential is zero when no linearised operator of a trajectory between critical points
has index one. -/
theorem boundary_eq_zero (h : ∀ (p q : Generator V G A₀ f v θ) (A : ℝ → Form),
    IsFlowLine V G A₀ f p.1.1 q.1.1 A → ∀ b : Border PairPath PairPath,
      (cylinderData V G).IsFraming (linearizedOperator V G f A) b → (b.n : ℤ) - b.m ≠ 1) :
    boundary V G A₀ f v θ = 0 := by
  have h0 : ∀ O c x, ¬ Carries V G A₀ f v θ O c x := by
    rintro O c x ⟨p, q, A, σ, τ, -, hA, ⟨b, hb1, hb⟩, -⟩
    exact h p q A hA b hb hb1
  rw [boundary_eq_sum ∅ fun O _ => ?_, Finset.sum_empty]
  refine AddMonoidHom.ext fun c => ?_
  obtain ⟨z, rfl⟩ := QuotientAddGroup.mk_surjective c
  induction z using Finsupp.induction_linear with
  | zero => simp
  | add z w hz hw =>
    rw [QuotientAddGroup.mk_add, map_add, hz, hw]
    simp
  | single p k =>
    have e : (QuotientAddGroup.mk (Finsupp.single p k) : Chain V G A₀ f v θ) =
        k • QuotientAddGroup.mk (Finsupp.single p 1) := by
      rw [← QuotientAddGroup.mk_zsmul, Finsupp.smul_single, smul_eq_mul, mul_one]
    rw [e, map_zsmul, trajectoryHom_mk_single, trajectoryImage_eq_zero (h0 O _)]
    simp

variable (V G A₀ f v θ)

omit V G A₀ f v θ in
/-- In a block diagonal matrix a row of the second block is reversed by reversing it in that
block. -/
theorem blockRows_updateRow {m n m' n' : ℕ} (M : Matrix (Fin n) (Fin m) ℝ)
    (M' : Matrix (Fin n') (Fin m') ℝ) (i : Fin n') :
    (Matrix.of fun r j =>
      Fin.addCases (fun r₁ => Fin.addCases (M r₁) 0 j)
        (fun r₂ => Fin.addCases 0 (M'.updateRow i (-M' i) r₂) j) r :
          Matrix (Fin (n + n')) (Fin (m + m')) ℝ) =
      (Matrix.of fun r j =>
        Fin.addCases (fun r₁ => Fin.addCases (M r₁) 0 j)
          (fun r₂ => Fin.addCases 0 (M' r₂) j) r :
            Matrix (Fin (n + n')) (Fin (m + m')) ℝ).updateRow (Fin.natAdd n i)
        (-(Matrix.of fun r j =>
          Fin.addCases (fun r₁ => Fin.addCases (M r₁) 0 j)
            (fun r₂ => Fin.addCases 0 (M' r₂) j) r :
              Matrix (Fin (n + n')) (Fin (m + m')) ℝ) (Fin.natAdd n i)) := by
  ext r j
  refine Fin.addCases (fun r₁ => ?_) (fun r₂ => ?_) r
  · rw [Matrix.updateRow_ne (fun h => ?_)]
    · simp
    · have := congrArg Fin.val h
      simp at this
      omega
  · rcases eq_or_ne r₂ i with rfl | hr
    · refine Fin.addCases (fun j₁ => ?_) (fun j₂ => ?_) j <;> simp
    · rw [Matrix.updateRow_ne (by simpa using hr)]
      simp [Matrix.updateRow_ne hr]

omit V G A₀ f v θ in
/-- Reversing an equation of the second border before the two are joined is reversing that
equation of the joined border. -/
theorem append_transport_negRow {U T : Type*} [AddCommGroup U] [Module ℝ U] [AddCommGroup T]
    [Module ℝ T] (b a : Border U T) (e : T → T) (e' : U → U) (i : Fin a.n) :
    b.append ((a.negRow i).transport e e') =
      (b.append (a.transport e e')).negRow (Fin.natAdd b.n i) := by
  obtain ⟨mb, nb, ψb, Qb, Mb⟩ := b
  obtain ⟨ma, na, ψa, Qa, Ma⟩ := a
  change Fin na at i
  refine congrArg (Sigma.mk (mb + ma)) (congrArg (Sigma.mk (nb + na)) ?_)
  refine Prod.ext rfl (Prod.ext (funext fun u => ?_) (Matrix.ext fun j k => ?_))
  · show Fin.append (Qb u) (Function.update (Qa (e' u)) i (-Qa (e' u) i)) =
      Function.update (Fin.append (Qb u) (Qa (e' u))) (Fin.natAdd nb i)
        (-Fin.append (Qb u) (Qa (e' u)) (Fin.natAdd nb i))
    funext j
    refine Fin.addCases (fun j₁ => ?_) (fun j₂ => ?_) j
    · rw [Fin.append_left, Function.update_of_ne (fun h => ?_), Fin.append_left]
      have := congrArg Fin.val h
      simp at this
      omega
    · rcases eq_or_ne j₂ i with rfl | hj
      · simp
      · rw [Fin.append_right, Function.update_of_ne hj, Function.update_of_ne (by simpa using hj),
          Fin.append_right]
  · exact congrFun (congrFun (blockRows_updateRow Mb Ma i) j) k

/-- A trajectory with the sign `σ` for two framings has the sign `-σ` when an equation of the
framing of its starting point is reversed. -/
theorem isTrajectorySign_negRow {fα fβ : Border PairPath PairPath} {A : ℝ → Form} {σ : ℤ}
    (h : IsTrajectorySign V G f v fα fβ A σ) (i : Fin fα.n) :
    IsTrajectorySign V G f v (fα.negRow i) fβ A (-σ) := by
  obtain ⟨bA, c, hm, hn, hb, hpos, hc, hT⟩ := h
  refine ⟨bA, c, hm, hn, hb, hpos, hc, ?_⟩
  simp only [append_transport_negRow]
  exact hT.negRow_left _

/-- Without critical points the chain group is trivial. -/
theorem subsingleton_chain (h : criticalSet V G A₀ f = ∅) :
    Subsingleton (Chain V G A₀ f v θ) := by
  have he : IsEmpty (Generator V G A₀ f v θ) :=
    ⟨fun p => by
      have hp := generator_mem_criticalSet V G A₀ f v θ p
      rw [h] at hp
      exact hp⟩
  exact (QuotientAddGroup.mk_surjective (s := relations V G A₀ f v θ)).subsingleton

end Complex

/-! ### The homology of an endomorphism -/

section Algebra

variable {C : Type} [AddCommGroup C] (D : C →+ C)

/-- The class of a cycle in the homology. -/
def cycleClass : D.ker →+ homologyOfBoundary D := QuotientAddGroup.mk' _

/-- The homology is the quotient of the cycles by the boundaries among them. -/
theorem exists_cycles_surjective :
    ∃ π : D.ker →+ homologyOfBoundary D, Function.Surjective π ∧
      ∀ z, π z = 0 ↔ (z : C) ∈ D.range :=
  ⟨cycleClass D, QuotientAddGroup.mk'_surjective _, fun _ =>
    (QuotientAddGroup.eq_zero_iff _).trans AddSubgroup.mem_addSubgroupOf⟩

/-- A multiple of a cycle that is a boundary has class zero. -/
theorem zsmul_cycleClass_eq_zero (z : D.ker) (k : ℤ) (x : C) (h : D x = k • (z : C)) :
    k • cycleClass D z = 0 := by
  rw [← map_zsmul]
  exact (QuotientAddGroup.eq_zero_iff _).2 (AddSubgroup.mem_addSubgroupOf.2 ⟨x, h⟩)

/-- The homology of the zero endomorphism is the whole group. -/
theorem nonempty_homologyOfBoundary_zero_equiv :
    Nonempty (homologyOfBoundary (0 : C →+ C) ≃+ C) := by
  unfold homologyOfBoundary
  have hk : (0 : C →+ C).ker = ⊤ := AddMonoidHom.ker_zero
  have hr : (0 : C →+ C).range = ⊥ := AddMonoidHom.range_zero
  rw [hr, hk]
  have hb : (⊥ : AddSubgroup C).addSubgroupOf ⊤ = ⊥ := by simp
  exact ⟨(QuotientAddGroup.quotientAddEquivOfEq hb).trans
    ((QuotientAddGroup.quotientBot (G := (⊤ : AddSubgroup C))).trans AddSubgroup.topEquiv)⟩

/-- An endomorphism of an infinite cyclic group with square zero is zero. -/
theorem eq_zero_of_equiv_int (e : C ≃+ ℤ) (h : ∀ x, D (D x) = 0) : D = 0 := by
  have h1 (x : C) : e (D x) = e x * e (D (e.symm 1)) := by
    have h2 : x = e x • e.symm 1 := e.injective (by simp)
    conv_lhs => rw [h2]
    rw [map_zsmul, map_zsmul, smul_eq_mul]
  have h3 : e (D (e.symm 1)) = 0 := mul_self_eq_zero.1 ((h1 _).symm.trans (by rw [h, map_zero]))
  exact AddMonoidHom.ext fun x => e.injective
    (by rw [h1, h3, mul_zero, AddMonoidHom.zero_apply, map_zero])

/-- When the group of chains is trivial, so is the homology. -/
theorem subsingleton_homologyOfBoundary [Subsingleton C] :
    Subsingleton (homologyOfBoundary D) :=
  (QuotientAddGroup.mk_surjective (s := D.range.addSubgroupOf D.ker)).subsingleton

/-- The endomorphism `(x, y) ↦ (c y, 0)` of pairs of integers. -/
def shift (c : ℤ) : ℤ × ℤ →+ ℤ × ℤ :=
  (AddMonoidHom.inl ℤ ℤ).comp ((zmultiplesHom ℤ c).comp (AddMonoidHom.snd ℤ ℤ))

/-- The value of `(x, y) ↦ (c y, 0)`. -/
theorem shift_apply (c : ℤ) (p : ℤ × ℤ) : shift c p = (p.2 * c, 0) := by
  simp [shift]

/-- The integers with `x ↦ 2 x` have no cycles but zero, so the homology is zero; the cokernel
`ℤ / 2` is not. -/
theorem subsingleton_homologyOfBoundary_doubling :
    Subsingleton (homologyOfBoundary (zmultiplesHom ℤ (2 : ℤ))) := by
  obtain ⟨π, hπ, -⟩ := exists_cycles_surjective (zmultiplesHom ℤ (2 : ℤ))
  have hcyc : ∀ w : (zmultiplesHom ℤ (2 : ℤ)).ker, w = 0 := fun w => by
    have h0 : (w : ℤ) • (2 : ℤ) = 0 := w.2
    rw [smul_eq_mul] at h0
    exact Subtype.ext (show (w : ℤ) = 0 by omega)
  refine ⟨fun x y => ?_⟩
  obtain ⟨w, rfl⟩ := hπ x
  obtain ⟨w', rfl⟩ := hπ y
  rw [hcyc w, hcyc w']

/-- Pairs of integers with `(x, y) ↦ (y, 0)`: the cycles are the pairs `(x, 0)`, and each of
them is a boundary, so the homology is zero; the group of cycles is not. -/
theorem subsingleton_homologyOfBoundary_shift_one :
    Subsingleton (homologyOfBoundary (shift 1)) := by
  obtain ⟨π, hπ, hker⟩ := exists_cycles_surjective (shift 1)
  have key : ∀ z : homologyOfBoundary (shift 1), z = 0 := by
    intro z
    obtain ⟨w, rfl⟩ := hπ z
    rw [hker]
    have hw : shift 1 (w : ℤ × ℤ) = 0 := w.2
    rw [shift_apply, mul_one] at hw
    refine ⟨(0, (w : ℤ × ℤ).1), ?_⟩
    rw [shift_apply, mul_one]
    exact Prod.ext rfl (congrArg Prod.fst hw).symm
  exact ⟨fun x y => (key x).trans (key y).symm⟩

/-- Pairs of integers with `(x, y) ↦ (2 y, 0)`: the cycles are the pairs `(x, 0)` and the
boundaries are those with `x` even, so the class of `(1, 0)` is not zero and its double is: the
homology is a group of two elements. -/
theorem exists_order_two_homologyOfBoundary_shift_two :
    ∃ z : homologyOfBoundary (shift 2), z ≠ 0 ∧ z + z = 0 ∧
      ∀ w : homologyOfBoundary (shift 2), w = 0 ∨ w = z := by
  obtain ⟨π, hπ, hker⟩ := exists_cycles_surjective (shift 2)
  have hcyc : ∀ w : (shift 2).ker, (w : ℤ × ℤ).2 = 0 := fun w => by
    have hw : shift 2 (w : ℤ × ℤ) = 0 := w.2
    rw [shift_apply] at hw
    have h1 : (w : ℤ × ℤ).2 * 2 = 0 := congrArg Prod.fst hw
    omega
  have hmem : ∀ x : ℤ, ((x, 0) : ℤ × ℤ) ∈ (shift 2).ker := fun x => by
    show shift 2 (x, 0) = 0
    rw [shift_apply]
    simp
  have hzero : ∀ w : (shift 2).ker, π w = 0 ↔ Even (w : ℤ × ℤ).1 := by
    intro w
    rw [hker]
    constructor
    · rintro ⟨p, hp⟩
      rw [shift_apply] at hp
      have h1 : p.2 * 2 = (w : ℤ × ℤ).1 := congrArg Prod.fst hp
      exact ⟨p.2, by omega⟩
    · rintro ⟨k, hk⟩
      refine ⟨(0, k), ?_⟩
      rw [shift_apply]
      exact Prod.ext (by show k * 2 = _; omega) (hcyc w).symm
  refine ⟨π ⟨(1, 0), hmem 1⟩, ?_, ?_, ?_⟩
  · intro h
    rw [hzero] at h
    obtain ⟨k, hk⟩ := h
    have : (1 : ℤ) = k + k := hk
    omega
  · rw [← map_add, hzero]
    exact ⟨1, rfl⟩
  · intro w
    obtain ⟨c, rfl⟩ := hπ w
    rcases Int.even_or_odd (c : ℤ × ℤ).1 with he | ho
    · exact Or.inl ((hzero c).2 he)
    · right
      rw [← sub_eq_zero, ← map_sub, hzero]
      obtain ⟨k, hk⟩ := ho
      exact ⟨k, by
        show (c : ℤ × ℤ).1 - 1 = k + k
        omega⟩

end Algebra

/-! ### The complex over the empty set -/

section Empty

variable (G : Gram) (A₀ : Form) (f : Form → ℝ) (v : Fin 3 → ℍ[ℝ] → ℝ) (θ : Form)

/-- Over the empty set a border is a framing of the operator of a connection exactly when its
vectors and functions are zero and its matrix is invertible. -/
theorem isFraming_endOperator_empty_iff (β : Form) (b : Border PairPath PairPath) :
    (cylinderData ∅ G).IsFraming (endOperator ∅ G f v β) b ↔
      b.ψ = 0 ∧ b.Q = 0 ∧ Function.Bijective b.M.mulVec :=
  isFraming_empty_iff (transitionOperator_zero ∅ G f v _ _)

/-- Over the empty set no framing has index one. -/
theorem index_ne_one_empty (A : ℝ → Form) {b : Border PairPath PairPath}
    (hb : (cylinderData ∅ G).IsFraming (linearizedOperator ∅ G f A) b) : (b.n : ℤ) - b.m ≠ 1 := by
  obtain ⟨-, -, h⟩ := (isFraming_empty_iff (linearizedOperator_empty_zero G f A)).1 hb
  have e := (LinearEquiv.ofBijective b.M.mulVecLin h).finrank_eq
  rw [Module.finrank_fin_fun, Module.finrank_fin_fun] at e
  omega

/-- Over the empty set, where every connection is a critical point and any two are gauge equivalent,
an oriented critical point has two orientations with opposite chains, and either generates the
chain group, which is infinite cyclic: the relations neither kill it nor give it torsion. -/
theorem exists_generator_empty :
    ∃ p q : Generator ∅ G A₀ (fun _ => 0) v θ, p.1 ≠ q.1 ∧
      (QuotientAddGroup.mk (Finsupp.single q 1) : Chain ∅ G A₀ (fun _ => 0) v θ) =
        -QuotientAddGroup.mk (Finsupp.single p 1) ∧
      ∃ e : Chain ∅ G A₀ (fun _ => 0) v θ ≃+ ℤ,
        e (QuotientAddGroup.mk (Finsupp.single p 1)) = 1 := by
  have hN := isQuadratic_cylinderData_empty G
  have hV : (∅ : Set ℍ[ℝ]) = ∅ ∩ sphere 0 1 := (Set.empty_inter _).symm
  have hfr : ∀ β, (cylinderData ∅ G).IsFraming (endOperator ∅ G (fun _ => 0) v β)
      ⟨1, 1, 0, 0, 1⟩ := fun β => (isFraming_endOperator_empty_iff G _ v β _).2
    ⟨rfl, rfl, (funext Matrix.one_mulVec : Matrix.mulVec (1 : Matrix (Fin 1) (Fin 1) ℝ) = id) ▸
      Function.bijective_id⟩
  let p : Generator ∅ G A₀ (fun _ => 0) v θ := ⟨(0, ⟨1, 1, 0, 0, 1⟩, ⟨1, 1, 0, 0, 1⟩),
    mem_configurationSpace_empty G A₀ 0, fun _ _ h => h.elim, hfr θ, hfr 0⟩
  obtain ⟨q, hq, he⟩ := mk_single_negRow ∅ G A₀ (fun _ => 0) v θ hN p (0 : Fin 1)
  refine ⟨p, q, fun h => ?_, he, ?_⟩
  · have h1 := (hasRelSign_endOperator_negRow ∅ G (fun _ => 0) v hN p.1.1 p.2.2.2.2 (0 : Fin 1)).2
    have h2 : p.1.2.2 = p.1.2.2.negRow (0 : Fin 1) := congrArg (fun x => x.2.2) (h.trans hq)
    rw [← h2] at h1
    exact absurd (h1.unique (hasRelSign_endOperator_self ∅ G (fun _ => 0) v hN p.1.1 p.2.2.2.2))
      (by norm_num)
  · have hc : ∀ β, (cylinderData ∅ G).IsClosable (endOperator ∅ G (fun _ => 0) v β) := fun β =>
      isClosable_empty (transitionOperator_zero ∅ G _ v _ _)
    exact GaugeAnalysis.HopfFlat.exists_chain_equiv_int isOpen_empty hV (fun _ _ _ h => h.elim)
      (fun _ h => h.elim) (HomologySanity.isHolonomyPerturbation_zero isOpen_empty hV)
      (fun _ _ h => h.elim) (hc θ) (fun β _ => hc β) (fun _ _ _ _ _ => Or.inl fun _ h => h.elim)
      (hasSteadySigns_empty (transitionOperator_zero ∅ G _ v _ _))
      (fun _ _ => hasSteadySigns_empty (transitionOperator_zero ∅ G _ v _ _))
      (fun _ _ _ _ => ⟨1, mem_gaugeGroup_empty 1, fun _ _ h => h.elim⟩) p

/-- Over the empty set no orbit carries a chain: no operator has index one. -/
theorem not_carries_empty (O : Set (ℝ → Form)) (c x : Chain ∅ G A₀ f v θ) :
    ¬ Carries ∅ G A₀ f v θ O c x := by
  rintro ⟨p, q, A, σ, τ, -, -, ⟨b, hb1, hb⟩, -⟩
  exact index_ne_one_empty G f A hb hb1

/-- Over the empty set the differential is zero, and the homology of the Floer complex is its
chain group, which is infinite cyclic. -/
theorem nonempty_homology_empty_equiv_int :
    Nonempty (homologyOfBoundary (boundary ∅ G A₀ (fun _ => 0) v θ) ≃+ ℤ) := by
  have h0 : boundary ∅ G A₀ (fun _ => 0) v θ = 0 :=
    boundary_eq_zero fun p q A _ b hb => index_ne_one_empty G _ A hb
  rw [h0]
  obtain ⟨e⟩ := nonempty_homologyOfBoundary_zero_equiv (C := Chain ∅ G A₀ (fun _ => 0) v θ)
  obtain ⟨-, -, -, -, e', -⟩ := exists_generator_empty G A₀ v θ
  exact ⟨e.trans e'⟩

end Empty

/-! ### The homology of the complex of a link with an arc -/

section Homology

variable {n : ℕ} {Γ : ArcLink (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n} {A₀ : Form}
  (a : AuxData Γ A₀) (J : TangentField Γ.link)

/-- Data without perturbation are tame, so the complex is formed with these data. -/
theorem tame_eq_of_perturbation_eq_zero {a : AuxData Γ A₀} (h : a.perturbation = fun _ => 0) :
    a.tame = a :=
  AuxData.tame_eq (h ▸ isTame_const a.isAdmissible.2.2.1 a.isSingularModel 0)

/-- The complex is always formed with a tame perturbation: only data that the source excludes are
replaced.  Every link with an arc has such data, with any orbifold metric and any model. -/
theorem isTame_tame (a : AuxData Γ A₀) :
    IsTame Γ.complement a.tame.metric A₀ a.tame.perturbation ∧
      (IsTame Γ.complement a.metric A₀ a.perturbation ↔ a.tame = a) ∧
      ∀ G, IsOrbifoldMetric Γ G → ∃ b : AuxData Γ A₀, b.metric = G ∧ b.tame = b := by
  have h (G : Gram) (hG : IsOrbifoldMetric Γ G) : ∃ b : AuxData Γ A₀, b.metric = G ∧
      IsTame Γ.complement b.metric A₀ b.perturbation := by
    obtain ⟨f, hf, hb⟩ := hG.exists_isTame a.isSingularModel
    exact ⟨⟨G, f, A₀, hb⟩, rfl, hf⟩
  have h1 : IsTame Γ.complement a.tame.metric A₀ a.tame.perturbation := by
    unfold AuxData.tame
    split_ifs with ha hb
    exacts [ha, hb.choose_spec, (hb ((h a.metric a.isAdmissible.2.2.1).imp fun _ h => h.2)).elim]
  exact ⟨h1, ⟨AuxData.tame_eq, fun h2 => h2 ▸ h1⟩,
    fun G hG => (h G hG).imp fun b hb => ⟨hb.1, AuxData.tame_eq hb.2⟩⟩

/-- The oriented critical points of the Floer complex of the link with an arc `Γ`, formed with
the auxiliary data `a` and the vector field `J`. -/
abbrev OrientedCritical : Type :=
  Generator Γ.complement a.tame.metric A₀ a.tame.perturbation (unitField a.tame.metric J.toFun)
    a.tame.basepoint

/-- The chain group of the Floer complex of `Γ`. -/
abbrev ChainGroup : Type :=
  FloerChain a J

/-- The differential of the Floer complex of `Γ`. -/
noncomputable abbrev differential : ChainGroup a J →+ ChainGroup a J :=
  floerDifferential a J

/-- The homology of the Floer complex of `Γ`, with the singular bundle data of its model. -/
noncomputable abbrev homologyOf : AddCommGrpCat :=
  FloerHomology ⟨A₀, a.isSingularModel⟩ a J

/-- The chain of an oriented critical point. -/
noncomputable abbrev chainOf (p : OrientedCritical a J) : ChainGroup a J :=
  QuotientAddGroup.mk (Finsupp.single p 1)

/-- The oriented critical point `q` is the image of `p` under a gauge transformation `g` of the
critical point: its connection is the image of that of `p` over the complement of the link and
the arc, its framing of the critical point is that of `p` carried along `g`, and its framing of
the base point is that of `p`. -/
def IsGaugeImage (p q : OrientedCritical a J) : Prop :=
  ∃ g ∈ gaugeGroup Γ.complement,
    (∀ b, ∀ y ∈ Γ.complement, q.1.1 b y = gaugeTransform g p.1.1 b y) ∧ q.1.2.1 = p.1.2.1 ∧
      q.1.2.2 = p.1.2.2.transport (gaugeConj g) (gaugeConj g⁻¹)

/-- The oriented critical point `q` is `p` with the orientation of the critical point reversed:
one equation of the framing of the critical point has changed its sign. -/
def IsReversal (p q : OrientedCritical a J) : Prop :=
  ∃ i : Fin p.1.2.2.n, q.1 = (p.1.1, p.1.2.1, p.1.2.2.negRow i)

/-- The gauge classes of the critical points. -/
abbrev CriticalClasses : Type :=
  Quot fun β γ : criticalSet Γ.complement a.tame.metric A₀ a.tame.perturbation =>
    GaugeAnalysis.InstantonChain.GaugeRel Γ.complement β.1 γ.1

/-- The class of an oriented critical point. -/
abbrev classOf (p : OrientedCritical a J) : CriticalClasses a := Quot.mk _ ⟨p.1.1, p.2.1, p.2.2.1⟩

/-- The homomorphism of chains of one orbit of trajectories of `Γ`. -/
noncomputable abbrev orbitHom (O : Set (ℝ → Form)) : ChainGroup a J →+ ChainGroup a J :=
  trajectoryHom Γ.complement a.tame.metric A₀ a.tame.perturbation (unitField a.tame.metric J.toFun)
    a.tame.basepoint O

/-- No trajectory between oriented critical points has a linearised operator of index one. -/
def NoTrajectoryOfIndexOne : Prop :=
  ∀ (p q : OrientedCritical a J) (A : ℝ → Form),
    IsFlowLine Γ.complement a.tame.metric A₀ a.tame.perturbation p.1.1 q.1.1 A →
      ∀ b : Border PairPath PairPath,
        (cylinderData Γ.complement a.tame.metric).IsFraming
          (linearizedOperator Γ.complement a.tame.metric a.tame.perturbation A) b → (b.n : ℤ) - b.m
            ≠ 1

/-- The path `A` is a trajectory of index one from `p` to `q` with the sign `σ` for their
orientations, the two framed alike at the base point. -/
def IsSignedTrajectory (p q : OrientedCritical a J) (A : ℝ → Form) (σ : ℤ) : Prop :=
  IsFlowLine Γ.complement a.tame.metric A₀ a.tame.perturbation p.1.1 q.1.1 A ∧
    (∃ b : Border PairPath PairPath, (b.n : ℤ) - b.m = 1 ∧
      (cylinderData Γ.complement a.tame.metric).IsFraming
        (linearizedOperator Γ.complement a.tame.metric a.tame.perturbation A) b) ∧
    q.1.2.1 = p.1.2.1 ∧
    IsTrajectorySign Γ.complement a.tame.metric a.tame.perturbation
      (unitField a.tame.metric J.toFun) p.1.2.2 q.1.2.2 A σ ∧
    IsUnit σ

/-- Only the orbit of `A` carries `p`, only to `x`, and finitely many orbits count. -/
def IsOnlyTrajectory (p : OrientedCritical a J) (A : ℝ → Form) (x : ChainGroup a J) : Prop :=
  (∀ O y, Carries Γ.complement a.tame.metric A₀ a.tame.perturbation
    (unitField a.tame.metric J.toFun)
      a.tame.basepoint O (QuotientAddGroup.mk (Finsupp.single p 1)) y →
    O = trajectoryOrbit Γ.complement A ∧ y = x) ∧
  {O | orbitHom a J O ≠ 0}.Finite

variable {a J}

/-- Gauge equivalent oriented critical points have the same chain. -/
theorem chainOf_eq_of_isGaugeImage {p q : OrientedCritical a J} (h : IsGaugeImage a J p q) :
    chainOf a J p = chainOf a J q := by
  obtain ⟨g, hg, hq, hθ, ho⟩ := h
  exact mk_single_eq_of_gauge _ _ _ _ _ _ p q hg hq hθ ho

/-- Reversing the orientation of a critical point changes the sign of its chain. -/
theorem chainOf_eq_neg_of_isReversal {p q : OrientedCritical a J} (h : IsReversal a J p q) :
    chainOf a J q = -chainOf a J p := by
  obtain ⟨i, hq⟩ := h
  obtain ⟨q', hq', he⟩ := mk_single_negRow _ _ _ _ _ _ a.tame.isQuadratic_cylinderData p i
  obtain rfl : q = q' := Subtype.ext (hq.trans hq'.symm)
  exact he

variable (a J) in
/-- The orbits of the trajectories of index one from the gauge class `s` of critical points to the
class `t`. -/
def orbitsBetween (s t : CriticalClasses a) : Set (Set (ℝ → Form)) :=
  {O | ∃ α β A, Quot.mk _ α = s ∧ Quot.mk _ β = t ∧
    IsFlowLine Γ.complement a.tame.metric A₀ a.tame.perturbation α.1 β.1 A ∧
    (∃ b : Border PairPath PairPath, (b.n : ℤ) - b.m = 1 ∧
      (cylinderData Γ.complement a.tame.metric).IsFraming
        (linearizedOperator Γ.complement a.tame.metric a.tame.perturbation A) b) ∧
    O = trajectoryOrbit Γ.complement A}

variable (a J) in
/-- The differential counts trajectories, for all auxiliary data: there are finitely many gauge
classes of critical points and finitely many orbits of trajectories of index one between two of
them, each orbit `O` has one sign `ε O`, and the differential of the class `s` has the coefficient
`∑ ε O` at the class `t`, the sum over the orbits from `s` to `t`. -/
theorem exists_equiv_floerDifferential :
    Finite (CriticalClasses a) ∧ ∃ (e : FloerChain a J ≃+ (CriticalClasses a →₀ ℤ))
      (ε : Set (ℝ → Form) → ℤ), (∀ p : OrientedCritical a J, ∃ σ : ℤ, IsUnit σ ∧
        e (chainOf a J p) = Finsupp.single (classOf a J p) σ) ∧
      ∀ s t, (orbitsBetween a s t).Finite ∧ (∀ O ∈ orbitsBetween a s t, IsUnit (ε O)) ∧
        e (floerDifferential a J (e.symm (Finsupp.single s 1))) t =
          ∑ᶠ O ∈ orbitsBetween a s t, ε O := by
  rcases (criticalSet Γ.complement a.tame.metric A₀ a.tame.perturbation).eq_empty_or_nonempty with
    h0 | h0
  · have h1 : IsEmpty (CriticalClasses a) := ⟨Quot.ind fun β =>
      Set.eq_empty_iff_forall_notMem.1 h0 β.1 β.2⟩
    have h2 : Subsingleton (FloerChain a J) := subsingleton_chain _ _ _ _ _ _ h0
    exact ⟨inferInstance, ⟨⟨0, 0, fun _ => Subsingleton.elim _ _, fun _ => Subsingleton.elim _ _⟩,
      fun _ _ => Subsingleton.elim _ _⟩, 0, fun p => isEmptyElim (classOf a J p), isEmptyElim⟩
  obtain ⟨C, _, cls, σ₀, σ, ε, m, h, hm⟩ := (isTame_tame a).1.exists_isCountedBy h0 J
  obtain ⟨e, he⟩ := h.exists_equiv
  let E : CriticalClasses a ≃ C := Equiv.ofBijective
    (Quot.lift (fun β => cls β.1) fun β γ => (h.cls_eq_iff β.2 γ.2).2)
    ⟨Quot.ind fun β => Quot.ind fun γ hβ => Quot.sound ((h.cls_eq_iff β.2 γ.2).1 hβ), fun s =>
      (h.exists_cls s).elim fun β hβ => ⟨Quot.mk _ ⟨β, hβ.1⟩, hβ.2⟩⟩
  have hE (s t : CriticalClasses a) : orbitsBetween a s t =
      isolatedOrbits Γ.complement a.tame.metric A₀ a.tame.perturbation cls (E s) (E t) := by
    ext O
    constructor
    · rintro ⟨α, β, A, rfl, rfl, hA, hb, rfl⟩
      exact ⟨α.1, β.1, A, ⟨α.2, β.2, rfl, rfl, hA, hb⟩, rfl⟩
    · rintro ⟨α, β, A, ⟨hα, hβ, hs, ht, hA, hb⟩, rfl⟩
      exact ⟨⟨α, hα⟩, ⟨β, hβ⟩, A, E.injective hs, E.injective ht, hA, hb, rfl⟩
  refine ⟨.of_equiv C E.symm, e.trans (Finsupp.domCongr E.symm), ε, fun p =>
    ⟨p.sign σ₀ σ, h.isUnit_sign p, ?_⟩, fun s t => ⟨hE s t ▸ hm.finite _ _,
      fun O hO => hm.isUnit (hE s t ▸ hO), ?_⟩⟩
  · exact ((congrArg _ (he p)).trans (Finsupp.equivMapDomain_single _ _ _)).trans
      (congrArg (Finsupp.single · _) (E.symm_apply_apply (classOf a J p)))
  · have h1 := h.apply_boundary hm (fun x hx =>
      GaugeAnalysis.InstantonChain.posDef_metric a.tame hx) he (e.symm (Finsupp.single (E s) 1))
    rw [e.apply_symm_apply, Finsupp.liftAddHom_apply_single, zmultiplesHom_apply, one_zsmul] at h1
    have h2 : (e.trans (Finsupp.domCongr E.symm)).symm (Finsupp.single s 1) =
        e.symm (Finsupp.single (E s) 1) := congrArg e.symm (Finsupp.equivMapDomain_single _ _ _)
    rw [hE, ← hm.eq_sum, h2]
    exact DFunLike.congr_fun h1 (E t)

/-- The chain group is the free abelian group on the gauge classes of critical points, the sum of
the infinite cyclic groups `ℤΛ(β)`: the chain of an oriented critical point is its class or the
opposite. -/
theorem exists_chainGroup_equiv_classes : ∃ e : ChainGroup a J ≃+ (CriticalClasses a →₀ ℤ),
    ∀ p : OrientedCritical a J, ∃ σ : ℤ, IsUnit σ ∧
      e (chainOf a J p) = Finsupp.single (classOf a J p) σ := by
  obtain ⟨-, e, -, he, -⟩ := exists_equiv_floerDifferential a J
  exact ⟨e, he⟩

/-- The coefficient at the class of `p`: `1` on `p`, a unit on each orientation of each connection
of its class, whose chain is that multiple of the chain of `p`, and `0` on the other classes. -/
theorem exists_coefficient_chainGroup (p : OrientedCritical a J) :
    ∃ φ : ChainGroup a J →+ ℤ, φ (chainOf a J p) = 1 ∧ ∀ q : OrientedCritical a J,
      (GaugeAnalysis.InstantonChain.GaugeRel Γ.complement p.1.1 q.1.1 → IsUnit (φ (chainOf a J q)) ∧
          chainOf a J q = φ (chainOf a J q) • chainOf a J p) ∧
        (¬ GaugeAnalysis.InstantonChain.GaugeRel Γ.complement p.1.1 q.1.1 → φ (chainOf a J q) = 0) := by
  obtain ⟨e, he⟩ := exists_chainGroup_equiv_classes (a := a) (J := J)
  obtain ⟨σ, hσ, hp⟩ := he p
  have hE (q : OrientedCritical a J) : classOf a J p = classOf a J q ↔
      GaugeAnalysis.InstantonChain.GaugeRel Γ.complement p.1.1 q.1.1 :=
    ((GaugeAnalysis.InstantonChain.gaugeRel_equivalence Γ.isClosed_singularSet.isOpen_compl
      Γ.complement_eq_inter).comap Subtype.val).quot_mk_eq_iff _ _
  refine ⟨(AddMonoidHom.mulLeft σ).comp
    ((Finsupp.applyAddHom (classOf a J p)).comp e.toAddMonoidHom), ?_, fun q => ?_⟩
  · simp [hp, Int.isUnit_mul_self hσ]
  · obtain ⟨τ, hτ, hq⟩ := he q
    constructor
    · intro h
      have h1 := ((hE q).2 h).symm
      have h2 : (AddMonoidHom.mulLeft σ).comp ((Finsupp.applyAddHom (classOf a J p)).comp
          e.toAddMonoidHom) (chainOf a J q) = σ * τ := by
        simp [hq, h1]
      rw [h2]
      refine ⟨hσ.mul hτ, e.injective ?_⟩
      rw [map_zsmul, hp, hq, h1, Finsupp.smul_single, smul_eq_mul, mul_right_comm,
        Int.isUnit_mul_self hσ, one_mul]
    · intro h
      have h1 : classOf a J q ≠ classOf a J p := fun h2 => h ((hE q).1 h2.symm)
      simp [hq, h1]

/-- The chain of an oriented critical point has infinite order: no relation of the chain group
kills a multiple of it, so each `ℤΛ(β)` is infinite cyclic. -/
theorem chainOf_infinite_order (p : OrientedCritical a J) (k : ℤ)
    (hk : k • chainOf a J p = 0) : k = 0 := by
  obtain ⟨φ, hp, -⟩ := exists_coefficient_chainGroup p
  simpa [hp] using congrArg φ hk

/-- The chain of an oriented critical point is not zero, and it is no multiple of the chain of a
critical point of another gauge class. -/
theorem chainOf_ne_zero (p : OrientedCritical a J) :
    chainOf a J p ≠ 0 ∧ ∀ q : OrientedCritical a J,
      ¬ GaugeAnalysis.InstantonChain.GaugeRel Γ.complement p.1.1 q.1.1 →
        ∀ k : ℤ, chainOf a J p ≠ k • chainOf a J q := by
  obtain ⟨φ, hp, hq⟩ := exists_coefficient_chainGroup p
  refine ⟨fun h => ?_, fun q hne k h => ?_⟩
  · rw [h, map_zero] at hp
    exact zero_ne_one hp
  · rw [h, map_zsmul, (hq q).2 hne, smul_zero] at hp
    exact zero_ne_one hp

/-- With one class of critical points the chain group is infinite cyclic and either orientation
of each critical point generates it. -/
theorem exists_chainGroup_equiv_int (p : OrientedCritical a J)
    (hone : ∀ q : OrientedCritical a J,
      GaugeAnalysis.InstantonChain.GaugeRel Γ.complement p.1.1 q.1.1) :
    ∃ e : ChainGroup a J ≃+ ℤ, e (chainOf a J p) = 1 := by
  obtain ⟨φ, hp, hq⟩ := exists_coefficient_chainGroup p
  have hgen : ∀ z : ChainGroup a J, z = φ z • chainOf a J p := by
    intro z
    obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective z
    induction x using Finsupp.induction_linear with
    | zero => simp
    | add x y hx hy => rw [QuotientAddGroup.mk_add, map_add, add_zsmul, ← hx, ← hy]
    | single q k =>
      rw [show (QuotientAddGroup.mk (Finsupp.single q k) : ChainGroup a J) = k • chainOf a J q by
        rw [chainOf, ← QuotientAddGroup.mk_zsmul, Finsupp.smul_single, smul_eq_mul, mul_one],
        map_zsmul, smul_eq_mul, mul_zsmul, ← ((hq q).1 (hone q)).2]
  exact ⟨{ φ with invFun := fun k => k • chainOf a J p, left_inv := fun z => (hgen z).symm,
                  right_inv := fun k => by simp [hp] }, hp⟩

/-- The sign of a trajectory is no choice: a trajectory of index one between oriented critical
points has exactly one sign for their framings, and it is `1` or `-1`. -/
theorem existsUnique_isTrajectorySign {p q : OrientedCritical a J} {A : ℝ → Form}
    (hA : IsFlowLine Γ.complement a.tame.metric A₀ a.tame.perturbation p.1.1 q.1.1 A)
    (hb : ∃ b : Border PairPath PairPath, (b.n : ℤ) - b.m = 1 ∧
      (cylinderData Γ.complement a.tame.metric).IsFraming
        (linearizedOperator Γ.complement a.tame.metric a.tame.perturbation A) b) :
    (∃! σ, IsTrajectorySign Γ.complement a.tame.metric a.tame.perturbation
      (unitField a.tame.metric J.toFun) p.1.2.2 q.1.2.2 A σ) ∧
    ∀ σ, IsTrajectorySign Γ.complement a.tame.metric a.tame.perturbation
      (unitField a.tame.metric J.toFun) p.1.2.2 q.1.2.2 A σ → IsUnit σ := by
  obtain ⟨C, -, cls, σ₀, σ, ε, k, h, hn⟩ :=
    (isTame_tame a).1.exists_isCountedBy ⟨_, p.mem_criticalSet⟩ J
  have hi : IsIsolated Γ.complement a.tame.metric A₀ a.tame.perturbation cls (cls p.1.1)
      (cls q.1.1) p.1.1 q.1.1 A := ⟨p.mem_criticalSet, q.mem_criticalSet, rfl, rfl, hA, hb⟩
  have h1 (τ : ℤ) := hn.isTrajectorySign_iff (τ := τ) hi p.2.2.2.2 q.2.2.2.2
  refine ⟨⟨_, (h1 _).2 rfl, fun τ hτ => (h1 τ).1 hτ⟩, fun τ hτ => (h1 τ).1 hτ ▸ ?_⟩
  exact ((h.isUnit hi.1 p.2.2.2.2).mul (h.isUnit hi.2.1 q.2.2.2.2)).mul
    (hn.isUnit ⟨_, _, A, hi, rfl⟩)

variable (a J) in
/-- The differential is a finite sum: only finitely many orbits of trajectories have a homomorphism
that is not zero. -/
theorem finite_orbitHom_ne_zero : {O | orbitHom a J O ≠ 0}.Finite := by
  classical
  rcases (criticalSet Γ.complement a.tame.metric A₀ a.tame.perturbation).eq_empty_or_nonempty with
    h0 | h0
  · have := subsingleton_chain Γ.complement a.tame.metric A₀ a.tame.perturbation
      (unitField a.tame.metric J.toFun) a.tame.basepoint h0
    refine Set.finite_empty.subset fun O hO => hO (AddMonoidHom.ext fun _ => Subsingleton.elim _ _)
  obtain ⟨C, _, cls, σ₀, σ, ε, k, h, hn⟩ := (isTame_tame a).1.exists_isCountedBy h0 J
  obtain ⟨e, he⟩ := h.exists_equiv
  refine (Set.finite_iUnion fun s => Set.finite_iUnion fun t => hn.finite s t).subset fun O hO => ?_
  by_contra h1
  simp only [Set.mem_iUnion, not_exists] at h1
  refine hO (QuotientAddGroup.addMonoidHom_ext _ (Finsupp.addHom_ext' fun p =>
    AddMonoidHom.ext_int (e.injective (Finsupp.ext fun t => ?_))))
  have h2 := h.trajectoryHom_apply hn (fun x hx =>
    GaugeAnalysis.InstantonChain.posDef_metric a.tame hx) he O p t
  rw [if_neg (h1 _ _)] at h2
  simpa using h2

variable (a J)

/-- The square of the differential is zero, for all auxiliary data. -/
theorem floerDifferential_floerDifferential (x : ChainGroup a J) :
    floerDifferential a J (floerDifferential a J x) = 0 :=
  SingularInstanton.floerDifferential_floerDifferential a J x

variable {a J} in
/-- One class of critical points: the differential is zero, and the chain group is infinite cyclic,
generated by each oriented critical point. -/
theorem floerDifferential_eq_zero_of_gaugeRel {β : Form}
    (hβ : β ∈ criticalSet Γ.complement a.tame.metric A₀ a.tame.perturbation)
    (h : ∀ γ ∈ criticalSet Γ.complement a.tame.metric A₀ a.tame.perturbation,
      GaugeAnalysis.InstantonChain.GaugeRel Γ.complement β γ) :
    floerDifferential a J = 0 ∧
      ∃ e : ChainGroup a J ≃+ ℤ, ∀ p : OrientedCritical a J, IsUnit (e (chainOf a J p)) := by
  obtain ⟨e, he⟩ := exists_chainGroup_equiv_classes (a := a) (J := J)
  let s : CriticalClasses a := Quot.mk _ ⟨β, hβ⟩
  have hs : ∀ t, s = t := Quot.ind fun γ => Quot.sound (h γ.1 γ.2)
  have : Subsingleton (CriticalClasses a) := ⟨fun t u => (hs t).symm.trans (hs u)⟩
  let e' : ChainGroup a J ≃+ ℤ := e.trans (Finsupp.uniqueLinearEquiv ℤ ℤ s).toAddEquiv
  refine ⟨eq_zero_of_equiv_int _ e' (floerDifferential_floerDifferential a J), e', fun p => ?_⟩
  obtain ⟨σ, hσ, hp⟩ := he p
  have h1 : e' (chainOf a J p) = σ := by
    show e (chainOf a J p) s = σ
    rw [hp, hs (classOf a J p), Finsupp.single_eq_same]
  exact h1 ▸ hσ

/-- The differential of the complex of `Γ` is the sum of the homomorphisms of the orbits of
trajectories, when only those of a finite set are not zero. -/
theorem floerDifferential_eq_sum (s : Finset (Set (ℝ → Form)))
    (h : ∀ O ∉ s, trajectoryHom Γ.complement a.tame.metric A₀ a.tame.perturbation
      (unitField a.tame.metric J.toFun) a.tame.basepoint O = 0) :
    floerDifferential a J = ∑ O ∈ s, trajectoryHom Γ.complement a.tame.metric A₀ a.tame.perturbation
      (unitField a.tame.metric J.toFun) a.tame.basepoint O :=
  boundary_eq_sum s h

/-- Every critical point has an orientation, whose chain is not zero: no class of critical points is
missing in the chain group. -/
theorem exists_chainOf_ne_zero {β : Form}
    (hβ : β ∈ criticalSet Γ.complement a.tame.metric A₀ a.tame.perturbation) :
    ∃ p : OrientedCritical a J, p.1.1 = β ∧ chainOf a J p ≠ 0 := by
  obtain ⟨C, -, cls, σ₀, σ, ε, k, h, -⟩ := (isTame_tame a).1.exists_isCountedBy ⟨_, hβ⟩ J
  obtain ⟨o, ho⟩ := h.exists_base
  obtain ⟨u, hu⟩ := h.exists_isFraming hβ
  exact ⟨⟨(β, o, u), hβ.1, hβ.2, ho, hu⟩, rfl, (chainOf_ne_zero _).1⟩

/-- The differential of an oriented critical point `p` is the finite sum over the orbits of the
trajectories of index one that leave the class of `p`: each orbit counts once, with the sign of its
trajectory for orientations of the ends of which the first has the chain of `p`. -/
theorem differential_eq_sum_orbits (p : OrientedCritical a J) :
    ∃ (s : Finset (Set (ℝ → Form))) (r q : Set (ℝ → Form) → OrientedCritical a J)
      (δ : Set (ℝ → Form) → ℤ),
      (∀ O ∈ s, chainOf a J (r O) = chainOf a J p ∧
        ∃ A, IsSignedTrajectory a J (r O) (q O) A (δ O) ∧ O = trajectoryOrbit Γ.complement A) ∧
      (∀ (r' q' : OrientedCritical a J) (A : ℝ → Form) (δ' : ℤ),
        GaugeAnalysis.InstantonChain.GaugeRel Γ.complement p.1.1 r'.1.1 →
          IsSignedTrajectory a J r' q' A δ' → trajectoryOrbit Γ.complement A ∈ s) ∧
      differential a J (chainOf a J p) = ∑ O ∈ s, δ O • chainOf a J (q O) := by
  classical
  obtain ⟨C, _, cls, σ₀, σ, ε, k, h, hn⟩ :=
    (isTame_tame a).1.exists_isCountedBy ⟨_, p.mem_criticalSet⟩ J
  obtain ⟨e, he⟩ := h.exists_equiv
  have hG := fun x (hx : x ∈ Γ.complement) => GaugeAnalysis.InstantonChain.posDef_metric a.tame hx
  have hS := Set.finite_iUnion fun t => hn.finite (cls p.1.1) t
  have key : ∀ O, (∃ t, O ∈ isolatedOrbits Γ.complement a.tame.metric A₀ a.tame.perturbation cls
      (cls p.1.1) t) → ∃ (r q : OrientedCritical a J) (δ : ℤ), chainOf a J r = chainOf a J p ∧
        (∃ A, IsSignedTrajectory a J r q A δ ∧ O = trajectoryOrbit Γ.complement A) ∧
        orbitHom a J O (chainOf a J p) = δ • chainOf a J q := by
    rintro O ⟨t, hO⟩
    have hε := hn.isUnit hO
    obtain ⟨α, β, A, hi, rfl⟩ := id hO
    obtain ⟨g, hg, hgA⟩ := (h.cls_eq_iff p.mem_criticalSet hi.1).1 hi.2.2.1.symm
    obtain ⟨ho, hσ⟩ := h.transport p.mem_criticalSet hi.1 hg hgA p.2.2.2.2
    obtain ⟨u, hu⟩ := h.exists_isFraming hi.2.1
    let r : OrientedCritical a J :=
      ⟨(α, p.1.2.1, p.1.2.2.transport (gaugeConj g) (gaugeConj g⁻¹)), hi.1.1, hi.1.2, p.2.2.2.1, ho⟩
    let q : OrientedCritical a J := ⟨(β, p.1.2.1, u), hi.2.1.1, hi.2.1.2, p.2.2.2.1, hu⟩
    have hr : IsGaugeImage a J p r := ⟨g, hg, hgA, rfl, rfl⟩
    refine ⟨r, q, _, (chainOf_eq_of_isGaugeImage hr).symm,
      ⟨A, ⟨hi.2.2.2.2.1, hi.2.2.2.2.2, rfl, (hn.isTrajectorySign_iff hi ho hu).2 rfl,
        ((h.isUnit hi.1 ho).mul (h.isUnit hi.2.1 hu)).mul hε⟩, rfl⟩,
      e.injective (Finsupp.ext fun t' => ?_)⟩
    have hq := Int.isUnit_mul_self (h.isUnit hi.2.1 hu)
    rw [map_zsmul, he, h.trajectoryHom_apply hn hG he, Finsupp.smul_single, smul_eq_mul,
      Finsupp.single_apply]
    by_cases ht : cls q.1.1 = t'
    · rw [if_pos ht, if_pos ⟨α, β, A, ⟨hi.1, hi.2.1, hi.2.2.1, ht, hi.2.2.2.2⟩, rfl⟩, hσ,
        Generator.sign, Generator.sign]
      linear_combination (-σ p.1.1 p.1.2.2 * σ₀ p.1.2.1 * ε (trajectoryOrbit Γ.complement A)) * hq
    · rw [if_neg ht, if_neg]
      rintro ⟨α', β', A', hi', hO'⟩
      exact ht ((h.cls_eq_of_trajectoryOrbit_eq hG hi.1 hi.2.1 hi'.1 hi'.2.1 hi.2.2.2.2.1
        hi'.2.2.2.2.1 hO').2.trans hi'.2.2.2.1)
  have : Nonempty (OrientedCritical a J) := ⟨p⟩
  choose! r q δ h1 h2 h3 using key
  have hf := finite_orbitHom_ne_zero a J
  refine ⟨hS.toFinset, r, q, δ, fun O hO => ?_, fun r' q' A δ' hr hA => ?_, ?_⟩
  · have hO' := Set.mem_iUnion.1 (hS.mem_toFinset.1 hO)
    exact ⟨h1 O hO', h2 O hO'⟩
  · exact hS.mem_toFinset.2 (Set.mem_iUnion.2 ⟨cls q'.1.1, r'.1.1, q'.1.1, A,
      ⟨r'.mem_criticalSet, q'.mem_criticalSet,
        ((h.cls_eq_iff p.mem_criticalSet r'.mem_criticalSet).2 hr).symm, rfl, hA.1, hA.2.1⟩, rfl⟩)
  · have h4 := floerDifferential_eq_sum a J (hS.toFinset ∪ hf.toFinset) fun O hO => by
      simp only [Finset.mem_union, Set.Finite.mem_toFinset, not_or] at hO
      exact not_not.1 hO.2
    rw [show differential a J = _ from h4, AddMonoidHom.finsetSum_apply]
    refine (Finset.sum_subset Finset.subset_union_left fun O _ hO => ?_).symm.trans
      (Finset.sum_congr rfl fun O hO => h3 O (Set.mem_iUnion.1 (hS.mem_toFinset.1 hO)))
    refine e.injective (Finsupp.ext fun t => ?_)
    rw [h.trajectoryHom_apply hn hG he, if_neg, map_zero, Finsupp.zero_apply]
    exact fun h5 => hO (hS.mem_toFinset.2 (Set.mem_iUnion.2 ⟨t, h5⟩))

/-- The differential of the complex of `Γ` counts trajectories: one orbit that carries the
oriented critical point `p` to the chain `x` and is the only one gives `∂ p = x`; two orbits
that carry it to `x` give `2 x`, and two that carry it to opposite chains give zero. -/
theorem floerDifferential_two_orbits {O O' : Set (ℝ → Form)} (hne : O ≠ O')
    (h : ∀ P, P ≠ O → P ≠ O' → orbitHom a J P = 0)
    (p : OrientedCritical a J) {x y : ChainGroup a J}
    (hx : orbitHom a J O (chainOf a J p) = x) (hy : orbitHom a J O' (chainOf a J p) = y) :
    differential a J (chainOf a J p) = x + y ∧
      (y = x → differential a J (chainOf a J p) = 2 • x) ∧
      (y = -x → differential a J (chainOf a J p) = 0) :=
  boundary_two_orbits hne h p hx hy

/-- The sign rule of the differential: when one trajectory `A` of index one leaves the oriented
critical point `p` for `q`, with the sign `σ` for their orientations, its orbit carries `p` to
`σ q` only and no other orbit carries `p`, the differential of `p` is `σ q`. -/
theorem floerDifferential_single_trajectory {p q : OrientedCritical a J} {A : ℝ → Form} {σ : ℤ}
    (h : IsSignedTrajectory a J p q A σ)
    (hone : IsOnlyTrajectory a J p A (σ • chainOf a J q)) :
    differential a J (chainOf a J p) = σ • chainOf a J q := by
  obtain ⟨hA, hb, hθ, hσ, hu⟩ := h
  obtain ⟨honly, hfin⟩ := hone
  classical
  have hc : Carries Γ.complement a.tame.metric A₀ a.tame.perturbation
    (unitField a.tame.metric J.toFun)
      a.tame.basepoint (trajectoryOrbit Γ.complement A) (chainOf a J p) (σ • chainOf a J q) :=
    ⟨p, q, A, σ, 1, rfl, hA, hb, hθ, hσ, hu, isUnit_one, (one_zsmul _).symm, by rw [one_mul]⟩
  have h := floerDifferential_eq_sum a J (insert (trajectoryOrbit Γ.complement A) hfin.toFinset)
    fun O hO => by
      simp only [Finset.mem_insert, Set.Finite.mem_toFinset, Set.mem_ofPred_eq, not_or,
        not_not] at hO
      exact hO.2
  rw [show differential a J = _ from h, AddMonoidHom.finsetSum_apply,
    Finset.sum_eq_single (trajectoryOrbit Γ.complement A)]
  · exact (trajectoryHom_eq hc fun y hy => (honly _ y hy).2).1
  · intro O _ hO
    rw [trajectoryHom_mk_single]
    exact trajectoryImage_eq_zero fun x hx => hO (honly O x hx).1
  · exact fun h => absurd (Finset.mem_insert_self _ _) h

/-- The differential of the complex of `Γ` is zero when no trajectory between critical points has
index one. -/
theorem floerDifferential_eq_zero (h : NoTrajectoryOfIndexOne a J) :
    differential a J = 0 :=
  boundary_eq_zero h

/-- The Floer homology of a link with an arc does not depend on the auxiliary data, the model
connection and the vector field. -/
theorem nonempty_floerHomology_equiv {A₀' : Form} (a' : AuxData Γ A₀') (J' : TangentField Γ.link) :
    Nonempty (homologyOf a J ≃+ homologyOf a' J') :=
  nonempty_homologyOfBoundary_floerDifferential_equiv a a' J J'

/-- For tame data nothing is chosen: the Floer homology is that of the complex of these data. -/
theorem floerHomology_of_isTame (h : IsTame Γ.complement a.metric A₀ a.perturbation) :
    homologyOf a J = homologyOfBoundary (boundary Γ.complement a.metric A₀ a.perturbation
      (unitField a.metric J.toFun) a.basepoint) :=
  congrArg (fun b : AuxData Γ A₀ => homologyOfBoundary (boundary Γ.complement b.metric A₀
    b.perturbation (unitField b.metric J.toFun) b.basepoint)) (AuxData.tame_eq h)

/-- When the differential is zero, the Floer homology is the chain group, the sum of one
infinite cyclic group for each class of critical points. -/
theorem nonempty_floerHomology_equiv_chain (h : differential a J = 0) :
    Nonempty (homologyOf a J ≃+ ChainGroup a J) := by
  show Nonempty (homologyOfBoundary (differential a J) ≃+ ChainGroup a J)
  rw [h]
  exact nonempty_homologyOfBoundary_zero_equiv

/-- Without critical points the Floer homology is zero. -/
theorem subsingleton_floerHomology
    (h : criticalSet Γ.complement a.tame.metric A₀ a.tame.perturbation = ∅) :
    Subsingleton (homologyOf a J) := by
  have hc := subsingleton_chain Γ.complement a.tame.metric A₀ a.tame.perturbation
    (unitField a.tame.metric J.toFun) a.tame.basepoint h
  exact subsingleton_homologyOfBoundary _

/-- The Floer homology does not change when the vector field is multiplied by a positive
constant: only the direction of the field is used. -/
theorem floerHomology_scale (r : ℝ) (hr : 0 < r) :
    homologyOf a (TangentFieldSanity.scale J r hr.ne') = homologyOf a J := by
  have e : unitField a.tame.metric (TangentFieldSanity.scale J r hr.ne').toFun =
      unitField a.tame.metric J.toFun :=
    by
    rw [TangentFieldSanity.scale_toFun]
    exact funext fun b => funext fun x => unitField_smul a.tame.metric J.toFun r hr b x
  have key : ∀ v v' : Fin 3 → ℍ[ℝ] → ℝ, v = v' →
      homologyOfBoundary (boundary Γ.complement a.tame.metric A₀ a.tame.perturbation v
        a.tame.basepoint) =
        homologyOfBoundary
          (boundary Γ.complement a.tame.metric A₀ a.tame.perturbation v' a.tame.basepoint) := by
    rintro v _ rfl
    rfl
  exact key _ _ e

/-- The generators of the chain group do not depend on a choice of gradient: a connection of the
configuration space is the critical point of a generator, whose chain is not zero, only when it
solves `F + ν = 0` for every 2-form `ν` that represents the derivative of the perturbation there,
and there is exactly one, the form `variation`. -/
theorem curvature_add_variation_of_floerChain (p : OrientedCritical a J) :
    chainOf a J p ≠ 0 ∧ (∃ ν, IsVariation Γ.complement a.tame.perturbation p.1.1 ν) ∧
      (∀ ν, IsVariation Γ.complement a.tame.perturbation p.1.1 ν →
        variation Γ.complement a.tame.perturbation p.1.1 = ν) ∧
      ∀ ν, IsVariation Γ.complement a.tame.perturbation p.1.1 ν → ∀ c, ∀ x ∈ Γ.complement,
        curvatureForm p.1.1 c x + ν c x = 0 :=
  ⟨(chainOf_ne_zero p).1, ⟨_, HomologySanity.isVariation_variation a.tame p.2.1⟩,
    fun _ hν => a.tame.variation_eq hν, fun _ hν c _ hx =>
    generator_curvature_add_variation _ _ _ _ _ _ Γ.isClosed_singularSet.isOpen_compl
      Γ.complement_eq_inter p hν c hx⟩

/-- The orientations of the chain group are those of the field of length one that is a positive
multiple of `J` outside the link and the arc. -/
theorem floerChain_unit_field :
    ∃ u : Fin 3 → ℍ[ℝ] → ℝ,
      (∀ x ∈ Γ.complement, ∑ b, ∑ c, a.tame.metric x b c * u b x * u c x = 1 ∧
        ∃ r : ℝ, 0 < r ∧ ∀ b, u b x = r * J.toFun b x) ∧
      FloerChain a J = Chain Γ.complement a.tame.metric A₀ a.tame.perturbation u a.tame.basepoint :=
        by
  refine ⟨unitField a.tame.metric J.toFun, fun x hx => ⟨unitField_length_of_auxData a.tame J hx,
    ?_⟩, rfl⟩
  refine ⟨(Real.sqrt (∑ b, ∑ c, a.tame.metric x b c * J.toFun b x * J.toFun c x))⁻¹,
    inv_pos.2 (Real.sqrt_pos.2 (HomologySanity.metric_pos a.tame hx fun h => ?_)),
    fun b => by rw [unitField, div_eq_inv_mul]⟩
  obtain ⟨b, hb⟩ := J.exists_ne_zero x hx.1
  exact hb (congrFun h b)

/-- The differential does not depend on a choice of gradient: every orbit that carries a chain
is that of a path `A` with `* ∂A/∂t + F_A + ν = 0` for every 2-form `ν` that represents the
derivative of the perturbation at `A(t)`, a form that exists. -/
theorem flowEquation_of_carries_floerDifferential {O : Set (ℝ → Form)} {c x : ChainGroup a J}
    (h : Carries Γ.complement a.tame.metric A₀ a.tame.perturbation (unitField a.tame.metric J.toFun)
      a.tame.basepoint O c x) :
    ∃ A : ℝ → Form, O = trajectoryOrbit Γ.complement A ∧
      ∀ t : ℝ, (∃ ν, IsVariation Γ.complement a.tame.perturbation (A t) ν) ∧
        ∀ ν, IsVariation Γ.complement a.tame.perturbation (A t) ν → ∀ b, ∀ y ∈ Γ.complement,
          starOne a.tame.metric (fun e z => deriv (fun s => A s e z) t) b y +
            curvatureForm (A t) b y + ν b y = 0 := by
  obtain ⟨p, q, A, σ, τ, hO, hA, -⟩ := h
  refine ⟨A, hO, fun t => ⟨⟨_, HomologySanity.isVariation_variation a.tame (hA.2.2.1 t)⟩,
    fun ν hν b y hy => ?_⟩⟩
  rw [← HomologySanity.variation_eq_of_isVariation a.tame hν]
  exact hA.1 t b y hy

/-- The differential follows the downward flow from `β₁` to `β₀`: what an orbit carries is the
chain of the critical point at `-∞`, to plus or minus the chain of the critical point at `+∞`. -/
theorem ends_of_carries_floerDifferential {O : Set (ℝ → Form)} {c x : ChainGroup a J}
    (h : Carries Γ.complement a.tame.metric A₀ a.tame.perturbation (unitField a.tame.metric J.toFun)
      a.tame.basepoint O c x) :
    ∃ (p q : OrientedCritical a J) (A : ℝ → Form) (σ τ : ℤ), IsUnit σ ∧ IsUnit τ ∧
      O = trajectoryOrbit Γ.complement A ∧ c = τ • chainOf a J p ∧ x = σ • chainOf a J q ∧
      ∀ b, ∀ y ∈ Γ.complement, Filter.Tendsto (fun t => A t b y) Filter.atBot (nhds (p.1.1 b y)) ∧
        Filter.Tendsto (fun t => A t b y) Filter.atTop (nhds (q.1.1 b y)) := by
  obtain ⟨p, q, A, σ, τ, hO, hA, -, -, -, hσ, hτ, hc, hx⟩ := h
  exact ⟨p, q, A, τ * σ, τ, hτ.mul hσ, hτ, hO, hc, hx, fun b y hy =>
    GaugeAnalysis.InstantonChain.tendsto_ends hA b hy
      (GaugeAnalysis.InstantonChain.posDef_metric a.tame hy)⟩

end Homology

/-! ### The reduced and the unreduced group -/

variable {n : ℕ} {K : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n} {A₀ : Form}

section Reduced

variable {i : Fin n} {t : ℝ} {v : TangentSpace (𝓡 3) (K i t)} (D : MeridianDisk K i t v)
  (a : AuxData D.arcLink A₀) (J : TangentField D.arcLink.link)

/-- The class in the reduced group of an oriented critical point of the complex of `K♮` that is
a cycle. -/
noncomputable def reducedClass (p : OrientedCritical a J)
    (hp : differential a J (chainOf a J p) = 0) : reducedHomology D a J :=
  cycleClass (differential a J) ⟨chainOf a J p, hp⟩

/-- Gauge equivalent oriented critical points of the complex of `K♮` have the same class in the
reduced group: its generators are the critical points up to gauge. -/
theorem reducedClass_eq_of_isGaugeImage {p q : OrientedCritical a J}
    (hp : differential a J (chainOf a J p) = 0) (hq : differential a J (chainOf a J q) = 0)
    (h : IsGaugeImage a J p q) : reducedClass D a J p hp = reducedClass D a J q hq :=
  congrArg (cycleClass (differential a J)) (Subtype.ext (chainOf_eq_of_isGaugeImage h))

/-- Reversing the orientation of a critical point of the complex of `K♮` changes the sign of
its class in the reduced group: a critical point gives one infinite cyclic group, with its two
orientations as generators. -/
theorem reducedClass_eq_neg_of_isReversal {p q : OrientedCritical a J}
    (hp : differential a J (chainOf a J p) = 0) (hq : differential a J (chainOf a J q) = 0)
    (h : IsReversal a J p q) : reducedClass D a J q hq = -reducedClass D a J p hp := by
  show cycleClass (differential a J) ⟨chainOf a J q, hq⟩ =
    -cycleClass (differential a J) ⟨chainOf a J p, hp⟩
  rw [← map_neg]
  exact congrArg (cycleClass (differential a J)) (Subtype.ext (chainOf_eq_neg_of_isReversal h))

/-- When the differential of `p` is `k` times `q`, `k` times the class of `q` is zero in the
reduced group. -/
theorem reducedClass_zsmul_eq_zero (p q : OrientedCritical a J)
    (hq : differential a J (chainOf a J q) = 0) (k : ℤ)
    (h : differential a J (chainOf a J p) = k • chainOf a J q) :
    k • reducedClass D a J q hq = 0 :=
  zsmul_cycleClass_eq_zero _ _ k _ h

/-- The reduced group is the group of cycles of the differential of the complex of `K♮` modulo
the boundaries. -/
theorem exists_cycles_surjective_reducedHomology :
    ∃ π : (differential a J).ker →+ reducedHomology D a J, Function.Surjective π ∧
      ∀ z, π z = 0 ↔ (z : ChainGroup a J) ∈ (differential a J).range :=
  exists_cycles_surjective _

/-- The reduced group is formed with singular bundle data: its model connection is flat near
`K♮ ∪ ω`, with holonomy of trace zero around `K♮` and `-1` around the radius `ω`. -/
theorem isSingularModel_of_reducedHomology (a : AuxData D.arcLink A₀) :
    IsSingularModel D.arcLink A₀ :=
  a.isSingularModel

/-- Without critical points the reduced group is the zero group. -/
theorem subsingleton_reducedHomology
    (h : criticalSet D.arcLink.complement a.tame.metric A₀ a.tame.perturbation = ∅) :
    Subsingleton (reducedHomology D a J) :=
  subsingleton_floerHomology a J h

/-- For tame data, which are those of the source, nothing is chosen: the reduced group is the
homology of the complex of these data. -/
theorem reducedHomology_of_isTame (h : IsTame D.arcLink.complement a.metric A₀ a.perturbation) :
    reducedHomology D a J = homologyOfBoundary (boundary D.arcLink.complement a.metric A₀
      a.perturbation (unitField a.metric J.toFun) a.basepoint) :=
  floerHomology_of_isTame a J h

/-- When the differential is zero, the reduced group is the chain group of the complex of
`K♮`. -/
theorem nonempty_reducedHomology_equiv_chain (h : differential a J = 0) :
    Nonempty (reducedHomology D a J ≃+ ChainGroup a J) :=
  nonempty_floerHomology_equiv_chain a J h

/-- The reduced group does not change when the vector field is multiplied by a positive
constant. -/
theorem reducedHomology_scale (r : ℝ) (hr : 0 < r) :
    reducedHomology D a (TangentFieldSanity.scale J r hr.ne') = reducedHomology D a J :=
  floerHomology_scale a J r hr

/-- The vector field of the reduced group is tangent to `K` along `K` and to the boundary circle
of the meridian disk, and only its direction enters: the group is formed on the link
`K♮ = K ⊔ L`. -/
theorem reducedHomology_field_tangent (j : Fin n) (s : ℝ) :
    (∀ (r : ℝ) (hr : 0 < r),
      reducedHomology D a (TangentFieldSanity.scale J r hr.ne') = reducedHomology D a J) ∧
    (∃ c : ℝ, c ≠ 0 ∧ J.vector (toQuaternion (K j s)) =
        c • toQuaternion (deriv (fun u => (K j u : EuclideanSpace ℝ (Fin 4))) s)) ∧
      ∃ c : ℝ, c ≠ 0 ∧ J.vector (toQuaternion (D.circle 0 s)) =
        c • toQuaternion (deriv (fun u => (D.circle 0 u : EuclideanSpace ℝ (Fin 4))) s) := by
  have h1 := TangentFieldSanity.exists_vector_eq_smul J j.castSucc s
  have h2 := TangentFieldSanity.exists_vector_eq_smul J (Fin.last n) s
  rw [MeridianDisk.arcLink_link_castSucc] at h1
  rw [MeridianDisk.arcLink_link_last] at h2
  exact ⟨reducedHomology_scale D a J, h1, h2⟩

end Reduced

section Unreduced

variable (B : HopfBall K) (a : AuxData B.arcLink A₀) (J : TangentField B.arcLink.link)

/-- The class in the unreduced group of an oriented critical point of the complex of `K♯` that
is a cycle. -/
noncomputable def unreducedClass (p : OrientedCritical a J)
    (hp : differential a J (chainOf a J p) = 0) : unreducedHomology B a J :=
  cycleClass (differential a J) ⟨chainOf a J p, hp⟩

/-- The unreduced group of `K` is the reduced group of `K ⊔ U`, for the meridian disk of `U` in
the ball and the same auxiliary data and vector field. -/
theorem unreducedHomology_eq_reducedHomology :
    unreducedHomology B a J = reducedHomology B.meridianDisk a J :=
  rfl

/-- Gauge equivalent oriented critical points of the complex of `K♯` have the same class in the
unreduced group. -/
theorem unreducedClass_eq_of_isGaugeImage {p q : OrientedCritical a J}
    (hp : differential a J (chainOf a J p) = 0) (hq : differential a J (chainOf a J q) = 0)
    (h : IsGaugeImage a J p q) : unreducedClass B a J p hp = unreducedClass B a J q hq :=
  reducedClass_eq_of_isGaugeImage B.meridianDisk a J hp hq h

/-- Reversing the orientation of a critical point of the complex of `K♯` changes the sign of
its class in the unreduced group. -/
theorem unreducedClass_eq_neg_of_isReversal {p q : OrientedCritical a J}
    (hp : differential a J (chainOf a J p) = 0) (hq : differential a J (chainOf a J q) = 0)
    (h : IsReversal a J p q) : unreducedClass B a J q hq = -unreducedClass B a J p hp :=
  reducedClass_eq_neg_of_isReversal B.meridianDisk a J hp hq h

/-- When the differential of `p` is `k` times `q`, `k` times the class of `q` is zero in the
unreduced group. -/
theorem unreducedClass_zsmul_eq_zero (p q : OrientedCritical a J)
    (hq : differential a J (chainOf a J q) = 0) (k : ℤ)
    (h : differential a J (chainOf a J p) = k • chainOf a J q) :
    k • unreducedClass B a J q hq = 0 :=
  reducedClass_zsmul_eq_zero B.meridianDisk a J p q hq k h

/-- The unreduced group is the group of cycles of the differential of the complex of `K♯` modulo
the boundaries. -/
theorem exists_cycles_surjective_unreducedHomology :
    ∃ π : (differential a J).ker →+ unreducedHomology B a J, Function.Surjective π ∧
      ∀ z, π z = 0 ↔ (z : ChainGroup a J) ∈ (differential a J).range :=
  exists_cycles_surjective _

/-- Without critical points the unreduced group is the zero group. -/
theorem subsingleton_unreducedHomology
    (h : criticalSet B.arcLink.complement a.tame.metric A₀ a.tame.perturbation = ∅) :
    Subsingleton (unreducedHomology B a J) :=
  subsingleton_floerHomology a J h

/-- For tame data the unreduced group is the homology of the complex of these data. -/
theorem unreducedHomology_of_isTame (h : IsTame B.arcLink.complement a.metric A₀ a.perturbation) :
    unreducedHomology B a J = homologyOfBoundary (boundary B.arcLink.complement a.metric A₀
      a.perturbation (unitField a.metric J.toFun) a.basepoint) :=
  floerHomology_of_isTame a J h

/-- When the differential is zero, the unreduced group is the chain group of the complex of
`K♯`. -/
theorem nonempty_unreducedHomology_equiv_chain (h : differential a J = 0) :
    Nonempty (unreducedHomology B a J ≃+ ChainGroup a J) :=
  nonempty_floerHomology_equiv_chain a J h

/-- The unreduced group does not change when the vector field is multiplied by a positive
constant. -/
theorem unreducedHomology_scale (r : ℝ) (hr : 0 < r) :
    unreducedHomology B a (TangentFieldSanity.scale J r hr.ne') = unreducedHomology B a J :=
  floerHomology_scale a J r hr

end Unreduced

/-! ### The reduced group of the unknot -/

section Unknot

/-- The complex of the unknot: there are auxiliary data with one critical point up to gauge, for
which the chain group is infinite cyclic, generated by each oriented critical point, and the
differential is zero. -/
theorem exists_floerChain_unknot : ∃ a : AuxData greatDisk.arcLink hopfModel,
    a.metric = coneMetric hopfFn ∧
      hopfModel ∈ criticalSet greatDisk.arcLink.complement a.metric hopfModel a.perturbation ∧
      ∀ J, floerDifferential a J = 0 ∧
        ∃ e : FloerChain a J ≃+ ℤ, ∀ p : OrientedCritical a J, IsUnit (e (chainOf a J p)) := by
  obtain ⟨a, hG, -, ha, hβ, h⟩ := FurtherNotions.HopfInstanton.exists_auxData_greatDisk
  refine ⟨a, hG, hβ, fun J => ?_⟩
  rw [← AuxData.tame_eq ha] at hβ h
  exact floerDifferential_eq_zero_of_gaugeRel hβ h

/-- The reduced group of the unknot: for the hemisphere disk at `(1, 0, 0, 0)` the link `K♮` is the
Hopf link of two great circles, its arc is a quarter circle between them, and the group is infinite
cyclic, `I♮(U) = ℤ`. -/
theorem reducedHomology_unknot :
    greatDisk.arcLink.link = greatHopf.link ∧
      (∀ s, greatDisk.arcLink.arcCoe s = greatHopf.arcCoe (radiusParam s)) ∧
      ∃ a : AuxData greatDisk.arcLink hopfModel, a.metric = coneMetric hopfFn ∧
        ∀ J, Nonempty (reducedHomology greatDisk a J ≃+ ℤ) := by
  obtain ⟨a, hG, -, h⟩ := exists_floerChain_unknot
  refine ⟨greatDisk_arcLink_link, greatDisk_arcCoe, a, hG, fun J => ?_⟩
  obtain ⟨h0, e, -⟩ := h J
  exact (nonempty_reducedHomology_equiv_chain greatDisk a J h0).map (·.trans e)

end Unknot

/-! ### A computed complex -/

/-- An example of a complex: for two unlinked circles with an arc between them, auxiliary data
and a tangent field exist, and with them the Floer complex has no chains, its differential is
zero and so is `I^ω(S³, K)`: a bundle with this `w₂` has no flat connection. -/
theorem exists_floerComplex_split :
    ∃ (a : AuxData splitArcLink splitModel) (J : TangentField splitArcLink.link),
      Subsingleton (FloerChain a J) ∧ floerDifferential a J = 0 ∧
        Subsingleton (FloerHomology ⟨splitModel, a.isSingularModel⟩ a J) := by
  obtain ⟨a, -, h0, he⟩ := HomologySanity.exists_auxData_split
  refine ⟨a, splitField, ?_⟩
  rw [← tame_eq_of_perturbation_eq_zero h0] at he
  have : Subsingleton (FloerChain a splitField) := subsingleton_chain _ _ _ _ _ _ he
  exact ⟨this, AddMonoidHom.ext fun _ => Subsingleton.elim _ _,
    subsingleton_homologyOfBoundary _⟩

/-- The chains are those of the complement of the link and the arc: for the two unlinked circles
with an arc there are none, although over the empty set the chain group would be `ℤ`. -/
theorem exists_subsingleton_floerChain_split :
    ∃ (a : AuxData splitArcLink splitModel) (J : TangentField splitArcLink.link),
      Subsingleton (FloerChain a J) := by
  obtain ⟨a, J, h, -⟩ := exists_floerComplex_split
  exact ⟨a, J, h⟩

/-! ### The gradient of the perturbation and complexes with one or two critical points -/

section Computations

variable {n : ℕ} {Γ : ArcLink (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n} {A₀ : Form}
  (a : AuxData Γ A₀) (J : TangentField Γ.link)

/-- The gradient of the perturbation that enters the critical points, the Hessians, the
trajectories and with them the differential and the homology is unique: two 2-forms that
represent the derivative at a connection are equal, and `variation` is this form. -/
theorem gradient_unique {B ν ν' : Form} (h : IsVariation Γ.complement a.tame.perturbation B ν)
    (h' : IsVariation Γ.complement a.tame.perturbation B ν') :
    ν = ν' ∧ variation Γ.complement a.tame.perturbation B = ν :=
  ⟨(a.tame.variation_eq h).symm.trans (a.tame.variation_eq h'), a.tame.variation_eq h⟩

variable {a J}

/-- In the coordinates `e` in which `p` is `(0, 1)` and `q` is `(1, 0)`, a differential that
carries `p` to `k q` and `q` to zero is `(x, y) ↦ (k y, 0)`. -/
theorem differential_conj_shift (e : ChainGroup a J ≃+ ℤ × ℤ) {p q : OrientedCritical a J}
    (hp : e (chainOf a J p) = (0, 1)) (hq : e (chainOf a J q) = (1, 0)) {k : ℤ}
    (hdp : differential a J (chainOf a J p) = k • chainOf a J q)
    (hdq : differential a J (chainOf a J q) = 0) (z : ChainGroup a J) :
    e (differential a J z) = shift k (e z) := by
  have hz : z = (e z).1 • chainOf a J q + (e z).2 • chainOf a J p := by
    apply e.injective
    rw [map_add, map_zsmul, map_zsmul, hp, hq]
    simp
  conv_lhs => rw [hz]
  rw [map_add, map_zsmul, map_zsmul, hdp, hdq, map_add, map_zsmul, map_zsmul, map_zsmul, map_zero,
    hq, shift_apply]
  simp

/-- Two classes of critical points and one trajectory of index one between them, whose sign is
`σ`: the homology of the complex is zero. -/
theorem subsingleton_floerHomology_one_trajectory (e : ChainGroup a J ≃+ ℤ × ℤ)
    {p q : OrientedCritical a J} (hp : e (chainOf a J p) = (0, 1))
    (hq : e (chainOf a J q) = (1, 0)) {σ : ℤ} (hσ : IsUnit σ)
    (hdp : differential a J (chainOf a J p) = σ • chainOf a J q)
    (hdq : differential a J (chainOf a J q) = 0) :
    Subsingleton (homologyOf a J) := by
  obtain ⟨π, hπ, hker⟩ := exists_cycles_surjective (differential a J)
  have hconj := differential_conj_shift e hp hq hdp hdq
  have key : ∀ w, π w = 0 := by
    intro w
    rw [hker]
    have hw : shift σ (e (w : ChainGroup a J)) = 0 := by
      rw [← hconj, show differential a J (w : ChainGroup a J) = 0 from w.2, map_zero]
    rw [shift_apply] at hw
    have h2 : (e (w : ChainGroup a J)).2 = 0 := by
      have h1 : (e (w : ChainGroup a J)).2 * σ = 0 := congrArg Prod.fst hw
      exact (mul_eq_zero.1 h1).resolve_right hσ.ne_zero
    refine ⟨e.symm (0, σ * (e (w : ChainGroup a J)).1), e.injective ?_⟩
    rw [hconj, e.apply_symm_apply, shift_apply]
    refine Prod.ext ?_ h2.symm
    show σ * (e (w : ChainGroup a J)).1 * σ = _
    rw [mul_right_comm, Int.isUnit_mul_self hσ, one_mul]
  exact ⟨fun x y => by
    obtain ⟨v, rfl⟩ := hπ x
    obtain ⟨w, rfl⟩ := hπ y
    exact (key v).trans (key w).symm⟩

/-- Two classes of critical points and two trajectories of index one from `p` to `q` with the
same sign, so that `∂ p = 2 q`: the class of `q` is not zero and its double is zero, so the
homology has torsion. -/
theorem exists_torsion_floerHomology_two_trajectories (e : ChainGroup a J ≃+ ℤ × ℤ)
    {p q : OrientedCritical a J} (hp : e (chainOf a J p) = (0, 1))
    (hq : e (chainOf a J q) = (1, 0))
    (hdp : differential a J (chainOf a J p) = (2 : ℤ) • chainOf a J q)
    (hdq : differential a J (chainOf a J q) = 0) :
    ∃ z : homologyOf a J, z ≠ 0 ∧ z + z = 0 := by
  have hconj := differential_conj_shift e hp hq hdp hdq
  refine ⟨cycleClass (differential a J) ⟨chainOf a J q, hdq⟩, fun h => ?_, ?_⟩
  · obtain ⟨x, hx⟩ := AddSubgroup.mem_addSubgroupOf.1 ((QuotientAddGroup.eq_zero_iff _).1 h)
    have hx' : shift 2 (e x) = (1, 0) := by rw [← hconj, hx, hq]
    rw [shift_apply] at hx'
    have h1 : (e x).2 * 2 = 1 := congrArg Prod.fst hx'
    omega
  · exact (two_zsmul _).symm.trans (zsmul_cycleClass_eq_zero (differential a J) _ 2 _ hdp)

/-- One class of critical points: the homology is infinite cyclic. -/
theorem nonempty_floerHomology_equiv_int {β : Form}
    (hβ : β ∈ criticalSet Γ.complement a.tame.metric A₀ a.tame.perturbation)
    (h : ∀ γ ∈ criticalSet Γ.complement a.tame.metric A₀ a.tame.perturbation,
      GaugeAnalysis.InstantonChain.GaugeRel Γ.complement β γ) : Nonempty (homologyOf a J ≃+ ℤ) := by
  obtain ⟨h0, e, -⟩ := floerDifferential_eq_zero_of_gaugeRel (J := J) hβ h
  exact (nonempty_floerHomology_equiv_chain a J h0).map (·.trans e)

end Computations

/-- Two classes of critical points of `K♮` joined by one trajectory give reduced group zero, and
two trajectories with one sign give it torsion: it is cycles modulo boundaries, not chains. -/
theorem reducedHomology_two_classes {n : ℕ}
    {K : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n} {i : Fin n} {t : ℝ}
    {v : TangentSpace (𝓡 3) (K i t)} {A₀ : Form} (D : MeridianDisk K i t v)
    (a : AuxData D.arcLink A₀) (J : TangentField D.arcLink.link)
    (e : ChainGroup a J ≃+ ℤ × ℤ) {p q : OrientedCritical a J}
    (hp : e (chainOf a J p) = (0, 1)) (hq : e (chainOf a J q) = (1, 0)) (k : ℤ)
    (hdp : differential a J (chainOf a J p) = k • chainOf a J q)
    (hdq : differential a J (chainOf a J q) = 0) :
    (IsUnit k → Subsingleton (reducedHomology D a J)) ∧
      (k = 2 → ∃ z : reducedHomology D a J, z ≠ 0 ∧ z + z = 0) :=
  ⟨fun h => subsingleton_floerHomology_one_trajectory e hp hq h hdp hdq, fun h =>
    exists_torsion_floerHomology_two_trajectories e hp hq (h ▸ hdp) hdq⟩

/-- The same for the unreduced group: one trajectory between the two classes of `K♯` gives zero,
two with one sign give torsion. -/
theorem unreducedHomology_two_classes {n : ℕ}
    {K : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n} {A₀ : Form} (B : HopfBall K)
    (a : AuxData B.arcLink A₀) (J : TangentField B.arcLink.link)
    (e : ChainGroup a J ≃+ ℤ × ℤ) {p q : OrientedCritical a J}
    (hp : e (chainOf a J p) = (0, 1)) (hq : e (chainOf a J q) = (1, 0)) (k : ℤ)
    (hdp : differential a J (chainOf a J p) = k • chainOf a J q)
    (hdq : differential a J (chainOf a J q) = 0) :
    (IsUnit k → Subsingleton (unreducedHomology B a J)) ∧
      (k = 2 → ∃ z : unreducedHomology B a J, z ≠ 0 ∧ z + z = 0) :=
  reducedHomology_two_classes B.meridianDisk a J e hp hq k hdp hdq

section Construction

open GaugeAnalysis.NaturalExamples

variable {n : ℕ} {K : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n}

/-- The meridian and the radius, the points that `K♮` and its arc add to `K`. -/
def meridianAndRadius {i : Fin n} {t : ℝ} {v : TangentSpace (𝓡 3) (K i t)}
    (D : MeridianDisk K i t v) : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :=
  D '' (sphere (0 : ℂ) 1 ∪ Complex.ofReal '' Set.Icc (0 : ℝ) 1)

/-- A subset of the sphere of `ℝ⁴` as a set of quaternions. -/
def quaternionSet (S : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)) : Set ℍ[ℝ] :=
  (fun x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 => toQuaternion x) '' S

/-- The reduced group is formed outside `K`, the meridian and the radius: the meridian misses `K`,
the arc meets it only in the basepoint and joins that component to the meridian, and the group
is zero if the functional has no critical point outside these sets. -/
theorem reducedHomology_construction {i : Fin n} {t : ℝ} {v : TangentSpace (𝓡 3) (K i t)}
    {A₀ : Form} (D : MeridianDisk K i t v) (a : AuxData D.arcLink A₀)
    (J : TangentField D.arcLink.link) :
    D.arcLink.singularSet = quaternionSet (K.carrier ∪ meridianAndRadius D) ∧
      meridianAndRadius D ∩ K.carrier = {K i t} ∧
      Disjoint (D '' sphere (0 : ℂ) 1) K.carrier ∧
      IsConnected (Set.range (K i) ∪ meridianAndRadius D) ∧
      (criticalSet {q | ‖q‖ = 1 ∧ q ∉ quaternionSet (K.carrier ∪ meridianAndRadius D)}
          a.tame.metric A₀ a.tame.perturbation = ∅ → Subsingleton (reducedHomology D a J)) :=
  ⟨singularSet_meridianDisk D, (inter_carrier_meridianDisk D).1, (inter_carrier_meridianDisk D).2,
    (isConnected_meridianDisk D).1, fun h => subsingleton_reducedHomology D a J <| by
      rwa [quaternionSet, meridianAndRadius, ← singularSet_meridianDisk D] at h⟩

/-- The unreduced group is formed outside `K` and a connected set in a ball away from `K`, two
disjoint circles with an arc, and is zero if the functional has no critical point there; for the
empty link there is a ball whose two circles have linking number one, so that `I♯(∅)` is formed
on the Hopf link. -/
theorem unreducedHomology_construction {A₀ : Form} (B : HopfBall K)
    (a : AuxData B.arcLink A₀) (J : TangentField B.arcLink.link) :
    (∃ H : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1), H ⊆ B '' closedBall 0 1 ∧
      IsConnected H ∧ Disjoint (B '' closedBall 0 1) K.carrier ∧
      Disjoint (Set.range (B.unknot 0)) (Set.range (B.meridianDisk.circle 0)) ∧
      B.arcLink.singularSet = quaternionSet (K.carrier ∪ H) ∧
      (criticalSet {q | ‖q‖ = 1 ∧ q ∉ quaternionSet (K.carrier ∪ H)}
          a.tame.metric A₀ a.tame.perturbation = ∅ → Subsingleton (unreducedHomology B a J))) ∧
    ∃ B₀ : HopfBall (Knot.trivialLink 0).toSphere,
      B₀.arcLink.link.sphereLinkingNumber 0 1 = 1 :=
  ⟨by
    obtain ⟨H, h1, h2, h3, h4, h5⟩ := exists_hopfBall_split B
    refine ⟨H, h1, h2, h3, h4, h5, fun h => subsingleton_unreducedHomology B a J ?_⟩
    rwa [quaternionSet, ← h5] at h, exists_hopfBall_linked⟩

/-- The field of the signs is the one positive multiple of the given field of length one. -/
theorem unitField_unique (G : Gram) (v v' : Fin 3 → ℍ[ℝ] → ℝ) (x : ℍ[ℝ]) {c : ℝ} (hc : 0 < c)
    (h : ∀ a, v a x = c * v' a x) (h1 : ∑ b, ∑ e, G x b e * v' b x * v' e x = 1) (a : Fin 3) :
    unitField G v a x = v' a x :=
  unitField_eq_of_pos_smul G v v' x hc h h1 a

end Construction

section Summands

open GaugeAnalysis.InstantonChain

variable {n : ℕ} {Γ : ArcLink (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n} {A₀ : Form}
  {a : AuxData Γ A₀} {J : TangentField Γ.link}

/-- The operator of the connection `β` that enters the orientations has a closure on the weighted
spaces. -/
def HasClosure (a : AuxData Γ A₀) (J : TangentField Γ.link) (β : Form) : Prop :=
  (cylinderData Γ.complement a.tame.metric).IsClosable
    (endOperator Γ.complement a.tame.metric a.tame.perturbation (unitField a.tame.metric J.toFun) β)

/-- Without perturbation every such operator has one. -/
theorem hasClosure_of_perturbation_eq_zero (h0 : a.tame.perturbation = fun _ => 0) {β : Form}
    (hβ : β ∈ configurationSpace Γ.complement a.tame.metric A₀) : HasClosure a J β :=
  a.tame.isClosable_endOperator J h0 hβ

/-- On the smooth sections with compact support the closure has the values of the operator. -/
theorem extend_endOperator_toClass (h0 : a.tame.perturbation = fun _ => 0) {β : Form}
    (hβ : β ∈ configurationSpace Γ.complement a.tame.metric A₀) (ε : ℝ) {φ : PairPath}
    (hφ : φ ∈ (cylinderData Γ.complement a.tame.metric).testSections) :
    toClass φ ∈ (cylinderData Γ.complement a.tame.metric).domain
        (endOperator Γ.complement a.tame.metric a.tame.perturbation
          (unitField a.tame.metric J.toFun) β) ε ∧
      (cylinderData Γ.complement a.tame.metric).extend
          (endOperator Γ.complement a.tame.metric a.tame.perturbation
            (unitField a.tame.metric J.toFun) β) ε
            (toClass φ) =
        toClass (endOperator Γ.complement a.tame.metric a.tame.perturbation
          (unitField a.tame.metric J.toFun) β φ) :=
  SobolevData.extend_toClass a.tame.isQuadratic_cylinderData a.tame.isQuadratic_cylinderData
    (a.tame.isClosable_endOperator J h0 hβ) (a.tame.endOperator_mem_testSections J h0 hβ) ε hφ

/-- The differential counts: when one trajectory of sign `σ` leads from `p` to `q`, the
coefficient at the class of `q` of `∂ p` is `σ`, and `∂ p` has infinite order. -/
theorem differential_coefficient {p q : OrientedCritical a J} {σ : ℤ} (hu : IsUnit σ)
    (h : differential a J (chainOf a J p) = σ • chainOf a J q) :
    (∃ φ : ChainGroup a J →+ ℤ, φ (chainOf a J q) = 1 ∧ φ (differential a J (chainOf a J p)) = σ) ∧
      ∀ k : ℤ, k • differential a J (chainOf a J p) = 0 → k = 0 := by
  obtain ⟨φ, hq, -⟩ := exists_coefficient_chainGroup q
  refine ⟨⟨φ, hq, by rw [h, map_zsmul, hq, smul_eq_mul, mul_one]⟩, fun k hk => ?_⟩
  rw [h, smul_smul] at hk
  exact (mul_eq_zero.1 (chainOf_infinite_order q _ hk)).resolve_right hu.ne_zero

end Summands

/-- In the complex of auxiliary data the homomorphism of an orbit that carries an oriented
critical point is zero on those of the other classes. -/
theorem trajectoryHom_other_classes {n : ℕ}
    {Γ : ArcLink (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n}
    {A₀ : Form} (a : AuxData Γ A₀) (J : TangentField Γ.link) {O : Set (ℝ → Form)}
    {p r : OrientedCritical a J} {x : ChainGroup a J}
    (h : Carries Γ.complement a.tame.metric A₀ a.tame.perturbation (unitField a.tame.metric J.toFun)
      a.tame.basepoint O (chainOf a J p) x)
    (hr : ¬ GaugeAnalysis.InstantonChain.GaugeRel Γ.complement p.1.1 r.1.1) :
    trajectoryHom Γ.complement a.tame.metric A₀ a.tame.perturbation
      (unitField a.tame.metric J.toFun) a.tame.basepoint O (chainOf a J r) = 0 :=
  GaugeAnalysis.InstantonChain.trajectoryHom_eq_zero_of_not_gaugeRel
    Γ.isClosed_singularSet.isOpen_compl Γ.complement_eq_inter
    (fun _ hx => GaugeAnalysis.InstantonChain.posDef_metric a.tame hx) h hr

/-- The sign of a trajectory does not depend on the subdivision, on the borders in between or on the
weight: for given borders at the two ends transport has one sign. -/
theorem transportSign_unique {V : Set ℍ[ℝ]} {G : Gram} {f : Form → ℝ} {v : Fin 3 → ℍ[ℝ] → ℝ}
    {A : ℝ → Form} {b c : ℝ → Border PairPath PairPath} {σ σ' : ℤ}
    (h : (cylinderData V G).IsTransportSign
      (fun T r => transitionOperator V G f v (fun t => A (t - T + 2 * r * T))
        fun t => Real.smoothTransition (-(t + T - 2 * r * T))) b c σ)
    (h' : (cylinderData V G).IsTransportSign
      (fun T r => transitionOperator V G f v (fun t => A (t - T + 2 * r * T))
        fun t => Real.smoothTransition (-(t + T - 2 * r * T))) b c σ') : σ = σ' :=
  h.unique h'

/-- With zero differential the reduced group is free on the classes of critical points of `K♮`, so
it is `ℤ` for one class. -/
theorem reducedHomology_of_classes {n : ℕ}
    {K : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n} {i : Fin n} {t : ℝ}
    {v : TangentSpace (𝓡 3) (K i t)} {A₀ : Form} (D : MeridianDisk K i t v)
    (a : AuxData D.arcLink A₀) (J : TangentField D.arcLink.link) (h0 : differential a J = 0) :
    Nonempty (reducedHomology D a J ≃+ (CriticalClasses a →₀ ℤ)) ∧
    ∀ p : OrientedCritical a J, (∀ q : OrientedCritical a J,
      GaugeAnalysis.InstantonChain.GaugeRel D.arcLink.complement p.1.1 q.1.1) →
        Nonempty (reducedHomology D a J ≃+ ℤ) := by
  obtain ⟨e⟩ := nonempty_reducedHomology_equiv_chain D a J h0
  obtain ⟨e', -⟩ := exists_chainGroup_equiv_classes (a := a) (J := J)
  refine ⟨⟨e.trans e'⟩, fun p hp => ?_⟩
  obtain ⟨e'', -⟩ := exists_chainGroup_equiv_int p hp
  exact ⟨e.trans e''⟩

/-- The same for `K♯`: with zero differential the unreduced group is free on the classes of
critical points, so it is `ℤ` for one class. -/
theorem unreducedHomology_of_classes {n : ℕ}
    {K : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n} {A₀ : Form} (B : HopfBall K)
    (a : AuxData B.arcLink A₀) (J : TangentField B.arcLink.link) (h0 : differential a J = 0) :
    Nonempty (unreducedHomology B a J ≃+ (CriticalClasses a →₀ ℤ)) ∧
    ∀ p : OrientedCritical a J, (∀ q : OrientedCritical a J,
      GaugeAnalysis.InstantonChain.GaugeRel B.arcLink.complement p.1.1 q.1.1) →
        Nonempty (unreducedHomology B a J ≃+ ℤ) :=
  reducedHomology_of_classes B.meridianDisk a J h0

/-! ### The empty link -/

open GaugeAnalysis.NaturalExamples in
/-- The unreduced group of the empty link: for a ball whose two circles are the great circles of the
Hopf link, with a quarter circle as arc, it is infinite cyclic, `I♯(∅) = ℤ`. -/
theorem unreducedHomology_empty :
    (∀ i : Fin 2,
      Set.range (fun θ => (hopfChartBall.arcLink.link i θ : EuclideanSpace ℝ (Fin 4))) =
        Set.range (greatCircle i)) ∧
      hopfChartBall.arcLink.complement = greatHopf.complement ∧
      ∃ a : AuxData hopfChartBall.arcLink hopfModel, a.metric = coneMetric hopfFn ∧
        ∀ J, Nonempty (unreducedHomology hopfChartBall a J ≃+ ℤ) := by
  obtain ⟨a, hG, -, ha, hβ, h⟩ :=
    FurtherNotions.HopfInstanton.exists_auxData_of_complement_eq complement_hopfChartBall
      (isOrbifoldMetric_hopfChartBall
        (GaugeAnalysis.isOrbifoldMetric_coneMetric isDefiningFunction_hopfFn))
      (isSingularModel_hopfChartBall isSingularModel_hopfModel)
  rw [← AuxData.tame_eq ha] at hβ h
  exact ⟨carrier_hopfChartBall, complement_hopfChartBall, a, hG, fun J =>
    nonempty_floerHomology_equiv_int hβ h⟩

/-! ### The choices -/

section Choices

open FurtherProofs.SingularCube (carrier_arcLink exists_diffeomorph_hopfBall)

variable {m n : ℕ} {A₀ A₁ : Form}

/-- The Floer homology depends on the link and its arc alone, up to diffeomorphisms of the 3-sphere
that keep its orientation: neither the model connection, the auxiliary data and the vector field nor
the parametrisations enter. -/
theorem nonempty_floerHomology_equiv_of_diffeomorph
    {Γ : ArcLink (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n}
    {Γ' : ArcLink (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m}
    (a : AuxData Γ A₀) (J : TangentField Γ.link) (a' : AuxData Γ' A₁) (J' : TangentField Γ'.link)
    {Φ : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯
      sphere (0 : EuclideanSpace ℝ (Fin 4)) 1}
    (hΦ : (Manifold.sphereOrientation 3).Preserves (Manifold.sphereOrientation 3) Φ)
    (hl : Φ '' Γ.link.carrier = Γ'.link.carrier)
    (ha : Φ '' (Γ.arc '' Set.Icc 0 1) = Γ'.arc '' Set.Icc 0 1) :
    Nonempty (homologyOf a J ≃+ homologyOf a' J') := by
  obtain ⟨N, hN, ⟨e⟩⟩ := exists_presents_equiv_homology a J
  obtain ⟨N', hN', ⟨e'⟩⟩ := exists_presents_equiv_homology a' J'
  obtain ⟨f⟩ := FurtherProofs.Orbifold.FloerSlice.nonempty_equiv_of_presents
    (hN.map hΦ hl ha) hN'
  exact ⟨e.trans (f.trans e'.symm)⟩

/-- The reduced group depends on the link `K♮` and its arc alone, up to diffeomorphisms of the
3-sphere that keep its orientation: neither the model connection, the auxiliary data and the vector
field nor the parametrisation of the disk enters. -/
theorem nonempty_reducedHomology_equiv_of_diffeomorph
    {K : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n}
    {K' : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m}
    {i : Fin n} {t : ℝ} {v : TangentSpace (𝓡 3) (K i t)} (D : MeridianDisk K i t v)
    {i' : Fin m} {t' : ℝ} {v' : TangentSpace (𝓡 3) (K' i' t')} (D' : MeridianDisk K' i' t' v')
    (a : AuxData D.arcLink A₀) (J : TangentField D.arcLink.link)
    (a' : AuxData D'.arcLink A₁) (J' : TangentField D'.arcLink.link)
    {Φ : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯
      sphere (0 : EuclideanSpace ℝ (Fin 4)) 1}
    (hΦ : (Manifold.sphereOrientation 3).Preserves (Manifold.sphereOrientation 3) Φ)
    (hl : Φ '' D.arcLink.link.carrier = D'.arcLink.link.carrier)
    (ha : Φ '' (D.arcLink.arc '' Set.Icc 0 1) = D'.arcLink.arc '' Set.Icc 0 1) :
    Nonempty (reducedHomology D a J ≃+ reducedHomology D' a' J') :=
  nonempty_floerHomology_equiv_of_diffeomorph a J a' J' hΦ hl ha

/-- **The reduced group is an invariant** of the link with its marked component: isotopic links have
isomorphic groups, for all disks at all points of the components with the same label and for all
model connections, auxiliary data and vector fields. -/
theorem nonempty_reducedHomology_equiv_of_isotopic
    {K K' : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n} (hK : K.IsotopicB K')
    {i : Fin n} {t t' : ℝ} {v : TangentSpace (𝓡 3) (K i t)} {v' : TangentSpace (𝓡 3) (K' i t')}
    (D : MeridianDisk K i t v) (D' : MeridianDisk K' i t' v')
    (a : AuxData D.arcLink A₀) (J : TangentField D.arcLink.link)
    (a' : AuxData D'.arcLink A₁) (J' : TangentField D'.arcLink.link) :
    Nonempty (reducedHomology D a J ≃+ reducedHomology D' a' J') :=
  nonempty_reducedHomology_equiv hK D D' a a' J J'

/-- **The unreduced group is an invariant** of the link: isotopic links have isomorphic groups, for
all balls away from them and for all model connections, auxiliary data and vector fields. -/
theorem nonempty_unreducedHomology_equiv_of_isotopic
    {K K' : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n} (hK : K.IsotopicB K')
    (B : HopfBall K) (B' : HopfBall K')
    (a : AuxData B.arcLink A₀) (J : TangentField B.arcLink.link)
    (a' : AuxData B'.arcLink A₁) (J' : TangentField B'.arcLink.link) :
    Nonempty (unreducedHomology B a J ≃+ unreducedHomology B' a' J') := by
  obtain ⟨ψ, hψ, hψ0, hψ1⟩ := hK.exists_diffeomorph_family_sphere
  have h1 : ψ 1 '' K.carrier = K'.carrier := by
    simp only [Knot.Link.carrier, Set.image_iUnion, ← Set.range_comp]
    exact Set.iUnion_congr fun j => congrArg Set.range (funext (hψ1 j))
  have h2 {L : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n} (C : HopfBall L)
      {p : EuclideanSpace ℝ (Fin 3)} (hp : ‖p‖ ≤ 1) : C p ∉ L.carrier := fun h => by
    obtain ⟨j, s, hs⟩ := Set.mem_iUnion.1 h
    exact C.apply_ne hp j s hs.symm
  have h3 {L : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n} (C : HopfBall L) :
      C.arcLink.link.carrier = (L.carrier ∪ Set.range fun θ => C (ballCircle θ)) ∪
        (fun w => C (ballDisk w)) '' sphere 0 1 := by
    refine (carrier_arcLink C.meridianDisk).trans
      (congrArg (· ∪ (fun w => C (ballDisk w)) '' sphere 0 1) (Set.ext fun x => ?_))
    simp [Knot.Link.carrier, Fin.exists_fin_succ']
  obtain ⟨g, hg, hgK, hg1, hg2, hg3⟩ := exists_diffeomorph_hopfBall
    (B.map (ψ 1) (ψ 1).contMDiff (ψ 1).injective fun x =>
      ((ψ 1).mfderivToContinuousLinearEquiv (by simp) x).injective) B'
    K'.isCompact_carrier.isClosed K'.isPathConnected_compl_carrier_sphere.isConnected.isPreconnected
    (fun p hp h => by
      obtain ⟨x, hx, hx'⟩ := h1 ▸ h
      exact h2 B hp ((ψ 1).injective hx' ▸ hx)) fun p hp => h2 B' hp
  refine nonempty_floerHomology_equiv_of_diffeomorph a J a' J' (Φ := (ψ 1).trans g)
    (hg.comp ((Manifold.sphereOrientation 3).preserves_of_diffeomorph_family ψ hψ hψ0 1)
      (g.contMDiff.mdifferentiable (by simp)) ((ψ 1).contMDiff.mdifferentiable (by simp))) ?_ ?_
  · rw [h3, h3, Set.image_union, Set.image_union]
    refine congrArg₂ (· ∪ ·) (congrArg₂ (· ∪ ·) ?_ ?_) ?_
    · exact (Set.image_comp g (ψ 1) _).trans (h1 ▸ (Set.image_congr hgK).trans (Set.image_id' _))
    · exact (Set.image_comp g (ψ 1) _).trans (by rw [← Set.range_comp]; exact hg1)
    · exact (Set.image_comp g (ψ 1) _).trans
        ((congrArg (g '' ·) (Set.image_image (ψ 1) _ _)).trans hg2)
  · simp only [Set.image_image]
    exact Set.image_congr hg3

/-- The reduced group of the unknot is infinite cyclic for every choice, `I♮(U) = ℤ`. -/
theorem nonempty_reducedHomology_unknot_equiv_int
    {U : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}
    (hU : U.IsotopicB Knot.unknot.toSphere) {t : ℝ} {v : TangentSpace (𝓡 3) (U 0 t)}
    (D : MeridianDisk U 0 t v) (a : AuxData D.arcLink A₀) (J : TangentField D.arcLink.link) :
    Nonempty (reducedHomology D a J ≃+ ℤ) := by
  obtain ⟨-, -, b, -, h⟩ := reducedHomology_unknot
  obtain ⟨J'⟩ := nonempty_tangentField greatDisk.arcLink.link
  obtain ⟨e⟩ := nonempty_reducedHomology_equiv_of_isotopic hU D greatDisk a J b J'
  obtain ⟨f⟩ := h J'
  exact ⟨e.trans f⟩

/-- The unreduced group of the empty link is infinite cyclic for every choice, `I♯(∅) = ℤ`. -/
theorem nonempty_unreducedHomology_empty_equiv_int
    {B : HopfBall (Knot.trivialLink 0).toSphere} (a : AuxData B.arcLink A₀)
    (J : TangentField B.arcLink.link) : Nonempty (unreducedHomology B a J ≃+ ℤ) :=
  nonempty_unreducedHomology_equiv_int a J

end Choices

end NaturalSanity

end SingularInstanton
