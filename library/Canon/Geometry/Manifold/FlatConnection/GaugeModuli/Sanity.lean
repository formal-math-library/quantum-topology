/-
Tests for the moduli space of flat connections.
-/
import Canon.Gauge.FlatConnection.Sanity
import Canon.Geometry.Manifold.FlatConnection.GaugeModuli
import Canon.Lemmas.Gauge.CircleFlatConnection
import Canon.Lemmas.Gauge.FlatHolonomy.ModuliHomeomorph
import Canon.Lemmas.Gauge.FlatHolonomy.ProductBundle
import Canon.Lemmas.Gauge.Holonomy.PathOrderedExp
import Canon.Lemmas.Geometry.Manifold.FlatConnection.GaugeModuli
import Canon.Lemmas.Geometry.Manifold.QuasiHamiltonian.ModuliHomeomorph
import Canon.Lemmas.Surface.StandardGenerators.BoundaryLoopsUnique
import Canon.Lemmas.Topology.ClosedCurves

/-!
# Tests for the moduli space of flat connections

On the product of a normed space with a group of units the flat connections are the potentials of
curvature zero, and they are gauge equivalent when a gauge transformation carries one to the other;
their holonomy is the path ordered exponential.  The potential `x dy` on the plane belongs to no
flat connection.  Round the circle the connection `u⁻¹ du + a z⁻¹ dz` has the holonomy
`exp (2π i a)`.  On a compact connected manifold, with or without boundary, the flat connections up
to gauge equivalence are the homomorphisms of the fundamental group up to conjugation.  The loops
that prescribe the holonomies run round the positively oriented boundary circles of the surface, for
either of its orientations.  Over a disc only the class of `1` can be prescribed on the boundary.
-/

namespace FlatConnection.GaugeModuliSanity

universe u w

open MulOpposite Set PrincipalBundle
open CharacterVariety (HomConj)
open scoped Manifold ContDiff commutatorElement

noncomputable section

section General

variable {EM : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM] {HM : Type*} [TopologicalSpace HM]
  {IM : ModelWithCorners ℝ EM HM}
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G]
  [LieGroup I ∞ G] {M : Type*} [TopologicalSpace M] [ChartedSpace HM M] [IsManifold IM ∞ M]

/-- The curvature of a flat connection is zero. -/
theorem curvatureForm_form (X : FlatBundle.{w} IM I G M) (p : X.bundle.E)
    (v v' : TangentSpace (IM.prod I) p) :
    LieGroup.curvatureForm I (IM.prod I) X.form p v v' = 0 :=
  X.isFlat.2 p v v'

/-- Gauge equivalence is an equivalence relation, so that the points of the moduli space are its
classes. -/
theorem equivalence_isGaugeEquivalent :
    Equivalence (FlatBundle.IsGaugeEquivalent (IM := IM) (I := I) (G := G) (M := M)) :=
  FlatBundle.equivalence_isGaugeEquivalent

/-- Flat connections on one bundle have the same class when a gauge transformation of the bundle
carries one to the other. -/
theorem mk_eq_mk_iff (P : PrincipalBundle.{w} G M) [ChartedSpace (ModelProd HM H) P.E]
    [IsManifold (IM.prod I) ∞ P.E] (hP : P.IsSmooth IM I (IM.prod I))
    (Θ Θ' : P.flatConnections I (IM.prod I) hP) :
    (Quot.mk _ ⟨P, hP, Θ.1, Θ.2⟩ : GaugeModuli.{w} IM I G M) = Quot.mk _ ⟨P, hP, Θ'.1, Θ'.2⟩ ↔
      gaugeClasses.mk (hP := hP) ⟨Θ.1, Θ.2.1⟩ = gaugeClasses.mk ⟨Θ'.1, Θ'.2.1⟩ := by
  rw [FlatBundle.mk_eq_mk_iff, eq_comm, ConnectionSanity.gaugeClasses_mk_eq_mk_iff]
  refine ⟨fun ⟨Φ, hp, hs, h⟩ => ⟨⟨Φ, hp, hs⟩, funext fun p => ContinuousLinearMap.ext fun v =>
    (h p v).symm⟩, fun ⟨φ, h⟩ => ⟨φ.toDiffeomorph, φ.proj_apply, φ.map_smul, fun p v =>
      congrArg (fun L => L v) (congrFun h p).symm⟩⟩

/-- The holonomies of a class are those of each of its flat connections. -/
theorem mk_hasHolonomy_iff (X : FlatBundle.{w} IM I G M) {x : M}
    {φ : FundamentalGroup.Concat M x →* G} :
    GaugeModuli.HasHolonomy (Quot.mk _ X) x φ ↔ X.HasHolonomy x φ := by
  refine ⟨fun ⟨Y, hY, p, hp, h⟩ => ?_, fun h => ⟨X, rfl, h⟩⟩
  obtain ⟨Φ, hΦ, hs, hf⟩ := FlatBundle.mk_eq_mk_iff.1 hY
  refine ⟨Φ p, (hΦ p).trans hp, fun γ hγ => ?_⟩
  obtain ⟨c, ⟨hc, hh⟩, h0, h1⟩ := h γ hγ
  refine ⟨Φ ∘ c, ⟨Φ.contMDiff.comp_contMDiffOn hc, fun t ht => ⟨(hΦ _).trans (hh t ht).1, ?_⟩⟩,
    congrArg Φ h0, (hs _ _).symm.trans (congrArg Φ h1)⟩
  have e := mfderiv_comp_mfderivWithin (I' := IM.prod I) t (Φ.contMDiff.mdifferentiableAt (by simp))
    ((hc t ht).mdifferentiableWithinAt (by simp))
    (uniqueMDiffOn_iff_uniqueDiffOn.2 (uniqueDiffOn_Icc zero_lt_one) t ht)
  rw [e]
  exact (hf _ _).trans (hh t ht).2

/-- Without boundary nothing is prescribed. -/
theorem boundaryGaugeModuli_of_isEmpty {x : M} {ι : Type*} [IsEmpty ι]
    (h : Module.finrank ℝ EM = 2) (o : Manifold.Orientation IM M) (hM : IM.boundary M = ∅)
    (ℓ : ι → FundamentalGroup.Concat M x) (C : ι → ConjClasses G) :
    boundaryGaugeModuli.{w} IM I ℓ C = {A | ∃ φ, A.HasHolonomy x φ} :=
  Set.ext fun _ => (and_iff_right ⟨h, o, isEmptyElim, isEmptyElim, fun i => isEmptyElim i,
    (iUnion_of_empty _).trans hM.symm, isEmptyElim⟩).trans
      (exists_congr fun _ => and_iff_left isEmptyElim)

/-- No boundary circle may be left out. -/
theorem boundaryGaugeModuli_eq_empty {x : M} {ι : Type*} [IsEmpty ι]
    (hM : (IM.boundary M).Nonempty) (ℓ : ι → FundamentalGroup.Concat M x) (C : ι → ConjClasses G) :
    boundaryGaugeModuli.{w} IM I ℓ C = ∅ := by
  obtain ⟨y, hy⟩ := hM
  exact eq_empty_of_forall_notMem fun _ ⟨⟨_, _, γ, _, _, hU, _⟩, _⟩ =>
    (mem_iUnion.1 (hU.ge hy)).elim fun j => isEmptyElim j

/-- The loops that run the other way are those of the opposite orientation. -/
theorem runsRoundBoundary_inv {x : M} {ι : Type*} {ℓ : ι → FundamentalGroup.Concat M x}
    (hℓ : RunsRoundBoundary IM ℓ) : RunsRoundBoundary IM fun j => (ℓ j)⁻¹ := by
  obtain ⟨h, o, γ, hγ, hd, hU, hl⟩ := hℓ
  have hr : ∀ j, range (fun t => γ j (-t)) = range (γ j) := fun j =>
    (Equiv.neg ℝ).surjective.range_comp (γ j)
  refine ⟨h, -o, fun j t => γ j (-t), fun j => ⟨(hγ j).1.comp contDiff_neg.contMDiff, fun t => ?_,
    fun s hs t ht e => ?_, fun t => ?_⟩, fun i j hij => ?_, ?_, fun j => ?_⟩
  · show γ j (-(t + 1)) = γ j (-t)
    rw [neg_add, ← sub_eq_add_neg, (hγ j).2.1.sub_eq]
  · have e' := neg_injective ((hγ j).2.1.injective_lift (hγ j).2.2.1 e :
      (-(s : UnitAddCircle)) = -(t : UnitAddCircle))
    exact (AddCircle.coe_eq_coe_iff_of_mem_Ico (a := (0 : ℝ)) (by simpa using hs)
      (by simpa using ht)).1 e'
  · obtain ⟨e, h0, h1, ho⟩ := (hγ j).2.2.2 (-t)
    have hne : Fin.cast h.symm 0 ≠ Fin.cast h.symm 1 := fun e => by simpa using congrArg Fin.val e
    refine ⟨e.unitsSMul (Function.update 1 (Fin.cast h.symm 1) (-1)), ?_, ?_, ?_⟩
    · rw [Module.Basis.unitsSMul_apply, Function.update_of_ne hne, Pi.one_apply, one_smul]
      exact h0
    · have hc := ((((hγ j).1.mdifferentiableAt (x := -t) (by simp)).hasMFDerivAt).comp t
        (hasFDerivAt_id (𝕜 := ℝ) t).neg.hasMFDerivAt).mfderiv
      rw [Module.Basis.unitsSMul_apply, Function.update_self, h1]
      refine Eq.trans ?_ (congrArg (fun L => L (1 : ℝ)) hc).symm
      rw [Units.neg_smul, one_smul]
      exact (ContinuousLinearMap.map_neg (mfderiv 𝓘(ℝ) IM (γ j) (-t)) (1 : ℝ)).symm
    · rw [Module.Basis.orientation_neg_single, ho]
      rfl
  · show Disjoint (range fun t => γ i (-t)) (range fun t => γ j (-t))
    rw [hr, hr]
    exact hd hij
  · simp only [hr, hU]
  · obtain ⟨p, l, hl, e⟩ := hl j
    have key : ∀ y, y = γ j 0 → ∃ (p' : Path x y) (l' : Path y y),
        (∀ t : unitInterval, l' t = γ j (-t)) ∧
          (ℓ j)⁻¹ = FundamentalGroup.Concat.mk (p'.trans (l'.trans p'.symm)) := by
      rintro _ rfl
      refine ⟨p, l.symm, fun t => ?_, ?_⟩
      · show l (unitInterval.symm t) = _
        rw [hl, unitInterval.coe_symm_eq, sub_eq_neg_add]
        exact (hγ j).2.1 _
      · rw [e, FundamentalGroup.Concat.inv_mk, Path.trans_symm, Path.trans_symm, Path.symm_symm]
        refine congrArg (fun q => op (FundamentalGroup.fromPath q)) ?_
        simp only [Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.trans_assoc]
    exact key _ (congrArg (γ j) neg_zero)

/-- **Either orientation.**  The loops that run the other way are those of the opposite orientation of
the surface; the holonomies along them lie in the inverse classes. -/
theorem boundaryGaugeModuli_inv {x : M} {ι : Type*} (ℓ : ι → FundamentalGroup.Concat M x)
    (c : ι → G) :
    boundaryGaugeModuli.{w} IM I (fun j => (ℓ j)⁻¹) (fun j => ConjClasses.mk (c j)⁻¹) =
      boundaryGaugeModuli IM I ℓ fun j => ConjClasses.mk (c j) := by
  refine Set.ext fun A => and_congr ⟨fun h => by simpa using runsRoundBoundary_inv h,
    runsRoundBoundary_inv⟩ (exists_congr fun φ => and_congr_right' (forall_congr' fun j => ?_))
  rw [map_inv, ConjClasses.mk_eq_mk_iff_isConj, ConjClasses.mk_eq_mk_iff_isConj, isConj_iff,
    isConj_iff]
  refine exists_congr fun g => ?_
  rw [← conj_inv, inv_inj]

end General

section Circle

attribute [local instance] trivialChartedSpace isManifold_trivial

/-- The flat connection `u⁻¹ du + a z⁻¹ dz` on the product of the circle, with coordinate `z`, and
the group `U(1)`, with coordinate `u`. -/
def circleFlat (a : ℝ) : FlatBundle.{0} (𝓡 1) (𝓡 1) Circle Circle :=
  ⟨trivial Circle Circle, isSmooth_trivial (𝓡 1) (𝓡 1) Circle Circle, CircleConnection.form a,
    CircleConnection.form_mem_flatConnections a⟩

/-- **Holonomy on the circle.**  The loop that runs `k` times counterclockwise round the circle has
the holonomy `exp (2π i a k)`. -/
theorem hasHolonomy_circleFlat_iff (a : ℝ)
    (φ : FundamentalGroup.Concat Circle (Circle.exp 0) →* Circle) :
    GaugeModuli.HasHolonomy (Quot.mk _ (circleFlat a)) (Circle.exp 0) φ ↔
      ∀ k : ℤ, φ (FundamentalGroup.Concat.mk (Circle.loop 0 k)) =
        Circle.exp (2 * Real.pi * a * k) := by
  rw [mk_hasHolonomy_iff]
  constructor
  · rintro ⟨p, hp, h⟩ k
    have hs : ContDiff ℝ ∞ fun t : ℝ => 0 + k * t * (2 * Real.pi) := by fun_prop
    have hl : ContMDiffOn 𝓘(ℝ) (𝓡 1) ∞ (Circle.loop 0 k).extend (Icc 0 1) :=
      (contMDiff_circleExp.comp hs.contMDiff).contMDiffOn.congr fun t ht => Path.extend_apply _ ht
    obtain ⟨c, ⟨hc, hh⟩, h0, h1⟩ := h _ hl
    obtain ⟨θ, ψ, hcθ, e⟩ := CircleConnection.angle_eq_of_horizontal hc fun t ht => (hh t ht).2
    have hθ := (CircleConnection.mk_eq_loop_iff (γ := Circle.loop 0 k) (θ := θ) (k := k) fun t ht =>
      (congrArg Prod.fst (hcθ t ht)).symm.trans (hh t ht).1).1 rfl
    have h2 : Circle.exp (ψ 1) * φ (FundamentalGroup.Concat.mk (Circle.loop 0 k)) =
        Circle.exp (ψ 0) := by
      have e1 := congrArg (fun q : Circle × Circle => q.2) (h1.trans h0.symm)
      rw [hcθ 0 (left_mem_Icc.2 zero_le_one), hcθ 1 (right_mem_Icc.2 zero_le_one)] at e1
      exact e1
    rw [← eq_inv_mul_iff_mul_eq] at h2
    rw [h2, ← Circle.exp_neg, ← Circle.exp_add]
    congr 1
    rw [hθ] at e
    linarith
  · intro h
    refine ⟨((Circle.exp 0, 1) : Circle × Circle), rfl, fun γ hγ => ?_⟩
    obtain ⟨θ, ψ, hθ, hψ, hc, hh⟩ := CircleConnection.exists_horizontal a hγ
    obtain ⟨k, e⟩ := CircleConnection.exists_mk_eq_loop γ
    have hk := (CircleConnection.mk_eq_loop_iff hθ).1 e
    have h1 : Circle.exp (ψ 1) * φ (FundamentalGroup.Concat.mk γ) = 1 := by
      rw [e, h, ← Circle.exp_add, hψ, hk]
      convert Circle.exp_zero using 2
      ring
    refine ⟨_, ⟨hc, fun t ht => ⟨rfl, hh t ht⟩⟩, Prod.ext γ.extend_zero ?_,
      Prod.ext γ.extend_one h1⟩
    exact (congrArg Circle.exp ((hψ 0).trans (by simp))).trans Circle.exp_zero

end Circle

section Potential

variable {B : Type u} [NormedAddCommGroup B] [NormedSpace ℝ B]
  {R : Type u} [NormedRing R] [NormedAlgebra ℝ R] [CompleteSpace R]
  {hP : (trivial B Rˣ).IsSmooth 𝓘(ℝ, B) 𝓘(ℝ, R) (𝓘(ℝ, B).prod 𝓘(ℝ, R))}

/-- The flat connection of a potential of curvature zero on the trivial bundle of the units. -/
def ofPotential (hP : (trivial B Rˣ).IsSmooth 𝓘(ℝ, B) 𝓘(ℝ, R) (𝓘(ℝ, B).prod 𝓘(ℝ, R)))
    {a : B → B →L[ℝ] R} (ha : unitsForm a ∈
      (trivial B Rˣ).flatConnections 𝓘(ℝ, R) (𝓘(ℝ, B).prod 𝓘(ℝ, R)) hP) :
    FlatBundle.{u} 𝓘(ℝ, B) 𝓘(ℝ, R) Rˣ B :=
  ⟨trivial B Rˣ, hP, unitsForm a, ha⟩

/-- The derivative of a curve in the product of a space and the units. -/
theorem hasMFDerivWithinAt_units {γ : ℝ → B} {u : ℝ → Rˣ} {s : Set ℝ} {t : ℝ} {v : B} {w : R}
    (hγ : HasDerivWithinAt γ v s t) (hu : HasDerivWithinAt (fun r => (u r : R)) w s t)
    (hc : ContinuousWithinAt u s t) :
    HasMFDerivWithinAt 𝓘(ℝ) (𝓘(ℝ, B).prod 𝓘(ℝ, R)) (fun r => (γ r, u r)) s t
      (ContinuousLinearMap.toSpanSingleton ℝ (v, w)) := by
  have h1 : HasMFDerivWithinAt 𝓘(ℝ) 𝓘(ℝ, R) u s t (ContinuousLinearMap.toSpanSingleton ℝ w) := by
    refine ⟨hc, HasFDerivWithinAt.mono (t := s) ?_ inter_subset_left⟩
    exact hu.hasFDerivWithinAt
  refine (hγ.hasFDerivWithinAt.hasMFDerivWithinAt.prodMk h1).congr_mfderiv ?_
  exact ContinuousLinearMap.ext fun r => rfl

/-- On the trivial bundle of the units with the potential `a` a curve `(γ, u)` is horizontal
exactly when `u' = -a (γ') u`. -/
theorem isHorizontalLift_iff {a : B → B →L[ℝ] R} (ha : unitsForm a ∈
      (trivial B Rˣ).flatConnections 𝓘(ℝ, R) (𝓘(ℝ, B).prod 𝓘(ℝ, R)) hP) {γ v : ℝ → B}
    {u : ℝ → Rˣ} {w : ℝ → R}
    (hs : ContMDiffOn 𝓘(ℝ) (𝓘(ℝ, B).prod 𝓘(ℝ, R)) ∞ (fun t => (γ t, u t)) (Icc 0 1))
    (hγ : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivWithinAt γ (v t) (Icc 0 1) t)
    (hu : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivWithinAt (fun r => (u r : R)) (w t) (Icc 0 1) t) :
    (ofPotential hP ha).IsHorizontalLift γ (fun t => (γ t, u t)) ↔
      ∀ t ∈ Icc (0 : ℝ) 1, w t = -(a (γ t) (v t) * u t) := by
  refine (and_iff_right hs).trans (forall₂_congr fun t ht => (and_iff_right rfl).trans ?_)
  have hd := (hasMFDerivWithinAt_units (hγ t ht) (hu t ht)
    ((contMDiff_snd.comp_contMDiffOn hs).continuousOn t ht)).mfderivWithin
      (uniqueMDiffOn_iff_uniqueDiffOn.2 (uniqueDiffOn_Icc zero_lt_one) t ht)
  have e : @id R (unitsForm a (γ t, u t) (mfderivWithin 𝓘(ℝ) (𝓘(ℝ, B).prod 𝓘(ℝ, R))
      (fun t => (γ t, u t)) (Icc 0 1) t (1 : ℝ))) =
      ((u t)⁻¹ : Rˣ) * (w t + a (γ t) (v t) * u t) := by
    rw [hd]
    show ((u t)⁻¹ : Rˣ) * ((1 : ℝ) • w t) +
      ((u t)⁻¹ : Rˣ) * (a (γ t) ((1 : ℝ) • v t) * (u t : R)) = _
    rw [one_smul, one_smul, mul_add]
  refine (Eq.congr_left e).trans ?_
  show ((u t)⁻¹ : Rˣ) * (w t + a (γ t) (v t) * u t) = (0 : R) ↔ _
  rw [Units.mul_right_eq_zero, add_eq_zero_iff_eq_neg]

/-- **The holonomy is the path ordered exponential**: on the trivial bundle of the units the
horizontal lift that begins at `1` ends at the inverse of `P exp ∫ A`. -/
theorem hasHolonomyAlong_of_isHorizontalLift {G : Submonoid R} (A : Gauge.Connection 𝓘(ℝ, B) B G)
    {a : B → B →L[ℝ] R} (hA : ∀ b v, a b v = A b ![v]) (ha : unitsForm a ∈
      (trivial B Rˣ).flatConnections 𝓘(ℝ, R) (𝓘(ℝ, B).prod 𝓘(ℝ, R)) hP) {γ : ℝ → B} {u : ℝ → Rˣ}
    (h : (ofPotential hP ha).IsHorizontalLift γ fun t => (γ t, u t)) (h0 : u 0 = 1) :
    A.HasHolonomyAlong γ (((u 1)⁻¹ : Rˣ) : R) := by
  have hs : ContMDiffOn 𝓘(ℝ) (𝓘(ℝ, B).prod 𝓘(ℝ, R)) ∞ (fun t => (γ t, u t)) (Icc 0 1) := h.1
  have hγs : ContDiffOn ℝ ∞ γ (Icc 0 1) := (contMDiff_fst.comp_contMDiffOn hs).contDiffOn
  have hus : ContDiffOn ℝ ∞ (fun t => (u t : R)) (Icc 0 1) :=
    (Units.contMDiff_val.comp_contMDiffOn (contMDiff_snd.comp_contMDiffOn hs)).contDiffOn
  have hγ : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivWithinAt γ (derivWithin γ (Icc 0 1) t) (Icc 0 1) t :=
    fun t ht => (hγs.differentiableOn (by simp) t ht).hasDerivWithinAt
  have hu : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivWithinAt (fun r => (u r : R))
      (derivWithin (fun r => (u r : R)) (Icc 0 1) t) (Icc 0 1) t :=
    fun t ht => (hus.differentiableOn (by simp) t ht).hasDerivWithinAt
  have hode := (isHorizontalLift_iff ha hs hγ hu).1 h
  have hm : ∀ t ∈ Icc (0 : ℝ) 1, A (γ t) ![mfderivWithin 𝓘(ℝ) 𝓘(ℝ, B) γ (Icc 0 1) t (1 : ℝ)] =
      a (γ t) (derivWithin γ (Icc 0 1) t) := fun t ht => by
    rw [hA, mfderivWithin_eq_fderivWithin]
    rfl
  have hk : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivWithinAt (fun t => (((u t)⁻¹ : Rˣ) : R))
      ((((u t)⁻¹ : Rˣ) : R) * A (γ t) ![mfderivWithin 𝓘(ℝ) 𝓘(ℝ, B) γ (Icc 0 1) t (1 : ℝ)])
      (Icc 0 1) t := fun t ht => by
    have h1 := (hasFDerivAt_ringInverse (𝕜 := ℝ) (u t)).comp_hasDerivWithinAt t (hu t ht)
    have e : (fun r => (((u r)⁻¹ : Rˣ) : R)) = Ring.inverse ∘ fun r => (u r : R) :=
      funext fun r => (Ring.inverse_unit (u r)).symm
    rw [e]
    refine h1.congr_deriv ?_
    rw [hm t ht, hode t ht]
    simp [mul_assoc]
  obtain ⟨K, hK⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_bound_of_continuousOn
    (f := fun t => A (γ t) ![mfderivWithin 𝓘(ℝ) 𝓘(ℝ, B) γ (Icc 0 1) t (1 : ℝ)])
    ((((ConnectionSanity.isConnection_unitsForm_iff a).1 ha.1).continuous.comp_continuousOn
      hγs.continuousOn).clm_apply
      (hγs.continuousOn_derivWithin (uniqueDiffOn_Icc zero_lt_one) (by simp)) |>.congr hm)
  refine ⟨hγs.contMDiffOn, fun t => (((u t)⁻¹ : Rˣ) : R), by simp [h0], hk, fun k' hk0 hk' =>
    Manifold.eqOn_Icc_of_hasDerivWithinAt_mul_right hK hk' hk (by simp [hk0, h0]), rfl⟩

/-- The source's quotient: flat potentials on the trivial bundle of the units have the same class
exactly when a smooth map `g` from the base to the group carries one to the other by the rule
`g⁻¹ a g + g⁻¹ dg`. -/
theorem mk_ofPotential_eq_iff {a a' : B → B →L[ℝ] R} (ha : unitsForm a ∈
      (trivial B Rˣ).flatConnections 𝓘(ℝ, R) (𝓘(ℝ, B).prod 𝓘(ℝ, R)) hP) (ha' : unitsForm a' ∈
      (trivial B Rˣ).flatConnections 𝓘(ℝ, R) (𝓘(ℝ, B).prod 𝓘(ℝ, R)) hP) :
    (Quot.mk _ (ofPotential hP ha) : GaugeModuli.{u} 𝓘(ℝ, B) 𝓘(ℝ, R) Rˣ B) =
        Quot.mk _ (ofPotential hP ha') ↔
      ∃ g : B → Rˣ, ContMDiff 𝓘(ℝ, B) 𝓘(ℝ, R) ∞ g ∧ ∀ b v : B, a' b v =
        ↑(g b)⁻¹ * a b v * ↑(g b) + ↑(g b)⁻¹ * fderiv ℝ (fun x : B => (g x : R)) b v :=
  (mk_eq_mk_iff _ hP ⟨_, ha⟩ ⟨_, ha'⟩).trans (ConnectionSanity.gaugeClasses_mk_unitsForm_eq_iff
    ((ConnectionSanity.isConnection_unitsForm_iff a).1 ha.1)
    ((ConnectionSanity.isConnection_unitsForm_iff a').1 ha'.1))

/-- On the trivial bundle of `ℝˣ` over the line with the potential `a dt` the horizontal lift of the
unit interval from `1` is `e ^ (-a t)`. -/
theorem isHorizontalLift_line (a : ℝ)
    {hP : (trivial ℝ ℝˣ).IsSmooth 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ))}
    (ha : unitsForm (fun _ : ℝ => a • ContinuousLinearMap.id ℝ ℝ) ∈
      (trivial ℝ ℝˣ).flatConnections 𝓘(ℝ, ℝ) (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) hP) :
    (ofPotential hP ha).IsHorizontalLift id
      fun t => (t, Units.mk0 (Real.exp (-(a * t))) (Real.exp_ne_zero _)) := by
  have hd : ∀ t, HasDerivAt (fun t => Real.exp (-(a * t))) (-(a * Real.exp (-(a * t)))) t :=
    fun t => ((((hasDerivAt_id t).const_mul a).neg).exp).congr_deriv (by simp [mul_comm])
  refine (isHorizontalLift_iff ha (γ := id) (v := fun _ => 1) (ContMDiff.contMDiffOn ?_)
    (fun t _ => hasDerivWithinAt_id t _) fun t _ => (hd t).hasDerivWithinAt).2 fun t _ => ?_
  · refine contMDiff_id.prodMk (ContMDiff.of_comp_isOpenEmbedding Units.isOpenEmbedding_val ?_)
    exact (Real.contDiff_exp.comp (contDiff_const.mul contDiff_id).neg).contMDiff
  · simp

/-- **A connection that is not flat.**  No diffeomorphism of the total spaces carries a flat
connection to the connection with the potential `x dy` on the product of the plane and the group
`ℝˣ`, whose curvature is `dx ∧ dy`. -/
theorem not_forall_form_eq_fst_smul_snd (X : FlatBundle.{0} 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ) ℝˣ (ℝ × ℝ))
    (Φ : (trivial (ℝ × ℝ) ℝˣ).E ≃ₘ⟮𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ), 𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ)⟯
      X.bundle.E) :
    ¬ ∀ p v, X.form (Φ p) (mfderiv (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ)) (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ)) Φ p v) =
      unitsForm (fun b : ℝ × ℝ => b.1 • ContinuousLinearMap.snd ℝ ℝ ℝ) p v := by
  intro h
  refine FlatConnectionSpaceSanity.unitsForm_fst_smul_snd_notMem_flatConnections
    (ConnectionSanity.isSmooth_trivialUnits (ℝ × ℝ) ℝ)
    ⟨ConnectionSanity.isConnection_unitsForm (contDiff_fst.smul contDiff_const), fun p v w => ?_⟩
  have hf : (fun p => X.form (Φ p) ∘L mfderiv (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ))
      (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ)) Φ p) = unitsForm fun b => b.1 • ContinuousLinearMap.snd ℝ ℝ ℝ :=
    funext fun p => ContinuousLinearMap.ext (h p)
  rw [← hf]
  exact (LieGroup.CurvatureFormSanity.curvatureForm_pullback_of_contMDiff
    (Φ.contMDiff.of_le (WithTop.coe_le_coe.2 le_top)) X.isFlat.1.contMDiff p v w).trans
      (X.isFlat.2 _ _ _)

end Potential

section Holonomy

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type w} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]
  [T2Space G] [CompactSpace G]
  {n : ℕ} [NeZero n] {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace n) M]
  [IsManifold (𝓡∂ n) ∞ M] [CompactSpace M] {x : M} {φ φ' : FundamentalGroup.Concat M x →* G}
  {A B : GaugeModuli.{w} (𝓡∂ n) I G M}

/-- Every flat connection on a compact manifold has a holonomy at every point. -/
theorem exists_hasHolonomy (A : GaugeModuli.{w} (𝓡∂ n) I G M) (x : M) :
    ∃ φ : FundamentalGroup.Concat M x →* G, A.HasHolonomy x φ := by
  obtain ⟨X, rfl⟩ := Quot.exists_rep A
  obtain ⟨φ, h⟩ := X.exists_hasHolonomy x
  exact ⟨φ, X, rfl, h⟩

/-- The holonomies of a class are the conjugates of one of them. -/
theorem hasHolonomy_iff (h : A.HasHolonomy x φ) :
    A.HasHolonomy x φ' ↔ HomConj.mk φ' = HomConj.mk φ := by
  obtain ⟨f, -, hf, -⟩ := GaugeModuli.exists_holonomyMap.{w} (n := n) (I := I) (G := G) x
  rw [hf, ← (hf A φ).1 h, eq_comm]

omit [TopologicalSpace G] [ChartedSpace H G] [LieGroup I ∞ G] [T2Space G] [CompactSpace G] in
/-- Conjugate homomorphisms have conjugate values. -/
theorem mk_apply_eq {π : Type*} [Group π] {φ φ' : π →* G} (h : HomConj.mk φ = HomConj.mk φ')
    (z : π) : ConjClasses.mk (φ z) = ConjClasses.mk (φ' z) := by
  obtain ⟨k, hk⟩ := Quotient.exact h
  exact ConjClasses.mk_eq_mk_iff_isConj.2 (isConj_iff.2 ⟨k, (DFunLike.congr_fun hk z).symm⟩)

/-- Over a connected manifold flat connections with the same holonomy are gauge equivalent. -/
theorem eq_of_hasHolonomy [ConnectedSpace M] (h : A.HasHolonomy x φ) (h' : B.HasHolonomy x φ) :
    A = B := by
  obtain ⟨f, -, hf, hinj⟩ := GaugeModuli.exists_holonomyMap.{w} (n := n) (I := I) (G := G) x
  exact hinj inferInstance (((hf A φ).1 h).trans ((hf B φ).1 h').symm)

omit [CompactSpace M] in
/-- Every homomorphism of the fundamental group is the holonomy of a flat connection. -/
theorem exists_hasHolonomy_of_hom [ConnectedSpace M] (φ : FundamentalGroup.Concat M x →* G) :
    ∃ A : GaugeModuli.{w} (𝓡∂ n) I G M, A.HasHolonomy x φ := by
  obtain ⟨X, h⟩ := FlatBundle.exists_of_hom (n := n) (I := I) φ
  exact ⟨_, X, rfl, h⟩

/-- **The moduli space is the space of representations up to conjugation**, as a topological
space. -/
theorem exists_homeomorph [I.Boundaryless] [T2Space M] [ConnectedSpace M] (x : M) :
    letI := Goldman.homConjTopology (FundamentalGroup.Concat M x) G
    ∃ e : HomConj (FundamentalGroup.Concat M x) G ≃ₜ GaugeModuli.{w} (𝓡∂ n) I G M,
      ∀ A φ, A.HasHolonomy x φ ↔ e (HomConj.mk φ) = A :=
  GaugeModuli.exists_homeomorph x

/-- Every flat connection has its holonomies in exactly one family of classes. -/
theorem existsUnique_mem_boundaryGaugeModuli {ι : Type*} {ℓ : ι → FundamentalGroup.Concat M x}
    (hℓ : RunsRoundBoundary (𝓡∂ n) ℓ) (A : GaugeModuli.{w} (𝓡∂ n) I G M) :
    ∃! C, A ∈ boundaryGaugeModuli (𝓡∂ n) I ℓ C := by
  obtain ⟨φ, h⟩ := exists_hasHolonomy A x
  exact ⟨fun j => ConjClasses.mk (φ (ℓ j)), ⟨hℓ, φ, h, fun _ => rfl⟩, fun C ⟨_, φ', h', hC⟩ =>
    funext fun j => (hC j).symm.trans (mk_apply_eq ((hasHolonomy_iff h).1 h') _)⟩

section Surface

variable {S : Type} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) ∞ S] {y : S} {ι : Type*} {o : Manifold.Orientation (𝓡∂ 2) S}
  {γ : ι → ℝ → S}

/-- **The source's condition.**  If the boundary is the disjoint union of the circles `γⱼ`, in the
direction of the boundary orientation, and `lⱼ` is the loop at `γⱼ 0` that runs once round `γⱼ`, then
the flat connections in question are those whose holonomy along `lⱼ` lies in `Cⱼ`.  So the base point
and the paths to the circles do not matter. -/
theorem mem_boundaryGaugeModuli_iff [CompactSpace S] {A : GaugeModuli.{w} (𝓡∂ 2) I G S}
    (hγ : ∀ j, Surface.IsPositiveBoundaryCircle o (γ j))
    (hd : Pairwise fun i j => Disjoint (range (γ i)) (range (γ j)))
    (hU : (⋃ j, range (γ j)) = (𝓡∂ 2).boundary S) (l : ∀ j, Path (γ j 0) (γ j 0))
    (hl : ∀ j (t : unitInterval), l j t = γ j t) (p : ∀ j, Path y (γ j 0))
    (C : ι → ConjClasses G) :
    A ∈ boundaryGaugeModuli (𝓡∂ 2) I (fun j => FundamentalGroup.Concat.mk
        ((p j).trans ((l j).trans (p j).symm))) C ↔
      ∀ j, ∃ φ, A.HasHolonomy (γ j 0) φ ∧
        ConjClasses.mk (φ (FundamentalGroup.Concat.mk (l j))) = C j := by
  obtain ⟨X, rfl⟩ := Quot.exists_rep A
  obtain ⟨q, τ, hq, hτ⟩ := X.exists_transport
  have h : ∀ {z : S} {φ : FundamentalGroup.Concat S z →* G},
      GaugeModuli.HasHolonomy (Quot.mk _ X) z φ ↔ HomConj.mk φ = HomConj.mk (τ.loopHom z) :=
    (mk_hasHolonomy_iff X).trans (FlatBundle.hasHolonomy_iff_homConj_eq hq hτ)
  have hp : ∀ j, ConjClasses.mk (τ.loopHom y (FundamentalGroup.Concat.mk
        ((p j).trans ((l j).trans (p j).symm)))) =
      ConjClasses.mk (τ.loopHom (γ j 0) (FundamentalGroup.Concat.mk (l j))) := fun j => by
    refine (ConjClasses.mk_eq_mk_iff_isConj.2 (isConj_iff.2 ⟨τ.toFun (p j), ?_⟩)).symm
    show τ.toFun (p j) * τ.toFun (l j) * (τ.toFun (p j))⁻¹ =
      τ.toFun ((p j).trans ((l j).trans (p j).symm))
    rw [τ.map_trans, τ.map_trans, τ.toFun_symm, mul_assoc]
  constructor
  · rintro ⟨-, φ, hφ, hC⟩ j
    exact ⟨τ.loopHom _, h.2 rfl, (hp j).symm.trans ((mk_apply_eq (h.1 hφ) _).symm.trans (hC j))⟩
  · intro h'
    refine ⟨⟨by simp, o, γ, fun j => (hγ j).imp_right fun h => ⟨h.1, h.2.1, h.2.2.2.2⟩, hd, hU,
      fun j => ⟨p j, l j, hl j, rfl⟩⟩, τ.loopHom y, h.2 rfl, fun j => ?_⟩
    obtain ⟨φ, hφ, hC⟩ := h' j
    exact (hp j).trans ((mk_apply_eq (h.1 hφ) _).symm.trans hC)

/-- Disjoint closed curves run round the components of their union. -/
theorem range_eq_connectedComponentIn {X : Type*} [TopologicalSpace X] [T2Space X] [Finite ι]
    {γ : ι → ℝ → X} (hγ : ∀ i, Continuous (γ i)) (hp : ∀ i, Function.Periodic (γ i) 1)
    (hd : Pairwise fun i j => Disjoint (range (γ i)) (range (γ j))) (j : ι) :
    range (γ j) = connectedComponentIn (⋃ i, range (γ i)) (γ j 0) := by
  have hc : ∀ i, IsClosed (range (γ i)) := fun i => by
    rw [← (hp i).image_Icc one_pos 0]
    exact (isCompact_Icc.image (hγ i)).isClosed
  have hU := subset_iUnion (fun i => range (γ i)) j
  refine ((isPreconnected_range (hγ j)).subset_connectedComponentIn (mem_range_self 0)
    hU).antisymm ?_
  have hj : ∀ i : {i // i ≠ j}, Disjoint (range (γ j)) (range (γ i)) := fun i => hd i.2.symm
  refine (isPreconnected_iff_subset_of_disjoint_closed.1 isPreconnected_connectedComponentIn
    (range (γ j)) (⋃ i : {i // i ≠ j}, range (γ i)) (hc j) (isClosed_iUnion_of_finite fun i => hc i)
    ((connectedComponentIn_subset _ _).trans (iUnion_subset fun i => ?_)) ?_).resolve_right
      fun h => ?_
  · by_cases hi : i = j
    · exact hi ▸ subset_union_left
    · exact (subset_iUnion (fun i : {i // i ≠ j} => range (γ i)) ⟨i, hi⟩).trans subset_union_right
  · rw [(disjoint_iUnion_right.2 hj).inter_eq, inter_empty]
  · exact disjoint_left.1 (disjoint_iUnion_right.2 hj) (mem_range_self 0)
      (h (mem_connectedComponentIn (hU (mem_range_self 0))))

omit [FiniteDimensional ℝ E] [T2Space G] [CompactSpace G] in
/-- **The boundary circles.**  If there is such a flat connection, the loops run round the boundary
circles of the surface in the direction of the boundary orientation, for one of its orientations. -/
theorem exists_isPositiveBoundaryCircle [T2Space S] [Finite ι] {ℓ : ι → FundamentalGroup.Concat S y}
    {C : ι → ConjClasses G} (h : (boundaryGaugeModuli.{w} (𝓡∂ 2) I ℓ C).Nonempty) :
    ∃ (o : Manifold.Orientation (𝓡∂ 2) S) (γ : ι → ℝ → S),
      (∀ j, Surface.IsPositiveBoundaryCircle o (γ j)) ∧
      (Pairwise fun i j => Disjoint (range (γ i)) (range (γ j))) ∧
      (⋃ j, range (γ j)) = (𝓡∂ 2).boundary S ∧
      ∀ j, ∃ (p : Path y (γ j 0)) (l : Path (γ j 0) (γ j 0)),
        (∀ t : unitInterval, l t = γ j t) ∧
          ℓ j = FundamentalGroup.Concat.mk (p.trans (l.trans p.symm)) := by
  obtain ⟨_, ⟨_, o, γ, hγ, hd, hU, hl⟩, -⟩ := h
  refine ⟨o, γ, fun j => ⟨(hγ j).1, (hγ j).2.1, (hγ j).2.2.1, ?_, ?_, (hγ j).2.2.2⟩, hd, hU, hl⟩
  · exact hU ▸ mem_iUnion.2 ⟨j, mem_range_self 0⟩
  · rw [← hU]
    exact range_eq_connectedComponentIn (fun i => (hγ i).1.continuous) (fun i => (hγ i).2.1) hd j

omit [FiniteDimensional ℝ E] [T2Space G] [CompactSpace G] in
/-- **The directions agree.**  Over an annulus no flat connection has its holonomies along two equal
loops, since the boundary circles run in opposite directions. -/
theorem boundaryGaugeModuli_annulus_eq_empty (hS : Surface.IsOfType S 0 2 0)
    (w : FundamentalGroup.Concat S y) (C : Fin 2 → ConjClasses G) :
    boundaryGaugeModuli.{w} (𝓡∂ 2) I (fun _ => w) C = ∅ := by
  have := hS.t2Space
  refine not_nonempty_iff_eq_empty.1 fun hC => ?_
  obtain ⟨o, hγ⟩ := exists_isPositiveBoundaryCircle hC
  obtain ⟨a, b, c, h⟩ : ∃ (a b : Fin 0 → FundamentalGroup.Concat S y)
      (c : Fin 2 → FundamentalGroup.Concat S y), Surface.IsStandardGeneratorSystem o y a b c :=
    (⟨o, hS⟩ : Surface.CompactOriented S 0 2).exists_isStandardGeneratorSystem y
  obtain ⟨s, hs⟩ := Surface.IsStandardGeneratorSystem.exists_perm_isConj_boundary (c := c) h hγ
  obtain ⟨f, hf⟩ := h.isPresentedBySurfaceRelation.exists_hom (A := Fin.elim0) (B := Fin.elim0)
    (C := ![Multiplicative.ofAdd (1 : ZMod 3), (Multiplicative.ofAdd 1)⁻¹]) (by simp)
  have hw : ∀ i, f w = f (c i) := fun i => by
    obtain ⟨j, rfl⟩ := s.surjective i
    exact isConj_iff_eq.1 (f.map_isConj (hs j))
  have e := (hw 0).symm.trans (hw 1)
  rw [show f (c 0) = _ from hf (Sum.inr 0), show f (c 1) = _ from hf (Sum.inr 1)] at e
  exact absurd e (by decide)

variable {g r : ℕ} {a b : Fin g → FundamentalGroup.Concat S y}
  {ℓ : Fin r → FundamentalGroup.Concat S y}

/-- The boundary loops of a standard system of generators run round the boundary circles. -/
theorem runsRoundBoundary (h : Surface.IsStandardGeneratorSystem o y a b ℓ) :
    RunsRoundBoundary (𝓡∂ 2) ℓ := by
  obtain ⟨γ, hγ, hd, hU, _, q, _, _, p, -, -, hl⟩ := h.2.1
  exact ⟨by simp, o, γ, fun j => (hγ j).imp_right fun h => ⟨h.1, h.2.1, h.2.2.2.2⟩, hd, hU,
    fun j => ⟨q.trans (p j), hl j⟩⟩

/-- **The source's description.**  On a surface with standard generators there are flat connections
with holonomy in the classes `C` round the boundary circles exactly when the surface relation has a
solution with boundary values in these classes. -/
theorem nonempty_boundaryGaugeModuli_iff [T2Space S] [CompactSpace S] [ConnectedSpace S]
    (h : Surface.IsStandardGeneratorSystem o y a b ℓ) (C : Fin r → ConjClasses G) :
    (boundaryGaugeModuli.{w} (𝓡∂ 2) I ℓ C).Nonempty ↔ ∃ (s t : Fin g → G) (c : Fin r → G),
      (∀ j, ConjClasses.mk (c j) = C j) ∧
        (List.ofFn fun i => ⁅s i, t i⁆).prod * (List.ofFn c).prod = 1 := by
  constructor
  · rintro ⟨A, -, φ, -, hC⟩
    refine ⟨φ ∘ a, φ ∘ b, φ ∘ ℓ, hC, ?_⟩
    have e : FreeGroup.lift (Sum.elim (Sum.elim a b) ℓ) ((List.ofFn fun i : Fin g =>
          ⁅(FreeGroup.of (Sum.inl (Sum.inl i)) : FreeGroup ((Fin g ⊕ Fin g) ⊕ Fin r)),
            FreeGroup.of (Sum.inl (Sum.inr i))⁆).prod *
        (List.ofFn fun j : Fin r => FreeGroup.of (Sum.inr j)).prod) = 1 := by
      rw [← MonoidHom.mem_ker, h.isPresentedBySurfaceRelation.2]
      exact Subgroup.subset_normalClosure rfl
    have e' := congrArg φ e
    rw [map_one, map_mul, map_mul, map_list_prod, map_list_prod, map_list_prod, map_list_prod,
      List.map_ofFn, List.map_ofFn, List.map_ofFn, List.map_ofFn] at e'
    refine Eq.trans ?_ e'
    simp [Function.comp_def, map_commutatorElement]
  · rintro ⟨s, t, c, hC, hrel⟩
    obtain ⟨φ, hφ⟩ := h.isPresentedBySurfaceRelation.exists_hom hrel
    obtain ⟨A, hA⟩ := exists_hasHolonomy_of_hom (n := 2) (I := I) φ
    exact ⟨A, runsRoundBoundary h, φ, hA, fun j =>
      (congrArg ConjClasses.mk (hφ (Sum.inr j))).trans (hC j)⟩

end Surface

/-- Over a disc only the class of `1` can be prescribed on the boundary. -/
theorem nonempty_boundaryGaugeModuli_disc : ∃ (S : Type) (_ : TopologicalSpace S)
    (_ : ChartedSpace (EuclideanHalfSpace 2) S) (_ : IsManifold (𝓡∂ 2) ∞ S)
    (o : Manifold.Orientation (𝓡∂ 2) S) (x : S) (a b : Fin 0 → FundamentalGroup.Concat S x)
    (ℓ : Fin 1 → FundamentalGroup.Concat S x),
    Surface.IsOfType S 0 1 0 ∧ Surface.IsStandardGeneratorSystem o x a b ℓ ∧
      ∀ C : ConjClasses G,
        (boundaryGaugeModuli.{w} (𝓡∂ 2) I ℓ fun _ => C).Nonempty ↔ C = ConjClasses.mk 1 := by
  obtain ⟨S, _, _, _, o, x, a, b, ℓ, hS, h⟩ := Surface.exists_isStandardGeneratorSystem_bounded 0 0
  have := hS.t2Space
  have := hS.compactSpace
  have := hS.connectedSpace
  refine ⟨S, _, _, _, o, x, a, b, ℓ, hS, h, fun C => ?_⟩
  rw [nonempty_boundaryGaugeModuli_iff h]
  constructor
  · rintro ⟨s, t, c, hC, e⟩
    rw [← hC 0, show c 0 = 1 by simpa using e]
  · rintro rfl
    exact ⟨1, 1, 1, fun _ => rfl, by simp⟩

/-- Over an annulus the classes prescribed on the two boundary circles are inverse to each other,
since the circles run in opposite directions. -/
theorem nonempty_boundaryGaugeModuli_annulus : ∃ (S : Type) (_ : TopologicalSpace S)
    (_ : ChartedSpace (EuclideanHalfSpace 2) S) (_ : IsManifold (𝓡∂ 2) ∞ S)
    (o : Manifold.Orientation (𝓡∂ 2) S) (x : S) (a b : Fin 0 → FundamentalGroup.Concat S x)
    (ℓ : Fin 2 → FundamentalGroup.Concat S x),
    Surface.IsOfType S 0 2 0 ∧ Surface.IsStandardGeneratorSystem o x a b ℓ ∧ ∀ c d : G,
      (boundaryGaugeModuli.{w} (𝓡∂ 2) I ℓ ![ConjClasses.mk c, ConjClasses.mk d]).Nonempty ↔
        IsConj d c⁻¹ := by
  obtain ⟨S, _, _, _, o, x, a, b, ℓ, hS, h⟩ := Surface.exists_isStandardGeneratorSystem_bounded 0 1
  have := hS.t2Space
  have := hS.compactSpace
  have := hS.connectedSpace
  refine ⟨S, _, _, _, o, x, a, b, ℓ, hS, h, fun c d => ?_⟩
  rw [nonempty_boundaryGaugeModuli_iff h]
  constructor
  · rintro ⟨s, t, k, hC, e⟩
    have hk : k 1 = (k 0)⁻¹ := eq_inv_of_mul_eq_one_right (by simpa using e)
    obtain ⟨u, hu⟩ := isConj_iff.1 (ConjClasses.mk_eq_mk_iff_isConj.1 (hC 0))
    refine (ConjClasses.mk_eq_mk_iff_isConj.1 (hC 1)).symm.trans (isConj_iff.2 ⟨u, ?_⟩)
    rw [hk, ← hu]
    group
  · intro h'
    refine ⟨1, 1, ![c, c⁻¹], fun j => ?_, by simp⟩
    fin_cases j
    · rfl
    · exact ConjClasses.mk_eq_mk_iff_isConj.2 h'.symm

end Holonomy

section Product

attribute [local instance] trivialChartedSpace isManifold_trivial

/-- **The source's flat connections.**  Over a surface with boundary every flat connection of a
connected group is gauge equivalent to one on the product of the surface and the group. -/
theorem exists_trivial {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    {G : Type} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G] [ContinuousMul G]
    [T2Space G] [CompactSpace G] [ConnectedSpace G]
    {S : Type} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S] [IsManifold (𝓡∂ 2) ∞ S]
    [CompactSpace S] [T2Space S] [ConnectedSpace S] {x : S} {g r : ℕ}
    {a b : Fin g → FundamentalGroup.Concat S x} {ℓ : Fin (r + 1) → FundamentalGroup.Concat S x}
    (h : Surface.IsPresentedBySurfaceRelation a b ℓ) (A : GaugeModuli.{0} (𝓡∂ 2) I G S) :
    ∃ Θ : (trivial S G).flatConnections I ((𝓡∂ 2).prod I) (isSmooth_trivial (𝓡∂ 2) I S G),
      Quot.mk _ ⟨trivial S G, isSmooth_trivial (𝓡∂ 2) I S G, Θ.1, Θ.2⟩ = A :=
  GaugeModuli.exists_trivial h A

end Product

end

end FlatConnection.GaugeModuliSanity
