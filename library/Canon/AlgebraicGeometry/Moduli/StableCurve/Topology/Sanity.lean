/-
Tests for the topology of the Deligne–Mumford space.
-/
import Canon.AlgebraicGeometry.Moduli.StableCurve.Topology
import Canon.Geometry.Manifold.RiemannSurface.Moduli.Sanity
import Canon.Models.RiemannSphereOnePoint
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Complex.Conformal
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Analysis.SpecificLimits.RCLike
import Mathlib.LinearAlgebra.Determinant
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
import Mathlib.Topology.MetricSpace.Contracting
import Canon.Lemmas.ComplementaryLemmas.StableCurve.ConformalBijection
import Canon.Lemmas.StableMappingClass.Moduli.Assembly.Compact
import Canon.Lemmas.StableMappingClass.Moduli.Assembly.ThreePoints
import Canon.Lemmas.StableMappingClass.Moduli.Maps.Deformation
import Canon.Lemmas.StableMappingClass.Moduli.Rigidity.Hausdorff
import Canon.Lemmas.StableMappingClass.Moduli.Lefschetz.Topology

/-!
# Tests for the topology of the Deligne–Mumford space

* pointed spheres and a sphere with one node are stable curves (`pointedSphere`, `nodalSphere`,
  `twoSpheres`);
* a curve is a deformation of itself (`isDeformationWithin_refl`);
* the smooth curves form an open set, which for four points on a sphere is proper
  (`isOpen_smooth`, `mk_twoSpheres_notMem_smooth`), so the topology is not indiscrete;
* only the identity fixes three points of the sphere (`apply_eq_self_of_fixes`), so moving a
  marked point gives a new curve (`mk_fourPointSphere_ne`);
* a deformation that is conformal on the whole sphere is a biholomorphism, so two positions of the
  fourth point have none (`not_isDeformationWithin_univ_zero`): the complex structure is seen;
* by the length–area inequality an open set contains one position of the fourth point and not
  another (`exists_isOpen_separating_fourPointSphere`);
* a deformation is injective over the smooth points: where its inverse is not almost conformal it
  may distort, but not fold (`exists_not_isDeformationWithin_outside_disc`);
* a small motion of a marked point is a deformation, so no such point is open
  (`exists_isDeformationWithin_fourPointSphere`, `not_isOpen_singleton_fourPointSphere`): the
  topology is not discrete;
* four points on a sphere degenerate to two spheres joined at a node, so the nodal curve is in the
  closure of the smooth ones (`exists_fourPointSphere_mem_of_twoSpheres_mem`,
  `mk_twoSpheres_mem_closure_smooth`), but four fixed points are not close to it
  (`exists_not_isDeformationWithin_twoSpheres`).
-/

noncomputable section

namespace StableNodalCurve.TopologySanity

open Set Function Filter Topology OnePoint Canon.Models.RiemannSphereOnePoint MeasureTheory
open scoped Manifold ComplexConjugate

variable {g n : ℕ}

/-- The sphere is preconnected. -/
instance preconnected_sphere : PreconnectedSpace (OnePoint ℂ) := inferInstance

/-- A connected component of the sphere has genus zero. -/
theorem genus_component (x : OnePoint ℂ) : Surface.genus (connectedComponent x) = 0 :=
  genus_eq_zero_of_homeomorph
    ((Homeomorph.setCongr (connectedComponent_sphere x)).trans (Homeomorph.Set.univ _))

/-- The genus sum of the sphere is zero and it has one component. -/
theorem genus_sum_sphere :
    (∑ᶠ K : ConnectedComponents (OnePoint ℂ),
      Surface.genus {x // ConnectedComponents.mk x = K}) = 0 ∧
      Nat.card (ConnectedComponents (OnePoint ℂ)) = 1 := by
  have : Subsingleton (ConnectedComponents (OnePoint ℂ)) := inferInstance
  refine ⟨finsum_eq_zero_of_forall_eq_zero fun K => ?_, ?_⟩
  · exact genus_eq_zero_of_homeomorph
      ((Homeomorph.setCongr (s := {x | ConnectedComponents.mk x = K}) (t := univ)
        (eq_univ_of_forall fun x => Subsingleton.elim _ _)).trans (Homeomorph.Set.univ _))
  · exact Nat.card_eq_one_iff_unique.2 ⟨inferInstance, ⟨ConnectedComponents.mk ∞⟩⟩

/-- The sphere with `n ≥ 3` marked points. -/
abbrev pointedSphere (m : Fin n → OnePoint ℂ) (hm : Injective m) (hn : 3 ≤ n) :
    StableNodalCurve 0 n where
  carrier := OnePoint ℂ
  nodes := 0
  node k := k.elim0
  mark := m
  injective_branch p := p.1.elim0
  injective_mark := hm
  mark_ne_branch _ p := p.1.elim0
  connected := Function.Surjective.connectedSpace Quot.mk_surjective continuous_quot_mk
  genus_eq := by rw [genus_sum_sphere.1, genus_sum_sphere.2]
  stable x _ := by
    have e : ∀ i, m i ∈ connectedComponent x := fun i => by
      rw [connectedComponent_sphere]; trivial
    rw [genus_component, Nat.card_congr (Equiv.subtypeUnivEquiv e), Nat.card_fin]
    omega

/-- The sphere with `0` and `∞` glued and `1` marked: a stable curve of genus one. -/
abbrev nodalSphere : StableNodalCurve 1 1 where
  carrier := OnePoint ℂ
  nodes := 1
  node _ := (((0 : ℂ) : OnePoint ℂ), ∞)
  mark _ := ((1 : ℂ) : OnePoint ℂ)
  injective_branch := by
    rintro ⟨a, ba⟩ ⟨b, bb⟩ h
    have := Subsingleton.elim a b
    cases ba <;> cases bb <;> simp_all
  injective_mark _ _ _ := Subsingleton.elim _ _
  mark_ne_branch _ p := by cases p.2 <;> simp
  connected := Function.Surjective.connectedSpace Quot.mk_surjective continuous_quot_mk
  genus_eq := by rw [genus_sum_sphere.1, genus_sum_sphere.2]
  stable x _ := by
    have e : ∀ y : OnePoint ℂ, y ∈ connectedComponent x := fun y => by
      rw [connectedComponent_sphere]; trivial
    rw [genus_component, Nat.card_congr (Equiv.subtypeUnivEquiv fun i => e _),
      Nat.card_congr (Equiv.subtypeUnivEquiv fun p => e _), Nat.card_eq_fintype_card,
      Nat.card_eq_fintype_card]
    simp

/-- Every curve is a deformation of itself. -/
theorem isDeformationWithin_refl (C : StableNodalCurve g n) (K : Set C.carrier) {ε : ℝ}
    (hε : 0 ≤ ε) : C.IsDeformationWithin K ε C := by
  refine ⟨ContinuousMap.id _, surjective_id, fun _ => rfl, mapsTo_id _, injective_id.injOn,
    fun p hp => Or.inl ⟨p, hp, by simp⟩, univ, id, isOpen_univ, subset_univ _,
    contMDiff_id.contMDiffOn, fun _ _ => rfl, fun x _ L hL => ?_⟩
  obtain rfl : L = ContinuousLinearMap.id ℝ ℂ := hL.trans mfderiv_id
  refine ⟨bijective_id, ?_⟩
  simp only [ContinuousLinearMap.id_apply, Complex.I_mul_I]
  rw [show ((1 : ℂ) + -1) = 0 by ring, norm_zero]
  positivity

/-- The smooth curves. -/
def smoothLocus (g n : ℕ) : Set (StableNodalCurve.Moduli g n) :=
  {p | ∀ C, Moduli.mk C = p → C.nodes = 0}

/-- The smooth curves form an open set. -/
theorem isOpen_smooth : IsOpen (smoothLocus g n) := by
  intro C hC
  have h0 : C.nodes = 0 := hC C rfl
  refine ⟨∅, isCompact_empty, empty_disjoint _, 1, one_pos, fun D hD E hE => ?_⟩
  rw [StableNodalCurve.Moduli.nodes_eq_of_mk_eq hE]
  obtain ⟨f, -, -, hf, -⟩ := hD
  by_contra hne
  obtain ⟨k, -⟩ := hf ⟨⟨0, Nat.pos_of_ne_zero hne⟩, rfl⟩
  exact (h0 ▸ k).elim0

/-- A smooth curve lies in the smooth locus. -/
theorem mk_pointedSphere_mem_smooth (m : Fin n → OnePoint ℂ) (hm : Injective m) (hn : 3 ≤ n) :
    Moduli.mk (pointedSphere m hm hn) ∈ smoothLocus 0 n :=
  fun _ hC => StableNodalCurve.Moduli.nodes_eq_of_mk_eq hC

/-- A nodal curve does not lie in it. -/
theorem mk_nodalSphere_notMem_smooth : Moduli.mk nodalSphere ∉ smoothLocus 1 1 := fun h =>
  absurd (h _ rfl) one_ne_zero

/-! ### Two spheres joined at a node -/

/-- The marks of `twoSpheres`: `0` and `1` on each sphere. -/
def twoSphereMark (i : Fin 4) : OnePoint ℂ ⊕ OnePoint ℂ :=
  ![Sum.inl ((0 : ℂ) : OnePoint ℂ), Sum.inl ((1 : ℂ) : OnePoint ℂ),
    Sum.inr ((0 : ℂ) : OnePoint ℂ), Sum.inr ((1 : ℂ) : OnePoint ℂ)] i

/-- A component of two spheres. -/
theorem component_sum (x : OnePoint ℂ ⊕ OnePoint ℂ) :
    connectedComponent x = {y | y.isLeft = x.isLeft} := by
  have hcont : Continuous (Sum.isLeft : OnePoint ℂ ⊕ OnePoint ℂ → Bool) :=
    continuous_sum_dom.2 ⟨continuous_const, continuous_const⟩
  refine subset_antisymm ?_ ?_
  · intro y hy
    exact (isPreconnected_connectedComponent.image _ hcont.continuousOn).subsingleton
      (mem_image_of_mem _ hy) (mem_image_of_mem _ mem_connectedComponent)
  · rcases x with a | a
    · rintro (b | b) h
      · exact (isPreconnected_range continuous_inl).subset_connectedComponent
          (mem_range_self a) (mem_range_self b)
      · simp at h
    · rintro (b | b) h
      · simp at h
      · exact (isPreconnected_range continuous_inr).subset_connectedComponent
          (mem_range_self a) (mem_range_self b)

/-- Each component of two spheres has genus zero. -/
theorem genus_component_sum (x : OnePoint ℂ ⊕ OnePoint ℂ) :
    Surface.genus (connectedComponent x) = 0 := by
  refine genus_eq_zero_of_homeomorph ((Homeomorph.setCongr (component_sum x)).trans ?_)
  rcases x with a | a
  · exact ((Homeomorph.setCongr (t := range Sum.inl)
      (by ext (b | b) <;> simp)).trans IsEmbedding.inl.toHomeomorph.symm)
  · exact ((Homeomorph.setCongr (t := range Sum.inr)
      (by ext (b | b) <;> simp)).trans IsEmbedding.inr.toHomeomorph.symm)

/-- Two spheres joined at their points `∞`, each with marks at `0` and `1`. -/
abbrev twoSpheres : StableNodalCurve 0 4 where
  carrier := OnePoint ℂ ⊕ OnePoint ℂ
  nodes := 1
  node _ := (Sum.inl ∞, Sum.inr ∞)
  mark := twoSphereMark
  injective_branch := by
    rintro ⟨a, ba⟩ ⟨b, bb⟩ h
    have := Subsingleton.elim a b
    cases ba <;> cases bb <;> simp_all
  injective_mark := by
    intro a b h
    fin_cases a <;> fin_cases b <;> simp_all [twoSphereMark]
  mark_ne_branch i p := by
    fin_cases i <;> cases p.2 <;> simp [twoSphereMark]
  connected := by
    set r : OnePoint ℂ ⊕ OnePoint ℂ → OnePoint ℂ ⊕ OnePoint ℂ → Prop :=
      fun x y => ∃ _k : Fin 1, (Sum.inl ∞, Sum.inr ∞) = (x, y) with hr
    have h1 := isPreconnected_range (continuous_quot_mk (r := r) |>.comp continuous_inl)
    have h2 := isPreconnected_range (continuous_quot_mk (r := r) |>.comp continuous_inr)
    have heq : Quot.mk r (Sum.inl ∞) = Quot.mk r (Sum.inr ∞) := Quot.sound ⟨0, rfl⟩
    have hu : range (Quot.mk r ∘ Sum.inl) ∪ range (Quot.mk r ∘ Sum.inr) = univ := by
      refine eq_univ_of_forall fun q => ?_
      obtain ⟨a | a, rfl⟩ := Quot.exists_rep q
      · exact Or.inl ⟨a, rfl⟩
      · exact Or.inr ⟨a, rfl⟩
    exact {
      toPreconnectedSpace := ⟨hu ▸ h1.union _ ⟨∞, rfl⟩ ⟨∞, heq.symm⟩ h2⟩
      toNonempty := ⟨Quot.mk r (Sum.inl ∞)⟩ }
  genus_eq := by
    let F : ConnectedComponents (OnePoint ℂ ⊕ OnePoint ℂ) → Bool := fun K =>
      Quotient.liftOn' K Sum.isLeft fun a b hab => by
        have hab' : connectedComponent a = connectedComponent b := hab
        rw [component_sum, component_sum] at hab'
        exact hab'.subset (rfl : a.isLeft = a.isLeft)
    have hF : Bijective F := by
      refine ⟨fun K K' h => ?_, fun b => ?_⟩
      · obtain ⟨a, rfl⟩ := ConnectedComponents.surjective_coe K
        obtain ⟨b, rfl⟩ := ConnectedComponents.surjective_coe K'
        have h' : a.isLeft = b.isLeft := h
        rw [ConnectedComponents.coe_eq_coe, component_sum, component_sum, h']
      · cases b
        · exact ⟨ConnectedComponents.mk (Sum.inr ∞), rfl⟩
        · exact ⟨ConnectedComponents.mk (Sum.inl ∞), rfl⟩
    rw [finsum_eq_zero_of_forall_eq_zero fun K => ?_, Nat.card_congr (Equiv.ofBijective F hF)]
    · simp
    · obtain ⟨a, rfl⟩ := ConnectedComponents.surjective_coe K
      rw [← genus_component_sum a]
      exact surface_genus_congr (Homeomorph.subtype (Homeomorph.refl _) fun _ =>
        ConnectedComponents.coe_eq_coe')
  stable x _ := by
    rw [genus_component_sum]
    refine le_trans (show 3 ≤ 2 + 1 by norm_num) (Nat.add_le_add
      (Finite.one_lt_card_iff_nontrivial.2 ?_)
      (Nat.card_pos_iff.2 ⟨?_, inferInstance⟩))
    · rcases x with a | a
      · exact ⟨⟨0, by rw [component_sum]; rfl⟩, ⟨1, by rw [component_sum]; rfl⟩, by simp⟩
      · exact ⟨⟨2, by rw [component_sum]; rfl⟩, ⟨3, by rw [component_sum]; rfl⟩, by simp⟩
    · rcases x with a | a
      · exact ⟨⟨(0, false), by rw [component_sum]; rfl⟩⟩
      · exact ⟨⟨(0, true), by rw [component_sum]; rfl⟩⟩

/-- Two spheres with a node do not lie in the smooth locus, while four points on one sphere
do. -/
theorem mk_twoSpheres_notMem_smooth : Moduli.mk twoSpheres ∉ smoothLocus 0 4 := fun h =>
  absurd (h _ rfl) one_ne_zero

/-! ### Rigidity of three points -/

/-- A biholomorphism of the sphere in the coordinate of the plane at a finite value. -/
theorem differentiableAt_chartZero (e : RiemannSurface.Biholomorph (OnePoint ℂ) (OnePoint ℂ))
    (z : ℂ) {w : ℂ} (hw : e.toEquiv z = w) :
    DifferentiableAt ℂ (fun z : ℂ => chartZero (e.toEquiv (z : OnePoint ℂ))) z := by
  have h := (e.mdifferentiable_toFun (z : OnePoint ℂ))
  rw [mdifferentiableAt_iff] at h
  have hc : chartAt ℂ ((z : OnePoint ℂ)) = chartZero := rfl
  have hc' : chartAt ℂ (e.toEquiv (z : OnePoint ℂ)) = chartZero := by rw [hw]; rfl
  have h2 := h.2
  simp only [writtenInExtChartAt, extChartAt, OpenPartialHomeomorph.extend,
    modelWithCornersSelf_partialEquiv, PartialEquiv.trans_refl, modelWithCornersSelf_coe,
    range_id, differentiableWithinAt_univ, hc, Equiv.toFun_as_coe, hc'] at h2
  simpa [Function.comp_def] using h2

/-- A biholomorphism of the sphere that fixes `∞` in the coordinate at infinity. -/
theorem differentiableAt_chartInfty (e : RiemannSurface.Biholomorph (OnePoint ℂ) (OnePoint ℂ))
    (he : e.toEquiv ∞ = ∞) :
    DifferentiableAt ℂ (fun w : ℂ => chartInfty (e.toEquiv (chartInfty.symm w))) 0 := by
  have h := (e.mdifferentiable_toFun (∞ : OnePoint ℂ))
  rw [mdifferentiableAt_iff] at h
  have hc : chartAt ℂ (∞ : OnePoint ℂ) = chartInfty := rfl
  have hc' : chartAt ℂ (e.toEquiv (∞ : OnePoint ℂ)) = chartInfty := by rw [he]; rfl
  have h2 := h.2
  simp only [writtenInExtChartAt, extChartAt, OpenPartialHomeomorph.extend,
    modelWithCornersSelf_partialEquiv, PartialEquiv.trans_refl, modelWithCornersSelf_coe,
    range_id, differentiableWithinAt_univ, hc, Equiv.toFun_as_coe, hc'] at h2
  simpa [Function.comp_def, chartInfty_apply, chartZero_coe] using h2

/-- The coordinate at infinity of a point `1 / w`. -/
theorem chartInfty_symm_coe {w : ℂ} (hw : w ≠ 0) :
    chartInfty.symm w = ((w⁻¹ : ℂ) : OnePoint ℂ) := by
  rw [chartInfty_symm_apply, sphereInv_coe_of_ne hw]

/-- The coordinate at infinity of a finite point. -/
theorem chartInfty_coe {z : ℂ} (hz : z ≠ 0) : chartInfty (z : OnePoint ℂ) = z⁻¹ := by
  rw [chartInfty_apply, sphereInv_coe_of_ne hz, chartZero_coe]

/-- The coordinate at infinity of `∞` is `0`. -/
theorem chartInfty_infty : chartInfty (∞ : OnePoint ℂ) = 0 := by
  rw [chartInfty_apply, sphereInv_infty, chartZero_coe]

/-- **Only the identity fixes `0`, `1` and `∞`.** -/
theorem apply_eq_self_of_fixes (e : RiemannSurface.Biholomorph (OnePoint ℂ) (OnePoint ℂ))
    (h0 : e.toEquiv ((0 : ℂ) : OnePoint ℂ) = ((0 : ℂ) : OnePoint ℂ))
    (h1 : e.toEquiv ((1 : ℂ) : OnePoint ℂ) = ((1 : ℂ) : OnePoint ℂ))
    (hi : e.toEquiv ∞ = ∞) (x : OnePoint ℂ) : e.toEquiv x = x := by
  have hi' : e.toEquiv.symm ∞ = ∞ := (Equiv.symm_apply_eq _).2 hi.symm
  let f : ℂ → ℂ := fun z => chartZero (e.toEquiv (z : OnePoint ℂ))
  have hf : ∀ z : ℂ, e.toEquiv (z : OnePoint ℂ) = f z := fun z => by
    obtain ⟨w, hw⟩ := OnePoint.ne_infty_iff_exists.1
      (fun h => OnePoint.coe_ne_infty z (e.toEquiv.injective (h.trans hi.symm)))
    simp only [f, ← hw, chartZero_coe]
  have hfd : Differentiable ℂ f := fun z => differentiableAt_chartZero e z (hf z)
  have hf0 : f 0 = 0 := OnePoint.coe_injective ((hf 0).symm.trans h0)
  have hf1 : f 1 = 1 := OnePoint.coe_injective ((hf 1).symm.trans h1)
  have hfz : ∀ z, z ≠ 0 → f z ≠ 0 := fun z hz hfz => hz (OnePoint.coe_injective
    (e.toEquiv.injective ((hf z).trans ((congrArg _ hfz).trans h0.symm))))
  let H : ℂ → ℂ := fun w => chartInfty (e.toEquiv (chartInfty.symm w))
  let K : ℂ → ℂ := fun w => chartInfty (e.toEquiv.symm (chartInfty.symm w))
  have hHd : DifferentiableAt ℂ H 0 := differentiableAt_chartInfty e hi
  have hKd : DifferentiableAt ℂ K 0 := differentiableAt_chartInfty (biholomorphSymm e) hi'
  have hinf : chartInfty.symm (0 : ℂ) = ∞ := by rw [chartInfty_symm_apply, sphereInv_zero]
  have hH0 : H 0 = 0 := by simp only [H, hinf, hi, chartInfty_infty]
  have hHw : ∀ w, w ≠ 0 → H w = (f w⁻¹)⁻¹ := fun w hw => by
    simp only [H, chartInfty_symm_coe hw, hf, chartInfty_coe (hfz _ (inv_ne_zero hw))]
  have hKH : ∀ w, K (H w) = w := fun w => by
    rcases eq_or_ne w 0 with rfl | hw
    · rw [hH0]; simp only [K, hinf, hi', chartInfty_infty]
    · rw [hHw w hw]
      simp only [K]
      rw [chartInfty_symm_coe (inv_ne_zero (hfz _ (inv_ne_zero hw))), inv_inv, ← hf,
        Equiv.symm_apply_apply, chartInfty_coe (inv_ne_zero hw), inv_inv]
  have hc : deriv H 0 ≠ 0 := by
    intro h
    have h2 := ((hH0.symm ▸ hKd.hasDerivAt : HasDerivAt K (deriv K 0) (H 0))).comp 0
      hHd.hasDerivAt
    rw [h, mul_zero] at h2
    have h3 : HasDerivAt (fun w : ℂ => w) 0 0 := by
      refine h2.congr_of_eventuallyEq (Eventually.of_forall fun w => (hKH w).symm)
    exact zero_ne_one (h3.unique (hasDerivAt_id' 0))
  have hg : Differentiable ℂ (dslope f 0) := differentiableOn_univ.1
    ((Complex.differentiableOn_dslope univ_mem).2 hfd.differentiableOn)
  have hlim : Tendsto (dslope f 0) (cocompact ℂ) (𝓝 (deriv H 0)⁻¹) := by
    have h2 : Tendsto (fun z : ℂ => (slope H 0 z⁻¹)⁻¹) (cocompact ℂ) (𝓝 (deriv H 0)⁻¹) := by
      refine ((hasDerivAt_iff_tendsto_slope.1 hHd.hasDerivAt).comp ?_).inv₀ hc
      rw [← Metric.cobounded_eq_cocompact]
      exact tendsto_inv₀_cobounded'
    refine h2.congr' ?_
    filter_upwards [(isCompact_singleton (x := (0 : ℂ))).compl_mem_cocompact] with z hz
    have hz' : z ≠ 0 := hz
    rw [dslope_of_ne _ hz', slope_def_field, slope_def_field, hf0, hH0,
      hHw _ (inv_ne_zero hz'), inv_inv]
    simp [div_eq_mul_inv, mul_comm]
  have hconst : ∀ z, dslope f 0 z = (deriv H 0)⁻¹ := fun z =>
    hg.apply_eq_of_tendsto_cocompact z hlim
  have hfid : ∀ z, f z = z := fun z => by
    rcases eq_or_ne z 0 with rfl | hz
    · exact hf0
    · have h := (hconst z).trans (hconst 1).symm
      rw [dslope_of_ne _ hz, dslope_of_ne _ one_ne_zero, slope_def_field, slope_def_field, hf0,
        hf1] at h
      simpa [div_eq_iff hz] using h
  induction x using OnePoint.rec with
  | infty => exact hi
  | coe z => rw [hf z, hfid z]

/-! ### Four points on a sphere -/

/-- The marks `0`, `1`, `∞`, `c`. -/
def fourMarks (c : ℂ) (i : Fin 4) : OnePoint ℂ :=
  ![((0 : ℂ) : OnePoint ℂ), ((1 : ℂ) : OnePoint ℂ), ∞, (c : OnePoint ℂ)] i

/-- The marks are distinct when `c` is neither `0` nor `1`. -/
theorem injective_fourMarks {c : ℂ} (h0 : c ≠ 0) (h1 : c ≠ 1) : Injective (fourMarks c) := by
  intro a b h
  fin_cases a <;> fin_cases b <;> simp_all [fourMarks, eq_comm]

/-- The sphere with the marks `0`, `1`, `∞`, `c`. -/
abbrev fourPointSphere (c : ℂ) (h0 : c ≠ 0) (h1 : c ≠ 1) : StableNodalCurve 0 4 :=
  pointedSphere (fourMarks c) (injective_fourMarks h0 h1) (by norm_num)

/-- Different positions of the fourth point give different curves. -/
theorem mk_fourPointSphere_ne {a b : ℂ} (ha0 : a ≠ 0) (ha1 : a ≠ 1) (hb0 : b ≠ 0) (hb1 : b ≠ 1)
    (hab : a ≠ b) : Moduli.mk (fourPointSphere a ha0 ha1) ≠ Moduli.mk (fourPointSphere b hb0 hb1) :=
  by
  intro h
  let P : StableNodalCurve.Moduli 0 4 → Prop := Quot.lift
    (fun D => ∃ e : RiemannSurface.Biholomorph (OnePoint ℂ) D.carrier,
      ∀ i, D.mark i = e.toEquiv (fourMarks a i)) fun C D hCD => by
    obtain ⟨e, -, -, hm⟩ := hCD
    refine propext ⟨fun ⟨e', he'⟩ => ⟨biholomorphTrans e' e, fun i => ?_⟩,
      fun ⟨e', he'⟩ => ⟨biholomorphTrans e' (biholomorphSymm e), fun i => ?_⟩⟩
    · rw [hm, he' i]; rfl
    · show C.mark i = e.toEquiv.symm (e'.toEquiv (fourMarks a i))
      rw [← he' i, hm, Equiv.symm_apply_apply]
  have hP : P (Moduli.mk (fourPointSphere a ha0 ha1)) :=
    ⟨biholomorphRefl _, fun _ => rfl⟩
  rw [h] at hP
  obtain ⟨e, he⟩ := hP
  have hfix := apply_eq_self_of_fixes e (he 0).symm (he 1).symm (he 2).symm
    ((a : ℂ) : OnePoint ℂ)
  exact hab (OnePoint.coe_injective (hfix.symm.trans (he 3).symm))

/-- A map of the sphere whose real derivative is bijective and conformal everywhere is complex
differentiable. -/
theorem mdifferentiableAt_of_conformal (h : OnePoint ℂ → OnePoint ℂ) (x : OnePoint ℂ)
    (hd : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) h x)
    (hL : ∀ L : ℂ →L[ℝ] ℂ, L = mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) h x →
      Bijective L ∧ ‖L 1 + Complex.I * L Complex.I‖ ≤ 0) :
    MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) h x ∧
      ∃ D : ℂ, D ≠ 0 ∧ HasDerivAt (fun w => chartAt ℂ (h x) (h ((chartAt ℂ x).symm w))) D
        (chartAt ℂ x x) := by
  set w₀ := chartAt ℂ x x with hw₀
  set F : ℂ → ℂ := fun w => chartAt ℂ (h x) (h ((chartAt ℂ x).symm w)) with hF
  obtain ⟨L₀, hL₀⟩ : ∃ L₀ : ℂ →L[ℝ] ℂ, L₀ = mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) h x := ⟨_, rfl⟩
  have hFL : HasFDerivAt F L₀ w₀ := by
    have h2 := hd.hasMFDerivAt.2
    rw [← hL₀] at h2
    simp only [writtenInExtChartAt, extChartAt, OpenPartialHomeomorph.extend,
      modelWithCornersSelf_partialEquiv, PartialEquiv.trans_refl, modelWithCornersSelf_coe,
      range_id] at h2
    exact h2.hasFDerivAt univ_mem
  have hFd : DifferentiableAt ℝ F w₀ := hFL.differentiableAt
  obtain ⟨hbij, hcr⟩ := hL _ hL₀
  rw [← hFL.fderiv] at hbij hcr
  have hI : fderiv ℝ F w₀ Complex.I = Complex.I * fderiv ℝ F w₀ 1 := by
    have h0 : fderiv ℝ F w₀ 1 + Complex.I * fderiv ℝ F w₀ Complex.I = 0 :=
      norm_le_zero_iff.1 hcr
    linear_combination -Complex.I * h0 + fderiv ℝ F w₀ Complex.I * Complex.I_mul_I
  have hC : DifferentiableAt ℂ F w₀ :=
    differentiableAt_complex_iff_differentiableAt_real.2 ⟨hFd, by simpa using hI⟩
  have hD : deriv F w₀ ≠ 0 := by
    intro h0
    have h1 : fderiv ℝ F w₀ = (fderiv ℂ F w₀).restrictScalars ℝ :=
      (hC.hasFDerivAt.restrictScalars ℝ).fderiv
    have h2 : fderiv ℝ F w₀ 1 = fderiv ℝ F w₀ 0 := by
      rw [map_zero, h1, ContinuousLinearMap.coe_restrictScalars', fderiv_apply_one_eq_deriv, h0]
    exact one_ne_zero (hbij.1 h2)
  refine ⟨(mdifferentiableAt_iff _ _).2 ⟨hd.continuousAt, ?_⟩, _, hD, hC.hasDerivAt⟩
  simpa [writtenInExtChartAt, extChartAt, OpenPartialHomeomorph.extend, Function.comp_def, hF,
    hw₀, differentiableWithinAt_univ] using hC

/-- Failing example. Two positions of the fourth point have no deformation which is conformal on
the whole sphere: it would be a biholomorphism fixing `0`, `1` and `∞`. -/
theorem not_isDeformationWithin_univ_zero {a b : ℂ} (ha0 : a ≠ 0) (ha1 : a ≠ 1) (hb0 : b ≠ 0)
    (hb1 : b ≠ 1) (hab : a ≠ b) :
    ¬ (fourPointSphere a ha0 ha1).IsDeformationWithin univ 0 (fourPointSphere b hb0 hb1) := by
  rintro ⟨f, -, hmark, -, hinj, -, U, h, -, hU, hh, hfh, hL⟩
  let A := fourPointSphere a ha0 ha1
  let B := fourPointSphere b hb0 hb1
  have hinjA : Injective A.toGlued := fun u v e =>
    congrArg (Quot.lift (fun u : OnePoint ℂ => u) fun _ _ hk => hk.choose.elim0) e
  have hinjB : Injective B.toGlued := fun u v e =>
    congrArg (Quot.lift (fun u : OnePoint ℂ => u) fun _ _ hk => hk.choose.elim0) e
  have hno : A.nodeSet = ∅ := Set.range_eq_empty _
  have hfi : Injective f := fun p q e => hinj (by simp [A, hno] ) (by simp [A, hno]) e
  have hfh' : ∀ x, f (B.toGlued (h x)) = A.toGlued x := fun x => hfh x (hU trivial)
  have hi : Injective h := fun u v e => hinjA (by rw [← hfh' u, ← hfh' v, e])
  have hs : Surjective h := fun y => by
    obtain ⟨x, hx⟩ := Quot.exists_rep (f (B.toGlued y))
    exact ⟨x, hinjB (hfi ((hfh' x).trans hx))⟩
  have hsmooth : ∀ x, MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) h x := fun x =>
    ((hh.mono hU).contMDiffAt univ_mem).mdifferentiableAt one_ne_zero
  have hcont : Continuous h := continuous_iff_continuousAt.2 fun x => (hsmooth x).continuousAt
  let eh : OnePoint ℂ ≃ₜ OnePoint ℂ :=
    Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective h ⟨hi, hs⟩) hcont
  have hinv : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) eh.symm := fun y => by
    obtain ⟨x, rfl⟩ := hs y
    have hx : eh.symm (h x) = x := eh.symm_apply_apply x
    obtain ⟨-, D, hD0, hD⟩ :=
      mdifferentiableAt_of_conformal h x (hsmooth x)
        fun L e => by simpa using hL x trivial L e
    refine (mdifferentiableAt_iff _ _).2 ⟨eh.symm.continuous.continuousAt, ?_⟩
    set c := chartAt ℂ x
    set c' := chartAt ℂ (h x)
    set G : ℂ → ℂ := fun w => c (eh.symm (c'.symm w)) with hG
    have hG0 : G (c' (h x)) = c x := by
      simp [hG, c', c'.left_inv (mem_chart_source ℂ (h x)), hx]
    have hGc : ContinuousAt G (c' (h x)) := by
      refine (c.continuousAt ?_).comp
        (eh.symm.continuous.continuousAt.comp
          (c'.continuousAt_symm (c'.map_source (mem_chart_source ℂ (h x)))))
      show eh.symm (c'.symm (c' (h x))) ∈ c.source
      rw [c'.left_inv (mem_chart_source ℂ (h x)), hx]
      exact mem_chart_source ℂ x
    have hev : ∀ᶠ w in 𝓝 (c' (h x)), c' (h (c.symm (G w))) = w := by
      have h1 : ∀ᶠ w in 𝓝 (c' (h x)), w ∈ c'.target :=
        c'.open_target.mem_nhds (c'.map_source (mem_chart_source ℂ (h x)))
      have h2 : ∀ᶠ w in 𝓝 (c' (h x)), eh.symm (c'.symm w) ∈ c.source := by
        refine (eh.symm.continuous.continuousAt.comp
          (c'.continuousAt_symm (c'.map_source (mem_chart_source ℂ (h x))))).preimage_mem_nhds
          (c.open_source.mem_nhds ?_)
        rw [Function.comp_apply, c'.left_inv (mem_chart_source ℂ (h x)), hx]
        exact mem_chart_source ℂ x
      filter_upwards [h1, h2] with w hw1 hw2
      rw [hG, c.left_inv hw2]
      show c' (eh (eh.symm (c'.symm w))) = w
      rw [eh.apply_symm_apply, c'.right_inv hw1]
    have hd : HasDerivAt G D⁻¹ (c' (h x)) :=
      (hG0 ▸ hD : HasDerivAt (fun w => c' (h (c.symm w))) D (G (c' (h x)))).of_local_left_inverse
        hGc hD0 hev
    simp only [writtenInExtChartAt, extChartAt, OpenPartialHomeomorph.extend,
      modelWithCornersSelf_partialEquiv, PartialEquiv.trans_refl, modelWithCornersSelf_coe,
      range_id, differentiableWithinAt_univ, hx]
    exact hd.differentiableAt
  let e : RiemannSurface.Biholomorph (OnePoint ℂ) (OnePoint ℂ) :=
    { toEquiv := eh.toEquiv
      mdifferentiable_toFun := fun x =>
        (mdifferentiableAt_of_conformal h x (hsmooth x)
        fun L e => by simpa using hL x trivial L e).1
      mdifferentiable_invFun := hinv }
  have hm : ∀ i, h (fourMarks a i) = fourMarks b i := fun i =>
    hinjB (hfi ((hfh' _).trans (hmark i).symm))
  have hfix := apply_eq_self_of_fixes e (hm 0) (hm 1) (hm 2) ((a : ℂ) : OnePoint ℂ)
  exact hab (OnePoint.coe_injective (hfix.symm.trans (hm 3)))

/-- Moving the fourth point a little is a deformation with small dilatation. -/
theorem exists_isDeformationWithin_fourPointSphere (a : ℂ) (h0 : a ≠ 0) (h1 : a ≠ 1) {ε : ℝ}
    (hε : 0 < ε) :
    ∃ δ > 0, ∀ b, ‖b - a‖ < δ → ∀ (hb0 : b ≠ 0) (hb1 : b ≠ 1) (K : Set (OnePoint ℂ)),
      (fourPointSphere a h0 h1).IsDeformationWithin K ε (fourPointSphere b hb0 hb1) := by
  have hr : 0 < min ‖a‖ ‖a - 1‖ := lt_min (norm_pos_iff.2 h0) (norm_pos_iff.2 (sub_ne_zero.2 h1))
  set r := min ‖a‖ ‖a - 1‖ with hrdef
  let B : ContDiffBump a := ⟨r / 4, r / 2, by positivity, by linarith⟩
  let φ : ℂ → ℂ := fun z => ((B z : ℝ) : ℂ)
  have hφd : ContDiff ℝ 1 φ := Complex.ofRealCLM.contDiff.comp B.contDiff
  have hφs : HasCompactSupport φ := B.hasCompactSupport.comp_left Complex.ofReal_zero
  obtain ⟨M, hM⟩ := hφd.lipschitzWith_of_hasCompactSupport hφs one_ne_zero
  have hφ0 : φ 0 = 0 := by
    have : B (0 : ℂ) = 0 := B.zero_of_le_dist (by
      show r / 2 ≤ dist (0 : ℂ) a
      rw [dist_zero_left]; linarith [min_le_left ‖a‖ ‖a - 1‖])
    simp [φ, this]
  have hφ1 : φ 1 = 0 := by
    have : B (1 : ℂ) = 0 := B.zero_of_le_dist (by
      show r / 2 ≤ dist (1 : ℂ) a
      rw [dist_comm, dist_eq_norm]; linarith [min_le_right ‖a‖ ‖a - 1‖])
    simp [φ, this]
  have hφa : φ a = 1 := by
    have : B a = 1 := B.one_of_mem_closedBall (Metric.mem_closedBall_self (by positivity))
    simp [φ, this]
  refine ⟨min (1 / 2) (ε / 2) / (M + 1), div_pos (lt_min one_half_pos (half_pos hε))
    (by positivity), fun b hb hb0 hb1 K => ?_⟩
  set c := b - a with hc
  have hsmall : ‖c‖ * M ≤ min (1 / 2) (ε / 2) := by
    have h2 : ‖c‖ * (M + 1) ≤ min (1 / 2) (ε / 2) :=
      ((lt_div_iff₀ (by positivity : (0 : ℝ) < M + 1)).1 hb).le
    nlinarith [norm_nonneg c]
  have hhalf : ‖c‖ * M ≤ 1 / 2 := hsmall.trans (min_le_left _ _)
  let h : ℂ → ℂ := fun z => z + c * φ z
  have hlip : ∀ z w, ‖c * φ z - c * φ w‖ ≤ 1 / 2 * ‖z - w‖ := fun z w => by
    rw [← mul_sub, norm_mul]
    have := hM.dist_le_mul z w
    rw [dist_eq_norm, dist_eq_norm] at this
    calc ‖c‖ * ‖φ z - φ w‖ ≤ ‖c‖ * (M * ‖z - w‖) :=
          mul_le_mul_of_nonneg_left this (norm_nonneg c)
      _ ≤ 1 / 2 * ‖z - w‖ := by
          rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right hhalf (norm_nonneg _)
  have hinj : Injective h := fun z w hzw => by
    have h2 := hlip z w
    have h3 : c * φ z - c * φ w = w - z := by simp only [h] at hzw; linear_combination hzw
    rw [h3, norm_sub_rev] at h2
    exact sub_eq_zero.1 (norm_le_zero_iff.1 (by linarith))
  have hsurj : Surjective h := fun y => by
    have hcontr : ContractingWith (⟨1 / 2, by norm_num⟩ : NNReal) fun z => y - c * φ z :=
      ⟨NNReal.coe_lt_coe.1 (show (1 / 2 : ℝ) < 1 by norm_num),
        LipschitzWith.of_dist_le_mul fun z w => by
          rw [dist_eq_norm, dist_eq_norm, sub_sub_sub_cancel_left, norm_sub_rev]
          exact hlip z w⟩
    refine ⟨hcontr.fixedPoint _, ?_⟩
    have h2 : y - c * φ (hcontr.fixedPoint _) = hcontr.fixedPoint _ :=
      hcontr.fixedPoint_isFixedPt
    simp only [h]
    linear_combination -h2
  have hhd : ContDiff ℝ 1 h := contDiff_id.add (contDiff_const.mul hφd)
  have hcoc : Tendsto h (coclosedCompact ℂ) (coclosedCompact ℂ) := by
    rw [coclosedCompact_eq_cocompact]
    refine tendsto_id.congr' ?_
    filter_upwards [(hφs.isCompact).compl_mem_cocompact] with z hz
    simp [h, image_eq_zero_of_notMem_tsupport hz]
  let H : OnePoint ℂ → OnePoint ℂ := OnePoint.map h
  have hHz : ∀ z : ℂ, H (z : OnePoint ℂ) = (h z : OnePoint ℂ) := fun _ => rfl
  have hHi : H ∞ = ∞ := rfl
  have hHc : Continuous H := OnePoint.continuous_map hhd.continuous hcoc
  have hHb : Bijective H := by
    refine ⟨fun x y hxy => ?_, fun y => ?_⟩
    · induction x using OnePoint.rec <;> induction y using OnePoint.rec <;>
        simp_all [hinj.eq_iff]
    · induction y using OnePoint.rec with
      | infty => exact ⟨∞, rfl⟩
      | coe z => obtain ⟨x, rfl⟩ := hsurj z; exact ⟨x, rfl⟩
  let e : OnePoint ℂ ≃ₜ OnePoint ℂ :=
    Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective H hHb) hHc
  let a' := fourPointSphere a h0 h1
  let b' := fourPointSphere b hb0 hb1
  let f : C(b'.Glued, a'.Glued) := ⟨Quot.lift (fun x => a'.toGlued (e.symm x))
    (fun _ _ hk => hk.choose.elim0),
    continuous_quot_lift _ (continuous_quot_mk.comp e.symm.continuous)⟩
  have hfinj : Injective f := by
    intro p q hpq
    obtain ⟨x, rfl⟩ := Quot.exists_rep p
    obtain ⟨y, rfl⟩ := Quot.exists_rep q
    have hid : ∀ u v : OnePoint ℂ, a'.toGlued u = a'.toGlued v → u = v := fun u v huv =>
      congrArg (Quot.lift (fun u : OnePoint ℂ => u) fun _ _ hk => hk.choose.elim0) huv
    exact congrArg _ (e.symm.injective (hid _ _ hpq))
  refine ⟨f, fun p => ?_, fun i => ?_, fun _ ⟨k, _⟩ => k.elim0, hfinj.injOn,
    fun _ ⟨k, _⟩ => k.elim0, univ, H, isOpen_univ, subset_univ _, ?_, fun x _ => ?_,
    fun x _ L hL => ?_⟩
  · obtain ⟨x, rfl⟩ := Quot.exists_rep p
    exact ⟨b'.toGlued (e x), congrArg a'.toGlued (e.symm_apply_apply x)⟩
  · refine congrArg a'.toGlued (e.symm_apply_eq.2 ?_)
    show fourMarks b i = H (fourMarks a i)
    fin_cases i <;> simp [fourMarks, hHz, hHi, h, hφ0, hφ1, hφa, hc]
  · intro x _
    refine ContMDiffAt.contMDiffWithinAt ?_
    induction x using OnePoint.rec with
    | infty =>
      have hev : H =ᶠ[𝓝 (∞ : OnePoint ℂ)] id := by
        filter_upwards [(OnePoint.isOpen_compl_image_coe.2
          ⟨hφs.isCompact.isClosed, hφs.isCompact⟩).mem_nhds (by simp)] with x hx
        induction x using OnePoint.rec with
        | infty => rfl
        | coe z =>
          have hz : z ∉ tsupport φ := fun hz => hx ⟨z, hz, rfl⟩
          simp [hHz, h, image_eq_zero_of_notMem_tsupport hz]
      exact contMDiffAt_id.congr_of_eventuallyEq hev
    | coe z =>
      rw [contMDiffAt_iff]
      refine ⟨hHc.continuousAt, ?_⟩
      have hc' : chartAt ℂ ((z : OnePoint ℂ)) = chartZero := rfl
      have hc'' : chartAt ℂ (H (z : OnePoint ℂ)) = chartZero := rfl
      simp only [extChartAt, OpenPartialHomeomorph.extend, modelWithCornersSelf_partialEquiv,
        PartialEquiv.trans_refl, modelWithCornersSelf_coe, range_id, hc', hc'']
      exact hhd.contDiffAt.contDiffWithinAt.congr (fun w _ => by simp [hHz])
        (by simp [hHz])
  · show a'.toGlued (e.symm (e x)) = a'.toGlued x
    rw [e.symm_apply_apply]
  · induction x using OnePoint.rec with
    | infty =>
      have hev : H =ᶠ[𝓝 (∞ : OnePoint ℂ)] id := by
        filter_upwards [(OnePoint.isOpen_compl_image_coe.2
          ⟨hφs.isCompact.isClosed, hφs.isCompact⟩).mem_nhds (by simp)] with x hx
        induction x using OnePoint.rec with
        | infty => rfl
        | coe z =>
          have hz : z ∉ tsupport φ := fun hz => hx ⟨z, hz, rfl⟩
          simp [hHz, h, image_eq_zero_of_notMem_tsupport hz]
      obtain rfl : L = ContinuousLinearMap.id ℝ ℂ := by
        rw [hL, hev.mfderiv_eq]
        exact mfderiv_id
      refine ⟨bijective_id, ?_⟩
      simp only [ContinuousLinearMap.id_apply, Complex.I_mul_I]
      rw [show ((1 : ℂ) + -1) = 0 by ring, norm_zero]
      positivity
    | coe z =>
      have hd : HasFDerivAt h
          (ContinuousLinearMap.id ℝ ℂ + c • fderiv ℝ φ z) z :=
        (hasFDerivAt_id z).add (((hφd.differentiable one_ne_zero) z).hasFDerivAt.const_mul c)
      have hm : HasMFDerivAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) H (z : OnePoint ℂ)
          (ContinuousLinearMap.id ℝ ℂ + c • fderiv ℝ φ z) := by
        refine ⟨hHc.continuousAt, ?_⟩
        have hc' : chartAt ℂ ((z : OnePoint ℂ)) = chartZero := rfl
        have hc'' : chartAt ℂ (H (z : OnePoint ℂ)) = chartZero := rfl
        simp only [writtenInExtChartAt, extChartAt, OpenPartialHomeomorph.extend,
          modelWithCornersSelf_partialEquiv, PartialEquiv.trans_refl, modelWithCornersSelf_coe,
          range_id, hc', hc'']
        have hw : ∀ w : ℂ, chartZero (H (chartZero.symm w)) = h w := fun w => by simp [hHz]
        have hz : chartZero.toPartialEquiv (z : OnePoint ℂ) = z := chartZero_coe z
        rw [hz]
        exact hd.hasFDerivWithinAt.congr (fun w _ => hw w) (hw _)
      obtain rfl : L = ContinuousLinearMap.id ℝ ℂ + c • fderiv ℝ φ z := hL.trans hm.mfderiv
      have hn : ∀ v : ℂ, ‖c * fderiv ℝ φ z v‖ ≤ min (1 / 2) (ε / 2) * ‖v‖ := fun v => by
        rw [norm_mul]
        calc ‖c‖ * ‖fderiv ℝ φ z v‖ ≤ ‖c‖ * (M * ‖v‖) :=
              mul_le_mul_of_nonneg_left ((ContinuousLinearMap.le_opNorm _ _).trans
                (mul_le_mul_of_nonneg_right (norm_fderiv_le_of_lipschitz ℝ hM) (norm_nonneg _)))
                (norm_nonneg c)
          _ ≤ _ := by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right hsmall (norm_nonneg _)
      have hinjL : Injective (ContinuousLinearMap.id ℝ ℂ + c • fderiv ℝ φ z) := by
        refine (injective_iff_map_eq_zero _).2 fun v hv => ?_
        have h2 : v = -(c * fderiv ℝ φ z v) := eq_neg_of_add_eq_zero_left (by simpa using hv)
        have h3 := hn v
        rw [← norm_neg, ← h2] at h3
        exact norm_le_zero_iff.1 (by nlinarith [min_le_left (1 / 2 : ℝ) (ε / 2), norm_nonneg v])
      refine ⟨⟨hinjL, LinearMap.injective_iff_surjective (f :=
        (ContinuousLinearMap.id ℝ ℂ + c • fderiv ℝ φ z).toLinearMap).1 hinjL⟩, ?_⟩
      have e1 := hn 1
      have e2 := hn Complex.I
      simp only [norm_one, Complex.norm_I, mul_one] at e1 e2
      simp only [add_apply, ContinuousLinearMap.id_apply,
        smul_apply, smul_eq_mul]
      set p := c * fderiv ℝ φ z 1
      set q := c * fderiv ℝ φ z Complex.I
      have l1 : (1 + p) + Complex.I * (Complex.I + q) = p + Complex.I * q := by
        linear_combination Complex.I_mul_I
      have l2 : (1 + p) - Complex.I * (Complex.I + q) = 2 + (p - Complex.I * q) := by
        linear_combination -Complex.I_mul_I
      rw [l1, l2]
      have n1 : ‖p + Complex.I * q‖ ≤ 2 * min (1 / 2) (ε / 2) := by
        refine (norm_add_le _ _).trans ?_
        rw [norm_mul Complex.I, Complex.norm_I, one_mul]; linarith
      have n2 : 1 ≤ ‖2 + (p - Complex.I * q)‖ := by
        have n3 : ‖p - Complex.I * q‖ ≤ 1 := by
          refine (norm_sub_le _ _).trans ?_
          rw [norm_mul Complex.I, Complex.norm_I, one_mul]
          linarith [min_le_left (1 / 2 : ℝ) (ε / 2)]
        have := norm_sub_le (2 + (p - Complex.I * q)) (p - Complex.I * q)
        rw [add_sub_cancel_right, Complex.norm_ofNat] at this
        linarith
      calc ‖p + Complex.I * q‖ ≤ 2 * min (1 / 2) (ε / 2) := n1
        _ ≤ ε := by linarith [min_le_right (1 / 2 : ℝ) (ε / 2)]
        _ ≤ ε * ‖2 + (p - Complex.I * q)‖ := le_mul_of_one_le_right hε.le n2

/-- No curve of four points on a sphere is an open point: the topology is not discrete. -/
theorem not_isOpen_singleton_fourPointSphere (a : ℂ) (h0 : a ≠ 0) (h1 : a ≠ 1) :
    ¬ IsOpen ({Moduli.mk (fourPointSphere a h0 h1)} : Set (StableNodalCurve.Moduli 0 4)) := by
  intro h
  obtain ⟨K, -, -, ε, hε, hK⟩ := h _ rfl
  obtain ⟨δ, hδ, hd⟩ := exists_isDeformationWithin_fourPointSphere a h0 h1 hε
  have hev : ∀ᶠ b in 𝓝[≠] a, ‖b - a‖ < δ ∧ b ≠ 0 ∧ b ≠ 1 ∧ b ≠ a := by
    filter_upwards [nhdsWithin_le_nhds (Metric.ball_mem_nhds a hδ),
      nhdsWithin_le_nhds (isOpen_ne.mem_nhds h0), nhdsWithin_le_nhds (isOpen_ne.mem_nhds h1),
      self_mem_nhdsWithin] with b hb hb0 hb1 hba
    exact ⟨mem_ball_iff_norm.1 hb, hb0, hb1, hba⟩
  obtain ⟨b, hb, hb0, hb1, hba⟩ := hev.exists
  exact mk_fourPointSphere_ne h0 h1 hb0 hb1 hba.symm (hK _ (hd b hb hb0 hb1 K)).symm

/-- The number `-1` meets the hypotheses of the tests above. -/
theorem exists_fourPointSphere : ∃ a : ℂ, a ≠ 0 ∧ a ≠ 1 :=
  ⟨-1, by norm_num, by norm_num⟩

/-! ### Length–area -/

/-- The dilatation is invariant under a complex linear change of the source. -/
theorem dilatation_mul {L : ℂ →L[ℝ] ℂ} {k : ℝ}
    (hL : ‖L 1 + Complex.I * L Complex.I‖ ≤ k * ‖L 1 - Complex.I * L Complex.I‖) (w : ℂ) :
    ‖L w + Complex.I * L (w * Complex.I)‖ ≤ k * ‖L w - Complex.I * L (w * Complex.I)‖ := by
  have hlin : ∀ v : ℂ, L v = (v.re : ℂ) * L 1 + (v.im : ℂ) * L Complex.I := fun v => by
    have h : v = v.re • (1 : ℂ) + v.im • Complex.I := by
      simp [Complex.real_smul, Complex.re_add_im]
    conv_lhs => rw [h, map_add, _root_.map_smul, _root_.map_smul]
    simp [Complex.real_smul]
  have e1 : L w + Complex.I * L (w * Complex.I) = conj w * (L 1 + Complex.I * L Complex.I) := by
    rw [hlin w, hlin (w * Complex.I)]
    have hc : conj w = (w.re : ℂ) - (w.im : ℂ) * Complex.I := by
      apply Complex.ext <;> simp
    simp only [Complex.mul_I_re, Complex.mul_I_im, Complex.ofReal_neg, hc]
    linear_combination (w.im : ℂ) * L Complex.I * Complex.I_mul_I
  have e2 : L w - Complex.I * L (w * Complex.I) = w * (L 1 - Complex.I * L Complex.I) := by
    rw [hlin w, hlin (w * Complex.I)]
    conv_rhs => rw [← Complex.re_add_im w]
    simp only [Complex.mul_I_re, Complex.mul_I_im, Complex.ofReal_neg]
    linear_combination (w.im : ℂ) * L Complex.I * Complex.I_mul_I
  rw [e1, e2, norm_mul, norm_mul, Complex.norm_conj]
  nlinarith [norm_nonneg w]

/-- With dilatation at most one half the square of the stretch is at most thrice the Jacobian. -/
theorem sq_norm_le_three_det (M : ℂ →L[ℝ] ℂ)
    (hM : ‖M 1 + Complex.I * M Complex.I‖ ≤ 1 / 2 * ‖M 1 - Complex.I * M Complex.I‖) :
    ‖M Complex.I‖ ^ 2 ≤ 3 * |M.det| := by
  have hdet : M.det = (M 1).re * (M Complex.I).im - (M Complex.I).re * (M 1).im := by
    show LinearMap.det (M : ℂ →ₗ[ℝ] ℂ) = _
    rw [← LinearMap.det_toMatrix Complex.basisOneI, Matrix.det_fin_two]
    simp [LinearMap.toMatrix_apply, Complex.coe_basisOneI]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (le_abs_self _) (by norm_num))
  have hsq := pow_le_pow_left₀ (norm_nonneg _) hM 2
  rw [mul_pow, Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply, Complex.normSq_apply] at hsq
  simp at hsq
  rw [hdet, Complex.sq_norm, Complex.normSq_apply]
  nlinarith [hsq, sq_nonneg (3 * (M 1).re - (M Complex.I).im),
    sq_nonneg (3 * (M 1).im + (M Complex.I).re)]

/-- The bump at the middle of the segment `[-1, 0]` which vanishes on `[1, ∞)`. -/
def separator : ContDiffBump (-1 / 2 : ℂ) := ⟨1 / 2, 3 / 2, by norm_num, by norm_num⟩

/-- Its Dirichlet energy. -/
def energy : ℝ := ∫ z : ℂ, ‖fderiv ℝ (fun w => separator w) z‖ ^ 2

/-- The position far out of the fourth point. -/
def farPoint : ℝ := Real.exp (6 * Real.pi * energy + 1)

/-- The energy density of the bump is integrable. -/
theorem integrable_energy : Integrable fun z : ℂ => ‖fderiv ℝ (fun w => separator w) z‖ ^ 2 := by
  have hc : Continuous (fderiv ℝ fun w => separator w) :=
    (separator.contDiff (n := 1)).continuous_fderiv one_ne_zero
  refine (hc.norm.pow 2).integrable_of_hasCompactSupport (HasCompactSupport.mono'
    (separator.hasCompactSupport.fderiv (𝕜 := ℝ)) fun w hw => subset_tsupport _ ?_)
  exact fun h => hw (by simp [h])

theorem energy_nonneg : 0 ≤ energy := integral_nonneg fun _ => sq_nonneg _

theorem one_lt_farPoint : 1 < farPoint :=
  Real.one_lt_exp_iff.2 (by nlinarith [mul_nonneg Real.pi_pos.le energy_nonneg])

/-- A point of the circle of radius `exp s` is the exponential of a point of the strip. -/
theorem exists_angle {s : ℝ} {u : ℂ} (hu : ‖u‖ = Real.exp s) :
    ∃ θ ∈ Icc 0 (2 * Real.pi), Complex.exp (Complex.measurableEquivRealProd.symm (s, θ)) = u := by
  have hu0 : u ≠ 0 := by intro h; simp [h, (Real.exp_pos s).ne] at hu
  rcases le_or_gt 0 u.arg with h | h
  · refine ⟨u.arg, ⟨h, by nlinarith [u.arg_le_pi, Real.pi_pos]⟩, ?_⟩
    rw [show Complex.measurableEquivRealProd.symm (s, u.arg) = Complex.log u by
      apply Complex.ext <;> simp [Complex.log_re, Complex.log_im, hu]]
    exact Complex.exp_log hu0
  · refine ⟨u.arg + 2 * Real.pi, ⟨by nlinarith [u.neg_pi_lt_arg, Real.pi_pos], by linarith⟩, ?_⟩
    rw [show Complex.measurableEquivRealProd.symm (s, u.arg + 2 * Real.pi) =
      Complex.log u + 2 * Real.pi * Complex.I by
      apply Complex.ext <;> simp [Complex.log_re, Complex.log_im, hu]]
    rw [Complex.exp_add, Complex.exp_log hu0, Complex.exp_two_pi_mul_I, mul_one]

/-- The preimages of the segment `[-1, 0]` and of the ray `[1, ∞)` cross every circle between
`1` and the far point. -/
theorem exists_crossings (e : ℂ ≃ₜ ℂ) (h0 : e 0 = 0) (h1 : e 1 = 1) {a b : ℝ} (hb : b ∈ Ico (-1) 0)
    (hab : e a = b) {r : ℝ} (hr : r ∈ Ioo 1 a) :
    (∃ t ∈ Icc (-1 : ℝ) 0, ‖e.symm t‖ = r) ∧ ∃ t ∈ Ici (1 : ℝ), ‖e.symm t‖ = r := by
  have hc : Continuous fun t : ℝ => ‖e.symm t‖ :=
    (e.symm.continuous.comp Complex.continuous_ofReal).norm
  constructor
  · have hz : ‖e.symm ((0 : ℝ) : ℂ)‖ = 0 := by
      rw [Complex.ofReal_zero, show e.symm 0 = 0 by rw [e.symm_apply_eq, h0], norm_zero]
    have hm : ‖e.symm (b : ℂ)‖ = a := by
      rw [← hab, e.symm_apply_apply, Complex.norm_real,
        Real.norm_of_nonneg (zero_le_one.trans (hr.1.trans hr.2).le)]
    obtain ⟨t, ht, h⟩ := intermediate_value_Icc' hb.2.le hc.continuousOn
      (show r ∈ _ by rw [hz, hm]; exact ⟨zero_le_one.trans hr.1.le, hr.2.le⟩)
    exact ⟨t, ⟨hb.1.trans ht.1, ht.2⟩, h⟩
  · obtain ⟨B, hB⟩ :=
      (((isCompact_closedBall (0 : ℂ) r).image e.continuous).isBounded).exists_norm_le
    have hT : r ≤ ‖e.symm (max 1 (B + 1) : ℝ)‖ := le_of_lt (not_le.1 fun h => by
      have := hB _ ⟨e.symm (max 1 (B + 1) : ℝ), by simpa using h, e.apply_symm_apply _⟩
      rw [Complex.norm_real, Real.norm_of_nonneg (le_max_of_le_left zero_le_one)] at this
      linarith [le_max_right (1 : ℝ) (B + 1)])
    have hone : ‖e.symm ((1 : ℝ) : ℂ)‖ = 1 := by
      rw [Complex.ofReal_one, show e.symm 1 = 1 by rw [e.symm_apply_eq, h1], norm_one]
    obtain ⟨t, ht, h⟩ := intermediate_value_Icc (le_max_left 1 (B + 1)) hc.continuousOn
      (show r ∈ _ by rw [hone]; exact ⟨hr.1.le, hT⟩)
    exact ⟨t, ht.1, h⟩

/-- A function of the angle falling from one to zero has derivative square at least `1/2π`. -/
theorem one_div_two_pi_le_integral_sq {c w : ℝ → ℝ} (hwc : Continuous w)
    (hder : ∀ θ, HasDerivAt c (w θ) θ) {θ₀ θ₁ : ℝ} (hθ₀ : θ₀ ∈ Icc 0 (2 * Real.pi))
    (hθ₁ : θ₁ ∈ Icc 0 (2 * Real.pi)) (hc0 : c θ₀ = 1) (hc1 : c θ₁ = 0) :
    1 / (2 * Real.pi) ≤ ∫ θ in Ioo 0 (2 * Real.pi), w θ ^ 2 := by
  have hle : 1 ≤ ∫ θ in (0 : ℝ)..2 * Real.pi, |w θ| := by
    have hf := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun θ _ => hder θ)
      (hwc.intervalIntegrable θ₀ θ₁)
    rw [hc0, hc1, zero_sub] at hf
    calc (1 : ℝ) = |∫ θ in θ₀..θ₁, w θ| := by rw [hf]; simp
      _ ≤ abs (∫ θ in θ₀..θ₁, |w θ|) := by
        simpa [Real.norm_eq_abs] using intervalIntegral.norm_integral_le_abs_integral_norm
          (f := w) (a := θ₀) (b := θ₁) (μ := volume)
      _ ≤ abs (∫ θ in (0 : ℝ)..2 * Real.pi, |w θ|) := intervalIntegral.abs_integral_mono_interval
        (by rw [uIoc_of_le (by positivity : (0 : ℝ) ≤ 2 * Real.pi)]
            exact Ioc_subset_Ioc (le_min hθ₀.1 hθ₁.1) (max_le hθ₀.2 hθ₁.2))
        (.of_forall fun _ => abs_nonneg _) (hwc.abs.intervalIntegrable _ _)
      _ = _ := abs_of_nonneg
        (intervalIntegral.integral_nonneg (by positivity) fun _ _ => abs_nonneg _)
  have hsq : ∫ θ in (0 : ℝ)..2 * Real.pi, |w θ| ≤
      ∫ θ in (0 : ℝ)..2 * Real.pi, (Real.pi * w θ ^ 2 + 1 / (4 * Real.pi)) := by
    refine intervalIntegral.integral_mono_on (by positivity) (hwc.abs.intervalIntegrable _ _)
      ((((hwc.pow 2).const_mul _).add continuous_const).intervalIntegrable _ _) fun θ _ => ?_
    rw [← sq_abs]
    field_simp
    nlinarith [sq_nonneg (2 * Real.pi * |w θ| - 1)]
  rw [intervalIntegral.integral_add (f := fun θ => Real.pi * w θ ^ 2)
      (g := fun _ => 1 / (4 * Real.pi)) (((hwc.pow 2).const_mul _).intervalIntegrable _ _)
    intervalIntegrable_const, intervalIntegral.integral_const_mul, intervalIntegral.integral_const,
    smul_eq_mul, sub_zero,
    show 2 * Real.pi * (1 / (4 * Real.pi)) = 1 / 2 by field_simp; ring] at hsq
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le (by positivity),
    div_le_iff₀ (by positivity)]
  nlinarith

/-- The energy pulled back by a map of dilatation at most one half bounds the squared derivative
along the second direction. -/
theorem setIntegral_sq_le {φ : ℂ → ℝ} {Ψ : ℂ → ℂ} {M : ℂ → ℂ →L[ℝ] ℂ} {R : Set ℂ}
    (hRm : MeasurableSet R) (hint : Integrable fun w => ‖fderiv ℝ φ w‖ ^ 2)
    (hW : ∀ x ∈ R, HasFDerivWithinAt Ψ (M x) R x) (hinj : InjOn Ψ R)
    (hMI : ∀ z ∈ R, ‖M z Complex.I‖ ^ 2 ≤ 3 * |(M z).det|) :
    ∫ z in R, fderiv ℝ φ (Ψ z) (M z Complex.I) ^ 2 ≤ 3 * ∫ w, ‖fderiv ℝ φ w‖ ^ 2 := by
  have hu : IntegrableOn (fun z => |(M z).det| * ‖fderiv ℝ φ (Ψ z)‖ ^ 2) R := by
    simpa using (integrableOn_image_iff_integrableOn_abs_det_fderiv_smul volume hRm hW hinj
      (fun w => ‖fderiv ℝ φ w‖ ^ 2)).1 hint.integrableOn
  have himg : ∫ z in R, |(M z).det| * ‖fderiv ℝ φ (Ψ z)‖ ^ 2 ≤ ∫ w, ‖fderiv ℝ φ w‖ ^ 2 := by
    have := integral_image_eq_integral_abs_det_fderiv_smul volume hRm hW hinj
      (fun w => ‖fderiv ℝ φ w‖ ^ 2)
    simp only [smul_eq_mul] at this
    rw [← this]
    exact setIntegral_le_integral hint (.of_forall fun _ => sq_nonneg _)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left himg (by norm_num : (0 : ℝ) ≤ 3))
  rw [← integral_const_mul]
  refine integral_mono_of_nonneg (.of_forall fun _ => sq_nonneg _) (hu.const_mul 3)
    ((ae_restrict_mem hRm).mono fun z hz => ?_)
  calc fderiv ℝ φ (Ψ z) (M z Complex.I) ^ 2
    _ = |fderiv ℝ φ (Ψ z) (M z Complex.I)| ^ 2 := (sq_abs _).symm
    _ ≤ (‖fderiv ℝ φ (Ψ z)‖ * ‖M z Complex.I‖) ^ 2 :=
      pow_le_pow_left₀ (abs_nonneg _) ((fderiv ℝ φ (Ψ z)).le_opNorm _) 2
    _ ≤ 3 * (|(M z).det| * ‖fderiv ℝ φ (Ψ z)‖ ^ 2) := by
      rw [mul_pow]
      nlinarith [mul_le_mul_of_nonneg_left (hMI z hz) (sq_nonneg ‖fderiv ℝ φ (Ψ z)‖)]

/-- A bound on every vertical segment bounds the integral over the strip. -/
theorem le_setIntegral_strip {F : ℂ → ℝ} {ρ c : ℝ} (hρ : 0 ≤ ρ)
    (hF : ContinuousOn F (Complex.re ⁻¹' Icc 0 ρ))
    (h : ∀ s ∈ Ioo 0 ρ, c ≤ ∫ θ in Ioo 0 (2 * Real.pi),
      F (Complex.measurableEquivRealProd.symm (s, θ))) :
    ρ * c ≤ ∫ z in Complex.measurableEquivRealProd ⁻¹' (Ioo 0 ρ ×ˢ Ioo 0 (2 * Real.pi)), F z := by
  have hi : IntegrableOn (fun p => F (Complex.measurableEquivRealProd.symm p))
      (Ioo 0 ρ ×ˢ Ioo 0 (2 * Real.pi)) :=
    ((hF.comp Complex.equivRealProdCLM.symm.continuous.continuousOn fun p hp => by
      simpa using hp.1).integrableOn_compact
      (isCompact_Icc.prod isCompact_Icc)).mono_set
      (prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self)
  have hfub := Complex.volume_preserving_equiv_real_prod.setIntegral_preimage_emb
    Complex.measurableEquivRealProd.measurableEmbedding
    (fun p => F (Complex.measurableEquivRealProd.symm p)) (Ioo 0 ρ ×ˢ Ioo 0 (2 * Real.pi))
  simp only [MeasurableEquiv.symm_apply_apply] at hfub
  rw [hfub, Measure.volume_eq_prod,
    setIntegral_prod (f := fun p => F (Complex.measurableEquivRealProd.symm p)) hi]
  have hconst : ∫ _ in Ioo 0 ρ, c = ρ * c := by simp [hρ]
  rw [← hconst]
  refine setIntegral_mono_on
    ((continuousOn_const.integrableOn_compact isCompact_Icc).mono_set Ioo_subset_Icc_self) ?_
    measurableSet_Ioo h
  exact Integrable.integral_prod_left (μ := volume.restrict _) (ν := volume.restrict _)
    (f := fun p : ℝ × ℝ => F (Complex.measurableEquivRealProd.symm p))
    (by rw [Measure.prod_restrict]; exact hi)

/-- The derivative of a vertical line. -/
theorem hasDerivAt_verticalLine (s θ : ℝ) :
    HasDerivAt (fun θ => Complex.measurableEquivRealProd.symm (s, θ)) Complex.I θ := by
  have h : (fun θ : ℝ => Complex.measurableEquivRealProd.symm (s, θ)) =
      fun θ : ℝ => (s : ℂ) + θ * Complex.I := by
    funext θ; apply Complex.ext <;> simp
  rw [h]
  simpa using ((Complex.ofRealCLM.hasDerivAt (x := θ)).mul_const Complex.I).const_add (s : ℂ)

/-- Length–area: if a map of the ring `1 ≤ |z| ≤ R` of dilatation at most one half carries a point
of each circle to the segment `[-1, 0]` and another to the ray `[1, ∞)`, then `R` is bounded. -/
theorem log_le_energy {e : ℂ → ℂ} {U : Set ℂ} {R : ℝ} (hR : 1 ≤ R) (hU : IsOpen U)
    (hRU : ∀ z, ‖z‖ ∈ Icc 1 R → z ∈ U) (he : ContDiffOn ℝ 1 e U) (hinj : InjOn e U)
    (hd : ∀ z, ‖z‖ ∈ Icc 1 R → ‖fderiv ℝ e z 1 + Complex.I * fderiv ℝ e z Complex.I‖ ≤
      1 / 2 * ‖fderiv ℝ e z 1 - Complex.I * fderiv ℝ e z Complex.I‖)
    (hseg : ∀ r ∈ Ioo 1 R, ∃ t ∈ Icc (-1 : ℝ) 0, ∃ z, ‖z‖ = r ∧ e z = t)
    (hray : ∀ r ∈ Ioo 1 R, ∃ t ∈ Ici (1 : ℝ), ∃ z, ‖z‖ = r ∧ e z = t) :
    Real.log R ≤ 6 * Real.pi * energy := by
  set φ : ℂ → ℝ := fun w => separator w with hφ
  have hφc : ContDiff ℝ 1 φ := separator.contDiff
  have hDφ : Continuous (fderiv ℝ φ) := hφc.continuous_fderiv one_ne_zero
  have hint : Integrable fun w => ‖fderiv ℝ φ w‖ ^ 2 := integrable_energy
  set ρ : ℝ := Real.log R with hρ
  have hρ0 : 0 ≤ ρ := Real.log_nonneg hR
  have hρe : Real.exp ρ = R := Real.exp_log (zero_lt_one.trans_le hR)
  -- the strip and its map
  set S : Set ℂ := Complex.re ⁻¹' Icc 0 ρ with hS
  have hn : ∀ z ∈ S, ‖Complex.exp z‖ ∈ Icc 1 R := fun z hz => by
    rw [Complex.norm_exp]
    exact ⟨Real.one_le_exp hz.1, hρe ▸ Real.exp_le_exp.2 hz.2⟩
  set Ψ : ℂ → ℂ := fun z => e (Complex.exp z) with hΨ
  set M : ℂ → ℂ →L[ℝ] ℂ := fun z =>
    (fderiv ℝ e (Complex.exp z)).comp (Complex.exp z • (1 : ℂ →L[ℝ] ℂ)) with hMdef
  have hΨd : ∀ z ∈ S, HasFDerivAt Ψ (M z) z := fun z hz =>
    (((he.differentiableOn one_ne_zero).differentiableAt
      (hU.mem_nhds (hRU _ (hn z hz)))).hasFDerivAt).comp z
      ((Complex.hasDerivAt_exp z).complexToReal_fderiv)
  have hMI : ∀ z ∈ S, ‖M z Complex.I‖ ^ 2 ≤ 3 * |(M z).det| := fun z hz => by
    refine sq_norm_le_three_det _ ?_
    simpa [M] using dilatation_mul (hd (Complex.exp z) (hn z hz)) (Complex.exp z)
  set v : ℂ → ℝ := fun z => fderiv ℝ φ (Ψ z) (M z Complex.I) with hv
  have hΨc : ContinuousOn Ψ S := fun z hz => (hΨd z hz).continuousAt.continuousWithinAt
  have hMc : ContinuousOn M S :=
    ((he.continuousOn_fderiv_of_isOpen hU le_rfl).comp Complex.continuous_exp.continuousOn
      fun z hz => hRU _ (hn z hz)).clm_comp
      (Complex.continuous_exp.smul continuous_const).continuousOn
  have hvc : ContinuousOn v S :=
    (hDφ.comp_continuousOn hΨc).clm_apply (hMc.clm_apply continuousOn_const)
  set Q : Set ℂ := Complex.measurableEquivRealProd ⁻¹' (Ioo 0 ρ ×ˢ Ioo 0 (2 * Real.pi)) with hQ
  have hQS : Q ⊆ S := fun z hz => Ioo_subset_Icc_self hz.1
  have hQm : MeasurableSet Q :=
    Complex.measurableEquivRealProd.measurable (measurableSet_Ioo.prod measurableSet_Ioo)
  have hinjQ : InjOn Ψ Q := fun x hx y hy h => by
    obtain ⟨k, hk⟩ := Complex.exp_eq_exp_iff_exists_int.1
      (hinj (hRU _ (hn x (hQS hx))) (hRU _ (hn y (hQS hy))) h)
    simp [Q, Complex.measurableEquivRealProd_apply] at hx hy
    have him := congrArg Complex.im hk
    simp at him
    have : k = 0 := by
      have h1 : (-1 : ℝ) < k := by nlinarith [Real.pi_pos]
      have h2 : (k : ℝ) < 1 := by nlinarith [Real.pi_pos]
      have h1' : (-1 : ℤ) < k := by exact_mod_cast h1
      have h2' : k < (1 : ℤ) := by exact_mod_cast h2
      omega
    simpa [this] using hk
  have hupper : ∫ z in Q, v z ^ 2 ≤ 3 * energy :=
    setIntegral_sq_le hQm hint (fun x hx => (hΨd x (hQS hx)).hasFDerivWithinAt) hinjQ
      fun z hz => hMI z (hQS hz)
  -- every circle costs
  have hcost : ∀ s ∈ Ioo 0 ρ, 1 / (2 * Real.pi) ≤
      ∫ θ in Ioo 0 (2 * Real.pi), v (Complex.measurableEquivRealProd.symm (s, θ)) ^ 2 := by
    intro s hs
    have hr : Real.exp s ∈ Ioo 1 R := ⟨Real.one_lt_exp_iff.2 hs.1, hρe ▸ Real.exp_lt_exp.2 hs.2⟩
    obtain ⟨t, ht, z, hz, hzt⟩ := hseg _ hr
    obtain ⟨t', ht', z', hz', hzt'⟩ := hray _ hr
    obtain ⟨θ₀, hθ₀, rfl⟩ := exists_angle hz
    obtain ⟨θ₁, hθ₁, rfl⟩ := exists_angle hz'
    have hline := hasDerivAt_verticalLine s
    have hlS : ∀ θ : ℝ, Complex.measurableEquivRealProd.symm (s, θ) ∈ S := fun θ =>
      Ioo_subset_Icc_self hs
    refine one_div_two_pi_le_integral_sq
      (c := fun θ => φ (Ψ (Complex.measurableEquivRealProd.symm (s, θ))))
      (w := fun θ => v (Complex.measurableEquivRealProd.symm (s, θ)))
      (hvc.comp_continuous (continuous_iff_continuousAt.2 fun θ => (hline θ).continuousAt) hlS)
      (fun θ => (hφc.differentiable one_ne_zero _).hasFDerivAt.comp_hasDerivAt θ
        ((hΨd _ (hlS θ)).comp_hasDerivAt θ (hline θ))) hθ₀ hθ₁ ?_ ?_
    · show separator (e _) = 1
      rw [hzt]
      refine separator.one_of_mem_closedBall ?_
      rw [Metric.mem_closedBall, Complex.dist_eq,
        show (t : ℂ) - -1 / 2 = ((t + 1 / 2 : ℝ) : ℂ) by push_cast; ring, Complex.norm_real]
      exact abs_le.2 ⟨by simp [separator]; linarith [ht.1], by simp [separator]; linarith [ht.2]⟩
    · show separator (e _) = 0
      rw [hzt']
      refine separator.zero_of_le_dist ?_
      rw [Complex.dist_eq,
        show (t' : ℂ) - -1 / 2 = ((t' + 1 / 2 : ℝ) : ℂ) by push_cast; ring, Complex.norm_real,
        Real.norm_eq_abs, abs_of_nonneg (by linarith [mem_Ici.1 ht'])]
      simp [separator]
      linarith [mem_Ici.1 ht']
  have := (le_setIntegral_strip hρ0 (hvc.pow 2) hcost).trans hupper
  rw [mul_one_div, div_le_iff₀ (by positivity)] at this
  linarith

/-- No homeomorphism of the plane with dilatation at most one half outside the unit disc fixes `0`
and `1` and sends a far point to the segment `[-1, 0)`. -/
theorem not_quasiconformal (e : ℂ ≃ₜ ℂ) {U : Set ℂ} (hU : IsOpen U) (hRU : ∀ z, 1 ≤ ‖z‖ → z ∈ U)
    (he : ContDiffOn ℝ 1 e U)
    (hd : ∀ z, 1 ≤ ‖z‖ → ‖fderiv ℝ e z 1 + Complex.I * fderiv ℝ e z Complex.I‖ ≤
      1 / 2 * ‖fderiv ℝ e z 1 - Complex.I * fderiv ℝ e z Complex.I‖)
    (h0 : e 0 = 0) (h1 : e 1 = 1) {a b : ℝ} (ha : farPoint ≤ a) (hb : b ∈ Ico (-1) 0)
    (hab : e a = b) : False := by
  have hlog : 6 * Real.pi * energy + 1 ≤ Real.log a := by
    rw [← Real.log_exp (6 * Real.pi * energy + 1)]
    exact Real.log_le_log (Real.exp_pos _) ha
  have := log_le_energy (one_lt_farPoint.trans_le ha).le hU (fun z hz => hRU z hz.1) he
    e.injective.injOn (fun z hz => hd z hz.1)
    (fun r hr => (exists_crossings e h0 h1 hb hab hr).1.imp fun t ht =>
      ⟨ht.1, _, ht.2, e.apply_symm_apply _⟩)
    fun r hr => (exists_crossings e h0 h1 hb hab hr).2.imp fun t ht =>
      ⟨ht.1, _, ht.2, e.apply_symm_apply _⟩
  linarith

/-- A deformation onto a smooth curve, bounded everywhere, comes from a smooth curve. -/
theorem nodes_eq_zero_of_isDeformationWithin {C D : StableNodalCurve g n} {K : Set C.carrier}
    {ε : ℝ} (h0 : C.nodes = 0) (h : C.IsDeformationWithin K ε D) : D.nodes = 0 := by
  obtain ⟨f, -, -, hf, -⟩ := h
  by_contra hne
  obtain ⟨k, -⟩ := hf ⟨⟨0, Nat.pos_of_ne_zero hne⟩, rfl⟩
  exact (h0 ▸ k).elim0

/-- Deformations onto smooth curves compose, and their dilatations add up to first order. -/
theorem isDeformationWithin_trans {A C D : StableNodalCurve g n} {k ε : ℝ} (hA : A.nodes = 0)
    (h : A.IsDeformationWithin univ k C) (h' : C.IsDeformationWithin univ ε D)
    (hk : 0 ≤ k) (hε : 0 ≤ ε) (hkε : k * ε < 1) :
    A.IsDeformationWithin univ ((k + ε) / (1 - k * ε)) D := by
  have hC := nodes_eq_zero_of_isDeformationWithin hA h
  have hD := nodes_eq_zero_of_isDeformationWithin hC h'
  have hno : ∀ {E : StableNodalCurve g n}, E.nodes = 0 → E.nodeSet = ∅ := fun {E} he => by
    have : IsEmpty (Fin E.nodes) := by rw [he]; infer_instance
    exact range_eq_empty _
  obtain ⟨f₁, s₁, m₁, -, i₁, -, U₁, h₁, -, hU₁, c₁, e₁, L₁⟩ := h
  obtain ⟨f₂, s₂, m₂, -, i₂, -, U₂, h₂, -, hU₂, c₂, e₂, L₂⟩ := h'
  obtain rfl := univ_subset_iff.1 hU₁
  obtain rfl := univ_subset_iff.1 hU₂
  refine ⟨f₁.comp f₂, s₁.comp s₂, fun i => by simp [m₁, m₂], fun q hq => by simp [hno hD] at hq,
    fun p _ q _ e => ?_, fun p hp => by simp [hno hA] at hp, univ, h₂ ∘ h₁, isOpen_univ,
    subset_rfl, c₂.comp c₁ (mapsTo_univ _ _), fun x _ => by simp [e₁, e₂], fun x _ L hL => ?_⟩
  · exact i₂ (by simp [hno hC]) (by simp [hno hC]) (i₁ (by simp [hno hA]) (by simp [hno hA]) e)
  have d₁ : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) h₁ x :=
    (c₁.contMDiffAt univ_mem).mdifferentiableAt one_ne_zero
  have d₂ : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) h₂ (h₁ x) :=
    (c₂.contMDiffAt univ_mem).mdifferentiableAt one_ne_zero
  obtain ⟨P, hP⟩ : ∃ P : ℂ →L[ℝ] ℂ, P = mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) h₁ x := ⟨_, rfl⟩
  obtain ⟨Q, hQ⟩ : ∃ Q : ℂ →L[ℝ] ℂ, Q = mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) h₂ (h₁ x) := ⟨_, rfl⟩
  obtain ⟨bP, nP⟩ := L₁ x trivial P hP
  obtain ⟨bQ, nQ⟩ := L₂ (h₁ x) trivial Q hQ
  obtain rfl : L = Q.comp P := by rw [hL, hP, hQ]; exact mfderiv_comp x d₂ d₁
  refine ⟨bQ.comp bP, ?_⟩
  set p := P 1 - Complex.I * P Complex.I
  set q := P 1 + Complex.I * P Complex.I
  set p' := Q 1 - Complex.I * Q Complex.I
  set q' := Q 1 + Complex.I * Q Complex.I
  have hlin : ∀ v : ℂ, Q v = (p' * v + q' * conj v) / 2 := fun v => by
    obtain ⟨a, b, rfl⟩ : ∃ a b : ℝ, v = a + b * Complex.I := ⟨_, _, (Complex.re_add_im v).symm⟩
    have h : (a : ℂ) + b * Complex.I = a • (1 : ℂ) + b • Complex.I := by simp [Complex.real_smul]
    conv_lhs => rw [h, map_add, _root_.map_smul, _root_.map_smul]
    simp [p', q', Complex.real_smul]
    linear_combination ((b : ℂ) * Q Complex.I) * Complex.I_mul_I
  have e1 : (Q.comp P) 1 + Complex.I * (Q.comp P) Complex.I = (p' * q + q' * conj p) / 2 := by
    simp [hlin, p, q]; ring
  have e2 : (Q.comp P) 1 - Complex.I * (Q.comp P) Complex.I = (p' * p + q' * conj q) / 2 := by
    simp [hlin, p, q]; ring
  rw [e1, e2, norm_div, norm_div, ← mul_div_assoc]
  refine div_le_div_of_nonneg_right ?_ (norm_nonneg _)
  rw [div_mul_eq_mul_div, le_div_iff₀ (by linarith)]
  have h1 := norm_add_le (p' * q) (q' * conj p)
  have h2 := norm_sub_le_norm_add (p' * p) (q' * conj q)
  simp only [norm_mul, Complex.norm_conj] at h1 h2
  have a1 := mul_le_mul_of_nonneg_left nP (norm_nonneg p')
  have a2 := mul_le_mul_of_nonneg_right nQ (norm_nonneg p)
  have a3 := mul_le_mul nQ nP (norm_nonneg _) (mul_nonneg hε (norm_nonneg _))
  nlinarith [norm_nonneg (p' * p + q' * conj q), mul_nonneg (norm_nonneg p') (norm_nonneg p)]

/-- Isomorphic smooth curves have conformal deformations onto each other. -/
theorem isDeformationWithin_of_biholomorph {C D : StableNodalCurve g n} (hC : C.nodes = 0)
    (hD : D.nodes = 0) (e : RiemannSurface.Biholomorph C.carrier D.carrier)
    (hm : ∀ i, D.mark i = e.toEquiv (C.mark i)) : C.IsDeformationWithin univ 0 D := by
  have : IsEmpty (Fin C.nodes) := by rw [hC]; infer_instance
  have : IsEmpty (Fin D.nodes) := by rw [hD]; infer_instance
  let f : C(D.Glued, C.Glued) :=
    ⟨Quot.lift (fun y => C.toGlued (e.toEquiv.symm y)) fun _ _ h => isEmptyElim h.choose,
      continuous_quot_lift _ (continuous_quot_mk.comp e.mdifferentiable_invFun.continuous)⟩
  have hf : ∀ y, f (D.toGlued y) = C.toGlued (e.toEquiv.symm y) := fun _ => rfl
  have hinj : Injective C.toGlued := fun u v h =>
    congrArg (Quot.lift (fun u : C.carrier => u) fun _ _ hk => isEmptyElim hk.choose) h
  refine ⟨f, fun p => ?_, fun i => by rw [hf, hm, Equiv.symm_apply_apply],
    fun q hq => by simp [nodeSet] at hq, fun p _ q _ h => ?_, fun p hp => by simp [nodeSet] at hp,
    univ, e.toEquiv, isOpen_univ, subset_rfl, fun x _ => ?_,
    fun x _ => by rw [hf, Equiv.symm_apply_apply], fun x _ L hL => ?_⟩
  · obtain ⟨x, rfl⟩ := Quot.exists_rep p
    exact ⟨D.toGlued (e.toEquiv x), by rw [hf, Equiv.symm_apply_apply]; rfl⟩
  · obtain ⟨y, rfl⟩ := Quot.exists_rep p
    obtain ⟨z, rfl⟩ := Quot.exists_rep q
    rw [e.toEquiv.symm.injective (hinj h)]
  · refine (contMDiffAt_iff.2
      ⟨e.mdifferentiable_toFun.continuous.continuousAt, ?_⟩).contMDiffWithinAt
    have h := (mdifferentiable_iff.1 e.mdifferentiable_toFun).2 x (e.toEquiv x)
    have hopen : IsOpen ((extChartAt 𝓘(ℂ) x).target ∩ (extChartAt 𝓘(ℂ) x).symm ⁻¹'
        (e.toEquiv ⁻¹' (extChartAt 𝓘(ℂ) (e.toEquiv x)).source)) :=
      (continuousOn_extChartAt_symm x).isOpen_inter_preimage (isOpen_extChartAt_target x)
        ((isOpen_extChartAt_source _).preimage e.mdifferentiable_toFun.continuous)
    exact (((h.contDiffOn hopen).contDiffAt (hopen.mem_nhds ⟨mem_extChartAt_target x,
      by simp⟩)).restrict_scalars ℝ).contDiffWithinAt
  · obtain ⟨Lc, hLc⟩ : ∃ Lc : ℂ →L[ℂ] ℂ, Lc = mfderiv 𝓘(ℂ) 𝓘(ℂ) e.toEquiv x := ⟨_, rfl⟩
    have hd : HasMFDerivAt 𝓘(ℂ) 𝓘(ℂ) e.toEquiv x Lc :=
      hLc ▸ (e.mdifferentiable_toFun x).hasMFDerivAt
    have hR : HasMFDerivAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) e.toEquiv x (Lc.restrictScalars ℝ) :=
      ⟨hd.1, hd.2.restrictScalars ℝ⟩
    obtain rfl : L = Lc.restrictScalars ℝ := hL.trans hR.mfderiv
    have hLI : Lc Complex.I = Complex.I * Lc 1 := by
      simpa using Lc.map_smul Complex.I (1 : ℂ)
    have hne : Lc 1 ≠ 0 := by
      intro h0
      obtain ⟨Li, hLi⟩ : ∃ Li : ℂ →L[ℂ] ℂ, Li = mfderiv 𝓘(ℂ) 𝓘(ℂ) e.invFun (e.toEquiv x) :=
        ⟨_, rfl⟩
      have hi' : HasMFDerivAt 𝓘(ℂ) 𝓘(ℂ) e.invFun (e.toEquiv x) Li :=
        hLi ▸ (e.mdifferentiable_invFun (e.toEquiv x)).hasMFDerivAt
      have hinv := hi'.comp x hd
      have hid : (e.invFun ∘ e.toEquiv) = id := funext e.toEquiv.symm_apply_apply
      rw [hid] at hinv
      have h1 := (hinv.mfderiv.symm.trans mfderiv_id : _ = ContinuousLinearMap.id ℂ ℂ)
      have h2 : Li (Lc 1) = (1 : ℂ) :=
        DFunLike.congr_fun h1 (1 : ℂ)
      rw [h0, map_zero] at h2
      exact zero_ne_one h2
    refine ⟨?_, ?_⟩
    · have hi : Injective Lc := fun u w h => by
        have hu : ∀ u : ℂ, Lc u = u * Lc 1 := fun u => by simpa using Lc.map_smul u (1 : ℂ)
        rw [hu u, hu w] at h
        exact mul_right_cancel₀ hne h
      exact ⟨hi, (LinearMap.injective_iff_surjective (f := Lc.toLinearMap)).1 hi⟩
    · simp only [ContinuousLinearMap.coe_restrictScalars', hLI]
      rw [← mul_assoc, Complex.I_mul_I, neg_one_mul, add_neg_cancel, norm_zero, zero_mul]

/-- A `C¹` map of the sphere in the coordinate of the plane. -/
theorem hasFDerivAt_chartZero {h : OnePoint ℂ → OnePoint ℂ} {z : ℂ}
    (hs : ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) 1 h z) (hz : h z ≠ ∞) :
    ContDiffAt ℝ 1 (fun w : ℂ => chartZero (h w)) z ∧ ∀ L : ℂ →L[ℝ] ℂ,
      L = mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) h z → HasFDerivAt (fun w : ℂ => chartZero (h w)) L z := by
  have hc : chartAt ℂ (h z) = chartZero := by
    obtain ⟨w, hw⟩ := OnePoint.ne_infty_iff_exists.1 hz
    rw [← hw]
    rfl
  have hw : writtenInExtChartAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (z : OnePoint ℂ) h =
      fun w : ℂ => chartZero (h w) := by
    funext w
    simp only [writtenInExtChartAt, extChartAt, OpenPartialHomeomorph.extend,
      modelWithCornersSelf_partialEquiv, PartialEquiv.trans_refl]
    show chartAt ℂ (h z) (h (chartZero.symm w)) = _
    rw [hc, chartZero_symm_apply]
  have hp : extChartAt 𝓘(ℝ, ℂ) (z : OnePoint ℂ) z = z := by
    simp only [extChartAt, OpenPartialHomeomorph.extend, modelWithCornersSelf_partialEquiv,
      PartialEquiv.trans_refl]
    exact chartZero_coe z
  constructor
  · have h2 := (contMDiffAt_iff.1 hs).2
    rw [modelWithCornersSelf_coe, range_id] at h2
    have h3 := h2.contDiffAt univ_mem
    rw [← hw]
    simpa [writtenInExtChartAt, hp,
      show chartAt ℂ (z : OnePoint ℂ) (z : OnePoint ℂ) = z from chartZero_coe z] using h3
  · intro L hL
    have h2 := (hs.mdifferentiableAt one_ne_zero).hasMFDerivAt.2
    rw [← hL, modelWithCornersSelf_coe, range_id, hw, hp] at h2
    exact h2.hasFDerivAt univ_mem

/-- A deformation of spheres with four marked points is a homeomorphism of the plane which fixes
`0` and `1` and carries the fourth point to the fourth point. -/
theorem exists_homeomorph_of_isDeformationWithin {a b : ℂ} {ha0 : a ≠ 0} {ha1 : a ≠ 1}
    {hb0 : b ≠ 0} {hb1 : b ≠ 1} {K : Set (OnePoint ℂ)} {k : ℝ}
    (hd : (fourPointSphere a ha0 ha1).IsDeformationWithin K k (fourPointSphere b hb0 hb1)) :
    ∃ (e : ℂ ≃ₜ ℂ) (U : Set ℂ), IsOpen U ∧ (∀ z : ℂ, (z : OnePoint ℂ) ∈ K → z ∈ U) ∧
      ContDiffOn ℝ 1 e U ∧ e 0 = 0 ∧ e 1 = 1 ∧ e a = b ∧ ∀ z : ℂ, (z : OnePoint ℂ) ∈ K →
        ‖fderiv ℝ e z 1 + Complex.I * fderiv ℝ e z Complex.I‖ ≤
          k * ‖fderiv ℝ e z 1 - Complex.I * fderiv ℝ e z Complex.I‖ := by
  obtain ⟨f, hsur, hmark, -, hinj, -, U, h, hU, hKU, hh, hfh, hL⟩ := hd
  let A := fourPointSphere a ha0 ha1
  let B := fourPointSphere b hb0 hb1
  let r : A.Glued → OnePoint ℂ := Quot.lift (fun u => u) fun _ _ hk => hk.choose.elim0
  have hr : Continuous r := continuous_quot_lift _ continuous_id
  have hinjr : Injective r := fun p q e => by
    obtain ⟨x, rfl⟩ := Quot.exists_rep p
    obtain ⟨y, rfl⟩ := Quot.exists_rep q
    exact congrArg _ e
  have hinjB : Injective B.toGlued := fun u v e =>
    congrArg (Quot.lift (fun u : OnePoint ℂ => u) fun _ _ hk => hk.choose.elim0) e
  have hno : A.nodeSet = ∅ := Set.range_eq_empty _
  have hfi : Injective f := fun p q e => hinj (by simp [A, hno]) (by simp [A, hno]) e
  let F : OnePoint ℂ ≃ₜ OnePoint ℂ := Continuous.homeoOfEquivCompactToT2
    (f := Equiv.ofBijective (fun x => r (f (B.toGlued x)))
      ⟨fun u v e => hinjB (hfi (hinjr e)), fun y => by
        obtain ⟨p, hp⟩ := hsur (A.toGlued y)
        obtain ⟨x, rfl⟩ := Quot.exists_rep p
        exact ⟨x, congrArg r hp⟩⟩) (hr.comp (f.continuous.comp continuous_quot_mk))
  have hF : ∀ x, F x = r (f (B.toGlued x)) := fun _ => rfl
  have hm : ∀ i, F.symm (fourMarks a i) = fourMarks b i := fun i =>
    F.symm_apply_eq.2 (congrArg r (hmark i)).symm
  have hFh : ∀ x ∈ U, F.symm x = h x := fun x hx =>
    F.symm_apply_eq.2 (congrArg r (hfh x hx)).symm
  have hinf : F.symm (∞ : OnePoint ℂ) = (∞ : OnePoint ℂ) := hm 2
  have hfin : ∀ z : ℂ, ∃ w : ℂ, (w : OnePoint ℂ) = F.symm z := fun z =>
    OnePoint.ne_infty_iff_exists.1 fun e =>
      OnePoint.coe_ne_infty z (F.symm.injective (e.trans hinf.symm))
  have hfin' : ∀ w : ℂ, ∃ z : ℂ, (z : OnePoint ℂ) = F w := fun w =>
    OnePoint.ne_infty_iff_exists.1 fun e =>
      OnePoint.coe_ne_infty w ((F.symm_apply_apply _).symm.trans ((congrArg F.symm e).trans hinf))
  choose e he using hfin
  choose e' he' using hfin'
  let E : ℂ ≃ₜ ℂ :=
    { toFun := e
      invFun := e'
      left_inv := fun z => OnePoint.coe_injective
        ((he' _).trans ((congrArg F (he z)).trans (F.apply_symm_apply _)))
      right_inv := fun w => OnePoint.coe_injective
        ((he _).trans ((congrArg F.symm (he' w)).trans (F.symm_apply_apply _)))
      continuous_toFun := (OnePoint.isOpenEmbedding_coe.continuous_iff).2
        ((funext he : ((↑) : ℂ → OnePoint ℂ) ∘ e = F.symm ∘ (↑)) ▸
          F.symm.continuous.comp OnePoint.continuous_coe)
      continuous_invFun := (OnePoint.isOpenEmbedding_coe.continuous_iff).2
        ((funext he' : ((↑) : ℂ → OnePoint ℂ) ∘ e' = F ∘ (↑)) ▸
          F.continuous.comp OnePoint.continuous_coe) }
  have hE : ⇑E = fun w : ℂ => chartZero (F.symm w) := funext fun w => by
    rw [← he w, chartZero_coe]
    rfl
  have hs : ∀ z : ℂ, (z : OnePoint ℂ) ∈ U → ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) 1 F.symm z := fun z hz =>
    (hh.congr hFh).contMDiffAt (hU.mem_nhds hz)
  have hne : ∀ z : ℂ, F.symm z ≠ ∞ := fun z => he z ▸ OnePoint.coe_ne_infty _
  refine ⟨E, (↑) ⁻¹' U, hU.preimage OnePoint.continuous_coe, fun z hz => hKU hz, fun z hz => ?_,
    OnePoint.coe_injective ((he 0).trans (hm 0)), OnePoint.coe_injective ((he 1).trans (hm 1)),
    OnePoint.coe_injective ((he a).trans (hm 3)), fun z hz => ?_⟩
  · rw [hE]
    exact (hasFDerivAt_chartZero (hs z hz) (hne z)).1.contDiffWithinAt
  · obtain ⟨L, hL'⟩ : ∃ L : ℂ →L[ℝ] ℂ, L = mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) F.symm (z : OnePoint ℂ) :=
      ⟨_, rfl⟩
    have h1 : F.symm =ᶠ[𝓝 (z : OnePoint ℂ)] h :=
      Filter.eventuallyEq_of_mem (hU.mem_nhds (hKU hz)) hFh
    rw [hE, ((hasFDerivAt_chartZero (hs z (hKU hz)) (hne z)).2 L hL').fderiv]
    exact (hL z hz L (hL'.trans h1.mfderiv_eq)).2

/-- No deformation with dilatation at most one half outside the unit disc carries a far position of
the fourth point to the segment `[-1, 0)`. -/
theorem not_isDeformationWithin_of_far {k a b : ℝ} (hk : k ≤ 1 / 2) (ha : farPoint ≤ a)
    (hb : b ∈ Ico (-1) 0) (ha0 : (a : ℂ) ≠ 0) (ha1 : (a : ℂ) ≠ 1) (hb0 : (b : ℂ) ≠ 0)
    (hb1 : (b : ℂ) ≠ 1) {K : Set (OnePoint ℂ)} (hK : ∀ z : ℂ, 1 ≤ ‖z‖ → (z : OnePoint ℂ) ∈ K) :
    ¬ (fourPointSphere a ha0 ha1).IsDeformationWithin K k (fourPointSphere b hb0 hb1) := by
  intro h
  obtain ⟨e, U, hU, hKU, he, h0, h1, hab, hd⟩ := exists_homeomorph_of_isDeformationWithin h
  exact not_quasiconformal e hU (fun z hz => hKU z (hK z hz)) he
    (fun z hz => (hd z (hK z hz)).trans (mul_le_mul_of_nonneg_right hk (norm_nonneg _))) h0 h1 ha hb
    hab

/-- No deformation with dilatation below one half carries the far position to `-1`. -/
theorem not_isDeformationWithin_far {k : ℝ} (hk : k ≤ 1 / 2) (ha0 : (farPoint : ℂ) ≠ 0)
    (ha1 : (farPoint : ℂ) ≠ 1) (hb0 : (-1 : ℂ) ≠ 0) (hb1 : (-1 : ℂ) ≠ 1) :
    ¬ (fourPointSphere farPoint ha0 ha1).IsDeformationWithin univ k
      (fourPointSphere (-1) hb0 hb1) := by
  have h := not_isDeformationWithin_of_far (b := -1) hk le_rfl (by norm_num) ha0 ha1 (by norm_num)
    (by norm_num) fun z _ => mem_univ _
  simpa only [Complex.ofReal_neg, Complex.ofReal_one] using h

/-- A deformation is injective over the smooth points: if it is almost conformal outside the unit
disc only, it still cannot carry a far position of the fourth point to `-1 / 2`. -/
theorem exists_not_isDeformationWithin_outside_disc :
    ∃ (a : ℝ) (ha0 : (a : ℂ) ≠ 0) (ha1 : (a : ℂ) ≠ 1),
      ¬ (fourPointSphere a ha0 ha1).IsDeformationWithin {x | ∀ z : ℂ, x = z → 1 ≤ ‖z‖} (1 / 2)
        (fourPointSphere (-1 / 2) (by norm_num) (by norm_num)) := by
  have ha0 : (farPoint : ℂ) ≠ 0 := by
    exact_mod_cast (zero_lt_one.trans one_lt_farPoint).ne'
  have ha1 : (farPoint : ℂ) ≠ 1 := by exact_mod_cast one_lt_farPoint.ne'
  have hb : ((-1 / 2 : ℝ) : ℂ) = -1 / 2 := by push_cast; ring
  refine ⟨farPoint, ha0, ha1, ?_⟩
  have h := not_isDeformationWithin_of_far (b := -1 / 2) (K := {x | ∀ z : ℂ, x = z → 1 ≤ ‖z‖})
    le_rfl le_rfl (by norm_num) ha0 ha1 (by norm_num) (by norm_num) fun z hz w hw => by
      rwa [← OnePoint.coe_injective hw]
  simpa only [hb] using h

/-- The topology sees the complex structure: an open set contains one position of the fourth point
and not another. -/
theorem exists_isOpen_separating_fourPointSphere :
    ∃ (a b : ℂ) (ha0 : a ≠ 0) (ha1 : a ≠ 1) (hb0 : b ≠ 0) (hb1 : b ≠ 1)
      (S : Set (StableNodalCurve.Moduli 0 4)), IsOpen S ∧
        Moduli.mk (fourPointSphere a ha0 ha1) ∈ S ∧ Moduli.mk (fourPointSphere b hb0 hb1) ∉ S := by
  have ha0 : (farPoint : ℂ) ≠ 0 := by
    exact_mod_cast (zero_lt_one.trans one_lt_farPoint).ne'
  have ha1 : (farPoint : ℂ) ≠ 1 := by exact_mod_cast one_lt_farPoint.ne'
  let A := fourPointSphere (farPoint : ℂ) ha0 ha1
  let Near : StableNodalCurve 0 4 → Prop := fun D =>
    ∃ k, 0 ≤ k ∧ k < 1 / 2 ∧ A.IsDeformationWithin univ k D
  have step : ∀ C D : StableNodalCurve 0 4, D.nodes = C.nodes →
      ∀ e : RiemannSurface.Biholomorph C.carrier D.carrier,
        (∀ i, D.mark i = e.toEquiv (C.mark i)) → Near C → Near D := by
    rintro C D hn e hm ⟨k, hk0, hk, hd⟩
    have hC := nodes_eq_zero_of_isDeformationWithin rfl hd
    have h := isDeformationWithin_trans rfl hd
      (isDeformationWithin_of_biholomorph hC (hn.trans hC) e hm) hk0 le_rfl (by simp)
    exact ⟨k, hk0, hk, by simpa using h⟩
  let S : Set (StableNodalCurve.Moduli 0 4) := {x | Quot.lift Near (fun C D h => by
    obtain ⟨e, σ, -, hm⟩ := h
    have hn : D.nodes = C.nodes := by simpa using (Fintype.card_congr σ).symm
    refine propext ⟨step C D hn e hm, step D C hn.symm (biholomorphSymm e) fun i => ?_⟩
    show C.mark i = e.toEquiv.symm (D.mark i)
    rw [hm, Equiv.symm_apply_apply]) x}
  refine ⟨farPoint, -1, ha0, ha1, by norm_num, by norm_num, S, ?_,
    ⟨0, le_rfl, by norm_num, isDeformationWithin_refl _ _ le_rfl⟩, ?_⟩
  · rintro C ⟨k, hk0, hk, hd⟩
    have hC := nodes_eq_zero_of_isDeformationWithin rfl hd
    have : IsEmpty (Fin C.nodes) := by rw [hC]; infer_instance
    have := C.compactSpace
    refine ⟨univ, isCompact_univ, by
      rw [branchSet, range_eq_empty, range_eq_empty, union_empty]
      exact disjoint_empty _, (1 / 2 - k) / 3, by linarith, fun D hD => ?_⟩
    have hkε : k * ((1 / 2 - k) / 3) < 1 := by nlinarith
    exact ⟨_, div_nonneg (by linarith) (by linarith), by
      rw [div_lt_iff₀ (by linarith)]; nlinarith,
      isDeformationWithin_trans rfl hd hD hk0 (by linarith) hkε⟩
  · rintro ⟨k, -, hk, hd⟩
    exact not_isDeformationWithin_far hk.le ha0 ha1 _ _ hd

/-- A deformation may keep a node. -/
theorem exists_isDeformationWithin_nodes : ∃ (C D : StableNodalCurve 1 1) (K : Set C.carrier)
    (ε : ℝ), C.IsDeformationWithin K ε D ∧ 0 < D.nodes :=
  ⟨nodalSphere, nodalSphere, ∅, 0, isDeformationWithin_refl _ _ le_rfl, one_pos⟩

/-! ### Pinching a circle -/

/-- The radial map that opens the open disc of radius `a + 1` to the plane, is the identity on the
disc of radius `a`, and sends the rest of the sphere to `∞`. -/
def pinch (a : ℝ) (x : OnePoint ℂ) : OnePoint ℂ :=
  x.elim ∞ fun z => if ‖z‖ ≤ a then (z : OnePoint ℂ)
    else sphereInv (((max 0 (a + 1 - ‖z‖) : ℝ) / z : ℂ) : OnePoint ℂ)

/-- The pinching map at a point of the plane. -/
theorem pinch_coe (a : ℝ) (z : ℂ) : pinch a (z : OnePoint ℂ) = if ‖z‖ ≤ a then (z : OnePoint ℂ)
    else sphereInv (((max 0 (a + 1 - ‖z‖) : ℝ) / z : ℂ) : OnePoint ℂ) := rfl

/-- The pinching map is the identity on the disc of radius `a`. -/
theorem pinch_of_le {a : ℝ} {z : ℂ} (h : ‖z‖ ≤ a) :
    pinch a (z : OnePoint ℂ) = (z : OnePoint ℂ) := by
  rw [pinch_coe, if_pos h]

/-- The pinching map sends to `∞` what lies on or outside the circle of radius `a + 1`. -/
theorem pinch_eq_infty_iff {a : ℝ} (ha : 0 < a) (z : ℂ) :
    pinch a (z : OnePoint ℂ) = ∞ ↔ a + 1 ≤ ‖z‖ := by
  rw [pinch_coe]
  split_ifs with h
  · simp only [OnePoint.coe_ne_infty, false_iff]; linarith
  · have hz : z ≠ 0 := fun e => h (by simp [e, ha.le])
    rw [sphereInv_coe]
    simp [hz]

/-- The pinching map on the annulus. -/
theorem pinch_of_lt {a : ℝ} (ha : 0 < a) {z : ℂ} (h1 : a < ‖z‖) (h2 : ‖z‖ < a + 1) :
    pinch a (z : OnePoint ℂ) = ((z / (a + 1 - ‖z‖ : ℝ) : ℂ) : OnePoint ℂ) := by
  have h : (0 : ℝ) < a + 1 - ‖z‖ := by linarith
  rw [pinch_coe, if_neg h1.not_ge, max_eq_right h.le, sphereInv_coe_of_ne, inv_div]
  refine div_ne_zero (Complex.ofReal_ne_zero.2 h.ne') fun e => ?_
  rw [e, norm_zero] at h1
  linarith

/-- The pinching map is continuous. -/
theorem continuous_pinch {a : ℝ} (ha : 0 < a) : Continuous (pinch a) := by
  rw [OnePoint.continuous_iff]
  refine ⟨tendsto_const_nhds.congr' ?_, ?_⟩
  · rw [coclosedCompact_eq_cocompact, ← Metric.cobounded_eq_cocompact]
    filter_upwards [tendsto_norm_cobounded_atTop.eventually_ge_atTop (a + 1)] with z hz
    exact ((pinch_eq_infty_iff ha z).2 hz).symm
  · refine Continuous.congr (continuous_if_le (f := fun z : ℂ => ‖z‖) (g := fun _ => a)
      continuous_norm continuous_const continuous_coe.continuousOn
      (continuous_sphereInv.comp_continuousOn (continuous_coe.comp_continuousOn
        (ContinuousOn.div (by fun_prop) continuousOn_id fun z (hz : a ≤ ‖z‖) e => by
          simp only [id_eq] at e
          rw [e, norm_zero] at hz; linarith)))
      fun z hz => ?_) fun z => (pinch_coe a z).symm
    have hz0 : z ≠ 0 := fun e => by rw [e, norm_zero] at hz; linarith
    simp [hz, sphereInv_coe_of_ne, hz0]

/-- Over the plane the pinching map is injective. -/
theorem injOn_pinch {a : ℝ} (ha : 0 < a) : InjOn (pinch a) {x | pinch a x ≠ ∞} := by
  intro x hx y hy h
  induction x using OnePoint.rec with
  | infty => exact absurd rfl hx
  | coe z =>
  induction y using OnePoint.rec with
  | infty => exact absurd rfl hy
  | coe w =>
    simp only [mem_ofPred_eq, ne_eq, pinch_eq_infty_iff ha, not_le] at hx hy
    have key : ∀ {z w : ℂ}, ‖z‖ ≤ a → a < ‖w‖ → ‖w‖ < a + 1 →
        pinch a (z : OnePoint ℂ) ≠ pinch a (w : OnePoint ℂ) := by
      intro z w hz hw hw' e
      rw [pinch_of_le hz, pinch_of_lt ha hw hw', OnePoint.coe_eq_coe] at e
      rw [e, norm_div, Complex.norm_real, Real.norm_of_nonneg (by linarith),
        div_le_iff₀ (by linarith)] at hz
      nlinarith
    rcases le_or_gt ‖z‖ a with hz | hz <;> rcases le_or_gt ‖w‖ a with hw | hw
    · rwa [pinch_of_le hz, pinch_of_le hw] at h
    · exact absurd h (key hz hw hy)
    · exact absurd h.symm (key hw hz hx)
    · rw [pinch_of_lt ha hz hx, pinch_of_lt ha hw hy, OnePoint.coe_eq_coe] at h
      have hn := congrArg (‖·‖) h
      simp only [norm_div, Complex.norm_real, Real.norm_eq_abs] at hn
      rw [abs_of_pos (by linarith), abs_of_pos (by linarith),
        div_eq_div_iff (by linarith) (by linarith)] at hn
      have e : ‖z‖ = ‖w‖ := by nlinarith
      rw [e, div_left_inj' (Complex.ofReal_ne_zero.2 (by linarith))] at h
      rw [h]

/-- The pinching map is surjective. -/
theorem surjective_pinch {a : ℝ} (ha : 0 < a) : Surjective (pinch a) := by
  intro y
  induction y using OnePoint.rec with
  | infty => exact ⟨∞, rfl⟩
  | coe u =>
    rcases le_or_gt ‖u‖ a with hu | hu
    · exact ⟨_, pinch_of_le hu⟩
    · have hs : 0 < 1 + ‖u‖ := by positivity
      have hn : ‖u * (((a + 1) / (1 + ‖u‖) : ℝ) : ℂ)‖ = ‖u‖ * ((a + 1) / (1 + ‖u‖)) := by
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
      refine ⟨((u * (((a + 1) / (1 + ‖u‖) : ℝ) : ℂ) : ℂ) : OnePoint ℂ), ?_⟩
      rw [pinch_of_lt ha (by rw [hn, mul_div, lt_div_iff₀ hs]; nlinarith)
        (by rw [hn, mul_div, div_lt_iff₀ hs]; nlinarith), hn,
        show a + 1 - ‖u‖ * ((a + 1) / (1 + ‖u‖)) = (a + 1) / (1 + ‖u‖) by field_simp; ring,
        mul_div_cancel_right₀ _ (Complex.ofReal_ne_zero.2 (by positivity))]

/-- The involution `z ↦ c / z` of the sphere, that exchanges the two sides of the pinched
circle when `c = (a + 1)²`. -/
def swapSides (c : ℂ) (x : OnePoint ℂ) : OnePoint ℂ :=
  x.elim ((0 : ℂ) : OnePoint ℂ) fun z => if z = 0 then ∞ else ((c / z : ℂ) : OnePoint ℂ)

/-- The involution at a nonzero point of the plane. -/
theorem swapSides_coe {c z : ℂ} (hz : z ≠ 0) :
    swapSides c (z : OnePoint ℂ) = ((c / z : ℂ) : OnePoint ℂ) := by
  show (if z = 0 then _ else _) = _
  rw [if_neg hz]

/-- The involution sends `0` to `∞`. -/
theorem swapSides_zero (c : ℂ) : swapSides c ((0 : ℂ) : OnePoint ℂ) = ∞ := by
  show (if (0 : ℂ) = 0 then _ else _) = _
  rw [if_pos rfl]

/-- The involution squares to the identity. -/
theorem swapSides_swapSides {c : ℂ} (hc : c ≠ 0) (x : OnePoint ℂ) :
    swapSides c (swapSides c x) = x := by
  induction x using OnePoint.rec with
  | infty => exact swapSides_zero c
  | coe z =>
    by_cases hz : z = 0
    · subst hz; rw [swapSides_zero]; rfl
    · rw [swapSides_coe hz, swapSides_coe (div_ne_zero hc hz), div_div_cancel₀ hc]

/-- The involution is the inversion after division by `c`. -/
theorem swapSides_eq (c : ℂ) (hc : c ≠ 0) (x : OnePoint ℂ) :
    swapSides c x = sphereInv (x.elim ∞ fun z => ((z / c : ℂ) : OnePoint ℂ)) := by
  induction x using OnePoint.rec with
  | infty => rfl
  | coe z =>
    show _ = sphereInv ((z / c : ℂ) : OnePoint ℂ)
    by_cases hz : z = 0
    · subst hz; simp [swapSides_zero]
    · rw [swapSides_coe hz, sphereInv_coe_of_ne (div_ne_zero hz hc), inv_div]

/-- The involution is continuous. -/
theorem continuous_swapSides {c : ℂ} (hc : c ≠ 0) : Continuous (swapSides c) := by
  have h : ⇑(Homeomorph.mulRight₀ c⁻¹ (inv_ne_zero hc)).onePointCongr =
      fun x : OnePoint ℂ => x.elim ∞ fun z => ((z / c : ℂ) : OnePoint ℂ) := by
    funext x
    induction x using OnePoint.rec <;> simp [div_eq_mul_inv]
  rw [funext (swapSides_eq c hc), ← Function.comp_def, ← h]
  exact continuous_sphereInv.comp (Homeomorph.continuous _)

/-- The involution is holomorphic. -/
theorem contMDiff_swapSides {c : ℂ} (hc : c ≠ 0) :
    ContMDiff 𝓘(ℂ) 𝓘(ℂ) (⊤ : WithTop ℕ∞) (swapSides c) := by
  intro x
  rw [contMDiffAt_iff]
  refine ⟨(continuous_swapSides hc).continuousAt, ?_⟩
  simp only [extChartAt, OpenPartialHomeomorph.extend, modelWithCornersSelf_partialEquiv,
    PartialEquiv.trans_refl, modelWithCornersSelf_coe, range_id]
  apply ContDiffAt.contDiffWithinAt
  induction x using OnePoint.rec with
  | infty =>
    refine (contDiffAt_id.const_smul c).congr_of_eventuallyEq (Eventually.of_forall fun w => ?_)
    show chartZero (swapSides c (chartInfty.symm w)) = c • w
    by_cases hw : w = 0
    · subst hw
      rw [chartInfty_symm_apply, sphereInv_zero,
        show swapSides c ∞ = ((0 : ℂ) : OnePoint ℂ) from rfl, chartZero_coe, smul_zero]
    · rw [chartInfty_symm_apply, sphereInv_coe_of_ne hw, swapSides_coe (inv_ne_zero hw),
        chartZero_coe, div_inv_eq_mul, smul_eq_mul]
  | coe z =>
    by_cases hz : z = 0
    · subst hz
      refine (contDiffAt_id.const_smul c⁻¹).congr_of_eventuallyEq
        (Eventually.of_forall fun w => ?_)
      show (chartAt ℂ (swapSides c ((0 : ℂ) : OnePoint ℂ)))
        (swapSides c (chartZero.symm w)) = c⁻¹ • w
      rw [swapSides_zero, show chartAt ℂ (∞ : OnePoint ℂ) = chartInfty from rfl,
        chartZero_symm_apply,
        chartInfty_apply, swapSides_eq c hc, sphereInv_sphereInv]
      show chartZero ((w / c : ℂ) : OnePoint ℂ) = _
      rw [chartZero_coe, smul_eq_mul, div_eq_inv_mul]
    · have hz' : (chartAt ℂ (z : OnePoint ℂ)).toPartialEquiv (z : OnePoint ℂ) = z := chartZero_coe z
      rw [hz']
      refine ((contDiffAt_const (c := c)).div contDiffAt_id hz).congr_of_eventuallyEq
        ((isOpen_ne.eventually_mem hz).mono fun w hw => ?_)
      show (chartAt ℂ (swapSides c (z : OnePoint ℂ))) (swapSides c (chartZero.symm w)) = c / w
      rw [swapSides_coe hz, show chartAt ℂ ((c / z : ℂ) : OnePoint ℂ) = chartZero from rfl,
        chartZero_symm_apply, swapSides_coe hw, chartZero_coe]

/-- A holomorphic map read over `ℝ`: it is of class `C¹` and its derivative is complex linear. -/
theorem real_of_holomorphic {X Y : Type*} [TopologicalSpace X] [ChartedSpace ℂ X]
    [TopologicalSpace Y] [ChartedSpace ℂ Y] {f : X → Y}
    (hf : ContMDiff 𝓘(ℂ) 𝓘(ℂ) (⊤ : WithTop ℕ∞) f) (x : X) :
    ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) 1 f x ∧ ∃ Lc : ℂ →L[ℂ] ℂ,
      HasMFDerivAt 𝓘(ℂ) 𝓘(ℂ) f x Lc ∧
        HasMFDerivAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) f x (Lc.restrictScalars ℝ) := by
  obtain ⟨hc, hd⟩ := contMDiffAt_iff.1 (hf x)
  refine ⟨contMDiffAt_iff.2 ⟨hc, ?_⟩, ?_⟩
  · exact (hd.of_le le_top).restrict_scalars ℝ
  · have h := ((hf x).mdifferentiableAt (by simp)).hasMFDerivAt
    exact ⟨_, h, h.1, h.2.restrictScalars ℝ⟩

/-- On every compact set of smooth points of two spheres joined at a node, some four points on
one sphere deform conformally onto them, pinching a circle to the node. -/
theorem exists_isDeformationWithin_twoSpheres {K : Set twoSpheres.carrier} (hK : IsCompact K)
    (hKd : Disjoint K twoSpheres.branchSet) {ε : ℝ} (hε : 0 ≤ ε) :
    ∃ (c : ℂ) (h0 : c ≠ 0) (h1 : c ≠ 1),
      twoSpheres.IsDeformationWithin K ε (fourPointSphere c h0 h1) := by
  classical
  let B : ℕ → Set (OnePoint ℂ) := fun m => (↑) '' Metric.ball (0 : ℂ) (m + 1)
  have hBo : ∀ m, IsOpen (B m) := fun m =>
    OnePoint.isOpenEmbedding_coe.isOpenMap _ Metric.isOpen_ball
  have hcover : K ⊆ ⋃ m, (Sum.inl '' B m ∪ Sum.inr '' B m) := by
    rintro (x | x) hx <;>
    · have hne : x ≠ ∞ := by
        rintro rfl
        exact Set.disjoint_left.1 hKd hx (by simp [branchSet])
      obtain ⟨z, rfl⟩ := OnePoint.ne_infty_iff_exists.1 hne
      obtain ⟨m, hm⟩ := exists_nat_gt ‖z‖
      refine mem_iUnion.2 ⟨m, ?_⟩
      simp [B]
      linarith
  obtain ⟨m, hm⟩ := hK.elim_directed_cover _
    (fun m => (isOpenMap_inl _ (hBo m)).union (isOpenMap_inr _ (hBo m))) hcover
    (Monotone.directed_le fun m m' hmm => union_subset_union
      (image_mono (image_mono (Metric.ball_subset_ball (by gcongr))))
      (image_mono (image_mono (Metric.ball_subset_ball (by gcongr)))))
  set a : ℝ := m + 1 with hadef
  have ha : 0 < a := by positivity
  have ha1 : 1 ≤ a := by simp [hadef]
  set c : ℂ := (((a + 1) ^ 2 : ℝ) : ℂ) with hcdef
  have hc0 : c ≠ 0 := Complex.ofReal_ne_zero.2 (by positivity)
  have hc1 : c ≠ 1 := fun e => by
    have : (a + 1) ^ 2 = 1 := by exact_mod_cast (hcdef ▸ e : (((a + 1) ^ 2 : ℝ) : ℂ) = 1)
    nlinarith
  refine ⟨c, hc0, hc1, ?_⟩
  let C := twoSpheres
  let D := fourPointSphere c hc0 hc1
  let J := swapSides c
  -- the sphere `D` is covered by the two discs
  have hside : ∀ x, pinch a x = ∞ ∨ pinch a (J x) = ∞ := by
    intro x
    induction x using OnePoint.rec with
    | infty => exact Or.inl rfl
    | coe z =>
      by_cases hz : z = 0
      · subst hz; exact Or.inr (by rw [show J _ = _ from swapSides_zero c]; rfl)
      · rw [show J _ = _ from swapSides_coe hz, pinch_eq_infty_iff ha, pinch_eq_infty_iff ha,
          norm_div, hcdef, Complex.norm_real, Real.norm_of_nonneg (by positivity),
          le_div_iff₀ (norm_pos_iff.2 hz)]
        rcases le_or_gt (a + 1) ‖z‖ with h' | h'
        · exact Or.inl h'
        · exact Or.inr (by nlinarith)
  -- coordinates of the nodal curve
  let P : C.Glued → OnePoint ℂ × OnePoint ℂ :=
    Quot.lift (Sum.elim (fun u => (u, ∞)) fun u => (∞, u)) (by
      rintro x y ⟨k, hk⟩
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj hk
      rfl)
  have hPc : Continuous P :=
    continuous_quot_lift _ (continuous_sum_dom.2 ⟨by fun_prop, by fun_prop⟩)
  have hnode : C.toGlued (Sum.inl ∞) = C.toGlued (Sum.inr ∞) := Quot.sound ⟨0, rfl⟩
  have hPi : Injective P := by
    intro p q e
    obtain ⟨x | x, rfl⟩ := Quot.exists_rep p <;> obtain ⟨y | y, rfl⟩ := Quot.exists_rep q <;>
      simp only [P, Sum.elim_inl, Sum.elim_inr, Prod.mk.injEq] at e
    · rw [e.1]
    · rw [e.1, ← e.2]; exact hnode
    · rw [e.2, ← e.1]; exact hnode.symm
    · rw [e.2]
  have : CompactSpace C.Glued := Quot.compactSpace
  have hPe : IsEmbedding P := (hPc.isClosedEmbedding hPi).isEmbedding
  let F0 : OnePoint ℂ → C.Glued := fun x =>
    if pinch a (J x) = ∞ then C.toGlued (Sum.inl (pinch a x))
    else C.toGlued (Sum.inr (pinch a (J x)))
  have hPF : ∀ x, P (F0 x) = (pinch a x, pinch a (J x)) := by
    intro x
    simp only [F0]
    split_ifs with h'
    · rw [h']; rfl
    · rw [(hside x).resolve_right h']; rfl
  have hF0 : Continuous F0 := hPe.isInducing.continuous_iff.2 (by
    rw [show P ∘ F0 = _ from funext hPF]
    exact (continuous_pinch ha).prodMk ((continuous_pinch ha).comp (continuous_swapSides hc0)))
  let f : C(D.Glued, C.Glued) :=
    ⟨Quot.lift F0 fun _ _ hk => hk.choose.elim0, continuous_quot_lift _ hF0⟩
  have hf : ∀ x, f (D.toGlued x) = F0 x := fun _ => rfl
  have hDinj : Injective D.toGlued := fun u v e =>
    congrArg (Quot.lift (fun u : OnePoint ℂ => u) fun _ _ hk => hk.choose.elim0) e
  have hDno : D.nodeSet = ∅ := Set.range_eq_empty _
  have hCno : C.nodeSet = {C.toGlued (Sum.inl ∞)} := by
    simp [nodeSet, C, range_unique]
  have hPnode : P (C.toGlued (Sum.inl ∞)) = (∞, ∞) := rfl
  have hnodeiff : ∀ x, F0 x ∈ C.nodeSet ↔ pinch a x = ∞ ∧ pinch a (J x) = ∞ := fun x => by
    rw [hCno, mem_singleton_iff, ← hPi.eq_iff, hPF, hPnode, Prod.mk.injEq]
  have hJ : ∀ x, J (J x) = x := swapSides_swapSides hc0
  refine ⟨f, fun p => ?_, fun i => ?_, fun q hq => hq.choose.elim0, fun p hp q hq e => ?_,
    fun p hp => Or.inr ?_, Sum.inl '' B m ∪ Sum.inr '' B m, Sum.elim id J,
    (isOpenMap_inl _ (hBo m)).union (isOpenMap_inr _ (hBo m)), hm, fun x _ => ?_, ?_, ?_⟩
  · have hn : ‖((a + 1 : ℝ) : ℂ)‖ = a + 1 := by
      rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    have hz : ((a + 1 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (by positivity)
    have hmid : P (f (D.toGlued (((a + 1 : ℝ) : ℂ) : OnePoint ℂ))) = (∞, ∞) := by
      rw [hf, hPF, (pinch_eq_infty_iff ha _).2 hn.ge, show J _ = _ from swapSides_coe hz,
        (pinch_eq_infty_iff ha _).2]
      rw [norm_div, hn, hcdef, Complex.norm_real, Real.norm_of_nonneg (by positivity),
        le_div_iff₀ (by positivity)]
      nlinarith
    obtain ⟨x | x, rfl⟩ := Quot.exists_rep p <;> obtain ⟨w, rfl⟩ := surjective_pinch ha x
    · by_cases hw : pinch a w = ∞
      · exact ⟨_, hPi (hmid.trans (by rw [hw]; rfl))⟩
      · refine ⟨D.toGlued w, hPi ?_⟩
        rw [hf, hPF, (hside w).resolve_left hw]
        rfl
    · by_cases hw : pinch a w = ∞
      · exact ⟨_, hPi (hmid.trans (by rw [hw]; rfl))⟩
      · refine ⟨D.toGlued (J w), hPi ?_⟩
        rw [hf, hPF, hJ, (hside (J w)).resolve_right (by rw [hJ]; exact hw)]
        rfl
  · rw [hf]
    refine hPi ((hPF _).trans ?_)
    have e0 : pinch a ((0 : ℂ) : OnePoint ℂ) = ((0 : ℂ) : OnePoint ℂ) :=
      pinch_of_le (by simp [ha.le])
    have e1 : pinch a ((1 : ℂ) : OnePoint ℂ) = ((1 : ℂ) : OnePoint ℂ) := pinch_of_le (by simp [ha1])
    have ec : pinch a (c : OnePoint ℂ) = ∞ := (pinch_eq_infty_iff ha c).2 (by
      rw [hcdef, Complex.norm_real, Real.norm_of_nonneg (by positivity)]; nlinarith)
    fin_cases i
    · show (pinch a _, pinch a (J _)) = (((0 : ℂ) : OnePoint ℂ), ∞)
      simp [fourMarks, J, swapSides_zero, e0]; rfl
    · show (pinch a _, pinch a (J _)) = (((1 : ℂ) : OnePoint ℂ), ∞)
      simp [fourMarks, J, swapSides_coe, e1, ec]
    · show (pinch a _, pinch a (J _)) = (∞, ((0 : ℂ) : OnePoint ℂ))
      simp [fourMarks]
      exact ⟨rfl, e0⟩
    · show (pinch a _, pinch a (J _)) = (∞, ((1 : ℂ) : OnePoint ℂ))
      simp [fourMarks, J, swapSides_coe, hc0, div_self, e1, ec]
  · obtain ⟨x, rfl⟩ := Quot.exists_rep p
    obtain ⟨y, rfl⟩ := Quot.exists_rep q
    refine congrArg D.toGlued ?_
    replace hp : F0 x ∉ C.nodeSet := hp
    replace e : F0 x = F0 y := e
    have hPe' := congrArg P e
    rw [hPF, hPF, Prod.mk.injEq] at hPe'
    rw [hnodeiff, not_and_or] at hp
    rcases hp with hp | hp
    · exact injOn_pinch ha hp (show pinch a y ≠ ∞ from hPe'.1 ▸ hp) hPe'.1
    · have := injOn_pinch ha hp (show pinch a (J y) ≠ ∞ from hPe'.2 ▸ hp) hPe'.2
      rw [← hJ x, ← hJ y, this]
  · let circ : C(Circle, D.Glued) :=
      ⟨fun θ => D.toGlued ((((a + 1 : ℝ) : ℂ) * θ : ℂ) : OnePoint ℂ),
        continuous_quot_mk.comp (continuous_coe.comp (by fun_prop))⟩
    refine ⟨circ, fun θ θ' e => ?_, Set.disjoint_right.2 fun q hq => hq.choose.elim0, ?_⟩
    · have := OnePoint.coe_injective (hDinj e)
      exact Subtype.ext (mul_left_cancel₀ (Complex.ofReal_ne_zero.2 (by positivity)) this)
    · ext q
      obtain ⟨x, rfl⟩ := Quot.exists_rep q
      rw [hCno, mem_singleton_iff] at hp
      subst hp
      constructor
      · intro hx
        have hx' : F0 x = _ := hx
        obtain ⟨h1', h2'⟩ := (hnodeiff x).1 (by rw [hCno, hx']; rfl)
        induction x using OnePoint.rec with
        | infty => exact absurd h2' (by
            rw [show J ∞ = ((0 : ℂ) : OnePoint ℂ) from rfl, pinch_eq_infty_iff ha]; simp; linarith)
        | coe z =>
          rw [pinch_eq_infty_iff ha] at h1'
          have hz : z ≠ 0 := fun e => by rw [e, norm_zero] at h1'; linarith
          rw [show J _ = _ from swapSides_coe hz, pinch_eq_infty_iff ha, norm_div, hcdef,
            Complex.norm_real, Real.norm_of_nonneg (by positivity),
            le_div_iff₀ (norm_pos_iff.2 hz)] at h2'
          have hzn : ‖z‖ = a + 1 := by nlinarith
          refine ⟨⟨z / ((a + 1 : ℝ) : ℂ), mem_sphere_zero_iff_norm.2 (by
            rw [norm_div, hzn, Complex.norm_real, Real.norm_of_nonneg (by positivity),
              div_self (by positivity)])⟩, ?_⟩
          show D.toGlued _ = D.toGlued _
          congr 2
          exact mul_div_cancel₀ _ (Complex.ofReal_ne_zero.2 (by positivity))
      · rintro ⟨θ, hθ⟩
        rw [mem_preimage, mem_singleton_iff, ← hθ]
        have hn : ‖((a + 1 : ℝ) : ℂ) * θ‖ = a + 1 := by
          rw [norm_mul, Circle.norm_coe, mul_one, Complex.norm_real,
            Real.norm_of_nonneg (by positivity)]
        have hz : ((a + 1 : ℝ) : ℂ) * θ ≠ 0 := fun e => by rw [e, norm_zero] at hn; linarith
        refine hPi ((hPF _).trans ?_)
        rw [hPnode, (pinch_eq_infty_iff ha _).2 hn.ge, show J _ = _ from swapSides_coe hz,
          (pinch_eq_infty_iff ha _).2]
        rw [norm_div, hn, hcdef, Complex.norm_real, Real.norm_of_nonneg (by positivity),
          le_div_iff₀ (by positivity)]
        nlinarith
  · exact (real_of_holomorphic
      (contMDiff_id.sumElim (contMDiff_swapSides hc0)) x).1.contMDiffWithinAt
  · rintro x (⟨_, ⟨z, hz, rfl⟩, rfl⟩ | ⟨_, ⟨z, hz, rfl⟩, rfl⟩)
    all_goals
      have hza : ‖z‖ ≤ a := (mem_ball_zero_iff.1 hz).le
      have e : pinch a (z : OnePoint ℂ) ≠ ∞ := by
        rw [pinch_of_le hza]
        exact OnePoint.coe_ne_infty z
    · refine hPi ((hPF _).trans ?_)
      show (pinch a (z : OnePoint ℂ), pinch a (J z)) = (((z : ℂ) : OnePoint ℂ), ∞)
      rw [(hside z).resolve_left e, pinch_of_le hza]
    · refine hPi ((hPF _).trans ?_)
      show (pinch a (J z), pinch a (J (J z))) = (∞, ((z : ℂ) : OnePoint ℂ))
      have := (hside (J z)).resolve_right (by rw [hJ]; exact e)
      rw [hJ, this, pinch_of_le hza]
  · intro x hx L hL
    have hh := contMDiff_id.sumElim (I := 𝓘(ℂ)) (contMDiff_swapSides hc0)
    obtain ⟨-, Lc, hLc, hLR⟩ := real_of_holomorphic hh x
    obtain rfl : L = Lc.restrictScalars ℝ := hL.trans hLR.mfderiv
    have hlin : ∀ u : ℂ, Lc u = u * Lc 1 := fun u => by simpa using Lc.map_smul u (1 : ℂ)
    have hne : Lc 1 ≠ 0 := by
      intro h0
      obtain ⟨k, hk, hkh⟩ : ∃ k : OnePoint ℂ → OnePoint ℂ ⊕ OnePoint ℂ,
          ContMDiff 𝓘(ℂ) 𝓘(ℂ) (⊤ : WithTop ℕ∞) k ∧ k ∘ Sum.elim id J =ᶠ[𝓝 x] id := by
        rcases x with x | x
        · exact ⟨_, ContMDiff.inl, (isOpen_range_inl.eventually_mem ⟨x, rfl⟩).mono
            fun y ⟨u, hu⟩ => by subst hu; rfl⟩
        · exact ⟨_, ContMDiff.inr.comp (contMDiff_swapSides hc0),
            (isOpen_range_inr.eventually_mem ⟨x, rfl⟩).mono
            fun y ⟨u, hu⟩ => by subst hu; exact congrArg Sum.inr (hJ u)⟩
      obtain ⟨-, Lk, hLk, -⟩ := real_of_holomorphic hk (Sum.elim id J x)
      have h1 := ((hLk.comp x hLc).congr_of_eventuallyEq hkh.symm).mfderiv.symm.trans mfderiv_id
      have h2 : Lk (Lc 1) = (1 : ℂ) := DFunLike.congr_fun h1 (1 : ℂ)
      rw [h0, map_zero] at h2
      exact zero_ne_one h2
    have hi : Injective Lc := fun u w e => by
      rw [hlin u, hlin w] at e
      exact mul_right_cancel₀ hne e
    refine ⟨⟨hi, (LinearMap.injective_iff_surjective (f := Lc.toLinearMap)).1 hi⟩, ?_⟩
    simp only [ContinuousLinearMap.coe_restrictScalars', hlin Complex.I]
    rw [← mul_assoc, Complex.I_mul_I, neg_one_mul, add_neg_cancel, norm_zero]
    positivity

/-- Smooth curves degenerate to the nodal curve: every open set that contains two spheres joined
at a node contains four points on one sphere. -/
theorem exists_fourPointSphere_mem_of_twoSpheres_mem {S : Set (StableNodalCurve.Moduli 0 4)}
    (hS : IsOpen S) (h : Moduli.mk twoSpheres ∈ S) :
    ∃ (c : ℂ) (h0 : c ≠ 0) (h1 : c ≠ 1), Moduli.mk (fourPointSphere c h0 h1) ∈ S := by
  obtain ⟨K, hK, hKd, ε, hε, hKS⟩ := hS twoSpheres h
  obtain ⟨c, h0, h1, hd⟩ := exists_isDeformationWithin_twoSpheres hK hKd hε.le
  exact ⟨c, h0, h1, hKS _ hd⟩

/-- A deformation may smooth a node. -/
theorem exists_isDeformationWithin_smoothing : ∃ (C D : StableNodalCurve 0 4) (K : Set C.carrier)
    (ε : ℝ), C.IsDeformationWithin K ε D ∧ 0 < C.nodes ∧ D.nodes = 0 := by
  obtain ⟨c, h0, h1, hd⟩ := exists_isDeformationWithin_twoSpheres isCompact_empty
    (empty_disjoint _) (zero_le_one' ℝ)
  exact ⟨twoSpheres, _, ∅, 1, hd, one_pos, rfl⟩

/-- Two spheres joined at a node lie in the closure of the smooth locus. -/
theorem mk_twoSpheres_mem_closure_smooth : Moduli.mk twoSpheres ∈ closure (smoothLocus 0 4) :=
  mem_closure_iff.2 fun S hS h => by
    obtain ⟨c, h0, h1, hc⟩ := exists_fourPointSphere_mem_of_twoSpheres_mem hS h
    exact ⟨_, hc, mk_pointedSphere_mem_smooth _ _ _⟩

/-- How deep a point of two spheres joined at a node lies in the first sphere: positive on this
sphere, and zero at the node and on the other sphere. -/
def depth : twoSpheres.Glued → ℝ :=
  Quot.lift (Sum.elim (fun u => u.elim 0 fun z => (1 + ‖z‖)⁻¹) fun _ => 0) (by
    rintro x y ⟨k, hk⟩
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj hk
    rfl)

theorem continuous_depth : Continuous depth := by
  refine continuous_quot_lift _ (continuous_sum_dom.2 ⟨(OnePoint.continuous_iff _).2 ⟨?_, ?_⟩,
    continuous_const⟩)
  · rw [coclosedCompact_eq_cocompact]
    exact (tendsto_atTop_add_const_left _ 1
      (tendsto_norm_cocompact_atTop (E := ℂ))).inv_tendsto_atTop
  · exact (continuous_const.add continuous_norm).inv₀ fun z =>
      (add_pos_of_pos_of_nonneg one_pos (norm_nonneg z)).ne'

/-- A smooth curve is not close to a nodal one: on a large compact set of smooth points of two
spheres joined at a node, four fixed points on one sphere have no deformation of dilatation at most
one half onto them. -/
theorem exists_not_isDeformationWithin_twoSpheres :
    ∃ K : Set twoSpheres.carrier, IsCompact K ∧ Disjoint K twoSpheres.branchSet ∧
      ¬ twoSpheres.IsDeformationWithin K (1 / 2)
        (fourPointSphere (-1) (by norm_num) (by norm_num)) := by
  refine ⟨(fun z : ℂ => Sum.inl (z : OnePoint ℂ)) '' Metric.closedBall 0 farPoint,
    (isCompact_closedBall _ _).image (continuous_inl.comp OnePoint.continuous_coe), ?_, ?_⟩
  · rw [disjoint_left]
    rintro _ ⟨z, -, rfl⟩ h
    simp [branchSet] at h
  rintro ⟨f, -, hmark, -, hinj, -, U, h, hU, hKU, hh, hfh, hL⟩
  let C := twoSpheres
  let D := fourPointSphere (-1) (by norm_num) (by norm_num)
  have hinjD : Injective D.toGlued := fun u v e =>
    congrArg (Quot.lift (fun u : OnePoint ℂ => u) fun _ _ hk => hk.choose.elim0) e
  have hpos : ∀ z : ℂ, 0 < (1 + ‖z‖)⁻¹ := fun z =>
    inv_pos.2 (add_pos_of_pos_of_nonneg one_pos (norm_nonneg z))
  have hno : ∀ z : ℂ, C.toGlued (Sum.inl (z : OnePoint ℂ)) ∉ C.nodeSet := by
    rintro z ⟨k, hk⟩
    exact (hpos z).ne (congrArg depth hk)
  have hne : ∀ z : ℂ, Sum.inl (z : OnePoint ℂ) ∈ U → h (Sum.inl (z : OnePoint ℂ)) ≠ ∞ := by
    intro z hz e
    have h1 := hfh _ hz
    rw [e] at h1
    exact (hpos z).ne (congrArg depth ((hmark 2).symm.trans h1))
  -- the radius along the path of the preimages
  let q : OnePoint ℂ → ℝ := fun x => depth (f (D.toGlued x))
  have hq : Continuous q := continuous_depth.comp (f.continuous.comp continuous_quot_mk)
  have hcross : ∀ r ∈ Ioo 1 farPoint, ∀ t : ℝ, q (t : ℂ) = (1 + r)⁻¹ →
      ∃ z : ℂ, ‖z‖ = r ∧ chartZero (h (Sum.inl (z : OnePoint ℂ))) = t := by
    intro r hr t ht
    have hr0 : 0 < (1 + r)⁻¹ := inv_pos.2 (by linarith [hr.1])
    obtain ⟨(u | u), hu⟩ := Quot.exists_rep (f (D.toGlued ((t : ℂ) : OnePoint ℂ)))
    · induction u using OnePoint.rec with
      | infty => exact absurd (ht.symm.trans (congrArg depth hu).symm) hr0.ne'
      | coe z =>
        have hz : ‖z‖ = r :=
          add_left_cancel (inv_injective (((congrArg depth hu).trans ht : (1 + ‖z‖)⁻¹ = _)))
        have h1 := hfh (Sum.inl z) (hKU ⟨z, by simpa [hz] using hr.2.le, rfl⟩)
        refine ⟨z, hz, ?_⟩
        rw [show h (Sum.inl (z : OnePoint ℂ)) = ((t : ℂ) : OnePoint ℂ) from
          hinjD (hinj (by rw [mem_preimage, h1]; exact hno z)
            (by rw [mem_preimage, ← hu]; exact hno z) (h1.trans hu)), chartZero_coe]
    · exact absurd (ht.symm.trans (congrArg depth hu).symm) hr0.ne'
  have hqr : Continuous fun t : ℝ => q (t : ℂ) :=
    hq.comp (OnePoint.continuous_coe.comp Complex.continuous_ofReal)
  have hq0 : q ((0 : ℝ) : ℂ) = 1 := by
    have h1 : q ((0 : ℝ) : ℂ) = (1 + ‖(0 : ℂ)‖)⁻¹ := by
      rw [Complex.ofReal_zero]
      exact congrArg depth (hmark 0)
    rw [h1, norm_zero, add_zero, inv_one]
  have hq1 : q ((1 : ℝ) : ℂ) = (1 + 1)⁻¹ := by
    have h1 : q ((1 : ℝ) : ℂ) = (1 + ‖(1 : ℂ)‖)⁻¹ := by
      rw [Complex.ofReal_one]
      exact congrArg depth (hmark 1)
    rw [h1, norm_one]
  have hqm : q ((-1 : ℝ) : ℂ) = 0 := by
    rw [Complex.ofReal_neg, Complex.ofReal_one]
    exact congrArg depth (hmark 3)
  have hqi : q ∞ = 0 := congrArg depth (hmark 2)
  have hemb : Injective fun z : ℂ => C.toGlued (Sum.inl (z : OnePoint ℂ)) := fun z w e =>
    OnePoint.coe_injective (congrArg (Quot.lift (Sum.elim id fun _ => ∞) (by
      rintro x y ⟨k, hk⟩
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj hk
      rfl)) e)
  have hs : ∀ z : ℂ, Sum.inl (z : OnePoint ℂ) ∈ U →
      ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) 1 (h ∘ Sum.inl) (z : OnePoint ℂ) := fun z hz =>
    (hh.contMDiffAt (hU.mem_nhds hz)).comp _ ContMDiff.inl.contMDiffAt
  have := log_le_energy (e := fun z : ℂ => chartZero (h (Sum.inl (z : OnePoint ℂ))))
    (U := {z : ℂ | Sum.inl (z : OnePoint ℂ) ∈ U}) one_lt_farPoint.le
    (hU.preimage (continuous_inl.comp OnePoint.continuous_coe))
    (fun z hz => hKU ⟨z, by simpa using hz.2, rfl⟩)
    (fun z hz => (hasFDerivAt_chartZero (hs z hz) (hne z hz)).1.contDiffWithinAt)
    (fun z hz w hw e => ?_) (fun z hz => ?_) (fun r hr => ?_) fun r hr => ?_
  · rw [farPoint, Real.log_exp] at this
    linarith
  · obtain ⟨a, ha⟩ := OnePoint.ne_infty_iff_exists.1 (hne z hz)
    obtain ⟨b, hb⟩ := OnePoint.ne_infty_iff_exists.1 (hne w hw)
    have hab : a = b := by simpa [← ha, ← hb] using e
    exact hemb ((hfh _ hz).symm.trans ((congrArg (fun x => f (D.toGlued x))
      (ha.symm.trans ((congrArg _ hab).trans hb))).trans (hfh _ hw)))
  · have hzK : (Sum.inl (z : OnePoint ℂ) : OnePoint ℂ ⊕ OnePoint ℂ) ∈
        (fun z : ℂ => Sum.inl (z : OnePoint ℂ)) '' Metric.closedBall 0 farPoint :=
      ⟨z, by simpa using hz.2, rfl⟩
    obtain ⟨L, hL'⟩ : ∃ L : ℂ →L[ℝ] ℂ,
      L = mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) h (Sum.inl (z : OnePoint ℂ)) := ⟨_, rfl⟩
    have h1 := ((hh.contMDiffAt (hU.mem_nhds (hKU hzK))).mdifferentiableAt
      one_ne_zero).hasMFDerivAt.comp (z : OnePoint ℂ) hasMFDerivAt_inl
    have h2 : HasFDerivAt (fun z : ℂ => chartZero (h (Sum.inl (z : OnePoint ℂ)))) L z :=
      (hasFDerivAt_chartZero (hs z (hKU hzK)) (hne z (hKU hzK))).2 L (hL'.trans h1.mfderiv.symm)
    rw [h2.fderiv]
    exact (hL _ hzK L hL').2
  · obtain ⟨t, ht, h⟩ := intermediate_value_Icc (show (-1 : ℝ) ≤ 0 by norm_num) hqr.continuousOn
      (show (1 + r)⁻¹ ∈ _ by
        rw [hq0, hqm]
        exact ⟨(inv_pos.2 (by linarith [hr.1])).le, inv_le_one_of_one_le₀ (by linarith [hr.1])⟩)
    exact ⟨t, ht, hcross r hr t h⟩
  · have hlim : Tendsto (fun t : ℝ => q (t : ℂ)) atTop (𝓝 0) := by
      rw [← hqi]
      refine (hq.tendsto _).comp (OnePoint.tendsto_coe_infty.comp ?_)
      rw [coclosedCompact_eq_cocompact, ← Metric.cobounded_eq_cocompact]
      exact RCLike.tendsto_ofReal_atTop_cobounded ℂ
    obtain ⟨T, hT, hT1⟩ := ((hlim.eventually_lt_const
      (inv_pos.2 (by linarith [hr.1] : 0 < 1 + r))).and (eventually_ge_atTop 1)).exists
    obtain ⟨t, ht, h⟩ := intermediate_value_Icc' hT1 hqr.continuousOn
      (show (1 + r)⁻¹ ∈ _ by
        rw [hq1]
        exact ⟨hT.le, inv_anti₀ (by norm_num) (by linarith [hr.1])⟩)
    exact ⟨t, ht.1, hcross r hr t h⟩

/-! ### The compact Hausdorff space -/

/-- The curves with a node do not form an open set: smooth curves are close to them. -/
theorem not_isOpen_compactificationDivisor :
    ¬ IsOpen[Moduli.topologicalSpace] (compactificationDivisor 0 4) := fun h => by
  obtain ⟨p, ⟨C, hC, h0⟩, hp⟩ :=
    mem_closure_iff.1 mk_twoSpheres_mem_closure_smooth _ h ⟨twoSpheres, rfl, one_pos⟩
  exact h0.ne' (hp C hC)

/-- Some smooth curve is no isolated point: its complex structure can be deformed. -/
theorem exists_not_isOpen_singleton :
    ∃ p ∉ compactificationDivisor 0 4, ¬ IsOpen[Moduli.topologicalSpace] {p} :=
  ⟨_, fun ⟨C, hC, h0⟩ => h0.ne' (mk_pointedSphere_mem_smooth _ _ _ C hC),
    not_isOpen_singleton_fourPointSphere 2 two_ne_zero (OfNat.ofNat_ne_one 2)⟩

/-- The space of stable curves is compact and Hausdorff. -/
theorem compactSpace_and_t2Space :
    CompactSpace (StableNodalCurve.Moduli g n) ∧ T2Space (StableNodalCurve.Moduli g n) :=
  ⟨StableMappingClass.Moduli.compactSpace_moduli g n, StableMappingClass.Moduli.t2Space g n⟩

/-- It is a compactification of the space of smooth curves: these are dense. -/
theorem dense_smoothLocus : Dense (smoothLocus g n) := by
  refine (StableMappingClass.Moduli.dense_smooth
    StableMappingClass.Moduli.exists_modelFamily).mono ?_
  rintro _ ⟨C, hC, rfl⟩ D hD
  exact (StableNodalCurve.Moduli.nodes_eq_of_mk_eq hD).trans hC

/-- Curves converge to a curve `C` when, for each compact set of smooth points of `C` and each
`ε > 0`, they have in the end a deformation onto `C` within these. -/
theorem tendsto_mk_iff {D : ℕ → StableNodalCurve g n} {C : StableNodalCurve g n} :
    Tendsto (fun k => Moduli.mk (D k)) atTop (𝓝 (Moduli.mk C)) ↔
      ∀ (K : Set C.carrier) (ε : ℝ), IsCompact K → Disjoint K C.branchSet → 0 < ε →
        ∀ᶠ k in atTop, C.IsDeformationWithin K ε (D k) :=
  StableMappingClass.Moduli.tendsto_mk_iff

/-- The space of three-pointed spheres is a point. -/
theorem natCard_moduli_zero_three : Nat.card (StableNodalCurve.Moduli 0 3) = 1 := by
  refine Nat.card_eq_one_iff_unique.2 ⟨StableMappingClass.Moduli.subsingleton_moduli_zero_three,
    ⟨Moduli.mk (pointedSphere ![((0 : ℂ) : OnePoint ℂ), ((1 : ℂ) : OnePoint ℂ), ∞] ?_ le_rfl)⟩⟩
  intro i j h
  fin_cases i <;> fin_cases j <;> simp_all

end StableNodalCurve.TopologySanity

end

section

/-! ### Curves with a node -/

namespace RefinedNotions.StableCurveTopology

open StableNodalCurve StableNodalCurve.TopologySanity

/-- The curves with a node do not form an open set: smooth curves tend to two spheres joined at a
node. -/
theorem not_isOpen_compactificationDivisor :
    ¬ IsOpen (compactificationDivisor 0 4) := fun h => by
  obtain ⟨c, h0, h1, C, hC, hn⟩ :=
    exists_fourPointSphere_mem_of_twoSpheres_mem h ⟨twoSpheres, rfl, one_pos⟩
  exact hn.ne' (Moduli.nodes_eq_of_mk_eq hC)

/-- Some smooth curve is no open point: its complex structure can be varied a little. -/
theorem exists_not_isOpen_singleton :
    ∃ p ∉ compactificationDivisor 0 4, ¬ IsOpen {p} := by
  obtain ⟨a, h0, h1⟩ := exists_fourPointSphere
  exact ⟨_, fun ⟨C, hC, hn⟩ => hn.ne' (Moduli.nodes_eq_of_mk_eq hC),
    not_isOpen_singleton_fourPointSphere a h0 h1⟩

end RefinedNotions.StableCurveTopology

end
