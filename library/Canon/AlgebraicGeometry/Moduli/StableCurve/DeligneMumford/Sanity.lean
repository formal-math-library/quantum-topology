/-
Tests for the predicate singling out the Deligne–Mumford spaces.
-/
import Canon.AlgebraicGeometry.Moduli.StableCurve.DeligneMumford
import Canon.AlgebraicGeometry.Moduli.IntersectionData.Sanity
import Canon.AlgebraicGeometry.Moduli.StableCurve.Gluing.Sanity
import Canon.AlgebraicGeometry.Moduli.StableGraph.Sanity
import Canon.Lemmas.AlgebraicGeometry.Moduli.DeligneMumfordLaws
import Canon.Lemmas.FurtherTheory.LocalFamily.Transition
import Canon.Lemmas.FurtherTheory.LocalFamily.Torus
import Canon.Lemmas.GromovWitten.EllipticPsi.PsiNumber
import Canon.Lemmas.StableMappingClass.Moduli.Assembly.Existence
import Canon.Lemmas.StableMappingClass.Moduli.Assembly.ThreePoints
import Mathlib.LinearAlgebra.Matrix.SchurComplement

/-!
# Tests for the Deligne–Mumford predicate

* the three-pointed sphere has one automorphism (`automorphismCount_threePointSphere`);
* four points on the sphere, one of them moving, form a holomorphic family over the disc, and so
  do four fixed points (`isBallFamily_fourPointFamily`); the former is a local universal family
  (`isLocalFamily_movingFamily`), the latter is none (`not_isLocalFamily_const`), and the
  three-pointed sphere is one over a point (`isLocalFamily_threePointSphere`);
* local universal families restrict to smaller balls, their classifying maps are continuous,
  families factor through them by holomorphic maps, changes of parameters between them keep the
  orientation and the number of automorphisms is constant along them
  (`continuous_classifyingMap`, `differentiableOn_of_classifies`, `det_fderiv_pos`,
  `automorphismCount_eq`); so the conjugate moving point gives no family
  (`not_isBallFamily_conjugateFamily`), nor does a jumping one (`not_isBallFamily_jumpingFamily`),
  a point is no local universal family of the curve `M̄_{0,4}`, tori near a generic one form one
  with two automorphisms, and the square torus is the centre of none
  (`not_isLocalFamily_squareTorus`);
* although the families have smooth fibres, they centre in every open set, arbitrarily near the
  nodal curves too, and two functionals which count all of them agree
  (`exists_isLocalFamily_near_twoSpheres`, `integral_unique_of_countsPoint`);
* positive simplices around the origin exist in every dimension, and exchanging two vertices makes
  them negative (`isPositiveSimplexAtZero_frame`, `not_isPositiveSimplexAtZero_swap`); affine
  simplices take their vertices as values (`exists_isAffineSimplex`);
* on a point, the integral counting it with weight `1/a` is the value divided by `a`, integration
  over a product of points is the value, and minus the normal class is minus the ratio of the two
  integrals (`countsPoint_point_iff`, `integratesCrossProducts_point_iff`,
  `isMinusNormalClass_point_iff`);
* in Deligne–Mumford data the integral over an empty product is `1`, products of `1` integrate
  multiplicatively, `1` has integral zero in positive dimension, `ψ` has integral zero over
  `M̄_{0,3}` and integral `1` over `M̄_{0,4}`, and `1` has integral `1` over `M̄_{0,3}`
  (`productIntegral_empty`, `productIntegral_one`, `integral_one_eq_zero`,
  `integral_psiClass_threePoints`, `integral_psiClass_fourPoints`, `integral_one_threePoints`);
* in genus one a generic torus counts one half, and `ψ` has integral `1/24` over `M̄_{1,1}`
  (`countsPoint_torus`, `integral_psiClass_torus`);
* gluing along a loop is non-separating gluing, the section at each point is a section of the
  forgetful map, and forgetting the last of five points of a sphere keeps the other four
  (`glueGraph_loop`, `forget_section`, `forget_fivePointSphere`);
* such data exist (`exists_isDeligneMumford`);
* in Deligne–Mumford data the unstable spaces are empty and the stable ones tested here are not,
  so one-point spaces are not such data (`not_isDeligneMumford_pointData`).
-/

noncomputable section

namespace StableNodalCurve.DeligneMumfordSanity

open Set Function Topology Filter OnePoint Canon.Models.RiemannSphereOnePoint
  StableNodalCurve.TopologySanity StableNodalCurve.GluingSanity TopologicalSpace
open scoped Manifold ContDiff

/-- **The three-pointed sphere has only the trivial automorphism.** -/
theorem automorphismCount_threePointSphere : threePointSphere.automorphismCount = 1 := by
  refine Nat.card_eq_one_iff_unique.2 ⟨⟨fun e f => ?_⟩, ⟨⟨biholomorphRefl _, fun _ => rfl⟩⟩⟩
  have key : ∀ e : {e : RiemannSurface.Biholomorph (OnePoint ℂ) (OnePoint ℂ) //
      ∀ i, e.toEquiv (threeMarks i) = threeMarks i}, ∀ x, e.1.toEquiv x = x :=
    fun e => apply_eq_self_of_fixes e.1 (e.2 0) (e.2 1) (e.2 2)
  obtain ⟨⟨e, he₁, he₂⟩, he⟩ := e
  obtain ⟨⟨f, hf₁, hf₂⟩, hf⟩ := f
  obtain rfl : e = f := Equiv.ext fun x => (key ⟨⟨e, he₁, he₂⟩, he⟩ x).trans
    (key ⟨⟨f, hf₁, hf₂⟩, hf⟩ x).symm
  rfl

/-! ### A change of model space -/

section Rechart

variable {E E' : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedAddCommGroup E']
  [NormedSpace ℂ E']

/-- A manifold modelled on `E`, seen as modelled on the isomorphic space `E'`. -/
def Rechart (_L : E ≃L[ℂ] E') (M : Type) : Type := M

variable (L : E ≃L[ℂ] E') (M : Type) [TopologicalSpace M]

instance : TopologicalSpace (Rechart L M) := ‹TopologicalSpace M›

instance [T2Space M] : T2Space (Rechart L M) := ‹T2Space M›

variable [ChartedSpace E M]

instance : ChartedSpace E' (Rechart L M) :=
  letI : ChartedSpace E' E :=
    L.toHomeomorph.toOpenPartialHomeomorph.singletonChartedSpace (by simp)
  ChartedSpace.comp E' E M

instance [IsManifold 𝓘(ℂ, E) ω M] : IsManifold 𝓘(ℂ, E') ω (Rechart L M) := by
  apply isManifold_of_contDiffOn
  rintro _ _ ⟨f, hf, g, hg, rfl⟩ ⟨f', hf', g', hg', rfl⟩
  obtain rfl : g = L.toHomeomorph.toOpenPartialHomeomorph := hg
  obtain rfl : g' = L.toHomeomorph.toOpenPartialHomeomorph := hg'
  have hT : f.symm ≫ₕ f' ∈ contDiffGroupoid ω 𝓘(ℂ, E) := HasGroupoid.compatible hf hf'
  have hT' := (mem_groupoid_of_pregroupoid.1 hT).1
  simp only [contDiffPregroupoid, modelWithCornersSelf_coe, modelWithCornersSelf_coe_symm,
    range_id, inter_univ, preimage_id_eq, id_eq, comp_id, id_comp] at hT'
  simp only [modelWithCornersSelf_coe, modelWithCornersSelf_coe_symm, range_id, inter_univ,
    preimage_id_eq, id_eq, comp_id, id_comp]
  refine ((L.contDiff.comp_contDiffOn (hT'.comp L.symm.contDiff.contDiffOn
    (mapsTo_preimage _ _))).mono ?_).congr fun y _ => rfl
  intro y hy
  obtain ⟨⟨-, h₁⟩, h₂, -⟩ := hy
  exact ⟨h₁, h₂⟩

/-- The identity, from the old to the new model. -/
def toRechart (x : M) : Rechart L M := x

/-- The identity, from the new to the old model. -/
def ofRechart (x : Rechart L M) : M := x

/-- The change of model has the linear equivalence as derivative. -/
theorem hasMFDerivAt_toRechart (x : M) :
    HasMFDerivAt 𝓘(ℂ, E) 𝓘(ℂ, E') (toRechart L M) x (L : E →L[ℂ] E') := by
  refine ⟨continuous_id.continuousAt, ?_⟩
  simp only [writtenInExtChartAt, extChartAt, OpenPartialHomeomorph.extend,
    modelWithCornersSelf_partialEquiv, PartialEquiv.trans_refl, modelWithCornersSelf_coe, range_id]
  refine (L.hasFDerivAt.congr_of_eventuallyEq ?_).hasFDerivWithinAt
  filter_upwards [(chartAt E x).open_target.mem_nhds ((chartAt E x).map_source (mem_chart_source E x))]
    with z hz
  show L ((chartAt E x) ((chartAt E x).symm z)) = L z
  rw [(chartAt E x).right_inv hz]

/-- The way back has the inverse equivalence as derivative. -/
theorem hasMFDerivAt_ofRechart (x : Rechart L M) :
    HasMFDerivAt 𝓘(ℂ, E') 𝓘(ℂ, E) (ofRechart L M) x (L.symm : E' →L[ℂ] E) := by
  refine ⟨continuous_id.continuousAt, ?_⟩
  simp only [writtenInExtChartAt, extChartAt, OpenPartialHomeomorph.extend,
    modelWithCornersSelf_partialEquiv, PartialEquiv.trans_refl, modelWithCornersSelf_coe, range_id]
  refine (L.symm.hasFDerivAt.congr_of_eventuallyEq ?_).hasFDerivWithinAt
  have hy : L.symm (L (chartAt E (ofRechart L M x) (ofRechart L M x))) ∈
      (chartAt E (ofRechart L M x)).target := by
    rw [L.symm_apply_apply]; exact (chartAt E _).map_source (mem_chart_source E _)
  filter_upwards [((chartAt E (ofRechart L M x)).open_target.preimage L.symm.continuous).mem_nhds hy]
    with z hz
  show (chartAt E (ofRechart L M x)) ((chartAt E (ofRechart L M x)).symm (L.symm z)) = L.symm z
  exact (chartAt E _).right_inv hz

end Rechart

/-- An open subset of a normed space maps to the space with the identity as derivative. -/
theorem hasMFDerivAt_val {F : Type} [NormedAddCommGroup F] [NormedSpace ℂ F] (U : Opens F)
    (x : U) : HasMFDerivAt 𝓘(ℂ, F) 𝓘(ℂ, F) (Subtype.val : U → F) x (ContinuousLinearMap.id ℂ F) := by
  refine ⟨continuous_subtype_val.continuousAt, ?_⟩
  simp only [writtenInExtChartAt, extChartAt, OpenPartialHomeomorph.extend,
    modelWithCornersSelf_partialEquiv, PartialEquiv.trans_refl, modelWithCornersSelf_coe, range_id]
  exact ((hasFDerivAt_id (x.val : F)).congr_of_eventuallyEq
    (Opens.chartAt_subtype_val_symm_eventuallyEq U (x := x)).symm).hasFDerivWithinAt

/-- A finite point of the sphere depends holomorphically on its coordinate. -/
theorem mdifferentiable_coe :
    MDifferentiable 𝓘(ℂ) 𝓘(ℂ) ((↑) : ℂ → OnePoint ℂ) := fun z => by
  rw [mdifferentiableAt_iff]
  refine ⟨continuous_coe.continuousAt, ?_⟩
  have hc : chartAt ℂ ((z : OnePoint ℂ)) = chartZero := rfl
  simp only [writtenInExtChartAt, extChartAt, OpenPartialHomeomorph.extend,
    modelWithCornersSelf_partialEquiv, PartialEquiv.trans_refl, modelWithCornersSelf_coe, range_id,
    hc]
  exact differentiableWithinAt_id.congr (fun w _ => chartZero_coe w) (chartZero_coe _)

/-! ### A family of four-pointed spheres over the disc -/

/-- The open unit ball of `ℂ¹`. -/
def disc : Opens (Fin 1 → ℂ) := ⟨Metric.ball 0 1, Metric.isOpen_ball⟩

instance : ChartedSpace ((Fin 1 → ℂ) × ℂ) (disc × OnePoint ℂ) :=
  inferInstanceAs (ChartedSpace (ModelProd (Fin 1 → ℂ) ℂ) (disc × OnePoint ℂ))

instance : IsManifold 𝓘(ℂ, (Fin 1 → ℂ) × ℂ) ω (disc × OnePoint ℂ) := by
  rw [modelWithCornersSelf_prod]
  exact IsManifold.prod disc (OnePoint ℂ)

/-- The model of a threefold of dimension two. -/
def planeEquiv : ((Fin 1 → ℂ) × ℂ) ≃L[ℂ] (Fin (1 + 1) → ℂ) :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun p => ![p.1 0, p.2]
      invFun := fun v => (fun _ => v 0, v 1)
      left_inv := fun p => Prod.ext (funext fun i => by simp [Subsingleton.elim i 0]) rfl
      right_inv := fun v => funext fun i => by fin_cases i <;> rfl
      map_add' := fun p q => funext fun i => by fin_cases i <;> rfl
      map_smul' := fun c p => funext fun i => by fin_cases i <;> rfl }

/-- The total space: the disc times the sphere. -/
abbrev totalSpace : Type := Rechart planeEquiv (disc × OnePoint ℂ)

variable {c : (Fin 1 → ℂ) → ℂ} (hc : ∀ b ∈ Metric.ball (0 : Fin 1 → ℂ) 1, c b ≠ 0 ∧ c b ≠ 1)

/-- Four points on the sphere, the fourth at `c b`. -/
abbrev fourPointFamily (b : Metric.ball (0 : Fin 1 → ℂ) 1) : StableNodalCurve 0 4 :=
  fourPointSphere (c b) (hc b b.2).1 (hc b b.2).2

/-- **Four points on the sphere, one of them moving holomorphically, form a family.** -/
theorem isBallFamily_fourPointFamily (hd : Differentiable ℂ c) :
    IsBallFamily 1 (fourPointFamily hc) := by
  classical
  have hpt : ∀ p : totalSpace, MDifferentiableAt 𝓘(ℂ, Fin (1 + 1) → ℂ) 𝓘(ℂ, Fin 1 → ℂ)
      (fun p => ((ofRechart planeEquiv _ p).1 : Fin 1 → ℂ)) p ∧
      Surjective (mfderiv 𝓘(ℂ, Fin (1 + 1) → ℂ) 𝓘(ℂ, Fin 1 → ℂ)
        (fun p => ((ofRechart planeEquiv _ p).1 : Fin 1 → ℂ)) p) := fun p => by
    have h1 : HasMFDerivAt 𝓘(ℂ, (Fin 1 → ℂ) × ℂ) 𝓘(ℂ, Fin 1 → ℂ)
        (Prod.fst : disc × OnePoint ℂ → disc) (ofRechart planeEquiv _ p)
        (ContinuousLinearMap.fst ℂ (Fin 1 → ℂ) ℂ) := by
      rw [modelWithCornersSelf_prod]
      exact hasMFDerivAt_fst _
    have h := ((hasMFDerivAt_val disc _).comp _ h1).comp p
      (hasMFDerivAt_ofRechart planeEquiv _ p)
    refine ⟨h.mdifferentiableAt, ?_⟩
    rw [show mfderiv 𝓘(ℂ, Fin (1 + 1) → ℂ) 𝓘(ℂ, Fin 1 → ℂ)
      (fun p => ((ofRechart planeEquiv _ p).1 : Fin 1 → ℂ)) p = _ from h.mfderiv]
    exact fun v => ⟨planeEquiv (v, 0), congrArg Prod.fst (planeEquiv.symm_apply_apply (v, 0))⟩
  refine ⟨fun _ => rfl, totalSpace, inferInstance, inferInstance, inferInstance, inferInstance,
    fun p => (ofRechart planeEquiv _ p).1,
    fun j b => if h : b ∈ Metric.ball (0 : Fin 1 → ℂ) 1 then
      toRechart planeEquiv _ (⟨b, h⟩, fourMarks (c b) j)
      else toRechart planeEquiv _ (⟨0, Metric.mem_ball_self one_pos⟩, ∞),
    fun b x => toRechart planeEquiv _ ((⟨b.1, b.2⟩ : disc), x), ?_, fun p => (hpt p).1,
    fun p => (hpt p).2, fun K hK hKb => ?_, fun j => ⟨fun b hb => ?_, fun b hb => ?_⟩,
    fun b => ⟨fun x => ?_, ?_, fun x => ?_, ?_, fun j => ?_⟩⟩
  · rintro _ ⟨p, rfl⟩; exact (ofRechart planeEquiv _ p).1.2
  · have h1 : IsCompact (Subtype.val ⁻¹' K : Set disc) :=
      Subtype.isCompact_iff.2 (by
        rwa [image_preimage_eq_of_subset (by rw [Subtype.range_coe]; exact hKb)])
    have h2 := h1.prod (isCompact_univ : IsCompact (univ : Set (OnePoint ℂ)))
    simp only [prod_univ] at h2
    exact h2
  · have hg : MDifferentiableAt 𝓘(ℂ, Fin 1 → ℂ) 𝓘(ℂ, Fin 1 → ℂ)
        (fun y => if h : y ∈ Metric.ball (0 : Fin 1 → ℂ) 1 then (⟨y, h⟩ : disc)
          else ⟨b, hb⟩) b := by
      have hev : ∀ᶠ y in 𝓝 b, y ∈ Metric.ball (0 : Fin 1 → ℂ) 1 :=
        Metric.isOpen_ball.mem_nhds hb
      rw [mdifferentiableAt_iff]
      refine ⟨?_, ?_⟩
      · rw [IsInducing.subtypeVal.continuousAt_iff]
        exact continuousAt_id.congr (hev.mono fun y hy => by simp only [comp_apply, dif_pos hy, id])
      · simp only [writtenInExtChartAt, extChartAt, OpenPartialHomeomorph.extend,
          modelWithCornersSelf_partialEquiv, PartialEquiv.trans_refl, modelWithCornersSelf_coe,
          range_id]
        refine (differentiableAt_id.congr_of_eventuallyEq ?_).differentiableWithinAt
        refine hev.mono fun y hy => ?_
        show (((dite (y ∈ Metric.ball (0 : Fin 1 → ℂ) 1) (fun h => (⟨y, h⟩ : disc))
          fun _ => ⟨b, hb⟩) : disc) : Fin 1 → ℂ) = y
        rw [dif_pos hy]
    have hm : MDifferentiableAt 𝓘(ℂ, Fin 1 → ℂ) 𝓘(ℂ)
        (fun y => fourMarks (c y) j) b := by
      fin_cases j
      · exact mdifferentiableAt_const
      · exact mdifferentiableAt_const
      · exact mdifferentiableAt_const
      · exact (mdifferentiable_coe (c b)).comp b (hd b).mdifferentiableAt
    have hpair : MDifferentiableAt 𝓘(ℂ, Fin 1 → ℂ) 𝓘(ℂ, (Fin 1 → ℂ) × ℂ)
        (fun y => ((if h : y ∈ Metric.ball (0 : Fin 1 → ℂ) 1 then (⟨y, h⟩ : disc)
          else ⟨b, hb⟩), fourMarks (c y) j)) b := by
      rw [modelWithCornersSelf_prod]
      exact hg.prodMk hm
    refine ((((hasMFDerivAt_toRechart planeEquiv _ _).mdifferentiableAt.comp b
      hpair)).congr_of_eventuallyEq ?_).mdifferentiableWithinAt
    filter_upwards [Metric.isOpen_ball.mem_nhds hb] with y hy
    simp only [comp_apply, dif_pos hy]
  · simp [hb, ofRechart, toRechart]
  · have h : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ, (Fin 1 → ℂ) × ℂ)
        (fun x : OnePoint ℂ => ((⟨b.1, b.2⟩ : disc), x)) x := by
      rw [modelWithCornersSelf_prod]
      exact mdifferentiableAt_const.prodMk mdifferentiableAt_id
    exact (hasMFDerivAt_toRechart planeEquiv _ _).mdifferentiableAt.comp x h
  · intro x y hxy
    exact congrArg Prod.snd hxy
  · have h : HasMFDerivAt 𝓘(ℂ) 𝓘(ℂ, (Fin 1 → ℂ) × ℂ)
        (fun x : OnePoint ℂ => ((⟨b.1, b.2⟩ : disc), x)) x
        ((0 : ℂ →L[ℂ] Fin 1 → ℂ).prod (ContinuousLinearMap.id ℂ ℂ)) := by
      rw [modelWithCornersSelf_prod]
      exact (hasMFDerivAt_const _ _).prodMk (hasMFDerivAt_id _)
    intro u v huv
    have e := ((hasMFDerivAt_toRechart planeEquiv _ _).comp x h).mfderiv
    exact congrArg Prod.snd (planeEquiv.injective
      ((DFunLike.congr_fun e u).symm.trans (huv.trans (DFunLike.congr_fun e v))))
  · ext p
    refine ⟨?_, fun hp => ⟨(ofRechart planeEquiv _ p).2, ?_⟩⟩
    · rintro ⟨x, rfl⟩; rfl
    · exact Prod.ext (Subtype.ext (Eq.symm hp)) rfl
  · simp [show (b : Fin 1 → ℂ) ∈ Metric.ball (0 : Fin 1 → ℂ) 1 from b.2]

/-- The fourth point `-1 + b/2`: it stays away from `0` and `1`. -/
theorem movingPoint_ne (b : Fin 1 → ℂ) (hb : b ∈ Metric.ball (0 : Fin 1 → ℂ) 1) :
    -1 + b 0 / 2 ≠ 0 ∧ -1 + b 0 / 2 ≠ 1 := by
  have h : ‖b 0‖ < 1 := (norm_le_pi_norm b 0).trans_lt (mem_ball_zero_iff.1 hb)
  constructor <;> intro e
  · rw [show b 0 = 2 by linear_combination 2 * e] at h; norm_num at h
  · rw [show b 0 = 4 by linear_combination 2 * e] at h; norm_num at h

/-- A moving family exists, and its curves are pairwise different. -/
theorem injective_movingFamily :
    Injective fun b => Moduli.mk (fourPointFamily movingPoint_ne b) := fun a b hab => by
  by_contra h
  refine mk_fourPointSphere_ne (movingPoint_ne a a.2).1 (movingPoint_ne a a.2).2
    (movingPoint_ne b b.2).1 (movingPoint_ne b b.2).2
    (fun e => h (Subtype.ext (funext fun i => ?_))) hab
  rw [Subsingleton.elim i 0]
  linear_combination 2 * e

/-- The moving family is a holomorphic family. -/
theorem isBallFamily_movingFamily : IsBallFamily 1 (fourPointFamily movingPoint_ne) :=
  isBallFamily_fourPointFamily _ (by fun_prop)

/-- Four fixed points give a holomorphic family whose classifying map is constant: it is no local
universal family. -/
theorem not_isLocalFamily_const :
    IsBallFamily 1 (fourPointFamily (c := fun _ => -1) fun _ _ => ⟨by norm_num, by norm_num⟩) ∧
      ¬ IsLocalFamily 1 (fun b => Moduli.mk
        (fourPointFamily (c := fun _ => -1) (fun _ _ => ⟨by norm_num, by norm_num⟩) b))
        (fourPointFamily (c := fun _ => -1) fun _ _ => ⟨by norm_num, by norm_num⟩) := by
  refine ⟨isBallFamily_fourPointFamily _ (differentiable_const _), fun h => ?_⟩
  have hh : (fun _ => (2 : ℂ)⁻¹ : Fin 1 → ℂ) ∈ Metric.ball (0 : Fin 1 → ℂ) 1 := by
    rw [mem_ball_zero_iff, pi_norm_const]; norm_num
  have := h.1.injective (a₁ := ⟨0, Metric.mem_ball_self one_pos⟩) (a₂ := ⟨_, hh⟩) rfl
  exact inv_ne_zero two_ne_zero (congrFun (congrArg Subtype.val this) 0).symm

/-- In positive dimension no constant map is the classifying map of a local universal family. -/
theorem not_isLocalFamily_constant (B : StableNodalCurve 0 3) :
    ¬ IsLocalFamily 1 (fun _ => Moduli.mk B) fun _ => B := fun h => by
  have hh : (fun _ => (2 : ℂ)⁻¹ : Fin 1 → ℂ) ∈ Metric.ball (0 : Fin 1 → ℂ) 1 := by
    rw [mem_ball_zero_iff, pi_norm_const]; norm_num
  have := h.1.injective (a₁ := ⟨0, Metric.mem_ball_self one_pos⟩) (a₂ := ⟨_, hh⟩) rfl
  exact inv_ne_zero two_ne_zero (congrFun (congrArg Subtype.val this) 0).symm

/-- The line, as the model of a total space over a point. -/
abbrev lineEquiv : ℂ ≃L[ℂ] (Fin (0 + 1) → ℂ) := (ContinuousLinearEquiv.funUnique (Fin 1) ℂ ℂ).symm

/-- The three-pointed sphere is a family over the ball of dimension zero. -/
theorem isBallFamily_threePointSphere : IsBallFamily 0 fun _ => threePointSphere := by
  refine ⟨fun _ => rfl, Rechart lineEquiv (OnePoint ℂ), inferInstance, inferInstance, inferInstance,
    inferInstance, fun _ => 0, fun j _ => toRechart lineEquiv _ (threeMarks j),
    fun _ x => toRechart lineEquiv _ x, ?_, mdifferentiable_const,
    fun _ v => ⟨0, funext fun k => k.elim0⟩, fun K hK _ => ?_,
    fun j => ⟨mdifferentiableOn_const, fun b _ => Subsingleton.elim _ _⟩,
    fun b => ⟨fun x => (hasMFDerivAt_toRechart lineEquiv _ x).mdifferentiableAt,
      fun x y h => h, fun x => ?_, ?_, fun j => rfl⟩⟩
  · rintro _ ⟨p, rfl⟩; exact Metric.mem_ball_self one_pos
  · have : CompactSpace (Rechart lineEquiv (OnePoint ℂ)) :=
      inferInstanceAs (CompactSpace (OnePoint ℂ))
    exact (hK.isClosed.preimage continuous_const).isCompact
  · intro u v huv
    have e := (hasMFDerivAt_toRechart lineEquiv _ x).mfderiv
    exact lineEquiv.injective
      ((DFunLike.congr_fun e u).symm.trans (huv.trans (DFunLike.congr_fun e v)))
  · ext p
    exact ⟨fun _ => Subsingleton.elim _ _, fun _ => ⟨p, rfl⟩⟩

/-- The three-pointed sphere is the local universal family of the point `M̄_{0,3}`. -/
theorem isLocalFamily_threePointSphere :
    IsLocalFamily 0 (fun _ => Moduli.mk threePointSphere) fun _ => threePointSphere := by
  have := StableMappingClass.Moduli.subsingleton_moduli_zero_three
  refine ⟨⟨⟨⟨?_⟩, fun a b _ => Subsingleton.elim a b⟩, ?_⟩, fun _ => rfl,
    isBallFamily_threePointSphere⟩
  · exact Subsingleton.elim _ _
  · rw [show range (fun _ : Metric.ball (0 : Fin 0 → ℂ) 1 => Moduli.mk threePointSphere) = univ from
      eq_univ_of_forall fun x => ⟨⟨0, Metric.mem_ball_self one_pos⟩, Subsingleton.elim _ x⟩]
    exact isOpen_univ

/-- **Example in positive dimension.** Four points on the sphere, the fourth at `-1 + b/2`, form a
local universal family: this is a chart of the curve `M̄_{0,4}`. -/
theorem isLocalFamily_movingFamily :
    IsLocalFamily 1 (fun b => Moduli.mk (fourPointFamily movingPoint_ne b))
      (fourPointFamily movingPoint_ne) := by
  refine isLocalFamily_of_injective isBallFamily_movingFamily injective_movingFamily fun b₀ => ?_
  have hb₀ : ‖(b₀ : Fin 1 → ℂ)‖ < 1 := mem_ball_zero_iff.1 b₀.2
  set r := 1 - ‖(b₀ : Fin 1 → ℂ)‖ with hr
  have hr0 : 0 < r := sub_pos.2 hb₀
  have hmem : ∀ b ∈ Metric.ball (0 : Fin 1 → ℂ) 1,
      (b₀ : Fin 1 → ℂ) + (r : ℂ) • b ∈ Metric.ball (0 : Fin 1 → ℂ) 1 := fun b hb => by
    rw [mem_ball_zero_iff] at hb ⊢
    refine lt_of_le_of_lt (norm_add_le _ _) ?_
    rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg hr0.le]
    nlinarith
  exact ⟨r, hr0, fourPointFamily fun b hb => movingPoint_ne _ (hmem b hb),
    isBallFamily_fourPointFamily _ (by fun_prop), fun b => ⟨⟨_, hmem b b.2⟩, rfl, rfl⟩⟩

/-- A family of nodal curves is not a family of smooth curves. -/
theorem not_isBallFamily_nodal : ¬ IsBallFamily 1 fun _ => nodalSphere := fun h =>
  one_ne_zero (h.1 ⟨0, Metric.mem_ball_self one_pos⟩)

/-! ### Properties of local universal families -/

section Properties

open StableMappingClass.Recon (BallBase ballCentre ballShift)

variable {g n : ℕ}

/-- **The classifying map of a family is continuous.** -/
theorem continuous_classifyingMap {C : BallBase (3 * g + n - 3) → StableNodalCurve g n}
    (h : IsBallFamily (3 * g + n - 3) C) : Continuous fun b => Moduli.mk (C b) :=
  FurtherTheory.continuous_mk_of_isBallFamily h

/-- The curves of a family are connected: none of them has a node. -/
theorem connectedSpace_carrier {d : ℕ} {C : BallBase d → StableNodalCurve g n}
    (h : IsBallFamily d C) (b : BallBase d) : ConnectedSpace (C b).carrier :=
  StableMappingClass.Moduli.connectedSpace_carrier_of_nodes_eq_zero _ (h.1 b)

/-- Two local universal families with the same curves have the same classifying map. -/
theorem classifyingMap_unique {d : ℕ} {φ φ' : BallBase d → Moduli g n}
    {C : BallBase d → StableNodalCurve g n} (h : IsLocalFamily d φ C)
    (h' : IsLocalFamily d φ' C) : φ = φ' :=
  funext fun b => (h.2.1 b).trans (h'.2.1 b).symm

/-- **A local universal family restricts to every smaller ball.** -/
theorem isLocalFamily_restrict {d : ℕ} {φ : BallBase d → Moduli g n}
    {C : BallBase d → StableNodalCurve g n} (h : IsLocalFamily d φ C) {c : Fin d → ℂ} {r : ℝ}
    (hr : 0 < r) (hsub : Metric.ball c r ⊆ Metric.ball 0 1) :
    IsLocalFamily d (φ ∘ ballShift hr hsub) (C ∘ ballShift hr hsub) :=
  FurtherTheory.IsLocalFamily.restrict h hr hsub

variable {φ : BallBase (3 * g + n - 3) → Moduli g n}
  {C : BallBase (3 * g + n - 3) → StableNodalCurve g n}

/-- **The automorphisms act trivially on the parameters**: their number is constant along a local
universal family, so the weight at its centre is that of all its points. -/
theorem automorphismCount_eq (h : IsLocalFamily (3 * g + n - 3) φ C)
    (b b' : BallBase (3 * g + n - 3)) : (C b).automorphismCount = (C b').automorphismCount :=
  FurtherTheory.IsLocalFamily.automorphismCount_eq h b b'

/-- **Universality**: a family whose classes are those of a local universal family at the
parameters `F b` has a holomorphic `F`. -/
theorem differentiableOn_of_classifies (h : IsLocalFamily (3 * g + n - 3) φ C)
    {B : BallBase (3 * g + n - 3) → StableNodalCurve g n}
    (hB : IsBallFamily (3 * g + n - 3) B)
    {F : (Fin (3 * g + n - 3) → ℂ) → Fin (3 * g + n - 3) → ℂ}
    (hF : ∀ b : BallBase (3 * g + n - 3), ∃ hb : F b ∈ Metric.ball 0 1,
      Moduli.mk (B b) = φ ⟨F b, hb⟩) :
    DifferentiableOn ℂ F (Metric.ball 0 1) :=
  FurtherTheory.IsLocalFamily.differentiableOn_of_classifies h hB hF

/-- **The complex orientation is intrinsic**: changes of parameters between local universal
families have positive real determinant. -/
theorem det_fderiv_pos (h : IsLocalFamily (3 * g + n - 3) φ C)
    {φ' : BallBase (3 * g + n - 3) → Moduli g n}
    {C' : BallBase (3 * g + n - 3) → StableNodalCurve g n}
    (h' : IsLocalFamily (3 * g + n - 3) φ' C')
    {F : (Fin (3 * g + n - 3) → ℂ) → Fin (3 * g + n - 3) → ℂ}
    (hF : ∀ b : BallBase (3 * g + n - 3), ∃ hb : F b ∈ Metric.ball 0 1, φ' b = φ ⟨F b, hb⟩)
    (b : BallBase (3 * g + n - 3)) :
    0 < LinearMap.det ((fderiv ℂ F b).toLinearMap.restrictScalars ℝ) :=
  FurtherTheory.IsLocalFamily.det_fderiv_pos h h' hF b

omit φ C in
/-- **Local universal families centre in every open set** of `M̄_{g,n}`, so also arbitrarily near
every curve with nodes. -/
theorem exists_isLocalFamily_mem {O : Set (Moduli g n)} (hO : IsOpen O) (hne : O.Nonempty) :
    ∃ φ C, IsLocalFamily (g := g) (n := n) (3 * g + n - 3) φ C ∧ φ (ballCentre _) ∈ O :=
  FurtherTheory.exists_isLocalFamily_mem hO hne

open ModuliIntersectionData AlgebraicTopology in
omit φ C in
/-- **Nothing is lost by smooth fibres**: a functional is determined by vanishing off the top
degree and counting the centres of all local universal families. -/
theorem integral_unique_of_countsPoint (h : 3 < 3 * g + n)
    (J J' : ComplexCohomology (Moduli g n) →ₗ[ℂ] ℂ)
    (hJ : ∀ k (a : singularCohomologyB ℂ (Moduli g n) ℂ k), k ≠ 2 * (3 * g + n - 3) →
      J (ComplexCohomology.of k a) = 0)
    (hJ' : ∀ k (a : singularCohomologyB ℂ (Moduli g n) ℂ k), k ≠ 2 * (3 * g + n - 3) →
      J' (ComplexCohomology.of k a) = 0)
    (hcount : ∀ φ C, IsLocalFamily (g := g) (n := n) (3 * g + n - 3) φ C →
      CountsPoint φ (C (ballCentre _)).automorphismCount J ∧
        CountsPoint φ (C (ballCentre _)).automorphismCount J') : J = J' := by
  have hd : 3 * g + n - 3 ≠ 0 := by omega
  have := StableMappingClass.Moduli.t2Space g n
  have := StableMappingClass.Moduli.compactSpace_moduli g n
  obtain ⟨weight, chart, hatlas, hweight, hlift⟩ :=
    StableMappingClass.Moduli.exists_isOrbifoldAtlas_moduli
      (fun g n h C => (StableMappingClass.Moduli.exists_orbifoldChart h C).imp fun _ hc =>
        ⟨hc.1, hc.2.1, hc.2.2.1, hc.2.2.2.1⟩) g n
  have key : ∀ I : ComplexCohomology (Moduli g n) →ₗ[ℂ] ℂ, _ → _ → I = hatlas.integral :=
    fun I hI hI' => StableMappingClass.Moduli.integral_eq_of_countsPoint hd hatlas hweight hlift
      (fun C => (StableMappingClass.Moduli.exists_orbifoldChart (FurtherTheory.stable_range C)
        C).imp fun _ hc => ⟨hc.1, hc.2.2.1⟩) hI hI'
  exact (key J hJ fun φ C hφ => (hcount φ C hφ).1).trans
    (key J' hJ' fun φ C hφ => (hcount φ C hφ).2).symm

end Properties

/-! ### Examples and non-examples -/

/-- The moving point reflected: `-1 + b̄/2`. -/
theorem conjugatePoint_ne (b : Fin 1 → ℂ) (hb : b ∈ Metric.ball (0 : Fin 1 → ℂ) 1) :
    -1 + (starRingEnd ℂ) (b 0) / 2 ≠ 0 ∧ -1 + (starRingEnd ℂ) (b 0) / 2 ≠ 1 :=
  movingPoint_ne (fun _ => (starRingEnd ℂ) (b 0)) (by
    rw [mem_ball_zero_iff, pi_norm_const, Complex.norm_conj]
    exact (norm_le_pi_norm b 0).trans_lt (mem_ball_zero_iff.1 hb))

/-- **Non-example: a point moving antiholomorphically gives no family.** -/
theorem not_isBallFamily_conjugateFamily : ¬ IsBallFamily 1 (fourPointFamily conjugatePoint_ne) :=
  fun h => by
  have hmem : ∀ b : Metric.ball (0 : Fin 1 → ℂ) 1,
      (fun _ => (starRingEnd ℂ) ((b : Fin 1 → ℂ) 0) : Fin 1 → ℂ) ∈ Metric.ball 0 1 := fun b => by
    rw [mem_ball_zero_iff, pi_norm_const, Complex.norm_conj]
    exact (norm_le_pi_norm b.1 0).trans_lt (mem_ball_zero_iff.1 b.2)
  have hd := differentiableOn_of_classifies (g := 0) (n := 4) isLocalFamily_movingFamily h
    (F := fun b _ => (starRingEnd ℂ) (b 0)) fun b => ⟨hmem b, rfl⟩
  have h0 : DifferentiableAt ℂ (fun b : Fin 1 → ℂ => (starRingEnd ℂ) (b 0)) 0 :=
    differentiableAt_pi.1 (hd.differentiableAt (Metric.ball_mem_nhds 0 one_pos)) 0
  have h1 : DifferentiableAt ℂ (fun z : ℂ => (starRingEnd ℂ) z) 0 :=
    DifferentiableAt.comp (f := fun z : ℂ => fun _ : Fin 1 => z) (0 : ℂ) h0
      (differentiableAt_pi.2 fun _ => differentiableAt_id)
  have e := (h1.hasFDerivAt.restrictScalars ℝ).unique Complex.conjCLE.hasFDerivAt
  have eI := DFunLike.congr_fun e Complex.I
  have e1 := DFunLike.congr_fun e 1
  simp only [ContinuousLinearMap.coe_restrictScalars', ContinuousLinearEquiv.coe_coe,
    Complex.conjCLE_apply, Complex.conj_I, map_one] at eI e1
  have hlin := (fderiv ℂ (fun z : ℂ => (starRingEnd ℂ) z) 0).map_smul Complex.I 1
  rw [smul_eq_mul, mul_one, eI, e1, smul_eq_mul, mul_one] at hlin
  exact absurd (congrArg Complex.im hlin) (by norm_num)

open Classical in
/-- The point which jumps at the centre. -/
def jumpingPoint (b : Fin 1 → ℂ) : ℂ := if b = 0 then -1 else 2

/-- It stays away from `0` and `1`. -/
theorem jumpingPoint_ne (b : Fin 1 → ℂ) (_ : b ∈ Metric.ball (0 : Fin 1 → ℂ) 1) :
    jumpingPoint b ≠ 0 ∧ jumpingPoint b ≠ 1 := by
  unfold jumpingPoint
  split_ifs <;> norm_num

/-- **Non-example: a point which jumps gives no family.** -/
theorem not_isBallFamily_jumpingFamily : ¬ IsBallFamily 1 (fourPointFamily jumpingPoint_ne) :=
  fun h => by
  have := StableMappingClass.Moduli.t2Space 0 4
  have hc := continuous_classifyingMap (g := 0) (n := 4) h
  have hlim : Tendsto (fun z : ℂ => (fun _ => z : Fin 1 → ℂ)) (𝓝[≠] 0) (𝓝 0) :=
    ((by fun_prop : Continuous fun z : ℂ => (fun _ => z : Fin 1 → ℂ)).tendsto' 0 0 rfl).mono_left
      nhdsWithin_le_nhds
  let p₀ : Metric.ball (0 : Fin 1 → ℂ) 1 := ⟨0, Metric.mem_ball_self one_pos⟩
  have hopen : ∀ᶠ b in 𝓝 p₀, Moduli.mk (fourPointFamily jumpingPoint_ne b) ≠
      Moduli.mk (fourPointSphere 2 two_ne_zero (by norm_num)) :=
    hc.continuousAt.eventually (isOpen_ne.mem_nhds (mk_fourPointSphere_ne _ _ _ _ (by
      simp [p₀, jumpingPoint]
      norm_num)))
  rw [nhds_subtype_eq_comap, Filter.eventually_comap] at hopen
  obtain ⟨z, ⟨hz, hzb⟩, hz0⟩ := ((hlim.eventually (hopen.and
    (Metric.ball_mem_nhds (0 : Fin 1 → ℂ) one_pos))).and self_mem_nhdsWithin).exists
  refine hz ⟨_, hzb⟩ rfl (congrArg Moduli.mk ?_)
  have e : jumpingPoint (fun _ => z) = 2 :=
    if_neg fun e => hz0 (show z = 0 from congrFun e (0 : Fin 1))
  simp only [fourPointFamily, e]

/-- A point which does not move gives a family over a point. -/
theorem not_isLocalFamily_point (a : ℂ) (h0 : a ≠ 0) (h1 : a ≠ 1) :
    ¬ IsLocalFamily 0 (fun _ => Moduli.mk (fourPointSphere a h0 h1))
      fun _ => fourPointSphere a h0 h1 := fun h => by
  refine not_isOpen_singleton_fourPointSphere a h0 h1 ?_
  have e := h.1.isOpen_range
  rwa [range_const] at e

/-- **Every smooth four-pointed sphere is the centre of a local universal family**, also one as
near as we like to two spheres with a node. -/
theorem exists_isLocalFamily_centre (a : ℂ) (h0 : a ≠ 0) (h1 : a ≠ 1) :
    ∃ φ C, IsLocalFamily (g := 0) (n := 4) 1 φ C ∧
      φ ⟨0, Metric.mem_ball_self one_pos⟩ = Moduli.mk (fourPointSphere a h0 h1) := by
  have ha : 0 < ‖a‖ := norm_pos_iff.2 h0
  have ha1 : 0 < ‖a - 1‖ := norm_pos_iff.2 (sub_ne_zero.2 h1)
  set r := min ‖a‖ ‖a - 1‖ with hr
  have hr0 : 0 < r := lt_min ha ha1
  have hne : ∀ b ∈ Metric.ball (0 : Fin 1 → ℂ) 1, a + (r : ℂ) * b 0 ≠ 0 ∧ a + (r : ℂ) * b 0 ≠ 1 :=
    fun b hb => by
    have h : ‖(r : ℂ) * b 0‖ < r := by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hr0.le]
      exact mul_lt_of_lt_one_right hr0 ((norm_le_pi_norm b 0).trans_lt (mem_ball_zero_iff.1 hb))
    constructor <;> intro e
    · rw [show (r : ℂ) * b 0 = -a by linear_combination e, norm_neg] at h
      exact h.not_ge (min_le_left _ _)
    · rw [show (r : ℂ) * b 0 = -(a - 1) by linear_combination e, norm_neg] at h
      exact h.not_ge (min_le_right _ _)
  have hinj : Injective fun b => Moduli.mk (fourPointFamily hne b) := fun x y hxy => by
    by_contra h
    refine mk_fourPointSphere_ne (hne x x.2).1 (hne x x.2).2 (hne y y.2).1 (hne y y.2).2
      (fun e => h (Subtype.ext (funext fun i => ?_))) hxy
    rw [Subsingleton.elim i 0]
    exact mul_left_cancel₀ (Complex.ofReal_ne_zero.2 hr0.ne') (add_left_cancel e)
  refine ⟨_, fourPointFamily hne, isLocalFamily_of_injective
    (isBallFamily_fourPointFamily _ (by fun_prop)) hinj fun b₀ => ?_, ?_⟩
  · obtain ⟨s, hs, hsub⟩ := FurtherTheory.exists_ball_subset_unitBall b₀
    exact ⟨s, hs, _, FurtherTheory.IsBallFamily.restrict
      (isBallFamily_fourPointFamily hne (by fun_prop)) hs hsub,
      fun b => ⟨StableMappingClass.Recon.ballShift hs hsub b, rfl, rfl⟩⟩
  · simp only [fourPointFamily, Pi.zero_apply, mul_zero, add_zero]

/-- **Degeneration to a node.** Every open set around two spheres with a node contains the centre
of a local universal family of smooth curves. -/
theorem exists_isLocalFamily_near_twoSpheres {O : Set (Moduli 0 4)} (hO : IsOpen O)
    (h : Moduli.mk twoSpheres ∈ O) :
    ∃ φ C, IsLocalFamily (g := 0) (n := 4) 1 φ C ∧
      φ ⟨0, Metric.mem_ball_self one_pos⟩ ∈ O := by
  obtain ⟨c, h0, h1, hc⟩ := exists_fourPointSphere_mem_of_twoSpheres_mem hO h
  obtain ⟨φ, C, hφ, hφ0⟩ := exists_isLocalFamily_centre c h0 h1
  exact ⟨φ, C, hφ, hφ0 ▸ hc⟩

/-- **Example with two automorphisms**: tori near a generic one in `M̄_{1,1}`. -/
theorem exists_isLocalFamily_tori {τ : ℂ} (h₀ : 0 < τ.im)
    (hgen : StableMappingClass.Moduli.IsGenericModulus τ) :
    ∃ φ C, IsLocalFamily (g := 1) (n := 1) 1 φ C ∧
      φ ⟨0, Metric.mem_ball_self one_pos⟩ = StableMappingClass.Moduli.torusClass τ ![0] ∧
        ∀ b, (C b).automorphismCount = 2 :=
  FurtherTheory.exists_isLocalFamily_tori h₀ hgen

/-- **Non-example at a point with extra automorphisms**: the square torus. -/
theorem not_isLocalFamily_squareTorus {φ : Metric.ball (0 : Fin 1 → ℂ) 1 → Moduli 1 1}
    {C : Metric.ball (0 : Fin 1 → ℂ) 1 → StableNodalCurve 1 1}
    (h : IsLocalFamily (g := 1) (n := 1) 1 φ C) :
    φ ⟨0, Metric.mem_ball_self one_pos⟩ ≠
      StableMappingClass.Moduli.torusClass Complex.I ![0] :=
  FurtherTheory.not_isLocalFamily_squareTorus h

end StableNodalCurve.DeligneMumfordSanity

namespace ModuliIntersectionData.DeligneMumfordSanity

open Set Function CategoryTheory StableNodalCurve.TopologySanity StableNodalCurve.GluingSanity

/-- A triangle around the origin of `ℂ`. -/
def triangle (j : Fin (2 * 1 + 1)) : Fin 1 → ℂ :=
  fun _ => ![(1 / 2 : ℂ), Complex.I / 2, -(1 / 4) - Complex.I / 4] j

/-- **Counterclockwise triangles around the origin are positive.** -/
theorem isPositiveSimplexAtZero_triangle : IsPositiveSimplexAtZero triangle := by
  refine ⟨fun j => ?_, ⟨![1 / 4, 1 / 4, 1 / 2], fun j => ?_, ?_, ?_⟩, ?_⟩
  · rw [mem_ball_zero_iff]
    unfold triangle
    rw [pi_norm_const]
    fin_cases j
    · norm_num
    · norm_num
    · refine lt_of_le_of_lt (norm_sub_le _ _) ?_
      norm_num
  · fin_cases j <;> norm_num
  · simp [Fin.sum_univ_three]; norm_num
  · ext i
    simp [Fin.sum_univ_three, triangle]
    ring
  · simp [Matrix.det_fin_two, triangle]
    norm_num

/-- Exchanging two vertices reverses the orientation. -/
theorem not_isPositiveSimplexAtZero_swap :
    ¬ IsPositiveSimplexAtZero (triangle ∘ Equiv.swap 1 2) := by
  rintro ⟨-, -, h⟩
  revert h
  simp [Matrix.det_fin_two, triangle, Equiv.swap_apply_def]
  norm_num

/-- A triangle that does not surround the origin is not positive. -/
theorem not_isPositiveSimplexAtZero_shift :
    ¬ IsPositiveSimplexAtZero fun j : Fin (2 * 1 + 1) => fun _ : Fin 1 =>
      ![(1 / 4 : ℂ), 1 / 2, 1 / 4 + Complex.I / 4] j := by
  rintro ⟨-, ⟨w, hw, h1, h0⟩, -⟩
  have := congrArg Complex.re (congrFun h0 0)
  simp [Fin.sum_univ_three] at this h1
  linarith [hw 0, hw 1, hw 2]

/-- **In every dimension the coordinate frame around the origin is positive**: the vertices
`e_1/2, i e_1/2, e_2/2, …` with the vertex that makes their sum zero in front. -/
theorem isPositiveSimplexAtZero_frame (d : ℕ) :
    IsPositiveSimplexAtZero fun (j : Fin (2 * d + 1)) (k : Fin d) =>
      if j = 0 then -(1 + Complex.I) / 2
      else ((if j.val = 2 * k.val + 1 then 1 else 0) +
        (if j.val = 2 * k.val + 2 then Complex.I else 0)) / 2 := by
  refine ⟨fun j => ?_, ⟨fun _ => 1 / (2 * d + 1), fun _ => by positivity, ?_, ?_⟩, ?_⟩
  · rw [mem_ball_zero_iff, pi_norm_lt_iff one_pos]
    intro k
    dsimp only
    split_ifs <;>
      first
      | omega
      | simp [Complex.norm_def, Complex.normSq_apply]
    all_goals norm_num
    all_goals nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num), Real.sqrt_nonneg (2 : ℝ)]
  · simp
    field_simp
  · funext k
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum, Pi.zero_apply]
    rw [Fin.sum_univ_succ, Finset.sum_congr rfl fun (a : Fin (2 * d)) _ =>
      if_neg (Fin.succ_ne_zero a), if_pos rfl, ← Finset.sum_div, Finset.sum_add_distrib,
      Finset.sum_eq_single (⟨2 * k.val, by omega⟩ : Fin (2 * d)) ?_ (by simp),
      Finset.sum_eq_single (⟨2 * k.val + 1, by omega⟩ : Fin (2 * d)) ?_ (by simp)]
    · simp
      exact Or.inr (by ring)
    all_goals intro a _ ha; rw [if_neg]; intro h; exact ha (Fin.ext (by simp at h ⊢; omega))
  · refine lt_of_lt_of_eq ?_ (congrArg Matrix.det (show (1 / 2 : ℝ) •
      ((1 : Matrix (Fin (2 * d)) (Fin (2 * d)) ℝ) +
        Matrix.replicateCol Unit (fun _ : Fin (2 * d) => (1 : ℝ)) *
          Matrix.replicateRow Unit fun _ => (1 : ℝ)) = _ from ?_))
    · rw [Matrix.det_smul, Matrix.det_one_add_replicateCol_mul_replicateRow]
      simp [dotProduct]
      positivity
    · ext a c
      simp only [Matrix.smul_apply, Matrix.add_apply, Matrix.one_apply, Matrix.mul_apply,
        Matrix.replicateCol_apply, Matrix.replicateRow_apply, Matrix.of_apply, Fin.succ_ne_zero,
        if_false, if_true, Fin.val_succ]
      rcases Nat.mod_two_eq_zero_or_one c.val with hc | hc <;> rw [hc] <;>
        simp only [one_ne_zero, if_true, if_false] <;> split_ifs <;>
          first
          | omega
          | (simp only [Fin.ext_iff] at *; omega)
          | (simp; try norm_num)

/-- **Affine simplices exist, and their values at the vertices are the vertices.** -/
theorem exists_isAffineSimplex : ∃ s, IsAffineSimplex
    (id : Metric.ball (0 : Fin 1 → ℂ) 1 → Metric.ball (0 : Fin 1 → ℂ) 1)
    (fun (j : Fin (2 * 1 + 1)) _ => ![(1 / 4 : ℂ), Complex.I / 4, -(1 / 4)] j) s ∧
    TopCat.toSSetObjEquiv (TopCat.of (Metric.ball (0 : Fin 1 → ℂ) 1))
      (Opposite.op (SimplexCategory.mk (2 * 1))) s (stdSimplex.vertex (0 : Fin (2 * 1 + 1))) =
      ⟨fun _ => 1 / 4, by rw [mem_ball_zero_iff, pi_norm_const]; norm_num⟩ := by
  let p : Fin (2 * 1 + 1) → Fin 1 → ℂ := fun j _ => ![(1 / 4 : ℂ), Complex.I / 4, -(1 / 4)] j
  have hp : ∀ j, ‖p j‖ ≤ 1 / 4 := fun j => by
    rw [pi_norm_const]
    fin_cases j <;> simp
  have hmem : ∀ w : stdSimplex ℝ (Fin (2 * 1 + 1)),
      ∑ j, (w.1 j : ℂ) • p j ∈ Metric.ball (0 : Fin 1 → ℂ) 1 := fun w => by
    rw [mem_ball_zero_iff]
    refine lt_of_le_of_lt ((norm_sum_le _ _).trans (Finset.sum_le_sum (g := fun j => 1 / 4 * w.1 j)
      fun j _ => ?_)) (by rw [← Finset.mul_sum, w.2.2]; norm_num)
    rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (w.2.1 j), mul_comm (1 / 4 : ℝ)]
    exact mul_le_mul_of_nonneg_left (hp j) (w.2.1 j)
  let f : C(stdSimplex ℝ (Fin (2 * 1 + 1)), Metric.ball (0 : Fin 1 → ℂ) 1) :=
    ⟨fun w => ⟨_, hmem w⟩, Continuous.subtype_mk (continuous_finsetSum _ fun j _ =>
      (Complex.continuous_ofReal.comp ((continuous_apply j).comp continuous_subtype_val)).smul
        continuous_const) _⟩
  refine ⟨(TopCat.toSSetObjEquiv _ _).symm f, fun w h => ?_, ?_⟩
  · rw [Equiv.apply_symm_apply]; rfl
  · rw [Equiv.apply_symm_apply]
    refine Subtype.ext ?_
    funext i
    simp [f, p, stdSimplex.vertex, Pi.single_apply]

section Point

open AlgebraicTopology ModuliIntersectionData.Sanity Simplicial

/-- On a point the class of a cocycle of degree zero is its value times `1`. -/
theorem of_mk_eq_smul_one {X : Type} [TopologicalSpace X] [Subsingleton X]
    (u : singularCocyclesB ℂ X ℂ 0) (v) :
    ComplexCohomology.of 0 (Submodule.Quotient.mk u) = u.1 v • (1 : ComplexCohomology X) := by
  have hu : ∀ w, u.1 w = u.1 v := fun w => congrArg u.1
    ((TopCat.toSSetObjEquiv (TopCat.of X) _).injective
      (ContinuousMap.ext fun _ => Subsingleton.elim _ _))
  rw [← Algebra.algebraMap_eq_smul_one]
  exact (CohomologyRingSanity.algebraMap_eq_of_mk _ u hu).symm

/-- Value. A functional counts a point with weight `1/a` exactly when its value at `1` is `1/a`:
a point with two automorphisms counts one half. -/
theorem countsPoint_point_iff (a : ℕ) (I : ComplexCohomology PUnit.{1} →ₗ[ℂ] ℂ) :
    CountsPoint (fun _ : Metric.ball (0 : Fin 0 → ℂ) 1 => PUnit.unit) a I ↔ I 1 * a = 1 := by
  refine ⟨fun h => ?_, fun h p _ s _ u _ => ?_⟩
  · let s : (TopCat.toSSet.obj (TopCat.of PUnit.{1})) _⦋2 * 0⦌ :=
      (TopCat.toSSetObjEquiv _ _).symm (ContinuousMap.const _ PUnit.unit)
    have := h (fun _ => 0) ⟨fun _ => Metric.mem_ball_self one_pos, ⟨fun _ => 1, fun _ => one_pos,
      by simp, Subsingleton.elim _ _⟩, by simp⟩ s
      (fun _ _ => Subsingleton.elim _ _)
      (constantCocycle ℂ PUnit (1 : ℂ)) (by
        refine funext fun w => ?_
        exact absurd (Subsingleton.elim _ _)
          ((TopCat.toSSetObjEquiv (TopCat.of _) _ w (stdSimplex.vertex 0)).2))
    rw [of_mk_eq_smul_one _ s, map_smul, smul_eq_mul] at this
    simpa [mul_assoc, constantCocycle] using this
  · show I (ComplexCohomology.of 0 (Submodule.Quotient.mk u)) * a = u.1 s
    rw [of_mk_eq_smul_one u s, map_smul, smul_eq_mul, mul_assoc, h, mul_one]

/-- Value. On a product of points the cross products integrate multiplicatively exactly when the
value at `1` is the product of the values at `1`. -/
theorem integratesCrossProducts_point_iff (N : ℕ)
    (I : Fin N → ComplexCohomology PUnit.{1} →ₗ[ℂ] ℂ)
    (P : ComplexCohomology (Fin N → PUnit.{1}) →ₗ[ℂ] ℂ) :
    IntegratesCrossProducts I P ↔ P 1 = ∏ i, I i 1 := by
  refine ⟨fun h => ?_, fun h a => ?_⟩
  · simpa using h fun _ => 1
  · have e : ∀ i, ComplexCohomology.pullback
        (⟨fun x : Fin N → PUnit.{1} => x i, continuous_apply i⟩ : C(Fin N → PUnit.{1}, PUnit.{1}))
        (a i) = algebraMap ℂ (ComplexCohomology (Fin N → PUnit.{1})) (pointValue PUnit (a i)) :=
      fun i => by
        conv_lhs => rw [← pointValue_smul_one (a i), map_smul, map_one]
        rw [Algebra.algebraMap_eq_smul_one]
    simp only [e]
    rw [List.ofFn_comp' (fun i => pointValue PUnit (a i)) (algebraMap ℂ _), ← map_list_prod,
      Algebra.algebraMap_eq_smul_one, map_smul, h, List.prod_ofFn, smul_eq_mul,
      ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ => ?_
    conv_rhs => rw [← pointValue_smul_one (a i), map_smul, smul_eq_mul]

/-- Value. For the identity of a point minus the normal class is minus the ratio of the integral
on the source to that on the target: the self-intersection comes with a minus sign. -/
theorem isMinusNormalClass_point_iff (I J : ComplexCohomology PUnit.{1} →ₗ[ℂ] ℂ) (hJ : J 1 ≠ 0)
    (c : ComplexCohomology PUnit.{1}) :
    IsMinusNormalClass (ContinuousMap.id PUnit) I J c ↔ c = -((I 1 / J 1) • 1) := by
  refine ⟨fun ⟨D, hD, hc⟩ => ?_, fun hc => ⟨(I 1 / J 1) • 1, fun γ => ?_, ?_⟩⟩
  · have h1 := hD 1
    rw [mul_one, map_one, mul_one] at h1
    rw [hc, pullback_id, ← h1, ← pointValue_smul_one D, map_smul, smul_eq_mul,
      mul_div_cancel_right₀ _ hJ]
  · rw [pullback_id, smul_mul_assoc, one_mul, map_smul, smul_eq_mul, ← pointValue_smul_one γ,
      map_smul, map_smul, smul_eq_mul, smul_eq_mul]
    field_simp
  · rw [hc, map_smul, pullback_id]

end Point

variable {M : ModuliIntersectionData.{1}}

/-- Relabelling by the identity is the identity. -/
theorem relabel_one (h : M.IsDeligneMumford) {g n : ℕ} (x : M.space g n) :
    M.relabel (1 : Equiv.Perm (Fin n)) x = x := by
  obtain ⟨e, hrel, -⟩ := h
  obtain ⟨C, hC⟩ := Quot.exists_rep (e g n x)
  have hx : (e g n).symm (.mk C) = x := (e g n).symm_apply_eq.2 hC
  have := hrel g n 1 C _ (isGluing_relabelCurve C 1)
  rw [hx] at this
  exact (e g n).injective (this.trans hC)

/-- Data in which every space is one point. -/
abbrev onePointData : ModuliIntersectionData.{1} where
  space _ _ := TopCat.of PUnit
  relabel _ := 𝟙 _
  glueSep _ _ := TopCat.ofHom (ContinuousMap.const _ PUnit.unit)
  glueNonsep _ := 𝟙 _
  relabel_one _ _ := rfl
  relabel_mul _ _ _ _ := rfl
  relabel_glueSep _ _ _ _ := rfl
  relabel_glueNonsep _ _ := rfl
  glueNonsep_swap _ := rfl
  glueSep_comm _ _ _ _ := rfl
  glueNonsep_glueNonsep _ _ := rfl
  glueSep_glueNonsep _ _ _ _ _ _ := rfl
  glueSep_glueNonsep_cross _ _ _ := rfl
  glueSep_assoc _ _ _ _ _ _ _ _ := rfl
  forget _ := ContinuousMap.id _
  glueGraph _ := ContinuousMap.const _ PUnit.unit
  psi _ := 0
  integral _ _ := 0
  productIntegral _ _ := 0

/-- Data with one-point spaces are not Deligne–Mumford data: `M(0, 4)` has more than one point. -/
theorem not_isDeligneMumford_pointData : ¬ onePointData.IsDeligneMumford := by
  rintro ⟨e, -⟩
  have : Subsingleton (StableNodalCurve.Moduli 0 4) := (e 0 4).symm.injective.subsingleton
  exact mk_fourPointSphere_ne (a := -1) (b := 2) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (Subsingleton.elim _ _)

/-- Gluing two three-pointed spheres gives two spheres with a node. -/
theorem glueSep_threePointSphere (h : M.IsDeligneMumford) :
    ∃ e : ∀ g n, M.space g n ≃ₜ StableNodalCurve.Moduli g n,
      e 0 4 (M.glueSep (g₁ := 0) (n₁ := 2) (g₂ := 0) (n₂ := 2) rfl rfl
        ((e 0 3).symm (.mk threePointSphere), (e 0 3).symm (.mk threePointSphere))) =
        .mk twoSpheres := by
  obtain ⟨e, -, hsep, -⟩ := h
  refine ⟨e, hsep (fun _ => 0) (fun _ => 2) 0 4 rfl rfl (fun _ => threePointSphere) twoSpheres ?_⟩
  rw [leg_glueSep]
  exact isGluing_twoSpheres

/-- Gluing the three-pointed sphere to itself gives the sphere with one node, and forgetting a
point of two spheres with a node contracts one of them. -/
theorem glueNonsep_and_forget (h : M.IsDeligneMumford) :
    ∃ e : ∀ g n, M.space g n ≃ₜ StableNodalCurve.Moduli g n,
      e 1 1 (M.glueNonsep (g' := 0) rfl ((e 0 3).symm (.mk (StableNodalCurve.TopologySanity.pointedSphere
        selfMarks injective_selfMarks le_rfl)))) = .mk nodalSphere ∧
      e 0 3 (M.forget (by norm_num) ((e 0 4).symm (.mk twoSpheres))) = .mk threePointSphere := by
  obtain ⟨e, -, -, hns, -, hf, -⟩ := h
  exact ⟨e, hns 1 0 1 rfl _ _ isGluing_nodalSphere,
    hf 0 3 (by norm_num) _ _ isStabilisation_twoSpheres⟩

section Maps

open StableGraph.Sanity Topology OnePoint Canon.Models.RiemannSphereOnePoint

/-- The edge of the loop joins the second point of the sphere to the third. -/
theorem loop_joins : {z : Sym2 (Σ v, Fin (loop.valence v)) | ∃ k a b,
    loop.slot a.1 a.2 = Sum.inr (k, false) ∧ loop.slot b.1 b.2 = Sum.inr (k, true) ∧
      z = s(a, b)} = {s(⟨(0 : Fin 1), (1 : Fin 3)⟩, ⟨(0 : Fin 1), (2 : Fin 3)⟩)} := by
  have key : ∀ a : Fin 3, Sum.elim (fun _ => 0) (fun p => bif p.2 then 2 else 1)
      (loop.slot (0 : Fin 1) a) = a.val := fun a => by fin_cases a <;> rfl
  ext z
  constructor
  · rintro ⟨k, ⟨v, a⟩, ⟨w, b⟩, ha, hb, rfl⟩
    obtain rfl : v = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
    obtain rfl : w = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
    obtain rfl : a = (1 : Fin 3) := Fin.ext ((key a).symm.trans (congrArg _ ha))
    obtain rfl : b = (2 : Fin 3) := Fin.ext ((key b).symm.trans (congrArg _ hb))
    rfl
  · rintro rfl
    exact ⟨(0 : Fin 1), _, _, rfl, rfl, rfl⟩

/-- A curve with three points at the vertex of the loop. -/
def loopCurve (C : StableNodalCurve 0 3) :
    ∀ v : Fin 1, StableNodalCurve (loop.genus v) (loop.valence v)
  | 0 => C

/-- A point of `M̄_{0,3}` at the vertex of the loop. -/
def loopPoint (x : M.space 0 3) : ∀ v : Fin 1, M.space (loop.genus v) (loop.valence v)
  | 0 => x

/-- **Gluing along the graph with one vertex and a loop is non-separating gluing.** -/
theorem glueGraph_loop (h : M.IsDeligneMumford) (x : M.space 0 3) :
    M.glueGraph loop (loopPoint x) = M.glueNonsep (g := 1) (g' := 0) (n := 1) rfl x := by
  obtain ⟨e, -, -, hn, hg, -⟩ := h
  obtain ⟨C, hC⟩ := Quot.exists_rep (e 0 3 x)
  obtain ⟨D, hD⟩ := exists_isGluing_nonseparating (g := 0) (n := 1) C
  have hx : (e 0 3).symm (.mk C) = x := (e 0 3).symm_apply_eq.2 hC
  have h1 := hn 1 0 1 rfl C D hD
  rw [hx] at h1
  obtain ⟨-, i, hi, hb, hnode, hm⟩ := hD
  let k : ∀ v : Fin 1, (loopCurve C v).carrier → D.carrier := fun | 0 => i ()
  have h2 := hg 1 1 loop (loopCurve C) D (fun _ => ⟨(0 : Fin 1), (0 : Fin 3)⟩)
    (fun j => by fin_cases j; rfl) (by
      rw [loop_joins]
      refine ⟨?_, k, ?_, ⟨?_, ?_⟩, ?_, fun j => ?_⟩
      · rintro ⟨v, a⟩
        obtain rfl : v = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
        change Fin 3 at a
        fin_cases a
        · exact .inl ⟨0, rfl⟩
        · exact .inr ⟨_, rfl, Sym2.mem_mk_left _ _⟩
        · exact .inr ⟨_, rfl, Sym2.mem_mk_right _ _⟩
      · intro v
        obtain rfl : v = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
        exact hi ()
      · rintro ⟨v, x⟩ ⟨w, y⟩ hxy
        obtain rfl : v = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
        obtain rfl : w = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
        exact Sigma.ext rfl (Sigma.mk.inj (hb.1 (a₁ := ⟨(), x⟩) (a₂ := ⟨(), y⟩) hxy)).2
      · intro y
        obtain ⟨⟨_, z⟩, hz⟩ := hb.2 y
        exact ⟨⟨(0 : Fin 1), z⟩, hz⟩
      · refine hnode.trans (congrArg₂ (· ∪ ·) ?_ ?_)
        · exact (iSup_unique (ι := Unit) _).trans
            (iSup_unique (ι := Fin 1) fun v => Sym2.map (k v) '' (loopCurve C v).nodePairs).symm
        · rw [image_singleton, image_singleton]
          rfl
      · fin_cases j; exact hm 0)
  refine (e 1 1).injective (Eq.trans ?_ (h2.trans h1.symm))
  congr 2
  funext v
  obtain rfl : v = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
  exact hx.symm

/-- **The sphere glued on at a point is contracted when its last point is forgotten**: so the
section at the `i`-th point is a section of the forgetful map. -/
theorem forget_section (h : M.IsDeligneMumford) {g m : ℕ} (hgm : 2 < 2 * g + (m + 1))
    (i : Fin (m + 1)) (pt : M.space 0 3) (x : M.space g (m + 1)) :
    M.forget hgm (M.relabel (Equiv.swap i.castSucc (Fin.last m).castSucc)
      (M.glueSep (g₁ := g) (n₁ := m) (g₂ := 0) (n₂ := 2) (Nat.add_zero g) rfl
        (M.relabel (Equiv.swap i (Fin.last m)) x, pt))) = x := by
  obtain ⟨e, hr, hs, -, hf, -⟩ := StableMappingClass.Moduli.exists_moduliHomeomorph h
  apply (e g (m + 1)).injective
  rw [hf, hr, hs, hr]
  exact StableMappingClass.Recon.forgetClass_moduliSection hgm i _ _

/-- Value. Forgetting the last of five points of a sphere keeps the other four: it is not the
first point that is forgotten, and the modulus of the four points does not change. -/
theorem forget_fivePointSphere (h : M.IsDeligneMumford) :
    ∃ e : ∀ g n, M.space g n ≃ₜ StableNodalCurve.Moduli g n,
      e 0 4 (M.forget (by norm_num) ((e 0 5).symm
        (.mk (pointedSphere fiveMarks injective_fiveMarks (by norm_num))))) =
        .mk (fourPointSphere (-1) (by norm_num) (by norm_num)) := by
  obtain ⟨e, -, -, -, -, hf, -⟩ := h
  refine ⟨e, hf 0 4 (by norm_num) _ _ ⟨id, mdifferentiable_id (M := OnePoint ℂ), IsOpenEmbedding.id,
    Or.inl ⟨surjective_id, ?_, fun j => ?_⟩⟩⟩
  · rw [nodePairs_eq_empty (C := pointedSphere fiveMarks injective_fiveMarks (by norm_num)) rfl,
      nodePairs_eq_empty (C := fourPointSphere (-1) (by norm_num) (by norm_num)) rfl, image_empty]
  · fin_cases j <;> rfl

end Maps

/-- Over `M̄_{0,3}` only degree zero classes have integrals. -/
theorem integral_eq_zero (h : M.IsDeligneMumford) {k : ℕ} (hk : k ≠ 0)
    (a : AlgebraicTopology.singularCohomologyB ℂ (M.space 0 3) ℂ k) :
    M.integral 0 3 (ComplexCohomology.of k a) = 0 := by
  obtain ⟨e, -, -, -, -, -, hint, -⟩ := h
  exact (hint 0 3 (by norm_num)).1 k a (by simpa using hk)

/-- The integral over an empty product of moduli spaces is `1`. -/
theorem productIntegral_empty (h : M.IsDeligneMumford) (gs ns : Fin 0 → ℕ) :
    M.productIntegral gs ns 1 = 1 := by
  obtain ⟨e, -, -, -, -, -, -, hP, -⟩ := h
  simpa using hP 0 gs ns fun i => i.elim0

/-- The integral of `1` over a product is the product of the integrals of `1`. -/
theorem productIntegral_one (h : M.IsDeligneMumford) {N : ℕ} (gs ns : Fin N → ℕ) :
    M.productIntegral gs ns 1 = ∏ i, M.integral (gs i) (ns i) 1 := by
  obtain ⟨e, -, -, -, -, -, -, hP, -⟩ := h
  simpa using hP N gs ns fun _ => 1

/-- In positive dimension the integral of `1` is zero. -/
theorem integral_one_eq_zero (h : M.IsDeligneMumford) {g n : ℕ} (hgn : 3 < 3 * g + n)
    (hst : 2 < 2 * g + n) : M.integral g n 1 = 0 := by
  obtain ⟨e, -, -, -, -, -, hint, -⟩ := h
  rw [← DirectSum.of_zero_one]
  exact (hint g n hst).1 0 _ (by omega)

/-- The cotangent classes have integral zero over the zero-dimensional `M̄_{0,3}`. -/
theorem integral_psiClass_threePoints (h : M.IsDeligneMumford) (i : Fin 3) :
    M.integral 0 3 (M.psiClass i) = 0 :=
  integral_eq_zero h (by norm_num) _

/-- Value. The three-pointed sphere counts once: `∫_{M̄_{0,3}} 1 = 1`. -/
theorem integral_one_threePoints (h : M.IsDeligneMumford) : M.integral 0 3 1 = 1 :=
  h.integral_one_zero_three

/-- Value. `∫_{M̄_{0,4}} ψ_1 = 1`: cotangent lines have positive degree, so the class `ψ` is minus
the normal class of the section and not the normal class. -/
theorem integral_psiClass_fourPoints (h : M.IsDeligneMumford) :
    M.integral 0 4 (M.psiClass (0 : Fin 4)) = 1 :=
  h.integral_psiClass_zero_four

/-- **A torus counts one half**: near a generic one the integral over `M̄_{1,1}` gives points the
weight `1/2`, as a torus has two automorphisms. -/
theorem countsPoint_torus (h : M.IsDeligneMumford) {τ : ℂ} (h₀ : 0 < τ.im)
    (hgen : StableMappingClass.Moduli.IsGenericModulus τ) :
    ∃ (e : M.space 1 1 ≃ₜ StableNodalCurve.Moduli 1 1)
      (φ : Metric.ball (0 : Fin 1 → ℂ) 1 → StableNodalCurve.Moduli 1 1),
      Topology.IsOpenEmbedding φ ∧
      φ ⟨0, Metric.mem_ball_self one_pos⟩ = StableMappingClass.Moduli.torusClass τ ![0] ∧
        CountsPoint (fun b => e.symm (φ b)) 2 (M.integral 1 1) := by
  obtain ⟨e, -, -, -, -, -, hint, -⟩ := h
  obtain ⟨φ, C, hφ, hτ, hC⟩ :=
    StableNodalCurve.DeligneMumfordSanity.exists_isLocalFamily_tori h₀ hgen
  exact ⟨e 1 1, φ, hφ.1, hτ, hC ⟨0, Metric.mem_ball_self one_pos⟩ ▸
    (hint 1 1 (by norm_num)).2 φ C hφ⟩

/-- Value. `∫_{M̄_{1,1}} ψ_1 = 1/24`: the integral is that over the orbifold, in which a generic
torus counts one half. -/
theorem integral_psiClass_torus (h : M.IsDeligneMumford) :
    M.integral 1 1 (M.psiClass (0 : Fin 1)) = 1 / 24 :=
  GromovWitten.integral_psiClass_of_isDeligneMumford h

/-- **Example.** The moduli spaces of stable curves, with orbifold integration, are such data. -/
theorem exists_isDeligneMumford : ∃ M : ModuliIntersectionData.{1}, M.IsDeligneMumford :=
  StableMappingClass.Moduli.exists_moduliIntersectionData_isDeligneMumford

end ModuliIntersectionData.DeligneMumfordSanity

end
