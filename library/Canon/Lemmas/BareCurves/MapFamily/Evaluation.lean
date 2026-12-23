/-
The values of the maps of a smooth family at finitely many points are coordinates of the family.
-/
import Canon.Lemmas.BareCurves.Linear.Leibniz
import Canon.Lemmas.BareCurves.Linear.SheetForms
import Canon.Lemmas.BareCurves.Slice.Exact

/-!
# Values of the maps of a smooth family

If the linearised equation of a holomorphic map has exactly one solution that vanishes at given
points, then so have the equations of the near maps, and the values at the points are coordinates of
the family of all near maps.

## Main results

* `BareCurves.IsSolutionFamily.eventually_isExactAt`: the linearised equations of the near maps.
* `BareCurves.IsSolutionFamily.exists_apply_eq`: there is a map with given values.
* `BareCurves.IsSolutionFamily.exists_eq_of_apply_eq`: there is only one.
-/

open Filter Function Manifold Metric Set SkeinCount Topology
open scoped ContDiff

noncomputable section

namespace BareCurves

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {X : Type} [TopologicalSpace X]
  [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X] {S : Type} [TopologicalSpace S]
  [ChartedSpace (EuclideanHalfSpace 2) S] [BorderedRiemannSurface S] {P Y V : Type}
  [NormedAddCommGroup P] [NormedSpace ℝ P] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  [NormedAddCommGroup V] [NormedSpace ℝ V]

variable (E) in
/-- The derivatives of the values at the points of `A` along a family of maps. -/
def valueDeriv (w : P × V → S → X) (A : Set S) (x : P × V) : V →L[ℝ] A → E :=
  ContinuousLinearMap.pi fun p => ContinuousLinearMap.comp
    (mfderiv 𝓘(ℝ, P × V) 𝓘(ℝ, E) (fun x => w x p) x : P × V →L[ℝ] E)
    (ContinuousLinearMap.inr ℝ P V)

section Linear

variable {J' : P × Y → S → EndoField E X}
  {j : P × Y → S → EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)} {q : P × Y} {w : S → X}
  {ξ ξ' : S → E}

omit [BorderedRiemannSurface S] in
/-- The linearised equation is linear. -/
theorem mapVariation_sub (hξ : IsSmoothAlong w ξ) (hξ' : IsSmoothAlong w ξ') (c c' : P × Y) (p : S)
    (v : EuclideanSpace ℝ (Fin 2)) : mapVariation J' j q w (c - c') (ξ - ξ') p v =
      mapVariation J' j q w c ξ p v - mapVariation J' j q w c' ξ' p v := by
  have h1 := (show IsSmoothAlong w ((-1 : ℝ) • ξ') from contMDiff_field_smul (-1) hξ').of_le
    (m := 1) (by simp) p
  have h2 : ξ - ξ' = ξ + (-1 : ℝ) • ξ' := by rw [neg_one_smul, sub_eq_add_neg]
  simp only [mapVariation, h2, map_sub, variation_add ((hξ.of_le (by simp)) p) h1,
    variation_smul ((hξ'.of_le (by simp)) p)]
  module

end Linear

variable {L : Set X} {T : X → Set E} {J' : P × Y → S → EndoField E X}
  {j : P × Y → S → EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)} {u : S → X} {r : ℝ}
  {y : P × V → Y} {w : P × V → S → X} {A : Set S} {x : P × V}

omit [IsManifold 𝓘(ℝ, E) ∞ X] in
/-- The tangent vectors of a flat set are subspaces. -/
theorem IsFlatSet.exists_submodule (hL : IsFlatSet L T) {z : X} (hz : z ∈ L) :
    ∃ W : Submodule ℝ E, ∀ e, e ∈ T z ↔ e ∈ W := by
  obtain ⟨c, -, -, W, hW⟩ := hL z hz
  exact ⟨W.comap (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) c z : E →L[ℝ] E).toLinearMap, hW.self_of_nhds.2 hz⟩

omit [BorderedRiemannSurface S] in
/-- Differences of fields with the boundary condition. -/
theorem sub_mem_borderedFields (hL : IsFlatSet L T) {v : S → X}
    (hv : MapsTo v ((𝓡∂ 2).boundary S) L) {ξ ξ' : S → E} (hξ : ξ ∈ borderedFields T v)
    (hξ' : ξ' ∈ borderedFields T v) : ξ - ξ' ∈ borderedFields T v := by
  refine ⟨?_, fun p hp => ?_⟩
  · have h1 := contMDiff_field_add hξ.1 (contMDiff_field_smul (-1) hξ'.1)
    simpa [IsSmoothAlong, sub_eq_add_neg] using h1
  · obtain ⟨W, hW⟩ := hL.exists_submodule (hv hp)
    exact (hW _).2 (W.sub_mem ((hW _).1 (hξ.2 p hp)) ((hW _).1 (hξ'.2 p hp)))

/-- There are fields with given values at finitely many inner points. -/
private theorem exists_mem_borderedFields [CompactSpace S] (hL : IsFlatSet L T)
    {v : S → X} (hv : ContMDiff (𝓡∂ 2) 𝓘(ℝ, E) ∞ v) (hb : MapsTo v ((𝓡∂ 2).boundary S) L)
    (hA : A.Finite) (hA' : A ⊆ (𝓡∂ 2).interior S) {p : S} (hp : p ∈ A) (e : E) :
    ∃ ξ ∈ borderedFields T v, ξ p = e ∧ ∀ q ∈ A, q ≠ p → ξ q = 0 := by
  obtain ⟨ξ, hξ, hξp⟩ := exists_isSmoothAlong hv p e
  obtain ⟨f, hf0, hf1, -⟩ := exists_contMDiffMap_zero_one_of_isClosed (n := ⊤) (𝓡∂ 2)
    (s := (𝓡∂ 2).boundary S ∪ (A \ {p})) (t := {p}) (((𝓡∂ 2).isClosed_boundary (n := ∞)
      (by simp)).union (hA.subset sdiff_subset).isClosed) isClosed_singleton
        (disjoint_singleton_right.2 (by
          rintro (h | h)
          · exact (𝓡∂ 2).disjoint_interior_boundary.le_bot ⟨hA' hp, h⟩
          · exact h.2 rfl))
  refine ⟨fun q => f q • ξ q, ⟨isSmoothAlong_smul f.contMDiff hξ, fun q hq => ?_⟩, ?_,
    fun q hq hqp => ?_⟩
  · obtain ⟨W, hW⟩ := hL.exists_submodule (hb hq)
    have h1 : f q = 0 := hf0 (mem_union_left _ hq)
    beta_reduce
    rw [h1, zero_smul]
    exact (hW 0).2 W.zero_mem
  · have h1 : f p = 1 := hf1 rfl
    beta_reduce
    rw [h1, one_smul, hξp.self_of_nhds, tangentCoordChange_self (mem_extChartAt_source _)]
  · have h1 : f q = 0 := hf0 (mem_union_right _ ⟨hq, hqp⟩)
    beta_reduce
    rw [h1, zero_smul]

namespace IsSolutionFamily

variable (h : IsSolutionFamily L T J' j u r y w) (hL : IsFlatSet L T)
include h hL

/-- If the values at the points of `A` are coordinates to first order, the linearised equation has
exactly one solution that vanishes there. -/
theorem isExactAt_of_bijective (hx : x ∈ ball 0 r) (hA : Bijective (valueDeriv E w A x)) :
    IsExactAt T J' j A (x.1, y x) (w x) := by
  intro f hf hf'
  have hb := (h.isMapSolution x hx).mapsTo
  obtain ⟨c, ξ, hξ, hξf⟩ := h.isOntoAt x hx f hf hf'
  obtain ⟨a, ha⟩ := hA.2 fun p => ξ p
  let d (a : V) (p : S) : E := mfderiv 𝓘(ℝ, P × V) 𝓘(ℝ, E) (fun x => w x p) x (0, a)
  obtain ⟨h1, h2⟩ : d a ∈ borderedFields T (w x) ∧ ∀ p v,
    mapVariation J' j (x.1, y x) (w x) (0, fderiv ℝ y x (0, a)) (d a) p v = 0 :=
      h.isTangent x hx (0, a)
  have h3 := sub_mem_borderedFields hL hb hξ h1
  have h4 (p : S) (v : EuclideanSpace ℝ (Fin 2)) : mapVariation J' j (x.1, y x) (w x)
      (0, c - fderiv ℝ y x (0, a)) (ξ - d a) p v = f p v := by
    have h5 := mapVariation_sub (J' := J') (j := j) (q := (x.1, y x)) hξ.1 h1.1 (0, c)
      (0, fderiv ℝ y x (0, a)) p v
    rwa [hξf, h2, sub_zero, Prod.mk_sub_mk, sub_zero] at h5
  have h5 (p : S) (hp : p ∈ A) : (ξ - d a) p = 0 := sub_eq_zero.2 (congrFun ha ⟨p, hp⟩).symm
  refine ⟨(_, _), ⟨h3, h5, h4⟩, ?_⟩
  rintro ⟨c', ξ'⟩ ⟨h6, h7, h8⟩
  obtain ⟨a', ⟨h9, h10⟩, -⟩ := h.existsUnique_tangent x hx 0 (c' - (c - fderiv ℝ y x (0, a))) _
    (sub_mem_borderedFields hL hb h6 h3) fun p v => by
      have h9 := mapVariation_sub (J' := J') (j := j) (q := (x.1, y x)) h6.1 h3.1 (0, c')
        (0, c - fderiv ℝ y x (0, a)) p v
      rwa [h8, h4, sub_self, Prod.mk_sub_mk, sub_zero] at h9
  obtain rfl : a' = 0 := hA.1 (funext fun p => (h10 p).symm.trans (by
    rw [Pi.sub_apply, h5 p p.2, h7 p p.2, sub_zero, map_zero]
    rfl))
  rw [Prod.mk_zero_zero, map_zero] at h9
  have h11 : ξ' = ξ - d a := funext fun p => sub_eq_zero.1 ((h10 p).trans (map_zero _))
  rw [sub_eq_zero.1 h9.symm, h11]

/-- If the linearised equation has exactly one solution that vanishes at the points of `A`, the
values at these points are coordinates to first order. -/
theorem bijective_of_isExactAt [CompactSpace S] (hA : A.Finite)
    (hA' : A ⊆ (𝓡∂ 2).interior S) (hJ : IsSheetFamily J' 0 u) (hj : ∀ p, j 0 p = turn)
    (h0 : IsExactAt T J' j A 0 u) : Bijective (valueDeriv E w A 0) := by
  have hx : (0 : P × V) ∈ ball 0 r := mem_ball_self h.pos
  have hu := h.isMapSolution 0 hx
  have hd := h.isTangent 0 hx
  have hd' := h.existsUnique_tangent 0 hx
  rw [h.apply_zero.1, h.apply_zero.2] at hu hd hd'
  change IsMapSolution L (J' 0) (j 0) u at hu
  change ∀ b : P × V, _ ∧ ∀ p v, mapVariation J' j 0 u _ _ p v = 0 at hd
  change ∀ e c, ∀ ξ ∈ borderedFields T u, (∀ p v, mapVariation J' j 0 u _ _ p v = 0) → _ at hd'
  have hz {ξ : S → E} (hξ : ξ ∈ borderedFields T u) : (0 : S → E) ∈ borderedFields T u ∧
      ∀ p v, mapVariation J' j 0 u 0 0 p v = 0 := by
    refine ⟨sub_self ξ ▸ sub_mem_borderedFields hL hu.mapsTo hξ hξ, fun p v => ?_⟩
    have h1 := mapVariation_sub (J' := J') (j := j) (q := 0) hξ.1 hξ.1 0 0 p v
    rwa [sub_self, sub_self, sub_self] at h1
  refine ⟨(injective_iff_map_eq_zero _).2 fun a ha => ?_, fun v => ?_⟩
  · obtain ⟨h1, h2⟩ := hd (0, a)
    obtain ⟨h3, h4⟩ := hz h1
    obtain ⟨z, -, hz⟩ := h0 0 (contMDiff_field_zero (hu.contMDiff.comp (Bundle.contMDiff_proj _)))
      fun p v => by simp
    have h5 := (hz (_, _) ⟨h1, fun p hp => congrFun ha ⟨p, hp⟩, h2⟩).trans
      (hz (0, 0) ⟨h3, fun _ _ => rfl, h4⟩).symm
    obtain ⟨b, -, hb⟩ := hd' 0 0 0 h3 h4
    refine (hb a ⟨congrArg Prod.fst h5, fun p => ?_⟩).trans (hb 0 ⟨?_, fun p => ?_⟩).symm
    · exact (congrFun (congrArg Prod.snd h5) p).symm
    · rw [Prod.mk_zero_zero, map_zero]
    · exact (map_zero _).symm
  · classical
    have := hA.fintype
    have h1 (p : A) (e : E) : Pi.single p e ∈ (valueDeriv E w A 0).range := by
      obtain ⟨ξ, hξ, hξp, hξA⟩ := exists_mem_borderedFields hL hu.contMDiff hu.mapsTo hA hA' p.2 e
      have h2 (p : S) : IsAlmostComplexStructure (J' 0 p) :=
        let ⟨_, hO, h, _⟩ := hJ.1 p
        h 0 (mem_of_mem_nhds hO)
      have h3 (p v) : mapVariation J' j 0 u (0, 0) ξ p v =
          linearisedEquation (J' 0 p) u ξ p v := by
        rw [linearisedEquation_apply, ← hj p]
        exact (congrArg (_ + ·) (map_zero _)).trans (add_zero _)
      have h4 (p : S) (v) : curveDeriv (E := E) u p (turn v) =
          structureAt (J' 0 p) (u p) (curveDeriv u p v) := hj p ▸ hu.isHolomorphic p v
      obtain ⟨x, ⟨h5, h6, h7⟩, -⟩ := h0 (fun p => linearisedEquation (J' 0 p) u ξ p)
        (contMDiff_linearisedEquation_sheets h2 (fun p => (Continuous.prodMk_right
          (0 : P × Y)).continuousAt.eventually (hJ.2 p)) hu.contMDiff h4 hξ.1) fun p v => by
            rw [hj p]
            exact linearisedEquation_turn (h2 p) (h4 p) v
      obtain ⟨a, ⟨-, ha⟩, -⟩ := hd' 0 (0 - x.1) _ (sub_mem_borderedFields hL hu.mapsTo hξ h5)
        fun p v => by
          have h8 := mapVariation_sub (J' := J') (j := j) (q := 0) hξ.1 h5.1 (0, 0) (0, x.1) p v
          rwa [h3, h7, sub_self, Prod.mk_sub_mk, sub_zero] at h8
      refine ⟨a, funext fun q => (ha q).symm.trans ?_⟩
      rw [Pi.sub_apply, h6 q q.2, sub_zero]
      rcases eq_or_ne q p with rfl | hq
      · rw [hξp, Pi.single_eq_same]
      · rw [Pi.single_eq_of_ne hq, hξA q q.2 fun h => hq (Subtype.ext h)]
    rw [← Finset.univ_sum_single v]
    exact Submodule.sum_mem _ fun p _ => h1 p (v p)

end IsSolutionFamily

section Chart

/-- A function with a bijective derivative in the second variable is a chart with parameters. -/
private theorem exists_chart {Z W F : Type} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    [CompleteSpace Z] [NormedAddCommGroup W] [NormedSpace ℝ W] [CompleteSpace W]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F] {Φ : Z × W → F} {z : Z × W}
    (hΦ : ContDiffAt ℝ ∞ Φ z) (hb : Bijective ((fderiv ℝ Φ z).comp (.inr ℝ Z W))) :
    ∃ e : OpenPartialHomeomorph (Z × W) (Z × F), z ∈ e.source ∧ ∀ x, e x = (x.1, Φ x) := by
  let l := ContinuousLinearEquiv.ofBijective ((fderiv ℝ Φ z).comp (.inr ℝ Z W))
    (LinearMap.ker_eq_bot.2 hb.1) (LinearMap.range_eq_top.2 hb.2)
  have h1 : HasFDerivAt (fun x : Z × W => (x.1, Φ x)) (((ContinuousLinearEquiv.refl ℝ Z).skewProd l
      ((fderiv ℝ Φ z).comp (.inl ℝ Z W)) : (Z × W) ≃L[ℝ] Z × F) : Z × W →L[ℝ] Z × F) z := by
    refine (hasFDerivAt_fst.prodMk (hΦ.differentiableAt (by simp)).hasFDerivAt).congr_fderiv ?_
    refine ContinuousLinearMap.ext fun x => Prod.ext rfl ?_
    have h1 := (fderiv ℝ Φ z).map_add (0, x.2) (x.1, 0)
    rwa [Prod.mk_add_mk, add_zero, zero_add] at h1
  exact ⟨ContDiffAt.toOpenPartialHomeomorph _ (contDiffAt_fst.prodMk hΦ) h1 (by simp),
    ContDiffAt.mem_toOpenPartialHomeomorph_source _ h1 (by simp), fun _ => rfl⟩

/-- The values of the maps in charts, at points given in charts. -/
private def chartValue (u : S → X) (w : P × V → S → X) (A : Set S)
    (z : (P × (A → EuclideanSpace ℝ (Fin 2))) × V) (p : A) : E :=
  extChartAt 𝓘(ℝ, E) (u p) (w (z.1.1, z.2) ((extChartAt (𝓡∂ 2) (p : S)).symm (z.1.2 p)))

omit [IsManifold 𝓘(ℝ, E) ∞ X] in
/-- The values at points given in charts depend smoothly on all parameters. -/
private theorem contMDiffAt_value [Fintype A] (hA' : A ⊆ (𝓡∂ 2).interior S) (p : A)
    (hw : ContMDiffAt (𝓘(ℝ, P × V).prod (𝓡∂ 2)) 𝓘(ℝ, E) ∞ (fun x : (P × V) × S => w x.1 x.2)
      (x, (p : S))) : ContMDiffAt 𝓘(ℝ, (P × (A → EuclideanSpace ℝ (Fin 2))) × V) 𝓘(ℝ, E) ∞
        (fun z : (P × (A → EuclideanSpace ℝ (Fin 2))) × V =>
          w (z.1.1, z.2) ((extChartAt (𝓡∂ 2) (p : S)).symm (z.1.2 p)))
        ((x.1, fun p => extChartAt (𝓡∂ 2) (p : S) p), x.2) := by
  set z : (P × (A → EuclideanSpace ℝ (Fin 2))) × V :=
    ((x.1, fun p => extChartAt (𝓡∂ 2) (p : S) p), x.2)
  have h1 : ContMDiffAt 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (𝓡∂ 2) ∞ (extChartAt (𝓡∂ 2) (p : S)).symm
      (z.1.2 p) := (contMDiffOn_extChartAt_symm (p : S)).contMDiffAt
    (mem_interior_iff_mem_nhds.1 (ModelWithCorners.isInteriorPoint_iff.1 (hA' p.2)))
  have h2 : ContMDiffAt 𝓘(ℝ, (P × (A → EuclideanSpace ℝ (Fin 2))) × V)
      (𝓘(ℝ, P × V).prod (𝓡∂ 2)) ∞ (fun z : (P × (A → EuclideanSpace ℝ (Fin 2))) × V =>
        ((z.1.1, z.2), (extChartAt (𝓡∂ 2) (p : S)).symm (z.1.2 p))) z :=
    (contDiffAt_fst.fst.prodMk contDiffAt_snd).contMDiffAt.prodMk (h1.comp z
      (((contDiff_apply ℝ (EuclideanSpace ℝ (Fin 2)) p).contDiffAt.comp z
        contDiffAt_fst.snd)).contMDiffAt)
  exact ContMDiffAt.comp_of_eq hw h2 (congrArg (Prod.mk x)
    ((extChartAt (𝓡∂ 2) (p : S)).left_inv (mem_extChartAt_source _)))

/-- The values in charts depend smoothly on all parameters. -/
private theorem chartValue_smooth [Fintype A] (hA' : A ⊆ (𝓡∂ 2).interior S)
    (hw : ∀ p, ContMDiffAt (𝓘(ℝ, P × V).prod (𝓡∂ 2)) 𝓘(ℝ, E) ∞
      (fun x : (P × V) × S => w x.1 x.2) (x, p))
    (hu : ∀ p ∈ A, w x p ∈ (chartAt E (u p)).source) :
    ContDiffAt ℝ ∞ (chartValue (E := E) u w A) ((x.1, fun p => extChartAt (𝓡∂ 2) (p : S) p), x.2) ∧
      (Bijective ((fderiv ℝ (chartValue (E := E) u w A)
        ((x.1, fun p => extChartAt (𝓡∂ 2) (p : S) p), x.2)).comp (.inr ℝ _ V)) ↔
          Bijective (valueDeriv E w A x)) := by
  set z : (P × (A → EuclideanSpace ℝ (Fin 2))) × V :=
    ((x.1, fun p => extChartAt (𝓡∂ 2) (p : S) p), x.2) with hz
  have h1 : ContDiffAt ℝ ∞ (chartValue (E := E) u w A) z :=
    contDiffAt_pi.2 fun p => ContMDiffAt.contDiffAt (ContMDiffAt.comp_of_eq
      (contMDiffAt_extChartAt' (hu p p.2)) (contMDiffAt_value hA' p (hw p)) (congrArg (w x)
        ((extChartAt (𝓡∂ 2) (p : S)).left_inv (mem_extChartAt_source _))))
  let l (p : A) : E →L[ℝ] E := mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (extChartAt 𝓘(ℝ, E) (u p)) (w x p)
  have hl (p : A) : Bijective (l p) := by
    obtain ⟨e, he⟩ := isInvertible_mfderiv_extChartAt (I := 𝓘(ℝ, E)) (x := u p) (y := w x p)
      (by rw [extChartAt_source]; exact hu p p.2)
    exact (congrArg (fun l : E →L[ℝ] E => Bijective l) he).mp e.bijective
  have h2 : ⇑((fderiv ℝ (chartValue (E := E) u w A) z).comp (.inr ℝ _ V)) =
      Pi.map (fun p => ⇑(l p)) ∘ valueDeriv E w A x := funext fun a => funext fun p => by
    have h2 : HasFDerivAt (fun v => chartValue (E := E) u w A (z.1, v) p) ((ContinuousLinearMap.proj
        p).comp ((fderiv ℝ (chartValue (E := E) u w A) z).comp (.inr ℝ _ V))) x.2 :=
      hasFDerivAt_pi'.1 ((h1.differentiableAt (by simp)).hasFDerivAt.comp x.2
        (hasFDerivAt_prodMk_right z.1 x.2)) p
    have h3 : MDifferentiableAt 𝓘(ℝ, P × V) 𝓘(ℝ, E) (fun x => w x p) x :=
      (ContMDiffAt.comp x (hw p) (contMDiffAt_id.prodMk contMDiffAt_const)).mdifferentiableAt
        (by simp)
    have h4 : HasMFDerivAt 𝓘(ℝ, V) 𝓘(ℝ, P × V) (fun v => (x.1, v)) x.2
        (ContinuousLinearMap.inr ℝ P V) := (hasFDerivAt_prodMk_right x.1 x.2).hasMFDerivAt
    have h4 := HasMFDerivAt.comp x.2 (mdifferentiableAt_extChartAt (I := 𝓘(ℝ, E))
      (hu p p.2)).hasMFDerivAt (HasMFDerivAt.comp x.2 h3.hasMFDerivAt h4)
    have h5 : (fun v => chartValue (E := E) u w A (z.1, v) p) =
        fun v => extChartAt 𝓘(ℝ, E) (u p) (w (x.1, v) p) := funext fun v => by
      simp only [chartValue, hz, (extChartAt (𝓡∂ 2) (p : S)).left_inv (mem_extChartAt_source _)]
    rw [h5] at h2
    exact congrArg (fun l : V →L[ℝ] E => l a) (hasMFDerivAt_unique h2.hasMFDerivAt h4)
  rw [h2]
  exact ⟨h1, (Bijective.piMap hl).of_comp_iff' _⟩

namespace IsSolutionFamily

variable (h : IsSolutionFamily L T J' j u r y w)
include h

/-- The hypotheses of `chartValue_smooth` at points near zero. -/
private theorem eventually_smooth (hA : A.Finite) : ∀ᶠ x in 𝓝 (0 : P × V), x ∈ ball 0 r ∧
    (∀ p, ContMDiffAt (𝓘(ℝ, P × V).prod (𝓡∂ 2)) 𝓘(ℝ, E) ∞ (fun x : (P × V) × S => w x.1 x.2)
      (x, p)) ∧ ∀ p ∈ A, w x p ∈ (chartAt E (u p)).source := by
  have h1 (x) (hx : x ∈ ball (0 : P × V) r) (p : S) : ContMDiffAt (𝓘(ℝ, P × V).prod (𝓡∂ 2)) 𝓘(ℝ, E)
      ∞ (fun x : (P × V) × S => w x.1 x.2) (x, p) :=
    h.contMDiffOn.contMDiffAt (prod_mem_nhds (isOpen_ball.mem_nhds hx) univ_mem)
  have h2 : ∀ᶠ x in 𝓝 (0 : P × V), ∀ p ∈ A, w x p ∈ (chartAt E (u p)).source := by
    refine (eventually_all_finite hA).2 fun p _ => ?_
    have h3 : ContinuousAt (fun x => w x p) 0 := ContinuousAt.comp (f := fun x : P × V => (x, p))
      (h1 0 (mem_ball_self h.pos) p).continuousAt (by fun_prop)
    exact h3.preimage_mem_nhds ((chartAt E (u p)).open_source.mem_nhds
      (by rw [h.apply_zero.2]; exact mem_chart_source E (u p)))
  filter_upwards [ball_mem_nhds 0 h.pos, h2] with x hx h2
  exact ⟨hx, h1 x hx, h2⟩

variable [CompactSpace S] [FiniteDimensional ℝ E] [FiniteDimensional ℝ V] (hL : IsFlatSet L T)
  (hJ : IsSheetFamily J' 0 u) (hj : ∀ p, j 0 p = turn) (hA : A.Finite)
  (hA' : A ⊆ (𝓡∂ 2).interior S) (h0 : IsExactAt T J' j A 0 u)
include hL hJ hj hA hA' h0

/-- **The linearised equations of the near maps** also have exactly one solution that vanishes at
the points of `A`. -/
theorem eventually_isExactAt :
    ∀ᶠ x in 𝓝 (0 : P × V), IsExactAt T J' j A (x.1, y x) (w x) := by
  have := hA.fintype
  have h1 := h.eventually_smooth hA
  obtain ⟨-, h2, h3⟩ := h1.self_of_nhds
  obtain ⟨h4, h5⟩ := chartValue_smooth hA' h2 h3
  have h6 := h5.2 (h.bijective_of_isExactAt hL hA hA' hJ hj h0)
  let s (p : A) := extChartAt (𝓡∂ 2) (p : S) p
  have h7 : ContinuousAt (fun x : P × V => (fderiv ℝ (chartValue (E := E) u w A)
      ((x.1, s), x.2)).comp (.inr ℝ (P × (A → EuclideanSpace ℝ (Fin 2))) V)) 0 := by
    have h8 : ContinuousAt (fun x : P × V => fderiv ℝ (chartValue (E := E) u w A)
        ((x.1, s), x.2)) 0 := ContinuousAt.comp (f := fun x : P × V => ((x.1, s), x.2))
      (h4.continuousAt_fderiv (by simp)) (by fun_prop)
    exact h8.clm_comp continuousAt_const
  let l := ContinuousLinearEquiv.ofBijective _ (LinearMap.ker_eq_bot.2 h6.1)
    (LinearMap.range_eq_top.2 h6.2)
  filter_upwards [h1, h7.preimage_mem_nhds l.nhds] with x ⟨hx, h8, h9⟩ ⟨l', hl'⟩
  refine h.isExactAt_of_bijective hL hx ((chartValue_smooth hA' h8 h9).2.1 ?_)
  exact (congrArg (fun l : V →L[ℝ] A → E => Bijective l) hl').mp l'.bijective

variable [CompleteSpace P]

/-- **There is a map with given values** near those of the given map. -/
theorem exists_apply_eq {O : Set (P × V)} (hO : O ∈ 𝓝 0) :
    ∃ O' ∈ 𝓝 (0 : P), ∃ D ∈ 𝓝ˢ (diagonal S), ∀ e ∈ O', ∀ t : S → S, (∀ p ∈ A, (p, t p) ∈ D) →
      ∃ a, (e, a) ∈ O ∧ ∀ p ∈ A, w (e, a) (t p) = u p := by
  have := hA.fintype
  obtain ⟨-, h2, h3⟩ := (h.eventually_smooth hA).self_of_nhds
  obtain ⟨h4, h5⟩ := chartValue_smooth hA' h2 h3
  obtain ⟨e, he, he'⟩ := exists_chart h4 (h5.2 (h.bijective_of_isExactAt hL hA hA' hJ hj h0))
  let s (p : A) := extChartAt (𝓡∂ 2) (p : S) p
  let W (z : (P × (A → EuclideanSpace ℝ (Fin 2))) × V) (p : A) : X :=
    w (z.1.1, z.2) ((extChartAt (𝓡∂ 2) (p : S)).symm (z.1.2 p))
  have h6 : ∀ᶠ z in 𝓝 (((0 : P), s), (0 : V)), (z.1.1, z.2) ∈ O ∧
      ∀ p : A, W z p ∈ (extChartAt 𝓘(ℝ, E) (u p)).source := by
    refine Eventually.and ?_ (eventually_all.2 fun p => ?_)
    · have h7 : Continuous fun z : (P × (A → EuclideanSpace ℝ (Fin 2))) × V => (z.1.1, z.2) := by
        fun_prop
      exact h7.continuousAt.preimage_mem_nhds hO
    · refine (contMDiffAt_value hA' p (h2 p)).continuousAt.preimage_mem_nhds
        ((isOpen_extChartAt_source (u p)).mem_nhds ?_)
      rw [(extChartAt (𝓡∂ 2) (p : S)).left_inv (mem_extChartAt_source _), extChartAt_source]
      exact h3 p p.2
  have h7 := e.image_mem_nhds he h6
  have h8 : ContinuousAt (fun x : P × (A → S) => ((x.1, fun p : A =>
      extChartAt (𝓡∂ 2) (p : S) (x.2 p)), fun p : A => extChartAt 𝓘(ℝ, E) (u p) (u p)))
        (0, fun p => p) := by
    refine (continuousAt_fst.prodMk (continuousAt_pi.2 fun p => ?_)).prodMk continuousAt_const
    exact ContinuousAt.comp (f := fun x : P × (A → S) => x.2 p) (continuousAt_extChartAt (p : S))
      (by fun_prop)
  have h9 : e (((0 : P), s), (0 : V)) = ((0, s), fun p : A => extChartAt 𝓘(ℝ, E) (u p) (u p)) := by
    rw [he']
    refine Prod.ext rfl (funext fun p => ?_)
    simp only [chartValue, s, (extChartAt (𝓡∂ 2) (p : S)).left_inv (mem_extChartAt_source _)]
    exact congrArg (fun u' => extChartAt 𝓘(ℝ, E) (u p) (u' p)) h.apply_zero.2
  obtain ⟨O', hO', U, hU, hOU⟩ := mem_nhds_prod_iff.1
    (h8.preimage_mem_nhds (h9 ▸ h7 : e '' _ ∈ 𝓝 ((0, s), _)))
  have h10 : {t : A → S | ∀ p : A, t p ∈ (extChartAt (𝓡∂ 2) (p : S)).source} ∈
      𝓝 fun p : A => (p : S) := eventually_all.2 fun p =>
    (continuous_apply p).continuousAt.preimage_mem_nhds (extChartAt_source_mem_nhds (p : S))
  have h10 := inter_mem hU h10
  rw [nhds_pi, mem_pi'] at h10
  obtain ⟨I, N, hN, hNU⟩ := h10
  refine ⟨O', hO', {x | ∀ p : A, x.1 = p → x.2 ∈ N p}, ?_, fun ε hε t ht => ?_⟩
  · refine eventually_all.2 fun p => mem_nhdsSet_iff_forall.2 ?_
    rintro ⟨q, q'⟩ (rfl : q = q')
    rcases eq_or_ne q p with rfl | hq
    · filter_upwards [continuousAt_snd.preimage_mem_nhds (hN p)] with x hx _ using hx
    · filter_upwards [continuousAt_fst.preimage_mem_nhds (isOpen_ne.mem_nhds hq)] with x hx h
      exact absurd h hx
  · obtain ⟨h11, h12⟩ := hNU (a := fun p : A => t p) fun p _ => ht p p.2 p rfl
    obtain ⟨⟨⟨ε', s'⟩, a⟩, ⟨h13, h14⟩, h15⟩ := hOU (mk_mem_prod hε h11)
    rw [he'] at h15
    obtain rfl : ε' = ε := congrArg (fun z => z.1.1) h15
    obtain rfl : s' = fun p : A => extChartAt (𝓡∂ 2) (p : S) (t p) := congrArg (fun z => z.1.2) h15
    refine ⟨a, h13, fun p hp => (extChartAt 𝓘(ℝ, E) (u p)).injOn ?_ (mem_extChartAt_source _) ?_⟩
    · exact (congrArg (fun q => w (ε', a) q ∈ (extChartAt 𝓘(ℝ, E) (u p)).source)
        ((extChartAt (𝓡∂ 2) p).left_inv (h12 ⟨p, hp⟩))).mp (h14 ⟨p, hp⟩)
    · exact (congrArg (fun q => extChartAt 𝓘(ℝ, E) (u p) (w (ε', a) q))
        ((extChartAt (𝓡∂ 2) p).left_inv (h12 ⟨p, hp⟩))).symm.trans
          (congrFun (congrArg Prod.snd h15) ⟨p, hp⟩)

/-- **There is only one map with given values.** -/
theorem exists_eq_of_apply_eq : ∃ O ∈ 𝓝 (0 : P × V), ∀ x ∈ O, ∀ x' ∈ O, x.1 = x'.1 →
    (∀ p ∈ A, w x p = w x' p) → x = x' := by
  have := hA.fintype
  obtain ⟨-, h2, h3⟩ := (h.eventually_smooth hA).self_of_nhds
  obtain ⟨h4, h5⟩ := chartValue_smooth hA' h2 h3
  obtain ⟨e, he, he'⟩ := exists_chart h4 (h5.2 (h.bijective_of_isExactAt hL hA hA' hJ hj h0))
  let s (p : A) := extChartAt (𝓡∂ 2) (p : S) p
  have h6 : Continuous fun x : P × V => ((x.1, s), x.2) := by fun_prop
  refine ⟨_, h6.continuousAt.preimage_mem_nhds (e.open_source.mem_nhds he),
    fun x hx x' hx' h7 h8 => Prod.ext h7 ?_⟩
  refine congrArg (fun z : (P × (A → EuclideanSpace ℝ (Fin 2))) × V => z.2) (e.injOn hx hx' ?_)
  rw [he', he']
  refine Prod.ext (congrArg (fun e => (e, s)) h7) (funext fun p => ?_)
  simp only [chartValue, s, (extChartAt (𝓡∂ 2) (p : S)).left_inv (mem_extChartAt_source _)]
  exact congrArg _ (h8 p p.2)

end IsSolutionFamily

end Chart

end BareCurves
