/-
How the equation of holomorphic curves varies along families of curves.
-/
import Canon.Lemmas.BareCurves.Linear.FamilyEquation

/-!
# Variations of families of curves

The linearised equation is the derivative of `du a + J (du b)` for `b = i a`.  Here are its
properties for other pairs `a`, `b` of tangent vectors, at single points and for families of curves
and of almost complex structures.

## Main results

* `BareCurves.contMDiffAt_of_curveDeriv`: tangent vectors of immersed surfaces are smooth when their
  images are.
* `BareCurves.contMDiffAt_variation`: the derivatives are smooth.
* `BareCurves.variation_comp`: they do not depend on the parametrisation.
* `BareCurves.contMDiffAt_field_apply`: linear maps that carry smooth fields to smooth fields do so
  for fields over other manifolds.
-/

open Filter Manifold Set SkeinCount Topology
open scoped ContDiff

noncomputable section

namespace BareCurves

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {X : Type*} [TopologicalSpace X]
  [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X] {S : Type*} [TopologicalSpace S]
  [ChartedSpace (EuclideanHalfSpace 2) S]
  {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] {y : P → S → X}
  {G H Q : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] [TopologicalSpace H]
  {K : ModelWithCorners ℝ G H} [TopologicalSpace Q] [ChartedSpace H Q]
  {e : Q → P} {p : Q → S} {a b : Q → EuclideanSpace ℝ (Fin 2)} {q₁ : Q}

section Lifts

variable [IsManifold (𝓡∂ 2) ∞ S] [FiniteDimensional ℝ E] [IsManifold K ∞ Q]
  (hy : ContMDiffAt (𝓘(ℝ, P).prod (𝓡∂ 2)) 𝓘(ℝ, E) ∞ (fun r : P × S => y r.1 r.2) (e q₁, p q₁))
  (hi : Function.Injective (curveDeriv (E := E) (y (e q₁)) (p q₁)))
  (he : ContMDiffAt K 𝓘(ℝ, P) ∞ e q₁) (hp : ContMDiffAt K (𝓡∂ 2) ∞ p q₁)
include hy hi he hp

/-- The differentials of a smooth family of immersions have smooth left inverses in charts. -/
private theorem exists_leftInverse_curveDeriv :
    ∃ L : Q → E →L[ℝ] EuclideanSpace ℝ (Fin 2),
      ContMDiffAt K 𝓘(ℝ, E →L[ℝ] EuclideanSpace ℝ (Fin 2)) ∞ L q₁ ∧ ∀ᶠ q in 𝓝 q₁, ∀ a,
        L q (tangentCoordChange 𝓘(ℝ, E) (y (e q) (p q)) (y (e q₁) (p q₁)) (y (e q) (p q))
          (curveDeriv (E := E) (y (e q)) (p q) a)) =
            tangentCoordChange (𝓡∂ 2) (p q) (p q₁) (p q) a := by
  have hx := mem_extChartAt_source (I := 𝓘(ℝ, E)) (y (e q₁) (p q₁))
  have hp₁ := mem_extChartAt_source (I := 𝓡∂ 2) (p q₁)
  let T (q : Q) : E →L[ℝ] E := tangentCoordChange 𝓘(ℝ, E) (y (e q) (p q)) (y (e q₁) (p q₁))
    (y (e q) (p q))
  let M (q : Q) : EuclideanSpace ℝ (Fin 2) →L[ℝ] E := (T q).comp
    ((curveDeriv (E := E) (y (e q)) (p q)).comp (tangentCoordChange (𝓡∂ 2) (p q₁) (p q) (p q)))
  have hps := hp.continuousAt.preimage_mem_nhds (extChartAt_source_mem_nhds (I := 𝓡∂ 2) (p q₁))
  have hM : ContMDiffAt K 𝓘(ℝ, EuclideanSpace ℝ (Fin 2) →L[ℝ] E) ∞ M q₁ := by
    have h3 : ContMDiffAt (K.prod (𝓡∂ 2)) 𝓘(ℝ, E) ∞ (fun r : Q × S => y (e r.1) r.2) (q₁, p q₁) :=
      hy.comp (q₁, p q₁) ((he.comp (q₁, p q₁) contMDiffAt_fst).prodMk contMDiffAt_snd)
    refine (ContMDiffAt.mfderiv (fun q => y (e q)) p h3 hp (m := ∞)
      (by simp)).congr_of_eventuallyEq ?_
    filter_upwards [hps, (hy.comp q₁ (he.prodMk hp)).continuousAt.preimage_mem_nhds
      (extChartAt_source_mem_nhds (I := 𝓘(ℝ, E)) (y (e q₁) (p q₁)))] with q h4 h5
    exact (inTangentCoordinates_eq (I := 𝓡∂ 2) (I' := 𝓘(ℝ, E)) p (fun q => y (e q) (p q))
      (fun q => curveDeriv (E := E) (y (e q)) (p q)) (x₀ := q₁) (x := q)
        (extChartAt_source (I := 𝓡∂ 2) (p q₁) ▸ h4) (extChartAt_source (I := 𝓘(ℝ, E))
          (y (e q₁) (p q₁)) ▸ h5)).symm
  obtain ⟨Λ, hΛ⟩ :=
    (curveDeriv (E := E) (y (e q₁)) (p q₁)).toLinearMap.exists_leftInverse_of_injective
      (LinearMap.ker_eq_bot.2 hi)
  let A : E →L[ℝ] EuclideanSpace ℝ (Fin 2) := Λ.toContinuousLinearMap
  have hA : A.comp (M q₁) = ContinuousLinearEquiv.refl ℝ (EuclideanSpace ℝ (Fin 2)) := by
    refine ContinuousLinearMap.ext fun z => ?_
    simp only [M, T, ContinuousLinearMap.comp_apply, tangentCoordChange_self hp₁,
      tangentCoordChange_self hx]
    exact DFunLike.congr_fun hΛ z
  have hAM : ContMDiffAt K 𝓘(ℝ, EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)) ∞
      (fun q => A.comp (M q)) q₁ := contMDiffAt_const.clm_comp hM
  have hI : ContDiffAt ℝ ∞ ContinuousLinearMap.inverse (A.comp (M q₁)) := by
    rw [hA]
    exact contDiffAt_map_inverse (𝕜 := ℝ) (.refl ℝ (EuclideanSpace ℝ (Fin 2)))
  refine ⟨fun q => (A.comp (M q)).inverse.comp A,
    (hI.contMDiffAt.comp q₁ hAM).clm_comp contMDiffAt_const, ?_⟩
  have hu : ∀ᶠ q in 𝓝 q₁, (A.comp (M q)).IsInvertible :=
    hAM.continuousAt.eventually (show ∀ᶠ L in 𝓝 (A.comp (M q₁)), L.IsInvertible from
      hA ▸ ContinuousLinearEquiv.nhds (.refl ℝ (EuclideanSpace ℝ (Fin 2))))
  filter_upwards [hu, hps] with q h3 h4 a
  have h5 := mem_extChartAt_source (I := 𝓡∂ 2) (p q)
  have h6 : M q (tangentCoordChange (𝓡∂ 2) (p q) (p q₁) (p q) a) =
      T q (curveDeriv (E := E) (y (e q)) (p q) a) := by
    simp only [M, ContinuousLinearMap.comp_apply]
    rw [tangentCoordChange_comp ⟨⟨h5, h4⟩, h5⟩, tangentCoordChange_self h5]
  change (A.comp (M q)).inverse (A (T q (curveDeriv (E := E) (y (e q)) (p q) a))) = _
  rw [← h6]
  exact h3.inverse_apply_self _

/-- Maps near an immersion are immersions. -/
theorem eventually_injective_curveDeriv :
    ∀ᶠ q in 𝓝 q₁, Function.Injective (curveDeriv (E := E) (y (e q)) (p q)) := by
  obtain ⟨L, -, hL⟩ := exists_leftInverse_curveDeriv hy hi he hp
  filter_upwards [hL, hp.continuousAt.preimage_mem_nhds (extChartAt_source_mem_nhds (I := 𝓡∂ 2)
    (p q₁))] with q h1 h2 a b hab
  have h3 := mem_extChartAt_source (I := 𝓡∂ 2) (p q)
  have h4 := congrArg (tangentCoordChange (𝓡∂ 2) (p q₁) (p q) (p q))
    ((h1 a).symm.trans ((congrArg _ (congrArg _ hab)).trans (h1 b)))
  rwa [tangentCoordChange_comp ⟨⟨h3, h2⟩, h3⟩, tangentCoordChange_comp ⟨⟨h3, h2⟩, h3⟩,
    tangentCoordChange_self h3, tangentCoordChange_self h3] at h4

/-- Tangent vectors of immersed surfaces that depend smoothly on parameters in the target do so in
the surface. -/
theorem contMDiffAt_of_curveDeriv
    (ha : ContMDiffAt K 𝓘(ℝ, E).tangent ∞ (fun q => (⟨y (e q) (p q),
      curveDeriv (E := E) (y (e q)) (p q) (a q)⟩ : TangentBundle 𝓘(ℝ, E) X)) q₁) :
    ContMDiffAt K (𝓡∂ 2).tangent ∞ (fun q => (⟨p q, a q⟩ : TangentBundle (𝓡∂ 2) S)) q₁ := by
  obtain ⟨L, hL, hL'⟩ := exists_leftInverse_curveDeriv hy hi he hp
  exact Bundle.contMDiffAt_totalSpace.2 ⟨hp, (hL.clm_apply
    (contMDiffAt_field_iff.1 ha).2).congr_of_eventuallyEq (hL'.mono fun q hq => (hq (a q)).symm)⟩

end Lifts

/-- A smooth family of almost complex structures is smooth in charts. -/
theorem contDiffAt_structureInChart_family {x : X}
    {J' : P → ∀ x : X, TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x} {e₁ : P}
    (hJ : ContMDiffAt (𝓘(ℝ, P).prod 𝓘(ℝ, E)) (𝓘(ℝ, E).prod 𝓘(ℝ, E →L[ℝ] E)) ∞
      (fun q : P × X => Bundle.TotalSpace.mk'
        (E := fun x : X => TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x) (E →L[ℝ] E) q.2
        (J' q.1 q.2)) (e₁, x)) :
    ContDiffAt ℝ ∞ (fun q : P × E => structureInChart (J' q.1) x q.2)
      (e₁, extChartAt 𝓘(ℝ, E) x x) := by
  have h1 : ContMDiffAt (𝓘(ℝ, P).prod 𝓘(ℝ, E)) (𝓘(ℝ, P).prod 𝓘(ℝ, E)) ∞
      (fun q : P × E => (q.1, (extChartAt 𝓘(ℝ, E) x).symm q.2)) (e₁, extChartAt 𝓘(ℝ, E) x x) :=
    contMDiffAt_fst.prodMk (((contMDiffOn_extChartAt_symm (n := ∞) x).contMDiffAt
      (extChartAt_target_mem_nhds x)).comp (e₁, extChartAt 𝓘(ℝ, E) x x) contMDiffAt_snd)
  have h2 := ContMDiffAt.comp_of_eq ((contMDiffAt_hom_bundle _).1 hJ).2 h1
    (congrArg (Prod.mk e₁) (extChartAt_to_inv (I := 𝓘(ℝ, E)) x))
  rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod] at h2
  refine h2.contDiffAt.congr_of_eventuallyEq ?_
  have h3 : ContinuousAt (fun q : P × E => (extChartAt 𝓘(ℝ, E) x).symm q.2)
      (e₁, extChartAt 𝓘(ℝ, E) x x) :=
    ContinuousAt.comp (f := Prod.snd) (continuousAt_extChartAt_symm (I := 𝓘(ℝ, E)) x)
      continuousAt_snd
  filter_upwards [h3.preimage_mem_nhds ((isOpen_extChartAt_source (I := 𝓘(ℝ, E)) x).mem_nhds
    (by simp))] with q hq
  exact (inTangentCoordinates_eq (I := 𝓘(ℝ, E)) (I' := 𝓘(ℝ, E)) id id (J' q.1) (by simpa using hq)
    (by simpa using hq)).symm

/-- The derivatives of `du a + J (du b)` for families of curves that move along smooth families of
fields are smooth. -/
theorem contMDiffAt_variation [IsManifold (𝓡∂ 2) ∞ S] {η : P → S → E}
    {J' : P → ∀ x : X, TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x}
    (hJ : ∀ᶠ t in 𝓝 (e q₁), IsAlmostComplexStructure (J' t))
    (hJs : ContMDiffAt (𝓘(ℝ, P).prod 𝓘(ℝ, E)) (𝓘(ℝ, E).prod 𝓘(ℝ, E →L[ℝ] E)) ∞
      (fun q : P × X => Bundle.TotalSpace.mk'
        (E := fun x : X => TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x) (E →L[ℝ] E) q.2
        (J' q.1 q.2)) (e q₁, y (e q₁) (p q₁)))
    (hη : ContMDiffAt (𝓘(ℝ, P).prod (𝓡∂ 2)) 𝓘(ℝ, E).tangent ∞
      (fun r : P × S => (⟨y r.1 r.2, η r.1 r.2⟩ : TangentBundle 𝓘(ℝ, E) X)) (e q₁, p q₁))
    (he : ContMDiffAt K 𝓘(ℝ, P) ∞ e q₁)
    (ha : ContMDiffAt K (𝓡∂ 2).tangent ∞ (fun q => (⟨p q, a q⟩ : TangentBundle (𝓡∂ 2) S)) q₁)
    (hb : ContMDiffAt K (𝓡∂ 2).tangent ∞ (fun q => (⟨p q, b q⟩ : TangentBundle (𝓡∂ 2) S)) q₁)
    (hab : ∀ᶠ q in 𝓝 q₁, curveDeriv (E := E) (y (e q)) (p q) (b q) =
      structureAt (J' (e q)) (y (e q) (p q)) (curveDeriv (E := E) (y (e q)) (p q) (a q))) :
    ContMDiffAt K 𝓘(ℝ, E).tangent ∞ (fun q => (⟨y (e q) (p q), variation (E := E) (J' (e q))
      (y (e q)) (η (e q)) (p q) (a q) (b q)⟩ : TangentBundle 𝓘(ℝ, E) X)) q₁ := by
  obtain ⟨h1, h2⟩ := contMDiffAt_field_iff.1 hη
  have hp : ContMDiffAt K (𝓡∂ 2) ∞ p q₁ := (Bundle.contMDiffAt_totalSpace.1 ha).1
  have hep : ContMDiffAt K (𝓘(ℝ, P).prod (𝓡∂ 2)) ∞ (fun q => (e q, p q)) q₁ := he.prodMk hp
  set x₁ := y (e q₁) (p q₁)
  let s (t : P) (r : S) : E := tangentCoordChange 𝓘(ℝ, E) (y t r) x₁ (y t r) (η t r)
  let c (t : P) (r : S) : E := extChartAt 𝓘(ℝ, E) x₁ (y t r)
  have hc : ContMDiffAt (𝓘(ℝ, P).prod (𝓡∂ 2)) 𝓘(ℝ, E) ∞ (fun r : P × S => c r.1 r.2)
      (e q₁, p q₁) := (contMDiffAt_extChartAt (n := ∞)).comp (e q₁, p q₁) h1
  have hec : ContMDiffAt K 𝓘(ℝ, P × E) ∞ (fun q => (e q, c (e q) (p q))) q₁ :=
    he.prodMk_space (ContMDiffAt.comp (f := fun q => (e q, p q)) q₁ hc hep)
  have h3 {f : P → S → E} {v : Q → EuclideanSpace ℝ (Fin 2)}
      (hf : ContMDiffAt (𝓘(ℝ, P).prod (𝓡∂ 2)) 𝓘(ℝ, E) ∞ (fun r : P × S => f r.1 r.2)
        (e q₁, p q₁))
      (hv : ContMDiffAt K (𝓡∂ 2).tangent ∞ (fun q => (⟨p q, v q⟩ : TangentBundle (𝓡∂ 2) S)) q₁) :
      ContMDiffAt K 𝓘(ℝ, E) ∞ (fun q => (mfderiv (𝓡∂ 2) 𝓘(ℝ, E) (f (e q)) (p q) (v q) : E)) q₁ :=
    (contMDiffAt_mfderiv_family (v := (e q₁, ⟨p q₁, v q₁⟩)) hf).comp q₁ (he.prodMk hv)
  have hN := contDiffAt_structureInChart_family hJs
  have hN' : ContDiffAt ℝ ∞ (fun q : P × E => fderiv ℝ (structureInChart (J' q.1) x₁) q.2)
      (e q₁, extChartAt 𝓘(ℝ, E) x₁ x₁) :=
    ContDiffAt.fderiv (f := fun (q : P × E) (z : E) => structureInChart (J' q.1) x₁ z)
      (g := Prod.snd) (n := ∞) (hN.comp ((e q₁, extChartAt 𝓘(ℝ, E) x₁ x₁), extChartAt 𝓘(ℝ, E) x₁ x₁)
        ((contDiffAt_fst.comp _ contDiffAt_fst).prodMk contDiffAt_snd)) contDiffAt_snd (by simp)
  refine contMDiffAt_field_iff.2 ⟨h1.comp q₁ hep, ?_⟩
  refine (((h3 (f := s) h2 ha).add ((hN.contMDiffAt.comp q₁ hec).clm_apply (h3 (f := s) h2 hb))).add
    (((hN'.contMDiffAt.comp q₁ hec).clm_apply (h2.comp q₁ hep)).clm_apply
      (h3 (f := c) hc hb))).congr_of_eventuallyEq ?_
  filter_upwards [he.continuousAt.eventually hJ, hab,
    (h1.comp q₁ hep).continuousAt.preimage_mem_nhds (extChartAt_source_mem_nhds (I := 𝓘(ℝ, E)) x₁),
    hep.continuousAt.eventually ((contMDiffAt_iff_contMDiffAt_nhds (n := 1) (by simp)).1
      (hη.of_le (by simp)))] with q h4 h5 h6 h7
  exact tangentCoordChange_variation h4
    (h7.comp (p q) (contMDiffAt_const.prodMk contMDiffAt_id)) h6 h5

/-- The derivative of `du a + J (du b)` for a map `u` that factors through another surface. -/
theorem variation_comp {S' : Type*} [TopologicalSpace S'] [ChartedSpace (EuclideanHalfSpace 2) S']
    {J : ∀ x : X, TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x} {u : S → X} {w : S → E}
    {v : S' → X} {ξ : S' → E} {φ : S → S'} {r : S}
    {D : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)}
    (hφ : HasMFDerivAt (𝓡∂ 2) (𝓡∂ 2) φ r D)
    (hξ : ContMDiffAt (𝓡∂ 2) 𝓘(ℝ, E).tangent 1
      (fun q => (⟨v q, ξ q⟩ : TangentBundle 𝓘(ℝ, E) X)) (φ r))
    (hv : ∀ᶠ q in 𝓝 r, v (φ q) = u q) (hw : ∀ᶠ q in 𝓝 r, ξ (φ q) = w q)
    (a b : EuclideanSpace ℝ (Fin 2)) :
    curveDeriv (E := E) v (φ r) (D a) = curveDeriv (E := E) u r a ∧
      variation J v ξ (φ r) (D a) (D b) = variation J u w r a b := by
  obtain ⟨h1, h2⟩ := contMDiffAt_field_iff.1 hξ
  have h3 : curveDeriv (E := E) u r = (curveDeriv (E := E) v (φ r)).comp D :=
    (((h1.mdifferentiableAt (by simp)).hasMFDerivAt.comp r hφ).congr_of_eventuallyEq
      (hv.mono fun q hq => hq.symm)).mfderiv
  have h4 : alongDeriv u w r = (alongDeriv v ξ (φ r)).comp D := by
    refine (((h2.mdifferentiableAt (by simp)).hasMFDerivAt.comp r hφ).congr_of_eventuallyEq
      ?_).mfderiv
    filter_upwards [hv, hw] with q hq hq'
    simp only [Function.comp_apply, hq, hq', hv.self_of_nhds]
  simp only [variation, h3, h4, ContinuousLinearMap.comp_apply, ← hv.self_of_nhds,
    ← hw.self_of_nhds, and_self]

section Linear

variable {J : ∀ x : X, TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x} {u : S → X}
  {w w' : S → E} {r : S}

theorem variation_add_right (a b a' b' : EuclideanSpace ℝ (Fin 2)) :
    variation J u w r (a + a') (b + b') = variation J u w r a b + variation J u w r a' b' := by
  simp only [variation, map_add]
  abel

theorem variation_smul_right (c : ℝ) (a b : EuclideanSpace ℝ (Fin 2)) :
    variation J u w r (c • a) (c • b) = c • variation J u w r a b := by
  simp only [variation, map_smul, smul_add]

variable (hw : ContMDiffAt (𝓡∂ 2) 𝓘(ℝ, E).tangent 1
  (fun q => (⟨u q, w q⟩ : TangentBundle 𝓘(ℝ, E) X)) r)
include hw

/-- The derivative of `du a + J (du b)` is additive in the field. -/
theorem variation_add (hw' : ContMDiffAt (𝓡∂ 2) 𝓘(ℝ, E).tangent 1
    (fun q => (⟨u q, w' q⟩ : TangentBundle 𝓘(ℝ, E) X)) r) (a b : EuclideanSpace ℝ (Fin 2)) :
    variation J u (w + w') r a b = variation J u w r a b + variation J u w' r a b := by
  have h1 : (fun q => tangentCoordChange 𝓘(ℝ, E) (u q) (u r) (u q) ((w + w') q)) =
      (fun q => tangentCoordChange 𝓘(ℝ, E) (u q) (u r) (u q) (w q)) +
        fun q => tangentCoordChange 𝓘(ℝ, E) (u q) (u r) (u q) (w' q) :=
    funext fun _ => map_add _ _ _
  have h2 : alongDeriv u (w + w') r = alongDeriv u w r + alongDeriv u w' r := by
    rw [alongDeriv, h1]
    exact mfderiv_add ((contMDiffAt_field_iff.1 hw).2.mdifferentiableAt (by simp))
      ((contMDiffAt_field_iff.1 hw').2.mdifferentiableAt (by simp))
  simp only [variation, h2, Pi.add_apply, map_add, add_apply]
  abel

/-- The derivative of `du a + J (du b)` is homogeneous in the field. -/
theorem variation_smul (c : ℝ) (a b : EuclideanSpace ℝ (Fin 2)) :
    variation J u (c • w) r a b = c • variation J u w r a b := by
  have h1 : (fun q => tangentCoordChange 𝓘(ℝ, E) (u q) (u r) (u q) ((c • w) q)) =
      c • fun q => tangentCoordChange 𝓘(ℝ, E) (u q) (u r) (u q) (w q) :=
    funext fun _ => map_smul _ _ _
  have h2 : alongDeriv u (c • w) r = c • alongDeriv u w r := by
    rw [alongDeriv, h1]
    exact const_smul_mfderiv ((contMDiffAt_field_iff.1 hw).2.mdifferentiableAt (by simp)) c
  simp only [variation, h2, Pi.smul_apply, map_smul, smul_apply, smul_add]

end Linear

section Maps

variable [FiniteDimensional ℝ E] {G' H' N : Type*} [NormedAddCommGroup G'] [NormedSpace ℝ G']
  [TopologicalSpace H'] {K' : ModelWithCorners ℝ G' H'} [TopologicalSpace N] [ChartedSpace H' N]
  {f g : N → X} {I : N → E →L[ℝ] E} {r : N}

/-- Linear maps that carry fields along one map to fields along another one, smoothly at a point,
are smooth there in charts. -/
theorem contMDiffAt_inChart_of_forall (hf : ContMDiffAt K' 𝓘(ℝ, E) ∞ f r)
    (hI : ∀ w : N → E, ContMDiffAt K' 𝓘(ℝ, E).tangent ∞
      (fun q => (⟨f q, w q⟩ : TangentBundle 𝓘(ℝ, E) X)) r → ContMDiffAt K' 𝓘(ℝ, E).tangent ∞
        (fun q => (⟨g q, I q (w q)⟩ : TangentBundle 𝓘(ℝ, E) X)) r) :
    ContMDiffAt K' 𝓘(ℝ, E →L[ℝ] E) ∞ (fun q => (tangentCoordChange 𝓘(ℝ, E) (g q) (g r)
      (g q)).comp ((I q).comp (tangentCoordChange 𝓘(ℝ, E) (f r) (f q) (f q)))) r := by
  set F : N → E →L[ℝ] E := fun q => (tangentCoordChange 𝓘(ℝ, E) (g q) (g r) (g q)).comp
    ((I q).comp (tangentCoordChange 𝓘(ℝ, E) (f r) (f q) (f q)))
  have h1 (e : E) : ContMDiffAt K' 𝓘(ℝ, E) ∞ (fun q => F q e) r := by
    refine (contMDiffAt_field_iff.1 (hI (fun q => tangentCoordChange 𝓘(ℝ, E) (f r) (f q) (f q) e)
      (contMDiffAt_field_iff.2 ⟨hf, ?_⟩))).2
    refine (contMDiffAt_const (c := e)).congr_of_eventuallyEq ?_
    filter_upwards [hf.continuousAt.preimage_mem_nhds
      (extChartAt_source_mem_nhds (I := 𝓘(ℝ, E)) (f r))] with q hq
    have h := mem_extChartAt_source (I := 𝓘(ℝ, E)) (f q)
    rw [tangentCoordChange_comp ⟨⟨hq, h⟩, hq⟩, tangentCoordChange_self hq]
  set b := Module.finBasis ℝ E
  have h2 : F = fun q => ∑ j, ((b.coord j).toContinuousLinearMap).smulRight (F q (b j)) := by
    funext q
    refine ContinuousLinearMap.ext fun v => ?_
    conv_lhs => rw [← b.sum_repr v, map_sum]
    simp
  rw [h2]
  exact contMDiffAt_finsetSum fun j _ => (ContinuousLinearMap.smulRightL ℝ E E
    (b.coord j).toContinuousLinearMap).contMDiff.contMDiffAt.comp r (h1 _)

/-- Such linear maps carry fields over other manifolds to smooth fields. -/
theorem contMDiffAt_field_apply (hf : ContMDiffAt K' 𝓘(ℝ, E) ∞ f r)
    (hI : ∀ w : N → E, ContMDiffAt K' 𝓘(ℝ, E).tangent ∞
      (fun q => (⟨f q, w q⟩ : TangentBundle 𝓘(ℝ, E) X)) r → ContMDiffAt K' 𝓘(ℝ, E).tangent ∞
        (fun q => (⟨g q, I q (w q)⟩ : TangentBundle 𝓘(ℝ, E) X)) r) {h : Q → N} {w : Q → E}
    (hh : ContMDiffAt K K' ∞ h q₁) (hr : h q₁ = r)
    (hw : ContMDiffAt K 𝓘(ℝ, E).tangent ∞
      (fun q => (⟨f (h q), w q⟩ : TangentBundle 𝓘(ℝ, E) X)) q₁) :
    ContMDiffAt K 𝓘(ℝ, E).tangent ∞
      (fun q => (⟨g (h q), I (h q) (w q)⟩ : TangentBundle 𝓘(ℝ, E) X)) q₁ := by
  subst hr
  have hg := (contMDiffAt_field_iff.1 (hI (fun _ => 0) (contMDiffAt_field_iff.2
    ⟨hf, contMDiffAt_const.congr_of_eventuallyEq (.of_forall fun _ => map_zero _)⟩))).1
  refine contMDiffAt_field_iff.2 ⟨hg.comp q₁ hh, (((contMDiffAt_inChart_of_forall hf hI).comp q₁
    hh).clm_apply (contMDiffAt_field_iff.1 hw).2).congr_of_eventuallyEq ?_⟩
  filter_upwards [(hf.comp q₁ hh).continuousAt.preimage_mem_nhds
    (extChartAt_source_mem_nhds (I := 𝓘(ℝ, E)) (f (h q₁)))] with q hq
  have hq' := mem_extChartAt_source (I := 𝓘(ℝ, E)) (f (h q))
  simp only [Function.comp_apply, ContinuousLinearMap.comp_apply]
  rw [tangentCoordChange_comp ⟨⟨hq', hq⟩, hq'⟩, tangentCoordChange_self hq']

/-- Such linear maps carry fields that vanish to first order at a point to such fields. -/
theorem variation_apply_eq_zero {f g : S → X} {I : S → E →L[ℝ] E} {r : S} {w : S → E}
    {J : ∀ x : X, TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x}
    (hI : ∀ w : S → E, ContMDiffAt (𝓡∂ 2) 𝓘(ℝ, E).tangent ∞
      (fun q => (⟨f q, w q⟩ : TangentBundle 𝓘(ℝ, E) X)) r → ContMDiffAt (𝓡∂ 2) 𝓘(ℝ, E).tangent ∞
        (fun q => (⟨g q, I q (w q)⟩ : TangentBundle 𝓘(ℝ, E) X)) r)
    (hw : ContMDiffAt (𝓡∂ 2) 𝓘(ℝ, E).tangent ∞
      (fun q => (⟨f q, w q⟩ : TangentBundle 𝓘(ℝ, E) X)) r) (h0 : w r = 0)
    (h1 : alongDeriv f w r = 0) (a b : EuclideanSpace ℝ (Fin 2)) :
    variation J g (fun q => I q (w q)) r a b = 0 := by
  obtain ⟨h2, h3⟩ := contMDiffAt_field_iff.1 hw
  have h4 := hasMFDerivAt_clm_apply
    ((contMDiffAt_inChart_of_forall h2 hI).mdifferentiableAt (by simp)).hasMFDerivAt
    (h3.mdifferentiableAt (by simp)).hasMFDerivAt
  have h5 : alongDeriv g (fun q => I q (w q)) r = 0 := by
    refine (h4.congr_of_eventuallyEq ?_).mfderiv.trans ?_
    · filter_upwards [h2.continuousAt.preimage_mem_nhds
        (extChartAt_source_mem_nhds (I := 𝓘(ℝ, E)) (f r))] with q hq
      have hq' := mem_extChartAt_source (I := 𝓘(ℝ, E)) (f q)
      simp only [ContinuousLinearMap.comp_apply]
      rw [tangentCoordChange_comp ⟨⟨hq', hq⟩, hq'⟩, tangentCoordChange_self hq']
    · have h6 : (mfderiv (𝓡∂ 2) 𝓘(ℝ, E)
        (fun q => tangentCoordChange 𝓘(ℝ, E) (f q) (f r) (f q) (w q)) r :
          EuclideanSpace ℝ (Fin 2) →L[ℝ] E) = 0 := h1
      rw [h6, h0, map_zero, map_zero, add_zero]
      exact ContinuousLinearMap.comp_zero _
  simp [variation, h5, h0]

end Maps

end BareCurves

end
