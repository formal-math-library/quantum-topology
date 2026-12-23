/-
Equations whose parameter is a function of the curve: from continuous to differentiable functions.
-/
import Canon.Lemmas.BareCurves.BorderedCurve
import Canon.Lemmas.BareCurves.ChartDimension
import Canon.Lemmas.BareCurves.Freezing.Isolated
import Canon.Lemmas.BareCurves.Freezing.LinearPath
import Canon.Lemmas.BareCurves.Freezing.Peaks
import Canon.Lemmas.BareCurves.RealVolumes

/-!
# From continuous to differentiable parameters

The almost complex structure of an equation may depend on a continuous function of the curve.  Near
a transverse solution this function is joined with a linear function of finitely many largest
values, which are differentiable in all directions.  On the way the solution stays isolated, and in
the end it is rigid.

## Main results

* `BareCurves.eventually_eq_zero`: functions with an injective derivative have isolated zeros.
* `BareCurves.eq_of_isIsomorphic`: continuous functions agree on isomorphic maps.
* `BareCurves.exists_forall_mem_range`: finitely many numbers show which fields are tangent.
* `BareCurves.IsChart.exists_isRigidFor`: **the path of functions**.
-/

open AlgebraicTopology Asymptotics Filter Function Manifold Metric Set SkeinCount Topology
open scoped ContDiff

noncomputable section

namespace BareCurves

/-- A function whose derivative is injective has no small zeros but one, and neither have those near
it. -/
theorem eventually_eq_zero {V W P : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] [NormedAddCommGroup W] [NormedSpace ℝ W] [NormedAddCommGroup P]
    [NormedSpace ℝ P] {G : V → W} {G' : V →L[ℝ] W} {s : Set V} (hG : HasFDerivWithinAt G G' s 0)
    (h0 : G 0 = 0) {C : W →L[ℝ] P} (hC : Injective (C.comp G')) :
    ∀ᶠ x : (W →L[ℝ] P) × V in 𝓝 C ×ˢ 𝓝[s] 0, x.1 (G x.2) = 0 → x.2 = 0 := by
  obtain ⟨K, hK, hKC⟩ :=
    (C.comp G').toLinearMap.exists_antilipschitzWith (LinearMap.ker_eq_bot.2 hC)
  have h1 : (fun z => G z - G' z) =o[𝓝[s] 0] fun z => z := by simpa [h0] using hG.isLittleO
  have h2 : G =O[𝓝[s] 0] fun z => z := by simpa [h0] using hG.isBigO_sub
  have h3 : (fun x : (W →L[ℝ] P) × V => (x.1 - C) (G x.2) + C (G x.2 - G' x.2)) =o[𝓝 C ×ˢ 𝓝[s] 0]
      fun x => x.2 := by
    refine .add ?_ ((C.isBigO_comp _ _).trans_isLittleO (h1.comp_tendsto tendsto_snd))
    have h4 : (fun x : (W →L[ℝ] P) × V => x.1 - C) =o[𝓝 C ×ˢ 𝓝[s] 0] fun _ => (1 : ℝ) :=
      (isLittleO_one_iff ℝ).2 (tendsto_sub_nhds_zero_iff.2 tendsto_fst)
    refine (isBoundedBilinearMap_apply.isBigO_comp (g := fun x : (W →L[ℝ] P) × V => x.1 - C)
      (h := fun x => G x.2)).trans_isLittleO ?_
    simpa using h4.norm_norm.mul_isBigO (h2.comp_tendsto (tendsto_snd (f := 𝓝 C))).norm_norm
  filter_upwards [h3.def (c := (2 * (K : ℝ))⁻¹) (by positivity)] with x hx h
  have h4 := hKC.le_mul_dist x.2 0
  have h5 : (x.1 - C) (G x.2) + C (G x.2 - G' x.2) = -C (G' x.2) := by
    rw [sub_apply, h, map_sub]
    abel
  rw [h5, norm_neg] at hx
  rw [map_zero, dist_zero_right, dist_zero_right] at h4
  have h6 : (K : ℝ) * ((2 * (K : ℝ))⁻¹ * ‖x.2‖) = ‖x.2‖ / 2 := by field_simp
  have h7 : ‖x.2‖ ≤ K * ((2 * (K : ℝ))⁻¹ * ‖x.2‖) := h4.trans (by gcongr; exact hx)
  exact norm_le_zero_iff.1 (by linarith)

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {X : Type} [TopologicalSpace X]
  [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X] {σ : SymplecticForm 𝓘(ℝ, E) X} {J : EndoField E X}

/-- **Continuous functions** of nearly holomorphic maps agree on isomorphic maps. -/
theorem eq_of_isIsomorphic {L : Set X} {Y : Type*} [TopologicalSpace Y] [T2Space Y]
    {κ : BareMap L → Y} {v v' : BareMap L}
    (hκ : Tendsto (fun q => κ q.1) (nearly σ J v' ∅) (𝓝 (κ v'))) (hv : IsNearlyHolomorphic σ J v)
    (h : v.IsIsomorphic v') : κ v = κ v' := by
  obtain ⟨e, he, hve⟩ := h
  have h1 : v.toFun ∘ e.symm = v'.toFun := by
    rw [← hve]
    exact funext fun q => congrArg v'.toFun (e.apply_symm_apply q)
  refine tendsto_nhds_unique (tendsto_pure_nhds (fun q => κ q.1)
    (⟨v, e.symm⟩ : Σ v : BareMap L, v'.carrier → v.carrier)) (hκ.mono_left (le_inf ?_ ?_))
  exacts [BareMap.pure_le_exactApproach he.symm h1 ∅, by simpa using hv]

variable [FiniteDimensional ℝ E] {M : Type} [TopologicalSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] {i : M → X}

/-- **Finitely many numbers** show which fields of a family of finite dimension are tangent to the
curve. -/
theorem exists_forall_mem_range {S : Type} [TopologicalSpace S]
    [ChartedSpace (EuclideanHalfSpace 2) S] [BorderedRiemannSurface S] [CompactSpace S] {u : S → X}
    (hu : IsBorderedCurve J i u) {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] (D : S → V →L[ℝ] E) (hD : ∀ v, IsSmoothAlong u fun p => D p v) :
    ∃ (m : ℕ) (q : Fin m → S) (a : Fin m → E →L[ℝ] ℝ), (∀ j, q j ∈ (𝓡∂ 2).interior S) ∧
      (∀ j b, a j (curveDeriv u (q j) b) = 0) ∧
      ∀ v, (∀ j, a j (D (q j) v) = 0) → ∀ p, D p v ∈ range (curveDeriv (E := E) u p) := by
  obtain ⟨N, hN⟩ := exists_isNormalProjection hu
  let F (x : (𝓡∂ 2).interior S × (E →L[ℝ] ℝ)) : Module.Dual ℝ V :=
    (x.2.comp ((N x.1).comp (D x.1))).toLinearMap
  obtain ⟨f, hf, hfF, -⟩ := Submodule.exists_fun_fin_finrank_span_eq ℝ (range F)
  choose x hx using hf
  refine ⟨_, fun j => (x j).1, fun j => (x j).2.comp (N (x j).1), fun j => (x j).1.2, fun j b => ?_,
    fun v hv p => (hN.eq_zero_iff p _).1 ?_⟩
  · rw [ContinuousLinearMap.comp_apply, (hN.eq_zero_iff _ _).2 ⟨b, rfl⟩, map_zero]
  · have h1 : Submodule.span ℝ (range F) ≤ LinearMap.ker (Module.Dual.eval ℝ V v) := by
      rw [← hfF, Submodule.span_le]
      rintro _ ⟨j, rfl⟩
      rw [← hx]
      exact hv j
    exact eq_zero_of_frequently (hN.isSmoothAlong _ (hD v)) ((mem_closure_iff_frequently.1
      ((𝓡∂ 2).dense_interior p)).mono fun q hq => SeparatingDual.eq_zero_of_forall_dual_eq_zero
        (R := ℝ) fun l => h1 (Submodule.subset_span ⟨(⟨q, hq⟩, l), rfl⟩))

variable [IsManifold (𝓡 3) ∞ M] {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
  {J' : P → EndoField E X} {u : BareMap (range i)} {d : ℕ} {r : ℝ} {y : (Fin d → ℝ) → P}
  {v : (Fin d → ℝ) → BareMap (range i)} {θ : ∀ z, u.carrier ≃ₘ^∞⟮𝓡∂ 2, 𝓡∂ 2⟯ (v z).carrier}

section Chart

variable (h : IsChart i u (fun e _ => J' e) r y v θ) (hu : IsBorderedCurve (J' 0) i u.toFun)

include h hu

/-- The velocities of a chart are sections along its first curve. -/
theorem IsChart.familyVelocity_mem_bundleSections (a : Fin d → ℝ) :
    familyVelocity E (fun z p => (v z).toFun (θ z p)) 0 a ∈
      bundleSections i u.toFun fun _ => .id ℝ E := by
  have h1 := BareCurves.familyVelocity_mem_bundleSections
    (w := fun z p => (v z).toFun (θ z p)) (ball_mem_nhds 0 h.pos) h.contMDiffOn
    hu.isSmoothEmbedding (fun z hz p hp =>
      (v z).mapsTo_boundary ((BorderedRiemannSurface.apply_mem_boundary_iff _ _).2 hp)) a
  rw [← h.apply_zero.2.2]
  exact h1

/-- A parameter of a chart is zero if the structure and the curve do not move with it. -/
theorem IsChart.eq_zero_of_forall_mem_range {a : Fin d → ℝ} (ha : fderiv ℝ y 0 a = 0)
    (ha' : ∀ p, familyVelocity E (fun z p => (v z).toFun (θ z p)) 0 a p ∈
      range (curveDeriv (E := E) u.toFun p)) : a = 0 := by
  have h1 : (0 : u.carrier → E) ∈ bundleSections i u.toFun fun _ => .id ℝ E :=
    (sectionSpace hu _).zero_mem
  refine (h.existsUnique_velocity hu 0 h1 fun p b => ?_).unique
    ⟨ha, fun p => ?_⟩ ⟨map_zero _, fun p => ⟨0, ?_⟩⟩
  · rw [sheetEquation, map_zero, add_zero]
    exact linearisedEquation_mem_range hu.isAlmostComplexStructure hu.isHolomorphic hu.injective
      h1.1 (fun p => ⟨0, map_zero _⟩) p b
  · obtain ⟨e, he⟩ := ha' p
    exact ⟨-e, by rw [map_neg, he, Pi.zero_apply, zero_sub]⟩
  · exact (map_zero _).trans ((sub_self 0).symm.trans (congrArg _ (map_zero
      (mfderiv 𝓘(ℝ, Fin d → ℝ) 𝓘(ℝ, E) (fun z => (v z).toFun (θ z p)) 0)).symm))

variable [T2Space X] [FiniteDimensional ℝ P]

/-- A chart has as many parameters as its equation. -/
theorem IsChart.finrank_eq_finrank {Ω : ∀ x : X, TangentSpace 𝓘(ℝ, E) x [⋀^Fin 3]→L[ℝ] ℂ}
    (hΩ : IsRealVolumeForm (J' 0) i Ω) : d = Module.finrank ℝ P := by
  obtain ⟨hy0, hθ, hvu⟩ := h.apply_zero
  have hvb : IsBorderedCurve (J' 0) i (v 0).toFun := by
    have h1 := hu.comp hθ.symm
    rwa [← hvu, show ((v 0).toFun ∘ θ 0) ∘ (θ 0).symm = (v 0).toFun from funext fun q => by simp]
      at h1
  exact (Module.finrank_fin_fun ℝ).symm.trans (h.finrank_eq (mem_ball_self h.pos) (J := J' 0)
    (by simp [hy0]) hvb (hΩ.isRealVolume hvb.contMDiff))

end Chart

variable [T2Space X] [FiniteDimensional ℝ P] {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [FiniteDimensional ℝ V] {w : X → V}

/-- **From continuous to differentiable parameters.** Let `u` solve an equation whose parameter is a
continuous function `κ` of the curve, and let the equation be transverse in the chart of `u`.  Then
`κ` is joined with a linear function of finitely many largest values.  All the time `u` is the only
solution near `u`, and in the end it is rigid. -/
theorem IsChart.exists_isRigidFor (h : IsChart i u (fun e _ => J' e) r y v θ)
    (hw : IsSmoothEmbedding 𝓘(ℝ, E) 𝓘(ℝ, V) ∞ w) (hJ : IsAlmostComplexStructure J)
    (hσ : σ.IsTamed J) (hi : σ.IsLagrangianEmbedding (𝓡 3) i) (hc : IsClosed (range i))
    (hu : IsClean E u) (hu' : IsNearlyHolomorphic σ J u) (hσ' : σ.IsTamed (J' 0))
    {Ω : ∀ x : X, TangentSpace 𝓘(ℝ, E) x [⋀^Fin 3]→L[ℝ] ℂ} (hΩ : IsRealVolumeForm (J' 0) i Ω)
    {κ : BareMap (range i) → P}
    (hκ : ∀ (v : BareMap (range i)) Q, Tendsto (fun q => κ q.1) (nearly σ J v Q) (𝓝 (κ v)))
    (hκu : κ u = 0) {A : (Fin d → ℝ) →L[ℝ] P} (hA : Injective A)
    (hA' : HasFDerivAt (fun z => y z - κ (v z)) A 0)
    (hv : ∃ a p, familyVelocity E (fun z p => (v z).toFun (θ z p)) 0 a p ∉
      range (curveDeriv (E := E) u.toFun p)) :
    ∃ (m : ℕ) (f : Fin m → X → ℝ) (q : Fin m → u.carrier)
      (B : ℝ → (P →L[ℝ] P) × ((Fin m → ℝ) →L[ℝ] P)), IsPeak (E := E) u.toFun f q ∧ Continuous B ∧
      B 0 = (.id ℝ P, 0) ∧ (B 1).1 = 0 ∧
      IsRigidFor i J' 0 u.toFun (fun ξ => (B 1).2 (peakDeriv u.toFun f q ξ)) ∧
      ∀ t Q, ∀ᶠ x in 𝓝 t ×ˢ nearly σ J u Q,
        eulerCharacteristic u.carrier ≤ eulerCharacteristic x.2.1.carrier →
          x.2.1.IsHolomorphic (fun _ =>
            J' ((B x.1).1 (κ x.2.1) + (B x.1).2 (peakChange f u x.2.1))) →
              u.IsIsomorphic x.2.1 := by
  obtain ⟨a₀, p₀, hp₀⟩ := hv
  have h0 := mem_ball_self (x := (0 : Fin d → ℝ)) h.pos
  obtain ⟨hy0, hθ, hvu⟩ := h.apply_zero
  have huv : u.IsIsomorphic (v 0) := ⟨θ 0, hθ, hvu⟩
  -- `u` is a curve for `J' 0`
  have hJ0 : IsAlmostComplexStructure (J' 0) := by
    obtain ⟨O, hO, h1, -⟩ := (h.isSheetFamily 0 h0).1 p₀
    exact h1 0 (hy0 ▸ mem_of_mem_nhds hO)
  have hub : IsBorderedCurve (J' 0) i u.toFun := isBorderedCurve_of_isHolomorphic hi hJ0 hσ'
    ((hy0 ▸ h.isHolomorphic 0 h0).comp hθ hvu fun _ => hJ0.comp_self) hu.2.2.1
  have hd : Module.finrank ℝ (Fin d → ℝ) = Module.finrank ℝ P :=
    (Module.finrank_fin_fun ℝ).trans (h.finrank_eq_finrank hub hΩ)
  -- the velocities of the chart
  let D (p : u.carrier) : (Fin d → ℝ) →L[ℝ] E :=
    mfderiv 𝓘(ℝ, Fin d → ℝ) 𝓘(ℝ, E) (fun z => (v z).toFun (θ z p)) 0
  have hD (a) : IsSmoothAlong u.toFun fun p => D p a :=
    (h.familyVelocity_mem_bundleSections hub a).1
  -- the peaks
  obtain ⟨m, q, a, hq, ha, hqa⟩ := exists_forall_mem_range hub D hD
  choose f hf hfq hfa using fun j => exists_forall_lt hw hu.1 (hq j) (hu.2.2.1 _)
    (fun p hp => hu.2.1 hp) (ha j)
  have hpeak : IsPeak (E := E) u.toFun f q := ⟨hf, hq, hfq⟩
  have hfu : peakChange f u u = 0 := funext fun j => sub_self _
  have hpd (η : u.carrier → E) (j) : peakDeriv u.toFun f q η j = a j (η (q j)) := hfa j _
  obtain ⟨M', hM', hMξ⟩ := h.exists_hasStrictFDerivAt hpeak
  have hM0 {b} (hb : M' b = 0) (p) : D p b ∈ range (curveDeriv (E := E) u.toFun p) :=
    hqa b (fun j => (hfa j _).symm.trans (congrFun ((hMξ b).symm.trans hb) j)) p
  -- the path
  have hy' : DifferentiableAt ℝ y 0 :=
    (h.contDiffOn.contDiffAt (isOpen_ball.mem_nhds h0)).differentiableAt (by simp)
  have hk : HasFDerivAt (fun z => κ (v z)) (fderiv ℝ y 0 - A) 0 :=
    (hy'.hasFDerivAt.sub hA').congr_of_eventuallyEq (.of_forall fun z => (sub_sub_self _ _).symm)
  obtain ⟨B, hB, hB0, hB1, hBi⟩ := exists_linearPath (y := fderiv ℝ y 0) (k := fderiv ℝ y 0 - A)
    (m := M') hd (by simpa using hA) (fun h1 => hp₀ (hM0 (by rw [h1]; rfl) p₀)) fun b hb hb' =>
      h.eq_zero_of_forall_mem_range hub hb' (hM0 hb)
  refine ⟨m, f, q, B, hpeak, hB, hB0, hB1, fun η hη h1 => ?_, fun t Q => ?_⟩
  · obtain ⟨b, ⟨hb, hb'⟩, -⟩ := h.existsUnique_velocity hub _ hη h1
    have h2 : peakDeriv u.toFun f q η = M' b := by
      refine (funext fun j => ?_).trans (hMξ b).symm
      obtain ⟨e, he⟩ := hb' (q j)
      rw [hpd, hpd, ← sub_eq_zero, ← map_sub, ← he, ha]
    have h3 : b = 0 := (injective_iff_map_eq_zero _).1 (hBi 1) b (by simp [hB1, hb, h2])
    refine fun p => Eq.mp (congrArg (· ∈ _) ?_) (hb' p)
    rw [h3]
    exact (congrArg _ (map_zero (D p))).trans (sub_zero _)
  · let C (s : ℝ) : P × P × (Fin m → ℝ) →L[ℝ] P := .fst ℝ _ _ -
      ((B s).1.comp (.fst ℝ _ _)).comp (.snd ℝ _ _) - ((B s).2.comp (.snd ℝ _ _)).comp (.snd ℝ _ _)
    have hC : Continuous C := by fun_prop
    have hf' (j) := (hf j).continuous
    refine h.eventually_isIsomorphic hw hJ hσ hi hc (l := 𝓝 t)
      (Y := fun s v => (B s).1 (κ v) + (B s).2 (peakChange f u v)) ?_ (fun s v v' hv hvv => ?_) ?_
    · have h1 : Continuous fun x : ((P →L[ℝ] P) × ((Fin m → ℝ) →L[ℝ] P)) × P × (Fin m → ℝ) =>
        x.1.1 x.2.1 + x.1.2 x.2.2 := by fun_prop
      exact (h1.tendsto' (B t, κ u, peakChange f u u) 0 (by simp [hκu, hfu])).comp
        (((hB.tendsto t).comp tendsto_fst).prodMk_nhds (((hκ u Q).prodMk_nhds
          ((tendsto_peakChange hf' u u Q).mono_left inf_le_left)).comp tendsto_snd))
    · rw [eq_of_isIsomorphic (hκ v' ∅) hv hvv, peakChange_eq_of_isIsomorphic hvv]
    · have h1 : HasFDerivWithinAt (fun z => (y z, κ (v z), peakChange f u (v z)))
          ((fderiv ℝ y 0).prod ((fderiv ℝ y 0 - A).prod M')) univ 0 :=
        (hy'.hasFDerivAt.prodMk (hk.prodMk hM'.hasFDerivAt)).hasFDerivWithinAt
      have h2 := eventually_eq_zero h1 (by
        rw [hy0, ← eq_of_isIsomorphic (hκ _ ∅) hu' huv, hκu, ← peakChange_eq_of_isIsomorphic huv,
          hfu]
        rfl) (C := C t) (hBi t)
      rw [nhdsWithin_univ] at h2
      filter_upwards [((hC.tendsto t).prodMap tendsto_id).eventually h2] with x hx hxy
      rw [show x.2 = 0 from hx (by simp [C, hxy, sub_sub])]
      exact huv

end BareCurves
