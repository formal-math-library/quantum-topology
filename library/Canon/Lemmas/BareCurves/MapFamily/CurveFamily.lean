/-
The equations of the maps near a given one are a smooth family.
-/
import Canon.Lemmas.BareCurves.MapFamily.Equation

/-!
# The family of the equations of maps

The maps near a given one solve a Cauchy-Riemann equation for functions.  If the complex structures
of the surface and the almost complex structures of the target depend smoothly on parameters, so
does this equation.

## Main results

* `BareCurves.IsAddition.eventually_isSmoothFamily`: near the map the structures do not depend on
  the sheet.
* `BareCurves.IsAddition.isCurveFamily_maps`: the equations are a smooth family.
-/

open Filter Manifold Metric Set SkeinCount Topology
open scoped ContDiff

noncomputable section

namespace BareCurves

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {X : Type} [TopologicalSpace X]
  [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X] {S : Type} [TopologicalSpace S]
  [ChartedSpace (EuclideanHalfSpace 2) S] {L : Set X} {u : S → X} {n : ℕ} {R : S → Set E}
  {Q : Type} [NormedAddCommGroup Q] [NormedSpace ℝ Q] {a : S → E →L[ℝ] (Fin n → ℂ)}
  {b : S → (Fin n → ℂ) →L[ℝ] E} {F : S → (Fin n → ℂ) → X} {ρ : ℝ} {J' : Q → S → EndoField E X}
  {j : Q → S → EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)}
  {τ : Q → S → EuclideanSpace ℝ (Fin 2) →L[ℝ] (Fin n → ℂ)}

/-- Near a map the structures are smooth families that do not depend on the sheet. -/
theorem IsAddition.eventually_isSmoothFamily [CompactSpace S] (hF : IsAddition L u a b F ρ)
    (hJ : IsSheetFamily J' 0 u) : ∀ᶠ x in 𝓝 (0 : Q × (Fin n → ℂ)), ∀ p, ∃ p₀,
      IsSmoothFamily (fun e => J' e p₀) x.1 ∧
        ∀ᶠ y in 𝓝 (x.1, p, F p x.2), J' y.1 y.2.1 y.2.2 = J' y.1 p₀ y.2.2 := by
  refine (isCompact_univ.eventually_forall_of_forall_eventually fun p₀ _ => ?_).mono
    fun x hx p => hx p (mem_univ p)
  obtain ⟨O, hO, h1, h2⟩ := hJ.1 p₀
  have hc : ContinuousAt (fun x : (Q × (Fin n → ℂ)) × S => (x.1.1, x.2, F x.2 x.1.2)) (0, p₀) := by
    refine continuousAt_fst.fst.prodMk (continuousAt_snd.prodMk ?_)
    exact (hF.contMDiffAt (mem_ball_self hF.pos)).continuousAt.comp
      (x := ((0 : Q × (Fin n → ℂ)), p₀)) (f := fun x : (Q × (Fin n → ℂ)) × S => (x.2, x.1.2))
        (continuousAt_snd.prodMk continuousAt_fst.snd)
  have h3 := hJ.2 p₀
  rw [← hF.apply_zero p₀] at h3
  filter_upwards [hc.eventually h3.eventually_nhds,
    continuousAt_fst.fst.eventually (eventually_mem_nhds_iff.2 hO)] with x hx hx'
  exact ⟨p₀, ⟨O, hx', h1, h2⟩, hx⟩

omit [ChartedSpace (EuclideanHalfSpace 2) S] in
/-- The structures carry smooth fields to smooth fields. -/
theorem contMDiffAt_sheet_apply {G H N : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    [TopologicalSpace H] {K : ModelWithCorners ℝ G H} [TopologicalSpace N] [ChartedSpace H N]
    {x₀ : N} {e : N → Q} {s : N → S} {g : N → X} {w : N → E} {p₀ : S}
    (hJ : IsSmoothFamily (fun e => J' e p₀) (e x₀))
    (h : ∀ᶠ y in 𝓝 (e x₀, s x₀, g x₀), J' y.1 y.2.1 y.2.2 = J' y.1 p₀ y.2.2)
    (he : ContMDiffAt K 𝓘(ℝ, Q) ∞ e x₀) (hs : ContinuousAt s x₀)
    (hw : ContMDiffAt K 𝓘(ℝ, E).tangent ∞ (fun x => (⟨g x, w x⟩ : TangentBundle 𝓘(ℝ, E) X)) x₀) :
    ContMDiffAt K 𝓘(ℝ, E).tangent ∞ (fun x =>
      (⟨g x, structureAt (J' (e x) (s x)) (g x) (w x)⟩ : TangentBundle 𝓘(ℝ, E) X)) x₀ := by
  obtain ⟨O, hO, -, h2⟩ := hJ
  refine (contMDiffAt_family_apply (J' := fun e => J' e p₀) h2 hO he hw).congr_of_eventuallyEq ?_
  filter_upwards [(he.continuousAt.prodMk (hs.prodMk
    (contMDiffAt_field_iff.1 hw).1.continuousAt)).eventually h] with x hx
  exact congrArg (fun A : E →L[ℝ] E => (⟨g x, A (w x)⟩ : TangentBundle 𝓘(ℝ, E) X)) hx

/-- **The equations of the maps near a given one** are a smooth family of equations for
functions. -/
theorem IsAddition.isCurveFamily_maps [BorderedRiemannSurface S] [CompactSpace S]
    [FiniteDimensional ℝ E] (hF : IsAddition L u a b F ρ)
    (h : IsTangentSummand u (fun p => structureAt (J' 0 p) (u p)) R a b)
    (hh : ∀ p v, curveDeriv (E := E) u p (turn v) = structureAt (J' 0 p) (u p) (curveDeriv u p v))
    (hJ : IsSheetFamily J' 0 u) (hj : IsSurfaceFamily j)
    (hτ : ContMDiff (𝓘(ℝ, Q).prod (𝓡∂ 2).tangent) 𝓘(ℝ, Fin n → ℂ) ∞
      (fun x : Q × TangentBundle (𝓡∂ 2) S => τ x.1 x.2.1 x.2.2)) (hτ0 : ∀ p, τ 0 p = 0) :
    ∃ r > 0, r ≤ ρ ∧ IsCurveFamily r j (mapStructure J' a b F) (mapForm J' j a b F τ) := by
  obtain ⟨hj0, O, hO, hj1, hj2⟩ := hj
  obtain ⟨r', hr', hr⟩ := Metric.eventually_nhds_iff_ball.1 ((hF.eventually_isSmoothFamily hJ).and
    (continuousAt_fst.eventually (eventually_mem_nhds_iff.2 hO)))
  have hgood {q : Q} (hq : q ∈ ball (0 : Q) (min r' ρ)) (p : S) {z : Fin n → ℂ}
      (hz : z ∈ ball (0 : Fin n → ℂ) (min r' ρ)) : ∃ p₀, IsSmoothFamily (fun e => J' e p₀) q ∧
        ∀ᶠ y in 𝓝 (q, p, F p z), J' y.1 y.2.1 y.2.2 = J' y.1 p₀ y.2.2 := by
    refine (hr (q, z) (mem_ball_zero_iff.2 (max_lt ?_ ?_))).1 p
    exacts [(mem_ball_zero_iff.1 hq).trans_le (min_le_left _ _),
      (mem_ball_zero_iff.1 hz).trans_le (min_le_left _ _)]
  have hqO {q : Q} (hq : q ∈ ball (0 : Q) (min r' ρ)) : O ∈ 𝓝 q := by
    refine (hr (q, 0) (mem_ball_zero_iff.2 (max_lt ?_ ?_))).2
    exacts [(mem_ball_zero_iff.1 hq).trans_le (min_le_left _ _), norm_zero.trans_lt hr']
  have hz {z : Fin n → ℂ} (hz : z ∈ ball (0 : Fin n → ℂ) (min r' ρ)) : z ∈ ball (0 : Fin n → ℂ) ρ :=
    ball_subset_ball (min_le_right _ _) hz
  have hA {q : Q} (hq : q ∈ ball (0 : Q) (min r' ρ)) (p : S) {z : Fin n → ℂ}
      (hz : z ∈ ball (0 : Fin n → ℂ) (min r' ρ)) (e : E) :
      structureAt (J' q p) (F p z) (structureAt (J' q p) (F p z) e) = -e := by
    obtain ⟨p₀, ⟨O, hO, h1, -⟩, h2⟩ := hgood hq p hz
    have h3 : J' q p (F p z) = J' q p₀ (F p z) := h2.self_of_nhds
    rw [structureAt, h3]
    exact congrArg (fun L : E →L[ℝ] E => L e) ((h1 q (mem_of_mem_nhds hO)).comp_self _)
  refine ⟨min r' ρ, lt_min hr' hF.pos, min_le_right _ _, lt_min hr' hF.pos, ?_, ?_, ?_,
    fun q hq p v => hj1 q (mem_of_mem_nhds (hqO hq)) p v, fun q hq p z hz' w => ?_,
    fun q hq p z hz' => ?_, fun p => ?_⟩
  · exact hj2.mono (prod_mono (fun q hq => mem_of_mem_nhds (hqO hq)) subset_rfl)
  · rintro ⟨q, p, z⟩ ⟨hq, -, hz'⟩
    have hFs := hF.contMDiffAt (p := p) (hz hz')
    have h3 (c : Fin n → ℂ) := (contMDiffAt_fibreDeriv hFs c).comp (q, (p, z))
      (contMDiffAt_snd (I := 𝓘(ℝ, Q)))
    have h4 (c : Fin n → ℂ) : ContMDiffAt (𝓘(ℝ, Q).prod ((𝓡∂ 2).prod 𝓘(ℝ, Fin n → ℂ)))
        𝓘(ℝ, Fin n → ℂ) ∞ (fun x : Q × S × (Fin n → ℂ) =>
          (ContinuousLinearMap.id ℝ (Fin n → ℂ) - (a x.2.1).comp (b x.2.1)) c) (q, (p, z)) := by
      refine contMDiffAt_const.sub ?_
      exact ((h.contMDiff_comp.comp (contMDiff_fst.comp contMDiff_snd)).clm_apply contMDiff_const) _
    obtain ⟨p₀, hp₀, hp⟩ := hgood hq p hz'
    refine (contMDiffAt_clm fun c => contMDiffAt_of_field_apply
      (g := fun x : Q × S × (Fin n → ℂ) => F x.2.1 x.2.2)
      (M := fun x => fibreDeriv F x.2.1 x.2.2)
      (π := fun x => .id ℝ (Fin n → ℂ) - (a x.2.1).comp (b x.2.1)) h3 h4 (fun v hv hv' => ?_) ?_
      ?_).contMDiffWithinAt
    · exact eq_zero_of_apply (hF.eq_zero p z (hz hz')) hv (sub_eq_zero.1 hv').symm
    · refine (contMDiffAt_sheet_apply (x₀ := (q, (p, z))) (e := fun x => x.1) (s := fun x => x.2.1)
        hp₀ hp contMDiffAt_fst continuousAt_snd.fst (h3 c)).congr_of_eventuallyEq ?_
      filter_upwards [(isOpen_ball.preimage (continuous_snd.comp continuous_snd)).mem_nhds
        (show (q, (p, z)) ∈ _ from hz')] with x hx
      exact congrArg (fun v : E => (⟨F x.2.1 x.2.2, v⟩ : TangentBundle 𝓘(ℝ, E) X))
        (apply_pullbackStructure (h.map_structure _) (h.map_smul _)
          (hF.fibreDeriv_proj h.apply_apply (hz hx)) (hF.eq_zero _ _ (hz hx)) c)
    · refine ((contDiff_const_smul Complex.I).contMDiff.contMDiffAt.comp _
        (h4 c)).congr_of_eventuallyEq (.of_forall fun x => ?_)
      exact sub_pullbackStructure (h.apply_apply _) (h.map_structure _) (h.map_smul _) c
  · rintro ⟨q, w, z⟩ ⟨hq, -, hz'⟩
    have hFs := hF.contMDiffAt (p := w.1) (hz hz')
    let K := 𝓘(ℝ, Q).prod ((𝓡∂ 2).tangent.prod 𝓘(ℝ, Fin n → ℂ))
    have hpz : ContMDiffAt K ((𝓡∂ 2).prod 𝓘(ℝ, Fin n → ℂ)) ∞
        (fun x : Q × TangentBundle (𝓡∂ 2) S × (Fin n → ℂ) => (x.2.1.1, x.2.2)) (q, (w, z)) :=
      (((Bundle.contMDiff_proj _).comp (contMDiff_fst.comp contMDiff_snd)).prodMk
        (contMDiff_snd.comp contMDiff_snd)) _
    have h3 (c : Fin n → ℂ) := (contMDiffAt_fibreDeriv hFs c).comp (q, (w, z)) hpz
    have hab := h.contMDiff_comp.contMDiffAt.comp (q, (w, z)) (contMDiffAt_fst.comp (q, (w, z)) hpz)
    have h4 {ζ : Q × TangentBundle (𝓡∂ 2) S × (Fin n → ℂ) → Fin n → ℂ}
        (hζ : ContMDiffAt K 𝓘(ℝ, Fin n → ℂ) ∞ ζ (q, (w, z))) :
        ContMDiffAt K 𝓘(ℝ, Fin n → ℂ) ∞
          (fun x => (ContinuousLinearMap.id ℝ (Fin n → ℂ) - (a x.2.1.1).comp (b x.2.1.1)) (ζ x))
          (q, (w, z)) := hζ.sub (hab.clm_apply hζ)
    have hv : ContMDiffAt K (𝓡∂ 2).tangent ∞ (fun x : Q × TangentBundle (𝓡∂ 2) S × (Fin n → ℂ) =>
        (⟨x.2.1.1, x.2.1.2⟩ : TangentBundle (𝓡∂ 2) S)) (q, (w, z)) :=
      (contMDiff_fst.comp contMDiff_snd) _
    have hjv : ContMDiffAt K (𝓡∂ 2).tangent ∞ (fun x : Q × TangentBundle (𝓡∂ 2) S × (Fin n → ℂ) =>
        (⟨x.2.1.1, j x.1 x.2.1.1 x.2.1.2⟩ : TangentBundle (𝓡∂ 2) S)) (q, (w, z)) :=
      (hj2.contMDiffAt (x := (q, w)) (prod_mem_nhds (hqO hq) univ_mem)).comp (q, (w, z))
        (contMDiffAt_fst.prodMk hv)
    have h5 {ξ : Q × TangentBundle (𝓡∂ 2) S × (Fin n → ℂ) → EuclideanSpace ℝ (Fin 2)}
        (hξ : ContMDiffAt K (𝓡∂ 2).tangent ∞
          (fun x => (⟨x.2.1.1, ξ x⟩ : TangentBundle (𝓡∂ 2) S)) (q, (w, z))) :
        ContMDiffAt K 𝓘(ℝ, E).tangent ∞ (fun x => (⟨F x.2.1.1 x.2.2,
          (curveDeriv (fun p => F p x.2.2) x.2.1.1 (ξ x) : E)⟩ : TangentBundle 𝓘(ℝ, E) X))
          (q, (w, z)) :=
      (contMDiffAt_familyDeriv (K' := 𝓘(ℝ, Fin n → ℂ)) (f := fun z p => F p z)
        (v := (z, ⟨w.1, ξ (q, (w, z))⟩)) (hFs.comp (z, w.1)
          (contMDiffAt_snd.prodMk contMDiffAt_fst))).comp (q, (w, z))
            ((contMDiffAt_snd.comp (q, (w, z)) hpz).prodMk hξ)
    have h6 {ξ : Q × TangentBundle (𝓡∂ 2) S × (Fin n → ℂ) → EuclideanSpace ℝ (Fin 2)}
        (hξ : ContMDiffAt K (𝓡∂ 2).tangent ∞
          (fun x => (⟨x.2.1.1, ξ x⟩ : TangentBundle (𝓡∂ 2) S)) (q, (w, z))) :
        ContMDiffAt K 𝓘(ℝ, Fin n → ℂ) ∞
          (fun x => (τ x.1 x.2.1.1 - projDeriv a b x.2.1.1 x.2.2) (ξ x)) (q, (w, z)) := by
      refine ((hτ.contMDiffAt (x := (q, ⟨w.1, ξ (q, (w, z))⟩))).comp (q, (w, z))
        (contMDiffAt_fst.prodMk hξ)).sub ?_
      exact (contMDiffAt_mfderiv_family (K' := 𝓘(ℝ, Fin n → ℂ)) (f := fun z p => a p (b p z))
        (v := (z, ⟨w.1, ξ (q, (w, z))⟩)) (((h.contMDiff_comp.comp contMDiff_snd).clm_apply
          contMDiff_fst) _)).comp (q, (w, z)) ((contMDiffAt_snd.comp (q, (w, z)) hpz).prodMk hξ)
    obtain ⟨p₀, hp₀, hp⟩ := hgood hq w.1 hz'
    refine (contMDiffAt_of_field_apply
      (g := fun x : Q × TangentBundle (𝓡∂ 2) S × (Fin n → ℂ) => F x.2.1.1 x.2.2)
      (M := fun x => fibreDeriv F x.2.1.1 x.2.2)
      (π := fun x => .id ℝ (Fin n → ℂ) - (a x.2.1.1).comp (b x.2.1.1)) h3
      (fun c => h4 contMDiffAt_const) (fun v hv hv' => ?_) ?_ ?_).contMDiffWithinAt
    · exact eq_zero_of_apply (hF.eq_zero w.1 z (hz hz')) hv (sub_eq_zero.1 hv').symm
    · refine (contMDiffAt_field_add (h5 hv) (contMDiffAt_sheet_apply (x₀ := (q, (w, z)))
        (e := fun x => x.1) (s := fun x => x.2.1.1) hp₀ hp contMDiffAt_fst
          (contMDiffAt_fst.comp _ hpz).continuousAt (h5 hjv))).congr_of_eventuallyEq ?_
      filter_upwards [(isOpen_ball.preimage (continuous_snd.comp continuous_snd)).mem_nhds
        (show (q, (w, z)) ∈ _ from hz')] with x hx
      exact congrArg (fun v : E => (⟨F x.2.1.1 x.2.2, v⟩ : TangentBundle 𝓘(ℝ, E) X))
        (apply_pullbackForm (hF.fibreDeriv_proj h.apply_apply (hz hx)) (hF.eq_zero _ _ (hz hx))
          x.2.1.2)
    · refine (h4 ((h6 hv).add ((contDiff_const_smul Complex.I).contMDiff.contMDiffAt.comp _
        (h6 hjv)))).congr_of_eventuallyEq (.of_forall fun x => ?_)
      exact sub_pullbackForm (h.apply_apply _) _
  · exact pullbackStructure_pullbackStructure (h.apply_apply p) (h.map_structure p) (h.map_smul p)
      (hF.fibreDeriv_proj h.apply_apply (hz hz')) (hF.eq_zero p z (hz hz')) (hA hq p hz') w
  · exact ⟨⟨fun v w => map_add (pullbackForm _ _ _ _ _ _ _) v w,
      fun c v => map_smul (pullbackForm _ _ _ _ _ _ _) c v⟩, fun v =>
      pullbackForm_apply (h.apply_apply p) (h.map_structure p) (h.map_smul p)
        (hF.fibreDeriv_proj h.apply_apply (hz hz')) (hF.eq_zero p z (hz hz')) (hA hq p hz')
          (hj1 q (mem_of_mem_nhds (hqO hq)) p) v⟩
  · have h1 : fibreDeriv F p 0 = b p := (hF.hasMFDerivAt p).mfderiv
    have h3 : liftAlong (a p) (b p) = a p := by
      have h4 : (b p).comp (a p) = .id ℝ E := ContinuousLinearMap.ext (h.apply_apply p)
      rw [liftAlong, h4, ContinuousLinearMap.inverse_id, ContinuousLinearMap.comp_id]
    have h4 : structureAt (J' 0 p) (F p 0) = structureAt (J' 0 p) (u p) := by
      rw [hF.apply_zero]
    refine ⟨hj0 p, fun w => ?_, fun v => ?_⟩
    · have h5 : mapStructure J' a b F 0 (p, 0) w =
          a p (structureAt (J' 0 p) (u p) (b p w)) + Complex.I • (w - a p (b p w)) := by
        rw [mapStructure, pullbackStructure, h1, h3, h4]
        rfl
      rw [h5, h.map_structure]
      module
    · have h5 : curveDeriv (E := E) (fun p => F p 0) p = curveDeriv u p :=
        congrArg (fun f => curveDeriv (E := E) f p) (funext hF.apply_zero)
      have h6 : τ 0 p - projDeriv a b p 0 = 0 := by
        have h7 : (fun p => a p (b p 0)) = fun _ => 0 :=
          funext fun p => (congrArg (a p) (map_zero (b p))).trans (map_zero (a p))
        rw [hτ0, zero_sub, neg_eq_zero]
        have h8 (f : S → Fin n → ℂ) (hf : f = fun _ => 0) :
            (mfderiv (𝓡∂ 2) 𝓘(ℝ, Fin n → ℂ) f p : EuclideanSpace ℝ (Fin 2) →L[ℝ] (Fin n → ℂ)) = 0 :=
          hf ▸ mfderiv_const
        exact h8 _ h7
      have h7 (v : EuclideanSpace ℝ (Fin 2)) :
          structureAt (J' 0 p) (u p) (structureAt (J' 0 p) (u p) (curveDeriv u p v)) =
            -curveDeriv (E := E) u p v :=
        h4 ▸ hA (mem_ball_self (lt_min hr' hF.pos)) p (mem_ball_self (lt_min hr' hF.pos)) _
      have h8 (v : EuclideanSpace ℝ (Fin 2)) : mapForm J' j a b F τ 0 (⟨p, v⟩, 0) = 0 := by
        rw [mapForm, pullbackForm, h1, h3, h4, hj0, h5, h6]
        simp [hh, h7]
      exact h8 v

end BareCurves
