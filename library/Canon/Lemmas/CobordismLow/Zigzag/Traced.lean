import Canon.CobordismLow.Framed.DisjointUnion
import Canon.Lemmas.CobordismLow.Curves
import Canon.Lemmas.CobordismLow.SurfaceImage

/-!
# Surfaces traced by parametrised curves

Over some times a height-invariant surface may be the product of the line of heights with a
parametrised curve, framed by the height and a multiple of the velocity. Such descriptions pass
through restrictions, translations, unions and images, and identify a surface with a curve
surface.

## Main definitions

* `CobordismLow.FramedSurface.IsTraced`: the description over a set of times.

## Main results

* `CobordismLow.FramedSurface.IsTraced.eq_curveSurface`: a surface traced at all times.
-/

open Set Topology Filter
open scoped ContDiff

noncomputable section

namespace CobordismLow.FramedSurface

open Models

/-- Over the times `T` the surface is the product of the line of heights with the curve `γ` on
the parameters `I`, framed by the height and `σ` times the velocity. -/
structure IsTraced (S : FramedSurface) (γ : ℝ → ℝ × Ambient) (σ : ℝ) (T I : Set ℝ) : Prop where
  time_mem : ∀ r ∈ I, (γ r).1 ∈ T
  differentiableAt : ∀ r ∈ I, DifferentiableAt ℝ γ r
  frame : ∀ r ∈ I, ∀ s, ((s, γ r) : SurfaceSpace) ∈ S.carrier ∧
    S.frame (s, γ r) = ![((1 : ℝ), ((0 : ℝ), (0 : Ambient))), (0, σ • deriv γ r)]
  exists_param : ∀ q ∈ S.carrier, q.2.1 ∈ T → ∃ r ∈ I, γ r = q.2

namespace IsTraced

variable {S S' : FramedSurface} {γ γ' : ℝ → ℝ × Ambient} {σ : ℝ} {T T' I I' : Set ℝ}

/-- A curve surface framed by the height and a multiple of the velocity is traced by its curve. -/
theorem curveSurface (C : RetractedCurve) (σ : ℝ)
    (hLI : LinearIndependent ℝ ![((1 : ℝ), (0 : ℝ)), (0, σ)]) :
    IsTraced (Models.curveSurface C (fun _ ↦ ![(1, 0), (0, σ)]) contDiff_const fun _ ↦ hLI)
      C.param σ univ univ where
  time_mem _ _ := trivial
  differentiableAt r _ := C.contDiff_param.differentiable (by simp) r
  frame r _ s := by
    have hq : ((s, C.param r) : SurfaceSpace) ∈ C.product := congrArg C.param (C.coord_param r)
    refine ⟨hq, (curveSurface_frame hq).trans (funext fun i ↦ ?_)⟩
    fin_cases i <;> simp [C.coord_param, Prod.mk_zero_zero]
  exists_param q hq _ := ⟨C.coord q.2, trivial, hq⟩

/-- A curve equal nearby traces the same. -/
theorem congr (h : IsTraced S γ σ T I) (he : ∀ r ∈ I, γ' =ᶠ[𝓝 r] γ) : IsTraced S γ' σ T I where
  time_mem r hr := (he r hr).eq_of_nhds ▸ h.time_mem r hr
  differentiableAt r hr := (h.differentiableAt r hr).congr_of_eventuallyEq (he r hr)
  frame r hr s := by
    rw [(he r hr).eq_of_nhds, (he r hr).deriv_eq]
    exact h.frame r hr s
  exists_param q hq ht := (h.exists_param q hq ht).imp fun r hr ↦
    ⟨hr.1, ((he r hr.1).eq_of_nhds).trans hr.2⟩

/-- Fewer times, with the parameters of these times. -/
theorem mono (h : IsTraced S γ σ T I) (hT : T' ⊆ T) (hI : I' ⊆ I)
    (hiff : ∀ r ∈ I, (γ r).1 ∈ T' ↔ r ∈ I') : IsTraced S γ σ T' I' where
  time_mem r hr := (hiff r (hI hr)).2 hr
  differentiableAt r hr := h.differentiableAt r (hI hr)
  frame r hr := h.frame r (hI hr)
  exists_param q hq ht := by
    obtain ⟨r, hr, hγ⟩ := h.exists_param q hq (hT ht)
    exact ⟨r, (hiff r hr).1 (hγ ▸ ht), hγ⟩

/-- Surfaces that agree over the times are traced alike. -/
theorem agree (h : IsTraced S γ σ T I) {U : Set SurfaceSpace} (hS : AgreeOn U S' S)
    (hU : ∀ q : SurfaceSpace, q.2.1 ∈ T → q ∈ U) : IsTraced S' γ σ T I where
  time_mem := h.time_mem
  differentiableAt := h.differentiableAt
  frame r hr s := by
    obtain ⟨e, e'⟩ := hS ((s, γ r) : SurfaceSpace) (hU _ (h.time_mem r hr))
    exact ⟨e.2 (h.frame r hr s).1, e'.trans (h.frame r hr s).2⟩
  exists_param q hq ht := h.exists_param q ((hS q (hU q ht)).1.1 hq) ht

/-- An affine change of the parameter. -/
theorem reparam (h : IsTraced S γ σ T I) {ε d σ' : ℝ} (hε : ε ≠ 0) (hσ : σ' * ε = σ) :
    IsTraced S (fun r ↦ γ (ε * r + d)) σ' T ((fun r ↦ ε * r + d) ⁻¹' I) where
  time_mem r hr := h.time_mem _ hr
  differentiableAt r hr := (h.differentiableAt _ hr).comp r (f := fun r : ℝ ↦ ε * r + d)
    (by fun_prop)
  frame r hr s := by
    have hd : HasDerivAt (fun r ↦ γ (ε * r + d)) (ε • deriv γ (ε * r + d)) r :=
      (h.differentiableAt _ hr).hasDerivAt.scomp r
        (by simpa using ((hasDerivAt_id r).const_mul ε).add_const d)
    rw [hd.deriv, smul_smul, hσ]
    exact h.frame _ hr s
  exists_param q hq ht := by
    obtain ⟨r, hr, hγ⟩ := h.exists_param q hq ht
    have e : ε * ((r - d) / ε) + d = r := by field_simp; ring
    exact ⟨(r - d) / ε, show ε * _ + d ∈ I by rwa [e], by simp only [e, hγ]⟩

/-- Moving in time. -/
theorem translate (h : IsTraced S γ σ T I) (c : ℝ) :
    IsTraced (S.translate 0 c) (fun r ↦ γ r + (c, (0 : Ambient))) σ ((· + c) '' T) I where
  time_mem r hr := ⟨_, h.time_mem r hr, rfl⟩
  differentiableAt r hr := (h.differentiableAt r hr).add_const _
  frame r hr s := by
    rw [mem_translate, frame_translate, deriv_add_const]
    simpa using h.frame r hr s
  exists_param q hq := by
    rintro ⟨t, ht, htq : t + c = q.2.1⟩
    obtain ⟨r, hr, hγ⟩ := h.exists_param _ (mem_translate.1 hq)
      (by simpa [show q.2.1 - c = t by linarith] using ht)
    exact ⟨r, hr, by rw [hγ]; simp⟩

/-- Images under maps of the time and the position. -/
theorem map (h : IsTraced S γ σ T I) (G : Retractable SurfaceSpace SurfaceSpace)
    {hS : S.carrier ⊆ G.source}
    {f : ℝ × Ambient → ℝ × Ambient} (hf : Differentiable ℝ f)
    (hG : ∀ q : SurfaceSpace, G.toFun q = (q.1, f q.2))
    (hT : ∀ p : ℝ × Ambient, (f p).1 ∈ T' ↔ p.1 ∈ T) :
    IsTraced (S.map G hS) (f ∘ γ) σ T' I where
  time_mem r hr := (hT _).2 (h.time_mem r hr)
  differentiableAt r hr := (hf _).comp r (h.differentiableAt r hr)
  frame r hr s := by
    obtain ⟨hm, hfr⟩ := h.frame r hr s
    have e : ((s, (f ∘ γ) r) : SurfaceSpace) = G.toFun (s, γ r) :=
        (hG ((s, γ r) : SurfaceSpace)).symm
    refine ⟨e ▸ mem_image_of_mem _ hm, funext fun i ↦ ?_⟩
    rw [e, frame_map_apply _ _ hm, hfr]
    have hd : HasFDerivAt G.toFun ((ContinuousLinearMap.fst ℝ ℝ (ℝ × Ambient)).prod
        ((fderiv ℝ f (γ r)).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × Ambient))))
        ((s, γ r) : SurfaceSpace) := by
      rw [show G.toFun = fun q : SurfaceSpace ↦ ((q.1, f q.2) : SurfaceSpace) from funext hG]
      exact hasFDerivAt_fst.prodMk ((hf (γ r)).hasFDerivAt.comp ((s, γ r) : SurfaceSpace)
        hasFDerivAt_snd)
    rw [hd.fderiv, ((hf (γ r)).hasFDerivAt.comp_hasDerivAt r
      (h.differentiableAt r hr).hasDerivAt).deriv]
    fin_cases i <;> simp [Prod.mk_zero_zero]
  exists_param := by
    rintro _ ⟨p, hp, rfl⟩ ht
    rw [hG] at ht ⊢
    exact (h.exists_param p hp ((hT _).1 ht)).imp fun r hr ↦ ⟨hr.1, congrArg f hr.2⟩

/-- Two traces make one of a disjoint union, if one curve is the two tagged. -/
theorem disjUnion (h : IsTraced S γ σ T I) (h' : IsTraced S' γ' σ T I') {δ : ℝ → ℝ × Ambient}
    (hl : ∀ r ∈ I, δ =ᶠ[𝓝 r] fun x ↦ ((γ x).1, pointTag 0 (γ x).2))
    (hr : ∀ r ∈ I', δ =ᶠ[𝓝 r] fun x ↦ ((γ' x).1, pointTag 1 (γ' x).2)) :
    IsTraced (S.disjUnion S') δ σ T (I ∪ I') := by
  have tag : ∀ (b : ℝ) {η : ℝ → ℝ × Ambient} {r : ℝ}, DifferentiableAt ℝ η r →
      HasDerivAt (fun x ↦ ((η x).1, pointTag b (η x).2))
        ((deriv η r).1, shiftCoords (deriv η r).2) r := fun b {η r} hη ↦ by
    refine ((ContinuousLinearMap.fst ℝ ℝ Ambient).hasFDerivAt.comp_hasDerivAt r
      hη.hasDerivAt).prodMk ?_
    exact ((shiftCoords.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt r
      ((ContinuousLinearMap.snd ℝ ℝ Ambient).hasFDerivAt.comp_hasDerivAt r
        hη.hasDerivAt)).const_add (b • tagAxis))
  refine ⟨?_, ?_, ?_, fun q hq ht ↦ ?_⟩
  · rintro r (hrI | hrI)
    · rw [(hl r hrI).eq_of_nhds]
      exact h.time_mem r hrI
    · rw [(hr r hrI).eq_of_nhds]
      exact h'.time_mem r hrI
  · rintro r (hrI | hrI)
    · exact (tag 0 (h.differentiableAt r hrI)).differentiableAt.congr_of_eventuallyEq (hl r hrI)
    · exact (tag 1 (h'.differentiableAt r hrI)).differentiableAt.congr_of_eventuallyEq (hr r hrI)
  · rintro r (hrI | hrI) s
    · rw [(hl r hrI).eq_of_nhds, (hl r hrI).deriv_eq, (tag 0 (h.differentiableAt r hrI)).deriv]
      obtain ⟨hm, hf⟩ := h.frame r hrI s
      have e : ((s, ((γ r).1, pointTag 0 (γ r).2)) : SurfaceSpace) = surfaceTag 0 (s, γ r) := rfl
      rw [e]
      refine ⟨(surfaceTag_mem_disjUnion_left S S').2 hm, funext fun i ↦ ?_⟩
      rw [frame_disjUnion_left, hf]
      fin_cases i <;> simp [surfaceShift_apply]
    · rw [(hr r hrI).eq_of_nhds, (hr r hrI).deriv_eq, (tag 1 (h'.differentiableAt r hrI)).deriv]
      obtain ⟨hm, hf⟩ := h'.frame r hrI s
      have e : ((s, ((γ' r).1, pointTag 1 (γ' r).2)) : SurfaceSpace) = surfaceTag 1 (s, γ' r) := rfl
      rw [e]
      refine ⟨(surfaceTag_mem_disjUnion_right S S').2 hm, funext fun i ↦ ?_⟩
      rw [frame_disjUnion_right, hf]
      fin_cases i <;> simp [surfaceShift_apply]
  · rcases (mem_disjUnion _ _).1 hq with ⟨p, hp, rfl⟩ | ⟨p, hp, rfl⟩
    · obtain ⟨r, hrI, hγ⟩ := h.exists_param p hp ht
      exact ⟨r, .inl hrI, by rw [(hl r hrI).eq_of_nhds, hγ]; rfl⟩
    · obtain ⟨r, hrI, hγ⟩ := h'.exists_param p hp ht
      exact ⟨r, .inr hrI, by rw [(hr r hrI).eq_of_nhds, hγ]; rfl⟩

/-- Two sets of times. -/
theorem union (h : IsTraced S γ σ T I) (h' : IsTraced S γ σ T' I') :
    IsTraced S γ σ (T ∪ T') (I ∪ I') where
  time_mem r hr := hr.elim (fun e ↦ .inl (h.time_mem r e)) fun e ↦ .inr (h'.time_mem r e)
  differentiableAt r hr := hr.elim (h.differentiableAt r) (h'.differentiableAt r)
  frame r hr := hr.elim (h.frame r) (h'.frame r)
  exists_param q hq ht := ht.elim
    (fun e ↦ (h.exists_param q hq e).imp fun _ hr ↦ ⟨.inl hr.1, hr.2⟩)
    (fun e ↦ (h'.exists_param q hq e).imp fun _ hr ↦ ⟨.inr hr.1, hr.2⟩)

/-- A surface traced at all times by a retracted curve is its curve surface. -/
theorem eq_curveSurface {C : RetractedCurve} (h : IsTraced S C.param σ univ univ)
    (hLI : LinearIndependent ℝ ![((1 : ℝ), (0 : ℝ)), (0, σ)]) :
    S = Models.curveSurface C (fun _ ↦ ![(1, 0), (0, σ)]) contDiff_const fun _ ↦ hLI := by
  have h' := IsTraced.curveSurface C σ hLI
  refine ext_of_eqOn (Set.ext fun q ↦ ⟨fun hq ↦ ?_, fun hq ↦ ?_⟩) fun q hq ↦ ?_
  · obtain ⟨r, -, hr⟩ := h.exists_param q hq trivial
    have := (h'.frame r trivial q.1).1
    rwa [hr] at this
  · obtain ⟨r, -, hr⟩ := h'.exists_param q hq trivial
    have := (h.frame r trivial q.1).1
    rwa [hr] at this
  · obtain ⟨r, -, hr⟩ := h.exists_param q hq trivial
    have e : q = (q.1, C.param r) := Prod.ext rfl hr.symm
    rw [e, (h.frame r trivial q.1).2, (h'.frame r trivial q.1).2]

end IsTraced

/-- The sheet of one point is traced by the straight line at it. -/
theorem isTraced_sheet {X : FramedPoints} {u : Ambient} {σ : ℝ} (hX : X.carrier = {u})
    (hf : X.frame u = ![(1, 0), (0, σ)]) (T : Set ℝ) :
    IsTraced X.sheet (fun r ↦ (r, u)) σ T T where
  time_mem _ hr := hr
  differentiableAt r _ := by fun_prop
  frame r _ s := by
    refine ⟨show u ∈ X.carrier by simp [hX], funext fun i ↦ ?_⟩
    have hd : deriv (fun r : ℝ ↦ (r, u)) r = ((1 : ℝ), (0 : Ambient)) :=
      ((hasDerivAt_id r).prodMk (hasDerivAt_const r u)).deriv
    rw [hd]
    fin_cases i <;> simp [FramedPoints.sheet, hf, Prod.mk_zero_zero]
  exists_param q hq ht := by
    have h' : q.2.2 ∈ X.carrier := hq
    rw [hX, Finset.mem_singleton] at h'
    exact ⟨q.2.1, ht, Prod.ext rfl h'.symm⟩

end CobordismLow.FramedSurface
