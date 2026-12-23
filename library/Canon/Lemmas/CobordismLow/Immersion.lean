import Canon.Lemmas.CobordismLow.FramedMap
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.LocallyConvex.HahnBanach
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# Images of framed surfaces under embeddings

A smooth map on a framed surface which is injective there, with injective differential on tangent
vectors and continuous inverse, has a framed surface as image, with the framing pushed forward by
the differential.

## Main results

* `CobordismLow.FramedSurface.exists_image`: the image of a framed surface.
-/

open Set Filter Topology
open scoped ContDiff

noncomputable section

namespace CobordismLow

/-- An inverse of a continuous map is continuous where its values lie locally in compact sets. -/
theorem continuousOn_of_leftInvOn_of_isCompact {X Y : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] [T2Space Y] {s : Set X} {t : Set Y} {f : X → Y} {g : Y → X}
    (hf : ContinuousOn f s) (hfi : InjOn f s) (hgm : MapsTo g t s) (hfg : LeftInvOn f g t)
    (h : ∀ y ∈ t, ∃ K ⊆ s, IsCompact K ∧ ∀ᶠ z in 𝓝[t] y, g z ∈ K) : ContinuousOn g t := by
  intro y hy
  obtain ⟨K, hKs, hK, hev⟩ := h y hy
  refine hK.tendsto_nhds_of_unique_mapClusterPt hev fun x hx hc ↦ hfi (hKs hx) (hgm hy) ?_
  rw [hfg hy]
  have hne : NeBot (𝓝 x ⊓ map g (𝓝[t] y)) := hc
  have hle : 𝓝 x ⊓ map g (𝓝[t] y) ≤ 𝓝[s] x :=
    le_inf inf_le_left (inf_le_right.trans (le_principal_iff.2
      (mem_map.2 (eventually_nhdsWithin_of_forall hgm))))
  have h1 : map f (𝓝 x ⊓ map g (𝓝[t] y)) ≤ 𝓝 (f x) :=
    (map_mono hle).trans (hf x (hKs hx))
  have h2 : map f (𝓝 x ⊓ map g (𝓝[t] y)) ≤ 𝓝 y := by
    refine (map_mono inf_le_right).trans ?_
    rw [map_map]
    exact (map_congr (eventually_nhdsWithin_of_forall fun z hz ↦ hfg hz)).le.trans
      (by simp [nhdsWithin_le_nhds])
  exact eq_of_nhds_neBot ((hne.map f).mono (le_inf h1 h2))

/-- An injective linear map from a finite-dimensional space has a continuous left inverse. -/
theorem exists_leftInverse_of_injective {E V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [NormedAddCommGroup V] [NormedSpace ℝ V] (L : E →L[ℝ] V)
    (hL : Function.Injective L) : ∃ P : V →L[ℝ] E, ∀ x, P (L x) = x := by
  obtain ⟨π, hπ⟩ :=
    Submodule.ClosedComplemented.of_finiteDimensional (𝕜 := ℝ) (LinearMap.range L.toLinearMap)
  refine ⟨((LinearEquiv.ofInjective L.toLinearMap
      hL).symm.toLinearMap.toContinuousLinearMap).comp π,
    fun x ↦ ?_⟩
  have h : π (L x) = LinearEquiv.ofInjective L.toLinearMap hL x :=
    hπ ⟨L x, LinearMap.mem_range_self _ x⟩
  simp [h]

variable {V V' : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup V']
  [NormedSpace ℝ V'] {d : ℕ} {S : Set V} {f : V → V'} {g : V' → V}

/-- The differential of a map read in a chart is its differential within the set after that of
the parametrisation. -/
theorem SubmanifoldChart.fderiv_comp_param (c : SubmanifoldChart d S) (hf : ContDiffOn ℝ ∞ f S)
    {x : Fin d → ℝ} (hx : x ∈ c.domain) (a : Fin d → ℝ) :
    fderiv ℝ (f ∘ c.param) x a = fderivWithin ℝ f S (c.param x) (fderiv ℝ c.param x a) := by
  have h := ((hf.differentiableOn (by simp) _ (c.param_mem x hx).1).hasFDerivWithinAt.comp x
    (c.differentiableAt_param hx).hasFDerivAt.hasFDerivWithinAt
    (fun y hy ↦ (c.param_mem y hy).1 : MapsTo c.param c.domain S)).hasFDerivAt
      (c.isOpen_domain.mem_nhds hx)
  rw [h.fderiv]
  rfl

/-- A chart of the image of a smooth map which is injective on tangent vectors, near a point at
which the inverse is continuous. -/
theorem exists_chart_image (hf : ContDiffOn ℝ ∞ f S)
    (hd : ∀ p ∈ S, ∀ w ∈ Submodule.span ℝ (tangentConeAt ℝ S p),
      fderivWithin ℝ f S p w = 0 → w = 0)
    (hgf : LeftInvOn g f S) (hgc : ContinuousOn g (f '' S))
    (c : SubmanifoldChart d S) {p : V} (hp : p ∈ S) (hc : p ∈ c.source) :
    ∃ c' : SubmanifoldChart d (f '' S), f p ∈ c'.source ∧ c'.param = f ∘ c.param ∧
      c'.domain ⊆ c.domain := by
  set x₀ := c.coord p
  have hx₀d : x₀ ∈ c.domain := c.coord_mem _ hc
  have hpx : c.param x₀ = p := c.param_coord _ ⟨hp, hc⟩
  set F := f ∘ c.param
  have hF : ContDiffOn ℝ ∞ F c.domain := c.contDiffOn_comp_param hf
  have hFat : ContDiffAt ℝ ∞ F x₀ := (hF x₀ hx₀d).contDiffAt (c.isOpen_domain.mem_nhds hx₀d)
  have hinj : Function.Injective (fderiv ℝ F x₀) := by
    refine (injective_iff_map_eq_zero _).2 fun a ha ↦ ?_
    rw [c.fderiv_comp_param hf hx₀d, hpx] at ha
    have hv0 := hd p hp _ (c.fderiv_param_mem_span ⟨hp, hc⟩ a) ha
    have := c.fderiv_coord_param hx₀d a
    rw [hv0, map_zero] at this
    exact this.symm
  obtain ⟨P, hP⟩ := exists_leftInverse_of_injective _ hinj
  have hG : ContDiffAt ℝ ∞ (P ∘ F) x₀ := P.contDiff.contDiffAt.comp x₀ hFat
  have hGd : HasFDerivAt (P ∘ F) (ContinuousLinearEquiv.refl ℝ (Fin d → ℝ) :
      (Fin d → ℝ) →L[ℝ] (Fin d → ℝ)) x₀ := by
    refine (P.hasFDerivAt.comp x₀ (hFat.differentiableAt (by simp)).hasFDerivAt).congr_fderiv
      (ContinuousLinearMap.ext fun a ↦ ?_)
    simp [hP]
  set e := hG.toOpenPartialHomeomorph (P ∘ F) hGd (by simp)
  have hex : x₀ ∈ e.source := hG.mem_toOpenPartialHomeomorph_source hGd (by simp)
  -- restrict to an open set of parameters on which the local inverse is smooth
  have hPF : ContDiffOn ℝ ∞ (P ∘ F) c.domain := P.contDiff.comp_contDiffOn hF
  set D := e.source ∩ (c.domain ∩ fderiv ℝ (P ∘ F) ⁻¹' range
    ((↑) : ((Fin d → ℝ) ≃L[ℝ] (Fin d → ℝ)) → (Fin d → ℝ) →L[ℝ] (Fin d → ℝ)))
  have hD : IsOpen D := e.open_source.inter
    ((hPF.continuousOn_fderiv_of_isOpen c.isOpen_domain (by simp)).isOpen_inter_preimage
      c.isOpen_domain ContinuousLinearEquiv.isOpen)
  have hDx : x₀ ∈ D := ⟨hex, hx₀d, _, hGd.fderiv.symm⟩
  set U'' := e.target ∩ e.symm ⁻¹' D
  have hU'' : IsOpen U'' := e.symm.isOpen_inter_preimage hD
  have hsmooth : ContDiffOn ℝ ∞ e.symm U'' := by
    rintro y ⟨hy, -, hyd, T, hT⟩
    have hat : ContDiffAt ℝ ∞ (P ∘ F) (e.symm y) :=
      (hPF _ hyd).contDiffAt (c.isOpen_domain.mem_nhds hyd)
    have hd' : HasFDerivAt (P ∘ F) (T : (Fin d → ℝ) →L[ℝ] (Fin d → ℝ)) (e.symm y) := by
      rw [hT]; exact (hat.differentiableAt (by simp)).hasFDerivAt
    exact (e.contDiffAt_symm hy hd' hat).contDiffWithinAt
  -- an open set cutting the image down to the part parametrised by `D`
  obtain ⟨O, hO, hOg⟩ : ∃ O : Set V', IsOpen O ∧
      O ∩ f '' S = f '' S ∩ g ⁻¹' (c.source ∩ c.coord ⁻¹' D) := by
    obtain ⟨O, hO, hOe⟩ := continuousOn_iff'.1 hgc _
      (c.contDiffOn_coord.continuousOn.isOpen_inter_preimage c.isOpen_source hD)
    exact ⟨O, hO, by rw [← hOe, inter_comm]⟩
  set src := O ∩ P ⁻¹' (U'' ∩ e.symm ⁻¹' (D ∩ F ⁻¹' O))
  have hFO : IsOpen (D ∩ F ⁻¹' O) :=
    (hF.mono fun x hx ↦ hx.2.1).continuousOn.isOpen_inter_preimage hD hO
  have hsrc : IsOpen src := by
    refine hO.inter (IsOpen.preimage P.continuous ?_)
    exact (e.continuousOn_symm.mono fun y hy ↦ hy.1).isOpen_inter_preimage hU'' hFO
  refine ⟨{
    domain := D ∩ F ⁻¹' O
    source := src
    param := F
    coord := e.symm ∘ P
    isOpen_domain := hFO
    isOpen_source := hsrc
    contDiffOn_param := hF.mono fun x hx ↦ hx.1.2.1
    contDiffOn_coord := hsmooth.comp P.contDiff.contDiffOn fun y hy ↦ hy.2.1
    param_mem := fun x hx ↦ by
      have hsymm : e.symm (P (F x)) = x := e.left_inv hx.1.1
      refine ⟨⟨c.param x, (c.param_mem x hx.1.2.1).1, rfl⟩, hx.2,
        ⟨e.map_source hx.1.1, ?_⟩, ?_⟩
      · change e.symm (P (F x)) ∈ D
        rw [hsymm]; exact hx.1
      · change e.symm (P (F x)) ∈ D ∩ F ⁻¹' O
        rw [hsymm]; exact hx
    coord_mem := fun y hy ↦ hy.2.2
    coord_param := fun x hx ↦ e.left_inv hx.1.1
    param_coord := ?_ }, ?_, rfl, fun x hx ↦ hx.1.2.1⟩
  · rintro y ⟨hy, hyO, hyP⟩
    have hg' : g y ∈ c.source ∩ c.coord ⁻¹' D := ((Set.ext_iff.1 hOg y).1 ⟨hyO, hy⟩).2
    obtain ⟨z, hz, rfl⟩ := hy
    rw [hgf hz] at hg'
    have hFz : F (c.coord z) = f z := congrArg f (c.param_coord z ⟨hz, hg'.1⟩)
    have : e.symm (P (f z)) = c.coord z := by
      rw [← hFz]
      exact e.left_inv hg'.2.1
    change F (e.symm (P (f z))) = f z
    rw [this, hFz]
  · have hfO : f p ∈ O := ((Set.ext_iff.1 hOg (f p)).2
      ⟨mem_image_of_mem f hp, by rw [mem_preimage, hgf hp]; exact ⟨hc, hDx⟩⟩).1
    have hFx : F x₀ = f p := congrArg f hpx
    have hP' : e.symm (P (f p)) = x₀ := by rw [← hFx]; exact e.left_inv hex
    refine ⟨hfO, ⟨by rw [← hFx]; exact e.map_source hex, by rw [mem_preimage, hP']; exact hDx⟩, ?_⟩
    change e.symm (P (f p)) ∈ D ∩ F ⁻¹' O
    rw [hP']
    exact ⟨hDx, by rw [mem_preimage, hFx]; exact hfO⟩

namespace FramedSurface

variable {F : FramedSurface} {f g : SurfaceSpace → SurfaceSpace}

/-- The image of a framed surface under a smooth map which is injective on it and on its tangent
vectors and has continuous inverse is a framed surface, and the map and its inverse are framed
maps between the two. -/
theorem exists_image (hf : ContDiffOn ℝ ∞ f F.carrier)
    (hd : ∀ p ∈ F.carrier, ∀ w ∈ Submodule.span ℝ (tangentConeAt ℝ F.carrier p),
      fderivWithin ℝ f F.carrier p w = 0 → w = 0)
    (hgf : LeftInvOn g f F.carrier) (hgc : ContinuousOn g (f '' F.carrier)) :
    ∃ T : FramedSurface, T.carrier = f '' F.carrier ∧ IsFramedMap f F T ∧ IsFramedMap g T F := by
  have hgm : MapsTo g (f '' F.carrier) F.carrier := by
    rintro _ ⟨p, hp, rfl⟩
    rwa [hgf hp]
  have hfg : LeftInvOn f g (f '' F.carrier) := by
    rintro _ ⟨p, hp, rfl⟩
    rw [hgf hp]
  have hdf : ∀ p ∈ F.carrier, DifferentiableWithinAt ℝ f F.carrier p := fun p hp ↦
    (hf p hp).differentiableWithinAt (by simp)
  have hsub : IsSubmanifold 2 (f '' F.carrier) := by
    rintro _ ⟨p, hp, rfl⟩
    obtain ⟨c, hc⟩ := F.isSubmanifold p hp
    obtain ⟨c', hc', -, -⟩ := exists_chart_image hf hd hgf hgc c hp hc
    exact ⟨c', hc'⟩
  have hgs : ContDiffOn ℝ ∞ g (f '' F.carrier) := by
    rintro _ ⟨p, hp, rfl⟩
    obtain ⟨c, hc⟩ := F.isSubmanifold p hp
    obtain ⟨c', hc', hparam, hdom⟩ := exists_chart_image hf hd hgf hgc c hp hc
    have he : ∀ y ∈ f '' F.carrier ∩ c'.source, g y = c.param (c'.coord y) := fun y hy ↦ by
      have hx := hdom (c'.coord_mem y hy.2)
      conv_lhs => rw [← c'.param_coord y hy, hparam]
      exact hgf (c.param_mem _ hx).1
    have h : ContDiffOn ℝ ∞ g (f '' F.carrier ∩ c'.source) :=
      ((c.contDiffOn_param.comp c'.contDiffOn_coord fun y hy ↦ hdom (c'.coord_mem y hy)).mono
        inter_subset_right).congr he
    exact (h _ ⟨mem_image_of_mem f hp, hc'⟩).mono_of_mem_nhdsWithin
      (inter_mem_nhdsWithin _ (c'.isOpen_source.mem_nhds hc'))
  set D : SurfaceSpace → Fin 2 → SurfaceSpace := fun q i ↦
    fderivWithin ℝ f F.carrier (g q) (F.frame (g q) i) with hD
  have hframe : ∀ q ∈ f '' F.carrier, IsTangentFrame (f '' F.carrier) q (D q) := by
    intro q hq
    have h := (F.isTangentFrame (g q) (hgm hq)).map (hdf _ (hgm hq)).hasFDerivWithinAt
      (mapsTo_image f F.carrier) fun v hv w hw e ↦
        sub_eq_zero.1 (hd _ (hgm hq) _ (Submodule.sub_mem _ hv hw) (by rw [map_sub, e, sub_self]))
    rwa [hfg hq] at h
  have hDs : ContDiffOn ℝ ∞ D (f '' F.carrier) := contDiffOn_pi.2 fun i ↦
    (F.isSubmanifold.contDiffOn_fderivWithin_apply hf).comp
      (hgs.prodMk ((contDiffOn_pi.1 F.contDiffOn_frame i).comp hgs hgm))
      fun q hq ↦ ⟨hgm hq, (F.isTangentFrame _ (hgm hq)).2.2 i⟩
  classical
  let T : FramedSurface :=
    { carrier := f '' F.carrier
      frame := fun q ↦ if q ∈ f '' F.carrier then D q else 0
      isSubmanifold := hsub
      contDiffOn_frame := hDs.congr fun q hq ↦ if_pos hq
      isTangentFrame := fun q hq ↦ by
        show IsTangentFrame (f '' F.carrier) q (if q ∈ f '' F.carrier then D q else 0)
        rw [if_pos hq]
        exact hframe q hq
      frame_eq_zero := fun q hq ↦ if_neg hq }
  have hfT : IsFramedMap f F T := ⟨mapsTo_image f F.carrier, hf, fun p hp i ↦ by
    change _ = (if f p ∈ f '' F.carrier then D (f p) else 0) i
    rw [if_pos (mem_image_of_mem f hp)]
    simp only [hD, hgf hp]⟩
  exact ⟨T, rfl, hfT, hfT.inverse hgm hgs hgf hfg⟩

end FramedSurface

end CobordismLow
