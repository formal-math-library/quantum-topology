import Canon.Bridge.Proofs.HigherBord.Smoothing.DefectMap

/-!
# Maps controlled by reparametrisations

A map on a part of the fibre space times the parameters is controlled by a set of
reparametrisations when it is smooth along fibres and jointly smooth along each of them.  The
controlled maps are closed under the operations of calculus along the fibres, so what is built
from controlled data by formulas is controlled, and smoothing it keeps the parameters along
which the data were smooth.

## Main definitions

* `CobordismSingularities.StrataSmoothing.IsControlled Γ f W`

## Main results

* `IsControlled.comp`, `IsControlled.prodMk`, `IsControlled.fibreDeriv`: the closure properties.
-/

open Set Filter HigherBord Canon.Bordism
open scoped ContDiff Topology

namespace CobordismSingularities.StrataSmoothing

variable {E F G V : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G] [NormedAddCommGroup V]
  [NormedSpace ℝ V] {Γ : Set (V → V)} {f f' : E × V → F} {W W' : Set (E × V)}

/-- A map is smooth along fibres and jointly smooth along the reparametrisations in `Γ`. -/
structure IsControlled (Γ : Set (V → V)) (f : E × V → F) (W : Set (E × V)) : Prop where
  smooth : IsSmoothAlongFibres f W
  joint : ∀ ψ ∈ Γ, ContDiffOn ℝ ∞ (fun x : E × V ↦ f (x.1, ψ x.2))
    ((fun x : E × V ↦ (x.1, ψ x.2)) ⁻¹' W)

namespace IsControlled

/-- A controlled map is controlled on a smaller set. -/
theorem mono (h : IsControlled Γ f W) (hW : W' ⊆ W) : IsControlled Γ f W' :=
  ⟨h.smooth.mono hW, fun ψ hψ ↦ (h.joint ψ hψ).mono fun _ hx ↦ hW hx⟩

/-- A map equal to a controlled one on an open set is controlled there. -/
theorem congr (h : IsControlled Γ f W) (hW : IsOpen W) (he : EqOn f' f W) :
    IsControlled Γ f' W :=
  ⟨h.smooth.congr hW he, fun ψ hψ ↦ (h.joint ψ hψ).congr fun _ hx ↦ he hx⟩

/-- Being controlled is local. -/
theorem of_locally (hΓ : ∀ ψ ∈ Γ, Continuous ψ)
    (h : ∀ q ∈ W, ∃ U, IsOpen U ∧ q ∈ U ∧ IsControlled Γ f (W ∩ U)) :
    IsControlled Γ f W := by
  refine ⟨⟨fun q hq ↦ ?_, fun i q hq ↦ ?_⟩, fun ψ hψ x hx ↦ ?_⟩
  · obtain ⟨U, -, hqU, hU⟩ := h q hq
    exact hU.smooth.1 q ⟨hq, hqU⟩
  · obtain ⟨U, hUo, hqU, hU⟩ := h q hq
    exact (continuousWithinAt_inter (hUo.mem_nhds hqU)).1 (hU.smooth.2 i q ⟨hq, hqU⟩)
  · obtain ⟨U, hUo, hxU, hU⟩ := h (x.1, ψ x.2) hx
    have hc := hU.joint ψ hψ x ⟨hx, hxU⟩
    refine hc.mono_of_mem_nhdsWithin (inter_mem self_mem_nhdsWithin ?_)
    exact mem_nhdsWithin_of_mem_nhds
      ((hUo.preimage (continuous_fst.prodMk ((hΓ ψ hψ).comp continuous_snd))).mem_nhds hxU)

/-- A smooth map of the point alone is controlled. -/
theorem of_contDiffOn {g : E → F} {U : Set E} (hU : IsOpen U) (hg : ContDiffOn ℝ ∞ g U)
    (hW : ∀ q ∈ W, q.1 ∈ U) : IsControlled Γ (fun q : E × V ↦ g q.1) W :=
  ⟨IsSmoothAlongFibres.of_contDiffOn_fst hU hg hW,
    fun _ _ ↦ hg.comp contDiff_fst.contDiffOn fun _ hx ↦ hW _ hx⟩

/-- A smooth map of the point alone is controlled everywhere. -/
theorem of_contDiff {g : E → F} (hg : ContDiff ℝ ∞ g) :
    IsControlled Γ (fun q : E × V ↦ g q.1) W :=
  of_contDiffOn isOpen_univ hg.contDiffOn fun _ _ ↦ mem_univ _

/-- A pair of controlled maps is controlled. -/
theorem prodMk {g : E × V → G} (hf : IsControlled Γ f W) (hg : IsControlled Γ g W) :
    IsControlled Γ (fun q ↦ (f q, g q)) W :=
  ⟨isSmoothAlongFibres_iff_forall.2 fun k ↦
    (hf.smooth.contDiffAlongFibres k).prodMk (hg.smooth.contDiffAlongFibres k),
    fun ψ hψ ↦ (hf.joint ψ hψ).prodMk (hg.joint ψ hψ)⟩

/-- Controlled maps compose over the parameters. -/
theorem comp {U : Set (F × V)} {g : F × V → G} (hg : IsControlled Γ g U)
    (hf : IsControlled Γ f W) (hW : IsOpen W) (hU : IsOpen U)
    (hmap : MapsTo (fun q ↦ (f q, q.2)) W U) :
    IsControlled Γ (fun q ↦ g (f q, q.2)) W :=
  ⟨hg.smooth.comp hf.smooth hW hU hmap,
    fun ψ hψ ↦ (hg.joint ψ hψ).comp ((hf.joint ψ hψ).prodMk contDiff_snd.contDiffOn)
      fun _ hx ↦ hmap hx⟩

/-- A smooth function of controlled maps is controlled. -/
theorem comp_contDiffOn {g : F → G} {U : Set F} (hf : IsControlled Γ f W) (hW : IsOpen W)
    (hU : IsOpen U) (hg : ContDiffOn ℝ ∞ g U) (hmap : MapsTo f W U) :
    IsControlled Γ (fun q ↦ g (f q)) W :=
  (of_contDiffOn (W := U ×ˢ (univ : Set V)) hU hg fun _ hq ↦ hq.1).comp hf hW
    (hU.prod isOpen_univ) fun _ hq ↦ ⟨hmap hq, mem_univ _⟩

/-- A smooth function of controlled maps is controlled. -/
theorem comp_contDiff {g : F → G} (hf : IsControlled Γ f W) (hW : IsOpen W)
    (hg : ContDiff ℝ ∞ g) : IsControlled Γ (fun q ↦ g (f q)) W :=
  hf.comp_contDiffOn hW isOpen_univ hg.contDiffOn fun _ _ ↦ mem_univ _

/-- A linear function of a controlled map is controlled. -/
theorem comp_left (hf : IsControlled Γ f W) (L : F →L[ℝ] G) :
    IsControlled Γ (fun q ↦ L (f q)) W :=
  ⟨hf.smooth.comp_left L, fun ψ hψ ↦ L.contDiff.comp_contDiffOn (hf.joint ψ hψ)⟩

/-- A controlled map after a linear map of the fibre space is controlled. -/
theorem comp_right {E' : Type} [NormedAddCommGroup E'] [NormedSpace ℝ E'] (hW : IsOpen W)
    (hf : IsControlled Γ f W) (r : E' →L[ℝ] E) :
    IsControlled Γ (fun q : E' × V ↦ f (r q.1, q.2)) {q | (r q.1, q.2) ∈ W} :=
  ⟨hf.smooth.comp_right hW r, fun ψ hψ ↦
    (hf.joint ψ hψ).comp ((r.contDiff.comp contDiff_fst).prodMk contDiff_snd).contDiffOn
      fun _ hx ↦ hx⟩

/-- The sum of controlled maps is controlled. -/
theorem add (hf : IsControlled Γ f W) (hf' : IsControlled Γ f' W) (hW : IsOpen W) :
    IsControlled Γ (fun q ↦ f q + f' q) W :=
  (hf.prodMk hf').comp_contDiff hW (contDiff_fst.add contDiff_snd)

/-- The difference of controlled maps is controlled. -/
theorem sub (hf : IsControlled Γ f W) (hf' : IsControlled Γ f' W) (hW : IsOpen W) :
    IsControlled Γ (fun q ↦ f q - f' q) W :=
  (hf.prodMk hf').comp_contDiff hW (contDiff_fst.sub contDiff_snd)

/-- A controlled multiple of a controlled map is controlled. -/
theorem smul {c : E × V → ℝ} (hc : IsControlled Γ c W) (hf : IsControlled Γ f W)
    (hW : IsOpen W) : IsControlled Γ (fun q ↦ c q • f q) W :=
  (hc.prodMk hf).comp_contDiff hW (contDiff_fst.smul contDiff_snd)

/-- The value of a controlled operator at a controlled vector is controlled. -/
theorem clm_apply {A : E × V → F →L[ℝ] G} (hA : IsControlled Γ A W)
    (hf : IsControlled Γ f W) (hW : IsOpen W) : IsControlled Γ (fun q ↦ A q (f q)) W :=
  (hA.prodMk hf).comp_contDiff hW
    ((contDiff_fst (E := F →L[ℝ] G) (F := F)).clm_apply contDiff_snd)

/-- A controlled operator after a controlled operator is controlled. -/
theorem clm_comp {A : E × V → F →L[ℝ] G} {B : E × V → E →L[ℝ] F} (hA : IsControlled Γ A W)
    (hB : IsControlled Γ B W) (hW : IsOpen W) :
    IsControlled Γ (fun q ↦ (A q).comp (B q)) W :=
  (hA.prodMk hB).comp_contDiff hW
    ((contDiff_fst (E := F →L[ℝ] G) (F := E →L[ℝ] F)).clm_comp contDiff_snd)

/-- The derivative along fibres of a controlled map is controlled, the reparametrisations being
continuous. -/
theorem fibreDeriv (hf : IsControlled Γ f W) (hW : IsOpen W) (hΓ : ∀ ψ ∈ Γ, Continuous ψ) :
    IsControlled Γ (Canon.Bordism.fibreDeriv f) W := by
  refine ⟨hf.smooth.fibreDeriv hW, fun ψ hψ ↦ ?_⟩
  set W₀ : Set (E × V) := (fun x : E × V ↦ (x.1, ψ x.2)) ⁻¹' W
  have hW₀ : IsOpen W₀ :=
    hW.preimage (continuous_fst.prodMk ((hΓ ψ hψ).comp continuous_snd))
  have hd := (hf.joint ψ hψ).fderiv_of_isOpen hW₀ (m := ∞) (by simp)
  refine (hd.clm_comp (contDiffOn_const (c := ContinuousLinearMap.inl ℝ E V))).congr fun x hx ↦ ?_
  exact (HasFDerivAt.comp (g := fun y : E × V ↦ f (y.1, ψ y.2)) (f := fun e ↦ (e, x.2)) x.1
    (((hf.joint ψ hψ).contDiffAt (hW₀.mem_nhds hx)).differentiableAt (by simp)).hasFDerivAt
    (hasFDerivAt_prodMk_left x.1 x.2)).fderiv

end IsControlled

end CobordismSingularities.StrataSmoothing
