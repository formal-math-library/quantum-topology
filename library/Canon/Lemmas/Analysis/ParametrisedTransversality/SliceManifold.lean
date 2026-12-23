/-
Manifold structures on spaces with slices in Banach spaces.
-/
import Canon.FloerAnalysis.BanachSubmanifold
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Geometry.Manifold.Instances.Real
import Mathlib.Geometry.Manifold.IsManifold.Basic

/-!
# Manifolds from slices

A moduli space is a quotient that is identified, near each point, with the zeros of an equation on
a slice.  If these local pictures are submanifolds of dimension `n` of a Banach space and smooth
maps carry one to another, the space is a smooth manifold of dimension `n`.

## Main results

* `ParametrisedTransversality.exists_sliceChart`: a chart in `ℝ^n` from one slice.
* `ParametrisedTransversality.exists_isManifold_of_slices`: the smooth structure.
-/

open Set Filter Topology Module
open scoped ContDiff Manifold

namespace ParametrisedTransversality

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] {M : Type*} [TopologicalSpace M]

/-- **Chart from a slice.**  If an open subset `U` of `M` is embedded in `X` onto an
`n`-dimensional submanifold, there is a chart about each of its points which, with its inverse, is
smooth as seen in `X`. -/
theorem exists_sliceChart {n : ℕ} {U : Set M} (hU : IsOpen U) {s : M → X}
    (hs : IsEmbedding fun v : U => s v)
    (hsub : FloerAnalysis.IsBanachSubmanifold ∞ (EuclideanSpace ℝ (Fin n)) (s '' U)) {u : M} (hu : u ∈ U) :
    ∃ (e : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin n)))
      (F : X → EuclideanSpace ℝ (Fin n)) (G : EuclideanSpace ℝ (Fin n) → X),
      u ∈ e.source ∧ e.source ⊆ U ∧
      (∀ v ∈ e.source, e v = F (s v) ∧ ContDiffAt ℝ ∞ F (s v)) ∧
      ∀ w ∈ e.target, s (e.symm w) = G w ∧ ContDiffAt ℝ ∞ G w := by
  obtain ⟨φ, V, huφ, ⟨π, hπ⟩, ⟨L⟩, hφ, hφs, himg⟩ := hsub (s u) (mem_image_of_mem s hu)
  let F : X → EuclideanSpace ℝ (Fin n) := fun x => L (π (φ x))
  let G : EuclideanSpace ℝ (Fin n) → X := fun w => φ.symm (L.symm w : X)
  let W : Set M := U ∩ s ⁻¹' φ.source
  have hsc : ContinuousOn s U := continuousOn_iff_continuous_domRestrict.2 hs.continuous
  have hW : IsOpen W := hsc.isOpen_inter_preimage hU φ.open_source
  let O : Set (EuclideanSpace ℝ (Fin n)) := {w | (L.symm w : X) ∈ φ.target}
  have hO : IsOpen O := φ.open_target.preimage (by fun_prop)
  have hV : ∀ v ∈ W, φ (s v) ∈ φ.target ∧ φ (s v) ∈ V := fun v hv => by
    have h : φ (s v) ∈ φ '' (φ.source ∩ s '' U) :=
      mem_image_of_mem φ ⟨hv.2, mem_image_of_mem s hv.1⟩
    rwa [himg] at h
  have hLF : ∀ v ∈ W, (L.symm (F (s v)) : X) = φ (s v) := fun v hv => by
    simp only [F, ContinuousLinearEquiv.symm_apply_apply]
    exact congrArg Subtype.val (hπ ⟨_, (hV v hv).2⟩)
  have hG : ∀ w ∈ O, G w ∈ φ.source ∧ G w ∈ s '' U := fun w hw => by
    obtain ⟨x, hx, hxw⟩ : (L.symm w : X) ∈ φ '' (φ.source ∩ s '' U) := by
      rw [himg]
      exact ⟨hw, (L.symm w).2⟩
    have h : G w = x := by
      change φ.symm (L.symm w : X) = x
      rw [← hxw, φ.left_inv hx.1]
    rw [h]
    exact hx
  choose inv hinvU hinvs using fun w : O => (hG w w.2).2
  have hinvW : ∀ w, inv w ∈ W := fun w => ⟨hinvU w, by
    rw [mem_preimage, hinvs]
    exact (hG w w.2).1⟩
  have hFO : ∀ v : W, F (s v) ∈ O := fun v => by
    show (L.symm (F (s v)) : X) ∈ φ.target
    rw [hLF v v.2]
    exact (hV v v.2).1
  have hinj : ∀ a ∈ U, ∀ b ∈ U, s a = s b → a = b := fun a ha b hb h =>
    congrArg Subtype.val (hs.injective (a₁ := (⟨a, ha⟩ : U)) (a₂ := ⟨b, hb⟩) h)
  let h : W ≃ₜ O :=
    { toFun := fun v => ⟨F (s v), hFO v⟩
      invFun := fun w => ⟨inv w, hinvW w⟩
      left_inv := fun v => Subtype.ext (hinj _ (hinvU _) _ v.2.1 (by
        rw [hinvs]
        change φ.symm (L.symm (F (s v)) : X) = s v
        rw [hLF v v.2, φ.left_inv v.2.2]))
      right_inv := fun w => Subtype.ext (by
        change F (s (inv w)) = w
        rw [hinvs]
        change L (π (φ (φ.symm (L.symm (w : EuclideanSpace ℝ (Fin n)) : X)))) = _
        rw [φ.right_inv w.2, hπ, L.apply_symm_apply])
      continuous_toFun := by
        refine Continuous.subtype_mk ?_ hFO
        exact (L.continuous.comp π.continuous).comp (φ.continuousOn.comp_continuous
          (hsc.comp_continuous continuous_subtype_val fun v : W => v.2.1) fun v => v.2.2)
      continuous_invFun := by
        refine Continuous.subtype_mk ?_ hinvW
        have hc : Continuous fun w : O => (⟨inv w, hinvU w⟩ : U) := by
          rw [hs.continuous_iff]
          refine (φ.continuousOn_symm.comp_continuous (f := fun w : O =>
            (L.symm (w : EuclideanSpace ℝ (Fin n)) : X)) (by fun_prop) fun w => w.2).congr
            fun w => ?_
          exact (hinvs w).symm
        exact continuous_subtype_val.comp hc }
  have hWu : u ∈ W := ⟨hu, huφ⟩
  have : Nonempty W := ⟨⟨u, hWu⟩⟩
  have hf : IsOpenEmbedding fun v : W => (h v : EuclideanSpace ℝ (Fin n)) :=
    hO.isOpenEmbedding_subtypeVal.comp h.isOpenEmbedding
  let e : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin n)) :=
    ((⟨W, hW⟩ : TopologicalSpace.Opens M).openPartialHomeomorphSubtypeCoe this).symm.trans
      (hf.toOpenPartialHomeomorph _)
  have hes : e.source = W := by
    simp [e]
  have hev : ∀ v : W, e v = F (s v) := fun v => by
    change (h ((((⟨W, hW⟩ : TopologicalSpace.Opens M).openPartialHomeomorphSubtypeCoe this).symm)
      (v : M)) : EuclideanSpace ℝ (Fin n)) = _
    have h0 := ((⟨W, hW⟩ : TopologicalSpace.Opens M).openPartialHomeomorphSubtypeCoe this).left_inv
      (x := v) (by simp)
    rw [show (((⟨W, hW⟩ : TopologicalSpace.Opens M).openPartialHomeomorphSubtypeCoe this).symm)
      (v : M) = v from h0]
    rfl
  refine ⟨e, F, G, hes ▸ hWu, fun v hv => (hes ▸ hv : v ∈ W).1, fun v hv => ⟨?_, ?_⟩,
    fun w hw => ?_⟩
  · exact hev ⟨v, hes ▸ hv⟩
  · refine (L.contDiff.comp π.contDiff).contDiffAt.comp _ (hφ.contDiffAt ?_)
    exact φ.open_source.mem_nhds (hes ▸ hv : v ∈ W).2
  · have hv : e.symm w ∈ W := hes ▸ e.map_target hw
    have hew : F (s (e.symm w)) = w := (hev ⟨_, hv⟩).symm.trans (e.right_inv hw)
    have hwO : w ∈ O := hew ▸ hFO ⟨_, hv⟩
    refine ⟨?_, ?_⟩
    · calc s (e.symm w) = φ.symm (φ (s (e.symm w))) := (φ.left_inv hv.2).symm
        _ = φ.symm (L.symm (F (s (e.symm w))) : X) := by rw [hLF _ hv]
        _ = G w := by rw [hew]
    · exact ContDiffAt.comp w (hφs.contDiffAt (φ.open_target.mem_nhds hwO))
        (V.subtypeL.contDiff.comp L.symm.contDiff).contDiffAt

/-- **Manifold from slices.**  If `M` is covered by open sets embedded in `X` onto submanifolds
of dimension `n`, and near each common point a smooth map of `X` carries one embedding to the
other, then `M` is a smooth manifold of dimension `n`, in which the embeddings are smooth and
through which the smooth maps into a slice factor smoothly. -/
theorem exists_isManifold_of_slices {n : ℕ} {ι : Type*} (U : ι → Set M) (s : ι → M → X)
    (hU : ∀ i, IsOpen (U i)) (hcov : ∀ u, ∃ i, u ∈ U i)
    (hs : ∀ i, IsEmbedding fun v : U i => s i v)
    (hsub : ∀ i, FloerAnalysis.IsBanachSubmanifold ∞ (EuclideanSpace ℝ (Fin n)) (s i '' U i))
    (htrans : ∀ i j, ∀ u ∈ U i ∩ U j, ∃ T : X → X, ContDiffAt ℝ ∞ T (s i u) ∧
      ∀ᶠ v in 𝓝 u, s j v = T (s i v)) :
    ∃ _ : ChartedSpace (EuclideanSpace ℝ (Fin n)) M, IsManifold (𝓡 n) ∞ M ∧
      (∀ i, ∀ u ∈ U i, ContMDiffAt (𝓡 n) 𝓘(ℝ, X) ∞ (s i) u) ∧
      ∀ (k : ℕ) (f : EuclideanSpace ℝ (Fin k) → M) (p : EuclideanSpace ℝ (Fin k)) (i : ι),
        f p ∈ U i → ContinuousAt f p → ContDiffAt ℝ ∞ (s i ∘ f) p →
          ContMDiffAt (𝓡 k) (𝓡 n) ∞ f p := by
  choose idx hidx using hcov
  choose e F G hue heU hF hG using fun u =>
    exists_sliceChart (hU (idx u)) (hs (idx u)) (hsub (idx u)) (hidx u)
  let cs : ChartedSpace (EuclideanSpace ℝ (Fin n)) M :=
    { atlas := range e
      chartAt := e
      mem_chart_source := hue
      chart_mem_atlas := mem_range_self }
  refine ⟨cs, @isManifold_of_contDiffOn ℝ _ _ _ _ _ _ (𝓡 n) ∞ M _ cs ?_, ?_, ?_⟩
  rintro _ _ ⟨a, rfl⟩ ⟨b, rfl⟩
  simp only [modelWithCornersSelf_coe, modelWithCornersSelf_coe_symm, range_id, inter_univ,
    preimage_id, Function.comp_id, Function.id_comp]
  intro w hw
  rw [OpenPartialHomeomorph.trans_source, OpenPartialHomeomorph.symm_source] at hw
  obtain ⟨hwt, hwb⟩ := hw
  refine ContDiffAt.contDiffWithinAt ?_
  set v := (e a).symm w
  have hva : v ∈ (e a).source := (e a).map_target hwt
  obtain ⟨T, hT, hTeq⟩ := htrans (idx a) (idx b) v ⟨heU a hva, heU b hwb⟩
  have hGv : s (idx a) v = G a w := (hG a w hwt).1
  have hTv : s (idx b) v = T (s (idx a) v) := hTeq.self_of_nhds
  have hd : ContDiffAt ℝ ∞ (fun z => F b (T (G a z))) w := by
    have hFb : ContDiffAt ℝ ∞ (F b) (T (G a w)) := by
      rw [← hGv, ← hTv]
      exact (hF b v hwb).2
    exact hFb.comp w (ContDiffAt.comp w (hGv ▸ hT) (hG a w hwt).2)
  refine hd.congr_of_eventuallyEq ?_
  have hc : ContinuousAt (e a).symm w := (e a).continuousAt_symm hwt
  filter_upwards [(e a).open_target.mem_nhds hwt, hc.eventually hTeq,
    hc.preimage_mem_nhds ((e b).open_source.mem_nhds hwb)] with z hz hzT hzb
  rw [OpenPartialHomeomorph.trans_apply, (hF b _ hzb).1, hzT, (hG a z hz).1]
  · -- the embeddings are smooth
    intro i u hu
    obtain ⟨T, hT, hTeq⟩ := htrans (idx u) i u ⟨hidx u, hu⟩
    have hwt : e u u ∈ (e u).target := (e u).map_source (hue u)
    have hs₀ : s (idx u) u = G u (e u u) := by
      rw [← (hG u _ hwt).1, (e u).left_inv (hue u)]
    rw [contMDiffAt_iff]
    refine ⟨(continuousOn_iff_continuous_domRestrict.2 (hs i).continuous).continuousAt
      ((hU i).mem_nhds hu), ?_⟩
    simp only [extChartAt, modelWithCornersSelf_partialEquiv, OpenPartialHomeomorph.extend,
      PartialEquiv.trans_refl, Function.id_comp, modelWithCornersSelf_coe,
      range_id, OpenPartialHomeomorph.toFun_eq_coe, OpenPartialHomeomorph.coe_toPartialEquiv_symm,
      OpenPartialHomeomorph.refl_apply, chartAt_self_eq]
    refine ((ContDiffAt.comp (e u u) (hs₀ ▸ hT) (hG u _ hwt).2).congr_of_eventuallyEq
      ?_).contDiffWithinAt
    have hc := (e u).continuousAt_symm hwt
    rw [ContinuousAt, (e u).left_inv (hue u)] at hc
    filter_upwards [(e u).open_target.mem_nhds hwt, hc.eventually hTeq] with w hw hwT
    show s i ((e u).symm w) = T (G u w)
    rw [hwT, (hG u w hw).1]
  · -- smooth maps into a slice
    intro k f p i hi hc hsf
    obtain ⟨T, hT, hTeq⟩ := htrans i (idx (f p)) (f p) ⟨hi, hidx (f p)⟩
    rw [contMDiffAt_iff]
    refine ⟨hc, ?_⟩
    simp only [extChartAt, modelWithCornersSelf_partialEquiv, OpenPartialHomeomorph.extend,
      PartialEquiv.trans_refl, modelWithCornersSelf_coe, range_id, chartAt_self_eq,
      OpenPartialHomeomorph.refl_partialEquiv, PartialEquiv.refl_coe, PartialEquiv.refl_symm,
      Function.comp_id, OpenPartialHomeomorph.toFun_eq_coe, id_eq]
    have hF' : ContDiffAt ℝ ∞ (F (f p)) (T (s i (f p))) := by
      rw [← hTeq.self_of_nhds]
      exact (hF _ _ (hue _)).2
    refine ((hF'.comp p (ContDiffAt.comp p hT hsf)).congr_of_eventuallyEq ?_).contDiffWithinAt
    filter_upwards [hc.eventually hTeq,
      hc.preimage_mem_nhds ((e (f p)).open_source.mem_nhds (hue _))] with y hyT hye
    show e (f p) (f y) = F (f p) (T (s i (f y)))
    rw [(hF (f p) _ hye).1, hyT]

end ParametrisedTransversality
