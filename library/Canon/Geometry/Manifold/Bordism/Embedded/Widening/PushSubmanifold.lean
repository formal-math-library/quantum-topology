import Canon.Geometry.Manifold.Bordism.Embedded

universe u

open Manifold Set Topology
open scoped ContDiff Manifold

noncomputable section

namespace Manifold.PushSubmanifold

section Transport

variable {H : Type*} [TopologicalSpace H] {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-- The charted space on `Y` carried from `X` along a homeomorphism `e : Y ≃ₜ X`: its charts are
the composites `e ≫ c` of `e` with the charts `c` of `X`. Ours (a transport of structure).
Catalogue: qt-con-precob-n. -/
@[instance_reducible]
def transportChartedSpace (e : Y ≃ₜ X) [ChartedSpace H X] : ChartedSpace H Y :=
  letI := e.toOpenPartialHomeomorph.singletonChartedSpace
    (Homeomorph.toOpenPartialHomeomorph_source e)
  ChartedSpace.comp H X Y

/-- Moving two charts of `X` along a homeomorphism `e : Y ≃ₜ X` does not change their transition
map. Ours (a transport of structure).
Catalogue: qt-con-precob-n. -/
theorem transport_symm_trans (e : Y ≃ₜ X) (φ c : OpenPartialHomeomorph X H) :
    (e.toOpenPartialHomeomorph ≫ₕ φ).symm ≫ₕ (e.toOpenPartialHomeomorph ≫ₕ c) = φ.symm ≫ₕ c := by
  have h1 : e.toOpenPartialHomeomorph.symm ≫ₕ e.toOpenPartialHomeomorph =
      OpenPartialHomeomorph.refl X := by
    rw [← Homeomorph.symm_toOpenPartialHomeomorph, ← Homeomorph.trans_toOpenPartialHomeomorph,
      Homeomorph.symm_trans_self, Homeomorph.refl_toOpenPartialHomeomorph]
  rw [OpenPartialHomeomorph.trans_symm_eq_symm_trans_symm, OpenPartialHomeomorph.trans_assoc,
    ← OpenPartialHomeomorph.trans_assoc e.toOpenPartialHomeomorph.symm, h1,
    OpenPartialHomeomorph.refl_trans]

/-- A chart of the transported charted space: the homeomorphism followed by a chart of `X`.
Ours (a transport of structure).
Catalogue: qt-con-precob-n. -/
theorem mem_atlas_transport (e : Y ≃ₜ X) [ChartedSpace H X] {g : OpenPartialHomeomorph Y H}
    (hg : g ∈ (let _ := transportChartedSpace (H := H) e; atlas H Y)) :
    ∃ c ∈ atlas H X, g = e.toOpenPartialHomeomorph ≫ₕ c := by
  obtain ⟨f, hf, c, hc, rfl⟩ := hg
  have hf' : f = e.toOpenPartialHomeomorph := hf
  exact ⟨c, hc, by rw [hf']⟩

/-- The transported charted space has every structure groupoid that `X` has.
Ours (a transport of structure).
Catalogue: qt-con-precob-n. -/
theorem transport_hasGroupoid (e : Y ≃ₜ X) [ChartedSpace H X] (G : StructureGroupoid H)
    [HasGroupoid X G] :
    (let _ := transportChartedSpace (H := H) e; HasGroupoid Y G) := by
  let _ := transportChartedSpace (H := H) e
  refine ⟨fun {g g'} hg hg' => ?_⟩
  obtain ⟨c, hc, rfl⟩ := mem_atlas_transport e hg
  obtain ⟨c', hc', rfl⟩ := mem_atlas_transport e hg'
  rw [transport_symm_trans]
  exact HasGroupoid.compatible hc hc'

/-- A chart `φ` of the maximal atlas of `X`, moved along `e`, lies in the maximal atlas of the
transported charted space. Ours (a transport of structure).
Catalogue: qt-con-precob-n. -/
theorem transport_mem_maximalAtlas (e : Y ≃ₜ X) [ChartedSpace H X] (G : StructureGroupoid H)
    {φ : OpenPartialHomeomorph X H} (hφ : φ ∈ G.maximalAtlas X) :
    (let _ := transportChartedSpace (H := H) e;
      e.toOpenPartialHomeomorph ≫ₕ φ ∈ G.maximalAtlas Y) := by
  intro _ g hg
  obtain ⟨c, hc, rfl⟩ := mem_atlas_transport e hg
  rw [transport_symm_trans, transport_symm_trans]
  exact hφ c hc

end Transport

variable {E E' C : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup E']
  [NormedSpace ℝ E'] [NormedAddCommGroup C] [NormedSpace ℝ C] (L : E' ≃L[ℝ] E × C)

/-- The split linear embedding `x ↦ L⁻¹ (x, 0)` of `E` into `E'`. Ours.
Catalogue: qt-con-precob-n. -/
def incl (x : E) : E' := L.symm (x, 0)

/-- `L` sends `incl L x` back to `(x, 0)`. Ours.
Catalogue: qt-con-precob-n. -/
theorem apply_incl (x : E) : L (incl L x) = (x, 0) := by
  simp [incl]

/-- The image of `S` under `incl L` is the preimage under `L` of `S × {0}`. Ours.
Catalogue: qt-con-precob-n. -/
theorem image_incl (S : Set E) : incl L '' S = L ⁻¹' (S ×ˢ {0}) := by
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    simp [apply_incl, hx]
  · intro hy
    refine ⟨(L y).1, hy.1, ?_⟩
    have h2 : (L y).2 = 0 := hy.2
    apply L.injective
    rw [apply_incl]
    exact Prod.ext rfl h2.symm

/-- A point of the image of `S` under `incl L` is sent by `L` to a point of `S` (first
coordinate). Ours.
Catalogue: qt-con-precob-n. -/
theorem fst_apply_mem_of_mem_image {S : Set E} {y : E'} (hy : y ∈ incl L '' S) : (L y).1 ∈ S := by
  obtain ⟨x, hx, rfl⟩ := hy
  rw [apply_incl]
  exact hx

/-- A point of the image of `S` under `incl L` is `incl L` of its first coordinate. Ours.
Catalogue: qt-con-precob-n. -/
theorem incl_fst_apply_of_mem_image {S : Set E} {y : E'} (hy : y ∈ incl L '' S) :
    incl L (L y).1 = y := by
  obtain ⟨x, -, rfl⟩ := hy
  rw [apply_incl]

/-- `S` is homeomorphic to its image under `incl L`, with inverse `y ↦ (L y).1`. Ours.
Catalogue: qt-con-precob-n. -/
def imageHomeomorph (S : Set E) : S ≃ₜ incl L '' S where
  toFun x := ⟨incl L x, x, x.2, rfl⟩
  invFun y := ⟨(L y).1, fst_apply_mem_of_mem_image L y.2⟩
  left_inv x := Subtype.ext (by simp only [apply_incl])
  right_inv y := Subtype.ext (incl_fst_apply_of_mem_image L y.2)
  continuous_toFun :=
    ((L.symm.continuous.comp (continuous_subtype_val.prodMk continuous_const))).subtype_mk _
  continuous_invFun :=
    (continuous_fst.comp (L.continuous.comp continuous_subtype_val)).subtype_mk _

/-- A point of the image is `incl L` of its preimage. Ours.
Catalogue: qt-con-precob-n. -/
theorem coe_eq_incl_symm (S : Set E) (y : incl L '' S) :
    (y : E') = incl L ((imageHomeomorph L S).symm y : E) := by
  conv_lhs => rw [← (imageHomeomorph L S).apply_symm_apply y]
  rfl

/-- The charted space on the image `incl L '' S`, moved from `S` along `imageHomeomorph`. Ours.
Catalogue: qt-con-precob-n. -/
@[instance_reducible]
def imageChartedSpace {d : ℕ} (S : Set E) [ChartedSpace (EuclideanSpace ℝ (Fin d)) S] :
    ChartedSpace (EuclideanSpace ℝ (Fin d)) (incl L '' S) :=
  transportChartedSpace (imageHomeomorph L S).symm

/-- With the charts moved from `S`, the inclusion of `incl L '' S` into `E'` is a `C^∞` immersion
when that of `S` into `E` is one: in the charts `e ≫ φ` and `L⁻¹ ∘ (ψ × id) ∘ L` it reads
`u ↦ L⁻¹ (A (u, 0), 0)`, with complement `F × C`. Ours.
Catalogue: qt-con-precob-n. -/
theorem isImmersion_image {d : ℕ} (S : Set E) [ChartedSpace (EuclideanSpace ℝ (Fin d)) S]
    (hS : IsImmersion (𝓡 d) 𝓘(ℝ, E) ∞ (Subtype.val : S → E)) :
    (let _ := imageChartedSpace L (d := d) S;
      IsImmersion (𝓡 d) 𝓘(ℝ, E') ∞ (Subtype.val : incl L '' S → E')) := by
  intro _
  set e := (imageHomeomorph L S).symm with he
  obtain ⟨F, _, _, hF⟩ := hS
  refine ⟨F × C, inferInstance, inferInstance, fun y => ?_⟩
  have h := hF (e y)
  have hψ := h.codChart_mem_maximalAtlas
  let ψ' : OpenPartialHomeomorph E' E' := L.toHomeomorph.toOpenPartialHomeomorph ≫ₕ
    (h.codChart.prod (OpenPartialHomeomorph.refl C)) ≫ₕ L.symm.toHomeomorph.toOpenPartialHomeomorph
  have hval : ∀ z : incl L '' S, (z : E') = incl L (e z : E) := coe_eq_incl_symm L S
  refine IsImmersionAtOfComplement.mk_of_continuousAt continuous_subtype_val.continuousAt
    ((ContinuousLinearEquiv.prodAssoc ℝ (EuclideanSpace ℝ (Fin d)) F C).symm.trans
      ((h.equiv.prodCongr (ContinuousLinearEquiv.refl ℝ C)).trans L.symm))
    (e.toOpenPartialHomeomorph ≫ₕ h.domChart) ψ' ?_ ?_ ?_ ?_ ?_
  · simpa [mfld_simps] using h.mem_domChart_source
  · simp only [ψ', mfld_simps]
    rw [hval y]
    change (L (incl L (e y : E))).1 ∈ h.codChart.source
    rw [apply_incl]
    exact h.mem_codChart_source
  · exact transport_mem_maximalAtlas e _ h.domChart_mem_maximalAtlas
  · have h1 : ContDiffOn ℝ ∞ h.codChart h.codChart.source :=
      contMDiffOn_iff_contDiffOn.1 (contMDiffOn_of_mem_maximalAtlas hψ)
    have h2 : ContDiffOn ℝ ∞ h.codChart.symm h.codChart.target :=
      contMDiffOn_iff_contDiffOn.1 (contMDiffOn_symm_of_mem_maximalAtlas hψ)
    apply OpenPartialHomeomorph.mem_maximalAtlas_of_contMDiffOn
    · rw [contMDiffOn_iff_contDiffOn]
      have h3 : ContDiffOn ℝ ∞ (fun z : E' => L.symm (h.codChart (L z).1, (L z).2))
          (L ⁻¹' (h.codChart.source ×ˢ univ)) :=
        L.symm.contDiff.comp_contDiffOn (ContDiffOn.prodMk
          (h1.comp (contDiff_fst.comp L.contDiff).contDiffOn (fun z hz => hz.1))
          (contDiff_snd.comp L.contDiff).contDiffOn)
      convert h3 using 1
      · ext z
        simp [ψ', mfld_simps]
      · ext z
        simp [ψ', mfld_simps]
    · rw [contMDiffOn_iff_contDiffOn]
      have h3 : ContDiffOn ℝ ∞ (fun z : E' => L.symm (h.codChart.symm (L z).1, (L z).2))
          (L ⁻¹' (h.codChart.target ×ˢ univ)) :=
        L.symm.contDiff.comp_contDiffOn (ContDiffOn.prodMk
          (h2.comp (contDiff_fst.comp L.contDiff).contDiffOn (fun z hz => hz.1))
          (contDiff_snd.comp L.contDiff).contDiffOn)
      convert h3 using 1
      · ext z
        simp [ψ', mfld_simps]
      · ext z
        simp [ψ', mfld_simps]
  · intro u hu
    have hu' : u ∈ (h.domChart.extend (𝓡 d)).target := by
      simp only [mfld_simps] at hu ⊢
      exact hu
    have hw := h.writtenInCharts hu'
    simp only [Function.comp_apply, mfld_simps] at hw ⊢
    rw [hval, Homeomorph.apply_symm_apply]
    simp [ψ', mfld_simps, apply_incl, hw]
    constructor <;> rfl

/-- The image under `incl L` of a closed smooth embedded `d`-submanifold of `E` (an element of
`ψ_d(E)`) is a closed smooth embedded `d`-submanifold of `E'`. Ours.
Catalogue: qt-con-precob-n. -/
theorem image_mem_embeddedSubmanifolds {d : ℕ} {S : Set E}
    (hS : S ∈ embeddedSubmanifolds 𝓘(ℝ, E) E d) :
    incl L '' S ∈ embeddedSubmanifolds 𝓘(ℝ, E') E' d := by
  obtain ⟨hc, -, cs, hm, hemb⟩ := hS
  let _ := imageChartedSpace L (d := d) S
  refine ⟨?_, by simp [ModelWithCorners.Boundaryless.boundary_eq_empty], inferInstance, ?_, ?_,
    IsEmbedding.subtypeVal⟩
  · rw [image_incl]
    exact (hc.prod isClosed_singleton).preimage L.continuous
  · exact { toHasGroupoid := transport_hasGroupoid (imageHomeomorph L S).symm _ }
  · exact isImmersion_image L S hemb.isImmersion

end Manifold.PushSubmanifold
