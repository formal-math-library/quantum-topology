/-
The Riemann surfaces of a deformation of one complex structure of a surface into another.
-/
import Canon.Lemmas.FloerAnalysis.CONT.Isothermal.AdaptedChart
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Geometry.Manifold.Diffeomorph

/-!
# The deformed surfaces

For a deformation `D` and a parameter `t` the surface `D.At t` is the same space with the slices
of the adapted charts as its atlas.  It is a Riemann surface, the identity to the first surface is
a diffeomorphism of real surfaces, it is biholomorphic where the weight vanishes, and the map of
the deformation is holomorphic on it where the weight is one.

## Main results

* `FloerAnalysis.Beltrami.Deformation.riemannSurfaceAt`: the surface is a Riemann surface.
* `FloerAnalysis.Beltrami.Deformation.toBase`: the identity is a diffeomorphism.
* `FloerAnalysis.Beltrami.Deformation.mdifferentiable_toBase`,
  `FloerAnalysis.Beltrami.Deformation.mdifferentiable_map`: the two ends of the deformation.
-/

open scoped Manifold ContDiff Topology ComplexConjugate
open Filter Set

noncomputable section

namespace FloerAnalysis.Beltrami

/-- A smooth map of Riemann surfaces whose derivatives have no conjugate linear part is
holomorphic. -/
theorem mdifferentiable_of_dbarMap {A B : Type*} [TopologicalSpace A] [ChartedSpace ℂ A]
    [RiemannSurface A] [TopologicalSpace B] [ChartedSpace ℂ B] [RiemannSurface B] {f : A → B}
    (hf : MDifferentiable 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) f)
    (h : ∀ p, dbarMap (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) f p) = 0) :
    MDifferentiable 𝓘(ℂ) 𝓘(ℂ) f := by
  intro p
  rw [mdifferentiableAt_iff]
  refine ⟨(hf p).continuousAt, DifferentiableAt.differentiableWithinAt ?_⟩
  have hr := ((mdifferentiableAt_iff f p).1 (hf p)).2
  simp only [writtenInExtChartAt, extChartAt, OpenPartialHomeomorph.extend,
    modelWithCornersSelf_coe, Set.range_id, modelWithCornersSelf_partialEquiv,
    PartialEquiv.trans_refl, OpenPartialHomeomorph.toFun_eq_coe,
    OpenPartialHomeomorph.coe_toPartialEquiv_symm, differentiableWithinAt_univ] at hr ⊢
  refine differentiableAt_complex_of_dbarMap hr ?_
  have h1 := h p
  rw [(hf p).mfderiv] at h1
  simp only [writtenInExtChartAt, extChartAt, OpenPartialHomeomorph.extend,
    modelWithCornersSelf_coe, Set.range_id, modelWithCornersSelf_partialEquiv,
    PartialEquiv.trans_refl, OpenPartialHomeomorph.toFun_eq_coe,
    OpenPartialHomeomorph.coe_toPartialEquiv_symm, fderivWithin_univ] at h1
  exact h1

namespace Deformation

variable {S S' : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S]
  [TopologicalSpace S'] [ChartedSpace ℂ S'] [RiemannSurface S'] (D : Deformation S S')

/-- The surface at the parameter `t`: the space of the first surface. -/
@[nolint unusedArguments]
def At (_D : Deformation S S') (_t : ℝ) : Type _ := S

instance (t : ℝ) : TopologicalSpace (D.At t) := inferInstanceAs (TopologicalSpace S)

instance (t : ℝ) : T2Space (D.At t) := inferInstanceAs (T2Space S)

instance (t : ℝ) [Nonempty S] : Nonempty (D.At t) := inferInstanceAs (Nonempty S)

instance (t : ℝ) [CompactSpace S] : CompactSpace (D.At t) := inferInstanceAs (CompactSpace S)

instance (t : ℝ) [ConnectedSpace S] : ConnectedSpace (D.At t) :=
  inferInstanceAs (ConnectedSpace S)

variable {D}

/-- The slice at `t` of an adapted chart, as a chart of the surface at `t`. -/
def IsAdapted.slice {E : OpenPartialHomeomorph (ℝ × S) (ℝ × ℂ)} (hE : D.IsAdapted E) (t : ℝ) :
    OpenPartialHomeomorph (D.At t) ℂ where
  toFun p := (E (t, (show S from p))).2
  invFun z := (E.symm (t, z)).2
  source := {p | (t, (show S from p)) ∈ E.source}
  target := {z | (t, z) ∈ E.target}
  map_source' p hp := by
    have h : (t, (E (t, (show S from p))).2) = E (t, (show S from p)) :=
      Prod.ext (hE.fst_eq _ hp).symm rfl
    show (t, (E (t, (show S from p))).2) ∈ E.target
    rw [h]
    exact E.map_source hp
  map_target' z hz := by
    have h : (t, (E.symm (t, z)).2) = E.symm (t, z) := Prod.ext (hE.fst_symm hz).symm rfl
    show (t, (E.symm (t, z)).2) ∈ E.source
    rw [h]
    exact E.map_target hz
  left_inv' p hp := by
    have h : (t, (E (t, (show S from p))).2) = E (t, (show S from p)) :=
      Prod.ext (hE.fst_eq _ hp).symm rfl
    show (E.symm (t, (E (t, (show S from p))).2)).2 = p
    rw [h, E.left_inv hp]
  right_inv' z hz := by
    have h : (t, (E.symm (t, z)).2) = E.symm (t, z) := Prod.ext (hE.fst_symm hz).symm rfl
    show (E (t, (E.symm (t, z)).2)).2 = z
    rw [h, E.right_inv hz]
  open_source := E.open_source.preimage (Continuous.prodMk_right (X := ℝ) (Y := S) t)
  open_target := E.open_target.preimage (Continuous.prodMk_right t)
  continuousOn_toFun := continuous_snd.comp_continuousOn
    (E.continuousOn.comp (Continuous.prodMk_right (X := ℝ) (Y := S) t).continuousOn fun _ hp => hp)
  continuousOn_invFun := continuous_snd.comp_continuousOn
    (E.continuousOn_symm.comp (Continuous.prodMk_right t).continuousOn fun _ hz => hz)

variable (D)

instance chartedSpaceAt (t : ℝ) : ChartedSpace ℂ (D.At t) where
  atlas := {e | ∃ (E : OpenPartialHomeomorph (ℝ × S) (ℝ × ℂ)) (hE : D.IsAdapted E),
    e = hE.slice t}
  chartAt p := (D.exists_isAdapted t (show S from p)).choose_spec.1.slice t
  mem_chart_source p := (D.exists_isAdapted t (show S from p)).choose_spec.2
  chart_mem_atlas p := ⟨_, (D.exists_isAdapted t (show S from p)).choose_spec.1, rfl⟩

/-- The surface at every parameter is a Riemann surface. -/
instance riemannSurfaceAt (t : ℝ) : RiemannSurface (D.At t) where
  toIsManifold := by
    refine isManifold_of_contDiffOn 𝓘(ℂ) ω _ ?_
    rintro e e' ⟨E, hE, rfl⟩ ⟨E', hE', rfl⟩
    simp only [modelWithCornersSelf_coe, modelWithCornersSelf_coe_symm, Set.range_id,
      Set.inter_univ, Set.preimage_id, Function.id_comp, Function.comp_id]
    refine DifferentiableOn.contDiffOn (fun z hz => ?_) (OpenPartialHomeomorph.open_source _)
    have h1 : (t, (E.symm (t, z)).2) = E.symm (t, z) := Prod.ext (hE.fst_symm hz.1).symm rfl
    have h2 : (t, z) ∈ (E.symm ≫ₕ E').source := by
      refine ⟨hz.1, ?_⟩
      have := hz.2
      show E.symm (t, z) ∈ E'.source
      rw [← h1]
      exact this
    refine ((hE.differentiableAt_transition hE' h2).congr_of_eventuallyEq
      ?_).differentiableWithinAt
    filter_upwards [(hE.slice t).open_target.mem_nhds hz.1] with ζ hζ
    have h3 : (t, (E.symm (t, ζ)).2) = E.symm (t, ζ) := Prod.ext (hE.fst_symm hζ).symm rfl
    show (E' (t, (E.symm (t, ζ)).2)).2 = (E' (E.symm (t, ζ))).2
    rw [h3]

/-- The identity to the first surface is smooth. -/
theorem contMDiff_toBase (t : ℝ) :
    ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ (fun p : D.At t => (show S from p)) := by
  intro p
  obtain ⟨E, hE, hp⟩ := D.exists_isAdapted t (show S from p)
  have hmem : hE.slice t ∈ IsManifold.maximalAtlas 𝓘(ℝ, ℂ) ∞ (D.At t) :=
    IsManifold.subset_maximalAtlas ⟨E, hE, rfl⟩
  have hz : (t, (hE.slice t) p) ∈ E.target := (hE.slice t).map_source hp
  have hinv : ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ (fun z => (E.symm (t, z)).2) ((hE.slice t) p) :=
    ((hE.contMDiffOn_symm.contMDiffAt (E.open_target.mem_nhds hz)).comp _
      ((contDiff_const.prodMk contDiff_id).contMDiff.contMDiffAt)).snd
  refine (hinv.comp p ((contMDiffOn_of_mem_maximalAtlas hmem).contMDiffAt
    ((hE.slice t).open_source.mem_nhds hp))).congr_of_eventuallyEq ?_
  filter_upwards [(hE.slice t).open_source.mem_nhds hp] with p' hp'
  exact ((hE.slice t).left_inv hp').symm

/-- The identity from the first surface is smooth. -/
theorem contMDiff_fromBase (t : ℝ) :
    ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ (fun p : S => (show D.At t from p)) := by
  intro p
  obtain ⟨E, hE, hp⟩ := D.exists_isAdapted t p
  have hmem : hE.slice t ∈ IsManifold.maximalAtlas 𝓘(ℝ, ℂ) ∞ (D.At t) :=
    IsManifold.subset_maximalAtlas ⟨E, hE, rfl⟩
  have hz : (hE.slice t) (show D.At t from p) ∈ (hE.slice t).target := (hE.slice t).map_source hp
  refine (((contMDiffOn_symm_of_mem_maximalAtlas hmem).contMDiffAt
    ((hE.slice t).open_target.mem_nhds hz)).comp p
      (hE.contMDiffAt_slice (x := (t, p)) hp)).congr_of_eventuallyEq ?_
  have hsrc : {p' : S | (t, p') ∈ E.source} ∈ 𝓝 p :=
    (E.open_source.preimage (Continuous.prodMk_right t)).mem_nhds hp
  filter_upwards [hsrc] with p' hp'
  exact ((hE.slice t).left_inv (show (show D.At t from p') ∈ (hE.slice t).source from hp')).symm

/-- The identity of the surface at `t` to the first surface, a diffeomorphism of real surfaces. -/
def toBase (t : ℝ) : D.At t ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ S where
  toFun p := p
  invFun p := p
  left_inv _ := rfl
  right_inv _ := rfl
  contMDiff_toFun := D.contMDiff_toBase t
  contMDiff_invFun := D.contMDiff_fromBase t

/-- The derivative of the identity sends a vector to one with the ratio of the coefficient:
composed with the derivative of a slice of an adapted chart it is complex linear. -/
theorem exists_sliceDeriv_comp_toBase {t : ℝ} (p : D.At t) :
    ∃ L : ℂ →L[ℝ] ℂ, dzMap L ≠ 0 ∧ dbarMap L = D.coefficient t (show S from p) * dzMap L ∧
      ∃ c : ℂ, c ≠ 0 ∧ ∀ v : ℂ, L (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (D.toBase t) p v) = c * v := by
  obtain ⟨hE, hp⟩ := (D.exists_isAdapted t (show S from p)).choose_spec
  set E := (D.exists_isAdapted t (show S from p)).choose
  obtain ⟨hd, hb⟩ := hE.beltrami (t, (show S from p)) hp
  refine ⟨_, hd, hb, ?_⟩
  obtain ⟨-, c, hc0, hc⟩ := mfderiv_chartAt_apply (mem_chart_source ℂ p)
  refine ⟨c, hc0, fun v => ?_⟩
  rw [← hc v]
  have h := mfderiv_comp p ((hE.contMDiffAt_slice (x := (t, (show S from p))) hp).mdifferentiableAt
    (by simp)) ((D.contMDiff_toBase t p).mdifferentiableAt (by simp))
  exact (DFunLike.congr_fun h v).symm

/-- Where the weight vanishes the identity to the first surface is holomorphic. -/
theorem mdifferentiable_toBase {t : ℝ} (ht : D.weight t = 0) :
    MDifferentiable 𝓘(ℂ) 𝓘(ℂ) (D.toBase t) := by
  refine mdifferentiable_of_dbarMap ((D.toBase t).mdifferentiable (by simp)) fun p => ?_
  obtain ⟨L, hd, hb, c, hc0, hc⟩ := D.exists_sliceDeriv_comp_toBase p
  refine (dz_dbar_of_eq (a := c / dzMap L) (b := 0) fun v => ?_).2
  set w : ℂ := mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (D.toBase t) p v
  have h := (map_eq_dz_add_dbar L w).symm.trans (hc v)
  rw [hb] at h
  simp only [coefficient, ht, Complex.ofReal_zero, zero_mul, add_zero] at h
  show w = c / dzMap L * v + 0 * conj v
  rw [zero_mul, add_zero, div_mul_eq_mul_div, eq_div_iff hd, ← h, mul_comm]

/-- Where the weight is one the map of the deformation is holomorphic. -/
theorem mdifferentiable_map {t : ℝ} (ht : D.weight t = 1) :
    MDifferentiable 𝓘(ℂ) 𝓘(ℂ) (fun p : D.At t => D.map p) := by
  have hmap : ∀ q : S, MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) D.map q :=
    fun q => (D.contMDiff q).mdifferentiableAt (by simp)
  refine mdifferentiable_of_dbarMap
    (fun p => (hmap _).comp p ((D.contMDiff_toBase t p).mdifferentiableAt (by simp))) fun p => ?_
  obtain ⟨L, hd, hb, c, hc0, hc⟩ := D.exists_sliceDeriv_comp_toBase p
  set M : ℂ →L[ℝ] ℂ := mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) D.map (show S from p) with hM
  set N : ℂ →L[ℝ] ℂ := mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (D.toBase t) p with hN
  have hco : dbarMap M = D.coefficient t (show S from p) * dzMap M := by
    rw [coefficient, ht, Complex.ofReal_one, one_mul, div_mul_cancel₀ _ (D.dzMap_ne_zero (show S from p))]
  refine (dz_dbar_of_eq (a := dzMap M / dzMap L * c) (b := 0) fun v => ?_).2
  have h : mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (fun p : D.At t => D.map p) p v = M (N v) :=
    DFunLike.congr_fun (mfderiv_comp p (hmap (show S from p))
      ((D.contMDiff_toBase t p).mdifferentiableAt (by simp))) v
  refine h.trans ?_
  rw [map_eq_dz_add_dbar M, hco]
  have h2 := (map_eq_dz_add_dbar L (N v)).symm.trans (hc v)
  rw [hb] at h2
  change dzMap L * N v + D.coefficient t (show S from p) * dzMap L * conj (N v) = c * v at h2
  rw [zero_mul, add_zero, mul_assoc (dzMap M / dzMap L), ← h2]
  field_simp

end Deformation

end FloerAnalysis.Beltrami
