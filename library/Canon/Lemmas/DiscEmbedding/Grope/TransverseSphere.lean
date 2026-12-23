/-
A sphere meeting a flat surface once, transversely, kills the small loops round it.
-/
import Canon.Lemmas.DiscEmbedding.Grope.FlatNegligible
import Canon.Lemmas.DiscEmbedding.Grope.LocalHomeomorph
import Canon.Lemmas.DiscEmbedding.Grope.TransverseCircle
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Geometry.Manifold.Instances.Sphere
import Mathlib.Geometry.Manifold.MFDeriv.Atlas

/-!
# Transverse spheres kill meridians

Let a map of a space `A` into an open set `W` meet `C` only at the image of one point `p`, the
complement of `p` being contractible.  If in a chart in which `C` is `0 × ℂ` the first coordinate
of the map has invertible differential at `p`, its image of a small circle round `p` is, off `C`,
a small circle round `C`, and it is null-homotopic as the map of the rest of `A` is.  So a sphere
dual to a surface kills the meridian at the point where they meet.

## Main results

* `DiscEmbedding.hasNullMeridianAt_of_transverse`: the statement in a chart.
* `DiscEmbedding.hasNullMeridianAt_of_dualSphere`: smooth spheres and thickened surfaces.
-/

open Set Function Filter Metric Complex
open scoped Manifold ContDiff Topology unitInterval

noncomputable section

namespace DiscEmbedding

section Chart

variable {M : Type*} [TopologicalSpace M] {W C : Set M}

/-- **A transverse map kills the small loops.** -/
theorem hasNullMeridianAt_of_transverse {A : Type*} [TopologicalSpace A] {p : A}
    [ContractibleSpace ↥({p}ᶜ : Set A)] (hW : IsOpen W) (g : C(A, M)) (hgW : ∀ a, g a ∈ W)
    (hgp : g p ∈ C) (hgC : ∀ a, g a ∈ C → a = p) {φ : ℂ → A}
    (hφ : ∀ᶠ z in 𝓝 (0 : ℂ), ContinuousAt φ z) (hφ0 : φ 0 = p)
    (e : OpenPartialHomeomorph (ℂ × ℂ) M) (he : ∀ q ∈ e.source, e q ∈ C ↔ q.1 = 0)
    (hep : g p ∈ e.target) {L : ℂ ≃L[ℝ] ℂ}
    (hd : HasFDerivAt (fun z => (e.symm (g (φ z))).1) (L : ℂ →L[ℝ] ℂ) 0) :
    HasNullMeridianAt W C (g p) := by
  set w₀ := (e.symm (g p)).2 with hw₀
  have h1 : (e.symm (g p)).1 = 0 :=
    (he _ (e.map_target hep)).1 ((e.right_inv hep).symm ▸ hgp)
  have hep' : e.symm (g p) = (0, w₀) := Prod.ext h1 rfl
  have hepe : e (0, w₀) = g p := by rw [← hep']; exact e.right_inv hep
  obtain ⟨η, hη, hsub⟩ := Metric.isOpen_iff.1
    (e.continuousOn.isOpen_inter_preimage e.open_source hW) (0, w₀)
    ⟨hep' ▸ e.map_target hep, by rw [mem_preimage, hepe]; exact hgW p⟩
  have hbox : ∀ a b : ℂ, ‖a‖ < η → ‖b - w₀‖ < η → (a, b) ∈ e.source ∧ e (a, b) ∈ W :=
    fun a b ha hb => hsub (by
      rw [mem_ball, Prod.dist_eq, max_lt_iff, dist_eq_norm, dist_eq_norm, sub_zero]
      exact ⟨ha, hb⟩)
  -- the punctured disc at height `w₀`
  let ψ : C(puncturedBall η, ↥(W \ C)) :=
    ⟨fun a => ⟨e (a, w₀), (hbox a w₀ a.2.2 (by simpa using hη)).2, fun h =>
        a.2.1 ((he _ (hbox a w₀ a.2.2 (by simpa using hη)).1).1 h)⟩,
      Continuous.subtype_mk (e.continuousOn.comp_continuous (f := fun a : puncturedBall η =>
        ((a : ℂ), w₀)) (by fun_prop) fun a => (hbox a w₀ a.2.2 (by simpa using hη)).1) _⟩
  set G : ℂ → ℂ := fun z => (e.symm (g (φ z))).1
  have hG0 : G 0 = 0 := by show (e.symm (g (φ 0))).1 = 0; rw [hφ0, h1]
  have hφc : ContinuousAt φ 0 := hφ.self_of_nhds
  have hgφ : ContinuousAt (fun z => g (φ z)) 0 := g.continuous.continuousAt.comp hφc
  have htgt : ∀ᶠ z in 𝓝 (0 : ℂ), g (φ z) ∈ e.target :=
    hgφ.eventually_mem (e.open_target.mem_nhds (hφ0.symm ▸ hep))
  have hnear : ∀ᶠ z in 𝓝 (0 : ℂ), e.symm (g (φ z)) ∈ ball ((0 : ℂ), w₀) η :=
    (ContinuousAt.comp (g := e.symm) (f := fun z => g (φ z))
      (e.symm.continuousAt (hφ0.symm ▸ hep)) hgφ).eventually_mem
        (isOpen_ball.mem_nhds (by simp [hφ0, hep', hη]))
  obtain ⟨δ, hδ, hδb⟩ := Metric.eventually_nhds_iff.1 (hφ.and (htgt.and hnear))
  obtain ⟨r, ⟨hmem, hhom⟩, hrδ, hr⟩ :=
    ((eventually_homotopic_roundCircle hd hG0 hη).and
      (((eventually_lt_nhds hδ).filter_mono nhdsWithin_le_nhds).and self_mem_nhdsWithin)).exists
  have hrz : ∀ z : Circle, dist ((r : ℂ) * z) (0 : ℂ) < δ := fun z => by
    rw [dist_zero_right, norm_mul, Circle.norm_coe, mul_one, norm_real, Real.norm_of_nonneg
      (le_of_lt hr)]
    exact hrδ
  have hpair : ∀ (z : Circle) (t : I), (G (r * z),
      (1 - (t : ℝ)) • (e.symm (g (φ (r * z)))).2 + (t : ℝ) • w₀) ∈ ball ((0 : ℂ), w₀) η := by
    intro z t
    obtain ⟨-, -, hb⟩ := hδb (hrz z)
    refine (convex_ball ((0 : ℂ), w₀) η).segment_subset hb
      (y := (G (r * z), w₀)) (by simpa [Prod.dist_eq, hη] using (hmem z).2) ?_
    exact ⟨1 - t, t, by linarith [t.2.2], t.2.1, sub_add_cancel _ _, by
      refine Prod.ext ?_ rfl
      show (1 - (t : ℝ)) • G (r * z) + (t : ℝ) • G (r * z) = G (r * z)
      rw [← add_smul, sub_add_cancel, one_smul]⟩
  -- the image of the small circle, off `C`
  have hloop : Continuous fun z : Circle => g (φ (r * z)) :=
    continuous_iff_continuousAt.2 fun z => g.continuous.continuousAt.comp
      (ContinuousAt.comp (g := φ) (hδb (hrz z)).1
        (by fun_prop : Continuous fun z : Circle => (r : ℂ) * z).continuousAt)
  have hoff : ∀ z : Circle, g (φ (r * z)) ∉ C := fun z h => (hmem z).1 <| by
    have ht := (hδb (hrz z)).2.1
    exact (he _ (e.map_target ht)).1 ((e.right_inv ht).symm ▸ h)
  let γ : C(Circle, ↥(W \ C)) :=
    ⟨fun z => ⟨g (φ (r * z)), hgW _, hoff z⟩, hloop.subtype_mk _⟩
  have hγnull : γ.Nullhomotopic := by
    have hne : ∀ z : Circle, φ (r * z) ∈ ({p}ᶜ : Set A) := fun z h =>
      hoff z (by rw [mem_singleton_iff.1 h]; exact hgp)
    let l : C(Circle, ↥({p}ᶜ : Set A)) :=
      ⟨fun z => ⟨φ (r * z), hne z⟩, (continuous_iff_continuousAt.2 fun z =>
        ContinuousAt.comp (g := φ) (hδb (hrz z)).1
          (by fun_prop : Continuous fun z : Circle => (r : ℂ) * z).continuousAt).subtype_mk _⟩
    let k : C(↥({p}ᶜ : Set A), ↥(W \ C)) :=
      ⟨fun a => ⟨g a, hgW _, fun h => a.2 (hgC _ h)⟩, Continuous.subtype_mk (by fun_prop) _⟩
    exact ((id_nullhomotopic ↥({p}ᶜ : Set A)).comp_left l).comp_right k
  let γ' : C(Circle, puncturedBall η) :=
    ⟨fun z => ⟨G (r * z), hmem z⟩, Continuous.subtype_mk
      (continuous_fst.comp (e.symm.continuousOn.comp_continuous hloop fun z => (hδb (hrz z)).2.1)) _⟩
  have hom : γ.Homotopic (ψ.comp γ') := by
    refine ⟨{ toFun := fun p : I × Circle => ⟨e (G (r * p.2),
                (1 - (p.1 : ℝ)) • (e.symm (g (φ (r * p.2)))).2 + (p.1 : ℝ) • w₀),
                (hsub (hpair p.2 p.1)).2, fun h => (hmem p.2).1
                  ((he _ (hsub (hpair p.2 p.1)).1).1 h)⟩
              continuous_toFun := ?_
              map_zero_left := fun z => Subtype.ext ?_
              map_one_left := fun z => Subtype.ext (by simp [ψ, γ']) }⟩
    · have hc : Continuous fun p : I × Circle => e.symm (g (φ (r * p.2))) :=
        (e.symm.continuousOn.comp_continuous hloop fun z => (hδb (hrz z)).2.1).comp continuous_snd
      exact Continuous.subtype_mk (e.continuousOn.comp_continuous
        ((continuous_fst.comp hc).prodMk
          (((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).smul
            (continuous_snd.comp hc)).add
              ((continuous_subtype_val.comp continuous_fst).smul continuous_const)))
        fun p => (hsub (hpair p.2 p.1)).1) _
    · have hq : (G (r * z), (1 - ((0 : I) : ℝ)) • (e.symm (g (φ (r * z)))).2 +
          ((0 : I) : ℝ) • w₀) = e.symm (g (φ (r * z))) := by simp [G]
      show e _ = g (φ (r * z))
      rw [hq, e.right_inv (hδb (hrz z)).2.1]
  have hρ : η / 2 < η := half_lt_self hη
  have h3 : ((ψ.comp (roundCircle (half_pos hη) hρ)).comp
      ⟨direction L, continuous_direction L⟩).Nullhomotopic := by
    obtain ⟨y, hy⟩ := hγnull
    refine ⟨y, ?_⟩
    have h4 := (hhom γ' (fun z => rfl) (half_pos hη) hρ)
    exact ((ContinuousMap.Homotopic.refl ψ).comp h4).symm.trans (hom.symm.trans hy)
  have h5 : (ψ.comp (roundCircle (half_pos hη) hρ)).Nullhomotopic := by
    have h6 := h3.comp_left ⟨direction L.symm, continuous_direction L.symm⟩
    rwa [ContinuousMap.comp_assoc, show (ContinuousMap.mk (direction L) (continuous_direction L)).comp
      ⟨direction L.symm, continuous_direction L.symm⟩ = ContinuousMap.id Circle from
        ContinuousMap.ext fun z => by simpa using direction_direction L.symm z,
      ContinuousMap.comp_id] at h6
  rw [← hepe]
  exact hasNullMeridianAt_of_circle e he (half_pos hη) hW
    (fun a ha => hbox a w₀ (ha.trans_lt hρ) (by simpa using hη)) _ (fun z => rfl) h5

end Chart

section Sphere

variable {EM : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM]
  {HM : Type*} [TopologicalSpace HM] {J : ModelWithCorners ℝ EM HM}
  {M : Type*} [TopologicalSpace M] [ChartedSpace HM M] [IsManifold J ∞ M] {W C : Set M}

/-- The punctured sphere is contractible. -/
theorem contractibleSpace_compl_singleton (p : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
    ContractibleSpace ↥({p}ᶜ : Set (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)) :=
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 2 + 1) := ⟨finrank_euclideanSpace_fin⟩
  ((Homeomorph.setCongr (stereographic'_source (n := 2) p).symm).trans
    ((stereographic' 2 p).toHomeomorphSourceTarget.trans
      ((Homeomorph.setCongr (stereographic'_target (n := 2) p)).trans
        (Homeomorph.Set.univ _)))).contractibleSpace

/-- **A dual sphere kills the meridian.**  A smooth sphere in `W` meets `C` in one point, near
which `C` is the core of a thickening `f`, and its tangent plane there meets that of the core
only in `0`.  Then the small loops round `C` at that point die in `W \ C`. -/
theorem hasNullMeridianAt_of_dualSphere (hW : IsOpen W)
    {g : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 → M} (hg : ContMDiff (𝓡 2) J ∞ g)
    (hgW : ∀ a, g a ∈ W) {p : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1}
    (hgC : ∀ a, g a ∈ C → a = p) {f : ℂ × ℂ → M} {U : Set (ℂ × ℂ)} (hU : IsOpen U)
    (hf : ContMDiffOn 𝓘(ℝ, ℂ × ℂ) J ∞ f U) {x : ℂ} (hx : (x, (0 : ℂ)) ∈ U)
    (hbij : Bijective (mfderiv 𝓘(ℝ, ℂ × ℂ) J f (x, 0))) (hint : f (x, 0) ∈ J.interior M)
    (hfC : ∀ᶠ q in 𝓝 (x, (0 : ℂ)), f q ∈ C ↔ q.2 = 0) (hfp : f (x, 0) = g p)
    (htr : ∀ (u : ℂ) (v : EuclideanSpace ℝ (Fin 2)),
      (show EM from mfderiv 𝓘(ℝ, ℂ × ℂ) J f (x, 0) (u, 0)) = mfderiv (𝓡 2) J g p v → v = 0) :
    HasNullMeridianAt W C (g p) := by
  have hgp : g p ∈ C := hfp ▸ hfC.self_of_nhds.2 rfl
  have := contractibleSpace_compl_singleton p
  obtain ⟨e₀, hx₀, -, heq⟩ := exists_openPartialHomeomorph hU hf hx hbij hint
  obtain ⟨O, hO, hOo, hxO⟩ := _root_.mem_nhds_iff.1 hfC
  set e := (Homeomorph.prodComm ℂ ℂ).toOpenPartialHomeomorph.trans (e₀.restrOpen O hOo) with he
  have hsrc : ∀ q, q ∈ e.source ↔ (q.2, q.1) ∈ e₀.source ∧ (q.2, q.1) ∈ O := fun q => by
    simp [he, Prod.swap]
  have heC : ∀ q ∈ e.source, e q ∈ C ↔ q.1 = 0 := fun q hq => by
    obtain ⟨h1, h2⟩ := (hsrc q).1 hq
    show e₀ (q.2, q.1) ∈ C ↔ _
    rw [heq h1]
    exact hO h2
  have hep : g p ∈ e.target := by
    have h := e.map_source ((hsrc (0, x)).2 ⟨hx₀, hxO⟩)
    rwa [show e (0, x) = g p from (heq hx₀).trans hfp] at h
  -- the sphere near `p` in the plane
  set c := chartAt (EuclideanSpace ℝ (Fin 2)) p with hc
  set π : ℂ ≃L[ℝ] EuclideanSpace ℝ (Fin 2) :=
    Complex.orthonormalBasisOneI.repr.toContinuousLinearEquiv
  set φ : ℂ → sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 := fun z => c.symm (c p + π z) with hφ
  have hline : ContinuousAt (fun z => c p + π z) 0 := by fun_prop
  have hcp : c p ∈ c.target := c.map_source (mem_chart_source _ p)
  have hφ0 : φ 0 = p := by simp [hφ, hc]
  have hφc : ∀ᶠ z in 𝓝 (0 : ℂ), ContinuousAt φ z := by
    filter_upwards [hline.eventually_mem (c.open_target.mem_nhds (by simpa using hcp))] with z hz
    exact (c.symm.continuousAt hz).comp (f := fun z => c p + π z) (by fun_prop)
  -- its coordinates in the thickening
  set κ := extChartAt J (f (x, 0)) with hκ
  have hh : ContDiffAt ℝ ∞ (κ ∘ f) (x, 0) := by
    simpa [hκ, chartAt_self_eq, contDiffWithinAt_univ] using
      (contMDiffAt_iff.1 (hf.contMDiffAt (hU.mem_nhds hx))).2
  have hmfd : mfderiv 𝓘(ℝ, ℂ × ℂ) J f (x, 0) = fderiv ℝ (κ ∘ f) (x, 0) := by
    rw [((hf.contMDiffAt (hU.mem_nhds hx)).mdifferentiableAt (by simp)).mfderiv]
    simp only [writtenInExtChartAt, extChartAt_model_space_eq_id, PartialEquiv.refl_coe,
      modelWithCornersSelf_coe, range_id, fderivWithin_univ, id_eq]
    rfl
  have hbh : Bijective (fderiv ℝ (κ ∘ f) (x, 0)) := by
    have h := hbij
    rw [hmfd] at h
    exact h
  have : FiniteDimensional ℝ EM :=
    Module.Finite.of_surjective (fderiv ℝ (κ ∘ f) (x, 0)).toLinearMap hbh.2
  let Lf : (ℂ × ℂ) ≃L[ℝ] EM :=
    (LinearEquiv.ofBijective (fderiv ℝ (κ ∘ f) (x, 0)).toLinearMap hbh).toContinuousLinearEquiv
  have hLf : HasStrictFDerivAt (κ ∘ f) (Lf : ℂ × ℂ →L[ℝ] EM) (x, 0) :=
    hh.hasStrictFDerivAt (by simp)
  set inv := hLf.localInverse (κ ∘ f) Lf (x, 0)
  have hgd : MDifferentiableAt (𝓡 2) J g (φ 0) := hg.mdifferentiableAt (by simp)
  have hφd : MDifferentiableAt 𝓘(ℝ, ℂ) (𝓡 2) φ 0 := by
    refine MDifferentiableAt.comp (g := c.symm) (f := fun z => c p + π z) 0
      ((mdifferentiable_chart p).symm.mdifferentiableAt (by simpa using hcp)) ?_
    exact ((differentiableAt_const _).add π.differentiableAt).mdifferentiableAt
  have hBinj : Injective (mfderiv 𝓘(ℝ, ℂ) (𝓡 2) φ 0) := by
    have hl : HasFDerivAt (fun z => c p + π z) (π : ℂ →L[ℝ] EuclideanSpace ℝ (Fin 2)) 0 :=
      π.hasFDerivAt.const_add (c p)
    have hc0 : (c p + π 0) ∈ c.symm.source := by simpa using hcp
    rw [show φ = c.symm ∘ fun z => c p + π z from rfl,
      mfderiv_comp_of_eq (y := c p + π 0) ((mdifferentiable_chart p).symm.mdifferentiableAt hc0)
        hl.differentiableAt.mdifferentiableAt rfl, mfderiv_eq_fderiv, hl.fderiv]
    exact ((mdifferentiable_chart p).symm.mfderiv_injective hc0).comp π.injective
  have hk : HasFDerivAt (fun z => κ (g (φ z))) (show ℂ →L[ℝ] EM from
      (mfderiv (𝓡 2) J g (φ 0)).comp (mfderiv 𝓘(ℝ, ℂ) (𝓡 2) φ 0)) 0 := by
    have h := ((hgd.comp 0 hφd).hasMFDerivAt).2
    rw [mfderiv_comp 0 hgd hφd] at h
    have hgφ0 : g (φ 0) = f (x, 0) := by rw [hφ0, hfp]
    simp only [writtenInExtChartAt, extChartAt_model_space_eq_id, PartialEquiv.refl_symm,
      PartialEquiv.refl_coe, comp_def, id_eq, modelWithCornersSelf_coe, range_id] at h
    rw [hgφ0] at h
    exact hasFDerivWithinAt_univ.1 h
  have hval : κ (g (φ 0)) = (κ ∘ f) (x, 0) := by simp [hφ0, hfp]
  set Φ : ℂ → ℂ × ℂ := fun z => inv (κ (g (φ z))) with hΦ
  have hΦd : HasFDerivAt Φ ((Lf.symm : EM →L[ℝ] ℂ × ℂ).comp (show ℂ →L[ℝ] EM from
      (mfderiv (𝓡 2) J g (φ 0)).comp (mfderiv 𝓘(ℝ, ℂ) (𝓡 2) φ 0))) 0 :=
    (hval ▸ hLf.to_localInverse.hasFDerivAt :
      HasFDerivAt inv (Lf.symm : EM →L[ℝ] ℂ × ℂ) (κ (g (φ 0)))).comp 0 hk
  have hΦ0 : Φ 0 = (x, 0) := by
    show inv (κ (g (φ 0))) = _
    rw [hval]
    exact hLf.localInverse_apply_image
  have hev : ∀ᶠ z in 𝓝 (0 : ℂ), (e.symm (g (φ z))).1 = (Φ z).2 := by
    have hkc : ContinuousAt (fun z => κ (g (φ z))) 0 := hk.continuousAt
    have hgc : ContinuousAt (fun z => g (φ z)) 0 :=
      hg.continuous.continuousAt.comp hφc.self_of_nhds
    have hΦe : ∀ᶠ z in 𝓝 (0 : ℂ), Φ z ∈ e₀.source ∩ O :=
      hΦd.continuousAt.eventually_mem ((e₀.open_source.inter hOo).mem_nhds
        (by rw [hΦ0]; exact ⟨hx₀, hxO⟩))
    have hfΦ : ∀ᶠ z in 𝓝 (0 : ℂ), f (Φ z) ∈ κ.source :=
      (ContinuousAt.comp (g := f) (f := Φ) (by
        rw [hΦ0]; exact hf.continuousOn.continuousAt (hU.mem_nhds hx))
        hΦd.continuousAt).eventually_mem (by
          rw [comp_apply, hΦ0]; exact extChartAt_source_mem_nhds _)
    have hgs : ∀ᶠ z in 𝓝 (0 : ℂ), g (φ z) ∈ κ.source :=
      hgc.eventually_mem (by rw [hφ0, ← hfp]; exact extChartAt_source_mem_nhds _)
    have hright : ∀ᶠ z in 𝓝 (0 : ℂ), (κ ∘ f) (Φ z) = κ (g (φ z)) := by
      have h := hLf.eventually_right_inverse
      rw [← hval] at h
      exact hkc.eventually h
    filter_upwards [hΦe, hfΦ, hgs, hright] with z h1 h2 h3 h4
    have hfg : f (Φ z) = g (φ z) := κ.injOn h2 h3 h4
    have hq : ((Φ z).2, (Φ z).1) ∈ e.source := (hsrc _).2 h1
    have : e ((Φ z).2, (Φ z).1) = g (φ z) := (heq h1.1).trans hfg
    rw [← this, e.left_inv hq]
  let A : ℂ →L[ℝ] ℂ := (ContinuousLinearMap.snd ℝ ℂ ℂ).comp
    ((Lf.symm : EM →L[ℝ] ℂ × ℂ).comp (show ℂ →L[ℝ] EM from
      (mfderiv (𝓡 2) J g (φ 0)).comp (mfderiv 𝓘(ℝ, ℂ) (𝓡 2) φ 0)))
  have hA : Injective A := by
    rw [injective_iff_map_eq_zero]
    intro w hw
    set v := mfderiv 𝓘(ℝ, ℂ) (𝓡 2) φ 0 w with hv
    set q := Lf.symm (mfderiv (𝓡 2) J g (φ 0) v) with hq
    have hq2 : q.2 = 0 := hw
    have h := Lf.apply_symm_apply (show EM from mfderiv (𝓡 2) J g (φ 0) v)
    rw [← hq, show q = (q.1, 0) from Prod.ext rfl hq2] at h
    have hv0 : v = 0 := by
      refine htr q.1 v ?_
      rw [hmfd, ← hφ0]
      exact h
    exact hBinj (hv0.trans (map_zero _).symm)
  refine hasNullMeridianAt_of_transverse hW ⟨g, hg.continuous⟩ hgW hgp hgC hφc hφ0 e heC hep
    (L := (LinearEquiv.ofBijective (A : ℂ →ₗ[ℝ] ℂ)
      ⟨hA, LinearMap.injective_iff_surjective.1 hA⟩).toContinuousLinearEquiv) ?_
  exact (hasFDerivAt_snd.comp 0 hΦd).congr_of_eventuallyEq hev

end Sphere

end DiscEmbedding
