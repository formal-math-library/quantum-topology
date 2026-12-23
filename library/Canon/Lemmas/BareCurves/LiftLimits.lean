/-
Curves on a threefold converge, with their derivatives, if maps of a surface do.
-/
import Canon.Lemmas.BareCurves.HitCorner
import Canon.Lemmas.BareCurves.SmoothLimits
import Canon.Lemmas.Manifold.FieldExtension

/-!
# Convergence of curves on a threefold

Maps of a surface send curves of the surface, for example its boundary, to a threefold.  If the maps
converge with their derivatives, the curves on the threefold do.

## Main results

* `BareCurves.TendsC1.of_comp_left`: maps to a submanifold converge if their composites with the
  embedding do.
* `BareCurves.tendsC1_of_comp_eq`: curves on a threefold.
* `BareCurves.eventually_dist_lt_of_periodic`: periodic functions converge uniformly.
-/

open Filter Function Manifold Set Topology
open scoped ContDiff

noncomputable section

namespace BareCurves

/-- Three-space. -/
private abbrev R3 : Type := EuclideanSpace ℝ (Fin 3)

section Convergence

variable {E E' G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup E']
  [NormedSpace ℝ E'] [NormedAddCommGroup G] [NormedSpace ℝ G] {H H' L : Type*} [TopologicalSpace H]
  [TopologicalSpace H'] [TopologicalSpace L] {I : ModelWithCorners ℝ E H}
  {I' : ModelWithCorners ℝ E' H'} {I'' : ModelWithCorners ℝ G L} {κ D Y Z : Type*}
  [TopologicalSpace D] [ChartedSpace H D] [IsManifold I 1 D] [TopologicalSpace Y]
  [ChartedSpace H' Y] [IsManifold I' 1 Y] [TopologicalSpace Z] [ChartedSpace L Z]
  [IsManifold I'' 1 Z] {l : Filter κ} {K : Set D}

/-- The composites with a map to the domain converge. -/
theorem TendsC1.comp_right {f' : κ → D → Y} {f : D → Y} (h : TendsC1 I I' l f' f univ)
    (hf' : ∀ᶠ a in l, MDifferentiable I I' (f' a)) (hf : MDifferentiable I I' f)
    {γ : Z → D} (hγ : ContMDiff I'' I 1 γ) :
    TendsC1 I'' I' l (fun a => f' a ∘ γ) (f ∘ γ) univ := by
  intro ξ _
  have h1 {f : D → Y} (hf : MDifferentiable I I' f) (v : TangentBundle I'' Z) :
      tangentMap I'' I' (f ∘ γ) v = tangentMap I I' f (tangentMap I'' I γ v) :=
    tangentMap_comp_at v (hf _) (hγ.mdifferentiable (by simp) _)
  rw [h1 hf]
  refine ((h _ trivial).comp (tendsto_fst.prodMk
    (((hγ.continuous_tangentMap le_rfl).tendsto ξ).comp tendsto_snd))).congr' ?_
  filter_upwards [tendsto_fst.eventually hf'] with q hq using (h1 hq q.2).symm

/-- Maps to a submanifold converge, with their derivatives, if their composites with the embedding
do. -/
theorem TendsC1.of_comp_left {f' : κ → D → Y} {f : D → Y} {g : Y → Z}
    (h : TendsC1 I I'' l (fun a => g ∘ f' a) (g ∘ f) K) (hK : IsOpen K)
    (hf' : ∀ᶠ a in l, MDifferentiableOn I I' (f' a) K) (hf : MDifferentiableOn I I' f K)
    (hg : ContMDiff I' I'' 1 g) (hg' : IsInducing g)
    (hr : ∀ y, ∃ r : Z → Y, ContMDiffAt I'' I' 1 r (g y) ∧ ∀ᶠ y' in 𝓝 y, r (g y') = y') :
    TendsC1 I I' l f' f K := by
  intro ξ hξ
  obtain ⟨r, hr, hrg⟩ := hr (f ξ.1)
  have hd {f : D → Y} (hf : MDifferentiableOn I I' f K) {v : TangentBundle I D} (hv : v.1 ∈ K)
      (h1 : ContMDiffAt I'' I' 1 r (g (f v.1))) (h2 : ∀ᶠ y' in 𝓝 (f v.1), r (g y') = y') :
      tangentMap I'' I' r (tangentMap I I'' (g ∘ f) v) = tangentMap I I' f v := by
    have h3 := (hf _ hv).mdifferentiableAt (hK.mem_nhds hv)
    rw [← tangentMap_comp_at v (h1.mdifferentiableAt (by simp))
      ((hg.mdifferentiable (by simp) _).comp _ h3)]
    have h4 : r ∘ g ∘ f =ᶠ[𝓝 v.1] f := h3.continuousAt.eventually h2
    rw [tangentMap, tangentMap, h4.mfderiv_eq, h4.eq_of_nhds]
  have h5 : Tendsto (fun q : κ × TangentBundle I D => f' q.1 q.2.1) (l ×ˢ 𝓝 ξ) (𝓝 (f ξ.1)) := by
    rw [hg'.nhds_eq_comap, tendsto_comap_iff]
    exact ((FiberBundle.continuous_proj G (TangentSpace I'' (M := Z))).tendsto _).comp (h ξ hξ)
  rw [← hd hf hξ hr hrg]
  refine ((continuousAt_tangentMap hr).tendsto.comp (h ξ hξ)).congr' ?_
  filter_upwards [h5.eventually (eventually_eventually_nhds.2 hrg), tendsto_fst.eventually hf',
    ((hg.continuous.tendsto _).comp h5).eventually
      ((contMDiffAt_iff_contMDiffAt_nhds (n := 1) (by simp)).1 hr), tendsto_snd.eventually
    ((FiberBundle.continuous_proj E (TangentSpace I (M := D))).continuousAt.preimage_mem_nhds
      (hK.mem_nhds hξ))] with q h6 h7 h8 h9 using hd h7 h9 h8 h6

/-- The derivatives of curves converge locally uniformly. -/
theorem TendsC1.tendsto_deriv {c' : κ → ℝ → E'} {c : ℝ → E'}
    (h : TendsC1 𝓘(ℝ, ℝ) 𝓘(ℝ, E') l c' c univ) (s : ℝ) :
    Tendsto (fun q : κ × ℝ => deriv (c' q.1) q.2) (l ×ˢ 𝓝 s) (𝓝 (deriv c s)) := by
  have h1 := h.tendsto_mfderiv (p := s) trivial (1 : ℝ)
  simp only [extChartAt_model_space_eq_id, PartialEquiv.refl_target, PartialEquiv.refl_symm,
    PartialEquiv.refl_coe, id_eq, nhdsWithin_univ, modelWithCornersSelf_coe, range_id,
    mfderiv_eq_fderiv, mfderivWithin_univ] at h1
  exact h1.congr fun q => congrArg (fderiv ℝ (c' q.1) q.2) (by simp : fderiv ℝ id q.2 (1 : ℝ) = 1)

end Convergence

/-- Periodic functions that converge locally uniformly converge uniformly. -/
theorem eventually_dist_lt_of_periodic {κ Y : Type*} [PseudoMetricSpace Y] {l : Filter κ}
    {g' : κ → ℝ → Y} {g : ℝ → Y} (hg' : ∀ᶠ a in l, Periodic (g' a) 1) (hg : Periodic g 1)
    (hgc : Continuous g) (h : ∀ s, Tendsto (fun q : κ × ℝ => g' q.1 q.2) (l ×ˢ 𝓝 s) (𝓝 (g s)))
    {ε : ℝ} (hε : 0 < ε) : ∀ᶠ a in l, ∀ s, dist (g' a s) (g s) < ε := by
  have h1 : ∀ᶠ q in l ×ˢ 𝓝ˢ (Icc (0 : ℝ) 1), dist (g' q.1 q.2) (g q.2) < ε :=
    isCompact_Icc.mem_prod_nhdsSet_of_forall fun s _ => by
      have h2 := ((h s).dist ((hgc.tendsto s).comp tendsto_snd))
      rw [dist_self] at h2
      exact h2.eventually (gt_mem_nhds hε)
  filter_upwards [h1.curry, hg'] with a h2 h3 s
  have h4 := h2.self_of_nhdsSet (Int.fract s) ⟨Int.fract_nonneg s, (Int.fract_lt_one s).le⟩
  have h5 {f : ℝ → Y} (hf : Periodic f 1) : f (Int.fract s) = f s := by
    simpa using hf.sub_int_mul_eq (x := s) ⌊s⌋
  rwa [h5 h3, h5 hg] at h4

section Lift

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {X : Type} [TopologicalSpace X]
  [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X] {S : Type} [TopologicalSpace S]
  [ChartedSpace (EuclideanHalfSpace 2) S] [IsManifold (𝓡∂ 2) 1 S] {U : TopologicalSpace.Opens R3}
  {i : U → X} (hi : Manifold.IsSmoothEmbedding (𝓡 3) 𝓘(ℝ, E) ∞ i)
include hi

omit [IsManifold 𝓘(ℝ, E) ∞ X] [IsManifold (𝓡∂ 2) 1 S] in
/-- The curves on the threefold are smooth. -/
theorem contMDiff_of_comp_eq {f : S → X} (hf : ContMDiff (𝓡∂ 2) 𝓘(ℝ, E) ∞ f) {γ : ℝ → S}
    (hγ : ContMDiff 𝓘(ℝ, ℝ) (𝓡∂ 2) ∞ γ) {c : ℝ → U} (hc : ∀ s, i (c s) = f (γ s)) :
    ContMDiff 𝓘(ℝ, ℝ) (𝓡 3) ∞ c := by
  have h : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, E) ∞ (i ∘ c) := by
    rw [show i ∘ c = f ∘ γ from funext hc]
    exact hf.comp hγ
  exact (ContMDiff.iff_comp_isImmersion hi.isImmersion).2
    ⟨hi.isEmbedding.continuous_iff.2 h.continuous, h⟩

variable [FiniteDimensional ℝ E]

/-- **Curves on a threefold** that are images of curves on a surface converge, with their
derivatives, if the maps of the surface do. -/
theorem tendsC1_of_comp_eq {κ : Type*} {l : Filter κ} {f' : κ → S → X} {f : S → X}
    (hf' : ∀ᶠ a in l, ContMDiff (𝓡∂ 2) 𝓘(ℝ, E) ∞ (f' a)) (hf : ContMDiff (𝓡∂ 2) 𝓘(ℝ, E) ∞ f)
    (h : TendsC1 (𝓡∂ 2) 𝓘(ℝ, E) l f' f univ) {γ : ℝ → S} (hγ : ContMDiff 𝓘(ℝ, ℝ) (𝓡∂ 2) ∞ γ)
    {c' : κ → ℝ → U} {c : ℝ → U} (hc' : ∀ᶠ a in l, ∀ s, i (c' a s) = f' a (γ s))
    (hc : ∀ s, i (c s) = f (γ s)) :
    TendsC1 𝓘(ℝ, ℝ) 𝓘(ℝ, R3) l (fun a s => (c' a s : R3)) (fun s => (c s : R3)) univ := by
  have hcs := contMDiff_of_comp_eq hi hf hγ hc
  have hcs' : ∀ᶠ a in l, ContMDiff 𝓘(ℝ, ℝ) (𝓡 3) ∞ (c' a) := by
    filter_upwards [hf', hc'] with a h1 h2 using contMDiff_of_comp_eq hi h1 hγ h2
  have hcd' : ∀ᶠ a in l, MDifferentiableOn 𝓘(ℝ, ℝ) (𝓡 3) (c' a) univ :=
    hcs'.mono fun a ha => (ha.mdifferentiable (by simp)).mdifferentiableOn
  have hcd := (hcs.mdifferentiable (by simp)).mdifferentiableOn (s := univ)
  have h1 : TendsC1 𝓘(ℝ, ℝ) (𝓡 3) l c' c univ := by
    refine TendsC1.of_comp_left (g := i) ?_ isOpen_univ hcd' hcd (hi.contMDiff.of_le (by simp))
      hi.isEmbedding.isInducing fun m => ?_
    · rw [show i ∘ c = f ∘ γ from funext hc]
      refine (h.comp_right (hf'.mono fun a ha => ha.mdifferentiable (by simp))
        (hf.mdifferentiable (by simp)) (hγ.of_le (by simp))).congr' ?_
      filter_upwards [hc'] with a ha using (funext ha).symm
    · obtain ⟨O, r, hO, hm, hr, hri⟩ := Manifold.IsEmbeddedSubmanifold.exists_localRetraction
        ⟨hi.isEmbedding, hi.contMDiff, hi.isImmersion.injective_mfderiv (by simp)⟩ m
      exact ⟨r, (hr.contMDiffAt (hO.mem_nhds hm)).of_le (by simp),
        (hi.contMDiff.continuous.continuousAt.eventually (hO.mem_nhds hm)).mono hri⟩
  exact h1.comp_left isOpen_univ hcd' hcd (contMDiff_subtype_val.of_le le_top)

end Lift

end BareCurves
