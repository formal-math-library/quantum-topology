/-
Surface-knots as smooth embeddings and as subsets of four-space.
-/
import Canon.Lemmas.Manifold.ImmersionCriterion
import Canon.Lemmas.Manifold.ImmersionFactor
import Canon.Lemmas.SurfaceKnot.Family
import Canon.SurfaceKnot.Basic

/-!
# Surface-knots and their images

Carter, Jelsovsky, Kamada, Langford and Saito call a smooth embedding of a closed surface in `ℝ⁴`,
or its image, a knotted surface.  A surface-knot of the library is an orientation together with a
smooth embedding in the sense of Mathlib.  Its image is a compact smooth surface in `ℝ⁴`, every
such surface is the image of a surface-knot as soon as it is oriented, and the image determines the
surface-knot up to a unique diffeomorphism of the parameters.

## Main definitions

* `IsSmoothSurface S`: the subset `S` of `ℝ⁴` is a plane in smooth coordinates near each of its
  points.

## Main results

* `equivEmbedding`: surface-knots are oriented smooth embeddings.
* `existsUnique_diffeomorph_iff_range_eq`: surface-knots with the same image.
* `isSmoothSurface_range`: the image of a surface-knot is a smooth surface.
* `exists_surfaceKnot`: every compact smooth surface in `ℝ⁴` is the image of surface-knots, one for
  each of its orientations.
-/

open Set Function Manifold
open scoped Manifold ContDiff Topology

noncomputable section

namespace Checks.SurfaceKnotImages

open SurfaceKnot (E2 E4)

section Parametrised

variable {M : Type*} [TopologicalSpace M] [ChartedSpace E2 M] [IsManifold (𝓡 2) ∞ M]
  [CompactSpace M] [T2Space M] {N : Type*} [TopologicalSpace N] [ChartedSpace E2 N]
  [IsManifold (𝓡 2) ∞ N] [CompactSpace N] [T2Space N]

/-- A surface-knot is an orientation of the closed surface together with a smooth embedding of it
in four-space. -/
def equivEmbedding : SurfaceKnot M ≃
    Manifold.Orientation (𝓡 2) M × {f : M → E4 // IsSmoothEmbedding (𝓡 2) (𝓡 4) ∞ f} where
  toFun K := (K.orientation, ⟨K.toFun, (isSmoothEmbedding_iff_injective_mfderiv (by simp)).2
    ⟨K.contMDiff, K.injective, K.mfderiv_injective⟩⟩)
  invFun p :=
    { orientation := p.1
      toFun := p.2.1
      contMDiff := ((isSmoothEmbedding_iff_injective_mfderiv (by simp)).1 p.2.2).1
      injective := ((isSmoothEmbedding_iff_injective_mfderiv (by simp)).1 p.2.2).2.1
      mfderiv_injective := ((isSmoothEmbedding_iff_injective_mfderiv (by simp)).1 p.2.2).2.2 }
  left_inv _ := rfl
  right_inv _ := rfl

/-- Two surface-knots have the same image exactly when one is obtained from the other by a
diffeomorphism of the parameters, which is then unique. -/
theorem existsUnique_diffeomorph_iff_range_eq (K : SurfaceKnot M) (K' : SurfaceKnot N) :
    (∃! g : M ≃ₘ⟮𝓡 2, 𝓡 2⟯ N, K.toFun = K'.toFun ∘ g) ↔ range K.toFun = range K'.toFun := by
  constructor
  · rintro ⟨g, hg, -⟩
    rw [hg]
    exact g.surjective.range_comp K'.toFun
  · intro h
    choose g hg using fun u => (h ▸ mem_range_self u : K.toFun u ∈ range K'.toFun)
    choose g' hg' using fun u => (h.symm ▸ mem_range_self u : K'.toFun u ∈ range K.toFun)
    refine ⟨{ toFun := g
              invFun := g'
              left_inv := fun u => K.injective (by rw [hg', hg])
              right_inv := fun u => K'.injective (by rw [hg, hg'])
              contMDiff_toFun := contMDiff_of_comp_eq_of_injective_mfderiv K'.contMDiff
                K'.injective K'.mfderiv_injective K.contMDiff hg
              contMDiff_invFun := contMDiff_of_comp_eq_of_injective_mfderiv K.contMDiff
                K.injective K.mfderiv_injective K'.contMDiff hg' },
      funext fun u => (hg u).symm, fun f hf => ?_⟩
    exact Diffeomorph.ext fun u => K'.injective ((congrFun hf u).symm.trans (hg u).symm)

end Parametrised

/-! ### Smooth surfaces in four-space -/

/-- Smooth coordinates of `ℝ⁴` in which the subset `S` is the plane `ℝ² × 0`. -/
structure Slice (S : Set E4) where
  /-- The coordinates. -/
  chart : OpenPartialHomeomorph E4 (E2 × E2)
  /-- They are smooth. -/
  contDiffOn : ContDiffOn ℝ ∞ chart chart.source
  /-- So is their inverse. -/
  contDiffOn_symm : ContDiffOn ℝ ∞ chart.symm chart.target
  /-- The subset is the plane on which the last two coordinates vanish. -/
  mem_iff : ∀ y ∈ chart.source, y ∈ S ↔ (chart y).2 = 0

/-- The subset `S` of `ℝ⁴` is a smooth surface: near each of its points it is a plane in smooth
coordinates of `ℝ⁴`. -/
def IsSmoothSurface (S : Set E4) : Prop := ∀ x ∈ S, ∃ Φ : Slice S, x ∈ Φ.chart.source

namespace Slice

variable {S : Set E4} (Φ Ψ : Slice S)

/-- A point of `ℝ⁴` whose last two coordinates vanish lies on the surface. -/
theorem symm_mem {u : E2} (hu : (u, 0) ∈ Φ.chart.target) : Φ.chart.symm (u, 0) ∈ S :=
  (Φ.mem_iff _ (Φ.chart.map_target hu)).2 (by rw [Φ.chart.right_inv hu])

/-- The last two coordinates of a point of the surface vanish. -/
theorem chart_eq {y : E4} (hy : y ∈ S) (h : y ∈ Φ.chart.source) :
    Φ.chart y = ((Φ.chart y).1, 0) :=
  Prod.ext rfl ((Φ.mem_iff y h).1 hy)

open Classical in
/-- The point of the surface with given coordinates, or `x` if there is none. -/
def point (x : S) (u : E2) : S :=
  if hu : (u, 0) ∈ Φ.chart.target then ⟨Φ.chart.symm (u, 0), Φ.symm_mem hu⟩ else x

/-- The point of the surface with the coordinates `u` is the point of `ℝ⁴` with the coordinates
`(u, 0)`. -/
theorem coe_point (x : S) {u : E2} (hu : (u, 0) ∈ Φ.chart.target) :
    (Φ.point x u : E4) = Φ.chart.symm (u, 0) := by
  rw [point, dif_pos hu]

/-- The chart of the surface. -/
def surfaceChart (x : S) : OpenPartialHomeomorph S E2 where
  toFun y := (Φ.chart y).1
  invFun := Φ.point x
  source := Subtype.val ⁻¹' Φ.chart.source
  target := {u | (u, 0) ∈ Φ.chart.target}
  map_source' y hy := by
    change ((Φ.chart y).1, 0) ∈ Φ.chart.target
    rw [← Φ.chart_eq y.2 hy]
    exact Φ.chart.map_source hy
  map_target' u hu := by
    rw [mem_preimage, Φ.coe_point x hu]
    exact Φ.chart.map_target hu
  left_inv' y hy := by
    have h := Φ.chart_eq y.2 hy
    have hu : ((Φ.chart y).1, 0) ∈ Φ.chart.target := h ▸ Φ.chart.map_source hy
    exact Subtype.ext (by rw [Φ.coe_point x hu, ← h, Φ.chart.left_inv hy])
  right_inv' u hu := by
    rw [Φ.coe_point x hu, Φ.chart.right_inv hu]
  open_source := Φ.chart.open_source.preimage continuous_subtype_val
  open_target := Φ.chart.open_target.preimage (by fun_prop)
  continuousOn_toFun := continuous_fst.comp_continuousOn
    (Φ.chart.continuousOn.comp continuous_subtype_val.continuousOn fun _ hy => hy)
  continuousOn_invFun := by
    rw [Topology.IsInducing.subtypeVal.continuousOn_iff]
    exact (Φ.chart.continuousOn_symm.comp (f := fun u : E2 => (u, (0 : E2)))
      (by fun_prop) fun _ hu => hu).congr fun u hu => Φ.coe_point x hu

end Slice

/-- The charts of a smooth surface. -/
abbrev surfaceCharts {S : Set E4} (hS : IsSmoothSurface S) : ChartedSpace E2 S where
  atlas := range fun x : S => (hS x x.2).choose.surfaceChart x
  chartAt x := (hS x x.2).choose.surfaceChart x
  mem_chart_source x := (hS x x.2).choose_spec
  chart_mem_atlas x := mem_range_self x

/-- The changes of coordinates are smooth. -/
theorem isManifold_surfaceCharts {S : Set E4} (hS : IsSmoothSurface S) :
    letI := surfaceCharts hS
    IsManifold (𝓡 2) ∞ S := by
  let _ := surfaceCharts hS
  refine isManifold_of_contDiffOn (𝓡 2) ∞ S ?_
  rintro _ _ ⟨x, rfl⟩ ⟨y, rfl⟩
  beta_reduce
  generalize (hS x x.2).choose = Φ
  generalize (hS y y.2).choose = Ψ
  have hsource : ∀ u ∈ ((Φ.surfaceChart x).symm ≫ₕ Ψ.surfaceChart y).source,
      (u, 0) ∈ Φ.chart.target ∧ Φ.chart.symm (u, 0) ∈ Ψ.chart.source := by
    intro u hu
    obtain ⟨h1, h2⟩ := hu
    exact ⟨h1, Φ.coe_point x h1 ▸ h2⟩
  have h : ContDiffOn ℝ ∞ (fun u : E2 => (Ψ.chart (Φ.chart.symm (u, 0))).1)
      ((Φ.surfaceChart x).symm ≫ₕ Ψ.surfaceChart y).source :=
    contDiff_fst.comp_contDiffOn (Ψ.contDiffOn.comp
      (Φ.contDiffOn_symm.comp (f := fun u : E2 => (u, (0 : E2))) (by fun_prop)
        fun u hu => (hsource u hu).1) fun u hu => (hsource u hu).2)
  have hsub : (𝓡 2).symm ⁻¹' ((Φ.surfaceChart x).symm ≫ₕ Ψ.surfaceChart y).source ∩
      range (𝓡 2) ⊆ ((Φ.surfaceChart x).symm ≫ₕ Ψ.surfaceChart y).source := fun u hu => hu.1
  refine (h.mono hsub).congr fun u hu => ?_
  exact congrArg (fun z => (Ψ.chart z).1) (Φ.coe_point x (hsource u hu.1).1)

/-- The inclusion of a smooth surface is smooth, with injective differentials. -/
theorem inclusion {S : Set E4} (hS : IsSmoothSurface S) :
    letI := surfaceCharts hS
    ContMDiff (𝓡 2) (𝓡 4) ∞ (Subtype.val : S → E4) ∧
      ∀ x, Injective (mfderiv (𝓡 2) (𝓡 4) (Subtype.val : S → E4) x) := by
  let _ := surfaceCharts hS
  have _ := isManifold_surfaceCharts hS
  have hsmooth : ContMDiff (𝓡 2) (𝓡 4) ∞ (Subtype.val : S → E4) := by
    intro x
    have hx : x ∈ (chartAt E2 x).source := mem_chart_source E2 x
    obtain ⟨Φ, hΦ⟩ : ∃ Φ : Slice S, Φ.surfaceChart x = chartAt E2 x := ⟨_, rfl⟩
    have h1 : ContMDiffOn (𝓡 2) (𝓡 2) ∞ (chartAt E2 x) (chartAt E2 x).source := contMDiffOn_chart
    have h2 : ContDiffOn ℝ ∞ (fun u : E2 => Φ.chart.symm (u, 0)) (chartAt E2 x).target := by
      rw [← hΦ]
      exact Φ.contDiffOn_symm.comp (f := fun u : E2 => (u, (0 : E2))) (by fun_prop) fun u hu => hu
    have h3 := (h2.contMDiffOn.comp h1 fun y hy => (chartAt E2 x).map_source hy).contMDiffAt
      ((chartAt E2 x).open_source.mem_nhds hx)
    refine h3.congr_of_eventuallyEq ?_
    filter_upwards [(chartAt E2 x).open_source.mem_nhds hx] with y hy
    rw [← hΦ] at hy ⊢
    change (y : E4) = Φ.chart.symm ((Φ.chart y).1, 0)
    rw [← Φ.chart_eq y.2 hy, Φ.chart.left_inv hy]
  refine ⟨hsmooth, fun x => ?_⟩
  have hx : x ∈ (chartAt E2 x).source := mem_chart_source E2 x
  obtain ⟨Φ, hΦ⟩ : ∃ Φ : Slice S, Φ.surfaceChart x = chartAt E2 x := ⟨_, rfl⟩
  have hx' : (x : E4) ∈ Φ.chart.source := by
    rw [← hΦ] at hx
    exact hx
  have hG : MDifferentiableAt (𝓡 4) (𝓡 2) (fun y : E4 => (Φ.chart y).1) x :=
    ((contDiff_fst.comp_contDiffOn Φ.contDiffOn).contDiffAt
      (Φ.chart.open_source.mem_nhds hx')).differentiableAt (by simp) |>.mdifferentiableAt
  have hcomp := mfderiv_comp x hG ((hsmooth x).mdifferentiableAt (by simp))
  have hchart : (fun y : E4 => (Φ.chart y).1) ∘ (Subtype.val : S → E4) = chartAt E2 x := by
    rw [← hΦ]
    rfl
  have hinj : Injective (mfderiv (𝓡 2) (𝓡 2) (chartAt E2 x) x) :=
    (mdifferentiable_chart (I := 𝓡 2) x).mfderiv_injective hx
  rw [← hchart, hcomp] at hinj
  exact Injective.of_comp hinj

/-- **Every compact smooth surface in `ℝ⁴` is the image of surface-knots**, one for each orientation
of the surface: it has a smooth structure for which the inclusion is a smooth embedding. -/
theorem exists_surfaceKnot {S : Set E4} (hS : IsSmoothSurface S) [CompactSpace S] :
    ∃ (_ : ChartedSpace E2 S) (_ : IsManifold (𝓡 2) ∞ S), ∀ o : Manifold.Orientation (𝓡 2) S,
      ∃ K : SurfaceKnot S, K.orientation = o ∧ K.toFun = Subtype.val := by
  let _ := surfaceCharts hS
  have _ := isManifold_surfaceCharts hS
  obtain ⟨h1, h2⟩ := inclusion hS
  exact ⟨inferInstance, inferInstance, fun o => ⟨⟨o, Subtype.val, h1, Subtype.val_injective, h2⟩,
    rfl, rfl⟩⟩

/-- The image of a surface-knot is a smooth surface. -/
theorem isSmoothSurface_range {M : Type*} [TopologicalSpace M] [ChartedSpace E2 M]
    [IsManifold (𝓡 2) ∞ M] [CompactSpace M] [T2Space M] (K : SurfaceKnot M) :
    IsSmoothSurface (range K.toFun) := by
  rintro _ ⟨a, rfl⟩
  -- the surface-knot in a chart
  obtain ⟨g, hg⟩ : ∃ g : E2 → E4, g = K.toFun ∘ (chartAt E2 a).symm := ⟨_, rfl⟩
  have hgs : ContDiffOn ℝ ∞ g (chartAt E2 a).target := by
    rw [hg]
    exact (K.contMDiff.comp_contMDiffOn (contMDiffOn_chart_symm (x := a))).contDiffOn
  have hinj : Injective (fderiv ℝ g (chartAt E2 a a)) := by
    have h := mfderiv_eq_fderiv_chart (K.contMDiff.mdifferentiableAt (x := a) (by simp))
    have h' := K.mfderiv_injective a
    rw [h] at h'
    rw [hg]
    exact h'
  obtain ⟨q, hq, L, Θ, V, hV, haV, hVU, hΘ, hΘs, hgV⟩ := exists_straightening (by simp)
    (chartAt E2 a).open_target (mem_chart_target E2 a) hgs hinj
  -- the coordinates of four-space
  have hq2 : Module.finrank ℝ q = Module.finrank ℝ E2 := by
    have h := Submodule.finrank_add_eq_of_isCompl hq
    rw [LinearMap.finrank_range_of_inj hinj, finrank_euclideanSpace_fin,
      finrank_euclideanSpace_fin] at h
    rw [finrank_euclideanSpace_fin]
    omega
  let P : E4 ≃L[ℝ] E2 × E2 :=
    L.symm.trans ((ContinuousLinearEquiv.refl ℝ E2).prodCongr (.ofFinrankEq hq2))
  have hP0 : ∀ u, P (L (u, 0)) = (u, 0) := fun u => by simp [P]
  have hP : ∀ y, (P y).2 = 0 → y = L ((P y).1, 0) := fun y hy =>
    P.injective (by rw [hP0]; exact Prod.ext rfl hy)
  -- the part of four-space that meets the surface-knot in the disc `V` only
  have hemb := (K.contMDiff.continuous.isClosedEmbedding K.injective).isEmbedding
  obtain ⟨O, hO, hOV⟩ := hemb.isInducing.isOpen_iff.1
    ((chartAt E2 a).isOpen_image_symm_of_subset_target hV hVU)
  have hW : IsOpen (O ∩ (Θ.source ∩ Θ ⁻¹' (P ⁻¹' (Prod.fst ⁻¹' V)))) :=
    hO.inter (Θ.isOpen_inter_preimage ((hV.preimage continuous_fst).preimage P.continuous))
  have hga : g (chartAt E2 a a) = K.toFun a := by
    rw [hg, comp_apply, (chartAt E2 a).left_inv (mem_chart_source E2 a)]
  let Ψ := (Θ.trans P.toHomeomorph.toOpenPartialHomeomorph).restrOpen _ hW
  have hΨ : ∀ y ∈ Ψ.source, y ∈ Θ.source ∧ y ∈ O ∧ (P (Θ y)).1 ∈ V := fun y hy =>
    ⟨hy.2.2.1, hy.2.1, hy.2.2.2⟩
  refine ⟨⟨Ψ, P.contDiff.comp_contDiffOn (hΘ.mono fun y hy => (hΨ y hy).1), ?_, ?_⟩, ?_⟩
  · exact hΘs.comp P.symm.contDiff.contDiffOn fun z hz => hz.1.2
  · intro y hy
    obtain ⟨h1, h2, h3⟩ := hΨ y hy
    constructor
    · rintro ⟨m, rfl⟩
      obtain ⟨u, hu, rfl⟩ : m ∈ (chartAt E2 a).symm '' V := hOV ▸ h2
      have h := (hgV u hu).2
      rw [hg] at h
      change (P (Θ _)).2 = 0
      rw [show Θ (K.toFun ((chartAt E2 a).symm u)) = L (u, 0) from h, hP0]
    · intro h
      have h4 := hP (Θ y) h
      obtain ⟨h5, h6⟩ := hgV _ h3
      refine ⟨(chartAt E2 a).symm (P (Θ y)).1, ?_⟩
      rw [← comp_apply (f := K.toFun), ← hg]
      exact Θ.injOn h5 h1 (h6.trans h4.symm)
  · obtain ⟨h5, h6⟩ := hgV _ haV
    rw [hga] at h5 h6
    have hO' : a ∈ K.toFun ⁻¹' O :=
      hOV ▸ ⟨_, haV, (chartAt E2 a).left_inv (mem_chart_source E2 a)⟩
    refine ⟨⟨h5, mem_univ _⟩, hO', h5, ?_⟩
    change (P (Θ (K.toFun a))).1 ∈ V
    rw [h6, hP0]
    exact haV

end Checks.SurfaceKnotImages
