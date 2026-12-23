/-
Maps to a strip that extend smoothly across its boundary.
-/
import Canon.Topology.PiecewiseLinear.CombinatorialManifold
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Geometry.Manifold.Instances.Icc
import Mathlib.Geometry.Manifold.MFDeriv.SpecificFunctions
import Mathlib.Topology.MetricSpace.HausdorffDimension

/-!
# No triangulation of a strip extends smoothly across its boundary

`ComplementaryLemmas.PiecewiseSmoothIsotopy.ExtendsSmoothly` asks that a map of a polyhedron to the strip
is, on each face, the restriction of a map that is smooth in a neighbourhood of the face, with
values in the strip. When the manifold is the strip `ℝ × [0, 1]`, the second coordinate of such a
map has a minimum wherever it vanishes, so its derivative vanishes there, and a face on which the
map is an immersion is at most a line if it meets the boundary of the strip.

* `ComplementaryLemmas.PiecewiseSmoothIsotopy.not_forall_mem_range_of_isPiecewiseDifferentiable`: no such
  map of a finite polyhedron covers `[0, 1] × [0, 1]`. This is why
  `Geometry.SimplicialComplex.IsPiecewiseDifferentiable` reads the map in charts, and lets the
  smooth extension leave the range of the chart.
-/

open Set Geometry Topology
open scoped Manifold ContDiff

namespace ComplementaryLemmas.PiecewiseSmoothIsotopy

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A smooth map to the strip `ℝ × [0, 1]` has smooth coordinates. -/
theorem contDiffOn_coordinates {f : E → ℝ × Icc (0 : ℝ) 1} {U : Set E}
    (hf : ContMDiffOn 𝓘(ℝ, E) (𝓘(ℝ, ℝ).prod (𝓡∂ 1)) ∞ f U) :
    ContDiffOn ℝ ∞ (fun y => ((f y).1, ((f y).2 : ℝ))) U := by
  have h1 : ContDiffOn ℝ ∞ (fun y => (f y).1) U :=
    contMDiffOn_iff_contDiffOn.1 (contMDiff_fst.comp_contMDiffOn hf)
  have h2 : ContDiffOn ℝ ∞ (fun y => ((f y).2 : ℝ)) U :=
    contMDiffOn_iff_contDiffOn.1
      (contMDiff_subtypeVal_Icc.comp_contMDiffOn (contMDiff_snd.comp_contMDiffOn hf))
  exact h1.prodMk h2

/-- The derivative of the inclusion of the interval `[0, 1]` in the line is injective. -/
theorem eq_zero_of_mfderiv_subtypeVal {z : Icc (0 : ℝ) 1} {v : TangentSpace (𝓡∂ 1) z}
    (h : mfderiv (𝓡∂ 1) 𝓘(ℝ, ℝ) (Subtype.val : Icc (0 : ℝ) 1 → ℝ) z v = 0) : v = 0 := by
  have h1 := mfderiv_subtypeVal_Icc_one z
  have h0 : (1 : TangentSpace (𝓡∂ 1) z) ≠ 0 := fun h0 => by
    rw [h0, map_zero] at h1
    exact zero_ne_one (α := ℝ) h1
  have hd : Module.finrank ℝ (TangentSpace (𝓡∂ 1) z) = 1 := finrank_euclideanSpace_fin
  obtain ⟨c, rfl⟩ := (finrank_eq_one_iff_of_nonzero' _ h0).1 hd v
  rw [map_smul, h1] at h
  have hc : c = 0 := (mul_one c).symm.trans h
  rw [hc, zero_smul]

/-- A map to the strip `ℝ × [0, 1]` that is defined and smooth in a neighbourhood of a point of the
boundary is an immersion there on lines at most. -/
theorem finrank_le_one_of_mfderiv {f : E → ℝ × Icc (0 : ℝ) 1} {U : Set E} {x : E} (hU : U ∈ 𝓝 x)
    (hf : ContMDiffOn 𝓘(ℝ, E) (𝓘(ℝ, ℝ).prod (𝓡∂ 1)) ∞ f U) (hx : ((f x).2 : ℝ) = 0)
    {V : Submodule ℝ E}
    (hV : ∀ v ∈ V, mfderiv 𝓘(ℝ, E) (𝓘(ℝ, ℝ).prod (𝓡∂ 1)) f x v = 0 → v = 0) :
    Module.finrank ℝ V ≤ 1 := by
  have hfx : MDifferentiableAt 𝓘(ℝ, E) (𝓘(ℝ, ℝ).prod (𝓡∂ 1)) f x :=
    (hf.contMDiffAt hU).mdifferentiableAt (by simp)
  have h1 : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, ℝ) (fun y => (f y).1) x := hfx.fst
  have h2 : MDifferentiableAt 𝓘(ℝ, E) (𝓡∂ 1) (fun y => (f y).2) x := hfx.snd
  have hmin : IsLocalMin (fun y => ((f y).2 : ℝ)) x :=
    Filter.Eventually.of_forall fun y => hx.trans_le (f y).2.2.1
  have hval : MDifferentiableAt (𝓡∂ 1) 𝓘(ℝ, ℝ) (Subtype.val : Icc (0 : ℝ) 1 → ℝ) (f x).2 :=
    (contMDiff_subtypeVal_Icc (n := ∞)).contMDiffAt.mdifferentiableAt (by simp)
  have h20 : ∀ v, mfderiv 𝓘(ℝ, E) (𝓡∂ 1) (fun y => (f y).2) x v = 0 := fun v => by
    refine eq_zero_of_mfderiv_subtypeVal ?_
    have h3 := mfderiv_comp x hval h2
    have h4 : mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℝ) (Subtype.val ∘ fun y => (f y).2) x = 0 := by
      rw [mfderiv_eq_fderiv]
      exact hmin.fderiv_eq_zero
    rw [h4] at h3
    exact (congrArg (· v) h3).symm
  let L : V →ₗ[ℝ] ℝ := (fderiv ℝ (fun y => (f y).1) x).toLinearMap ∘ₗ V.subtype
  have hL : Function.Injective L := by
    refine (injective_iff_map_eq_zero L).2 fun v hv => Subtype.ext (hV v v.2 ?_)
    have h5 := mfderiv_prodMk h1 h2
    have h6 : mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℝ) (fun y => (f y).1) x (v : E) = 0 := by
      rw [mfderiv_eq_fderiv]; exact hv
    refine (congrArg (· (v : E)) h5).trans ?_
    exact Prod.ext h6 (h20 (v : E))
  simpa using LinearMap.finrank_le_finrank_of_injective hL

/-- A map of a polyhedron to the strip `ℝ × [0, 1]` *extends smoothly* if it is, on each face, the
restriction of a map to the strip that is smooth in a neighbourhood of the face and an immersion on
the directions of the face. This is stronger than
`Geometry.SimplicialComplex.IsPiecewiseDifferentiable`, where the extension may leave the strip. -/
def ExtendsSmoothly (K : SimplicialComplex ℝ E) (ψ : K.space → ℝ × Icc (0 : ℝ) 1) : Prop :=
  ∀ s ∈ K.faces, ∃ f : E → ℝ × Icc (0 : ℝ) 1, ∃ U : Set E,
    IsOpen U ∧ convexHull ℝ (s : Set E) ⊆ U ∧
    ContMDiffOn 𝓘(ℝ, E) (𝓘(ℝ, ℝ).prod (𝓡∂ 1)) ∞ f U ∧
    (∀ x : K.space, (x : E) ∈ convexHull ℝ (s : Set E) → f x = ψ x) ∧
    ∀ x ∈ convexHull ℝ (s : Set E), ∀ v ∈ vectorSpan ℝ (s : Set E),
      mfderiv 𝓘(ℝ, E) (𝓘(ℝ, ℝ).prod (𝓡∂ 1)) f x v = 0 → v = 0

/-- The image of a face, read in the plane, under a map to the strip `ℝ × [0, 1]` that extends
smoothly across the boundary of the strip: it is compact, and it has dimension at most one or misses
the boundary line. -/
theorem isCompact_face [FiniteDimensional ℝ E] {K : SimplicialComplex ℝ E}
    {ψ : K.space → ℝ × Icc (0 : ℝ) 1}
    (hψ : ExtendsSmoothly K ψ) {s : Finset E} (hs : s ∈ K.faces) :
    IsCompact ((fun x => ((ψ x).1, ((ψ x).2 : ℝ))) '' {x | (x : E) ∈ convexHull ℝ (s : Set E)}) ∧
      (dimH ((fun x => ((ψ x).1, ((ψ x).2 : ℝ))) '' {x | (x : E) ∈ convexHull ℝ (s : Set E)}) ≤ 1 ∨
        ∀ x : K.space, (x : E) ∈ convexHull ℝ (s : Set E) → ((ψ x).2 : ℝ) ≠ 0) := by
  obtain ⟨f, U, hU, hsU, hf, hfψ, hinj⟩ := hψ s hs
  have he : (fun x => ((ψ x).1, ((ψ x).2 : ℝ))) '' {x | (x : E) ∈ convexHull ℝ (s : Set E)} =
      (fun y => ((f y).1, ((f y).2 : ℝ))) '' convexHull ℝ (s : Set E) := by
    ext p
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨x, hx, by simp only [hfψ x hx]⟩
    · rintro ⟨x, hx, rfl⟩
      have hx' : x ∈ K.space := SimplicialComplex.mem_space_iff.2 ⟨s, hs, hx⟩
      exact ⟨⟨x, hx'⟩, hx, by simp only [← hfψ ⟨x, hx'⟩ hx]⟩
  have hF := (contDiffOn_coordinates hf).mono hsU
  rw [he]
  refine ⟨(s.finite_toSet.isCompact_convexHull (𝕜 := ℝ)).image_of_continuousOn hF.continuousOn, ?_⟩
  by_cases h : ∃ x ∈ convexHull ℝ (s : Set E), ((f x).2 : ℝ) = 0
  · obtain ⟨x, hx, hx0⟩ := h
    left
    have hr := finrank_le_one_of_mfderiv (hU.mem_nhds (hsU hx)) hf hx0 (hinj x hx)
    refine ((hF.of_le (by simp)).dimH_image_le (convex_convexHull ℝ _) subset_rfl).trans ?_
    rw [Real.Convex.dimH_eq_finrank_vectorSpan (convex_convexHull ℝ _) ⟨x, hx⟩,
      ← direction_affineSpan, affineSpan_convexHull, direction_affineSpan]
    exact_mod_cast hr
  · right
    intro x hx h0
    exact h ⟨x, hx, by rw [hfψ x hx, h0]⟩

/-- A polyhedron does not cover the strip `[0, 1] × [0, 1]` by a map that is, on each face, the
restriction of a map smooth and immersive in a neighbourhood with values in the strip: a face that
meets the boundary is at most a line. -/
theorem not_forall_mem_range_of_isPiecewiseDifferentiable [FiniteDimensional ℝ E]
    {K : SimplicialComplex ℝ E} (hK : K.faces.Finite) {ψ : K.space → ℝ × Icc (0 : ℝ) 1}
    (hψ : ExtendsSmoothly K ψ) :
    ¬ ∀ t ∈ Icc (0 : ℝ) 1, ∀ x, (t, x) ∈ range ψ := by
  intro h
  let A : Finset E → Set (ℝ × ℝ) := fun s =>
    (fun x => ((ψ x).1, ((ψ x).2 : ℝ))) '' {x | (x : E) ∈ convexHull ℝ (s : Set E)}
  let S : Set (Finset E) := {s ∈ K.faces | dimH (A s) ≤ 1}
  let T : Set (Finset E) := {s ∈ K.faces |
    ∀ x : K.space, (x : E) ∈ convexHull ℝ (s : Set E) → ((ψ x).2 : ℝ) ≠ 0}
  have hT : IsClosed (⋃ s ∈ T, A s) := (hK.subset fun s hs => hs.1).isClosed_biUnion fun s hs =>
    (isCompact_face hψ hs.1).1.isClosed
  have hS : dimH (⋃ s ∈ S, A s) ≤ 1 := by
    rw [dimH_bUnion (hK.subset fun s hs => hs.1).countable]
    exact iSup₂_le fun s hs => hs.2
  have hp : ((2⁻¹ : ℝ), (0 : ℝ)) ∈ (⋃ s ∈ T, A s)ᶜ := by
    simp only [mem_compl_iff, mem_iUnion, not_exists]
    rintro s hs ⟨x, hx, hx0⟩
    exact hs.2 x hx (congrArg Prod.snd hx0)
  have hc : ((2⁻¹ : ℝ), (0 : ℝ)) ∈ closure (Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1) := by
    rw [closure_prod_eq, closure_Ioo zero_ne_one]
    exact ⟨⟨by norm_num, by norm_num⟩, ⟨le_rfl, zero_le_one⟩⟩
  have hne := mem_closure_iff.1 hc _ hT.isOpen_compl hp
  have hsub : (⋃ s ∈ T, A s)ᶜ ∩ Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1 ⊆ ⋃ s ∈ S, A s := by
    rintro ⟨t, r⟩ ⟨hq, ht, hr⟩
    obtain ⟨x, hx⟩ := h t (Ioo_subset_Icc_self ht) ⟨r, Ioo_subset_Icc_self hr⟩
    obtain ⟨s, hs, hxs⟩ := SimplicialComplex.mem_space_iff.1 x.2
    have hA : (t, r) ∈ A s := ⟨x, hxs, by simp only [hx]⟩
    refine mem_iUnion₂.2 ⟨s, ⟨hs, (isCompact_face hψ hs).2.resolve_right fun h0 => hq ?_⟩, hA⟩
    exact mem_iUnion₂.2 ⟨s, ⟨hs, h0⟩, hA⟩
  have hopen : IsOpen ((⋃ s ∈ T, A s)ᶜ ∩ Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1) :=
    hT.isOpen_compl.inter (isOpen_Ioo.prod isOpen_Ioo)
  have h2 := (dimH_mono hsub).trans hS
  rw [Real.dimH_of_nonempty_interior (by rwa [hopen.interior_eq])] at h2
  norm_num at h2

end ComplementaryLemmas.PiecewiseSmoothIsotopy
