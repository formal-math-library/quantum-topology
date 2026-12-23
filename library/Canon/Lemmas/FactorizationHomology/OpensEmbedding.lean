/-
Inclusions of open subsets of a manifold are local diffeomorphisms.
-/
import Mathlib.Geometry.Manifold.LocalDiffeomorph
import Canon.Lemmas.Manifold.Orientation.Opens

/-!
# Inclusions of open subsets of a manifold

For open subsets `U ≤ V` of a manifold `M`, the inclusion `U → V` is an injective local
diffeomorphism whose differential is the identity of the model vector space, and it preserves
the restrictions of an orientation of `M`.

## Main results

* `FactorizationHomology.isLocalDiffeomorph_of_contMDiffOn_inverse`: a smooth open map with a
  left inverse that is smooth on its image is a local diffeomorphism.
* `FactorizationHomology.isLocalDiffeomorph_opens_inclusion`,
  `FactorizationHomology.isLocalDiffeomorph_opens_val`.
* `FactorizationHomology.mfderiv_opens_inclusion`.
* `FactorizationHomology.preserves_opens_inclusion`.
-/

open scoped Manifold Topology ContDiff
open Set TopologicalSpace

namespace FactorizationHomology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H' N]

/-- A smooth open map with a left inverse that is smooth on its image is a local
diffeomorphism. -/
theorem isLocalDiffeomorph_of_contMDiffOn_inverse {n : WithTop ℕ∞} {f : M → N} {g : N → M}
    (hf : ContMDiff I J n f) (hopen : IsOpenMap f) (hg : ContMDiffOn J I n g (range f))
    (hgf : ∀ x, g (f x) = x) : IsLocalDiffeomorph I J n f := fun x =>
  ⟨{ toFun := f
     invFun := g
     source := univ
     target := range f
     map_source' := fun y _ => mem_range_self y
     map_target' := fun _ _ => mem_univ _
     left_inv' := fun y _ => hgf y
     right_inv' := by
       rintro _ ⟨y, rfl⟩
       rw [hgf]
     open_source := isOpen_univ
     open_target := hopen.isOpen_range
     contMDiffOn_toFun := hf.contMDiffOn
     contMDiffOn_invFun := hg }, mem_univ x, fun _ _ => rfl⟩

/-- The inclusion of an open subset of a manifold into a larger one is a local
diffeomorphism. -/
theorem isLocalDiffeomorph_opens_inclusion {U V : Opens M} (h : U ≤ V) :
    IsLocalDiffeomorph I I ∞ (Opens.inclusion h : U → V) := by
  intro x
  classical
  let g : V → U := fun y => if hy : (y : M) ∈ U then ⟨y, hy⟩ else x
  have hopen : IsOpenMap (Opens.inclusion h : U → V) :=
    (Topology.IsOpenEmbedding.of_comp (Opens.inclusion h) V.isOpen.isOpenEmbedding_subtypeVal
      U.isOpen.isOpenEmbedding_subtypeVal).isOpenMap
  refine isLocalDiffeomorph_of_contMDiffOn_inverse (g := g) (contMDiff_inclusion h) hopen ?_
    (fun y => ?_) x
  · rintro _ ⟨y, rfl⟩
    refine ContMDiffAt.contMDiffWithinAt ?_
    rw [← ContMDiffAt.subtypeVal_comp_iff]
    have hev : ((Subtype.val : U → M) ∘ g) =ᶠ[𝓝 (Opens.inclusion h y)] (Subtype.val : V → M) := by
      have hU : {z : V | (z : M) ∈ U} ∈ 𝓝 (Opens.inclusion h y) :=
        (U.isOpen.preimage continuous_subtype_val).mem_nhds y.2
      filter_upwards [hU] with z hz
      simp only [Function.comp_apply, g, dif_pos (show (z : M) ∈ U from hz)]
    exact (contMDiff_subtype_val _).congr_of_eventuallyEq hev
  · simp only [g, dif_pos (show ((Opens.inclusion h y : V) : M) ∈ U from y.2)]

/-- The inclusion of an open subset of a manifold is a local diffeomorphism. -/
theorem isLocalDiffeomorph_opens_val (U : Opens M) :
    IsLocalDiffeomorph I I ∞ (Subtype.val : U → M) := by
  intro x
  classical
  let g : M → U := fun y => if hy : y ∈ U then ⟨y, hy⟩ else x
  refine isLocalDiffeomorph_of_contMDiffOn_inverse (g := g) contMDiff_subtype_val
    U.isOpen.isOpenMap_subtype_val ?_ (fun y => ?_) x
  · rintro _ ⟨y, rfl⟩
    refine ContMDiffAt.contMDiffWithinAt ?_
    rw [← ContMDiffAt.subtypeVal_comp_iff]
    have hev : ((Subtype.val : U → M) ∘ g) =ᶠ[𝓝 (y : M)] id := by
      filter_upwards [U.isOpen.mem_nhds y.2] with z hz
      simp only [Function.comp_apply, g, dif_pos (show z ∈ U from hz), id]
    exact contMDiffAt_id.congr_of_eventuallyEq hev
  · simp only [g, dif_pos (show (y : M) ∈ U from y.2)]

/-- The differential of the inclusion of an open subset of a manifold into a larger one is the
identity of the model vector space. -/
theorem mfderiv_opens_inclusion {U V : Opens M} (h : U ≤ V) (x : U) :
    mfderiv I I (Opens.inclusion h : U → V) x = ContinuousLinearMap.id ℝ E := by
  have hc := mfderiv_comp (I := I) (I' := I) (I'' := I) x
    ((contMDiff_subtype_val (U := V) (n := 1) (Opens.inclusion h x)).mdifferentiableAt one_ne_zero)
    ((contMDiff_inclusion (n := 1) h x).mdifferentiableAt one_ne_zero)
  have hval : ((Subtype.val : V → M) ∘ (Opens.inclusion h : U → V)) = (Subtype.val : U → M) :=
    rfl
  rw [hval, Manifold.mfderiv_opens_subtype_val, Manifold.mfderiv_opens_subtype_val] at hc
  exact hc.symm

variable [IsManifold I 1 M]

/-- The inclusion of an open subset of an oriented manifold into a larger one preserves the
restricted orientations. -/
theorem preserves_opens_inclusion (o : Manifold.Orientation I M) {U V : Opens M} (h : U ≤ V) :
    (o.restrictOpens U).Preserves (o.restrictOpens V) (Opens.inclusion h : U → V) := by
  rw [Manifold.Orientation.preserves_iff]
  intro x
  refine ⟨LinearEquiv.refl ℝ E, fun v => ?_, ?_⟩
  · rw [mfderiv_opens_inclusion]
    rfl
  · exact Manifold.Orientation.map_refl_apply (V := E) (o.toFun (x : M))

end FactorizationHomology
