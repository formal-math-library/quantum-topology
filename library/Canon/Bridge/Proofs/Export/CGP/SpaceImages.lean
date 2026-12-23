import Canon.Bridge.Proofs.Manifold.SmoothOrientation
import Canon.Lemmas.LatticeConjectures.Skein.Proofs.Realisation.PushGraph
import Canon.Lemmas.RibbonGraph.InManifoldMap
import Canon.Other.Proofs.Lemmas.Manifold.FullTwist
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.FennRourke.TwistStep
import Canon.Other.Proofs.Lemmas.Manifold.Surface.Twists.Germs
import Canon.Skein.Module.RibbonCoefficients

/-!
# Images of ribbon graphs in space

A diffeomorphism of space with a compactly supported isotopy to the identity carries every ribbon
graph to an image isotopic to it, and the full twist carries every ribbon graph off its wall to an
image.  Images compose, and maps that agree near a graph have the same images of it.

## Main results

* `Export.SpaceImages.exists_isImage`, `Export.SpaceImages.isotopic_of_isImage`
* `Export.SpaceImages.exists_isImage_fullTwist`
* `Export.SpaceImages.isImage_comp`, `Export.SpaceImages.isImage_of_comp`,
  `Export.SpaceImages.isImage_congr`
-/

universe v u

open CategoryTheory MonoidalCategory Set Function Filter RibbonGraphB
open scoped Manifold ContDiff Topology

noncomputable section

namespace Export.SpaceImages

open Canon (IsIsotopicToIdIn twistWall fullTwist)

/-- Euclidean space of dimension three. -/
private abbrev Space : Type := EuclideanSpace ℝ (Fin 3)
/-- The standard orientation of space. -/
private abbrev o₃ : Manifold.Orientation (𝓡 3) (EuclideanSpace ℝ (Fin 3)) :=
  Manifold.Orientation.euclidean 3

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {T T' T'' : InManifold C o₃} {f g h : Space → Space} {U : Set Space}

/-- The wall of the twist is closed. -/
theorem isClosed_twistWall : IsClosed twistWall :=
  (isClosed_eq (f := fun p : Space => p 0 ^ 2 + p 1 ^ 2) (by fun_prop) continuous_const).inter
    (isClosed_le (f := fun p : Space => |p 2|) (by fun_prop) continuous_const)

/-- A map isotopic to the identity with compact support keeps the standard orientation. -/
theorem preserves_of_isIsotopicToIdIn (hh : IsIsotopicToIdIn (𝓡 3) U h) :
    Manifold.Orientation.Preserves o₃ o₃ h :=
  ((o₃).preserves_toOther_iff o₃ h).1
    (hh.isCompactlyIsotopicToId.isOrientationPreserving (o := (o₃).toOther))

/-- The full twist keeps the standard orientation off its wall. -/
theorem preservesAt_fullTwist (k : ℤ) {x : Space} (hx : x ∉ twistWall) :
    Manifold.Orientation.PreservesAt o₃ o₃ (fullTwist k) x := by
  rw [Manifold.Orientation.preservesAt_iff_other]
  have ho : ∀ y, (o₃).toFun y = Canon.euclideanOrientation 3 := fun y =>
    congrArg (fun O : Canon.ManifoldOrientation (𝓡 3) Space => O.orient y)
      (Manifold.Orientation.toOther_euclidean 3)
  rw [ho, ho]
  have hd : Canon.differential (𝓡 3) (𝓡 3) (fullTwist k) x = fderiv ℝ (fullTwist k) x :=
    mfderiv_eq_fderiv
  rw [hd]
  refine (Canon.preservesOrientation_self_iff_det_pos _ _).2 ?_
  show 0 < (fderiv ℝ (fullTwist k) x).det
  rw [Canon.det_fderiv_fullTwist k hx]
  exact one_pos

/-- A map isotopic to the identity carries every ribbon graph to an image. -/
theorem exists_isImage (hh : IsIsotopicToIdIn (𝓡 3) U h) (T : InManifold C o₃) :
    ∃ T' : InManifold C o₃, InManifold.IsImage h T T' ∧ T'.support = h '' T.support := by
  obtain ⟨Φ, -, -, -, hΦ, -⟩ := id hh
  subst hΦ
  exact ⟨T.mapDiffeomorph (Φ 1) (preserves_of_isIsotopicToIdIn hh), ⟨rfl, rfl⟩,
    T.mapDiffeomorph_support _ _⟩

/-- An image under a map isotopic to the identity is isotopic to the graph. -/
theorem isotopic_of_isImage (hh : IsIsotopicToIdIn (𝓡 3) U h) (hT : InManifold.IsImage h T T') :
    RibbonSkein.EmbeddedRibbonGraph.Isotopic T T' := by
  obtain ⟨Φ, hs, -, h0, h1, -⟩ := hh
  refine .rel _ _ (Or.inl ⟨fun t x => Φ t x, hs, h0, fun t => ⟨Φ t, rfl⟩, ?_⟩)
  show InManifold.IsImage (fun x => Φ 1 x) T T'
  rw [h1]
  exact hT

/-- The twist carries every ribbon graph off the wall to an image. -/
theorem exists_isImage_fullTwist (k : ℤ) (hT : Disjoint T.support twistWall) :
    ∃ T' : InManifold C o₃, InManifold.IsImage (fullTwist k) T T' ∧
      T'.support = fullTwist k '' T.support := by
  have hreg : LatticeConjectures.Skein.IsRegionEmbedding o₃ o₃ (fullTwist k) twistWallᶜ :=
    ⟨isClosed_twistWall.isOpen_compl,
      fun x hx => (Canon.contDiffAt_fullTwist k hx).contMDiffAt.contMDiffWithinAt,
      (Canon.fullTwist_injective k).injOn, fun x hx => preservesAt_fullTwist k hx⟩
  have hsub : T.support ⊆ twistWallᶜ := fun x hx => disjoint_left.1 hT hx
  exact ⟨_, hreg.isImage_pushGraph hsub, hreg.support_pushGraph hsub⟩

/-- The point of an element of the strands is a point of the graph. -/
theorem fst_mem_support {z : Σ x : Space, TangentSpace (𝓡 3) x × TangentSpace (𝓡 3) x × C}
    (hz : z ∈ T.strands) : z.1 ∈ T.support := by
  rw [InManifold.support_eq_figure]
  exact Or.inl ⟨z, hz, rfl⟩

/-- The points of a coupon are points of the graph. -/
theorem coupon_mem_support {w : (unitSquare → Space) × Arrow C} (hw : w ∈ T.coupons)
    (q : unitSquare) : w.1 q ∈ T.support := by
  rw [InManifold.support_eq_figure]
  exact Or.inr (mem_biUnion hw ⟨q, rfl⟩)

/-- Maps that agree near the graph have the same images of it. -/
theorem isImage_congr (hT : InManifold.IsImage f T T')
    (hfg : ∀ x ∈ T.support, f =ᶠ[𝓝 x] g) : InManifold.IsImage g T T' := by
  refine ⟨hT.1.trans (image_congr fun z hz => ?_), hT.2.trans (image_congr fun w hw => ?_)⟩
  · have h := hfg z.1 (fst_mem_support hz)
    refine sigma_tangent_ext h.self_of_nhds ?_
    rw [h.mfderiv_eq]
    rfl
  · exact Prod.ext (funext fun q => (hfg _ (coupon_mem_support hw q)).self_of_nhds) rfl

/-- The image of an image is the image under the composite. -/
theorem isImage_comp (hT : InManifold.IsImage f T T') (hT' : InManifold.IsImage g T' T'')
    (hf : ∀ x ∈ T.support, MDifferentiableAt (𝓡 3) (𝓡 3) f x)
    (hg : ∀ x ∈ T.support, MDifferentiableAt (𝓡 3) (𝓡 3) g (f x)) :
    InManifold.IsImage (g ∘ f) T T'' := by
  refine ⟨?_, ?_⟩
  · rw [hT'.1, hT.1, image_image]
    refine image_congr fun z hz => ?_
    have hd := mfderiv_comp z.1 (hg _ (fst_mem_support hz)) (hf _ (fst_mem_support hz))
    refine sigma_tangent_ext rfl ?_
    rw [hd]
    rfl
  · rw [hT'.2, hT.2, image_image]
    rfl

/-- An image under a composite is the image of the image under the first map. -/
theorem isImage_of_comp (hT : InManifold.IsImage f T T')
    (hT'' : InManifold.IsImage (g ∘ f) T T'')
    (hf : ∀ x ∈ T.support, MDifferentiableAt (𝓡 3) (𝓡 3) f x)
    (hg : ∀ x ∈ T.support, MDifferentiableAt (𝓡 3) (𝓡 3) g (f x)) :
    InManifold.IsImage g T' T'' := by
  refine ⟨?_, ?_⟩
  · rw [hT''.1, hT.1, image_image]
    refine image_congr fun z hz => ?_
    have hd := mfderiv_comp z.1 (hg _ (fst_mem_support hz)) (hf _ (fst_mem_support hz))
    refine sigma_tangent_ext rfl ?_
    rw [hd]
    rfl
  · rw [hT''.2, hT.2, image_image]
    rfl

/-- Images under one map are equal. -/
theorem isImage_unique (hT : InManifold.IsImage f T T') (hT' : InManifold.IsImage f T T'') :
    T' = T'' :=
  InManifold.ext_figure (Prod.ext (hT.1.trans hT'.1.symm) (hT.2.trans hT'.2.symm))

end Export.SpaceImages

end
