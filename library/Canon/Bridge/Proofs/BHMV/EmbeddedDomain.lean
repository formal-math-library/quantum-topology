/-
The domain of space under an embedded copy of standard handlebodies.
-/
import Canon.Other.Proofs.Lemmas.Manifold.LocalDiffeomorph
import Canon.Other.Proofs.Lemmas.TQFT.BHMV.StandardPairFinite
import Canon.Other.Proofs.Lemmas.TQFT.BHMV.TraceClosure.Values

/-!
# Standard handlebodies under an embedding in space

A smooth orientation-preserving embedding `f` of standard handlebodies in space carries the
domain below height one half of a collar to a compact domain of space with collared boundary,
possibly knotted.  As bordisms from the surface to the empty surface the two domains are
diffeomorphic relative to their collars.

## Main definitions

* `Canon.EmbeddedDomain.image`: the image domain, moved so that the image of `p₀` is the origin;
* `Canon.EmbeddedDomain.compare`: the map of the standard domain onto the image domain.

## Main results

* `Canon.EmbeddedDomain.exists_diffeomorph_compare`: the comparison is an orientation-preserving
  diffeomorphism carrying collar to collar.
-/

noncomputable section

open Set Function Topology
open scoped Manifold ContDiff

namespace Canon.EmbeddedDomain

open StandardPair

variable {genera : List ℕ} {S : ExtendedSurface}
  {c : S.surface.reverse.carrier × openUnitInterval → standardHandlebodyUnion genera}
  (hc : IsBoundaryCollar (Skein.thickeningOrientation S.surface.reverse.orientation)
    (standardHandlebodyOrientation genera) c)
  (p₀ : standardHandlebodyUnion genera)
  (f : standardHandlebodyUnion genera → EuclideanSpace ℝ (Fin 3))

/-- The embedded collar read on the whole line in space, moved so that the image of `p₀` is the
origin. -/
def imageCollar (c : S.surface.reverse.carrier × openUnitInterval → standardHandlebodyUnion genera)
    (q : S.surface.carrier × ℝ) : EuclideanSpace ℝ (Fin 3) :=
  f (c (q.1, height q.2)) - f p₀

variable {f}

include hc in
/-- The moved embedded collar is smooth. -/
theorem contMDiff_imageCollar (hf : ContMDiff (𝓡 3) (𝓡 3) ∞ f) :
    ContMDiff ((𝓡 2).prod 𝓘(ℝ)) (𝓡 3) ∞ (imageCollar p₀ f c) :=
  ((contDiff_id.sub contDiff_const).contMDiff).comp (hf.comp (hc.contMDiff.comp
    (contMDiff_fst.prodMk (contMDiff_height.comp contMDiff_snd))))

/-- A translation of space preserves orientation. -/
theorem preservesOrientationAt_sub_const (v₀ v : EuclideanSpace ℝ (Fin 3)) :
    PreservesOrientationAt (standardOrientation 3) (standardOrientation 3)
      (fun p : EuclideanSpace ℝ (Fin 3) => p - v₀) v := by
  show PreservesOrientation (differential (𝓡 3) (𝓡 3) _ v).toLinearMap _ _
  rw [differential, mfderiv_eq_fderiv, show fderiv ℝ (fun p : EuclideanSpace ℝ (Fin 3) =>
      p - v₀) v = ContinuousLinearMap.id ℝ _ from ((hasFDerivAt_id v).sub_const _).fderiv]
  exact preservesOrientation_id _

include hc in
/-- The moved embedded collar preserves orientation for the surface itself. -/
theorem isOrientationPreserving_imageCollar (hf : ContMDiff (𝓡 3) (𝓡 3) ∞ f)
    (ho : IsOrientationPreserving (standardHandlebodyOrientation genera)
      (standardOrientation 3) f) :
    IsOrientationPreserving (S.surface.orientation.prod ManifoldOrientation.real)
      (standardOrientation 3)
      (imageCollar p₀ f c) := fun q => by
  have hh : PreservesOrientationAt (S.surface.reverse.orientation.prod ManifoldOrientation.real)
      (-Skein.thickeningOrientation S.surface.reverse.orientation) (Prod.map id height) q := by
    rw [Skein.thickeningOrientation, ManifoldOrientation.neg_prod_right]
    exact (isOrientationPreserving_id S.surface.reverse.orientation).prodMap
      isOrientationReversing_height
      mdifferentiable_id (contMDiff_height.mdifferentiable (by simp)) q
  have hv : PreservesOrientationAt (-Skein.thickeningOrientation S.surface.reverse.orientation)
      (-standardOrientation 3) (f ∘ c) (Prod.map id height q) :=
    PreservesOrientationAt.comp
      (preservesOrientationAt_neg_neg_iff.2 (ho _))
      (preservesOrientationAt_neg_neg_iff.2 (hc.isOrientationPreserving _))
      (hf.mdifferentiableAt (by simp)) (hc.contMDiff.mdifferentiableAt (by simp))
  have h := (preservesOrientationAt_neg_neg_iff.2 (preservesOrientationAt_sub_const (f p₀) _)).comp
    (hv.comp hh ((hf.comp hc.contMDiff).mdifferentiableAt (by simp))
      (mdifferentiableAt_id.prodMap (contMDiff_height.mdifferentiableAt (by simp))))
    ((contDiff_id.sub contDiff_const).contMDiff.mdifferentiableAt (n := ∞) (by simp))
    (((hf.comp hc.contMDiff).comp
      (contMDiff_fst.prodMk (contMDiff_height.comp contMDiff_snd))).mdifferentiableAt (by simp))
  rw [show S.surface.reverse.orientation.prod ManifoldOrientation.real =
      -(S.surface.orientation.prod ManifoldOrientation.real) from
        ManifoldOrientation.ext (funext fun _ => prodOrientation_neg_left _ _)] at h
  exact preservesOrientationAt_neg_neg_iff.1 h

variable (hf : ContMDiff (𝓡 3) (𝓡 3) ∞ f) (hfi : Injective f)
  (ho : IsOrientationPreserving (standardHandlebodyOrientation genera) (standardOrientation 3) f)

/-- The image of the handlebodies below height one half, moved so that the image of `p₀` is the
origin. -/
def image : Manifold.CollaredDomain 2 S.surface.carrier where
  carrier := (fun p => f p - f p₀) '' (c '' (univ ×ˢ Ioi (height 0)))ᶜ
  collarMap := imageCollar p₀ f c
  isCompact_carrier := (hc.isCompact_compl _).image (hf.continuous.sub continuous_const)
  injective_collarMap q q' h := by
    have h' := Prod.mk.inj (hc.injective (hfi (sub_left_injective h)))
    exact Prod.ext h'.1 (height_injective h'.2)
  isLocalDiffeomorph_collarMap :=
    isLocalDiffeomorph_of_bijective_mfderiv (contMDiff_imageCollar hc p₀ hf) fun q =>
      (isOrientationPreserving_imageCollar hc p₀ hf ho q).bijective
  mem_carrier_iff q := by
    have h := ((reverseDomain (p₀ := p₀) hc).mem_carrier_iff q)
    refine Iff.trans ⟨?_, ?_⟩ h
    · rintro ⟨p, hp, e⟩
      exact ⟨p, hp, congrArg (fun z : standardHandlebodyUnion genera =>
        (z : EuclideanSpace ℝ (Fin 3)) - p₀) (hfi (sub_left_injective e))⟩
    · rintro ⟨p, hp, e⟩
      exact ⟨p, hp, congrArg (fun z => f z - f p₀) (Subtype.ext (sub_left_injective e))⟩
  isOpen_diff := by
    have hinj : Injective fun p => f p - f p₀ := sub_left_injective.comp hfi
    have hopen : IsOpenMap fun p => f p - f p₀ :=
      (Homeomorph.subRight (f p₀)).isOpenMap.comp
        (isLocalDiffeomorph_of_bijective_mfderiv hf
          fun p => (ho p).bijective).isLocalHomeomorph.isOpenMap
    have e : imageCollar p₀ f c '' {q | q.2 = 0} =
        (fun p => f p - f p₀) '' (c '' (univ ×ˢ {height 0})) := by
      rw [image_image]
      ext v
      refine ⟨?_, ?_⟩
      · rintro ⟨⟨x, s⟩, hs, rfl⟩
        obtain rfl : s = 0 := hs
        exact ⟨(x, height 0), ⟨mem_univ _, rfl⟩, rfl⟩
      · rintro ⟨⟨x, u⟩, ⟨-, hu⟩, rfl⟩
        obtain rfl : u = height 0 := hu
        exact ⟨(x, 0), rfl, rfl⟩
    rw [e, ← image_sdiff hinj, Set.sdiff_eq, ← compl_union, ← image_union, ← prod_union,
      union_singleton, insert_eq, union_comm, Ioi_union_left]
    exact hopen _ (hc.isClosed_image_Ici _).isOpen_compl

/-- The origin is in the image domain. -/
theorem zero_mem_image_carrier (hp₀ : p₀ ∉ range c) :
    (0 : EuclideanSpace ℝ (Fin 3)) ∈ (image hc p₀ hf hfi ho).carrier :=
  ⟨p₀, fun h => hp₀ (image_subset_range _ _ h), sub_self _⟩

/-- The origin is off the collar of the image domain. -/
theorem zero_notMem_range_image (hp₀ : p₀ ∉ range c) :
    (0 : EuclideanSpace ℝ (Fin 3)) ∉ range (image hc p₀ hf hfi ho).collarMap := fun ⟨_, hq⟩ =>
  hp₀ ⟨_, hfi (sub_eq_zero.1 hq)⟩

/-- The point of the image domain over a point of the standard domain. -/
def compare (z : (reverseDomain (p₀ := p₀) hc).Space) : (image hc p₀ hf hfi ho).Space :=
  ⟨f (nearMap hc z) - f p₀, by
    obtain ⟨q, hq, hqz⟩ := (reverseDomain (p₀ := p₀) hc).val_mem z
    refine ⟨q, hq, congrArg (fun u => f u - f p₀) (Subtype.ext ?_)⟩
    show (q : EuclideanSpace ℝ (Fin 3)) = _ + _
    rw [← hqz, sub_add_cancel]⟩

/-- The comparison carries the collar to the collar. -/
theorem compare_collar (q : S.surface.carrier × EuclideanHalfSpace 1) :
    compare hc p₀ hf hfi ho ((reverseDomain (p₀ := p₀) hc).collar q) =
      (image hc p₀ hf hfi ho).collar q := by
  refine (image hc p₀ hf hfi ho).val_injective ?_
  show f (nearMap hc _) - f p₀ = f (c _) - f p₀
  refine congrArg (fun u => f u - f p₀) (Subtype.ext ?_)
  exact sub_add_cancel _ _

/-- The comparison is bijective. -/
theorem bijective_compare : Bijective (compare hc p₀ hf hfi ho) := by
  refine ⟨fun z z' h => injective_nearMap hc (hfi (sub_left_injective
    (congrArg (image hc p₀ hf hfi ho).val h))), fun w => ?_⟩
  obtain ⟨q, hq, hqw⟩ := (image hc p₀ hf hfi ho).val_mem w
  refine ⟨⟨(q : EuclideanSpace ℝ (Fin 3)) - p₀, q, hq, rfl⟩,
    (image hc p₀ hf hfi ho).val_injective ?_⟩
  show f (nearMap hc _) - f p₀ = _
  rw [← hqw]
  exact congrArg (fun u => f u - f p₀) (Subtype.ext (sub_add_cancel _ _))

/-- The comparison, read in space, is smooth. -/
theorem contMDiff_val_compare :
    ContMDiff (collarModel 2) (𝓡 3) ∞
      ((image hc p₀ hf hfi ho).val ∘ compare hc p₀ hf hfi ho) :=
  ((contDiff_id.sub contDiff_const).contMDiff).comp (hf.comp (contMDiff_nearMap hc))

/-- The comparison is smooth. -/
theorem contMDiff_compare : ContMDiff (collarModel 2) (collarModel 2) ∞
    (compare hc p₀ hf hfi ho) := fun z =>
  (image hc p₀ hf hfi ho).contMDiffWithinAt_of_val
    ((contMDiff_val_compare hc p₀ hf hfi ho z).contMDiffWithinAt)

/-- The comparison preserves orientation. -/
theorem isOrientationPreserving_compare :
    IsOrientationPreserving (reverseDomain (p₀ := p₀) hc).orientation
      (image hc p₀ hf hfi ho).orientation (compare hc p₀ hf hfi ho) := fun z =>
  PreservesOrientationAt.of_comp_left (g := (image hc p₀ hf hfi ho).val)
    ((image hc p₀ hf hfi ho).isOrientationPreserving_val _)
    (PreservesOrientationAt.comp (g := fun p : EuclideanSpace ℝ (Fin 3) => p - f p₀)
      (f := f ∘ nearMap hc) (preservesOrientationAt_sub_const _ _)
      (PreservesOrientationAt.comp (g := f) (f := nearMap hc) (ho _)
        (isOrientationPreserving_nearMap hc z) (hf.mdifferentiableAt (by simp))
        ((contMDiff_nearMap hc).mdifferentiableAt (by simp)))
      ((contDiff_id.sub contDiff_const).contMDiff.mdifferentiableAt (n := ∞) (by simp))
      ((hf.comp (contMDiff_nearMap hc)).mdifferentiableAt (by simp)))
    (((image hc p₀ hf hfi ho).contMDiff_val _).mdifferentiableAt (by simp))
    ((contMDiff_compare hc p₀ hf hfi ho).mdifferentiableAt (by simp))

/-- The comparison is a local diffeomorphism. -/
theorem isLocalDiffeomorph_compare :
    IsLocalDiffeomorph (collarModel 2) (collarModel 2) ∞ (compare hc p₀ hf hfi ho) := by
  set D := reverseDomain (p₀ := p₀) hc with hD
  set D' := image hc p₀ hf hfi ho with hD'
  intro z
  by_cases hz : z ∈ D.collar '' {p | p.2 = 0}
  · obtain ⟨q, -, rfl⟩ := hz
    refine (D.isLocalDiffeomorph_collar q).of_comp_right ?_
    exact (D'.isLocalDiffeomorph_collar q).congr_of_eventuallyEq
      (.of_forall (compare_collar hc p₀ hf hfi ho))
  · have hz' : compare hc p₀ hf hfi ho z ∉ D'.collar '' {p | p.2 = 0} := by
      rintro ⟨q, hq, e⟩
      rw [← compare_collar hc p₀ hf hfi ho q] at e
      exact hz ⟨q, hq, (bijective_compare hc p₀ hf hfi ho).1 e⟩
    refine (D'.isLocalDiffeomorphAt_val hz').of_comp
      (contMDiff_compare hc p₀ hf hfi ho).continuous.continuousAt ?_
    have hn : IsLocalDiffeomorphAt (collarModel 2) (𝓡 3) ∞ (nearMap (p₀ := p₀) hc) z := by
      refine ((standardHandlebodyUnion genera).isLocalDiffeomorph_val _).of_comp
        (contMDiff_nearMap hc).continuous.continuousAt ?_
      exact (D.isLocalDiffeomorphAt_val hz).comp _ _ (isLocalDiffeomorph_add_const _ _)
    exact ((hn.comp _ _ (isLocalDiffeomorph_of_bijective_mfderiv hf
      (fun p => (ho p).bijective) _)).comp _ _ (isLocalDiffeomorph_add_const (-f p₀) _)
      ).congr_of_eventuallyEq (.of_forall fun w => (sub_eq_add_neg _ _ : f _ - f p₀ = _))

/-- The comparison is an orientation-preserving diffeomorphism of the two bordisms, carrying the
collar to the collar. -/
theorem exists_diffeomorph_compare :
    ∃ φ : (reverseDomain (p₀ := p₀) hc).Space ≃ₘ^∞⟮collarModel 2, collarModel 2⟯
        (image hc p₀ hf hfi ho).Space,
      ⇑φ = compare hc p₀ hf hfi ho ∧
      IsOrientationPreserving (reverseDomain (p₀ := p₀) hc).orientation
        (image hc p₀ hf hfi ho).orientation φ :=
  ⟨(isLocalDiffeomorph_compare hc p₀ hf hfi ho).diffeomorphOfBijective
    (bijective_compare hc p₀ hf hfi ho), rfl, isOrientationPreserving_compare hc p₀ hf hfi ho⟩

end Canon.EmbeddedDomain

end
