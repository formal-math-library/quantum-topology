/-
The product of a circle with a closed surface, cut along a fibre.
-/
import Canon.Bordism.Bend
import Canon.Lemmas.Bordism.CylinderTorus
import Canon.Manifold.CutAlong
import Canon.Manifold.Orientation.ModelChange

/-!
# The circle times a surface cut along a surface

For a closed oriented surface `M` the product `S¹ × M`, charted over the half-space, is a closed
three-manifold, and the cylinder `[0, 1] × M`, with both ends read as outgoing, is this manifold
cut along `{1} × M`: the gluing map is `(t, x) ↦ (exp (2 π i t), x)`, it preserves orientation, and
the two copies of `M` are the two ends.

## Main results

* `BordismB.CircleProduct.preserves_glue`
* `BordismB.CircleProduct.isCutAlong_glue`
-/

open scoped Manifold ContDiff
open Set Function Module

noncomputable section

namespace BordismB.CircleProduct

variable (M : ClosedOrientedManifold 2)

/-- The product `S¹ × M`, charted over the half-space. -/
abbrev Carrier : Type :=
  Manifold.ProdOverHalfSpace 2 (Manifold.OverHalfSpace 1 Circle × M.carrier)

/-- The identity map onto `S¹ × M` charted over the half-space, as a diffeomorphism. -/
def diffeo : (Circle × M.carrier) ≃ₘ^∞⟮(𝓡 1).prod (𝓡 2), 𝓡∂ 3⟯ Carrier M :=
  ((Manifold.OverHalfSpace.diffeomorph 1 Circle ∞).prodCongr
    (Diffeomorph.refl (𝓡 2) M.carrier ∞)).trans
    (Manifold.ProdOverHalfSpace.diffeomorph 2 (Manifold.OverHalfSpace 1 Circle × M.carrier) ∞)

/-- The product of the counterclockwise orientation and the orientation of `M`. -/
def orientation : Manifold.Orientation (𝓡∂ 3) (Carrier M) :=
  Manifold.ProdOverHalfSpace.orientation 2
    ((Manifold.OverHalfSpace.orientation 1 Surface.circleOrientation).prod M.orientation)

/-- The identity map preserves the product orientations. -/
theorem preserves_diffeo :
    (Surface.circleOrientation.prod M.orientation).Preserves (orientation M) (diffeo M) := by
  have h1 : Surface.circleOrientation.Preserves
      (Manifold.OverHalfSpace.orientation 1 Surface.circleOrientation)
      (Manifold.OverHalfSpace.diffeomorph 1 Circle ∞) :=
    Manifold.ModelChange.preserves_equiv _ _ _
  have h2 : (Surface.circleOrientation.prod M.orientation).Preserves
      ((Manifold.OverHalfSpace.orientation 1 Surface.circleOrientation).prod M.orientation)
      ((Manifold.OverHalfSpace.diffeomorph 1 Circle ∞).prodCongr
        (Diffeomorph.refl (𝓡 2) M.carrier ∞)) :=
    h1.prodMap (fun _ => M.orientation.preservesAt_id _)
      ((Manifold.OverHalfSpace.diffeomorph 1 Circle ∞).mdifferentiable (by simp))
      mdifferentiable_id
  have h3 : ((Manifold.OverHalfSpace.orientation 1 Surface.circleOrientation).prod
      M.orientation).Preserves (orientation M)
      (Manifold.ProdOverHalfSpace.diffeomorph 2
        (Manifold.OverHalfSpace 1 Circle × M.carrier) ∞) :=
    Manifold.ModelChange.preserves_equiv _ _ _
  exact Manifold.Orientation.Preserves.diffeomorph_trans h2 h3

/-- The product has no boundary. -/
theorem boundary_eq_empty : (𝓡∂ 3).boundary (Carrier M) = ∅ := by
  rw [← (diffeo M).isLocalDiffeomorph.image_boundary (by simp) (diffeo M).surjective,
    ModelWithCorners.Boundaryless.boundary_eq_empty, image_empty]

/-- The cylinder over `M` with both ends read as outgoing. -/
abbrev cylinderBend : BordismB (ClosedOrientedManifold.empty 2) (M.sum M.reverse) :=
  (cylinder M).bendIn

/-- The gluing map `(t, x) ↦ (exp (2 π i t), x)`. -/
def glue (q : (cylinder M).carrier) : Carrier M :=
  diffeo M (Prod.map CylinderTorus.wind (id : M.carrier → M.carrier) (cylinderDiffeomorph M q))

/-- The surface along which the product is cut. -/
def embedding (x : M.carrier) : Carrier M := diffeo M (1, x)

/-- The gluing map is smooth. -/
theorem contMDiff_glue : ContMDiff (𝓡∂ 3) (𝓡∂ 3) ∞ (glue M) :=
  (diffeo M).contMDiff.comp
    ((CylinderTorus.contMDiff_wind.prodMap contMDiff_id).comp (cylinderDiffeomorph M).contMDiff)

/-- The embedding is smooth. -/
theorem contMDiff_embedding : ContMDiff (𝓡 2) (𝓡∂ 3) ∞ (embedding M) :=
  (diffeo M).contMDiff.comp (contMDiff_const.prodMk contMDiff_id)

/-- The gluing map has bijective differentials. -/
theorem bijective_mfderiv_glue (q : (cylinder M).carrier) :
    Bijective (mfderiv (𝓡∂ 3) (𝓡∂ 3) (glue M) q) := by
  have hf : MDifferentiableAt ((𝓡∂ 1).prod (𝓡 2)) ((𝓡 1).prod (𝓡 2))
      (Prod.map CylinderTorus.wind (id : M.carrier → M.carrier)) (cylinderDiffeomorph M q) :=
    ((CylinderTorus.contMDiff_wind.prodMap contMDiff_id) _).mdifferentiableAt (by simp)
  have hp : Bijective (mfderiv ((𝓡∂ 1).prod (𝓡 2)) ((𝓡 1).prod (𝓡 2))
      (Prod.map CylinderTorus.wind (id : M.carrier → M.carrier)) (cylinderDiffeomorph M q)) := by
    rw [mfderiv_prodMap ((CylinderTorus.contMDiff_wind _).mdifferentiableAt (by simp))
      mdifferentiableAt_id, mfderiv_id]
    exact (CylinderTorus.bijective_mfderiv_wind _).prodMap bijective_id
  rw [show glue M = diffeo M ∘ (Prod.map CylinderTorus.wind (id : M.carrier → M.carrier) ∘
      cylinderDiffeomorph M) from rfl,
    mfderiv_comp q ((diffeo M).mdifferentiable (by simp) _)
      (hf.comp q ((cylinderDiffeomorph M).mdifferentiable (by simp) q)),
    mfderiv_comp q hf ((cylinderDiffeomorph M).mdifferentiable (by simp) q)]
  exact (((diffeo M).mfderivToContinuousLinearEquiv (by simp) _).bijective).comp
    (hp.comp ((cylinderDiffeomorph M).mfderivToContinuousLinearEquiv (by simp) q).bijective)

/-- The gluing map preserves orientation. -/
theorem preserves_glue : (cylinderBend M).orientation.Preserves (orientation M) (glue M) := by
  have h : ((Manifold.Orientation.icc 0 1).prod M.orientation).Preserves
      (Surface.circleOrientation.prod M.orientation)
      (Prod.map CylinderTorus.wind (id : M.carrier → M.carrier)) :=
    CylinderTorus.preserves_wind.prodMap (fun _ => M.orientation.preservesAt_id _)
      (CylinderTorus.contMDiff_wind.mdifferentiable (by simp)) mdifferentiable_id
  have h' : ((Manifold.Orientation.icc 0 1).prod M.orientation).Preserves (orientation M)
      (diffeo M ∘ Prod.map CylinderTorus.wind (id : M.carrier → M.carrier)) := fun p =>
    Manifold.Orientation.PreservesAt.comp (preserves_diffeo M _) (h p)
      ((diffeo M).mdifferentiable (by simp) _)
      (((CylinderTorus.contMDiff_wind.prodMap contMDiff_id) p).mdifferentiableAt (by simp))
  exact (Manifold.ModelChange.preserves_comp_equiv_symm_iff _ _
    (((diffeo M).contMDiff.comp
      (CylinderTorus.contMDiff_wind.prodMap contMDiff_id)).mdifferentiable (by simp))).2 h'

/-- The two copies of the surface. -/
theorem cylinder_ends (x : M.carrier) :
    cylinderDiffeomorph M ((cylinderBend M).outEnd (Sum.inl x)) = (1, x) ∧
      cylinderDiffeomorph M ((cylinderBend M).outEnd (Sum.inr x)) = (0, x) := by
  constructor
  · change cylinderOutCollar M.carrier (Manifold.halfLineMk 0, x) = _
    refine Prod.ext (Subtype.ext ?_) rfl
    simp [cylinderOutCollar, collarProfile, Manifold.halfLineMk, Manifold.halfLineCoord]
  · change cylinderInCollar M.carrier (Manifold.halfLineMk 0, x) = _
    refine Prod.ext (Subtype.ext ?_) rfl
    simp [cylinderInCollar, collarProfile, Manifold.halfLineMk, Manifold.halfLineCoord]

/-- The gluing map sends both ends to the surface. -/
theorem glue_outEnd (x : M.carrier) :
    glue M ((cylinderBend M).outEnd (Sum.inl x)) = embedding M x ∧
      glue M ((cylinderBend M).outEnd (Sum.inr x)) = embedding M x := by
  refine ⟨?_, ?_⟩
  · exact (congrArg (fun p => diffeo M (Prod.map CylinderTorus.wind id p))
      (cylinder_ends M x).1).trans (by simp [CylinderTorus.wind, embedding])
  · exact (congrArg (fun p => diffeo M (Prod.map CylinderTorus.wind id p))
      (cylinder_ends M x).2).trans (by simp [CylinderTorus.wind, embedding])

/-- The cylinder is `S¹ × M` cut along `{1} × M`, with the two ends as copies. -/
theorem isCutAlong_glue :
    Manifold.IsCutAlong (𝓡∂ 3) (𝓡∂ 3) (𝓡 2) (embedding M) (glue M)
      ((cylinderBend M).outEnd ∘ Sum.inl) ((cylinderBend M).outEnd ∘ Sum.inr) := by
  have hS : ContMDiff (𝓡 2) (𝓡∂ 3) ∞ (cylinderBend M).outEnd := (cylinderBend M).contMDiff_outEnd
  have hc1 : ContMDiff (𝓡 2) (𝓡∂ 3) ∞ ((cylinderBend M).outEnd ∘ Sum.inl) := hS.comp ContMDiff.inl
  have hc2 : ContMDiff (𝓡 2) (𝓡∂ 3) ∞ ((cylinderBend M).outEnd ∘ Sum.inr) := hS.comp ContMDiff.inr
  have hemb := contMDiff_embedding M
  have hei : ∀ x, Injective (mfderiv (𝓡 2) (𝓡∂ 3) (embedding M) x) := fun x => by
    have hm : MDifferentiableAt (𝓡 2) ((𝓡 1).prod (𝓡 2))
        (fun y : M.carrier => ((1 : Circle), y)) x :=
      mdifferentiableAt_const.prodMk mdifferentiableAt_id
    rw [show embedding M = diffeo M ∘ fun y : M.carrier => ((1 : Circle), y) from rfl,
      mfderiv_comp x ((diffeo M).mdifferentiable (by simp) _) hm, mfderiv_prod_right]
    exact ((diffeo M).mfderivToContinuousLinearEquiv (by simp) _).injective.comp
      fun u v h => congrArg Prod.snd h
  have hinj : ∀ (p : M.carrier → (cylinderBend M).carrier), ContMDiff (𝓡 2) (𝓡∂ 3) ∞ p →
      glue M ∘ p = embedding M → ∀ x, Injective (mfderiv (𝓡 2) (𝓡∂ 3) p x) := by
    intro p hp he x
    have h := mfderiv_comp x ((contMDiff_glue M _).mdifferentiableAt (by simp))
      ((hp x).mdifferentiableAt (by simp))
    rw [he] at h
    have hi := hei x
    rw [h] at hi
    exact Injective.of_comp hi
  refine ⟨by simp, ⟨hemb, ?_, hei, fun _ _ => ?_⟩,
    ⟨hc1, ?_, hinj _ hc1 (funext fun x => (glue_outEnd M x).1)⟩,
    ⟨hc2, ?_, hinj _ hc2 (funext fun x => (glue_outEnd M x).2)⟩, ?_,
    ⟨contMDiff_glue M, (contMDiff_glue M).continuous.isProperMap, ?_, bijective_mfderiv_glue M⟩,
    ⟨funext fun x => (glue_outEnd M x).1, funext fun x => (glue_outEnd M x).2, ?_, ?_⟩, ?_⟩
  · exact (hemb.continuous.isClosedEmbedding fun a b h =>
      congrArg Prod.snd ((diffeo M).injective h)).isEmbedding
  · refine ((𝓡∂ 3).isInteriorPoint_or_isBoundaryPoint _).resolve_right fun h => ?_
    have h' : _ ∈ (𝓡∂ 3).boundary (Carrier M) := h
    rwa [boundary_eq_empty] at h'
  · exact (hc1.continuous.isClosedEmbedding fun a b h => congrArg Prod.snd
      (((cylinder_ends M a).1.symm.trans (congrArg (cylinderDiffeomorph M) h)).trans
        (cylinder_ends M b).1)).isEmbedding
  · exact (hc2.continuous.isClosedEmbedding fun a b h => congrArg Prod.snd
      (((cylinder_ends M a).2.symm.trans (congrArg (cylinderDiffeomorph M) h)).trans
        (cylinder_ends M b).2)).isEmbedding
  · rw [Set.disjoint_left]
    rintro _ ⟨a, rfl⟩ ⟨b, hb⟩
    have h := congrArg Prod.fst (((cylinder_ends M b).2.symm.trans
      (congrArg (cylinderDiffeomorph M) hb)).trans (cylinder_ends M a).1)
    simp at h
  · intro w
    obtain ⟨⟨z, x⟩, rfl⟩ := (diffeo M).surjective w
    obtain ⟨θ, rfl⟩ := Circle.exp_surjective z
    refine ⟨(cylinderDiffeomorph M).symm (⟨Int.fract (θ / (2 * Real.pi)),
      Int.fract_nonneg _, (Int.fract_lt_one _).le⟩, x), congrArg (diffeo M) ?_⟩
    simp only [Diffeomorph.apply_symm_apply, Prod.map, CylinderTorus.wind, id_eq]
    refine Prod.ext (Circle.exp_eq_exp.2 ⟨-⌊θ / (2 * Real.pi)⌋, ?_⟩) rfl
    simp only [Int.fract, Int.cast_neg]
    field_simp
    ring
  · ext q
    constructor
    · rintro ⟨x, hx⟩
      have hx' := (diffeo M).injective hx
      have h1 : CylinderTorus.wind (cylinderDiffeomorph M q).1 = CylinderTorus.wind 0 :=
        (congrArg Prod.fst hx').symm.trans (by simp [CylinderTorus.wind])
      have h2 : (cylinderDiffeomorph M q).2 = x := (congrArg Prod.snd hx').symm
      rcases (CylinderTorus.wind_eq_wind_iff _ _).1 h1 with h | ⟨h, -⟩ | ⟨h, -⟩
      · exact Or.inr ⟨x, (cylinderDiffeomorph M).injective
          ((cylinder_ends M x).2.trans (Prod.ext h.symm h2.symm))⟩
      · exact Or.inr ⟨x, (cylinderDiffeomorph M).injective
          ((cylinder_ends M x).2.trans (Prod.ext h.symm h2.symm))⟩
      · exact Or.inl ⟨x, (cylinderDiffeomorph M).injective
          ((cylinder_ends M x).1.trans (Prod.ext h.symm h2.symm))⟩
    · rintro (⟨x, rfl⟩ | ⟨x, rfl⟩)
      · exact ⟨x, (glue_outEnd M x).1.symm⟩
      · exact ⟨x, (glue_outEnd M x).2.symm⟩
  · intro p hp q hq h
    have h' := (diffeo M).injective h
    refine (cylinderDiffeomorph M).injective (Prod.ext ?_ (congrArg Prod.snd h' :))
    rcases (CylinderTorus.wind_eq_wind_iff _ _).1 (congrArg Prod.fst h') with e | ⟨e, -⟩ | ⟨e, -⟩
    · exact e
    all_goals
      refine absurd ⟨(cylinderDiffeomorph M p).2, congrArg (diffeo M) ?_⟩ hp
      exact Prod.ext ((by simp [CylinderTorus.wind] : (1 : Circle) = CylinderTorus.wind _).trans
        (congrArg CylinderTorus.wind e).symm) rfl
  · rw [boundary_eq_empty, preimage_empty, empty_union]
    refine (cylinderBend M).boundary_eq.trans ?_
    ext q
    constructor
    · rintro (⟨p, -, -⟩ | ⟨⟨s, y | y⟩, hs, rfl⟩)
      · exact isEmptyElim p.2
      · refine Or.inl ⟨y, ?_⟩
        show (cylinderBend M).outEnd (Sum.inl y) = _
        exact congrArg (cylinderBend M).outCollar (Manifold.eq_halfLineMk_zero_prod hs).symm
      · refine Or.inr ⟨y, ?_⟩
        show (cylinderBend M).outEnd (Sum.inr y) = _
        exact congrArg (cylinderBend M).outCollar (Manifold.eq_halfLineMk_zero_prod hs).symm
    · rintro (⟨y, rfl⟩ | ⟨y, rfl⟩)
      · exact Or.inr ⟨(Manifold.halfLineMk 0, Sum.inl y), by simp [Manifold.halfLineMk], rfl⟩
      · exact Or.inr ⟨(Manifold.halfLineMk 0, Sum.inr y), by simp [Manifold.halfLineMk], rfl⟩

end BordismB.CircleProduct
