/-
Isomorphisms of decorated surfaces coloured by a category.
-/
import Canon.Bordism.SumDiffeomorph
import Canon.DGGPR.DecoratedSurface
import Canon.Lemmas.Bordism.CylinderEnds
import Canon.Lemmas.Bordism.SumLagrangian

/-!
# Isomorphisms of decorated surfaces

An isomorphism of decorated surfaces is a diffeomorphism that preserves the orientations, carries
the marked points onto the marked points and the Lagrangian subspace onto the Lagrangian
subspace.  The canonical diffeomorphisms of disjoint unions are of this kind.

## Main definitions

* `DGGPR.MarkedPoint.map`: the image of a marked point.
* `DGGPR.SurfaceIso S T`, with `refl`, `trans`, `symm`, `sumCongr`, `sumAssoc`, `sumComm`,
  `sumEmpty` and `emptySum`.
-/

open scoped Manifold ContDiff
open AlgebraicTopology BordismB Set

noncomputable section

universe u

namespace DGGPR

variable {C : Type u}

namespace MarkedPoint

variable {S S' S'' : ClosedOrientedManifold 2}

/-- The image of a marked point under a diffeomorphism, framed by the image of the framing. -/
def map (f : S.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ S'.carrier) (p : MarkedPoint C S) : MarkedPoint C S' where
  pt := f p.pt
  positive := p.positive
  vec := mfderiv (𝓡 2) (𝓡 2) f p.pt p.vec
  vec_ne_zero := fun h =>
    p.vec_ne_zero ((f.mfderivToContinuousLinearEquiv (by simp) p.pt).map_eq_zero_iff.1 h)
  colour := p.colour

/-- A marked point is determined by position, sign, framing and colour. -/
theorem ext_of {p q : MarkedPoint C S} (hpt : p.pt = q.pt) (hpos : p.positive = q.positive)
    (hvec : (p.vec : EuclideanSpace ℝ (Fin 2)) = q.vec) (hcol : p.colour = q.colour) : p = q := by
  obtain ⟨pt, positive, vec, hvec', colour⟩ := p
  obtain ⟨pt', positive', vec', hvec'', colour'⟩ := q
  simp only at hpt hpos hvec hcol
  subst hpt hpos hcol hvec
  rfl

theorem map_refl (p : MarkedPoint C S) : map (Diffeomorph.refl (𝓡 2) S.carrier ∞) p = p :=
  ext_of rfl rfl (by simp only [map, Diffeomorph.coe_refl, mfderiv_id]; rfl) rfl

theorem map_trans (f : S.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ S'.carrier)
    (g : S'.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ S''.carrier) (p : MarkedPoint C S) :
    map (f.trans g) p = map g (map f p) :=
  ext_of rfl rfl (congrArg (fun L : TangentSpace (𝓡 2) p.pt →L[ℝ]
      TangentSpace (𝓡 2) (g (f p.pt)) => L p.vec)
    (mfderiv_comp p.pt (g.mdifferentiable (by simp) _) (f.mdifferentiable (by simp) _))) rfl

theorem map_inl {T U : ClosedOrientedManifold 2} (f : (S.sum T).carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ U.carrier)
    (p : MarkedPoint C S) {q : MarkedPoint C U} (hpt : f (Sum.inl p.pt) = q.pt)
    (hpos : p.positive = q.positive) (hcol : p.colour = q.colour)
    (hvec : (mfderiv (𝓡 2) (𝓡 2) (fun x => f (Sum.inl x)) p.pt p.vec : EuclideanSpace ℝ (Fin 2)) =
      q.vec) :
    map f p.inl = q :=
  ext_of hpt hpos ((congrArg (fun L : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) =>
    L p.vec) (Manifold.mfderiv_comp_inl (I := 𝓡 2) (I₂ := 𝓡 2) (⇑f) p.pt).symm).trans hvec) hcol

theorem map_inr {T U : ClosedOrientedManifold 2} (f : (T.sum S).carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ U.carrier)
    (p : MarkedPoint C S) {q : MarkedPoint C U} (hpt : f (Sum.inr p.pt) = q.pt)
    (hpos : p.positive = q.positive) (hcol : p.colour = q.colour)
    (hvec : (mfderiv (𝓡 2) (𝓡 2) (fun x => f (Sum.inr x)) p.pt p.vec : EuclideanSpace ℝ (Fin 2)) =
      q.vec) :
    map f p.inr = q :=
  ext_of hpt hpos ((congrArg (fun L : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) =>
    L p.vec) (Manifold.mfderiv_comp_inr (I := 𝓡 2) (I₂ := 𝓡 2) (⇑f) p.pt).symm).trans hvec) hcol

/-- The image of the marked points of a disjoint union. -/
theorem image_sum {T U : ClosedOrientedManifold 2}
    (f : (S.sum T).carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ U.carrier) {s : Set (MarkedPoint C S)}
    {t : Set (MarkedPoint C T)} (a : MarkedPoint C S → MarkedPoint C U)
    (b : MarkedPoint C T → MarkedPoint C U) (hl : ∀ p, map f p.inl = a p)
    (hr : ∀ p, map f p.inr = b p) : map f '' (inl '' s ∪ inr '' t) = a '' s ∪ b '' t := by
  rw [image_union, image_image, image_image, image_congr fun p _ => hl p,
    image_congr fun p _ => hr p]

variable {T U : ClosedOrientedManifold 2}

theorem map_sumAssoc_inl_inl (p : MarkedPoint C S) :
    map (ClosedOrientedManifold.sumAssoc S T U)
        ((p.inl : MarkedPoint C (S.sum T)).inl : MarkedPoint C ((S.sum T).sum U)) =
      (p.inl : MarkedPoint C (S.sum (T.sum U))) := by
  refine map_inl _ _ rfl rfl rfl ?_
  have key : mfderiv (𝓡 2) (𝓡 2) (⇑(ClosedOrientedManifold.sumAssoc S T U) ∘ Sum.inl)
      (Sum.inl p.pt : S.carrier ⊕ T.carrier) =
        ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2)) :=
    (Manifold.mfderiv_comp_inl (I := 𝓡 2) (I₂ := 𝓡 2)
      (⇑(ClosedOrientedManifold.sumAssoc S T U) ∘ Sum.inl) p.pt).symm.trans
      ((Manifold.mfderiv_inl_comp (I := 𝓡 2) (I₂ := 𝓡 2) (M' := T.carrier ⊕ U.carrier)
        (id : S.carrier → S.carrier) p.pt).trans mfderiv_id)
  exact congrArg (fun L : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) => L p.vec) key

theorem map_sumAssoc_inl_inr (p : MarkedPoint C T) :
    map (ClosedOrientedManifold.sumAssoc S T U)
        ((p.inr : MarkedPoint C (S.sum T)).inl : MarkedPoint C ((S.sum T).sum U)) =
      ((p.inl : MarkedPoint C (T.sum U)).inr : MarkedPoint C (S.sum (T.sum U))) := by
  refine map_inl _ _ rfl rfl rfl ?_
  have key : mfderiv (𝓡 2) (𝓡 2) (⇑(ClosedOrientedManifold.sumAssoc S T U) ∘ Sum.inl)
      (Sum.inr p.pt : S.carrier ⊕ T.carrier) =
        ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2)) :=
    (Manifold.mfderiv_comp_inr (I := 𝓡 2) (I₂ := 𝓡 2)
      (⇑(ClosedOrientedManifold.sumAssoc S T U) ∘ Sum.inl) p.pt).symm.trans
      ((Manifold.mfderiv_inr_comp (I := 𝓡 2) (I₂ := 𝓡 2) (M := S.carrier)
        ((Sum.inl : T.carrier → T.carrier ⊕ U.carrier) ∘ id) p.pt).trans
        ((Manifold.mfderiv_inl_comp (I := 𝓡 2) (I₂ := 𝓡 2) (M' := U.carrier)
          (id : T.carrier → T.carrier) p.pt).trans mfderiv_id))
  exact congrArg (fun L : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) => L p.vec) key

end MarkedPoint

/-- An isomorphism of decorated surfaces: a diffeomorphism that preserves the orientations, the
marked points and the Lagrangian subspaces. -/
@[ext]
structure SurfaceIso (S T : DecoratedSurface C) where
  /-- The diffeomorphism. -/
  toDiffeomorph : S.surface.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ T.surface.carrier
  preserves : S.surface.orientation.Preserves T.surface.orientation toDiffeomorph
  image_marks : MarkedPoint.map toDiffeomorph '' S.marks = T.marks
  comap_lagrangian : S.lagrangian.comap
    (singularCohomologyB.map ℝ ℝ 1 ⟨toDiffeomorph, toDiffeomorph.continuous⟩) = T.lagrangian

namespace SurfaceIso

variable {S T U S' T' : DecoratedSurface C}

/-- Isomorphisms with the same values are equal. -/
theorem ext_apply {g h : SurfaceIso S T} (e : ∀ x, g.toDiffeomorph x = h.toDiffeomorph x) :
    g = h :=
  SurfaceIso.ext (Diffeomorph.ext e)

/-- The identity. -/
def refl (S : DecoratedSurface C) : SurfaceIso S S where
  toDiffeomorph := Diffeomorph.refl (𝓡 2) S.surface.carrier ∞
  preserves := Manifold.Orientation.Preserves.id _
  image_marks := by rw [image_congr fun p _ => MarkedPoint.map_refl p, image_id']
  comap_lagrangian := by
    show S.lagrangian.comap (singularCohomologyB.map ℝ ℝ 1 (ContinuousMap.id _)) = _
    rw [singularCohomologyB.map_id, Submodule.comap_id]

/-- The composite. -/
def trans (g : SurfaceIso S T) (h : SurfaceIso T U) : SurfaceIso S U where
  toDiffeomorph := g.toDiffeomorph.trans h.toDiffeomorph
  preserves := h.preserves.comp g.preserves (h.toDiffeomorph.mdifferentiable (by simp))
    (g.toDiffeomorph.mdifferentiable (by simp))
  image_marks := by
    rw [image_congr fun p _ => MarkedPoint.map_trans _ _ p, ← h.image_marks, ← g.image_marks,
      image_image]
  comap_lagrangian := by
    rw [← h.comap_lagrangian, ← g.comap_lagrangian, ← Submodule.comap_comp]
    exact congrArg (Submodule.comap · S.lagrangian)
      (singularCohomologyB.map_comp ℝ ℝ 1 ⟨_, h.toDiffeomorph.continuous⟩
        ⟨_, g.toDiffeomorph.continuous⟩)

/-- The inverse. -/
def symm (g : SurfaceIso S T) : SurfaceIso T S where
  toDiffeomorph := g.toDiffeomorph.symm
  preserves := g.preserves.of_inverse g.toDiffeomorph.apply_symm_apply
    (g.toDiffeomorph.mdifferentiable (by simp)) (g.toDiffeomorph.symm.mdifferentiable (by simp))
  image_marks := by
    rw [← g.image_marks, image_image, image_congr fun p _ => (MarkedPoint.map_trans
      g.toDiffeomorph g.toDiffeomorph.symm p).symm, g.toDiffeomorph.self_trans_symm,
      image_congr fun p _ => MarkedPoint.map_refl p, image_id']
  comap_lagrangian := by
    rw [← g.comap_lagrangian, ← Submodule.comap_comp, ← singularCohomologyB.map_comp]
    have e : (⟨g.toDiffeomorph.symm, g.toDiffeomorph.symm.continuous⟩ :
        C(T.surface.carrier, S.surface.carrier)).comp
          ⟨g.toDiffeomorph, g.toDiffeomorph.continuous⟩ = ContinuousMap.id _ :=
      ContinuousMap.ext g.toDiffeomorph.symm_apply_apply
    rw [e, singularCohomologyB.map_id, Submodule.comap_id]

theorem trans_symm (g : SurfaceIso S T) : g.trans g.symm = refl S :=
  ext_apply g.toDiffeomorph.symm_apply_apply

theorem symm_trans (g : SurfaceIso S T) : g.symm.trans g = refl T :=
  ext_apply g.toDiffeomorph.apply_symm_apply

/-- The disjoint union. -/
def sumCongr (g : SurfaceIso S T) (h : SurfaceIso S' T') : SurfaceIso (S.sum S') (T.sum T') where
  toDiffeomorph := ClosedOrientedManifold.sumCongr g.toDiffeomorph h.toDiffeomorph
  preserves := ClosedOrientedManifold.preserves_sumCongr g.preserves h.preserves
  image_marks := (MarkedPoint.image_sum _ (fun p => (MarkedPoint.map g.toDiffeomorph p).inl)
      (fun p => (MarkedPoint.map h.toDiffeomorph p).inr)
      (fun p => MarkedPoint.map_inl _ p rfl rfl rfl (congrArg (fun L : EuclideanSpace ℝ (Fin 2)
          →L[ℝ]
        EuclideanSpace ℝ (Fin 2) => L p.vec)
        (Manifold.mfderiv_inl_comp (I := 𝓡 2) (I₂ := 𝓡 2) (M' := T'.surface.carrier)
          (⇑g.toDiffeomorph) p.pt)))
      fun p => MarkedPoint.map_inr _ p rfl rfl rfl (congrArg (fun L : EuclideanSpace ℝ (Fin 2) →L[ℝ]
        EuclideanSpace ℝ (Fin 2) => L p.vec)
        (Manifold.mfderiv_inr_comp (I := 𝓡 2) (I₂ := 𝓡 2) (M := T.surface.carrier)
          (⇑h.toDiffeomorph) p.pt))).trans
    (congrArg₂ (· ∪
        ·) ((image_image MarkedPoint.inl _ _).symm.trans (congrArg (MarkedPoint.inl '' ·)
        g.image_marks))
      ((image_image MarkedPoint.inr _ _).symm.trans (congrArg (MarkedPoint.inr '' ·)
          h.image_marks)))
  comap_lagrangian := by
    ext a
    refine (mem_sumLagrangian_iff (M := S.surface) (M' := S'.surface) (L := S.lagrangian)
      (L' := S'.lagrangian)).trans (Iff.trans ?_ (mem_sumLagrangian_iff (M := T.surface)
        (M' := T'.surface) (L := T.lagrangian) (L' := T'.lagrangian)).symm)
    refine and_congr (Iff.trans ?_ (SetLike.ext_iff.1 g.comap_lagrangian _))
      (Iff.trans ?_ (SetLike.ext_iff.1 h.comap_lagrangian _)) <;>
      refine Iff.of_eq (congrArg (· ∈ _) ((map_map_singularCohomology _ _ a).trans ?_))
    · exact (map_map_singularCohomology (⟨_, g.toDiffeomorph.continuous⟩ : C(_, T.surface.carrier))
        (ContinuousMap.sumInl : C(_, (T.sum T').surface.carrier)) a).symm
    · exact (map_map_singularCohomology (⟨_, h.toDiffeomorph.continuous⟩ : C(_, T'.surface.carrier))
        (ContinuousMap.sumInr : C(_, (T.sum T').surface.carrier)) a).symm

variable (S T U)

/-- The associativity of disjoint unions. -/
def sumAssoc : SurfaceIso ((S.sum T).sum U) (S.sum (T.sum U)) where
  toDiffeomorph := ClosedOrientedManifold.sumAssoc S.surface T.surface U.surface
  preserves := ClosedOrientedManifold.preserves_sumAssoc _ _ _
  image_marks := by
    refine (MarkedPoint.image_sum _ (fun q => MarkedPoint.map
      (ClosedOrientedManifold.sumAssoc S.surface T.surface U.surface) q.inl)
      (fun p => p.inr.inr) (fun _ => rfl) fun p => MarkedPoint.map_inr _ p rfl rfl rfl
        (congrArg (fun L : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) => L p.vec)
        ((Manifold.mfderiv_inr_comp (I := 𝓡 2) (I₂ := 𝓡 2) (M := S.surface.carrier)
          ((Sum.inr : U.surface.carrier → T.surface.carrier ⊕ U.surface.carrier) ∘ id) p.pt).trans
          ((Manifold.mfderiv_inr_comp (I := 𝓡 2) (I₂ := 𝓡 2) (M := T.surface.carrier) id
            p.pt).trans mfderiv_id)))).trans ?_
    refine ((congrArg (· ∪ _) ((image_union _ _ _).trans (congrArg₂ (· ∪ ·)
      ((image_image _ MarkedPoint.inl _).trans (image_congr fun p _ =>
          MarkedPoint.map_sumAssoc_inl_inl
        (S := S.surface) (T := T.surface) (U := U.surface) p))
      ((image_image _ MarkedPoint.inr _).trans (image_congr fun p _ =>
          MarkedPoint.map_sumAssoc_inl_inr
        (S := S.surface) (T := T.surface) (U := U.surface) p))))).trans ?_)
    refine (union_assoc _ _ _).trans (congrArg (fun x => MarkedPoint.inl '' S.marks ∪ x) ?_)
    exact ((image_union _ _ _).trans (congrArg₂ (· ∪ ·) (image_image MarkedPoint.inr _ _)
      (image_image MarkedPoint.inr _ _))).symm
  comap_lagrangian := sumLagrangian_comap_sumAssoc _ _ _

/-- The symmetry of disjoint unions. -/
def sumComm : SurfaceIso (S.sum T) (T.sum S) where
  toDiffeomorph := ClosedOrientedManifold.sumComm S.surface T.surface
  preserves := ClosedOrientedManifold.preserves_sumComm _ _
  image_marks := (MarkedPoint.image_sum _ MarkedPoint.inr MarkedPoint.inl
      (fun p => MarkedPoint.map_inl _ p rfl rfl rfl
        (congrArg (fun L : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) => L p.vec)
        ((Manifold.mfderiv_inr_comp (I := 𝓡 2) (I₂ := 𝓡 2) (M := T.surface.carrier) id
          p.pt).trans mfderiv_id)))
      fun p => MarkedPoint.map_inr _ p rfl rfl rfl
        (congrArg (fun L : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) => L p.vec)
        ((Manifold.mfderiv_inl_comp (I := 𝓡 2) (I₂ := 𝓡 2) (M' := S.surface.carrier) id
          p.pt).trans mfderiv_id))).trans (union_comm _ _)
  comap_lagrangian := sumLagrangian_comap_sumComm _ _

/-- The empty surface is a unit on the left. -/
def emptySum : SurfaceIso (DecoratedSurface.empty.sum S) S where
  toDiffeomorph := ClosedOrientedManifold.emptySum S.surface
  preserves := ClosedOrientedManifold.preserves_emptySum _
  image_marks := (MarkedPoint.image_sum _ (MarkedPoint.map
      (ClosedOrientedManifold.emptySum S.surface) ∘ MarkedPoint.inl) id (fun _ => rfl)
      fun p => MarkedPoint.map_inr _ p rfl rfl rfl (congrArg (fun L : EuclideanSpace ℝ (Fin 2) →L[ℝ]
        EuclideanSpace ℝ (Fin 2) => L p.vec) mfderiv_id)).trans
    ((congrArg (· ∪ _) (image_empty _)).trans ((empty_union _).trans (image_id _)))
  comap_lagrangian := sumLagrangian_comap_emptySum _

/-- The empty surface is a unit on the right. -/
def sumEmpty : SurfaceIso (S.sum DecoratedSurface.empty) S where
  toDiffeomorph := ClosedOrientedManifold.sumEmpty S.surface
  preserves := ClosedOrientedManifold.preserves_sumEmpty _
  image_marks := (MarkedPoint.image_sum _ id (MarkedPoint.map
      (ClosedOrientedManifold.sumEmpty S.surface) ∘ MarkedPoint.inr)
      (fun p => MarkedPoint.map_inl _ p rfl rfl rfl (congrArg (fun L : EuclideanSpace ℝ (Fin 2)
          →L[ℝ]
        EuclideanSpace ℝ (Fin 2) => L p.vec) mfderiv_id)) fun _ => rfl).trans
    ((congrArg (_ ∪ ·) (image_empty _)).trans ((union_empty _).trans (image_id _)))
  comap_lagrangian := sumLagrangian_comap_sumEmpty _

end SurfaceIso

end DGGPR

end
