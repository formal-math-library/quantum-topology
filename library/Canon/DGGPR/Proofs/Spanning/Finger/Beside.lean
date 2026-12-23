/-
Caps of fingers beside identity cylinders.
-/
import Canon.Lemmas.DGGPR.LawsHold.Relabel
import Canon.Lemmas.DGGPR.LawsHold.UnionCylinder
import Canon.DGGPR.Proofs.Spanning.Finger.Cap

/-!
# Caps beside identities

A site of a surface is one of its disjoint union with a second surface, with the same plane, and
the cap there is the disjoint union of the cap of the site and an identity cylinder.

## Main definitions

* `DGGPR.Finger.Site.sumTubes`, `DGGPR.Finger.Site.sumLeft`: the site in the disjoint union.

## Main results

* `DGGPR.Finger.Site.plane_sumLeft`, `DGGPR.Finger.Site.marks_surface_sumLeft`.
* `DGGPR.Finger.Site.isDisjointUnion_cap`: the cap beside an identity cylinder is a cap.
-/

open scoped Manifold ContDiff Topology
open BordismB CategoryTheory MonoidalCategory Set Filter Manifold Function
open CGP (cylinderPoint tubeWidth)

noncomputable section

universe v u

namespace DGGPR.Finger

/-- Squashings onto two discs differ by the ratio of their radii. -/
theorem div_smul_squash {w w' : ℝ} (hw : 0 < w) (hw' : 0 < w') (a : E2) :
    (w / w') • squash w' a = squash w a := by
  have h : ∀ {r : ℝ}, 0 < r → squash r a = r • ((√(1 + ‖a‖ ^ 2))⁻¹ • a) := fun {r} hr => by
    simp [squash, OpenPartialHomeomorph.univBall, OpenPartialHomeomorph.univUnitBall, hr]
  rw [h hw, h hw', smul_smul, div_mul_cancel₀ w hw'.ne']

variable {C : Type u} {S : DecoratedSurface C} (σ : Site S) (B : DecoratedSurface C) {m : ℕ}

theorem Site.notMem_sum :
    (σ.spot.inl (S' := B.surface)).pt ∉ MarkedPoint.pt '' (S.sum B).marks := by
  rintro ⟨p, ⟨q, hq, rfl⟩ | ⟨q, hq, rfl⟩, h⟩
  · exact σ.notMem ⟨q, hq, Sum.inl_injective h⟩
  · exact Sum.inr_ne_inl h

/-- A dilatation keeps the orientation of the plane. -/
theorem det_fderiv_const_smul_pos {c : ℝ} (hc : 0 < c) (a : E2) :
    0 < (fderiv ℝ (fun x : E2 => c • x) a).det := by
  have h : HasFDerivAt (fun x : E2 => c • x) (c • ContinuousLinearMap.id ℝ E2) a :=
    (hasFDerivAt_id a).const_smul c
  rw [h.fderiv, ContinuousLinearMap.det,
    ContinuousLinearMap.toLinearMap_smul, LinearMap.det_smul, ContinuousLinearMap.coe_id,
    LinearMap.det_id, mul_one]
  exact pow_pos hc _

/-- The factor by which the discs shrink when there are `m` more. -/
def Site.shrink (m : ℕ) : ℝ :=
  σ.radius / tubeWidth (σ.count + m)

theorem Site.shrink_pos (m : ℕ) : 0 < σ.shrink m :=
  div_pos σ.radius_pos (CGP.tubeWidth_pos _)

variable {B} in
/-- The discs about the marked points of a disjoint union and the site. -/
def Site.sumTubes (D : MarkTubes B m) :
    MarkTubes ((S.sum B).withMark σ.spot.inl (σ.notMem_sum B)) (σ.count + m) where
  mark i := (finSumFinEquiv.symm i).elim (fun i => (σ.tubes.mark i).inl) fun j => (D.mark j).inr
  mark_mem i := by
    rcases finSumFinEquiv.symm i with a | b
    · rcases σ.tubes.mark_mem a with h | h
      · exact Or.inl (congrArg MarkedPoint.inl h)
      · exact Or.inr (Or.inl ⟨_, h, rfl⟩)
    · exact Or.inr (Or.inr ⟨_, D.mark_mem b, rfl⟩)
  exists_mark p hp := by
    rcases hp with rfl | ⟨q, hq, rfl⟩ | ⟨q, hq, rfl⟩
    · exact ⟨finSumFinEquiv (Sum.inl σ.index), (congrArg (Sum.elim _ _)
        (Equiv.symm_apply_apply _ _)).trans (congrArg MarkedPoint.inl σ.mark_index)⟩
    · obtain ⟨i, rfl⟩ := σ.tubes.exists_mark q (mem_insert_of_mem _ hq)
      exact ⟨finSumFinEquiv (Sum.inl i), congrArg (Sum.elim _ _) (Equiv.symm_apply_apply _ _)⟩
    · obtain ⟨j, rfl⟩ := D.exists_mark q hq
      exact ⟨finSumFinEquiv (Sum.inr j), congrArg (Sum.elim _ _) (Equiv.symm_apply_apply _ _)⟩
  disc i := (finSumFinEquiv.symm i).elim
    (fun i a => Sum.inl (σ.tubes.disc i (σ.shrink m • a))) fun j a => Sum.inr (D.disc j a)
  injective_disc i := by
    rcases finSumFinEquiv.symm i with a | b
    · exact Sum.inl_injective.comp ((σ.tubes.injective_disc a).comp
        (smul_right_injective E2 (σ.shrink_pos m).ne'))
    · exact Sum.inr_injective.comp (D.injective_disc b)
  contMDiff_disc i := by
    rcases finSumFinEquiv.symm i with a | b
    · exact ContMDiff.inl.comp ((σ.tubes.contMDiff_disc a).comp
        (contDiff_id.const_smul (σ.shrink m)).contMDiff)
    · exact ContMDiff.inr.comp (D.contMDiff_disc b)
  preserves_disc i := by
    rcases finSumFinEquiv.symm i with a | b
    · refine (Manifold.Orientation.preserves_inl_comp_iff S.surface.orientation
        B.surface.orientation _ _).2 fun a' => ?_
      exact Manifold.Orientation.PreservesAt.comp
        (Manifold.Orientation.preserves_iff_forall_preservesAt.1 (σ.tubes.preserves_disc a) _)
        (Manifold.Orientation.preservesAt_ofModel_of_det_pos _ (det_fderiv_const_smul_pos
          (σ.shrink_pos m) a'))
        ((σ.tubes.contMDiff_disc a).mdifferentiableAt (by simp))
        ((contDiff_id.const_smul (σ.shrink m)).contMDiff.mdifferentiableAt (n := ∞) (by simp))
    · exact (Manifold.Orientation.preserves_inr_comp_iff S.surface.orientation
        B.surface.orientation _ _).2 (D.preserves_disc b)
  disc_zero i := by
    rcases finSumFinEquiv.symm i with a | b
    · show Sum.inl (σ.tubes.disc a (σ.shrink m • 0)) = Sum.inl (σ.tubes.mark a).pt
      rw [smul_zero, σ.tubes.disc_zero]
    · exact congrArg Sum.inr (D.disc_zero b)
  eq_of_disc_eq i j x y := by
    intro h
    apply finSumFinEquiv.symm.injective
    generalize finSumFinEquiv.symm i = a at h ⊢
    generalize finSumFinEquiv.symm j = b at h ⊢
    rcases a with a | a <;> rcases b with b | b
    · exact congrArg Sum.inl (σ.tubes.eq_of_disc_eq _ _ _ _ (Sum.inl_injective h))
    · exact (Sum.inl_ne_inr h).elim
    · exact (Sum.inr_ne_inl h).elim
    · exact congrArg Sum.inr (D.eq_of_disc_eq _ _ _ _ (Sum.inr_injective h))
  frameVec i := (finSumFinEquiv.symm i).elim
    (fun i => (σ.shrink m)⁻¹ • σ.tubes.frameVec i) D.frameVec
  mfderiv_frameVec i := by
    rcases finSumFinEquiv.symm i with a | b
    · set c := σ.shrink m
      have hc : HasFDerivAt (fun x : E2 => c • x) (c • ContinuousLinearMap.id ℝ E2) 0 :=
        (hasFDerivAt_id (0 : E2)).const_smul c
      set d : E2 → S.surface.carrier := σ.tubes.disc a ∘ fun x : E2 => c • x with hd
      show (mfderiv (𝓡 2) (𝓡 2) (fun x => (Sum.inl (d x) : S.surface.carrier ⊕ B.surface.carrier))
        0 : E2 →L[ℝ] E2) (c⁻¹ • σ.tubes.frameVec a) = (σ.tubes.mark a).vec
      refine (congrArg (fun L : E2 →L[ℝ] E2 => L (c⁻¹ • σ.tubes.frameVec a))
        (Manifold.mfderiv_inl_comp (I := 𝓡 2) d 0)).trans ?_
      refine (congrArg (fun L : E2 →L[ℝ] E2 => L (c⁻¹ • σ.tubes.frameVec a)) (mfderiv_comp (0 : E2)
        ((σ.tubes.contMDiff_disc a).mdifferentiableAt (by simp))
        hc.differentiableAt.mdifferentiableAt)).trans ?_
      rw [mfderiv_eq_fderiv, hc.fderiv]
      show mfderiv (𝓡 2) (𝓡 2) (σ.tubes.disc a) (c • 0) (c • c⁻¹ • σ.tubes.frameVec a) = _
      rw [smul_zero, smul_inv_smul₀ (σ.shrink_pos m).ne']
      exact σ.tubes.mfderiv_frameVec a
    · show (mfderiv (𝓡 2) (𝓡 2)
        (fun x => (Sum.inr (D.disc b x) : S.surface.carrier ⊕ B.surface.carrier)) 0 : E2 →L[ℝ] E2)
          (D.frameVec b) = (D.mark b).vec
      refine (congrArg (fun L : E2 →L[ℝ] E2 => L (D.frameVec b))
        (Manifold.mfderiv_inr_comp (I := 𝓡 2) (D.disc b) 0)).trans ?_
      exact D.mfderiv_frameVec b

variable {B} in
/-- The site in the disjoint union with a second surface. -/
def Site.sumLeft (D : MarkTubes B m) : Site (S.sum B) where
  spot := σ.spot.inl
  notMem := σ.notMem_sum B
  count := σ.count + m
  tubes := σ.sumTubes D
  index := finSumFinEquiv (Sum.inl σ.index)
  mark_index :=
    (congrArg (Sum.elim _ _) (Equiv.symm_apply_apply _ _)).trans
      (congrArg MarkedPoint.inl σ.mark_index)

variable {B} (D : MarkTubes B m)

/-- The plane of the site in the disjoint union is the plane of the site. -/
theorem Site.plane_sumLeft (a : E2) : (σ.sumLeft D).plane a = Sum.inl (σ.plane a) := by
  have e : (σ.sumTubes D).disc (finSumFinEquiv (Sum.inl σ.index)) =
      fun a => Sum.inl (σ.tubes.disc σ.index (σ.shrink m • a)) :=
    congrArg (Sum.elim _ _) (Equiv.symm_apply_apply _ _)
  refine (congrFun e _).trans (congrArg (fun b => Sum.inl (σ.tubes.disc σ.index b)) ?_)
  exact div_smul_squash σ.radius_pos (CGP.tubeWidth_pos _) a

theorem Site.mark_sumLeft (top : Bool) : (σ.sumLeft D).mark top = (σ.mark top).inl := by
  refine MarkedPoint.ext_of (σ.plane_sumLeft D _) rfl ?_ rfl
  have e : ((σ.sumLeft D).plane : E2 → _) = Sum.inl ∘ σ.plane := funext (σ.plane_sumLeft D)
  show mfderiv (𝓡 2) (𝓡 2) (σ.sumLeft D).plane (legFoot top) _ = _
  rw [e]
  exact congrArg (fun L : E2 →L[ℝ] E2 => L (EuclideanSpace.single 0 1))
    (Manifold.mfderiv_inl_comp (I := 𝓡 2) σ.plane (legFoot top))

/-- The marked points under the finger in the disjoint union. -/
theorem Site.marks_surface_sumLeft :
    (σ.sumLeft D).surface.marks = (σ.surface.sum B).marks := by
  ext p
  refine (σ.sumLeft D).mem_marks_surface.trans ?_
  constructor
  · rintro (⟨top, rfl⟩ | ⟨q, hq, rfl⟩ | ⟨q, hq, rfl⟩)
    · exact Or.inl ⟨_, σ.mem_marks_surface.2 (Or.inl ⟨top, rfl⟩), (σ.mark_sumLeft D top).symm⟩
    · exact Or.inl ⟨_, σ.mem_marks_surface.2 (Or.inr hq), rfl⟩
    · exact Or.inr ⟨q, hq, rfl⟩
  · rintro (⟨q, hq, rfl⟩ | ⟨q, hq, rfl⟩)
    · rcases σ.mem_marks_surface.1 hq with ⟨top, rfl⟩ | hq
      · exact Or.inl ⟨top, (σ.mark_sumLeft D top).symm⟩
      · exact Or.inr (Or.inl ⟨q, hq, rfl⟩)
    · exact Or.inr (Or.inr ⟨q, hq, rfl⟩)

/-- The surface under the finger in the disjoint union is the disjoint union. -/
def Site.sumLeftIso : SurfaceIso (σ.surface.sum B) (σ.sumLeft D).surface where
  toDiffeomorph := Diffeomorph.refl (𝓡 2) (S.sum B).surface.carrier ∞
  preserves := fun x => (S.sum B).surface.orientation.preservesAt_id x
  image_marks := ((image_congr fun p _ => MarkedPoint.map_refl p).trans (image_id _)).trans
    (σ.marks_surface_sumLeft D).symm
  comap_lagrangian := (SurfaceIso.refl (S.sum B)).comap_lagrangian

variable [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

/-- **A cap beside an identity cylinder is a cap.** -/
theorem Site.isDisjointUnion_cap {I : DecoratedCobordism B B}
    (hI : I.IsMappingCylinder (Diffeomorph.refl _ B.surface.carrier _)) :
    σ.cap.IsDisjointUnion I ((σ.sumLeft D).cap.relabelIn (σ.sumLeftIso D)) := by
  obtain ⟨ψ', hψ', hfI, hwI⟩ := hI
  set χ := BordismB.cylinderDiffeomorph (S.sum B).surface
  set ψ := BordismB.cylinderDiffeomorph S.surface
  set M := (σ.sumLeft D).cap.relabelIn (σ.sumLeftIso D)
  have hχ : CGP.IsCylinderMap M.toBordismB
      (Sum.map id (Diffeomorph.refl (𝓡 2) B.surface.carrier ∞)) χ := by
    have h := CGP.isCylinderMap_cylinder (S.sum B).surface
    have key : ∀ f : (S.sum B).surface.carrier → (S.sum B).surface.carrier, f = id →
        CGP.IsCylinderMap M.toBordismB f χ := by
      rintro f rfl
      exact h
    exact key _ (funext fun x => by cases x <;> rfl)
  obtain ⟨Ψ, hΨ, hl, hr⟩ := CGP.IsCylinderMap.exists_sum (V := M.toBordismB)
    (CGP.isCylinderMap_cylinder S.surface) hψ' hχ
  have hl' : ∀ x : σ.cap.toBordismB.carrier,
      Ψ (Sum.inl x) = χ.symm ((ψ x).1, Sum.inl (ψ x).2) :=
    fun x => χ.injective ((hl x).trans (χ.apply_symm_apply _).symm)
  have hr' : ∀ x : I.toBordismB.carrier, Ψ (Sum.inr x) = χ.symm ((ψ' x).1, Sum.inr (ψ' x).2) :=
    fun x => χ.injective ((hr x).trans (χ.apply_symm_apply _).symm)
  have hinl : ∀ x, MDifferentiableAt (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) (Ψ ∘ Sum.inl) x :=
    fun x => (Manifold.mdifferentiableAt_comp_inl Ψ x).2 (Ψ.mdifferentiable (by simp) _)
  have hpt : ∀ t x, Ψ (Sum.inl (cylinderPoint S.surface t x)) =
      cylinderPoint (S.sum B).surface t (Sum.inl x) := fun t x => by
    refine (hl' _).trans ?_
    rw [show ψ (cylinderPoint S.surface t x) = (projIcc (0 : ℝ) 1 zero_le_one t, x) from
      ψ.apply_symm_apply _]
    rfl
  have hcp : ∀ (F : ClosedOrientedManifold 2) {v : ℝ}, v ∈ Ioo (0 : ℝ) 1 → ∀ x : F.carrier,
      MDifferentiableAt (𝓘(ℝ, ℝ).prod (𝓡 2)) (𝓡∂ (2 + 1))
        (fun q : ℝ × F.carrier => cylinderPoint F q.1 q.2) (v, x) := fun F v hv x =>
    ((CGP.contMDiffOn_cylinderPoint F).contMDiffAt
      ((isOpen_Ioo.prod isOpen_univ).mem_nhds ⟨hv, mem_univ x⟩)).mdifferentiableAt (by simp)
  have hband : (σ.capGraph.figure.map (Ψ ∘ Sum.inl)).1 =
      ribbonsOver (fun q : ℝ × S.surface.carrier =>
          cylinderPoint (S.sum B).surface q.1 (Sum.inl q.2)) S.marks (Ioo 0 1) ∪
        archBand (σ.sumLeft D).capWindow σ.spot.colour {b | b ^ 2 < 1 / 2} := by
    show _ '' σ.capGraph.figure.1 = _
    rw [σ.figure_capGraph, image_union]
    refine congrArg₂ (· ∪ ·) ?_ (image_archBand σ.spot.colour (fun b hb => ?_)
      (fun b _ => hinl _) fun b _ => Eventually.of_forall fun p => ?_)
    · refine (image_ribbonsOver (Y := M.toBordismB.carrier)
        (Ψ := fun q : ℝ × S.surface.carrier => cylinderPoint S.surface q.1 q.2)
        (Ψ' := fun q : ℝ × S.surface.carrier => cylinderPoint (S.sum B).surface q.1 (Sum.inl q.2))
        (f := id) (fun p _ v _ => hinl _) (fun v hv x => ?_)
        (fun v hv x => ?_) (fun v _ => ⟨1, one_pos, hasDerivAt_id v⟩) isOpen_Ioo
        fun v _ x => hpt v x).trans (congrArg (ribbonsOver _ _) (image_id _))
      · exact hcp S.surface hv x
      · exact (Manifold.mdifferentiableAt_comp_prodMap_id_inl
          (fun q : ℝ × (S.sum B).surface.carrier => cylinderPoint (S.sum B).surface q.1 q.2)
          v x).2 (hcp (S.sum B).surface hv (Sum.inl x))
    · exact σ.mdifferentiableAt_capWindow (capHeight_mem_Ioo (arch_height_mem_Ioo hb))
    · show Ψ (Sum.inl (σ.capWindow p)) = (σ.sumLeft D).capWindow p
      rw [Site.capWindow, Site.capWindow, σ.plane_sumLeft D, hpt]
  refine ⟨Ψ, hΨ, ?_, ?_, ?_⟩
  · show (σ.sumLeft D).capGraph.figure.1 = _
    rw [(σ.sumLeft D).figure_capGraph]
    show _ = (σ.capGraph.figure.map (Ψ ∘ Sum.inl)).1 ∪ _
    rw [hband, hfI]
    have hI' : ((verticalFigure B fun t x => ψ'.symm (projIcc (0 : ℝ) 1 zero_le_one t, x)).map
        (Ψ ∘ Sum.inr)) = verticalFigure B
          (fun t x => cylinderPoint (S.sum B).surface t (Sum.inr x)) := by
      rw [verticalFigure_map]
      · refine congrArg (verticalFigure B) (funext fun t => funext fun x => ?_)
        refine (hr' _).trans ?_
        rw [Diffeomorph.apply_symm_apply]
        rfl
      · exact fun p _ t _ =>
          (Manifold.mdifferentiableAt_comp_inr Ψ _).2 (Ψ.mdifferentiable (by simp) _)
      · exact fun t ht x => (ψ'.symm.contMDiff.contMDiffAt.comp (t, x)
          (CGP.contMDiffAt_projIcc_prodMk ht x)).mdifferentiableAt (by simp)
      · intro t ht x
        exact ((Manifold.mdifferentiableAt_comp_inr Ψ _).2 (Ψ.mdifferentiable (by simp) _)).comp
          (t, x) ((ψ'.symm.contMDiff.contMDiffAt.comp (t, x)
            (CGP.contMDiffAt_projIcc_prodMk ht x)).mdifferentiableAt (by simp))
    rw [← verticalFigure_fst (S.sum B) (cylinderPoint (S.sum B).surface), verticalFigure_sum S B,
      verticalFigure_fst S]
    exact (union_right_comm _ _ _).trans
      (congrArg₂ (· ∪ ·) rfl (congrArg Prod.fst hI').symm)
  · show (σ.sumLeft D).capGraph.figure.2 = _
    rw [(σ.sumLeft D).figure_capGraph_snd]
    show _ = _ '' σ.capGraph.figure.2 ∪ _
    rw [σ.figure_capGraph_snd, hfI]
    show ∅ = (_ '' ∅ ∪ _ '' ∅)
    exact ((congrArg₂ (· ∪ ·) (image_empty _) (image_empty _)).trans (union_self _)).symm
  · show (0 : ℤ) = 0 + I.weight
    rw [hwI, add_zero]

end DGGPR.Finger

end
