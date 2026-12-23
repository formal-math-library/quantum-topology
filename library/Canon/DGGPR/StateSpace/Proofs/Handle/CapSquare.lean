/-
The cap of a site commutes, up to a scalar, with cylinders of diffeomorphisms that fix its plane.
-/
import Canon.DGGPR.Proofs.StateSpace.Cylinder.Basic
import Canon.DGGPR.Proofs.StateSpace.Cylinder.Retarget
import Canon.DGGPR.StateSpace.Proofs.Presentation.Theory

/-!
# Caps and mapping cylinders

A diffeomorphism of a surface without marked points that fixes the plane of a site fixes the legs
of the finger there, with their framings.  Its product with the interval carries the cap to itself,
so on the quotients by the minimal kernel the cap commutes, up to a non-zero scalar, with the
mapping cylinders of the diffeomorphism above and below it.

## Main results

* `FieldTheoryResults.DGGPR.image_map_marks_site`: the legs are fixed.
* `FieldTheoryResults.DGGPR.exists_smul_cap_square`: the square.
-/

open scoped Manifold ContDiff Topology
open BordismB CategoryTheory MonoidalCategory Set Manifold DGGPR DGGPR.Finger DGGPR.StateSpace
  DGGPR.Spanning Canon
open CGP (cylinderPoint)

noncomputable section

universe v u

namespace FieldTheoryResults.DGGPR

variable {C : Type u} {S : DecoratedSurface C}

/-- A diffeomorphism that fixes the plane of a site fixes the legs of the finger there. -/
theorem image_map_marks_site (σ : Site S) (hS : S.marks = ∅)
    (f : S.surface.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ S.surface.carrier)
    (hfix : ∀ a, f (σ.plane a) = σ.plane a) :
    MarkedPoint.map f '' σ.surface.marks = σ.surface.marks := by
  refine (image_congr fun p hp => ?_).trans (image_id _)
  obtain ⟨top, rfl⟩ | hp := σ.mem_marks_surface.1 hp
  swap
  · rw [hS] at hp
    exact hp.elim
  refine MarkedPoint.ext_of (hfix _) rfl ?_ rfl
  show mfderiv (𝓡 2) (𝓡 2) f (σ.plane (Site.legFoot top))
      (mfderiv (𝓡 2) (𝓡 2) σ.plane (Site.legFoot top) (EuclideanSpace.single 0 1 : E2)) =
    mfderiv (𝓡 2) (𝓡 2) σ.plane (Site.legFoot top) (EuclideanSpace.single 0 1 : E2)
  have h := mfderiv_comp (Site.legFoot top) (f.mdifferentiable (by simp) _)
    (σ.contMDiff_plane.mdifferentiable (by simp) _)
  rw [show f ∘ σ.plane = σ.plane from funext hfix] at h
  exact (DFunLike.congr_fun h (EuclideanSpace.single 0 1 : E2)).symm

/-- The product of a diffeomorphism with the interval, on the cylinder. -/
def cylinderCongr (f : S.surface.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ S.surface.carrier) :
    (BordismB.cylinder S.surface).carrier ≃ₘ^∞⟮𝓡∂ (2 + 1), 𝓡∂ (2 + 1)⟯
      (BordismB.cylinder S.surface).carrier :=
  ((cylinderDiffeomorph S.surface).trans
    ((Diffeomorph.refl (𝓡∂ 1) (Icc (0 : ℝ) 1) ∞).prodCongr f)).trans
      (cylinderDiffeomorph S.surface).symm

@[simp]
theorem cylinderCongr_cylinderPoint (f : S.surface.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ S.surface.carrier)
    (t : ℝ) (x : S.surface.carrier) :
    cylinderCongr f (cylinderPoint S.surface t x) = cylinderPoint S.surface t (f x) := by
  show (cylinderDiffeomorph S.surface).symm
    (Prod.map id f (cylinderDiffeomorph S.surface (cylinderPoint S.surface t x))) = _
  rw [CGP.cylinderDiffeomorph_cylinderPoint]
  rfl

variable [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

/-- The product with the interval of a diffeomorphism that fixes the plane keeps the cap. -/
theorem map_figure_cap (σ : Site S) (hS : S.marks = ∅)
    (f : S.surface.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ S.surface.carrier)
    (hfix : ∀ a, f (σ.plane a) = σ.plane a) :
    σ.capGraph.figure.map (cylinderCongr f) = σ.capGraph.figure := by
  refine Prod.ext ?_ ?_
  · show _ '' σ.capGraph.figure.1 = σ.capGraph.figure.1
    rw [σ.figure_capGraph, hS]
    have h0 : ribbonsOver (C := C) (fun q => cylinderPoint S.surface q.1 q.2)
        (∅ : Set (MarkedPoint C S.surface)) (Ioo 0 1) = ∅ :=
      eq_empty_iff_forall_notMem.2 fun z hz => (mem_ribbonsOver_iff.1 hz).choose_spec.1
    rw [h0, empty_union]
    refine image_archBand σ.spot.colour (fun b hb => ?_)
      (fun b _ => (cylinderCongr f).mdifferentiable (by simp) _)
      fun b _ => Filter.Eventually.of_forall fun p => ?_
    · exact σ.mdifferentiableAt_capWindow (capHeight_mem_Ioo (arch_height_mem_Ioo hb))
    · show cylinderCongr f (σ.capWindow p) = σ.capWindow p
      simp only [Site.capWindow, cylinderCongr_cylinderPoint, hfix]
  · show _ '' σ.capGraph.figure.2 = σ.capGraph.figure.2
    rw [σ.figure_capGraph_snd, image_empty]

variable {k : Type v} [Field k] {L : CobordismLaws C} {τ : (𝟙_ (Cob L) ⟶ 𝟙_ (Cob L)) → k}
  {obj : DecoratedSurface C → FGModuleCat.{v} k}
  {map : ∀ {S T : DecoratedSurface C} (M : DecoratedCobordism S T),
    M.IsAdmissible → (obj S ⟶ obj T)}
  {μ : ∀ S T : DecoratedSurface C, obj S ⊗ obj T ≅ obj (S.sum T)}
  {u : 𝟙_ (FGModuleCat.{v} k) ≅ obj DecoratedSurface.empty}

/-- **Caps commute with cylinders up to a scalar.** On the quotients of a theory, for a
diffeomorphism that fixes the plane of a site of a surface without marked points. -/
theorem exists_smul_cap_square (htq : IsAdmissibleTQFT obj map μ u)
    (e : ∀ T : DecoratedSurface C, (pointedKernel τ).Space (⟨T⟩ : Cob L) ≃ₗ[k] obj T)
    (hnat : ∀ {S T : DecoratedSurface C} (M : DecoratedCobordism S T) (h : M.IsAdmissible) x,
      map M h (e S x) = e T (FillingKernel.map (Cob.homMk (S := (⟨S⟩ : Cob L)) (T := ⟨T⟩) M h) x))
    (σ : Site S) (hS : S.marks = ∅)
    {f : S.surface.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ S.surface.carrier}
    (hf : S.surface.orientation.Preserves S.surface.orientation f)
    (hfix : ∀ a, f (σ.plane a) = σ.plane a)
    {A : DecoratedCobordism σ.surface σ.surface}
    (hA : DecoratedCobordism.IsMappingCylinder (S := σ.surface) (S' := σ.surface) f A)
    (hAa : A.IsAdmissible)
    {B : DecoratedCobordism S S} (hB : B.IsMappingCylinder f) (hBa : B.IsAdmissible) :
    ∃ c : k, c ≠ 0 ∧ ∀ y : (pointedKernel τ).Space (⟨σ.surface⟩ : Cob L),
      FillingKernel.map (capHom (L := L) σ)
          (FillingKernel.map (Cob.homMk (S := (⟨σ.surface⟩ : Cob L)) (T := ⟨σ.surface⟩) A hAa) y) =
        c • FillingKernel.map (Cob.homMk (S := (⟨S⟩ : Cob L)) (T := ⟨S⟩) B hBa)
          (FillingKernel.map (capHom (L := L) σ) y) := by
  have hψ : σ.cap.toBordismB.orientation.Preserves σ.cap.toBordismB.orientation
      (cylinderCongr f) :=
    Manifold.Orientation.Preserves.diffeomorph_trans
      (Manifold.Orientation.Preserves.diffeomorph_trans (preserves_cylinderDiffeomorph _)
        (Manifold.Orientation.Preserves.prodMap (Manifold.Orientation.Preserves.id _) hf
          mdifferentiable_id (f.mdifferentiable (by simp))))
      (preserves_cylinderDiffeomorph_symm _)
  have hgm : MarkedPoint.map f '' S.marks = S.marks :=
    _root_.DGGPR.MarkedPoint.image_map_of_eq_empty f hS hS
  obtain ⟨c, hc, h⟩ := htq.exists_smul_square σ.isAdmissible_cap σ.isAdmissible_cap hf
    (image_map_marks_site σ hS f hfix) hf hgm (cylinderCongr f) hψ
    ⟨1, one_pos, fun p _ => (cylinderDiffeomorph S.surface).injective
      ((cylinderDiffeomorph S.surface).apply_symm_apply _)⟩
    ⟨1, one_pos, fun p _ => (cylinderDiffeomorph S.surface).injective
      ((cylinderDiffeomorph S.surface).apply_symm_apply _)⟩
    (map_figure_cap σ hS f hfix) hA hAa hB hBa
  refine ⟨c, hc, fun y => (e S).injective ?_⟩
  have hv := ConcreteCategory.congr_hom h (e σ.surface y)
  rw [map_smul, capHom, ← hnat, ← hnat]
  refine hv.trans ?_
  show c • map B hBa (map σ.cap σ.isAdmissible_cap (e σ.surface y)) = _
  rw [hnat, hnat]

end FieldTheoryResults.DGGPR

end
