/-
Turns from moved fillings.
-/
import Canon.DGGPR.StateSpace.Proofs.Handle.HandleModel
import Canon.DGGPR.StateSpace.Proofs.Twists.Weights

/-!
# Turns from moved fillings

A diffeomorphism of the handlebody which fixes the points left of `3/2` fixes the plane of the
first site and the marks of the row beside it on the boundary.  So when it extends the twists about
a curve and the fillings it moves have the classes of turned coupons, the curve has a turn.

## Main results

* `FieldTheoryResults.DGGPR.hasTurn_of_movedFilling`.
-/

open scoped Manifold ContDiff
open BordismB CategoryTheory MonoidalCategory TensorCat Canon.SpinTQFT DGGPR
  DGGPR.Universal DGGPR.Spanning DGGPR.StateSpace
open DefectTQFT.HandlebodyModel (HandlebodyDiffeo)

noncomputable section

universe v

namespace FieldTheoryResults.DGGPR

variable {g : ℕ}

/-- The disc of a site on the top sheet lies left of `1`. -/
theorem siteDisc_map_mem_leftPart (n : ℕ) (b : Bool) (a : EuclideanSpace ℝ (Fin 2)) :
    (siteDisc g n b).map g a ∈ leftPart g := by
  refine topPoint_mem_leftPart ((siteDisc g n b).place_mem a) ?_
  have h := (abs_lt.1 ((siteDisc g n b).abs_place_sub_lt a).1).2
  have := sqrt_ten_mem.2
  cases b <;> simp [halfCentre, halfSign, RibbonGraphB.outward] at h ⊢ <;> linarith

variable {k : Type v} [Field k] {C : Type (v + 1)} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [BraidedCategory C]
  [RigidCategory C] {θ : 𝟭 C ≅ 𝟭 C} {F : C} {i : ∀ X : C, X ⊗ (ᘁX : C) ⟶ F} {Λ : 𝟙_ C ⟶ F}
  {t : ∀ P : (isProjective C).FullSubcategory, (P.obj ⟶ P.obj) →ₗ[k] k} {dm D : k}
  {hF : IsDualCoend (𝟭 C) F i}
  {Z : DecoratedCobordism (DecoratedSurface.empty : DecoratedSurface C)
    DecoratedSurface.empty → k}
  (hZ : IsInvariantExtension θ hF Λ t D dm Z) (hδ : D / dm ≠ 0) {L : CobordismLaws C}

variable (i) in
include hδ in
/-- **A curve has a turn** when a diffeomorphism of the handlebody which fixes the points left of
`3/2` extends the twists about it and moves the fillings to ones with the classes of coupons that
read as the readings followed by `A`. -/
theorem hasTurn_of_movedFilling (G : (isProjective C).FullSubcategory)
    {γ : Set (baseSurface (C := C) g).surface.carrier}
    (hγ : ∃ s, Surface.IsDehnTwist (baseSurface (C := C) g).surface.orientation ∅ γ s)
    (A : BraidRep.tensorPow F (g + 1) ≅ BraidRep.tensorPow F (g + 1)) (Φ : HandlebodyDiffeo g)
    (hΦ : (Handlebody.bordism g).orientation.Preserves (Handlebody.bordism g).orientation Φ)
    (hfix : ∀ w, (Handlebody.toSpace g w).1 < 3 / 2 → Φ w = w)
    {f : (Handlebody.surface g).carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ (Handlebody.surface g).carrier}
    (hbd : ∀ y, Φ ((Handlebody.bordism g).outEnd y) = (Handlebody.bordism g).outEnd (f y))
    (hcls : ∀ s, Surface.IsDehnTwist (baseSurface (C := C) g).surface.orientation ∅ γ s →
      ∃ F : Surface.diffeoGroup (baseSurface (C := C) g).surface.orientation
          (∅ : Set (baseSurface (C := C) g).surface.carrier),
        QuotientGroup.mk F = s ∧ (F : _ ≃ₜ _) = f.toHomeomorph)
    (h : ∀ (X : Fin (g + 1) → C) (φ : 𝟙_ C ⟶ rowObj (fillingRow g (fingerRow G.obj) X)),
      ∃ φ', couponReading k i g (fingerRow G.obj) X φ' =
          couponReading k i g (fingerRow G.obj) X φ ≫ A.hom ∧
        (pointedKernel (value (L := L) hZ.congr)).classOf
            (Cob.homMk (S := 𝟙_ (Cob L)) (T := ⟨rowSurface g (Shrink.half true) (fingerRow G.obj)⟩)
              (movedFilling g (Shrink.half true) (fingerRow G.obj) X φ Φ hΦ hfix)
              (isAdmissible_movedFilling
                (isAdmissible_rowFilling (.inl (exists_projective_fingerRow G.property))))) =
          rowClass L (value hZ.congr) g (Shrink.half true)
            (exists_projective_fingerRow G.property) X φ') :
    HasTurn (value (L := L) hZ.congr) i G γ A := by
  obtain ⟨s, hs⟩ := hγ
  obtain ⟨F', -, hFf⟩ := hcls s hs
  have hf : (Handlebody.surface g).orientation.Preserves (Handlebody.surface g).orientation f := by
    have hp := F'.2.1.1.2.2
    rw [hFf] at hp
    exact hp
  obtain ⟨hleft, -⟩ := exists_collar_left hbd hfix
  obtain ⟨N, hN, hNf⟩ := DecoratedCobordism.exists_isMappingCylinder_of_image_marks
    (S := rowSurface g (Shrink.half true) (fingerRow G.obj))
    (T := rowSurface g (Shrink.half true) (fingerRow G.obj)) f hf (map_rowSurface_marks hleft)
  refine ⟨f, N, hN, hf, hcls, fun a => hleft _ ?_, hNf,
    turnsClasses_of_movedFilling i hZ hδ G Φ hΦ hfix hf hbd hN hNf h⟩
  rw [show (rowSitePair (C := C) g).site false G.obj = rowSite g true G.obj from rfl, plane_rowSite]
  exact siteDisc_map_mem_leftPart _ _ _

end FieldTheoryResults.DGGPR

end
