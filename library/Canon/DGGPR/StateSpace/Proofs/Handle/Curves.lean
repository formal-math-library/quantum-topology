/-
The twists about the handle curves of the standard surface on a model of coupons.
-/
import Canon.DGGPR.StateSpace.Proofs.Assembly

/-!
# Twists about the handle curves of the standard surface

The standard surface of genus `g + 1` has handle curves: the arcs across the holes, the circles
round them and the ovals over the gaps.  A model of coupons on it on which one diffeomorphism of
each twist class about these curves acts as Lyubashenko's operator is a handle model.

## Main definitions

* `FieldTheoryResults.DGGPR.SiteModel.TurnActs`: a diffeomorphism in the classes of the twists about a
  curve acts on the coupons as an automorphism.

## Main results

* `FieldTheoryResults.DGGPR.hasHandleModel_handleSurface`.
-/

open scoped Manifold ContDiff
open CategoryTheory MonoidalCategory BordismB DGGPR DGGPR.Spanning DGGPR.Universal
  DGGPR.StateSpace Canon
open Canon.StandardSurface (arcCurve rimCircle gapOval exists_isDehnTwist_handleCurves)
open DefectTQFT.HandlebodyModel (handleSurface)

noncomputable section

universe v

namespace FieldTheoryResults.DGGPR

variable {k : Type v} [Field k] {C : Type (v + 1)}
  [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C]
  [MonoidalLinear k C] [BraidedCategory C] [RigidCategory C] {L : CobordismLaws C}
  {τ : (𝟙_ (Cob L) ⟶ 𝟙_ (Cob L)) → k}

/-- A diffeomorphism that lies in every class of a twist about the curve `γ` has a mapping
cylinder that acts on the coupons of the model as `A`. -/
def SiteModel.TurnActs {S : DecoratedSurface C} {P : SitePair S} {X : C} (M : SiteModel τ P X)
    (γ : Set S.surface.carrier) (A : X ≅ X) : Prop :=
  ∃ (f : S.surface.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ S.surface.carrier) (N : DecoratedCobordism S S)
    (h : N.IsAdmissible),
    (∀ t, Surface.IsDehnTwist S.surface.orientation ∅ γ t →
      ∃ F : Surface.diffeoGroup S.surface.orientation (∅ : Set S.surface.carrier),
        QuotientGroup.mk F = t ∧ (F : _ ≃ₜ _) = f.toHomeomorph) ∧
      N.IsMappingCylinder f ∧
        M.ActsAs (Cob.homMk (S := (⟨S⟩ : Cob L)) (T := ⟨S⟩) N h) A.hom

omit [MonoidalPreadditive C] [MonoidalLinear k C] [BraidedCategory C] in
/-- A diffeomorphism of each twist class gives the action of the twists. -/
theorem SiteModel.TurnActs.twistActs {S : DecoratedSurface C} {P : SitePair S} {X : C}
    {M : SiteModel τ P X} {γ : Set S.surface.carrier} {A : X ≅ X} (h : M.TurnActs γ A)
    (hex : ∃ s, Surface.IsDehnTwist S.surface.orientation ∅ γ s) : M.TwistActs γ A := by
  obtain ⟨f, N, hN, hf, hNf, hA⟩ := h
  refine ⟨hex, fun s hs => ?_⟩
  obtain ⟨⟨F, hF⟩, rfl, e⟩ := hf s hs
  obtain rfl : F = f.toHomeomorph := e
  exact ⟨f, hF, N, hN, rfl, hNf, hA⟩

omit [MonoidalPreadditive C] [MonoidalLinear k C] [BraidedCategory C] in
/-- **A handle model on the standard surface.** -/
theorem hasHandleModel_handleSurface {F : C} {TL SL : F ≅ F} {J : F ⊗ F ≅ F ⊗ F} (g : ℕ)
    {P : SitePair (handleSurface (C := C) g)}
    (M : SiteModel τ P (BraidRep.tensorPow F (g + 1)))
    (ha : ∀ j : Fin (g + 1),
      M.TurnActs (arcCurve (g + 1) true j.2).range (BraidRep.atFactor TL (g + 1) j))
    (hb : ∀ j : Fin (g + 1), M.TurnActs (rimCircle (g + 1) j)
      (BraidRep.atFactor (SL ≪≫ TL ≪≫ SL.symm) (g + 1) j))
    (hc : ∀ j : Fin g, M.TurnActs (gapOval (g + 1) (j + 1)) (BraidRep.atPair J g j)) :
    HasHandleModel τ TL SL J g :=
  ⟨P, M, fun j => ⟨(ha j).twistActs ((exists_isDehnTwist_handleCurves _).1 j).1,
      (hb j).twistActs ((exists_isDehnTwist_handleCurves _).1 j).2⟩,
    fun j => (hc j).twistActs ((exists_isDehnTwist_handleCurves _).2 j)⟩

end FieldTheoryResults.DGGPR

end
