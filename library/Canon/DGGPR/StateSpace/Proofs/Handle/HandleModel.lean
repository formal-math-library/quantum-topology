/-
A handle model on the standard surface from turned fillings.
-/
import Canon.DGGPR.StateSpace.Proofs.Handle.TurnActs

/-!
# The handle model from fillings

The model of coupons on the standard surface is a handle model when, for each of the handle curves,
one diffeomorphism in the classes of its twists fixes the plane of the first site and turns the
classes of the fillings under the finger of the generator as Lyubashenko's operator does.

## Main definitions

* `FieldTheoryResults.DGGPR.HasTurn`: such a diffeomorphism for one curve.

## Main results

* `FieldTheoryResults.DGGPR.hasHandleModel_of_turns`.
-/

open scoped Manifold ContDiff
open BordismB CategoryTheory MonoidalCategory TensorCat Canon Canon.SpinTQFT DGGPR DGGPR.Spanning
  DGGPR.StateSpace
open Canon.StandardSurface (arcCurve rimCircle gapOval)

noncomputable section

universe v

namespace FieldTheoryResults.DGGPR

variable {k : Type v} [Field k] {C : Type (v + 1)} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [BraidedCategory C]
  [RigidCategory C] {L : CobordismLaws C} (τ : (𝟙_ (Cob L) ⟶ 𝟙_ (Cob L)) → k) {g : ℕ} {F : C}
  (i : ∀ X : C, X ⊗ (ᘁX : C) ⟶ F)

/-- A diffeomorphism in the classes of the twists about `γ` fixes the plane of the first site and
turns the classes of the fillings under the finger of `G` as `A`. -/
def HasTurn (G : (isProjective C).FullSubcategory)
    (γ : Set (baseSurface (C := C) g).surface.carrier)
    (A : BraidRep.tensorPow F (g + 1) ≅ BraidRep.tensorPow F (g + 1)) : Prop :=
  ∃ (f : (baseSurface (C := C) g).surface.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯
      (baseSurface (C := C) g).surface.carrier)
    (N : DecoratedCobordism (rowSurface g (Shrink.half true) (fingerRow G.obj))
      (rowSurface g (Shrink.half true) (fingerRow G.obj))) (hN : N.IsAdmissible),
    (baseSurface (C := C) g).surface.orientation.Preserves
      (baseSurface (C := C) g).surface.orientation f ∧
    (∀ s, Surface.IsDehnTwist (baseSurface (C := C) g).surface.orientation ∅ γ s →
      ∃ F : Surface.diffeoGroup (baseSurface (C := C) g).surface.orientation
          (∅ : Set (baseSurface (C := C) g).surface.carrier),
        QuotientGroup.mk F = s ∧ (F : _ ≃ₜ _) = f.toHomeomorph) ∧
    (∀ a, f (((rowSitePair (C := C) g).site false G.obj).plane a) =
      ((rowSitePair (C := C) g).site false G.obj).plane a) ∧
    DecoratedCobordism.IsMappingCylinder
      (S := rowSurface g (Shrink.half true) (fingerRow G.obj))
      (S' := rowSurface g (Shrink.half true) (fingerRow G.obj)) f N ∧
    TurnsClasses (τ := τ) i G
      (Cob.homMk (L := L) (S := ⟨rowSurface g (Shrink.half true) (fingerRow G.obj)⟩)
        (T := ⟨rowSurface g (Shrink.half true) (fingerRow G.obj)⟩) N hN) A.hom

variable {τ i} {w : F ⊗ F ⟶ 𝟙_ C} [IsAlgClosed k]
  (hC : TensorCat.IsFiniteTensorCategory k C) (h1 : Simple (𝟙_ C)) {θ : 𝟭 C ≅ 𝟭 C}
  (hu : IsDistinguishedInvertible (𝟙_ C))
  {t : ∀ P : (isProjective C).FullSubcategory, (P.obj ⟶ P.obj) →ₗ[k] k}
  (ht : ModifiedTrace.IsRightTrace θ (isProjective C) t) (ht0 : t ≠ 0)
  {G : C} (hG₀ : Projective G) (hG : Epi (toRightCoendLeg i G)) (hG1 : 𝟙 G ≠ 0)
  (hw : IsNondegeneratePairing w)
  (hone : ∀ (b : Bool) (A : (isProjective C).FullSubcategory),
    HasClosings (L := L) τ (Shrink.half b) i w t (P := modelBundle A)
      (couponReading k i g (fingerRow A.obj)) (exists_projective_fingerRow A.property))
  (htwo : ∀ A B : (isProjective C).FullSubcategory,
    HasClosings (L := L) τ Shrink.id i w t
      (P := ⟨(modelBundle A).obj ⊗ (modelBundle B).obj,
        (ht.2.1.2 _ (modelBundle B).obj (modelBundle A).property).1⟩)
      (pairReading k i g (fingerRow B.obj) (fingerRow A.obj))
      (exists_projective_pairFingerRow A.obj B.property))
  (hbound : HasRowBounds τ g F) (hcap : HasRowCaps τ g θ)
  [∀ T : Cob L, FiniteDimensional k ((pointedKernel τ).Space T)]
  {obj : DecoratedSurface C → FGModuleCat.{v} k}
  {map : ∀ {S T : DecoratedSurface C} (M : DecoratedCobordism S T),
    M.IsAdmissible → (obj S ⟶ obj T)}
  {μ : ∀ S T : DecoratedSurface C, obj S ⊗ obj T ≅ obj (S.sum T)}
  {u : 𝟙_ (FGModuleCat.{v} k) ≅ obj DecoratedSurface.empty}
  (htq : IsAdmissibleTQFT obj map μ u)
  (e : ∀ T : DecoratedSurface C, (pointedKernel τ).Space (⟨T⟩ : Cob L) ≃ₗ[k] obj T)
  (hnat : ∀ {S T : DecoratedSurface C} (M : DecoratedCobordism S T) (h : M.IsAdmissible) x,
    map M h (e S x) = e T (FillingKernel.map (Cob.homMk (S := (⟨S⟩ : Cob L)) (T := ⟨T⟩) M h) x))

include hC h1 hu ht ht0 hG hG1 hw hone htwo hbound hcap htq e hnat in
/-- **The handle model.** -/
theorem hasHandleModel_of_turns {TL SL : F ≅ F} {J : F ⊗ F ≅ F ⊗ F}
    (ha : ∀ j : Fin (g + 1), HasTurn τ i ⟨G, hG₀⟩ (arcCurve (g + 1) true j.2).range
      (BraidRep.atFactor TL (g + 1) j))
    (hb : ∀ j : Fin (g + 1), HasTurn τ i ⟨G, hG₀⟩ (rimCircle (g + 1) j)
      (BraidRep.atFactor (SL ≪≫ TL ≪≫ SL.symm) (g + 1) j))
    (hc : ∀ j : Fin g, HasTurn τ i ⟨G, hG₀⟩ (gapOval (g + 1) (j + 1))
      (BraidRep.atPair J g j)) :
    HasHandleModel τ TL SL J g := by
  have key : ∀ {γ : Set (baseSurface (C := C) g).surface.carrier}
      {A : BraidRep.tensorPow F (g + 1) ≅ BraidRep.tensorPow F (g + 1)},
      HasTurn τ i ⟨G, hG₀⟩ γ A →
      (handleSiteModel hC h1 hu ht ht0 hG hw hone htwo hbound hG₀ hG1 hcap).TurnActs γ A := by
    rintro γ A ⟨f, N, hN, hf, hcls, hfix, hNf, hturn⟩
    exact turnActs_handleSiteModel hC h1 hu ht ht0 hG hw hone hbound hG₀ htwo hG1 hcap htq e hnat
      f hf hcls hfix hN hNf hturn
  exact hasHandleModel_handleSurface g _ (fun j => key (ha j)) (fun j => key (hb j))
    fun j => key (hc j)

end FieldTheoryResults.DGGPR

end
