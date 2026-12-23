import Canon.Lemmas.CategoryTheory.Functor.LeftDeformation
import Mathlib.CategoryTheory.Localization.Prod

/-!
# Left derived functors in two variables

Functorial zigzags `R K ⟶ S K ⟵ K` of morphisms in `W` resolve pairs of objects.  So a functor of
two variables on the localization at `W` is a left derived functor of `F` as soon as it agrees with
`F` on pairs of resolutions and `F` inverts the pairs of maps of the zigzags that start at
arbitrary objects `K` or end at resolutions.

## Main results

* `MainEquivalence.DerivedTransport.exists_isLeftDerivedFunctor_prod`
-/

universe v₁ v₂ v₃ u₁ u₂ u₃

open CategoryTheory

namespace MainEquivalence.DerivedTransport

variable {C : Type u₁} [Category.{v₁} C] {D : Type u₂} [Category.{v₂} D] {H : Type u₃}
  [Category.{v₃} H] {L : C ⥤ D} {W : MorphismProperty C} [L.IsLocalization W]
  [W.ContainsIdentities] {R S : C ⥤ C}

/-- **Left derived functors in two variables from functorial zigzag resolutions.** -/
theorem exists_isLeftDerivedFunctor_prod (r : R ⟶ S) (t : 𝟭 C ⟶ S) (hr : ∀ K, W (r.app K))
    (ht : ∀ K, W (t.app K)) {F : C × C ⥤ H} {T : D × D ⥤ H}
    (hFt : ∀ K K', IsIso (F.map (X := (K, K')) (Y := (S.obj K, S.obj K')) (t.app K, t.app K')))
    (hFr : ∀ K K', IsIso (F.map (X := (R.obj (R.obj K), R.obj (R.obj K')))
      (Y := (S.obj (R.obj K), S.obj (R.obj K'))) (r.app (R.obj K), r.app (R.obj K'))))
    (b : R.prod R ⋙ L.prod L ⋙ T ≅ R.prod R ⋙ F) :
    ∃ α : L.prod L ⋙ T ⟶ F, T.IsLeftDerivedFunctor α (W.prod W) := by
  have hLr (K : C) : IsIso ((Functor.whiskerRight r L).app K) := Localization.inverts L W _ (hr K)
  have hLt (K : C) : IsIso ((Functor.whiskerRight t L).app K) := Localization.inverts L W _ (ht K)
  have := NatIso.isIso_of_isIso_app (Functor.whiskerRight r L)
  have := NatIso.isIso_of_isIso_app (Functor.whiskerRight t L)
  let z : L ≅ R ⋙ L :=
    L.leftUnitor.symm ≪≫ asIso (Functor.whiskerRight t L) ≪≫ (asIso (Functor.whiskerRight r L)).symm
  let r₂ : R.prod R ⟶ S.prod S := NatTrans.prod r r
  let t₂ : 𝟭 (C × C) ⟶ S.prod S :=
    { app := fun K ↦ (t.app K.1, t.app K.2)
      naturality := fun _ _ φ ↦ Prod.ext (t.naturality φ.1) (t.naturality φ.2) }
  have hF (K : C × C) : IsIso (F.map (t₂.app K)) := hFt K.1 K.2
  let : Localization.Lifting (L.prod L) (W.prod W) (R.prod R ⋙ F) T :=
    ⟨Functor.isoWhiskerRight (NatIso.prod z z) T ≪≫ b⟩
  exact ⟨Functor.zigzagCounit (W.prod W) r₂ t₂ T,
    Functor.isLeftDerivedFunctor_of_zigzag _ r₂ t₂ (fun K ↦ ⟨hr K.1, hr K.2⟩)
      (fun K ↦ ⟨ht K.1, ht K.2⟩) hF
      fun K ↦ Functor.isIso_zigzagCounit_app (W.prod W) r₂ t₂ T _ (hFr K.1 K.2)⟩

end MainEquivalence.DerivedTransport
