/-
The inverse of the quasi-equivalence between open theories and Calabi–Yau categories.
-/
import Canon.ChainFactorization.TCFT.AssociatedCalabiYau

/-!
# The inverse of the quasi-equivalence of open theories and Calabi–Yau categories

A functor with an inverse up to quasi-isomorphism determines it up to quasi-isomorphism.  The
inverses of the functor from open theories to unital extended Calabi–Yau categories are therefore
the functors quasi-isomorphic to the one that builds a theory from the operations of a category,
whichever of them the quasi-equivalence carries.

## Main results

* `ChainFactorization.areHomotopyInverse_iff_quasiIsomorphic`: the inverses of a functor are the
  functors quasi-isomorphic to one of them.
* `ChainFactorization.areHomotopyInverse_openTCFTToCalabiYau_iff`: the inverses of
  `openTCFTToCalabiYau` are the functors quasi-isomorphic to `calabiYauToOpenTCFT`, and its own
  inverse is one of them.
-/

universe v₁ v₂ v₃ v₄ u₁ u₂ u₃ u₄ u

noncomputable section

namespace ChainFactorization

open CategoryTheory

section General

variable {B : Type u₁} [Category.{v₁} B] {C : Type u₂} [Category.{v₂} C] {D : Type u₃}
  [Category.{v₃} D] {E : Type u₄} [Category.{v₄} E] {W₀ : MorphismProperty B}
  {W₁ : MorphismProperty C} {W₂ : MorphismProperty D} {W₃ : MorphismProperty E}

/-- Quasi-isomorphic functors stay so between exact functors. -/
theorem quasiIsomorphic_comp {F G : C ⥤ D} (h : Functor.QuasiIsomorphic W₁ W₂ F G) {H : B ⥤ C}
    (hH : H.IsHomotopical W₀ W₁) {K : D ⥤ E} (hK : K.IsHomotopical W₂ W₃) :
    Functor.QuasiIsomorphic W₀ W₃ (H ⋙ F ⋙ K) (H ⋙ G ⋙ K) := by
  induction h with
  | rel F G h =>
    obtain ⟨hF, hG, α, hα⟩ := h
    exact .rel _ _ ⟨fun _ _ _ hφ => hK _ (hF _ (hH _ hφ)), fun _ _ _ hφ => hK _ (hG _ (hH _ hφ)),
      H.whiskerLeft (Functor.whiskerRight α K), fun X => hK _ (hα (H.obj X))⟩
  | refl => exact .refl _
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih ih' => exact ih.trans _ _ _ ih'

/-- Of two quasi-isomorphic functors one is exact when the other is. -/
theorem isHomotopical_iff_of_quasiIsomorphic {F G : C ⥤ D}
    (h : Functor.QuasiIsomorphic W₁ W₂ F G) :
    F.IsHomotopical W₁ W₂ ↔ G.IsHomotopical W₁ W₂ := by
  induction h with
  | rel F G h => exact iff_of_true h.1 h.2.1
  | refl => exact Iff.rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih ih' => exact ih.trans ih'

/-- The inverses of a functor up to quasi-isomorphism are the functors quasi-isomorphic to one of
them. -/
theorem areHomotopyInverse_iff_quasiIsomorphic {F : C ⥤ D} {G G' : D ⥤ C}
    (h : AreHomotopyInverse W₁ W₂ F G) :
    AreHomotopyInverse W₁ W₂ F G' ↔ Functor.QuasiIsomorphic W₂ W₁ G G' := by
  obtain ⟨hF, hG, h₁, h₂⟩ := h
  constructor
  · rintro ⟨-, hG', h₁', h₂'⟩
    exact (quasiIsomorphic_comp (W₀ := W₂) (H := 𝟭 D) h₁' (fun _ _ _ hf => hf) hG).symm.trans _ _ _
      (quasiIsomorphic_comp (W₃ := W₁) (K := 𝟭 C) h₂ hG' fun _ _ _ hf => hf)
  · intro h'
    have hG' := (isHomotopical_iff_of_quasiIsomorphic h').1 hG
    exact ⟨hF, hG', (quasiIsomorphic_comp (W₀ := W₂) (H := 𝟭 D) h' (fun _ _ _ hf => hf) hF).symm.trans
      _ _ _ h₁, (quasiIsomorphic_comp (W₃ := W₁) (K := 𝟭 C) h' hF fun _ _ _ hf => hf).symm.trans
      _ _ _ h₂⟩

end General

variable (K : Type u) [Field K] [CharZero K] (d : ℤ) (L : Type u)

/-- A functor is inverse to `openTCFTToCalabiYau` up to quasi-isomorphism exactly when it is
quasi-isomorphic to the functor that builds an open theory from the operations of a category; the
inverse that the quasi-equivalence carries is one of these functors. -/
theorem areHomotopyInverse_openTCFTToCalabiYau_iff :
    (∀ G : UnitalExtendedCalabiYau.{u, u, u} K L d ⥤ OpenTCFT K d L,
      AreHomotopyInverse (theoryQuasiIso K (Open K d L)) UnitalExtendedCalabiYau.quasiIso
        (openTCFTToCalabiYau K d L) G ↔
      Functor.QuasiIsomorphic UnitalExtendedCalabiYau.quasiIso (theoryQuasiIso K (Open K d L))
        (calabiYauToOpenTCFT K d L) G) ∧
    Functor.QuasiIsomorphic UnitalExtendedCalabiYau.quasiIso (theoryQuasiIso K (Open K d L))
      (calabiYauToOpenTCFT K d L) (openTCFTToCalabiYau K d L).inverse := by
  have h : ∀ G : UnitalExtendedCalabiYau.{u, u, u} K L d ⥤ OpenTCFT K d L,
      AreHomotopyInverse (theoryQuasiIso K (Open K d L)) UnitalExtendedCalabiYau.quasiIso
        (openTCFTToCalabiYau K d L) G ↔ Functor.QuasiIsomorphic UnitalExtendedCalabiYau.quasiIso
          (theoryQuasiIso K (Open K d L)) (calabiYauToOpenTCFT K d L) G := fun G =>
    areHomotopyInverse_iff_quasiIsomorphic (areHomotopyInverse_extendedCategory K d L)
  exact ⟨h, (h _).1 (openTCFTToCalabiYau K d L).areHomotopyInverse⟩

end ChainFactorization

end
