/-
The derived extension of open theories to open–closed theories, from free presentations.
-/
import Canon.ChainFactorization.OpenCategory.Inclusion
import Canon.Lemmas.ChainFactorization.AnnulusFreeness.HomPresentation
import Canon.Lemmas.ChainFactorization.AnnulusFreeness.Splitting
import Canon.Lemmas.ChainFactorization.DerivedExtension.BarFlat
import Canon.Lemmas.ChainFactorization.DerivedExtension.FullInclusion
import Canon.Lemmas.ChainFactorization.DerivedExtension.OpenSymmetry

/-!
# Push-forward along the inclusion of open surfaces

Over a field of characteristic zero, field theories on `O^d_Λ` have derived push-forwards to
`OC^d_Λ` and every one is homotopy initial.

* `openSplitting`: the inclusion splits.
* `exists_isHomotopyInitial_openInclusion`: the theorem.
-/

universe u

noncomputable section

namespace ChainFactorization.DerivedExtension

open CategoryTheory ChainDGCategory DGSymmetricMonoidalCategory AnnulusFreeness

section

variable (K : Type u) [Field K] [CharZero K] (d : ℤ) (L : Type u)

/-- The comparison maps of the inclusion of open surfaces are invertible. -/
def openSplitting : Splitting (openInclusion K d L) :=
  fullSplitting.{u} _ OpenClosed.hasNoClosed_tensorObj

/-- The inclusion of open surfaces is fully faithful. -/
theorem bijective_map_openInclusion (a a' : Open K d L) :
    Function.Bijective ((openInclusion K d L).map : (a ⟶ a') → _) :=
  bijective_map_fullInclusion.{u} _ OpenClosed.hasNoClosed_tensorObj a a'

end

variable {K : Type u} [Field K] [CharZero K] {d : ℤ} {L : Type u}

/-- **Homotopy universality of the derived open–closed extension.** -/
theorem exists_isHomotopyInitial_openInclusion
    (Φ : FieldTheory.{u, u, u, u} K (Open K d L)) :
    (∃ (P : LeftModule.{u, u, u, u} K (Open K d L)) (p : P ⟶ Φ.obj)
      (E : LeftModule.{u, u, u, u} K (OpenClosed K d L))
      (η : P ⟶ (restrict (openInclusion K d L)).obj E),
      IsDerivedPushforward (openInclusion K d L) p E η) ∧
    ∀ (P : LeftModule.{u, u, u, u} K (Open K d L)) (p : P ⟶ Φ.obj)
      (E : LeftModule.{u, u, u, u} K (OpenClosed K d L))
      (η : P ⟶ (restrict (openInclusion K d L)).obj E),
      IsDerivedPushforward (openInclusion K d L) p E η →
      ∃ (hP : IsHSplit P) (hE : IsHSplit E)
        (hp : quasiIso p), quasiIso η ∧
        IsHomotopyInitial (f := openInclusion K d L) (hf := isHSplit_openInclusion K d L)
          (Y := (theoryQuasiIso K (OpenClosed K d L)).Q.obj ⟨E, hE⟩)
          ((Localization.isoOfHom (theoryQuasiIso K (Open K d L)).Q (theoryQuasiIso K (Open K d L))
              (ObjectProperty.homMk p : ⟨P, hP⟩ ⟶ Φ) hp).inv ≫
            (theoryQuasiIso K (Open K d L)).Q.map (ObjectProperty.homMk η : ⟨P, hP⟩ ⟶
              (restrictTheory (openInclusion K d L) (isHSplit_openInclusion K d L)).obj ⟨E, hE⟩)) :=
  exists_isHomotopyInitial (openSplitting K d L)
    (fun P _ hP => isHSplit_inducedModule (openNormalForm (openSplitting K d L)) P hP)
    (barFlatResolution K (Open K d L)) (isHSplit_openInclusion K d L)
    (bijective_map_openInclusion K d L) Φ

end ChainFactorization.DerivedExtension
