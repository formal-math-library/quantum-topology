/-
Covariance of the correlators of oriented world sheets: statement.
-/
import Canon.DefectTQFT.FRS.Correlator
import Canon.DefectTQFT.FRS.Isotopy
import Canon.TensorCat.FRS.SpecialFrobenius
import Canon.TensorCat.ModularTensorCategory

/-!
# Covariance of oriented correlators

* `FurtherTheorems.FRSCovariance.covariance_correlator`: a class `[f]` of isomorphisms from `X` to `Y`
  induces one linear map of the state spaces of the doubles, and this map carries the correlator of
  `X` to the correlator of `Y`.
-/

open CategoryTheory MonoidalCategory MonObj ComonObj DefectTQFT DefectTQFT.FRS TensorCat

namespace FurtherTheorems.FRSCovariance

/-- **Covariance of oriented correlators.** Let `C` be a modular tensor category over `ℂ`, with a
square root `D` of its dimension, and `A` a special symmetric Frobenius algebra in it, normalised
by `m ∘ Δ = id`.  The Reshetikhin–Turaev theory of `C` exists; let `Z` be that theory.  Every
oriented world sheet `X` has a double, and the space of every double of `X` holds exactly one
correlator `C(X)`.

Let `X` and `Y` be oriented world sheets and `[f]` the class of an orientation-preserving
isomorphism `f` from `X` to `Y`.  Exactly one linear map `f̂_♯` from the space of the double of `X`
to the space of the double of `Y` is the operator, in the sense of `DefectTQFT.IsCylinderOperator`,
of the lift `f̂` to the doubles (`DefectTQFT.FRS.Double.IsLift`) of a representative of `[f]`, and
`f̂_♯ (C(X)) = C(Y)`.

Catalogue: qt-thm-w-part-frs-tft-rcft-correlators-1
Convention: smooth isotopy for homotopy in `[f]`; the operator of a lift is the value of its mapping cylinder, which needs the rays of the framings kept, as they are by the lifts of some representatives of each class. -/
theorem covariance_correlator {C : Type 1} [Category.{0} C] [Preadditive C] [Linear ℂ C]
    [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear ℂ C] [BraidedCategory C]
    [RigidCategory C] {θ : 𝟭 C ≅ 𝟭 C} (hθ : IsModularTensorCategory ℂ θ) {D : ℂ}
    (hD : D ^ 2 = premodularDim ℂ θ) {A : C} [FrobeniusObj A]
    (hA : IsSpecialSymmetricFrobenius ℂ θ A) (hmΔ : Δ[A] ≫ μ[A] = 𝟙 A) :
    Nonempty (RTTheory ℂ θ D) ∧ ∀ Z : RTTheory ℂ θ D,
      (∀ X : WorldSheet ℂ A, Nonempty (Double X) ∧ ∀ Xd : Double X, ∃! x, IsCorrelator Z Xd x) ∧
      ∀ (X Y : WorldSheet ℂ A) (Xd : Double X) (Yd : Double Y) (f : WorldSheet.Iso X Y),
        ∃ φ : Z.obj Xd.surface ⟶ Z.obj Yd.surface,
          (∀ ψ : Z.obj Xd.surface ⟶ Z.obj Yd.surface, (∃ f₁ g, f.IsIsotopic f₁ ∧
            Xd.IsLift Yd f₁ g ∧ IsCylinderOperator Z.map g ψ) ↔ ψ = φ) ∧
          ∀ x y, IsCorrelator Z Xd x → IsCorrelator Z Yd y → φ x = y :=
  sorry

end FurtherTheorems.FRSCovariance
