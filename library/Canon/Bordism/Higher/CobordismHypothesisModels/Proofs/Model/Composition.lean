import Canon.Bordism.Higher.CobordismHypothesisModels.Proofs.Assembly
import Canon.Bordism.Higher.CobordismHypothesisModels.Proofs.Comparison.Model
import Canon.Bordism.Higher.CobordismHypothesisModels.Proofs.Model.Setting
import Canon.Bordism.Higher.CobordismHypothesisModels.Proofs.Rectification.SpecialObjects

/-!
# Evaluation in a model is a weak equivalence onto the fully dualizable objects

In a model of (∞,n)-categories a symmetric monoidal object has a rectification by a symmetric
monoidal complete n-fold Segal space, whose spaces of functors and of objects compare with those of
the object compatibly with evaluation.  So a weak equivalence onto the fully dualizable objects of
every symmetric monoidal complete n-fold Segal space gives one in the model.

## Main results

* `CobordismGeneral.Models.exists_weakEquivalence_fullyDualizableSpace`
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonoidalClosed Simplicial Opposite
open HigherCat HigherCat.SymmMonoidalObject HigherCat.InftyNCat
open CobordismGeneral.Localisation SSet.Truncated

namespace CobordismGeneral.Models

/-- An isomorphism of the homotopy category of a quasicategory is the class of an invertible
edge. -/
theorem exists_invertible_edge_of_iso {X : SSet.{u + 1}} [SSet.Quasicategory X] {x y : X _⦋0⦌}
    (i : HomotopyCategory.mk (V := (SSet.truncation 2).obj X) x ≅ HomotopyCategory.mk y) :
    ∃ e : SSet.Edge x y,
      X.IsInvertibleEdge e.edge ∧ HomotopyCategory.homMk e.toTruncated = i.hom := by
  obtain ⟨e, he⟩ := InfinityCat.TwoCells.exists_homMk_eq i.hom
  exact ⟨e, (SSet.isInvertibleEdge_iff_isIso_homMk e).2 (he ▸ inferInstance), he⟩

/-- A symmetric monoidal object of a model has a rectification with an injectively fibrant
diagram. -/
theorem exists_fibrant_rectification {n : ℕ} {C : SSet.{u + 1}} [SSet.Quasicategory C]
    {L : nerve (InftyNCat.{u} n) ⟶ C}
    (hL : SSet.IsLocalizationAt
      (fun t => levelwiseWeakEquivalences n (t : ComposableArrows (InftyNCat.{u} n) 1).hom) L)
    (D : SymmMonoidalObject C) :
    ∃ D₀ : SegalGamma ⥤ InftyNCat.{u} n, Canon.IsInjectivelyFibrant ((gammaValue n).obj D₀) ∧
      IsSymmetricMonoidalComplete (D₀ ⋙ ObjectProperty.ι _) ∧
        Nonempty ((diagramFunctor SegalGamma L).obj D₀ ≅
          HomotopyCategory.mk (SSet.diagramVertex D.diagram)) := by
  have := isLocalization_diagramFunctor_inftyNCat hL SegalGamma
  have hU : IsKanSaturated (gammaValue.{u} n) := (isKanSaturated_inftyNCat n).index
  obtain ⟨D₁, -, ⟨i⟩⟩ := exists_rectification hL D
  have hw : (levelwiseWeakEquivalences.{u} n).functorCategory SegalGamma
      (toReplacement hU D₁) := by
    rw [← diagramEquivalences_inftyNCat, ← diagramEquivalences_index]
    exact toReplacement_mem hU D₁
  have := Localization.inverts (diagramFunctor SegalGamma L) _ _ hw
  let X := (FibrantObj.replace hU).obj D₁
  let i' := (asIso ((diagramFunctor SegalGamma L).map (toReplacement hU D₁))).symm ≪≫ i
  exact ⟨X.obj, X.fibrant, isSymmetricMonoidalComplete_of_iso hL D X.obj i', ⟨i'⟩⟩

/-- The core of the value at `⟨1⟩` of a rectification is a Kan complex. -/
theorem kanComplex_ulift_core {n : ℕ} (D₀ : SegalGamma ⥤ InftyNCat.{u} n) :
    SSet.KanComplex
      (SSet.uliftFunctor.{u + 1, u}.obj (((D₀ ⋙ ObjectProperty.ι _).obj (1 : ℕ)).core)) :=
  have : SSet.KanComplex (((D₀ ⋙ ObjectProperty.ι _).obj (1 : ℕ)).core) :=
    (D₀.obj (1 : ℕ)).property.2.1 _
  (SSet.Ulift.kanComplex_iff _).2 this

/-- Evaluation in a model is a weak equivalence onto the fully dualizable objects when it is one
into every symmetric monoidal complete n-fold Segal space. -/
theorem exists_weakEquivalence_fullyDualizableSpace {n : ℕ} {C : SSet.{u + 1}}
    {L : nerve (InftyNCat.{u} n) ⟶ C} (hM : IsModel L)
    (D : SymmMonoidalObject C) {B : SegalGamma ⥤ InftyNCat.{u} n} {b : (B.obj (1 : ℕ)).obj.Obj}
    (hB : IsSymmetricMonoidalComplete (B ⋙ ObjectProperty.ι _))
    (hb : IsFullyDualizable (B ⋙ ObjectProperty.ι _) b)
    (hrefl : ∀ (A R : SegalGamma ⥤ InftyNCat.{u} n) (s : A ⟶ R),
      (∀ p, levelwiseWeakEquivalences.{u} n (s.app p)) →
        IsSymmetricMonoidalComplete (A ⋙ ObjectProperty.ι _) →
        ∀ (x : (A.obj (1 : ℕ)).obj.Obj) (y : (R.obj (1 : ℕ)).obj.Obj),
          SSet.π₀.mk (X := (R.obj (1 : ℕ)).obj.obj (op (zeroIndex n)))
              (((s.app (1 : ℕ)).hom.app (op (zeroIndex n))).app (op ⦋0⦌) x) = SSet.π₀.mk y →
            IsFullyDualizable (R ⋙ ObjectProperty.ι _) y →
              IsFullyDualizable (A ⋙ ObjectProperty.ι _) x)
    (hCH : ∀ (D₀ : SegalGamma ⥤ InftyNCat.{u} n)
      (hD₀ : IsSymmetricMonoidalComplete (D₀ ⋙ ObjectProperty.ι _)),
      ∃ ψ : (symmMonoidalFun (B ⋙ ObjectProperty.ι _) (D₀ ⋙ ObjectProperty.ι _)).core ⟶
          (fullyDualizableCore (D₀ ⋙ ObjectProperty.ι _) hD₀ : SSet.{u}),
        ψ ≫ (fullyDualizableCore (D₀ ⋙ ObjectProperty.ι _) hD₀).ι =
            symmMonoidalFun.evalObj (A := B ⋙ ObjectProperty.ι _) (D₀ ⋙ ObjectProperty.ι _) b ∧
          IsWeakEquivalence ψ)
    (φ : funSpace L hM B D ⟶ objectSpace L D) (hφ : IsEvaluation L hM B D b φ) :
    ∃ ψ : funSpace L hM B D ⟶ (fullyDualizableSpace L hM D : SSet),
      ψ ≫ (fullyDualizableSpace L hM D).ι = φ ∧ IsWeakEquivalence ψ := by
  have := quasicategory_of_isModel hM
  have hL := isLocalizationAt_of_isModel hM
  have := isLocalization_diagramFunctor_inftyNCat hL SegalGamma
  obtain ⟨D₀, hf, hD₀, ⟨i⟩⟩ := exists_fibrant_rectification hL D
  obtain ⟨η, hη, -⟩ := exists_invertible_edge_of_iso i
  obtain ⟨c₁, c₂, hc₁, hc₂, hclass, h⟩ := exists_comparison_of_rectification hL D B b D₀ hf η hη
  obtain ⟨ψ₀, hψ₀, hW⟩ := hCH D₀ hD₀
  have := kanComplex_ulift_core D₀
  exact exists_weakEquivalence_fullyDualizableSpace_of_comparison η hrefl hD₀ hη c₂ hc₂ hclass
    hB hb hφ (SatakeTheory.AnimatedEquivalence.isWeakEquivalence_uliftFunctor_map hW) hc₁
      (by rw [hψ₀]; exact h φ hφ)

end CobordismGeneral.Models
