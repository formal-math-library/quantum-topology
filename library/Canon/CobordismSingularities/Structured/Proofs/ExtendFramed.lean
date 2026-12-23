import Canon.CobordismSingularities.Structured.Statements
import Canon.CobordismSingularities.Structured.Proofs.Extend.Cone
import Canon.CobordismSingularities.Structured.Proofs.Extend.Stage.Chain
import Canon.CobordismSingularities.Structured.Proofs.Extend.Stage.Step
import Canon.Lemmas.HigherCat.WeakEquivalence

/-!
# Structured singular bordisms over discrete trivial data are the framed ones

The map that gives a framed bordism the product walls is, at every value and multi-index, the
isomorphism onto the bordisms with straight walls followed by their inclusion, and these are a
deformation of all bordisms of the datum: wall by wall the identifications are straightened.
-/

open CategoryTheory Simplicial Opposite HigherBord HigherCat

namespace CobordismSingularities

/-- The map that gives a framed bordism product walls is a weak equivalence at every value and
multi-index. -/
theorem SingularityDatum.isWeakEquivalence_toStructuredBord {n k : ℕ} (X : SingularityDatum n k)
    (m : SegalGamma) (K : (Fin n → SimplexCategory)ᵒᵖ) :
    IsWeakEquivalence (((X.toStructuredBord).app m).app K) :=
  Extend.isWeakEquivalence_of_straight X.toShape X.length_le X.isLink m K _
    (fun _ _ => ⟨⟨rfl, rfl⟩, fun _ _ _ _ => rfl⟩)
    (Extend.isWeakEquivalence_straightSub_ι X.toShape m K
      (fun i => Extend.isWeakEquivalence_nextSub_ι X.isLink X.length_le m K i) le_rfl)

attribute [local instance 1100] CategoryTheory.CategoryStruct.toQuiver in
/-- Proof of `CobordismSingularities.exists_levelwise_weakEquivalence_toStructured`.

Route: the source regards a framed singularity datum as the case of discrete spaces of labels with
trivial bundles, without proof. Here the map is `SingularityDatum.toStructuredBord`; its image is
the bordisms with straight walls (`Extend.isWeakEquivalence_of_straight`), a deformation of all:
at each codimension the collars are flattened and the identifications straightened
(`Extend.isWeakEquivalence_nextSub_ι`, `Extend.isWeakEquivalence_straightSub_ι`). The squares with
shorter data are `toStructured_below` and `inclusion_toStructuredBord`, which commute, the cones
`sendsConesToCones_toStructuredBord`. Departure: one map stands for the
identification, as the span with the identity as its other leg. -/
theorem exists_levelwise_weakEquivalence_toStructured_proved (n : ℕ) :
    ∃ (W : ∀ k : ℕ, SingularityDatum n k → (SegalGamma ⥤ NUpleSimplicialSpace.{0} n))
      (f : ∀ (k : ℕ) (X : SingularityDatum n k), W k X ⟶ X.bord)
      (g : ∀ (k : ℕ) (X : SingularityDatum n k), W k X ⟶ X.toStructured.bord),
      (∀ (k : ℕ) (X : SingularityDatum n k) (m : SegalGamma)
        (K : (Fin n → SimplexCategory)ᵒᵖ), IsWeakEquivalence (((f k X).app m).app K) ∧
          IsWeakEquivalence (((g k X).app m).app K)) ∧
      ∀ (k : ℕ) (X : SingularityDatum n (k + 1)),
        X.below.toStructured = X.toStructured.below ∧
        (∃ h : W k X.below ⟶ W (k + 1) X,
          AreNaturallyHomotopic (Functor.uncurry.map (h ≫ f (k + 1) X))
            (Functor.uncurry.map (f k X.below ≫ X.inclusion)) ∧
          AreNaturallyHomotopic (Functor.uncurry.map (h ≫ g (k + 1) X))
            (Functor.uncurry.map (g k X.below ≫ X.toStructured.inclusion))) ∧
        SendsConesToCones X (f (k + 1) X) (g (k + 1) X) :=
  ⟨fun _ X => X.bord, fun _ X => 𝟙 X.bord, fun _ X => X.toStructuredBord,
    fun _ X m K => ⟨isWeakEquivalence_id _, X.isWeakEquivalence_toStructuredBord m K⟩,
    fun _ X => ⟨X.toStructured_below,
      ⟨X.inclusion, (Category.comp_id X.inclusion).trans (Category.id_comp X.inclusion).symm ▸
          Relation.EqvGen.refl _,
        X.inclusion_toStructuredBord ▸ Relation.EqvGen.refl _⟩,
      X.sendsConesToCones_toStructuredBord⟩⟩

end CobordismSingularities
