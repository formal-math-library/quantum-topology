import Canon.CobordismLow.FramedBicategory.Proofs.Algebra.States.ClosedColours
import Canon.CobordismLow.FramedBicategory.Proofs.Algebra.States.Turn
import Canon.CobordismLow.FramedBicategory.Proofs.FreeModel
import Canon.CobordismLow.FramedBicategory.Proofs.Geometry.Faithful.ModelFaithful
import Canon.CobordismLow.FramedBicategory.Statements

/-!
# The framed cobordism hypothesis in dimension two: proof

The framed model makes the free symmetric monoidal bicategory on a fully dual pair equivalent to
the framed bordism bicategory, and homomorphisms out of that free bicategory are classified by
the fully dualizable objects of the target.

## Main results

* `CobordismLow.framedBord_cobordismHypothesis_proved`: the theorem.
-/

universe w v u

open CategoryTheory CategoryTheory.Bicategory

namespace CobordismLow

open FreeFramed (universalData)

/-- **The framed cobordism hypothesis in dimension two, for bicategories.**

Route: as in Pstrągowski's reduction, the theorem is transported from the free symmetric monoidal
bicategory on a fully dual pair to the framed bordisms along an equivalence preserving the positive
point (`FreeFramed.exists_isEquivalence_evaluationToCore`). His coherence theorem for fully
dualizable objects and the cofibrancy theorem he cites are replaced by
`FreeFramed.classifiesFullyDualizable`, which constructs homomorphisms, transformations and
modifications on the generators, an object being completed to the generating data by
`exists_cusps_and_adjoints`. His Lemma 5.13, that disc-shaped cells have at most one framing, is
used here as `FramedTwoCell.eq_id_of_oriented`; from it come the coherence of the dual pair of
points of his Remark 5.16 (`FramedModel.eq_id_coev`) and the two adjunctions of Remark 5.19
(`FramedModel.adjRight`, `FramedModel.adjLeft`), which make up `FramedModel.model`.

Departure: no presentation of the bordisms by framed planar diagrams and no semistrict string
diagrams are used, so there is no larger presentation to retract as in his Theorem 8.2.
`FramedModel.isEquivalence_evalHomomorphism_of_shuffles` is proved directly, by the criterion
`FreeFramed.isEquivalence_of_unit_representatives`, which duality reduces to objects, 1-morphisms
out of the empty manifold and cells out of the empty bordism. In place of his Lemma 8.6, every
object is a sum of points up to equivalence (`FramedModel.exists_areEquivalentObjects_eval`),
1-morphisms are reached by cutting curves into elbows and turned lines
(`FramedModel.exists_map_iso`), and cells by cutting surfaces into discs, saddles, braidings and
rotations (`FramedModel.surjective_map₂_listHom`). In place of his Lemma 8.5, evaluation is
injective since closed cells are values of forests of the operations on circles
(`FreeFramed.exists_forest_free`), which the framings of surfaces separate
(`FramedModel.bijective_map₂_listHom_of_forests`). In place of his Lemma 8.3, on Morse round twists,
the laws of full rotation and of handles that this uses (`FreeFramed.rotate_universalData_full`,
`FreeFramed.turn_universalData`) are derived in the free pair from the fact that pastings of cusps
with distinct colours act on plain circles by shuffles
(`FreeFramed.exists_shuffle_eval₂_colourModel`). -/
theorem framedBord_cobordismHypothesis_proved (M : SymMonBicat.{w, v, u}) :
    ∃ hx : framedBord.monoidal.IsFullyDualizableObject FramedPoints.positive,
      (∀ Z : SymmetricMonoidalHomomorphism framedBord M,
        M.monoidal.IsFullyDualizableObject
          ((evaluation framedBord M FramedPoints.positive).obj Z)) ∧
      (∀ ⦃Z Z' : SymmetricMonoidalHomomorphism framedBord M⦄ (θ : Z ⟶ Z'),
        ∃ e : Bicategory.Equivalence _ _,
          e.hom = (evaluation framedBord M FramedPoints.positive).map θ) ∧
      (∀ ⦃Z Z' : SymmetricMonoidalHomomorphism framedBord M⦄ ⦃θ θ' : Z ⟶ Z'⦄ (m : θ ⟶ θ'),
        IsIso ((evaluation framedBord M FramedPoints.positive).map₂ m)) ∧
      (evaluationToCore framedBord M FramedPoints.positive hx).IsEquivalence :=
  have hC := fun (ι : Type) [Fintype ι] kind g hg hn k θ ↦
    FreeFramed.exists_shuffle_eval₂_colourModel (ι := ι) kind universalData g hg hn k θ
  let ⟨hx, h⟩ := FreeFramed.exists_isEquivalence_evaluationToCore (B := framedBord)
    (I := FramedModel.model)
    (FramedModel.isEquivalence_evalHomomorphism_of_shuffles hC (FreeFramed.turn_universalData hC))
    ⟨Bicategory.Equivalence.id _⟩ M
  ⟨hx, fun Z ↦ Z.isFullyDualizableObject_obj hx,
    fun _ _ θ ↦
      let ⟨_, ⟨η⟩, ⟨ε⟩⟩ := SymmetricMonoidalTransformation.isEquivalence_app θ hx
      ⟨Bicategory.Equivalence.mkOfAdjointifyCounit η ε, rfl⟩,
    fun _ _ _ _ m ↦ SymmetricMonoidalTransformation.Modification.isIso_app m hx, h⟩

end CobordismLow
