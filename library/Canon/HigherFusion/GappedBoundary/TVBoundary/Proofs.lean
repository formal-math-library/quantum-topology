/-
Turaev–Viro theories carry a nonzero topological boundary.
-/
import Canon.HigherFusion.GappedBoundary.Proofs.DoubleLoops.LabelCentre
import Canon.HigherFusion.GappedBoundary.TVBoundary.Proofs.LabelFunctor
import Canon.HigherFusion.GappedBoundary.TuraevViroTheory

/-!
# The Turaev–Viro boundary theorem

For a multifusion category `Φ` the endomorphisms of the regular module category are `Φ`, linearly
and monoidally, and the double loops at `Φ` act on them; the functor to the centre so obtained
returns the labels of the loops, so the value at the bounding circle is the centre.

* `HigherFusion.hasLabelFunctor`: the functor.
* `HigherFusion.exists_nonzero_regularBoundaryTheory_proved`: the theorem.
-/

open CategoryTheory MonoidalCategory Simplicial Opposite HigherCat
  HigherCat.NUpleSimplicialSpace HigherBord
  CobordismProgram TensorCat TensorCat.FinBimodCat
open FusionFieldTheory FusionFieldTheory.Dualizable CobordismLow.DimensionTwo.DualPart
open HigherFusion.ArrowModule
open scoped Bicategory

noncomputable section

namespace HigherFusion

attribute [local instance] loopActionMonoidal ActionAssociator.centreMonoidal

set_option maxHeartbeats 4000000 in
-- the homotopy bicategories of a presentation are unified with the generic ones
/-- **The double loops at a multifusion category map to its centre, returning the labels.** -/
theorem hasLabelFunctor {A : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3} (P : TCPresentation ℂ A)
    (Φ : FinTensorCat.{0, 0, 1} ℂ) [IsMultifusion ℂ Φ.carrier] {B : Type 1} [Category.{0} B]
    [MonoidalCategory B] [BraidedCategory B]
    (LC : GridComparisons (n := 0) (A.obj (1 : ℕ)) (P.obj Φ) B) : HasLabelFunctor P Φ LC := by
  have := Φ.isFiniteAbelian.abelian
  have : Limits.HasFiniteBiproducts Φ.carrier := Abelian.hasFiniteBiproducts
  obtain ⟨X, hX⟩ := exists_generatesByRetracts ℂ Φ.carrier
  obtain ⟨hm, hcoh⟩ := exists_monoidal_regularEnd P hX
  let := hm
  let e := (regularEnd P Φ).asEquivalence
  let : e.functor.Monoidal := hm
  let : e.inverse.Monoidal := e.inverseMonoidal
  have hA := isCompleteNFoldSegal_oneHom P (FinTensorCat.vect ℂ) Φ
  let c := (markedComparisons hA (P.one (vectRegular Φ))).push e.inverse
  obtain ⟨h, hh⟩ := exists_arrowOver (n := 0 + 1) (P.obj (FinTensorCat.vect ℂ)) (P.obj Φ)
    P.complete (P.one (vectRegular Φ))
  refine hasLabelFunctor_of_centre P LC c (fun hφ _ _ _ _ H => map_eq_smul_of_regularEnd P hφ
    c.realize (Functor.associator _ _ _ ≪≫ Functor.isoWhiskerLeft _ e.counitIso ≪≫
      Functor.rightUnitor _) H) h hh fun T b₀ z l hl => ?_
  obtain ⟨il⟩ := hl
  obtain ⟨α, -⟩ := isReadingFactor_markedTransfer (n := 0) (isCompleteNFoldSegal_oneHom P Φ Φ)
    (idPt (P.obj Φ) P.complete) rfl LC.toEndComparisons.toReading
  obtain ⟨k⟩ := nonempty_centre_labelledLoop P hX hcoh LC c (isReadingFactor_push_inverse _ e) h hh
    T b₀ z
  exact ⟨T.centre.mapIso ((α.app l).symm ≪≫
    (loopValue (n := 0) P.complete LC).mapIso il) ≪≫ k⟩

/-! The theorem is read with the arrows of the category structures, as in its statement. -/

attribute [local instance high] CategoryTheory.CategoryStruct.toQuiver

/-- **Turaev–Viro theories carry a nonzero topological boundary.**

Route: Freed and Teleman state this as the converse in Remark 1.24 (6), from the cobordism
hypothesis. Theories and their boundary theories come from the cobordism hypothesis with free
boundary (`cobordism_hypothesis_free_boundary_proved`, through `exists_boundaryTheory_of_arrow`
and `FusEmbedding.exists_isFramedBoundaryTheory_nonzero_regular`), applied to the full
dualizability of `Fus` of Douglas, Schommer-Pries and Snyder
(`isFullyDualizableCategory_fusGamma`). The source quotes the centre as the value at the
bounding circle; here it is computed: the value is the category of double loops at `Φ`
(`FusEmbedding.exists_isCircleValue_isCentreOf`), whose action on the endomorphisms of the regular
module category maps it to the centre (`hasLabelFunctor`), an equivalence as the loops are labelled
by the centre (`exists_labelledLoops`). Departure: a boundary theory is an extension to the
bordisms with free boundary, so the theorem of Johnson-Freyd and Scheimbauer that such extensions
are oplax transformations is not used. -/
theorem exists_nonzero_regularBoundaryTheory_proved :
    ∀ C : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3,
      IsSymmetricMonoidalComplete C → IsNCategory (C.obj (1 : ℕ)) →
      ∀ (E : FusEmbedding C) (Φ : FinTensorCat.{0, 0, 1} ℂ), IsFusionCat Φ →
        (∃ T, E.IsTuraevViroTheory Φ T) ∧
        (∀ T T', E.IsTuraevViroTheory Φ T →
          E.IsTuraevViroTheory Φ T' →
            IsEquivalentObj (symmMonoidalFun (PBordFrGamma 3 3) C) T T') ∧
        ∀ T, E.IsTuraevViroTheory Φ T →
          (∃ (B : Type 1) (_ : Category.{0} B) (_ : Preadditive B) (_ : Linear ℂ B)
              (_ : MonoidalCategory B) (_ : BraidedCategory B),
            E.IsCircleValue T B ∧ IsCentreOf B Φ) ∧
            ∃ Zb : (symmMonoidalFun (freeBoundaryBord 2) C).Obj,
              IsFramedBoundaryTheory Zb T ∧ IsNonzeroBoundaryTheory Zb ∧
                E.IsRegularBoundaryValue Zb Φ :=
  tvBoundary_of_labels fun P Φ hΦ _ _ _ _ c => have := hΦ.1; hasLabelFunctor P Φ c

end HigherFusion

end
