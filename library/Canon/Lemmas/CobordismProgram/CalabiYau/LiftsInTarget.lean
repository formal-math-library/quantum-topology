import Canon.Lemmas.CobordismProgram.CalabiYau.Endpoints
import Canon.Lemmas.CobordismProgram.CalabiYau.ModelTarget

/-!
# Lifts in the target with the 2-morphisms going upwards

In that target all paths are constant and a 2-morphism is determined by its ends.  So every lift
has a value on a disc with a cut circle, the 2-morphism from the composite of the values on the
two arcs to the value on the upper face of the disc; and it is a counit as soon as the cut values
run from the unit through `Z` back to the unit and the upper faces go to the identity.

## Main results

* `CobordismProgram.upTarget.exists_isCutDiscValue`
* `CobordismProgram.upTarget.isCounitLift_of_values`
-/

open CategoryTheory Simplicial Opposite MonoidalCategory HigherCat HigherCat.monotoneSquareHo
  HigherBord Bundle

noncomputable section

namespace CobordismProgram.upTarget

/-- A path in a discrete simplicial set has equal ends. -/
theorem path_ends_eq {S : Type} (γ : Δ[1] ⟶ (discrete.obj S : SSet.{0})) (i : Fin 2) :
    SSet.yonedaEquiv (intervalVertex i ≫ γ) = γ.app (op ⦋1⦌) (SSet.yonedaEquiv (𝟙 Δ[1])) := by
  have h := congrArg (fun t => (ConcreteCategory.hom t) (SSet.yonedaEquiv (𝟙 Δ[1])))
    (γ.naturality (SimplexCategory.const ⦋0⦌ ⦋1⦌ i).op)
  refine Eq.trans ?_ h
  rfl

/-- The paths between single 1-morphisms are constant. -/
theorem path_const (γ : Δ[1] ⟶ (pairLevels (target true) _⦋1⦌) _⦋0⦌) :
    SSet.yonedaEquiv (intervalVertex 0 ≫ γ) = SSet.yonedaEquiv (intervalVertex 1 ≫ γ) :=
  (path_ends_eq (S := MonoidChain (monotoneSquares true 1 0) 1) γ 0).trans
    (path_ends_eq (S := MonoidChain (monotoneSquares true 1 0) 1) γ 1).symm

/-- The arrow of a path of single 1-morphisms is invertible: it is an identity. -/
theorem isIso_pathHoArrow (γ : Δ[1] ⟶ (pairLevels (target true) _⦋1⦌) _⦋0⦌) :
    (pathHoArrow _ γ).IsIso := by
  have e : pathHoArrow _ γ = HoArrow.id (SSet.yonedaEquiv (intervalVertex 0 ≫ γ)) :=
    counitModel.eq_of_ends _ _ rfl (path_const γ).symm
  exact e ▸ HoArrow.isIso_id _

variable {X : Type} [TopologicalSpace X] (E : X → Type) [∀ x, NormedAddCommGroup (E x)]
  [∀ x, InnerProductSpace ℝ (E x)] [TopologicalSpace (TotalSpace (EuclideanSpace ℝ (Fin 2)) E)]
  [FiberBundle (EuclideanSpace ℝ (Fin 2)) E] [VectorBundle ℝ (EuclideanSpace ℝ (Fin 2)) E]
  (hC : IsSymmetricMonoidalComplete (monotoneSquareGamma true))
  (x : (circleLifts E (monotoneSquareGamma true) hC) _⦋0⦌)
  (k : (roundDiscs E : SSet.{0}) _⦋0⦌)
  (T : (((oneDimensional E).obj (1 : ℕ)).obj (op fun _ => ⦋2⦌)) _⦋0⦌)

/-- The value of a lift on a disc, as an edge of 2-morphisms. -/
def discCell : ((pairLevels (target true) _⦋1⦌) _⦋1⦌) _⦋0⦌ :=
  ((target true).map (relabelHigh ⦋1⦌).op).app _
    ((coherentNat.evalAt (F := (Functor.const (Ends × UnitalArrowShape)).obj
        (roundDiscs E : SSet.{0}))
      (G := unitalCellIndex ⋙ Functor.uncurry.obj (monotoneSquareGamma true)) cTop k).app _
        ((circleLifts.family E (monotoneSquareGamma true) hC).app _ x))

/-- **Every lift has a value on a disc with a cut circle**, with the ends of a candidate for a
counit. -/
theorem exists_isCutDiscValue
    (hcut : IsCircleCut E k T) :
    ∃ v, IsCutDiscValue E (monotoneSquareGamma true) hC x k T v ∧
      v.src = (((pairLevels (target true)).δ 1).app (op ⦋0⦌)).app (op ⦋0⦌)
        (cutValue E (monotoneSquareGamma true) hC x T) ∧
      v.tgt = edgeTarget (pairLevels (target true) _⦋1⦌) (discCell E hC x k) := by
  have h₀ := cutPath_source E (monotoneSquareGamma true) hC x T
  have h₁ := circlePath_target E (monotoneSquareGamma true) hC x k T hcut.1
  have h₂ := discEdge_source E (monotoneSquareGamma true) k
    ((circleLifts.family E (monotoneSquareGamma true) hC).app _ x)
  have hJ := congrArg ((target true).map (relabelLow ⦋1⦌).op |>.app (op ⦋0⦌)) h₁
  have hJ' := (yonedaEquiv_pathMap_comp _ _ _).trans (hJ.trans
    (yonedaEquiv_pathMap_comp _ _ _).symm)
  have hsrc : edgeSource (pairLevels (target true) _⦋1⦌) (discCell E hC x k) =
      (((pairLevels (target true)).δ 1).app (op ⦋0⦌)).app (op ⦋0⦌)
        (cutValue E (monotoneSquareGamma true) hC x T) :=
    h₂.trans ((path_const _).trans (hJ'.trans ((path_const _).symm.trans h₀.symm)))
  refine ⟨HoArrow.ofEdge (discCell E hC x k), ?_, hsrc, rfl⟩
  refine ⟨hcut,
    HoArrow.id (edgeSource (pairLevels (target true) _⦋1⦌) (discCell E hC x k)), ?_,
    isComposite_id_left ((HoArrow.src_id _).trans (HoArrow.tgt_id _).symm) (HoArrow.tgt_id _)
      (HoArrow.src_id _).symm rfl⟩
  exact isComposite_id_left ((HoArrow.src_id _).trans (HoArrow.tgt_id _).symm)
    ((HoArrow.tgt_id _).trans h₂)
    ((h₀.symm.trans hsrc.symm).trans (HoArrow.src_id _).symm) hJ'.symm

/-- A lift whose cut values run from the unit through `Z` back to the unit and whose upper faces
are identities is a counit. -/
theorem isCounitLift_of_values
    (ht : ∀ (k : (roundDiscs E : SSet.{0}) _⦋0⦌)
      (T : (((oneDimensional E).obj (1 : ℕ)).obj (op fun _ => ⦋2⦌)) _⦋0⦌), IsCircleCut E k T →
      (∀ a b, (diagram (cutValue E (monotoneSquareGamma true) hC x T)).val a b 0 0 =
        (ZeroLineChain.alternating 2 true false false).val a b) ∧
      ∀ a b, (diagram
        (edgeTarget (pairLevels (target true) _⦋1⦌) (discCell E hC x k))).val a b 0 0 =
        true) :
    IsCounitLift E (monotoneSquareGamma true) hC x := by
  intro k T hcut
  obtain ⟨v, hv, hs, hv'⟩ := exists_isCutDiscValue E hC x k T hcut
  obtain ⟨h₁, h₂⟩ := ht k T hcut
  exact ⟨v, HoArrow.id v.tgt, v, hv, HoArrow.isIso_id _,
    isComposite_id_right ((HoArrow.src_id _).trans (HoArrow.tgt_id _).symm) (HoArrow.src_id _).symm
      rfl (HoArrow.tgt_id _).symm,
    isCounitArrow h₁ (hC.2 (1 : ℕ)) hs fun a b => by rw [hv']; exact h₂ a b⟩

end CobordismProgram.upTarget
