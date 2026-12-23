/-
Marked factorization homology with a pushforward of the coefficient module.
-/
import Canon.Bridge.Proofs.FactorizationHomology.Existence.MarkedUnmarked
import Canon.Bridge.Proofs.FactorizationHomology.Reduction.MarkedAttachLaws
import Canon.Bridge.Proofs.FactorizationHomology.Reduction.MarkedCoefficient
import Canon.Bridge.Proofs.FactorizationHomology.Reduction.MarkedLawsExistence
import Canon.Bridge.Proofs.FactorizationHomology.Reduction.MarkedLoopCells
import Canon.Bridge.Proofs.FactorizationHomology.Reduction.MarkedMulBeside

/-!
# Existence of marked factorization homology with a pushforward

The braided module category is the coefficient at the marked plane of the algebra of planes of the
square-zero extension; the prescriptions without marks and the laws of its readings give marked
factorization homology of the pair with a pushforward at every chart.

* `exists_isMarkedFactorizationHomologyOf`: the theorem.
-/

universe w

open CategoryTheory Limits MonoidalCategory MonoidalRightAction Simplicial Opposite InfinityCat
open InfinityCat.OperadicNerve Canon

noncomputable section

namespace FactorizationHomology.Bridge

open PrTensor PrTensor.PrOp.Fam MarkedPointSurface Mkd2Op

/-- The two planes beside the dot do not meet. -/
theorem dotMaps_ne : ∀ i i', i < i' → (![0, 0, 1] : Fin 3 → Fin 2) i = ![0, 0, 1] i' →
    ∀ x y, dotMaps i x ≠ dotMaps i' y := fun i i' h hi x y => by
  rcases fin_three_lt h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact (IncreasingMap.squeeze_lt_beyond x y).ne
  · exact absurd hi (by decide)
  · exact absurd hi (by decide)

/-- A prescription between families without marks is at no vertex with a marked plane. -/
theorem ne_piecesVertex_of_marks_eq_empty {a : (Mkd2Op.{w + 1}).1 _⦋0⦌}
    (h : ∀ i, ((OperadicNerve.family a.1).2 i).marks = ∅) {n : ℕ} (c : Fin n → Bool)
    (hc : ∃ i, c i = true) : a ≠ PiecesPseudo.piecesVertex c := by
  rintro rfl
  obtain ⟨i, hi⟩ := hc
  exact Finset.ne_empty_of_mem (origin_mem_markedPiece hi) (h i)

/-- **Marked factorization homology of a braided module category with a pushforward of it at any
chart of a marked point.** -/
theorem exists_isMarkedFactorizationHomologyOf {k : Type w} [Field k] (A : Pr.{w, w, w+1} k)
    [MonoidalCategory A.carrier] [BraidedCategory A.carrier] [Pr.IsTensorCategory k A]
    {θ : 𝟭 A.carrier ≅ 𝟭 A.carrier} (hθ : TensorCat.IsTwist θ)
    {S : Surface.{w + 1} false} (e : Surface.plane.{w + 1} false ⟶ S)
    (M : Pr.{w, w, w+1} k) [MonoidalRightAction A.carrier M.carrier]
    [Pr.IsRightModuleCategory k A M]
    (E : TensorCat.BraidedModuleCategory A.carrier M.carrier) (φ : 𝟭 M.carrier ≅ 𝟭 M.carrier)
    (hφ : E.IsBalancedBy θ φ) :
    ∃ (𝔾 : (Mkd2Op.{w + 1}).1 ⟶ PrOp.{w} k) (D : Pr.{w, w, w+1} k)
      (i : M.carrier ⥤ D.carrier),
      IsMarkedFactorizationHomologyOf 𝔾 A θ M E φ ∧ IsPointPushforward 𝔾 e M D i := by
  let := SquareZero.braided E
  let := HalfPlane.balancedOfTwist _ (SquareZero.isTwist_twist E θ φ hθ hφ)
  have := SquareZero.monoidalLinear (k := k) (A := A) (M := M)
  have := fun X : SquareZero A M =>
    ((Pr.IsTensorCategory.isBilinearCocontinuous_tensor (k := k) (A := SquareZero.pr A M)).1
      X).choose_spec.2
  let V := HalfPlane.valComparison (HalfPlane.cocone (A := SquareZero A M) k)
    (HalfPlane.coconeOneDiscIso k HalfPlane.whole)
  have hA := isCocontinuousMultilinear_prTensor (k := k) A
  have hM := isCocontinuousMultilinear_prAction (k := k) A M
  have hB := isCocontinuousMultilinear_prTensor (k := k) (SquareZero.pr A M)
  obtain ⟨Std₀, h₀, hends, hc, hdisk⟩ :=
    exists_unmarkedPrescription V hA hB hθ (fun a b => rfl) (fun a => rfl)
  exact exists_marked_of_laws hA hM (hasMarkedProjections_markedAlgebra V) (h := dotMaps_ne)
    (r := HalfPlane.dotRead (A := SquareZero.pr A M) _
      (HalfPlane.coconeOneDiscIso k HalfPlane.whole))
    (attach_assoc_pieces hA hM V) (attach_unit_pieces hM V) E
    (loopCell_eq_monodromy hM V E (SquareZero.braiding_snd_inv E))
    (turnCell_eq_balancing V φ (SquareZero.twist_inv_snd E hθ hφ)) h₀
    (fun q hq n c hcol => ne_piecesVertex_of_marks_eq_empty (hends q hq).1 c hcol) hdisk
    (piecesValue_twoUnmarked A M).symm rfl (memberCell V) (forgetFirstCell V) hc
    mulBeside_member_eq
    ((actTensor_memberTarget A M hA).trans (congrArg (_ ≫ ·) (mulTarget_eq_readHom A M hA)))
    (mulBeside_member_read hA V) isMulBesideLifts_pieces e

end FactorizationHomology.Bridge

end
