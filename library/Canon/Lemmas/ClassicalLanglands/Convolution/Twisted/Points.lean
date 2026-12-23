import Canon.ClassicalLanglands.TwistedProduct
import Canon.Lemmas.ClassicalLanglands.FppfPoints

/-!
# Rational points of the affine Grassmannian and of the twisted product

Over an algebraically closed field the `k`-points of the quotient sheaf `LG/L⁺G` are the cosets
`G(k((t)))/G(k⟦t⟧)` and those of `Gr ×̃ Gr` are the classes of pairs of loops.
-/

noncomputable section

universe u

open CategoryTheory Opposite

namespace AlgebraicGeometry

variable {k H : Type u} [Field k] [IsAlgClosed k] [CommRing H] [HopfAlgebra k H]

/-- Every `k`-point of the affine Grassmannian is the class of a loop. -/
theorem loopQuotientPoint_ground_surjective :
    Function.Surjective (loopQuotientPoint k H (CommAlgCat.of k k)) := by
  intro y
  obtain ⟨⟨c⟩, rfl⟩ := (bijective_toSheafify_app_point (k := k)
    (unopUnop _ ⋙ loopCosetFunctor k H ⋙ uliftFunctor.{u + 1})).2 y
  induction c using QuotientGroup.induction_on with
  | H g => exact ⟨g, rfl⟩

/-- Two loops give the same `k`-point exactly when they differ by an arc. -/
theorem loopQuotientPoint_ground_eq_iff {g g' : LoopGroup k H k} :
    loopQuotientPoint k H (CommAlgCat.of k k) g = loopQuotientPoint k H (CommAlgCat.of k k) g' ↔
      g⁻¹ * g' ∈ (ArcGroup.toLoopGroup k H k).range := by
  rw [← QuotientGroup.eq (s := (ArcGroup.toLoopGroup k H k).range)]
  refine ⟨fun h => congrArg ULift.down ((bijective_toSheafify_app_point (k := k)
    (unopUnop _ ⋙ loopCosetFunctor k H ⋙ uliftFunctor.{u + 1})).1 h), fun h => ?_⟩
  exact congrArg (fun c => (toSheafify (affineFppfTopology (CommRingCat.of k))
    (unopUnop _ ⋙ loopCosetFunctor k H ⋙ uliftFunctor.{u + 1})).app
      (op (op (CommAlgCat.of k k))) (ULift.up c)) h

/-- Every `k`-point of the twisted product is the class of a pair of loops. -/
theorem twistedSquarePoint_ground_surjective (p : (twistedSquare k H).obj (CommAlgCat.of k k)) :
    ∃ g x : LoopGroup k H k, p = twistedSquarePoint k H (CommAlgCat.of k k) g x := by
  obtain ⟨⟨c⟩, rfl⟩ := (bijective_toSheafify_app_point (k := k)
    (unopUnop _ ⋙ twistedCosetFunctor k H ⋙ uliftFunctor.{u + 1})).2 p
  induction c using Quotient.inductionOn with
  | h a =>
    obtain ⟨g, c⟩ := a
    induction c using QuotientGroup.induction_on with
    | H x => exact ⟨g, x, rfl⟩

end AlgebraicGeometry
