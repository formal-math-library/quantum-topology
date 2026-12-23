import Canon.CobordismGeneral.Values.Proofs.ExchangeMember.SheetValues
import Canon.CobordismProgram.Host.Proofs.ExchangeMember.Sheets

/-!
# The values under the points of a sheet, in a host

A point of a fibre made from a part of a sheet is over the value of the planar model of that part.
So over two objects its image in the last two directions is that value, read there. This is shown
here in the classes of a host, for models level in the last coordinate.
-/

open CategoryTheory Simplicial Opposite Set Canon Canon.Bordism HigherCat HigherCat.Bridge

open CobordismLow CobordismGeneral.Generation

open CobordismLow.DimensionTwo.DualPart

open CobordismGeneral.Values (lastThree)

noncomputable section

open CobordismGeneral CobordismGeneral.Exchange

namespace CobordismProgram.Host

variable [Host]

namespace Sheet

variable {j c : ℕ} {P : Type} [TopologicalSpace P] [T2Space P]
  {Q : ℕ} {Z : Local.Diagram (j + 3)} {ι : Type}
  {O : ObjectModels j c Q ι} {A G E : ℕ} {S : Sheet O P A G E}
  (y : (criticalSub Q).toDiagram ⟶ Z)

/-- **The value under a point**: forgetting the paths gives the value of the part. -/
theorem chainForget_point {a b e : ℕ} {f : ⦋a⦌ ⟶ ⦋A⦌} {g : ⦋b⦌ ⟶ ⦋G⦌} {k : ⦋e⦌ ⟶ ⦋E⦌}
    (h : S.IsPiece f g k) (p : P) {mk : Fin (a + 1) → Objects (diagramTriple (lastThree j ⋙ Z))}
    (hmk : ∀ i, O.object y (S.word (f.toOrderHom i)) = mk i) :
    (((chainForget (⟨a, mk⟩ : ChainShape (Objects (diagramTriple (lastThree j ⋙ Z))))).app
        (op ⦋b⦌)).app (op ⦋e⦌)).app (op ⦋0⦌) (point y h p hmk) =
      SSet.yonedaEquiv (parameterPoint p ≫ planarValue y h.isModel h.hasCritical) :=
  (SSet.yonedaEquiv_comp _ _).symm.trans
    (congrArg SSet.yonedaEquiv (paths y h p hmk).point_fst)

/-- **The value under a point over two objects**, read in the last two directions. -/
theorem imageAt_forgetEdge_point {b e : ℕ} {f : ⦋1⦌ ⟶ ⦋A⦌} {g : ⦋b⦌ ⟶ ⦋G⦌} {k : ⦋e⦌ ⟶ ⦋E⦌}
    (h : S.IsPiece f g k) (p : P) {o o' : Objects (diagramTriple (lastThree j ⋙ Z))}
    (hmk : ∀ i, O.object y (S.word (f.toOrderHom i)) = ![o, o'] i) :
    imageAt (forgetEdge o o') (point y h p hmk) =
      imageAt (sliceIso (lastThree j ⋙ Z)).hom
        (SSet.yonedaEquiv (parameterPoint p ≫ planarValue y h.isModel h.hasCritical)) :=
  congrArg (imageAt (sliceIso (lastThree j ⋙ Z)).hom) (chainForget_point y h p hmk)

end Sheet

end CobordismProgram.Host
