import Canon.CobordismGeneral.ClassifyingSpace.Proofs.SignTheory
import Canon.CobordismGeneral.Rotation.Proofs.SignValues
import Canon.Lemmas.CobordismGeneral.Rotation.LoopDetection

/-!
# A theory that detects the full turn, given its sign

The field theory with values in the sign target that sends the point to the letter reads the point
as odd.  So if in every sign reading with an odd point the full turn has the sign `1`, this theory
sends the full turn to a loop that cannot be contracted.

## Main results

* `CobordismGeneral.Rotation.exists_reading_point`: a theory whose reading of the point is odd.
* `CobordismGeneral.Rotation.exists_isEmpty_compStruct_of_sign`: detection of the turn.
-/

open CategoryTheory Simplicial Opposite HigherCat HigherBord SSet

noncomputable section

namespace CobordismGeneral.Rotation

/-- The value at the point of a theory is its value on objects at the point. -/
theorem evalPoint_app_eq_valueOnObjects {N : ℕ}
    (Z : (symmMonoidalFun (PBordFrGamma N N) (constTarget N signNerveGamma)).Obj) :
    (PBordFrGamma.evalPoint N (constTarget N signNerveGamma)).app (op ⦋0⦌) Z =
      (valueOnObjects Z).app (op ⦋0⦌) (PBordFrGamma.point N) := by
  rw [PBordFrGamma.evalPoint, symmMonoidalFun.evalObj_eq]
  refine congrArg ((Z.1 0 (ComposableArrows.mk₀
    (((1 : ℕ), op (zeroIndex N)) : SegalGamma × _))).app (op ⦋0⦌)) ?_
  refine Prod.ext (Prod.ext ?_ rfl) (Prod.ext ?_ ?_)
  · let X : SSet.{0} := NUpleSimplicialSpace.core ((PBordFrGamma N N).obj (1 : ℕ))
    let x : X _⦋0⦌ := PBordFrGamma.point N
    have hid : (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0).op = 𝟙 (op ⦋0⦌) :=
      Quiver.Hom.unop_inj (Subsingleton.elim _ _)
    exact (congrArg (fun g : op ⦋0⦌ ⟶ op ⦋0⦌ => X.map g x) hid).trans
      (CategoryTheory.Functor.map_id_apply X _ x)
  all_goals exact stdSimplex.objEquiv.injective (Subsingleton.elim _ _)

/-- A theory with values in the sign target whose reading of the point is odd. -/
theorem exists_reading_point (N : ℕ) :
    ∃ Z : (symmMonoidalFun (PBordFrGamma N N) (constTarget N signNerveGamma)).Obj,
      (theoryReading Z).parity (m := 1) (K := op (zeroIndex N)) (PBordFrGamma.point N) 0 = 1 := by
  obtain ⟨Z, hZ⟩ := exists_theory_signNerveGamma N
  refine ⟨Z, ?_⟩
  have := kanComplex_signNerveGamma_obj 1
  obtain ⟨e⟩ := nonempty_edge_of_π₀_mk_eq (signNerveGamma.obj (1 : ℕ)) hZ
  have h : parityVec (nerveEquiv ((PBordFrGamma.evalPoint N (constTarget N signNerveGamma)).app
      (op ⦋0⦌) Z) : SignWord 1).letters = parityVec ([0] : List (Fin 1)) :=
    SignWord.Hom.parity (nerve.homEquiv (C := SignWord 1) e)
  rw [evalPoint_app_eq_valueOnObjects, parityVec_valueOnObjects] at h
  exact (congrFun h 0).trans (by decide)

/-- **Detection of the turn.** If every sign reading of the framed bordisms with an odd point
gives the full turn the sign `1`, then a theory with values in a symmetric monoidal complete
category sends it to a loop that cannot be contracted. -/
theorem exists_isEmpty_compStruct_of_sign (n : ℕ)
    (h : ∀ R : SignReading (Q := (Fin (n + 2) → SimplexCategory)ᵒᵖ)
        (PBordFrGamma (n + 2) (n + 2)),
      R.parity (m := 1) (K := op (zeroIndex (n + 2))) (PBordFrGamma.point (n + 2)) 0 = 1 →
        R.val (m := 1) (K := op (zeroIndex (n + 2))) (fullTurnLoop n).edge 0 = 1) :
    ∃ C : SegalGamma ⥤ NUpleSimplicialSpace.{0} (n + 2), IsSymmetricMonoidalComplete C ∧
      ∃ Z : (symmMonoidalFun (PBordFrGamma (n + 2) (n + 2)) C).Obj,
        IsEmpty (SSet.Edge.CompStruct ((fullTurnLoop n).map (valueOnObjects Z))
          (SSet.Edge.id _) (SSet.Edge.id _)) := by
  obtain ⟨Z, hp⟩ := exists_reading_point (n + 2)
  refine ⟨constTarget (n + 2) signNerveGamma, isSymmetricMonoidalComplete_signTarget (n + 2), Z, ?_⟩
  refine isEmpty_compStruct_nerve (C := SignWord 1) fun h1 => ?_
  have hsign : SignWord.Hom.sign (((valueOnObjects Z).app (op ⦋1⦌) (fullTurnLoop n).edge :
      ComposableArrows (SignWord 1) 1).hom) = 0 := by
    let f : NUpleSimplicialSpace.core ((PBordFrGamma (n + 2) (n + 2)).obj (1 : ℕ)) ⟶
      nerve (SignWord 1) := valueOnObjects Z
    have h2 : NerveFamily.valueHom f (fullTurnLoop n) = 𝟙 _ := h1
    refine (sign_eq_of_heq (NerveFamily.valueObj_src f (fullTurnLoop n))
      (NerveFamily.valueObj_tgt f (fullTurnLoop n))
      (NerveFamily.valueHom_heq f (fullTurnLoop n)).symm).trans ?_
    rw [h2]
    rfl
  have hval := (sign_valueOnObjects Z (fullTurnLoop n).edge).symm.trans hsign
  exact absurd ((congrFun hval 0).symm.trans (h _ hp)) (by decide)

end CobordismGeneral.Rotation
