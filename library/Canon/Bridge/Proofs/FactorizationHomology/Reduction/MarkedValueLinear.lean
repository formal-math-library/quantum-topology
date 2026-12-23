/-
The linear structure of the values of one category in the reading of marked surfaces.
-/
import Canon.Bridge.Proofs.FactorizationHomology.Reading.UnionProducts
import Canon.Bridge.Proofs.FactorizationHomology.Reduction.MarkedReading
import Canon.Bridge.Proofs.FactorizationHomology.Reduction.MarkedShiftTransfer
import Canon.Other.Proofs.Lemmas.Category.Linear.PiLinear

/-!
# Linear structures on values

The product of the categories of a family is linear member by member. For a family of one category
the inclusion of that category and the evaluation at it are cocontinuous and linear, so a functor
of two values is cocontinuous and linear in each variable as soon as it is so on the two
categories.

* `totalPreadditive`, `totalLinear`; `markedPreadditive`, `markedLinear`: at the values of the
  reading of marked surfaces. They are not instances.
* `isCocontinuousLinear_oneEval`, `isCocontinuousLinear_oneIncl`.
* `isCocontinuousBilinear_of_oneIncl`.
* `isCocontinuousLinear_toValue`,
  `isCocontinuousBilinear_ofValues`: the same at values of the reading of marked surfaces.
-/

universe w uT

open CategoryTheory Limits PrTensor PrTensor.PrOp.Fam InfinityCat

noncomputable section

namespace FactorizationHomology.Bridge

variable {k : Type w} [CommRing k]

/-- The product of the categories of a family is preadditive. -/
abbrev totalPreadditive (X : PrOp.Fam.{w} k) : Preadditive X.total :=
  piPreadditive

/-- The product of the categories of a family is linear. -/
abbrev totalLinear (X : PrOp.Fam.{w} k) :
    letI := totalPreadditive X
    Linear k X.total :=
  piLinear

attribute [local instance] totalPreadditive totalLinear

variable {X Y : PrOp.Fam.{w} k} {A B : Pr.{w, w, w + 1} k}

/-- Evaluating at the only category is cocontinuous and linear. -/
theorem isCocontinuousLinear_oneEval (eX : X = single A) :
    Canon.IsCocontinuousLinear k (oneEval eX) := by
  have := isEquivalence_oneEval eX
  refine ⟨?_, ?_, inferInstance⟩
  · subst eX
    let := totalPreadditive (single A)
    let := totalLinear (single A)
    exact ⟨fun {_ _ _ _} => rfl⟩
  · subst eX
    let := totalPreadditive (single A)
    let := totalLinear (single A)
    exact ⟨fun {_ _} _ _ => rfl⟩

/-- Including the only category is cocontinuous and linear. -/
theorem isCocontinuousLinear_oneIncl (eX : X = single A) :
    Canon.IsCocontinuousLinear k (oneIncl eX) := by
  have : (oneIncl eX).IsEquivalence :=
    (CategoryTheory.Equivalence.mk (oneIncl eX) (oneEval eX)
      (eqToIso (oneIncl_comp_oneEval eX).symm)
      (eqToIso (oneEval_comp_oneIncl eX))).isEquivalence_functor
  refine ⟨?_, ?_, inferInstance⟩
  · subst eX
    let := totalPreadditive (single A)
    let := totalLinear (single A)
    exact ⟨fun {_ _ _ _} => funext fun _ => rfl⟩
  · subst eX
    let := totalPreadditive (single A)
    let := totalLinear (single A)
    exact ⟨fun {_ _} _ _ => funext fun _ => rfl⟩

/-- A functor of two values which is cocontinuous and linear in each variable on the two
categories is so on the values. -/
theorem isCocontinuousBilinear_of_oneIncl {T : Type uT} [Category.{w} T] [Preadditive T]
    [Linear k T] (eX : X = single A) (eY : Y = single B) {F : X.total ⥤ Y.total ⥤ T}
    (hF : Canon.IsCocontinuousBilinear k
      (oneIncl eX ⋙ F ⋙ (Functor.whiskeringLeft B.carrier Y.total T).obj (oneIncl eY))) :
    Canon.IsCocontinuousBilinear k F := by
  have h := isCocontinuousBilinear_whiskered hF (isCocontinuousLinear_oneEval eX)
    (isCocontinuousLinear_oneEval eY)
  have e : oneEval eX ⋙ (oneIncl eX ⋙ F ⋙
        (Functor.whiskeringLeft B.carrier Y.total T).obj (oneIncl eY)) ⋙
      (Functor.whiskeringLeft Y.total B.carrier T).obj (oneEval eY) = F := by
    change (oneEval eX ⋙ oneIncl eX) ⋙ F ⋙
      (Functor.whiskeringLeft Y.total Y.total T).obj (oneEval eY ⋙ oneIncl eY) = F
    rw [oneEval_comp_oneIncl, oneEval_comp_oneIncl]
    rfl
  rwa [e] at h

section Marked

open DiskFunctor

variable (𝔾 : (Mkd2Op.{w + 1}).1 ⟶ PrOp.{w} k)
  (Z : {_X : coveringClass.{w + 1}.Wide // True})

/-- The values of the reading of marked surfaces are preadditive. -/
abbrev markedPreadditive : Preadditive ((markedReading 𝔾).obj Z) :=
  totalPreadditive (readObj (markedData 𝔾) Z)

/-- The values of the reading of marked surfaces are linear. -/
abbrev markedLinear :
    letI := markedPreadditive 𝔾 Z
    Linear k ((markedReading 𝔾).obj Z) :=
  totalLinear (readObj (markedData 𝔾) Z)

attribute [local instance] markedPreadditive markedLinear

variable {𝔾 Z} {Z' : {_X : coveringClass.{w + 1}.Wide // True}}
  (eA : readObj (markedData 𝔾) Z = single A) (eB : readObj (markedData 𝔾) Z' = single B)

/-- A functor to a value which is the inclusion of its category is cocontinuous and linear. -/
theorem isCocontinuousLinear_toValue {F : A.carrier ⥤ (markedReading 𝔾).obj Z}
    (e : F ≅ oneIncl eA) : Canon.IsCocontinuousLinear k F :=
  isCocontinuousLinear_of_iso e.symm (isCocontinuousLinear_oneIncl eA)

/-- A functor of two values which is cocontinuous and linear in each variable on the two
categories is so on the values. -/
theorem isCocontinuousBilinear_ofValues {T : Type uT} [Category.{w} T] [Preadditive T]
    [Linear k T] {F : (markedReading 𝔾).obj Z ⥤ (markedReading 𝔾).obj Z' ⥤ T}
    (hF : Canon.IsCocontinuousBilinear k
      (oneIncl eA ⋙ F ⋙ (Functor.whiskeringLeft B.carrier _ T).obj (oneIncl eB))) :
    Canon.IsCocontinuousBilinear k F :=
  isCocontinuousBilinear_of_oneIncl eA eB hF

end Marked

end FactorizationHomology.Bridge

end
