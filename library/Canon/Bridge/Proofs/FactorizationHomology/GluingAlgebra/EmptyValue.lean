/-
The value at a family of no planes in a surface.
-/
import Canon.Bridge.Proofs.FactorizationHomology.Endgame.AttachElements
import Canon.Bridge.Proofs.FactorizationHomology.Endgame.ReadingElements
import Canon.Bridge.Proofs.FactorizationHomology.Smooth.SmoothModel

/-!
# The value at a family of no planes

When a map on surfaces sends the empty surface in a surface to an object of a category, every
morphism to the surface from a family of no surfaces is read as that object.  So in the values of
labels at tame planes of the surface, that of a family of no planes is the object.

## Main results

* `FactorizationHomology.Bridge.arr_of_sendsEmptyTo`: such morphisms read as the object.
* `FactorizationHomology.Bridge.nonempty_singleEquiv_value_zero_iso`,
  `FactorizationHomology.Bridge.nonempty_surfaceValue_zero_iso`: the value at no planes.
-/

universe w

open CategoryTheory MonoidalCategory Simplicial Opposite InfinityCat InfinityCat.OperadicNerve
  PrTensor PrTensor.PrOp.Fam

noncomputable section

namespace FactorizationHomology.Bridge

open Mfld2Op DiskFunctor

/-- Equal one-member families have equal members. -/
theorem eq_of_single_eq_single {k : Type w} [CommRing k] {A B : Pr.{w, w, w + 1} k}
    (h : PrOp.Fam.single A = PrOp.Fam.single B) : A = B :=
  congrFun (eq_of_heq (Sigma.mk.inj h).2) (0 : Fin 1)

theorem singleEquiv_inverse {k : Type w} [CommRing k] {X : PrOp.Fam.{w} k}
    {A : Pr.{w, w, w + 1} k} (h : X = PrOp.Fam.single A) :
    (singleEquiv h).inverse = oneEval h := by
  subst h
  rfl

variable {k : Type w} [CommRing k] {𝔽 : (Mfld2Op.{w + 1} false).1 ⟶ PrOp.{w} k}
  {S : Surface.{w + 1} false} {M : CategoryTheory.Pr.{w, w, w + 1} k} {O : M.carrier}

/-- A morphism to the surface from a family of no surfaces is read as the object. -/
theorem arr_of_sendsEmptyTo (h : SendsEmptyTo 𝔽 S M O)
    {X : OperadicNerve.Fam (Surface.forget.{w + 1} false) (Surface.continuous_comp.{w + 1} false)}
    (hX : X.1 = 0) (f : X ⟶ single S) :
    (⟨familiesReadObj 𝔽 X, familiesReadObj 𝔽 (single S), familiesReadHom 𝔽 f⟩ : Arr k) =
      ⟨PrOp.Fam.empty k, PrOp.Fam.single M, Hom.ofObj O⟩ := by
  obtain ⟨n, Y⟩ := X
  subst hX
  obtain rfl : Y = fun i => i.elim0 := funext fun i => i.elim0
  obtain rfl := OperadicNerve.Fam.Hom.eq_ofEmpty f
  exact CellMap.arr_eq_of_app_edge ((familyPart IsFamily.{w}).ι ≫ 𝔽) _ _ h

/-- An object carried to an equal family and back. -/
theorem totalCast_obj_totalCast_obj {X Y : PrOp.Fam.{w} k} (h : X = Y) (x : X.total) :
    (totalCast h.symm).obj ((totalCast h).obj x) = x := by
  subst h
  rfl

variable {A : Type*} [Category A] [MonoidalCategory A]

/-- The value at a family of no planes, through any reading of the category at the surface. -/
theorem nonempty_singleEquiv_value_zero_iso
    (eS : familiesReadObj 𝔽 (single S) = PrOp.Fam.single M) (h : SendsEmptyTo 𝔽 S M O)
    {K : PlaneCoordinates (familiesReading 𝔽) A}
    (P : PlaneMultiplication K) (y : (smoothModel S K.mem).system.Y 0) :
    Nonempty ((P.surfaceValue (singleEquiv eS) (smoothModel S K.mem)).obj y Fin.elim0 ≅ O) := by
  have harr := arr_of_sendsEmptyTo h (X := Disk2Op.planes 0) rfl
    ((smoothModel S K.mem).map 0 y)
  have hX : familiesReadObj 𝔽 (Disk2Op.planes 0) = PrOp.Fam.empty k :=
    congrArg (fun T : Arr k => T.1) harr
  exact ⟨(singleEquiv eS).inverse.mapIso
      (eqToIso (congrArg (Hom.functor (familiesReadHom 𝔽 _)).obj
        (totalCast_obj_totalCast_obj hX _).symm) ≪≫ (castBack harr hX eS).app _) ≪≫
    eqToIso (Functor.congr_obj (singleIn_totalCast_singleVal eS) O)⟩

variable {c : Surface.plane.{w + 1} false ⟶ S} {A₀ : CategoryTheory.Pr.{w, w, w + 1} k}
  [MonoidalCategory A₀.carrier] [MonoidalRightAction A₀.carrier M.carrier]

/-- The value at a family of no planes is the object of the empty surface. -/
theorem nonempty_surfaceValue_zero_iso (hS : SendsAttachmentsTo 𝔽 c A₀ M)
    (h : SendsEmptyTo 𝔽 S M O) {K : PlaneCoordinates (familiesReading 𝔽) A₀.carrier}
    (P : PlaneMultiplication K) (y : (smoothModel S K.mem).system.Y 0) :
    Nonempty ((P.surfaceValue (surfaceEquiv hS) (smoothModel S K.mem)).obj y Fin.elim0 ≅ O) :=
  nonempty_singleEquiv_value_zero_iso (readObj_single hS) h P y

end FactorizationHomology.Bridge

end
