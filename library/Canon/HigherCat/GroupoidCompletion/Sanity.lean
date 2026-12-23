import Canon.HigherCat.GroupoidCompletion
import Canon.HigherCat.Pointed.Sanity
import Canon.HigherCat.PointedEvaluation
import Canon.HigherCat.WeakEquivalence.Sanity
import Canon.Lemmas.HigherCat.CobarResolution
import Canon.Lemmas.HigherCat.CoherentFibration
import Canon.Lemmas.HigherCat.CospanInvariance
import Canon.Lemmas.HigherCat.DiscreteNerveComplete
import Canon.Lemmas.HigherCat.OrderSpaceComplete
import Canon.Lemmas.HigherCat.SegalComposition
import Canon.Lemmas.HigherCat.SegalSpaceInvariance
import Canon.Lemmas.HigherCat.ToConstGamma
import Canon.Lemmas.HigherCat.VerticalArrow

/-!
# Tests for ∞-groupoid completions

* A space is its own completion, and exactly the maps that are completions can follow one.
* The walking arrow, which is not constant, is completed by the point.
* The walking arrow, which is no ∞-groupoid, is not its own completion.
* Two points are not completed by the map to one point, nor is one point by two.
* The vertical walking arrow is collapsed to the point by a map with the universal property, but
  it is no higher category.
-/

namespace HigherCat

namespace GroupoidCompletionSanity

open CategoryTheory Simplicial Opposite NUpleSimplicialSpace

universe u

variable {n : ℕ}

/-- Restriction along an identity changes nothing. -/
theorem restrictPointed_id {C : NUpleSimplicialSpace.{u} n} (x : C.Obj)
    (Y : NUpleSimplicialSpace.{u} n) (y : Y.Obj) : restrictPointed (𝟙 C) x Y y = 𝟙 _ :=
  pointedMapSpace.map_id _ _ _

/-- Restriction along a composite is the composite of the restrictions, in the other order. -/
theorem restrictPointed_comp {C D E : NUpleSimplicialSpace.{u} n} (η : C ⟶ D) (φ : D ⟶ E)
    (x : C.Obj) (Y : NUpleSimplicialSpace.{u} n) (y : Y.Obj) :
    restrictPointed (η ≫ φ) x Y y =
      restrictPointed φ (objMap η x) Y y ≫ restrictPointed η x Y y :=
  (pointedMapSpace.map_comp (𝟙 _) φ _ (𝟙 _) η _ Y y).symm

/-- Constant diagrams are essentially constant. -/
theorem isEssentiallyConstant_const (X : SSet.{u}) :
    IsEssentiallyConstant (NUpleSimplicialSpace.const n X) := fun _ =>
  isWeakEquivalence_id X

/-- The identity of a space exhibits it as its own completion, exactly when it is a Kan
complex. -/
theorem isGroupoidCompletion_id_iff (X : SSet.{u}) (p : X _⦋0⦌) :
    IsGroupoidCompletion (C := NUpleSimplicialSpace.const n X) p (𝟙 _) ↔ SSet.KanComplex X := by
  refine ⟨fun h => h.1.2.1 (fun _ => ⦋0⦌), fun hX => ?_⟩
  have hC := isCompleteNFoldSegal_const_of_kanComplex n X
  refine ⟨hC, hC, isEssentiallyConstant_const X, fun Y y _ => ?_⟩
  rw [restrictPointed_id]
  exact isWeakEquivalence_id _

/-- After a completion `η`, a map gives a completion exactly when it is one. -/
theorem isGroupoidCompletion_comp_iff {C B B' : NUpleSimplicialSpace.{u} n} {x : C.Obj}
    {η : C ⟶ B} (hη : IsGroupoidCompletion x η) (φ : B ⟶ B') :
    IsGroupoidCompletion x (η ≫ φ) ↔ IsGroupoidCompletion (objMap η x) φ := by
  refine ⟨fun h => ⟨hη.2.1, h.2.1, h.2.2.1, fun Y y hY => ?_⟩,
    fun h => ⟨hη.1, h.2.1, h.2.2.1, fun Y y hY => ?_⟩⟩
  · exact IsWeakEquivalence.of_comp_right (hη.2.2.2 Y y hY)
      (restrictPointed_comp η φ x (NUpleSimplicialSpace.const n Y) y ▸ h.2.2.2 Y y hY)
  · exact (restrictPointed_comp η φ x (NUpleSimplicialSpace.const n Y) y).symm ▸
      (h.2.2.2 Y y hY).comp (hη.2.2.2 Y y hY)

/-- The target of a completion does not depend on the multi-index. -/
theorem isWeakEquivalence_degeneracy {C B : NUpleSimplicialSpace.{u} n} {x : C.Obj}
    {η : C ⟶ B} (hη : IsGroupoidCompletion x η) (k : Fin n → SimplexCategory) :
    IsWeakEquivalence (B.map (toZero k).op) :=
  hη.2.2.1 k

/-- The target may be any resolution of a space: the coherent maps from `C` into a space `X` are
the strict maps into the cobar resolution of `X`, which is again an ∞-groupoid. -/
theorem isInftyNCategory_cobar_const (X : SSet.{u}) [SSet.KanComplex X] :
    IsInftyNCategory (cobar (NUpleSimplicialSpace.const n X)) ∧
      IsEssentiallyConstant (cobar (NUpleSimplicialSpace.const n X)) := by
  have hK : ∀ k, SSet.KanComplex ((cobar (NUpleSimplicialSpace.const n X)).obj k) :=
    fun _ => coherentNat.kanComplex_of_kanComplex fun _ => ‹SSet.KanComplex X›
  refine ⟨(isCompleteNFoldSegal_iff_of_isWeakEquivalence (cobar.unit _)
    (cobar.isWeakEquivalence_unit_app _) (fun _ => ‹SSet.KanComplex X›) hK).1
      (isCompleteNFoldSegal_const_of_kanComplex n X), fun k => ?_⟩
  exact IsWeakEquivalence.of_comp_left (cobar.isWeakEquivalence_unit_app _ _)
    (((cobar.unit (NUpleSimplicialSpace.const n X)).naturality (toZero k).op) ▸
      (isWeakEquivalence_id X).comp (cobar.isWeakEquivalence_unit_app _ _))

/-- Every pointed functor into a space factors through a completion, up to homotopy and uniquely
so. -/
theorem bijective_mapπ₀_restrictPointed {C B : NUpleSimplicialSpace.{u} n} {x : C.Obj}
    {η : C ⟶ B} (hη : IsGroupoidCompletion x η)
    (Y : SSet.{u}) [SSet.KanComplex Y] (y : Y _⦋0⦌) :
    Function.Bijective (SSet.mapπ₀ (restrictPointed η x (NUpleSimplicialSpace.const n Y) y)) :=
  bijective_mapπ₀_of_isWeakEquivalence (hη.2.2.2 Y y inferInstance)

/-- The constant map from two points to one. -/
def twoToOne (n : ℕ) : NUpleSimplicialSpace.const n (discrete.obj Bool) ⟶
    NUpleSimplicialSpace.const n (discrete.obj PUnit.{1}) :=
  (Functor.const _).map (discrete.map (↾fun _ : Bool => PUnit.unit))

/-- Two points are a pointed `(∞, n)`-category that the map to one point does not complete: the
identity is a pointed functor that does not factor through it. -/
theorem not_isGroupoidCompletion_twoToOne (n : ℕ) :
    IsInftyNCategory (NUpleSimplicialSpace.const n (discrete.obj Bool)) ∧
      ¬ IsGroupoidCompletion (C := NUpleSimplicialSpace.const n (discrete.obj Bool))
        true (twoToOne n) := by
  refine ⟨isCompleteNFoldSegal_const_of_kanComplex n _, fun h => ?_⟩
  set C := NUpleSimplicialSpace.const n (discrete.obj Bool)
  obtain ⟨v, hv⟩ := PointedSanity.exists_point_of_strict
    ((NUpleSimplicialSpace.const n Δ[0]).constAt (C := C) true) (C := C) true (𝟙 C)
    (Category.comp_id _)
  let φ := v.app (op ⦋0⦌) (SSet.stdSimplex.obj₀Equiv.symm 0)
  obtain ⟨c, hc⟩ :=
    (bijective_mapπ₀_restrictPointed h (discrete.obj Bool) true).2 (SSet.π₀.mk φ)
  let ev := fun b : Bool => pointedMapSpace.evalAt
    ((NUpleSimplicialSpace.const n Δ[0]).constAt (C := C) true) C true (op (zeroIndex n)) b
  have hev : ∀ b, restrictPointed (twoToOne n) (C := C) true C true ≫ ev b =
      pointedMapSpace.evalAt _ C true (op (zeroIndex n))
        (A := NUpleSimplicialSpace.const n (discrete.obj PUnit.{1})) PUnit.unit := fun b => by
    change pointedMapSpace.map _ _ _ _ _ ≫ pointedMapSpace.forget _ _ _ ≫ _ = _
    rw [pointedMapSpace.map_forget_assoc, coherentNat.precomp_evalAt]
    rfl
  have key : ∀ b : Bool, (ev b).app (op ⦋0⦌) φ = b := by
    intro b
    have e := congrArg (fun t => t ≫ coherentNat.evalAt (op (zeroIndex n)) b) hv
    simp only [Category.assoc, SSet.const_comp, coherentNat.evalAt_ofNatTrans] at e
    have e' := congrArg (fun t => t.app (op ⦋0⦌) (SSet.stdSimplex.obj₀Equiv.symm 0)) e
    simp only [PointedSanity.const_app_vertex] at e'
    exact e'
  have same : ∀ b, SSet.mapπ₀ (ev b) (SSet.π₀.mk φ) = SSet.mapπ₀ (ev true) (SSet.π₀.mk φ) := by
    intro b
    rw [← hc]
    obtain ⟨c, rfl⟩ := SSet.π₀.mk_surjective c
    simp only [SSet.mapπ₀_mk]
    exact congrArg SSet.π₀.mk ((congrArg (fun t => t.app (op ⦋0⦌) c) (hev b)).trans
      (congrArg (fun t => t.app (op ⦋0⦌) c) (hev true)).symm)
  have e := same false
  rw [SSet.mapπ₀_mk, SSet.mapπ₀_mk, key, key] at e
  exact absurd (congrArg (π₀DiscreteEquiv Bool) e) Bool.false_ne_true

/-- The inclusion of one point as the true one of two. -/
def oneToTwo (n : ℕ) : NUpleSimplicialSpace.const n (discrete.obj PUnit.{1}) ⟶
    NUpleSimplicialSpace.const n (discrete.obj Bool) :=
  (Functor.const _).map (discrete.map (↾fun _ : PUnit => true))

/-- One point is not completed by two: otherwise two points would be completed by one. -/
theorem not_isGroupoidCompletion_oneToTwo (n : ℕ) :
    ¬ IsGroupoidCompletion (C := NUpleSimplicialSpace.const n (discrete.obj PUnit.{1}))
      PUnit.unit (oneToTwo n) := fun h =>
  (not_isGroupoidCompletion_twoToOne n).2 ((isGroupoidCompletion_comp_iff h (twoToOne n)).1
    ((isGroupoidCompletion_id_iff (discrete.obj PUnit.{1}) PUnit.unit).2 inferInstance))

/-- The vertical walking arrow has a map to the point with the universal property, but it is not
globular, so this is no completion. -/
theorem not_isGroupoidCompletion_verticalArrow (x : VerticalArrow.space.Obj) :
    ¬ IsGroupoidCompletion x VerticalArrow.toPoint :=
  fun h => VerticalArrow.not_isNFoldSegal h.1.1

/-- The walking arrow as a 1-uple simplicial space: the nerve of the order with two elements. -/
abbrev walkingArrow : NUpleSimplicialSpace.{0} 1 :=
  ((Pi.eval (fun _ : Fin 1 => SimplexCategory) 0).op ⋙ orderNerve (Fin 2)) ⋙ discrete

/-- The identity of the order with two elements is a universal element of the walking arrow. -/
def walkingArrowElement :
    UniversalElement ((Pi.eval (fun _ : Fin 1 => SimplexCategory) 0).op ⋙ orderNerve (Fin 2))
      (op fun _ => ⦋1⦌) where
  elt := OrderHom.id (α := Fin 2)
  arrow {m} p := Quiver.Hom.op (X := m.unop) (fun
    | 0 => SimplexCategory.Hom.mk p)
  map_arrow _ := rfl
  arrow_map f := by
    refine congrArg Quiver.Hom.op (funext fun i => ?_)
    fin_cases i
    exact SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun _ => rfl))

/-- The unique element is a universal element of the one-point diagram at the zero index. -/
def pointElement : UniversalElement
    ((Functor.const (Fin 1 → SimplexCategory)ᵒᵖ).obj PUnit.{1}) (op (zeroIndex 1)) where
  elt := PUnit.unit
  arrow {m} _ := (toZero m.unop).op
  map_arrow _ := rfl
  arrow_map _ := congrArg Quiver.Hom.op (funext fun _ => Subsingleton.elim _ _)

/-- The map of the walking arrow to the point. -/
def arrowToPoint : walkingArrow ⟶ NUpleSimplicialSpace.const 1 (discrete.obj PUnit.{1}) where
  app _ := discrete.map (↾fun _ => PUnit.unit)
  naturality _ _ _ := rfl

/-- Into a constant diagram, restriction along the map of the walking arrow to the point is a
weak homotopy equivalence of the spaces of all maps. -/
theorem isWeakEquivalence_precomp_arrowToPoint (Y : SSet.{0}) :
    IsWeakEquivalence (coherentNat.precomp arrowToPoint (NUpleSimplicialSpace.const 1 Y)) := by
  let α : (Pi.eval (fun _ : Fin 1 => SimplexCategory) 0).op ⋙ orderNerve (Fin 2) ⟶
      (Functor.const (Fin 1 → SimplexCategory)ᵒᵖ).obj PUnit.{1} :=
    { app := fun _ => ↾fun _ => PUnit.unit }
  have e : pointElement.coherentNatSection (NUpleSimplicialSpace.const 1 Y) ≫
      coherentNat.precomp arrowToPoint (NUpleSimplicialSpace.const 1 Y) =
      walkingArrowElement.coherentNatSection (NUpleSimplicialSpace.const 1 Y) := by
    ext Δ y
    refine Subtype.ext ?_
    change (pointElement.sect (SSet.yonedaEquiv.symm y)).precomp arrowToPoint =
      walkingArrowElement.sect (SSet.yonedaEquiv.symm y)
    have h := pointElement.sect_precomp walkingArrowElement α
      (G := NUpleSimplicialSpace.const 1 Y) (SSet.yonedaEquiv.symm y)
    refine Eq.trans ?_ (h.trans ?_)
    · rfl
    · exact congrArg _ (Category.comp_id _)
  have hP : IsWeakEquivalence
      (pointElement.coherentNatSection (NUpleSimplicialSpace.const 1 Y)) :=
    IsWeakEquivalence.of_comp_right (pointElement.isWeakEquivalence_evalAt _)
      ((pointElement.coherentNatSection_evalAt _).symm ▸ isWeakEquivalence_id _)
  have hA : IsWeakEquivalence
      (walkingArrowElement.coherentNatSection (NUpleSimplicialSpace.const 1 Y)) :=
    IsWeakEquivalence.of_comp_right (walkingArrowElement.isWeakEquivalence_evalAt _)
      ((walkingArrowElement.coherentNatSection_evalAt _).symm ▸ isWeakEquivalence_id _)
  exact IsWeakEquivalence.of_comp_left hP (e.symm ▸ hA)

/-- The walking arrow is an `(∞, 1)`-category whose two objects differ, and the point is its
completion: in a space its arrow becomes a path. -/
theorem isGroupoidCompletion_walkingArrow (x : walkingArrow.Obj) :
    IsGroupoidCompletion x arrowToPoint ∧
      (orderNerve.vertex (P := Fin 2) 0 : (orderNerve (Fin 2)).obj (op ⦋0⦌)) ≠
        orderNerve.vertex (P := Fin 2) 1 := by
  refine ⟨⟨?_, isCompleteNFoldSegal_const_of_kanComplex 1 _, isEssentiallyConstant_const _,
    fun Y y hY => ?_⟩, fun h =>
    absurd (congrArg (fun c : Fin 1 →o Fin 2 => c 0) h) (by decide)⟩
  · exact (isCompleteNFoldSegal_ofSimplicial_iff (X := orderSpace (Fin 2))).2
      (isCompleteSegalSpace_orderSpace (Fin 2))
  · have hK : ∀ A : NUpleSimplicialSpace.{0} 1,
        SSet.KanComplex (coherentNat A (NUpleSimplicialSpace.const 1 Y)) :=
      fun A => coherentNat.kanComplex_of_kanComplex fun _ => hY
    have := hK walkingArrow
    have := hK (NUpleSimplicialSpace.const 1 (discrete.obj PUnit.{1}))
    have := hK (NUpleSimplicialSpace.const 1 Δ[0])
    have : SSet.KanComplex (Δ[0] : SSet.{0}) := kanComplex_stdSimplex_zero
    unfold restrictPointed pointedMapSpace.map
    exact isWeakEquivalence_hoPullback_map_of_isWeakEquivalence
      (isWeakEquivalence_precomp_arrowToPoint Y) (isWeakEquivalence_id _)
      (by rw [coherentNat.precomp_id]; exact isWeakEquivalence_id _) _ _

/-- The walking arrow is not its own completion: it is no ∞-groupoid, as its arrow is no
identity. -/
theorem not_isGroupoidCompletion_id_walkingArrow (x : walkingArrow.Obj) :
    ¬ IsGroupoidCompletion x (𝟙 walkingArrow) := by
  intro h
  obtain ⟨c, hc⟩ := ((isWeakEquivalence_discrete_map_iff _).1
    (isWeakEquivalence_degeneracy h fun _ => ⦋1⦌)).2 (OrderHom.id (α := Fin 2))
  exact absurd ((DFunLike.congr_fun hc (0 : Fin 2)).symm.trans (DFunLike.congr_fun hc (1 : Fin 2)))
    (by decide)

end GroupoidCompletionSanity

end HigherCat
