import Canon.Tangle.Higher.MonoidalFunctors

/-!
# Pointed deloopings

A multiple simplicial space with a distinguished object is the same as a map from the point to it,
and the maps of such diagrams are the maps that carry one distinguished object to the other.

* `Checks.PointedDiagram.existsUnique_pointedDiagram_eq`.
* `Checks.PointedDiagram.apply_eq_iff_existsUnique_hom`.
-/

universe u

open CategoryTheory MonoidalCategory Opposite Simplicial HigherCat HigherTangle

namespace Checks.PointedDiagram

/-- A map out of the point is the constant map at the image of its only vertex. -/
theorem constAt_eq {N : ℕ} {X : NUpleSimplicialSpace.{u} N}
    (η : 𝟙_ (NUpleSimplicialSpace.{u} N) ⟶ X) :
    (𝟙_ (NUpleSimplicialSpace.{u} N)).constAt
      ((η.app (op (zeroIndex N))).app (op ⦋0⦌) PUnit.unit) = η := by
  ext K n y
  have h1 := NatTrans.congr_app (η.naturality (toZero K.unop).op) (op ⦋0⦌)
  have h2 := (η.app K).naturality (SimplexCategory.const n.unop ⦋0⦌ 0).op
  exact (congrArg ((X.obj K).map _) (ConcreteCategory.congr_hom h1 PUnit.unit).symm).trans
    (ConcreteCategory.congr_hom h2 PUnit.unit).symm

/-- The constant map at an object takes this value. -/
theorem app_constAt {N : ℕ} {X : NUpleSimplicialSpace.{u} N} (x : X.Obj) :
    (((𝟙_ (NUpleSimplicialSpace.{u} N)).constAt x).app (op (zeroIndex N))).app (op ⦋0⦌) PUnit.unit =
      x := by
  have h0 : toZero (zeroIndex N) = 𝟙 _ := funext fun _ => Subsingleton.elim _ _
  have h1 : SimplexCategory.const ⦋0⦌ ⦋0⦌ 0 = 𝟙 _ := Subsingleton.elim _ _
  change (X.obj (op (zeroIndex N))).map (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0).op
    ((X.map (toZero (zeroIndex N)).op).app (op ⦋0⦌) x) = x
  rw [h0, h1, op_id, op_id, X.map_id, CategoryTheory.Functor.map_id]
  rfl

/-- Different objects give different constant maps. -/
theorem constAt_injective {N : ℕ} {X : NUpleSimplicialSpace.{u} N} :
    Function.Injective fun x : X.Obj => (𝟙_ (NUpleSimplicialSpace.{u} N)).constAt x :=
  fun x y h => (app_constAt x).symm.trans ((congrArg (fun f : 𝟙_ (NUpleSimplicialSpace.{u} N) ⟶ X =>
    (f.app (op (zeroIndex N))).app (op ⦋0⦌) PUnit.unit) h).trans (app_constAt y))

/-- A natural transformation is determined by its diagram on the product with the arrow. -/
theorem arrowFunctor_injective {D : Type} [SmallCategory D] {E : Type*} [Category E] {A B : D ⥤ E} :
    Function.Injective (arrowFunctor : (A ⟶ B) → (Fin 2 × D ⥤ E)) := by
  intro η η' h
  ext K
  have := Functor.congr_hom h (X := (0, K)) (Y := (1, K)) (homOfLE zero_le_one, 𝟙 K)
  simp only [arrowFunctor, Functor.uncurry_obj_map, CategoryTheory.Functor.map_id,
    Category.comp_id] at this
  exact this.trans ((Category.id_comp _).trans (Category.comp_id _))

/-- **A distinguished object is a map from the point**: the diagram of every map from the point to
`X` is the diagram of `X` pointed by exactly one object. -/
theorem existsUnique_pointedDiagram_eq {m k : ℕ} {X : NUpleSimplicialSpace.{0} (m + k)}
    (η : 𝟙_ (NUpleSimplicialSpace.{0} (m + k)) ⟶ X) :
    ∃! x : X.Obj, pointedDiagram X x = arrowFunctor η :=
  ⟨_, congrArg arrowFunctor (constAt_eq η), fun _ h =>
    constAt_injective ((arrowFunctor_injective h).trans (constAt_eq η).symm)⟩

/-- **Pointed maps**: a map of multiple simplicial spaces carries one distinguished object to the
other when it is part of a map of the diagrams, and then of exactly one. -/
theorem apply_eq_iff_existsUnique_hom {m k : ℕ} {X Y : NUpleSimplicialSpace.{0} (m + k)} {x : X.Obj}
    {y : Y.Obj} (f : X ⟶ Y) : (f.app (op (zeroIndex (m + k)))).app (op ⦋0⦌) x = y ↔
      ∃! F : pointedDiagram X x ⟶ pointedDiagram Y y, ∀ K, F.app ((1 : Fin 2), K) = f.app K := by
  constructor
  · intro h
    have h1 : (𝟙_ (NUpleSimplicialSpace.{0} (m + k))).constAt x ≫ f =
        𝟙 _ ≫ (𝟙_ (NUpleSimplicialSpace.{0} (m + k))).constAt y := by
      rw [Category.id_comp, ← constAt_eq (_ ≫ f), ← h]
      exact congrArg (fun z => (𝟙_ (NUpleSimplicialSpace.{0} (m + k))).constAt
        ((f.app (op (zeroIndex (m + k)))).app (op ⦋0⦌) z)) (app_constAt x)
    refine ⟨arrowFunctor.homMk (𝟙 _) f h1, fun _ => rfl,
      fun F hF => NatTrans.ext (funext fun ⟨i, K⟩ => ?_)⟩
    fin_cases i
    · exact CartesianMonoidalCategory.toUnit_unique (X := 𝟙_ SSet.{0}) _ _
    · exact hF K
  · rintro ⟨F, hF, -⟩
    have h := F.naturality (X := ((0 : Fin 2), op (zeroIndex (m + k))))
      (Y := ((1 : Fin 2), op (zeroIndex (m + k)))) (homOfLE zero_le_one, 𝟙 _)
    rw [hF] at h
    have h1 := ConcreteCategory.congr_hom (NatTrans.congr_app h (op ⦋0⦌)) PUnit.unit
    simp only [pointedDiagram, arrowFunctor, Functor.uncurry_obj_map, CategoryTheory.Functor.map_id,
      Category.comp_id] at h1
    rw [← app_constAt x, ← app_constAt y]
    exact h1

end Checks.PointedDiagram
