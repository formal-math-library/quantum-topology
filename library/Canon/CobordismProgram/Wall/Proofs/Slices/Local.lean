import Canon.CobordismGeneral.Slices.Proofs.Local
import Canon.CobordismGeneral.Slices.Proofs.Evaluation
import Canon.CobordismProgram.Wall.Proofs.Slices.Product

/-!
# Bordisms with walls without critical points are modelled by their slices

Products with the interval map the sliced bordisms with walls, read in one more direction, to the
framed bordisms with walls which have no critical point of the last time on them or on their walls,
by weak equivalences at every index. So theories of the latter are theories of the former with
values in the truncation of the target.

## Main definitions

* `CobordismProgram.Walls.toRegularWallOn K`, `toRegularWall n`: the products, with or without a
  condition `K` on the first coordinate and the last times.

## Main results

* `CobordismProgram.Walls.isWeakEquivalence_toRegularWallOn_app`, `isLocal_toRegularWallOn`.
* `CobordismProgram.Walls.isWeakEquivalence_evalAt_regularWallOn`: evaluation at the product of a
  sliced bordism, from evaluation at that bordism into the truncation.
-/

open CategoryTheory Simplicial Opposite Set HigherCat Canon.Bordism MonoidalCategory
open CobordismLow (Opens.fieldBord Local.Index Local.IsLocal)
open CobordismGeneral.Slices

noncomputable section

namespace CobordismProgram.Walls

variable {n : ℕ} {K : ℝ → (Fin (n + 1) → ℝ) → Prop}

variable (K) in
/-- The products with the interval of sliced bordisms with walls and a condition. -/
def toRegularWallOn :
    forgetLast n ⋙ (slicedWallSubOn K).toDiagram ⟶ (regularWallSubOn K).toDiagram :=
  CobordismLow.Local.Sub.lift
    (Functor.whiskerLeft (forgetLast n) (slicedWallSubOn K).ι ≫ suspension) _ fun {d L} z ↦
      ⟨isWallFamily_suspFamily (k := fun i ↦ (d.2.unop i).len) (a := L.unop) z.1 z.2.1 z.2.2.1,
        hasTimeCondition_suspFamily (k := fun i ↦ (d.2.unop i).len) (a := L.unop) z.1 z.2.2.2⟩

/-- The products with the interval of sliced bordisms with walls. -/
abbrev toRegularWall (n : ℕ) :
    forgetLast n ⋙ (slicedWallSub n).toDiagram ⟶ (regularWallSub n).toDiagram :=
  toRegularWallOn fun _ _ ↦ True

/-- The slices of bordisms with walls without critical points, at an index. -/
def ofRegularWall (d : Local.Index (n + 1)) :
    (regularWallSubOn K).toDiagram.obj d ⟶
      (slicedWallSubOn K).toDiagram.obj ((forgetLast n).obj d) where
  app L := ↾fun x ↦
    ⟨slice (x.1 : StructuredFamily (framingStructure (n + 1)) _ (fun i ↦ (d.2.unop i).len) L.unop)
        x.2.1.regular,
      isTransverse_slice (k := fun i ↦ (d.2.unop i).len) (a := L.unop) x.2.1,
      isSliceInward_slice (k := fun i ↦ (d.2.unop i).len) (a := L.unop) x.2.1,
      fun q ↦ x.2.2 (levelBase x.2.1.regular q)⟩
  naturality _ _ f := ConcreteCategory.hom_ext _ _ fun x ↦ Subtype.ext (slice_reindex
    (x.1 : StructuredFamily (framingStructure (n + 1)) _ (fun i ↦ (d.2.unop i).len) _) x.2.1.regular
      f.unop).symm

/-- **The products are a weak equivalence at every index.** -/
theorem isWeakEquivalence_toRegularWallOn_app (d : Local.Index (n + 1)) :
    HigherCat.IsWeakEquivalence ((toRegularWallOn K).app d) := by
  let X := (regularWallSubOn K).toDiagram
  let kd : Fin (n + 1) → ℕ := fun i ↦ (d.2.unop i).len
  let H : X.obj d ⊗ Δ[1] ⟶ X.obj d :=
    { app := fun L ↦ ↾fun x ↦
        ⟨straighten (x.1.1 : StructuredFamily (framingStructure (n + 1)) _ kd L.unop)
          x.1.2.1.regular
          (edgeParam x.2), isWallFamily_straighten _ x.1.2.1 _,
            hasTimeCondition_straighten _ x.1.2.1.regular x.1.2.2 _⟩
      naturality := fun L L' f ↦ ConcreteCategory.hom_ext _ _ fun x ↦ by
        refine Subtype.ext (Eq.trans ?_ (straighten_reindex
          (x.1.1 : StructuredFamily (framingStructure (n + 1)) _ kd L.unop) x.1.2.1.regular
          (edgeParam x.2) f.unop).symm)
        change straighten ((x.1.1 : StructuredFamily (framingStructure (n + 1)) _ kd L.unop).reindex
          some (fun _ ↦ OrderHom.id) f.unop) ((X.obj d).map f x.1).2.1.regular
            (edgeParam ((Δ[1] : SSet.{0}).map f x.2)) = _
        rw [edgeParam_map] }
  refine isWeakEquivalence_of_homotopyInverse _ (ofRegularWall d) ?_ ?_
  · refine congrArg HomotopyClass.mk (SSet.hom_ext fun L ↦ ConcreteCategory.hom_ext _ _ fun x ↦
      Subtype.ext ?_)
    exact slice_suspFamily (k := fun i ↦ (d.2.unop i).len) (a := L.unop) x.1
  · refine (HomotopyClass.mk_eq_of_homotopy (f := 𝟙 _)
      (g := ofRegularWall d ≫ (toRegularWallOn K).app d)
      { h := H
        h₀ := ?_
        h₁ := ?_
        rel := ?_ }).symm
    · refine SSet.hom_ext fun L ↦ ConcreteCategory.hom_ext _ _ fun x ↦ Subtype.ext ?_
      exact straighten_eq_self
        (x.1 : StructuredFamily (framingStructure (n + 1)) _ kd L.unop) x.2.1.regular _
        fun s ↦ edgeParam_ι₀ x s
    · refine SSet.hom_ext fun L ↦ ConcreteCategory.hom_ext _ _ fun x ↦ Subtype.ext ?_
      refine Eq.trans ?_ (suspFamily_slice
        (x.1 : StructuredFamily (framingStructure (n + 1)) _ kd L.unop) x.2.1.regular).symm
      refine congrArg (straighten (x.1 : StructuredFamily (framingStructure (n + 1)) _ kd L.unop)
        x.2.1.regular) (ContinuousMap.ext fun s ↦ Subtype.ext ?_)
      exact edgeParam_ι₁ x s
    · ext _ ⟨⟨_, hx⟩, _⟩
      simp at hx

/-- **The products map locally.** -/
theorem isLocal_toRegularWallOn : Local.IsLocal (toRegularWallOn K) :=
  CobordismLow.Local.isLocal_of_levelwise isWeakEquivalence_toRegularWallOn_app

variable {C : SegalGamma ⥤ NUpleSimplicialSpace.{0} (n + 1)}

/-- Maps out of the bordisms with walls without critical points into a complete target restrict
to maps out of the sliced ones read in one more direction by a weak equivalence. -/
theorem isWeakEquivalence_precomp_toRegularWallOn (hC : IsSymmetricMonoidalComplete C) :
    HigherCat.IsWeakEquivalence
      (coherentNat.precomp (toRegularWallOn K) (Functor.uncurry.obj C)) :=
  Bridge.isWeakEquivalence_precomp isWeakEquivalence_toRegularWallOn_app
    fun d ↦ (hC.2 d.1).2.1 d.2.unop

/-- **Evaluation at a product.** Where evaluation at a sliced bordism with walls is an equivalence
into the truncation, evaluation at its product is one on the bordisms with walls without critical
points of the last time. -/
theorem isWeakEquivalence_evalAt_regularWallOn (hC : IsSymmetricMonoidalComplete C)
    (x : ((slicedWallSubOn K).toDiagram.obj (CobordismLow.objectIndex n)) _⦋0⦌)
    (h : HigherCat.IsWeakEquivalence (coherentNat.evalAt
      (G := Functor.uncurry.obj (C ⋙ NUpleSimplicialSpace.truncation n 1))
      (CobordismLow.objectIndex n) x)) :
    HigherCat.IsWeakEquivalence (coherentNat.evalAt (F := (regularWallSubOn K).toDiagram)
      (G := Functor.uncurry.obj C) (CobordismLow.objectIndex (n + 1))
      (((toRegularWallOn K).app (CobordismLow.objectIndex (n + 1))).app (op ⦋0⦌) x)) := by
  have e := coherentNat.precomp_evalAt (G := Functor.uncurry.obj C) (toRegularWallOn K)
    (CobordismLow.objectIndex (n + 1)) x
  exact e ▸ (isWeakEquivalence_precomp_toRegularWallOn hC).comp
    (isWeakEquivalence_evalAt_forgetLast x hC h)

end CobordismProgram.Walls
