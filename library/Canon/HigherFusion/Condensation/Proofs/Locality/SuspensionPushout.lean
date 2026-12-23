import Canon.HigherFusion.Condensation.Proofs.Locality.VertexPowers
import Canon.Lemmas.HigherCat.Suspension
import Mathlib.CategoryTheory.Limits.Types.Pushouts
import Mathlib.CategoryTheory.Monoidal.FunctorCategory

/-!
# Suspensions as quotients of products

Over a split index, the suspension of a product `C ⊗ A` is the product of the suspension of `C`
with the diagram constant in the first index at `A`, in which over each of the two objects the
factor `A` is collapsed. The two objects form the suspension of the empty diagram.

## Main definitions

* `HigherFusion.Condensation.splitFirstIndex`, `HigherFusion.Condensation.splitSuspension`
* `HigherFusion.Condensation.suspensionTensorCollapse`

## Main results

* `HigherFusion.Condensation.isPushout_suspensionTensorCollapse`
-/

open CategoryTheory MonoidalCategory Simplicial Opposite Limits
open HigherCat HigherCat.NUpleSimplicialSpace

universe u

namespace HigherFusion.Condensation

variable {n : ℕ}

/-- An (n+1)-uple simplicial space over the split index. -/
abbrev splitFirstIndex (n : ℕ) : NUpleSimplicialSpace.{u} (n + 1) ⥤ SplitIndex n ⥤ SSet.{u} :=
  (Functor.whiskeringLeft _ _ _).obj
    ((prodOpEquiv SimplexCategory).inverse ⋙ (consFunctor n).op)

/-- The suspension, over the split index. -/
abbrev splitSuspension (n : ℕ) : NUpleSimplicialSpace.{u} n ⥤ SplitIndex n ⥤ SSet.{u} :=
  suspension ⋙ splitFirstIndex n

/-- The index of a suspended simplex over a split index. -/
abbrev splitEntry (p : SplitIndex n) : Fin (n + 1) → SimplexCategory :=
  (consFunctor n).obj (p.1.unop, p.2.unop)

/-- The diagram with no simplices. -/
abbrev emptyDiagram (n : ℕ) : NUpleSimplicialSpace.{u} n :=
  (Functor.const _).obj ((Functor.const _).obj PEmpty.{u + 1})

/-- The map out of the diagram with no simplices. -/
def fromEmpty (C : NUpleSimplicialSpace.{u} n) : emptyDiagram n ⟶ C where
  app K :=
    { app := fun _ => ↾fun x => PEmpty.elim x
      naturality := fun _ _ _ => by ext x; exact PEmpty.elim x }
  naturality _ _ _ := by ext j x; exact PEmpty.elim x

/-- A suspended simplex of a product from a suspended simplex of the first factor and a simplex
of the second. -/
def suspensionPair (C A : NUpleSimplicialSpace.{u} n) {p : SplitIndex n} {j : SimplexCategoryᵒᵖ}
    (x : SuspensionSimplex C (splitEntry p) j) (a : (A.obj p.2).obj j) :
    SuspensionSimplex (C ⊗ A) (splitEntry p) j :=
  ⟨(x.1.1, x.1.2.map fun z => (z, a)), Option.map_eq_none_iff.trans x.2⟩

/-- The collapse of the second factor over the two objects. -/
def suspensionTensorCollapse (C A : NUpleSimplicialSpace.{u} n) :
    (splitSuspension n).obj C ⊗ (constFirst n).obj A ⟶ (splitSuspension n).obj (C ⊗ A) where
  app p :=
    { app := fun j => ↾fun x => suspensionPair C A x.1 x.2
      naturality := fun j j' θ => by
        ext x
        obtain ⟨⟨⟨⟨c⟩, z⟩, hz⟩, a⟩ := x
        refine SuspensionSimplex.ext rfl ?_
        cases z <;> rfl }
  naturality p q φ := by
    ext j x
    obtain ⟨⟨⟨⟨c⟩, z⟩, hz⟩, a⟩ := x
    refine SuspensionSimplex.ext rfl ?_
    change (if _ then none else z.map _).map _ = if _ then none else (z.map _).map _
    rcases em (IsConstantMap
      ((((prodOpEquiv SimplexCategory).inverse ⋙ (consFunctor n).op).map φ).unop 0 ≫ c))
      with h | h
    · exact (congrArg (Option.map _) (if_pos h)).trans (if_pos h).symm
    · refine ((congrArg (Option.map _) (if_neg h)).trans ?_).trans (if_neg h).symm
      cases z <;> rfl

/-- The collapse is natural in the second factor. -/
theorem suspensionTensorCollapse_naturality (C : NUpleSimplicialSpace.{u} n)
    {A B : NUpleSimplicialSpace.{u} n} (f : A ⟶ B) :
    (splitSuspension n).obj C ◁ (constFirst n).map f ≫ suspensionTensorCollapse C B =
      suspensionTensorCollapse C A ≫ (splitSuspension n).map (C ◁ f) := by
  ext p j x
  obtain ⟨⟨⟨⟨c⟩, z⟩, hz⟩, a⟩ := x
  refine SuspensionSimplex.ext rfl ?_
  cases z <;> rfl

/-- On the two objects the collapse forgets the second factor. -/
theorem map_fromEmpty_comp_suspensionTensorCollapse (C A : NUpleSimplicialSpace.{u} n) :
    (splitSuspension n).map (fromEmpty C) ▷ (constFirst n).obj A ≫
        suspensionTensorCollapse C A =
      CartesianMonoidalCategory.fst _ _ ≫ (splitSuspension n).map (fromEmpty (C ⊗ A)) := by
  ext p j x
  obtain ⟨⟨⟨⟨c⟩, z⟩, hz⟩, a⟩ := x
  refine SuspensionSimplex.ext rfl ?_
  cases z with
  | none => rfl
  | some z => exact PEmpty.elim z

/-- A simplex over the objects is a constant map to `⦋1⦌`. -/
theorem eq_none_of_empty {K : Fin (n + 1) → SimplexCategory} {j : SimplexCategoryᵒᵖ}
    (x : SuspensionSimplex (emptyDiagram.{u} n) K j) : x.1.2 = none := by
  obtain ⟨⟨c, z⟩, hz⟩ := x
  cases z with
  | none => rfl
  | some z => exact PEmpty.elim z

/-- Suspending the map out of the empty diagram gives a monomorphism. -/
instance mono_splitSuspension_map_fromEmpty (C : NUpleSimplicialSpace.{u} n) :
    Mono ((splitSuspension n).map (fromEmpty C)) := by
  have : ∀ p, Mono (((splitSuspension n).map (fromEmpty C)).app p) := fun p => by
    have : ∀ j, Mono ((((splitSuspension n).map (fromEmpty C)).app p).app j) := fun j =>
      (mono_iff_injective _).2 fun x y h =>
        SuspensionSimplex.ext (congrArg (fun t => t.1.1.down) h)
          ((eq_none_of_empty x).trans (eq_none_of_empty y).symm)
    exact NatTrans.mono_of_mono_app _
  exact NatTrans.mono_of_mono_app _

/-- The suspension of a product is the product with the second factor collapsed over the two
objects. -/
theorem isPushout_suspensionTensorCollapse (C A : NUpleSimplicialSpace.{u} n) :
    IsPushout ((splitSuspension n).map (fromEmpty C) ▷ (constFirst n).obj A)
      (CartesianMonoidalCategory.fst _ _) (suspensionTensorCollapse C A)
      ((splitSuspension n).map (fromEmpty (C ⊗ A))) := by
  refine .of_forall_isPushout_app fun p => .of_forall_isPushout_app fun j => ?_
  refine (Types.isPushout_of_isPullback_of_mono' ?_ ?_ ?_).flip
  · refine (Types.isPullback_iff _ _ _ _).2 ⟨?_, fun x y h => ?_, fun x y h => ?_⟩
    · exact congrArg (fun t => (t.app p).app j)
        (map_fromEmpty_comp_suspensionTensorCollapse C A).symm
    · refine Prod.ext h.1 ?_
      have h₂ := congrArg Prod.snd h.2
      exact h₂
    · obtain ⟨y, a⟩ := y
      have hc : y.1.1.down = x.1.1.down := (congrArg (fun t => t.1.1.down) h).symm
      have hy : y.1.2 = none := by
        have := congrArg (fun t => t.1.2) h
        change x.1.2.map _ = y.1.2.map _ at this
        rw [eq_none_of_empty x, Option.map_none] at this
        exact Option.map_eq_none_iff.1 this.symm
      refine ⟨(x, a), rfl, Prod.ext (SuspensionSimplex.ext hc.symm ?_) rfl⟩
      exact ((congrArg (Option.map _) (eq_none_of_empty x)).trans hy.symm)
  · refine Set.eq_univ_of_forall fun y => ?_
    obtain ⟨⟨⟨c⟩, z⟩, hz⟩ := y
    cases z with
    | none => exact .inl ⟨⟨(⟨c⟩, none), iff_of_true rfl (hz.1 rfl)⟩, rfl⟩
    | some z =>
      exact .inr ⟨(⟨(⟨c⟩, some z.1), iff_of_false (Option.some_ne_none _)
        fun h => Option.some_ne_none _ (hz.2 h)⟩, z.2), rfl⟩
  · rintro ⟨⟨⟨⟨c⟩, z⟩, hz⟩, a⟩ ⟨⟨⟨⟨d⟩, w⟩, hw⟩, b⟩ hx hy h
    cases z with
    | none => exact absurd ⟨((⟨(⟨c⟩, none), iff_of_true rfl (hz.1 rfl)⟩, a)), rfl⟩ hx
    | some z =>
      cases w with
      | none => exact absurd (congrArg (fun t => t.1.2) h) (Option.some_ne_none _)
      | some w =>
        obtain rfl : c = d := congrArg (fun t => t.1.1.down) h
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj (congrArg (fun t => t.1.2) h))
        rfl

end HigherFusion.Condensation
