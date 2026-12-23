/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.HigherFusion.GappedBoundary.CircleValue.Fillings
import Canon.Lemmas.CircleCore.Fillers.Faces
import Canon.Lemmas.CircleCore.Fillers.Chains
import Canon.Lemmas.CircleCore.FirstIndex
import Canon.Lemmas.HigherCat.HoPullbackFibrationFst
import Canon.Lemmas.HigherCat.Suspension

/-!
# Strict spaces of arrows

In an injectively fibrant multiple simplicial space the arrows between two objects, with constant
ends, are again an injectively fibrant one. It is equivalent to the space of arrows, in which the
ends are constant only up to paths.

## Main definitions and results

* `AdditionalLemmas.CircleCore.strictHom X x y`: arrows with constant ends.
* `AdditionalLemmas.CircleCore.isInjectivelyFibrant_strictHom`
* `AdditionalLemmas.CircleCore.isWeakEquivalence_strictToHom`
-/

universe u

open CategoryTheory Simplicial Opposite Limits MonoidalCategory CartesianMonoidalCategory
open HigherCat HigherCat.NUpleSimplicialSpace HomotopicalAlgebra SSet.modelCategoryQuillen
open Published3 (IsInjectivelyFibrant)

noncomputable section

namespace AdditionalLemmas.CircleCore

variable {n : ℕ}

section Subdiagram

variable {J : Type*} [Category J] {F : J ⥤ SSet.{u}} {A : ∀ j, (F.obj j).Subcomplex}
  {hA : ∀ {j j'} (φ : j ⟶ j'), A j ≤ (A j').preimage (F.map φ)}

variable (F A hA) in
/-- The inclusion of a part of a diagram. -/
@[simps]
def subdiagramι : subdiagram F A hA ⟶ F where
  app j := (A j).ι

instance : Mono (subdiagramι F A hA) :=
  have (j : J) : Mono ((subdiagramι F A hA).app j) := inferInstanceAs (Mono (A j).ι)
  NatTrans.mono_of_mono_app _

/-- A map into a part of a diagram. -/
@[simps]
def subdiagramLift {B : J ⥤ SSet.{u}} (f : B ⟶ F) (h : ∀ j l b, (f.app j).app l b ∈ (A j).obj l) :
    B ⟶ subdiagram F A hA where
  app j := SSet.Subcomplex.lift (f.app j) (by rintro l _ ⟨b, rfl⟩; exact h j l b)
  naturality j j' φ := by
    ext l b
    exact Subtype.ext (congrArg (fun t => t.app l b) (f.naturality φ))

end Subdiagram

/-- A diagram maps to a constant point. -/
def toPoint {J : Type*} [Category J] (B : J ⥤ SSet.{u}) : B ⟶ (Functor.const J).obj Δ[0] where
  app _ := SSet.stdSimplex.isTerminalObj₀.from _
  naturality _ _ _ := SSet.stdSimplex.isTerminalObj₀.hom_ext _ _

theorem toPoint_unique {J : Type*} [Category J] {B : J ⥤ SSet.{u}}
    (f g : B ⟶ (Functor.const J).obj Δ[0]) : f = g :=
  NatTrans.ext (funext fun _ => SSet.stdSimplex.isTerminalObj₀.hom_ext _ _)

variable (X : NUpleSimplicialSpace.{u} (n + 1))

/-- The degenerate images of an object in the levels without steps in the first direction. -/
abbrev pointCells (x : X.Obj) (k) : ((X.curry _⦋0⦌).obj k).Subcomplex :=
  .range ((X.objPoint x).app k)

theorem pointCells_le (x : X.Obj) {k k'} (φ : k ⟶ k') :
    pointCells X x k ≤ (pointCells X x k').preimage ((X.curry _⦋0⦌).map φ) := by
  rintro l _ ⟨t, rfl⟩
  exact ⟨t, congrArg (fun g => g.app l t) ((X.objPoint x).naturality φ)⟩

/-- The ends of an arrow. -/
abbrev arrowEnd (i : Fin 2) : X.curry _⦋1⦌ ⟶ X.curry _⦋0⦌ :=
  X.curry.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ i).op

/-- The cells with constant ends. -/
def strictHomCells (x y : X.Obj) (k) : ((X.curry _⦋1⦌).obj k).Subcomplex where
  obj l := {T | ∀ i, ((arrowEnd X i).app k).app l T ∈ (pointCells X (![x, y] i) k).obj l}
  map θ T hT i := by
    rw [NatTrans.naturality_apply]
    exact (pointCells X (![x, y] i) k).map θ (hT i)

theorem strictHomCells_le (x y : X.Obj) {k k'} (φ : k ⟶ k') :
    strictHomCells X x y k ≤ (strictHomCells X x y k').preimage ((X.curry _⦋1⦌).map φ) :=
  fun l T hT i => by
    have h := congrArg (fun t => t.app l T) ((arrowEnd X i).naturality φ)
    exact (show _ = _ from h) ▸ pointCells_le X (![x, y] i) φ l (hT i)

/-- **The strict space of arrows** from `x` to `y`: those with constant ends. -/
def strictHom (x y : X.Obj) : NUpleSimplicialSpace.{u} n :=
  subdiagram (X.curry _⦋1⦌) (strictHomCells X x y) (strictHomCells_le X x y)

/-- Strict arrows are arrows. -/
def strictHomι (x y : X.Obj) : strictHom X x y ⟶ X.curry _⦋1⦌ :=
  subdiagramι _ _ _

instance (x y : X.Obj) : Mono (strictHomι X x y) :=
  inferInstanceAs (Mono (subdiagramι _ _ _))

/-- The ends of strict arrows are constant. -/
theorem strictHomι_comp_arrowEnd (x y : X.Obj) (i : Fin 2) :
    strictHomι X x y ≫ arrowEnd X i = toPoint _ ≫ X.objPoint (![x, y] i) := by
  ext k l T
  obtain ⟨t, ht⟩ := T.2 i
  have h : t = ((toPoint (strictHom X x y)).app k).app l T :=
    SSet.stdSimplex.objEquiv.injective (Subsingleton.elim _ _)
  exact ht.symm.trans (congrArg (((X.objPoint (![x, y] i)).app k).app l) h)

variable {X} {x y : X.Obj}

/-- A map to the strict space of arrows. -/
def strictHomLift {B : NUpleSimplicialSpace.{u} n} (f : B ⟶ X.curry _⦋1⦌)
    (h : ∀ i, f ≫ arrowEnd X i = toPoint _ ≫ X.objPoint (![x, y] i)) : B ⟶ strictHom X x y :=
  subdiagramLift f fun k l b i =>
    ⟨((toPoint B).app k).app l b, (congrArg (fun t => (t.app k).app l b) (h i)).symm⟩

/-- **The strict space of arrows is injectively fibrant.** -/
theorem isInjectivelyFibrant_strictHom (hX : IsInjectivelyFibrant X) :
    IsInjectivelyFibrant (strictHom X x y) := by
  intro A B i _ hi f
  let s (i : Fin 2) : op ⦋1⦌ ⟶ op ⦋0⦌ := (SimplexCategory.const ⦋0⦌ ⦋1⦌ i).op
  have := hasLiftingProperty_toFaces (s := s) (isInjectivelyFibrant_curry hX) i hi
  let b : B ⟶ faces X.curry s := faces.lift (fun i => toPoint B ≫ X.objPoint (![x, y] i))
    fun {j j' d} t t' h => by
      have e := congrArg (fun f => f.unop.toOrderHom 0) h
      obtain rfl : j = j' := e
      rw [show t = t' from Quiver.Hom.unop_inj (Subsingleton.elim _ _)]
  have sq : CommSq (f ≫ strictHomι X x y) i (toFaces X.curry s) b := ⟨faces.hom_ext fun j =>
    (congrArg (f ≫ ·) (strictHomι_comp_arrowEnd X x y j)).trans
      (congrArg (· ≫ X.objPoint (![x, y] j)) (toPoint_unique (f ≫ toPoint _) (i ≫ toPoint _)))⟩
  obtain ⟨⟨w, hw, hw'⟩⟩ := (inferInstance : sq.HasLift).exists_lift
  refine ⟨strictHomLift w fun j => congrArg (· ≫ faces.proj X.curry s j) hw', ?_⟩
  rw [← cancel_mono (strictHomι X x y)]
  exact hw

/-- The ends of strict arrows, as one map. -/
theorem strictHomι_comp_lift (x y : X.Obj) :
    strictHomι X x y ≫ lift (arrowEnd X 0) (arrowEnd X 1) =
      toPoint _ ≫ lift (X.objPoint x) (X.objPoint y) := by
  rw [comp_lift, comp_lift]
  exact congrArg₂ lift (strictHomι_comp_arrowEnd X x y 0) (strictHomι_comp_arrowEnd X x y 1)

variable (X x y) in
/-- Strict arrows as arrows with constant paths at their ends. -/
def strictToHom : strictHom X x y ⟶ X.homSpace x y :=
  hoPullbackFunctor.lift (strictHomι_comp_lift x y)

/-- The ends of arrows are a fibration. -/
theorem fibration_arrowEnds (hX : IsInjectivelyFibrant X) (k) :
    Fibration ((lift (arrowEnd X 0) (arrowEnd X 1)).app k) := by
  let Q (i : Fin 2) : X.curry _⦋0⦌ ⊗ X.curry _⦋0⦌ ⟶ X.curry _⦋0⦌ := ![fst _ _, snd _ _] i
  refine HigherFusion.Pants.fibration_of_faces
    (isInjectivelyFibrant_flip_obj (isInjectivelyFibrant_curry hX) k) _ (ι := Fin 2)
    (c := fun _ => op ⦋0⦌) (fun i => (SimplexCategory.const ⦋0⦌ ⦋1⦌ i).op)
    (fun i => (Q i).app k) (fun i => ?_) (fun h => ?_) fun {i j d} t t' h => ?_
  · fin_cases i
    · exact congrArg (fun t => t.app k) (lift_fst (arrowEnd X 0) (arrowEnd X 1))
    · exact congrArg (fun t => t.app k) (lift_snd (arrowEnd X 0) (arrowEnd X 1))
  · exact CartesianMonoidalCategory.hom_ext _ _ (h 0) (h 1)
  · obtain rfl : i = j := congrArg (fun f => f.unop.toOrderHom 0) h
    rw [show t = t' from Quiver.Hom.unop_inj (Subsingleton.elim _ _)]

/-- Strict arrows are the arrows with constant ends. -/
theorem isPullback_strictHom (k) : IsPullback ((strictHomι X x y).app k)
    ((toPoint (strictHom X x y)).app k) ((lift (arrowEnd X 0) (arrowEnd X 1)).app k)
    ((lift (X.objPoint x) (X.objPoint y)).app k) := by
  refine isPullback_of_forall_app (congrArg (fun t => t.app k) (strictHomι_comp_lift x y))
    (fun l T T' h _ => Subtype.ext h) fun l T t h => ?_
  have h' (i : Fin 2) :
      ((X.objPoint (![x, y] i)).app k).app l t = ((arrowEnd X i).app k).app l T := by
    fin_cases i
    · exact (congrArg Prod.fst h).symm
    · exact (congrArg Prod.snd h).symm
  exact ⟨⟨T, fun i => ⟨t, h' i⟩⟩, rfl, SSet.stdSimplex.objEquiv.injective (Subsingleton.elim _ _)⟩

/-- **Strict arrows are equivalent to arrows** of an injectively fibrant diagram. -/
theorem isWeakEquivalence_strictToHom (hX : IsInjectivelyFibrant X) (k) :
    IsWeakEquivalence ((strictToHom X x y).app k) := by
  have := fibration_arrowEnds hX k
  exact isWeakEquivalence_hoPullback_lift_of_fibration_fst (isPullback_strictHom k)

end AdditionalLemmas.CircleCore

end
