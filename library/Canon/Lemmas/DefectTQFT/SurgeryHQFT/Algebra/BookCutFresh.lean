/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.DefectTQFT.SurgeryHQFT.Algebra.BookFlipRules

/-!
# Paths with fresh edges

A morphism onto some objects and a path absorbs a cut of the path when the cut after it is a
morphism of the objects after it.  An edge that has just been cut is fresh in this sense, and it
stays fresh while the sweep goes on elsewhere.  So a cut may be used again before the step that
takes up the edge, and a sweep is a split monomorphism when each of its steps is one after the
cuts that are absorbed.

## Main definitions

* `DefectTQFT.BookCells.Fresh`: a morphism absorbs a cut.
* `DefectTQFT.BookCells.thenCut`: one cut after another.
* `DefectTQFT.BookCells.stepOn`, `Run.evalOn`: a step, a sweep after a morphism.

## Main results

* `DefectTQFT.BookCells.isSplitMono_stepOn`: a step after absorbed cuts.
* `DefectTQFT.BookCells.Fresh.then`, `postCut`, `stepOn`, `pass`, `carry`, `before`: the rules.
* `DefectTQFT.BookCells.exists_cutPass`, `exists_cutCarry_cons`: a cut passes a step.
-/

open CategoryTheory MonoidalCategory TensorCat Autonomous
open Functor.LaxMonoidal Functor.OplaxMonoidal
open DefectTQFT.BookCells.Run (twoSteps frontMap)

noncomputable section

universe w w' v u

namespace DefectTQFT.BookCells

section Plain

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]
  {A F F' Q Q' Z Z' X : C} {U U' V V' W R : List C}

/-- A split monomorphism beside an object to its right splits. -/
theorem isSplitMono_whiskerRight {Y : C} (f : X ⟶ Y) [IsSplitMono f] (W : C) :
    IsSplitMono (f ▷ W) :=
  inferInstanceAs (IsSplitMono ((tensorRight W).map f))

/-- A split monomorphism beside an object to its left splits. -/
theorem isSplitMono_whiskerLeft {Y : C} (f : X ⟶ Y) [IsSplitMono f] (W : C) :
    IsSplitMono (W ◁ f) :=
  inferInstanceAs (IsSplitMono ((tensorLeft W).map f))

omit [MonoidalCategory C] in
/-- The first of two morphisms whose composite splits. -/
theorem isSplitMono_of_comp {Y Y' : C} (f : X ⟶ Y) (g : Y ⟶ Y') [IsSplitMono (f ≫ g)] :
    IsSplitMono f :=
  IsSplitMono.mk' ⟨g ≫ retraction (f ≫ g), by rw [← Category.assoc, IsSplitMono.id]⟩

attribute [local instance] isSplitMono_whiskerRight isSplitMono_whiskerLeft

/-- One cut after another. -/
def thenCut (σ : path U ⟶ path (Q :: U')) (ξ : path U' ⟶ path (Q' :: V)) :
    path U ⟶ path ((Q ⊗ Q') :: V) :=
  σ ≫ Q ◁ ξ ≫ (α_ Q Q' (path V)).inv

/-- A morphism onto objects and a path absorbs a cut of the path. -/
def Fresh (P : X ⟶ F ⊗ path V) (ξ : path V ⟶ path (Q :: V)) : Prop :=
  ∃ θ : F ⟶ F ⊗ Q, P ≫ F ◁ ξ = P ≫ θ ▷ path V ≫ (α_ F Q (path V)).hom

/-- A step after a morphism onto objects and a path. -/
def stepOn (P : X ⟶ F ⊗ path U) (c : path U ⊗ A ⟶ path (Z :: V)) :
    X ⊗ A ⟶ (F ⊗ Z) ⊗ path V :=
  P ▷ A ≫ (α_ F (path U) A).hom ≫ F ◁ c ≫ (α_ F Z (path V)).inv

/-- A sweep after a morphism onto objects and a path. -/
def Run.evalOn (P : X ⟶ F ⊗ path U) (r : Run U W) (R : C) :
    X ⊗ r.obj R ⟶ ((F ⊗ r.front) ⊗ path W) ⊗ R :=
  P ▷ r.obj R ≫ (α_ F (path U) (r.obj R)).hom ≫ F ◁ r.eval R ≫
    (α_ F (r.front ⊗ path W) R).inv ≫ (α_ F r.front (path W)).inv ▷ R

/-- A first step of a sweep after a morphism. -/
theorem Run.evalOn_cons (P : X ⟶ F ⊗ path U) (c : path U ⊗ A ⟶ path (Z :: V)) (r : Run V W)
    (R : C) :
    Run.evalOn P (Run.cons c r) R = (α_ X A (r.obj R)).inv ≫ Run.evalOn (stepOn P c) r R ≫
      (α_ F Z r.front).hom ▷ path W ▷ R := by
  dsimp only [Run.evalOn, stepOn, Run.eval, Run.obj_cons, Run.front_cons]
  simp only [path, listObj]
  monoidal

/-- A sweep splits after a morphism if what follows its first step does. -/
theorem Run.isSplitMono_evalOn_cons {P : X ⟶ F ⊗ path U} {c : path U ⊗ A ⟶ path (Z :: V)}
    {r : Run V W} {R : C} (h : IsSplitMono (Run.evalOn (stepOn P c) r R)) :
    IsSplitMono (Run.evalOn P (Run.cons c r) R) := by
  have e := Run.evalOn_cons P c r R
  exact e ▸ (inferInstance : IsSplitMono ((α_ X A (r.obj R)).inv ≫
    (Run.evalOn (stepOn P c) r R ≫ (α_ F Z r.front).hom ▷ path W ▷ R)))

/-- The empty sweep after a split monomorphism splits. -/
theorem Run.isSplitMono_evalOn_nil (P : X ⟶ F ⊗ path W) [IsSplitMono P] (R : C) :
    IsSplitMono (Run.evalOn P (Run.nil W) R) := by
  have e : Run.evalOn P (Run.nil W) R = P ▷ R ≫
      ((ρ_ F).inv ▷ path W ▷ R : (F ⊗ path W) ⊗ R ⟶ ((F ⊗ 𝟙_ C) ⊗ path W) ⊗ R) := by
    dsimp only [Run.evalOn, Run.eval, Run.obj_nil]
    simp only [Run.front]
    monoidal
  exact e ▸ (inferInstance : IsSplitMono (P ▷ R ≫
    ((ρ_ F).inv ▷ path W ▷ R : (F ⊗ path W) ⊗ R ⟶ ((F ⊗ 𝟙_ C) ⊗ path W) ⊗ R)))

/-- A step that splits, after a split monomorphism. -/
theorem isSplitMono_stepOn_of_isSplitMono (P : X ⟶ F ⊗ path U) [IsSplitMono P]
    (c : path U ⊗ A ⟶ path (Z :: V)) [IsSplitMono c] : IsSplitMono (stepOn P c) := by
  dsimp only [stepOn]
  infer_instance

/-- **A step that splits after cuts that are absorbed.** -/
theorem isSplitMono_stepOn {P : X ⟶ F ⊗ path U} [IsSplitMono P] {ξ : path U ⟶ path (Q :: U)}
    (h : Fresh P ξ) {c : path U ⊗ A ⟶ path (Z :: V)} (hc : IsSplitMono (preCut ξ c)) :
    IsSplitMono (stepOn P c) := by
  obtain ⟨θ, hθ⟩ := h
  have key : stepOn P c ≫ (θ ▷ Z ≫ (α_ F Q Z).hom) ▷ path V =
      P ▷ A ≫ (α_ F (path U) A).hom ≫ F ◁ preCut ξ c ≫
        (α_ F (Q ⊗ Z) (path V)).inv := by
    calc _ = 𝟙 _ ⊗≫ P ▷ A ⊗≫ (F ◁ c ≫ θ ▷ path (Z :: V)) ⊗≫ 𝟙 _ := by
          simp only [stepOn, path, listObj]; monoidal
      _ = 𝟙 _ ⊗≫ (P ≫ θ ▷ path U ≫ (α_ F Q (path U)).hom) ▷ A ⊗≫ F ◁ Q ◁ c ⊗≫ 𝟙 _ := by
          rw [whisker_exchange]; simp only [path, listObj]; monoidal
      _ = _ := by rw [← hθ]; simp only [preCut, path, listObj]; monoidal
  have : IsSplitMono (stepOn P c ≫ (θ ▷ Z ≫ (α_ F Q Z).hom) ▷ path V) := by
    rw [key]; infer_instance
  exact isSplitMono_of_comp _ ((θ ▷ Z ≫ (α_ F Q Z).hom) ▷ path V)

/-- Two cuts that are absorbed are absorbed together. -/
theorem Fresh.then {P : X ⟶ F ⊗ path V} {σ : path V ⟶ path (Q :: V)}
    {ξ : path V ⟶ path (Q' :: V)} (h : Fresh P σ) (h' : Fresh P ξ) :
    Fresh P (thenCut σ ξ) := by
  obtain ⟨θ, hθ⟩ := h
  obtain ⟨θ', hθ'⟩ := h'
  refine ⟨θ' ≫ θ ▷ Q' ≫ (α_ F Q Q').hom, ?_⟩
  calc _ = (P ≫ F ◁ σ) ⊗≫ F ◁ Q ◁ ξ ⊗≫ 𝟙 _ := by
        simp only [thenCut, path, listObj]; monoidal
    _ = P ⊗≫ (θ ▷ path V ≫ (F ⊗ Q) ◁ ξ) ⊗≫ 𝟙 _ := by
        rw [hθ]; simp only [path, listObj]; monoidal
    _ = (P ≫ F ◁ ξ) ⊗≫ θ ▷ path (Q' :: V) ⊗≫ 𝟙 _ := by
        rw [← whisker_exchange]; simp only [path, listObj]; monoidal
    _ = _ := by rw [hθ']; simp only [path, listObj]; monoidal

/-- What a cut splits off may be changed. -/
theorem Fresh.comp_front {P : X ⟶ F ⊗ path V} {ξ : path V ⟶ path (Q :: V)} (h : Fresh P ξ)
    (e : Q ⟶ Q') : Fresh P (ξ ≫ e ▷ path V) := by
  obtain ⟨θ, hθ⟩ := h
  refine ⟨θ ≫ F ◁ e, ?_⟩
  rw [MonoidalCategory.whiskerLeft_comp, reassoc_of% hθ]
  simp only [path, listObj]; monoidal

/-- A cut is absorbed if it is an absorbed cut with what that splits off renamed. -/
theorem Fresh.of_eq_comp_iso {P : X ⟶ F ⊗ path V} {ξ : path V ⟶ path (Q :: V)}
    {ξ' : path V ⟶ path (Q' :: V)} (h : Fresh P ξ) (θ : Q' ≅ Q)
    (e : ξ = ξ' ≫ θ.hom ▷ path V) : Fresh P ξ' := by
  have h' := h.comp_front θ.inv
  rwa [e, Category.assoc, ← comp_whiskerRight, θ.hom_inv_id, id_whiskerRight,
    Category.comp_id] at h'

/-- The objects in front may be changed by an isomorphism. -/
theorem Fresh.front_iso {P : X ⟶ F ⊗ path V} {ξ : path V ⟶ path (Q :: V)} (h : Fresh P ξ)
    (e : F ≅ F') : Fresh (P ≫ e.hom ▷ path V) ξ := by
  obtain ⟨θ, hθ⟩ := h
  refine ⟨e.inv ≫ θ ≫ e.hom ▷ Q, ?_⟩
  calc _ = (P ≫ F ◁ ξ) ≫ e.hom ▷ path (Q :: V) := by
        rw [Category.assoc, ← whisker_exchange, Category.assoc]
    _ = P ≫ ((e.hom ≫ e.inv) ≫ θ) ▷ path V ≫ (α_ F Q (path V)).hom ≫
          e.hom ▷ path (Q :: V) := by
        rw [hθ, e.hom_inv_id, Category.id_comp, Category.assoc, Category.assoc]
    _ = _ := by simp only [path, listObj]; monoidal

/-- What a step leaves absorbs what the step absorbs. -/
theorem Fresh.stepOn {c : path U ⊗ A ⟶ path (Z :: V)} {ξ : path V ⟶ path (Q :: V)}
    (h : Fresh (F := Z) c ξ) (P : X ⟶ F ⊗ path U) : Fresh (stepOn P c) ξ := by
  obtain ⟨θ, hθ⟩ := h
  refine ⟨F ◁ θ ≫ (α_ F Z Q).inv, ?_⟩
  calc _ = 𝟙 _ ⊗≫ P ▷ A ⊗≫ F ◁ (c ≫ Z ◁ ξ) ⊗≫ 𝟙 _ := by
        simp only [BookCells.stepOn, path, listObj]; monoidal
    _ = _ := by
        rw [hθ]
        simp only [BookCells.stepOn, path, listObj]; monoidal

/-- **An edge that has just been cut is fresh.** -/
theorem Fresh.postCut {σ : path V ⟶ path (Q :: V)} {ξ : path V ⟶ path (Q' :: V)}
    (hσ : Fresh (F := Q) σ ξ) (c : path U ⊗ A ⟶ path (Z :: V)) :
    Fresh (F := Z ⊗ Q) (BookCells.postCut c σ) ξ := by
  obtain ⟨θ, hθ⟩ := hσ
  refine ⟨Z ◁ θ ≫ (α_ Z Q Q').inv, ?_⟩
  calc _ = 𝟙 _ ⊗≫ c ⊗≫ Z ◁ (σ ≫ Q ◁ ξ) ⊗≫ 𝟙 _ := by
        simp only [BookCells.postCut, path, listObj]; monoidal
    _ = _ := by
        rw [hθ]
        simp only [BookCells.postCut, path, listObj]; monoidal

/-- **A fresh edge stays fresh** after a step that passes its cut. -/
theorem Fresh.pass {P : X ⟶ F ⊗ path U} {ξ : path U ⟶ path (Q :: U)}
    {c : path U ⊗ A ⟶ path (Z :: V)} {ξ' : path V ⟶ path (Q' :: V)} {τ : Q ⊗ Z ⟶ Z ⊗ Q'}
    (h : Fresh P ξ) (e : BookCells.postCut c ξ' = preCut ξ c ≫ τ ▷ path V) :
    Fresh (BookCells.stepOn P c) ξ' := by
  obtain ⟨θ, hθ⟩ := h
  refine ⟨θ ▷ Z ≫ (α_ F Q Z).hom ≫ F ◁ τ ≫ (α_ F Z Q').inv, ?_⟩
  calc _ = 𝟙 _ ⊗≫ P ▷ A ⊗≫ F ◁ BookCells.postCut c ξ' ⊗≫ 𝟙 _ := by
        simp only [BookCells.stepOn, BookCells.postCut, path, listObj]; monoidal
    _ = 𝟙 _ ⊗≫ (P ≫ F ◁ ξ) ▷ A ⊗≫ F ◁ Q ◁ c ⊗≫ F ◁ τ ▷ path V ⊗≫ 𝟙 _ := by
        rw [e]; simp only [preCut, path, listObj]; monoidal
    _ = 𝟙 _ ⊗≫ P ▷ A ⊗≫ (θ ▷ (path U ⊗ A) ≫ (F ⊗ Q) ◁ c) ⊗≫ F ◁ τ ▷ path V ⊗≫ 𝟙 _ := by
        rw [hθ]; simp only [path, listObj]; monoidal
    _ = _ := by
        rw [← whisker_exchange]
        simp only [BookCells.stepOn, path, listObj]; monoidal

/-- A cut after a cut before a cell. -/
theorem preCut_preCut (σ : path U ⟶ path (Q :: U')) (ξ : path U' ⟶ path (Q' :: V'))
    (φ : path V' ⊗ A ⟶ path (Z :: V)) :
    preCut σ (preCut ξ φ) = preCut (thenCut σ ξ) φ ≫ (α_ Q Q' Z).hom ▷ path V := by
  simp only [preCut, thenCut, path, listObj]; monoidal

/-- A cut before and a cut after a cell. -/
theorem preCut_postCut (σ : path U ⟶ path (Q :: U')) (φ : path U' ⊗ A ⟶ path (Z :: V))
    (ξ : path V ⟶ path (Q' :: V')) :
    preCut σ (postCut φ ξ) = postCut (preCut σ φ) ξ ≫ (α_ Q Z Q').hom ▷ path V' := by
  simp only [preCut, postCut, path, listObj]; monoidal

/-- What a cut splits off may be changed after the cell. -/
theorem preCut_cut_front (σ : path U ⟶ path (Q :: U')) (e : Q ⟶ Q')
    (φ : path U' ⊗ A ⟶ path (Z :: V)) :
    preCut (σ ≫ e ▷ path U') φ = preCut σ φ ≫ (e ▷ Z) ▷ path V := by
  calc _ = 𝟙 _ ⊗≫ σ ▷ A ⊗≫ (e ▷ (path U' ⊗ A) ≫ Q' ◁ φ) ⊗≫ 𝟙 _ := by
        simp only [preCut, path, listObj]; monoidal
    _ = _ := by
        rw [← whisker_exchange]
        simp only [preCut, path, listObj]; monoidal

/-- A cell that splits, then a cut that does. -/
theorem isSplitMono_postCut (φ : path U ⊗ A ⟶ path (Z :: V)) (ξ : path V ⟶ path (Q :: V'))
    [IsSplitMono φ] [IsSplitMono ξ] : IsSplitMono (postCut φ ξ) := by
  dsimp only [postCut]
  infer_instance

/-- A cell that splits splits before further edges. -/
theorem isSplitMono_before (N : NeutralBraiding C) (φ : path U ⊗ A ⟶ path V) (hA : N.mem A)
    (R : List C) [IsSplitMono φ] : IsSplitMono (before N φ hA R) := by
  dsimp only [before, rightCell]
  infer_instance

/-- What a cell leaves may be changed before further edges. -/
theorem before_comp_front (N : NeutralBraiding C) (φ : path U ⊗ A ⟶ path (Z :: V)) (hA : N.mem A)
    (e : Z ⟶ Z') (R : List C) :
    BookCells.before N (U := U) (V := Z' :: V) (φ ≫ e ▷ path V) hA R =
      BookCells.before N φ hA R ≫ e ▷ path (V ++ R) := by
  calc _ = (appIso (fun x : C => x) U R).hom ▷ A ⊗≫ rightCell N φ hA (path R) ⊗≫
        (e ▷ (path V ⊗ path R) ≫ Z' ◁ (appIso (fun x : C => x) V R).inv) ⊗≫
        𝟙 (Z' ⊗ path (V ++ R)) := by
        simp only [BookCells.before, rightCell, path, List.cons_append, appIso_cons_inv, listObj]
        monoidal
    _ = _ := by
        rw [← whisker_exchange]
        simp only [BookCells.before, rightCell, path, List.cons_append, appIso_cons_inv, listObj]
        monoidal

/-- A fresh edge is fresh before further edges. -/
theorem Fresh.before {c : path U ⊗ A ⟶ path (Z :: V)} {ξ : path V ⟶ path (Q :: V)}
    (h : Fresh (F := Z) c ξ) (N : NeutralBraiding C) (hA : N.mem A) (R : List C) :
    Fresh (F := Z) (BookCells.before N c hA R) (cutBefore ξ R) := by
  obtain ⟨θ, hθ⟩ := h
  refine ⟨θ, ?_⟩
  have e : BookCells.postCut c ξ = c ≫ θ ▷ path V := by
    rw [BookCells.postCut, reassoc_of% hθ]; simp
  rw [← cancel_mono (α_ Z Q (path (V ++ R))).inv]
  simpa [BookCells.postCut] using (before_postCut N c ξ hA R).symm.trans
    ((congrArg (BookCells.before N (U := U) (V := (Z ⊗ Q) :: V) · hA R) e).trans
      (before_comp_front N c hA θ R))

end Plain

section Holes

variable {k : Type w} [Field k] {G : Type w'} [Group G] {C : Type u} [Category.{v} C]
  [Preadditive C] [Linear k C] [MonoidalCategory C] (S : BraidedGCrossed k G C)
  {g h m : G} {A Q Q' Z : C} {P U U' V R R' : List C}

attribute [local instance] isSplitMono_whiskerRight isSplitMono_whiskerLeft

/-- A cut that splits splits behind further edges. -/
theorem isSplitMono_cutCarry (σ : path U ⟶ path (Q :: U')) (hP : S.grading.component g (path P))
    [IsSplitMono σ] : IsSplitMono (cutCarry S σ hP) := by
  dsimp only [cutCarry]
  infer_instance

/-- A step that splits splits behind further edges. -/
theorem isSplitMono_carry (φ : path R ⊗ A ⟶ path (Z :: R'))
    (hP : S.grading.component g (path P)) [IsSplitMono φ] : IsSplitMono (carry S φ hP) := by
  dsimp only [carry, carryCell]
  infer_instance

/-- What a cut splits off may be changed behind further edges. -/
theorem cutCarry_comp_front (σ : path U ⟶ path (Q :: U')) (e : Q ⟶ Q')
    (hP : S.grading.component g (path P)) :
    cutCarry S (σ ≫ e ▷ path U') hP =
      cutCarry S σ hP ≫ (S.action.F g).map e ▷ path (P ++ U') := by
  calc _ = (appIso (fun x : C => x) P U).hom ⊗≫ path P ◁ σ ⊗≫
        (path P ◁ e ≫ (S.braiding g (path P) hP Q').hom) ▷ path U' ⊗≫
        (S.action.F g).obj Q' ◁ (appIso (fun x : C => x) P U').inv := by
        simp only [cutCarry, path, listObj]; monoidal
    _ = (appIso (fun x : C => x) P U).hom ⊗≫ path P ◁ σ ⊗≫
        (S.braiding g (path P) hP Q).hom ▷ path U' ⊗≫
        ((S.action.F g).map e ▷ (path P ⊗ path U') ≫
          (S.action.F g).obj Q' ◁ (appIso (fun x : C => x) P U').inv) := by
        rw [S.braiding_naturality_right]; monoidal
    _ = _ := by
        rw [← whisker_exchange]
        simp only [cutCarry, path, listObj]; monoidal

/-- One cut after another, both behind further edges. -/
theorem cutCarry_thenCut (σ : path U ⟶ path (Q :: U)) (ξ : path U ⟶ path (Q' :: U))
    (hP : S.grading.component g (path P)) :
    cutCarry S σ hP ≫ (S.action.F g).obj Q ◁ cutCarry S ξ hP ≫
        (α_ _ _ (path (P ++ U))).inv ≫ μ (S.action.F g) Q Q' ▷ path (P ++ U) =
      cutCarry S (thenCut σ ξ) hP := by
  let FQ := (S.action.F g).obj Q
  let b : ∀ Y : C, path P ⊗ Y ⟶ (S.action.F g).obj Y ⊗ path P :=
    fun Y => (S.braiding g (path P) hP Y).hom
  let a : path (P ++ U) ⟶ path P ⊗ path U := (appIso (fun x : C => x) P U).hom
  let a' : path P ⊗ path U ⟶ path (P ++ U) := (appIso (fun x : C => x) P U).inv
  calc _ = a ⊗≫ path P ◁ σ ⊗≫ b Q ▷ path U ⊗≫ FQ ◁ (a' ≫ a) ⊗≫
        FQ ◁ path P ◁ ξ ⊗≫ FQ ◁ b Q' ▷ path U ⊗≫
        ((FQ ⊗ (S.action.F g).obj Q') ◁ a' ≫ μ (S.action.F g) Q Q' ▷ path (P ++ U)) ⊗≫
        𝟙 _ := by
        simp only [cutCarry, a, a', b, FQ, path, listObj]; monoidal
    _ = a ⊗≫ path P ◁ σ ⊗≫ (b Q ▷ path U ⊗≫ (FQ ⊗ path P) ◁ ξ) ⊗≫ FQ ◁ b Q' ▷ path U ⊗≫
        μ (S.action.F g) Q Q' ▷ (path P ⊗ path U) ⊗≫
        (S.action.F g).obj (Q ⊗ Q') ◁ a' := by
        rw [show a' ≫ a = 𝟙 _ from Iso.inv_hom_id _, whisker_exchange]; monoidal
    _ = a ⊗≫ path P ◁ σ ⊗≫ ((path P ⊗ Q) ◁ ξ ≫ b Q ▷ (Q' ⊗ path U)) ⊗≫ FQ ◁ b Q' ▷ path U ⊗≫
        μ (S.action.F g) Q Q' ▷ (path P ⊗ path U) ⊗≫
        (S.action.F g).obj (Q ⊗ Q') ◁ a' := by
        rw [whisker_exchange]; simp only [path, listObj]; monoidal
    _ = _ := by
        simp only [cutCarry, thenCut, braiding_pair S hP, a, a', b, FQ, path, listObj]
        monoidal

variable {S} in
/-- Two cuts behind further edges that are absorbed are absorbed as one. -/
theorem Fresh.thenCut_cutCarry {X F : C} {σ : path U ⟶ path (Q :: U)}
    {ξ : path U ⟶ path (Q' :: U)} {hP : S.grading.component g (path P)}
    {φ : X ⟶ F ⊗ path (P ++ U)} (h : Fresh φ (BookCells.cutCarry S σ hP))
    (h' : Fresh φ (BookCells.cutCarry S ξ hP)) :
    Fresh φ (BookCells.cutCarry S (thenCut σ ξ) hP) := by
  have := (h.then h').comp_front (μ (S.action.F g) Q Q')
  rwa [show thenCut (BookCells.cutCarry S σ hP) (BookCells.cutCarry S ξ hP) ≫
      μ (S.action.F g) Q Q' ▷ path (P ++ U) = BookCells.cutCarry S (thenCut σ ξ) hP by
    rw [← cutCarry_thenCut S σ ξ hP]; simp only [thenCut, Category.assoc]] at this

variable {S} in
/-- An edge cut behind further edges is fresh. -/
theorem Fresh.cutCarry {σ : path U ⟶ path (Q :: U)} {ξ : path U ⟶ path (Q' :: U)}
    (h : Fresh (F := Q) σ ξ) (hP : S.grading.component g (path P)) :
    Fresh (F := (S.action.F g).obj Q) (BookCells.cutCarry S σ hP)
      (BookCells.cutCarry S ξ hP) := by
  obtain ⟨θ, hθ⟩ := h
  refine ⟨(S.action.F g).map θ ≫ δ (S.action.F g) Q Q', ?_⟩
  have e : thenCut σ ξ = σ ≫ θ ▷ path U := by rw [thenCut, reassoc_of% hθ]; simp
  rw [← cancel_mono ((α_ ((S.action.F g).obj Q) ((S.action.F g).obj Q') (path (P ++ U))).inv ≫
    μ (S.action.F g) Q Q' ▷ path (P ++ U))]
  simpa [← comp_whiskerRight] using (cutCarry_thenCut S σ ξ hP).trans
    ((congrArg (BookCells.cutCarry S · hP) e).trans (cutCarry_comp_front S σ θ hP))

/-- What a cell leaves may be changed behind further edges. -/
theorem carry_comp_front (φ : path R ⊗ A ⟶ path (Z :: R')) (e : Z ⟶ Q)
    (hP : S.grading.component g (path P)) :
    BookCells.carry S (φ ≫ e ▷ path R') hP =
      BookCells.carry S φ hP ≫ (S.action.F g).map e ▷ path (P ++ R') := by
  calc _ = (appIso (fun x : C => x) P R).hom ▷ A ⊗≫ path P ◁ φ ⊗≫
        (path P ◁ e ≫ (S.braiding g (path P) hP Q).hom) ▷ path R' ⊗≫
        (S.action.F g).obj Q ◁ (appIso (fun x : C => x) P R').inv := by
        simp only [BookCells.carry, carryCell, path, listObj]; monoidal
    _ = (appIso (fun x : C => x) P R).hom ▷ A ⊗≫ path P ◁ φ ⊗≫
        (S.braiding g (path P) hP Z).hom ▷ path R' ⊗≫
        ((S.action.F g).map e ▷ (path P ⊗ path R') ≫
          (S.action.F g).obj Q ◁ (appIso (fun x : C => x) P R').inv) := by
        rw [S.braiding_naturality_right]; monoidal
    _ = _ := by
        rw [← whisker_exchange]
        simp only [BookCells.carry, carryCell, path, listObj]; monoidal

variable {S} in
/-- A fresh edge is fresh behind further edges. -/
theorem Fresh.carry {c : path R ⊗ A ⟶ path (Z :: U)} {ξ : path U ⟶ path (Q :: U)}
    (h : Fresh (F := Z) c ξ) (hP : S.grading.component g (path P)) :
    Fresh (F := (S.action.F g).obj Z) (BookCells.carry S c hP)
      (BookCells.cutCarry S ξ hP) := by
  obtain ⟨θ, hθ⟩ := h
  refine ⟨(S.action.F g).map θ ≫ δ (S.action.F g) Z Q, ?_⟩
  have e : BookCells.postCut c ξ = c ≫ θ ▷ path U := by
    rw [BookCells.postCut, reassoc_of% hθ]; simp
  rw [← cancel_mono ((α_ ((S.action.F g).obj Z) ((S.action.F g).obj Q) (path (P ++ U))).inv ≫
    μ (S.action.F g) Z Q ▷ path (P ++ U))]
  simpa [BookCells.postCut, ← comp_whiskerRight] using (carry_postCut S c ξ hP).symm.trans
    ((congrArg (BookCells.carry S · hP) e).trans (carry_comp_front S c θ hP))

/-- A cut is a step that takes the unit. -/
theorem carry_unit_cell (σ : path U ⟶ path (Q :: U')) (hP : S.grading.component g (path P)) :
    carry S ((ρ_ (path U)).hom ≫ σ) hP = (ρ_ (path (P ++ U))).hom ≫ cutCarry S σ hP := by
  simp only [carry, carryCell, cutCarry, path, listObj]
  monoidal

/-- **A cut behind passes a step.** -/
theorem exists_cutPass (φ : path U ⊗ A ⟶ path (Z :: V)) (hA : S.grading.component 1 A)
    (σ : path R ⟶ path (Q :: R)) (hm : g * h = m) (hU : S.grading.component m (path U))
    (hZ : S.grading.component g Z) (hV : S.grading.component h (path V)) :
    ∃ τ : (S.action.F m).obj Q ⊗ Z ⟶ Z ⊗ (S.action.F h).obj Q,
      postCut (U := U ++ R) (V := V ++ R) (before (.ofCrossed S) φ hA R) (cutCarry S σ hV) =
        preCut (cutCarry S σ hU) (before (.ofCrossed S) φ hA R) ≫ τ ▷ path (V ++ R) := by
  obtain ⟨τ, e, -⟩ := exchange_twoSteps S φ hA ((ρ_ (path R)).hom ≫ σ) hm hU hZ hV
  refine ⟨τ.inv, ?_⟩
  rw [← cancel_mono (τ.hom ▷ path (V ++ R))]
  simp only [Category.assoc, ← comp_whiskerRight, τ.inv_hom_id, id_whiskerRight]
  rw [carry_unit_cell, carry_unit_cell, show (S.trivialBraiding A hA (𝟙_ C)).hom =
    (ρ_ A).hom ≫ (λ_ A).inv from (NeutralBraiding.ofCrossed S).β_unit_right A hA] at e
  have key : path (U ++ R) ◁ (ρ_ A).hom ≫
      preCut (cutCarry S σ hU) (before (.ofCrossed S) φ hA R) =
      path (U ++ R) ◁ (ρ_ A).hom ≫ postCut (U := U ++ R) (V := V ++ R)
        (before (.ofCrossed S) φ hA R) (cutCarry S σ hV) ≫ τ.hom ▷ path (V ++ R) := by
    have e' := e =≫ (α_ _ Z (path (V ++ R))).inv
    simp only [Category.assoc] at e'
    refine Eq.trans (Eq.trans ?_ e') ?_
    · simp only [preCut, twoSteps, pairCell, behind_cons, behind_nil, leftCell, path, listObj]
      monoidal
    · simp only [postCut, twoSteps, frontMap, pairCell, behind_cons, behind_nil, leftCell, path,
        listObj]
      monoidal
  exact ((cancel_epi _).1 key).symm.trans (Category.comp_id _).symm

/-- **A cut behind several edges is one behind the first of a cut behind the others.** -/
theorem exists_cutCarry_cons {p : C} (σ : path U ⟶ path (Q :: U')) (hm : g * h = m)
    (hp : S.grading.component g p) (hp1 : S.grading.component g (path [p]))
    (hP : S.grading.component h (path P)) (hpP : S.grading.component m (path (p :: P))) :
    ∃ θ : (S.action.F g).obj ((S.action.F h).obj Q) ≅ (S.action.F m).obj Q,
      cutCarry S (P := p :: P) σ hpP =
        cutCarry S (P := [p]) (U := P ++ U) (U' := P ++ U') (cutCarry S σ hP) hp1 ≫
          θ.hom ▷ path (p :: (P ++ U')) := by
  obtain ⟨θ, e, -⟩ := carry_cons S ((ρ_ (path U)).hom ≫ σ) hm hp hp1 hP hpP
  refine ⟨θ, ?_⟩
  rw [carry_unit_cell, carry_unit_cell, carry_unit_cell, Category.assoc] at e
  exact (cancel_epi (ρ_ (path (p :: (P ++ U)))).hom).1 e

end Holes

end DefectTQFT.BookCells

end
