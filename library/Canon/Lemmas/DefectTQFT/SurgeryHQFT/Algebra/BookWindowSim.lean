/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.DefectTQFT.SurgeryHQFT.Algebra.BookStepSim
import Canon.Lemmas.DefectTQFT.SurgeryHQFT.Algebra.BookWindowLabels

/-!
# Windows with similar steps

Windows with similar steps factor through each other.  In a window the cut of the edge across the
first gap may be given to the triangle after it, and so may the cut of the edge to the top behind
that gap.

## Main results

* `DefectTQFT.BookCells.WindowEdges.similar_absorbs`: similar steps.
* `DefectTQFT.BookCells.WindowEdges.moveGap_absorbs`, `moveTop_absorbs`: the two moves.
-/

open CategoryTheory MonoidalCategory TensorCat Autonomous
open DefectTQFT.BookCells.Run (Absorbs Factors)

noncomputable section

universe w w' v u

namespace DefectTQFT.BookCells

section Plain

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] {A Z Z' R X : C} {U V W : List C}

/-- Similar first steps of sweeps that factor without a morphism. -/
theorem Run.Absorbs.similar_id {c : path U ⊗ A ⟶ path (Z :: V)}
    {c' : path U ⊗ A ⟶ path (Z' :: V)} {r r' : Run V W} (h : Absorbs R r r' (𝟙 X))
    (hc : Similar c c') : Absorbs R (Run.cons c r) (Run.cons c' r') (𝟙 (A ⊗ X)) :=
  (h.similar hc).congr rfl rfl (by simp)

/-- Two neighbouring steps of a sweep replaced. -/
theorem TwoFactors.absorbs_id {B Y Y' : C} {V' : List C} {φ : path U ⊗ A ⟶ path (Z :: V)}
    {ψ : path V ⊗ B ⟶ path (Y :: W)} {φ' : path U ⊗ A ⟶ path (Z' :: V')}
    {ψ' : path V' ⊗ B ⟶ path (Y' :: W)} (h : TwoFactors (𝟙 (A ⊗ B)) φ ψ φ' ψ') {W' : List C}
    (r : Run W W') :
    Absorbs R (Run.cons φ (Run.cons ψ r)) (Run.cons φ' (Run.cons ψ' r))
      (𝟙 (A ⊗ (B ⊗ Run.obj r R))) :=
  (Factors.pair h.choose_spec r).absorbs.congr rfl rfl (by simp [couponFront]; rfl)

end Plain

variable {k : Type w} [Field k] {G : Type w'} [Group G] {C : Type u} [Category.{v} C]
  [Preadditive C] [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C]
  [RightRigidCategory C] [PivotalCategoryB C] (S : BraidedGCrossed k G C) {c : G → C}
  (hc : ∀ g, S.grading.component g (c g)) (L : WindowEdges G) {i j : C}
  (hi : S.grading.component 1 i) (hj : S.grading.component 1 j)

omit [PivotalCategoryB C] in
/-- **Windows with similar steps.** -/
theorem WindowEdges.similar_absorbs (K K' : WindowCells S c L i j) (h₀ : Step.Sim K.t₀ K'.t₀)
    (h₁ : Step.Sim K.t₁ K'.t₁) (h₂ : Step.Sim K.t₂ K'.t₂) (h₃ : Step.Sim K.t₃ K'.t₃)
    (h₄ : Step.Sim K.t₄ K'.t₄) (h₅ : Step.Sim K.t₅ K'.t₅) (h₆ : Step.Sim K.t₆ K'.t₆)
    (h₇ : Step.Sim K.t₇ K'.t₇) (h₈ : Step.Sim K.t₈ K'.t₈) (h₉ : Step.Sim K.t₉ K'.t₉)
    (hs : Step.Sim K.slot K'.slot) (hs' : Step.Sim K.slot' K'.slot') (R : C) :
    Absorbs R (L.run S hc K hi hj) (L.run S hc K' hi hj)
      (𝟙 ((L.run S hc K' hi hj).obj R)) := by
  let N := NeutralBraiding.ofCrossed S
  let u (g : G) := component_path_singleton S (hc g)
  exact ((((((((((((Factors.refl (Run.nil _)).absorbs.similar_id (h₉.carry S (u L.Bq))).similar_id
    (h₈.before N (component_triangle hc L.tri₈).1 [c L.eT])).similar_id
    (h₆.before N (component_triangle hc L.tri₆).2 [c L.eT])).similar_id
    ((hs'.before N hj [c L.eT]).carry S (u L.Bc))).similar_id
    (h₇.carry S (u L.Bc))).similar_id (h₅.carry S (u L.Bc))).similar_id
    (h₄.before N (component_triangle hc L.tri₄).1 [c L.bT])).similar_id
    (h₂.before N (component_triangle hc L.tri₂).2 [c L.bT])).similar_id
    ((hs.before N hi [c L.bT]).carry S (u L.Ba))).similar_id
    (h₃.carry S (u L.Ba))).similar_id (h₁.carry S (u L.Ba))).similar_id
    (h₀.before N (component_triangle hc L.tri₀).1 [c L.pT])

omit [PivotalCategoryB C] in
/-- **The cut of the edge across the first gap given to the triangle after it**, and back. -/
theorem WindowEdges.moveGap_absorbs (K : WindowCells S c L i j) (κ : EdgeCut S (c L.ap)) (R : C) :
    Absorbs R (L.run S hc { K with t₀ := K.t₀.fallHigh (hc L.Ba) κ } hi hj)
        (L.run S hc { K with t₁ := K.t₁.riseLow κ } hi hj)
        (𝟙 ((L.run S hc K hi hj).obj R)) ∧
      Absorbs R (L.run S hc { K with t₁ := K.t₁.riseLow κ } hi hj)
        (L.run S hc { K with t₀ := K.t₀.fallHigh (hc L.Ba) κ } hi hj)
        (𝟙 ((L.run S hc K hi hj).obj R)) := by
  have h := moveCut S (U := [c L.Bp]) (φ := K.t₀.map) (ψ := K.t₁.map) κ.map
    (component_triangle hc L.tri₀).1 (component_path_singleton S (hc L.Ba))
  exact ⟨h.1.absorbs_id _, h.2.absorbs_id _⟩

omit [PivotalCategoryB C] in
/-- **The cut of the edge to the top behind the first gap given to the triangle after it**, and
back. -/
theorem WindowEdges.moveTop_absorbs (K : WindowCells S c L i j) (κ : EdgeCut S (c L.aT)) (R : C) :
    Absorbs R (L.run S hc { K with t₁ := K.t₁.riseHigh κ } hi hj)
        (L.run S hc { K with t₃ := K.t₃.fallLong κ } hi hj)
        (𝟙 ((L.run S hc K hi hj).obj R)) ∧
      Absorbs R (L.run S hc { K with t₃ := K.t₃.fallLong κ } hi hj)
        (L.run S hc { K with t₁ := K.t₁.riseHigh κ } hi hj)
        (𝟙 ((L.run S hc K hi hj).obj R)) := by
  have h := moveCutBehind S (U := [c L.ap, c L.pT]) (φ := K.t₁.map) (ψ := K.t₃.map) κ.map
    (component_path_singleton S (hc L.Ba))
  exact ⟨((h.1.absorbs_id _).cons _).congr rfl rfl (by simp; rfl),
    ((h.2.absorbs_id _).cons _).congr rfl rfl (by simp; rfl)⟩

end DefectTQFT.BookCells

end
