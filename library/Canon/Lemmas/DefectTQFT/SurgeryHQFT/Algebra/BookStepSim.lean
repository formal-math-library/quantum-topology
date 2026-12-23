/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.DefectTQFT.SurgeryHQFT.Algebra.BookRunAbsorbs
import Canon.Lemmas.DefectTQFT.SurgeryHQFT.Algebra.BookStepCutBack

/-!
# Steps up to an isomorphism of what they leave behind

Two steps are similar when they differ by an isomorphism of what they leave behind.  A trivial cut
makes a similar step.  A cut between two steps may be given to either, also inside a longer path,
up to an isomorphism.

## Main definitions

* `DefectTQFT.BookCells.Similar`, `Step.Sim`: similar steps.

## Main results

* `DefectTQFT.BookCells.Step.sim_fallHigh_trivial`, `sim_riseHigh_trivial`,
  `sim_riseLow_trivial`: trivial cuts.
* `DefectTQFT.BookCells.Run.Absorbs.similar`: a sweep with similar steps.
* `DefectTQFT.BookCells.moveCut`, `moveCutBehind`: a cut given to the step after it.
-/

open CategoryTheory MonoidalCategory TensorCat Autonomous
open Functor.LaxMonoidal Functor.OplaxMonoidal
open DefectTQFT.BookCells.Run (twoSteps frontMap)

noncomputable section

universe w w' v u

namespace DefectTQFT.BookCells

section Plain

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] {A Z Z' Z'' Q : C} {U U' V W : List C}

/-- The two steps differ by an isomorphism of what they leave behind. -/
def Similar (φ : path U ⊗ A ⟶ path (Z :: V)) (ψ : path U ⊗ A ⟶ path (Z' :: V)) : Prop :=
  ∃ θ : Z' ≅ Z, φ = ψ ≫ θ.hom ▷ path V

/-- A step is similar to itself. -/
theorem Similar.refl (φ : path U ⊗ A ⟶ path (Z :: V)) : Similar φ φ :=
  ⟨Iso.refl _, by simp [path]⟩

/-- Similarity is symmetric. -/
theorem Similar.symm {φ : path U ⊗ A ⟶ path (Z :: V)} {ψ : path U ⊗ A ⟶ path (Z' :: V)}
    (h : Similar φ ψ) : Similar ψ φ := by
  obtain ⟨θ, rfl⟩ := h
  exact ⟨θ.symm, by simp [path, ← comp_whiskerRight]⟩

/-- Similarity is transitive. -/
theorem Similar.trans {φ : path U ⊗ A ⟶ path (Z :: V)} {ψ : path U ⊗ A ⟶ path (Z' :: V)}
    {χ : path U ⊗ A ⟶ path (Z'' :: V)} (h : Similar φ ψ) (h' : Similar ψ χ) : Similar φ χ := by
  obtain ⟨θ, rfl⟩ := h
  obtain ⟨θ', rfl⟩ := h'
  exact ⟨θ' ≪≫ θ, by simp [path]⟩

/-- Similar steps stay similar before further edges. -/
theorem Similar.before (N : NeutralBraiding C) {φ : path U ⊗ A ⟶ path (Z :: V)}
    {ψ : path U ⊗ A ⟶ path (Z' :: V)} (h : Similar φ ψ) (hA : N.mem A) (R : List C) :
    Similar (V := V ++ R) (BookCells.before N φ hA R) (BookCells.before N ψ hA R) := by
  obtain ⟨θ, rfl⟩ := h
  refine ⟨θ, ?_⟩
  calc _ = (appIso (fun x : C => x) U R).hom ▷ A ≫ rightCell N ψ hA (path R) ≫
        (α_ Z' (path V) (path R)).hom ≫
          (θ.hom ▷ (path V ⊗ path R) ≫ Z ◁ (appIso (fun x : C => x) V R).inv) := by
        simp only [BookCells.before, rightCell, path, List.cons_append, appIso_cons_inv, listObj]
        monoidal
    _ = _ := by
        rw [← whisker_exchange]
        simp only [BookCells.before, rightCell, path, List.cons_append, appIso_cons_inv, listObj]
        monoidal

/-- Similar steps stay similar after a cut. -/
theorem Similar.preCut {φ : path U' ⊗ A ⟶ path (Z :: V)} {ψ : path U' ⊗ A ⟶ path (Z' :: V)}
    (h : Similar φ ψ) (σ : path U ⟶ path (Q :: U')) :
    Similar (BookCells.preCut σ φ) (BookCells.preCut σ ψ) := by
  obtain ⟨θ, rfl⟩ := h
  exact ⟨whiskerLeftIso Q θ, preCut_front σ ψ θ.hom⟩

/-- Similar steps stay similar before a cut. -/
theorem Similar.postCut {φ : path U ⊗ A ⟶ path (Z :: V)} {ψ : path U ⊗ A ⟶ path (Z' :: V)}
    (h : Similar φ ψ) (σ : path V ⟶ path (Q :: W)) :
    Similar (BookCells.postCut φ σ) (BookCells.postCut ψ σ) := by
  obtain ⟨θ, rfl⟩ := h
  exact ⟨whiskerRightIso θ Q, postCut_front ψ θ.hom σ⟩

/-- A trivial cut after a step. -/
theorem similar_postCut_unit (φ : path U ⊗ A ⟶ path (Z :: V)) (σ : path V ⟶ path (Q :: V))
    (e : 𝟙_ C ≅ Q) (hσ : σ = (λ_ (path V)).inv ≫ e.hom ▷ path V) :
    Similar (BookCells.postCut φ σ) φ := by
  refine ⟨(ρ_ Z).symm ≪≫ whiskerLeftIso Z e, ?_⟩
  subst hσ
  simp only [BookCells.postCut, path, listObj, Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom]
  monoidal

/-- A trivial cut before a step. -/
theorem similar_preCut_unit (φ : path U ⊗ A ⟶ path (Z :: V)) :
    Similar (BookCells.preCut (λ_ (path U)).inv φ) φ := by
  refine ⟨(λ_ Z).symm, ?_⟩
  calc _ = 𝟙 (path U ⊗ A) ⊗≫ 𝟙_ C ◁ φ ⊗≫ 𝟙 ((𝟙_ C ⊗ Z) ⊗ path V) := by
        simp only [BookCells.preCut, path, listObj]; monoidal
    _ = _ := by simp only [path, listObj, Iso.symm_hom]; monoidal

/-- The cut of an edge by nothing is trivial. -/
theorem cutEdge_unit (x : C) (R : List C) :
    cutEdge (λ_ x).inv R = (λ_ (path (x :: R))).inv := by
  simp only [cutEdge, path, listObj]; monoidal

/-- Two steps are two steps. -/
theorem TwoFactors.refl {B X : C} (φ : path U ⊗ A ⟶ path (Z :: V))
    (ψ : path V ⊗ B ⟶ path (X :: W)) : TwoFactors (𝟙 (A ⊗ B)) φ ψ φ ψ :=
  ⟨𝟙 _, by simp [frontMap, path]⟩

/-- Steps may be replaced by similar ones in a factorisation of two steps. -/
theorem TwoFactors.similar {A' B B' X X' X₁ X₁' Z₁ Z₁' : C} {V' : List C}
    {φ : path U ⊗ A ⟶ path (Z :: V)}
    {ψ : path V ⊗ B ⟶ path (X :: W)} {φ' : path U ⊗ A' ⟶ path (Z' :: V')}
    {ψ' : path V' ⊗ B' ⟶ path (X' :: W)} {f : A' ⊗ B' ⟶ A ⊗ B}
    {φ₁ : path U ⊗ A ⟶ path (Z₁ :: V)} {ψ₁ : path V ⊗ B ⟶ path (X₁ :: W)}
    {φ₁' : path U ⊗ A' ⟶ path (Z₁' :: V')} {ψ₁' : path V' ⊗ B' ⟶ path (X₁' :: W)}
    (h : TwoFactors f φ ψ φ' ψ') (h₁ : Similar φ₁ φ) (h₂ : Similar ψ₁ ψ)
    (h₃ : Similar φ₁' φ') (h₄ : Similar ψ₁' ψ') : TwoFactors f φ₁ ψ₁ φ₁' ψ₁' := by
  obtain ⟨θ₁, rfl⟩ := h₁
  obtain ⟨θ₂, rfl⟩ := h₂
  obtain ⟨θ₃, rfl⟩ := h₃
  obtain ⟨θ₄, rfl⟩ := h₄
  exact (h.left θ₁.hom θ₂.hom).right θ₃.hom_inv_id θ₄.hom_inv_id

/-- A sweep with a similar first step. -/
theorem Run.Absorbs.similar {R X Y : C} {c : path U ⊗ A ⟶ path (Z :: V)}
    {c' : path U ⊗ A ⟶ path (Z' :: V)} {r r' : Run V W} {g : Y ⟶ X}
    (h : Run.Absorbs R r r' g) (hc : Similar c c') :
    Run.Absorbs R (Run.cons c r) (Run.cons c' r') (A ◁ g) := by
  obtain ⟨θ, hθ⟩ := hc
  obtain ⟨e, e', hf⟩ := h
  subst e e'
  have hf' : Run.Factors r r' g := by simpa using hf
  have h := ((Run.Factors.step hθ r).trans (Run.Factors.cons c' hf')).absorbs
  exact h.congr rfl rfl (by
    refine Eq.trans ?_ ((Category.id_comp _).trans (Category.comp_id _)).symm
    exact (Category.comp_id _).symm)

end Plain

section Holes

variable {k : Type w} [Field k] {G : Type w'} [Group G] {C : Type u} [Category.{v} C]
  [Preadditive C] [Linear k C] [MonoidalCategory C] (S : BraidedGCrossed k G C)
  {g : G} {A B Z Z' X a x : C} {P U V V' W : List C}

/-- Similar steps stay similar behind further edges. -/
theorem Similar.carry {φ : path U ⊗ A ⟶ path (Z :: V)} {ψ : path U ⊗ A ⟶ path (Z' :: V)}
    (h : Similar φ ψ) (hP : S.grading.component g (path P)) :
    Similar (V := P ++ V) (BookCells.carry S φ hP) (BookCells.carry S ψ hP) := by
  obtain ⟨θ, rfl⟩ := h
  refine ⟨(S.action.F g).mapIso θ, ?_⟩
  let F := S.action.F g
  calc _ = (appIso (fun x : C => x) P U).hom ▷ A ⊗≫ path P ◁ ψ ⊗≫
        (path P ◁ θ.hom ≫ (S.braiding g (path P) hP Z).hom) ▷ path V ⊗≫
        F.obj Z ◁ (appIso (fun x : C => x) P V).inv := by
        simp only [BookCells.carry, carryCell, F, path, listObj]; monoidal
    _ = (appIso (fun x : C => x) P U).hom ▷ A ⊗≫ path P ◁ ψ ⊗≫
        (S.braiding g (path P) hP Z').hom ▷ path V ⊗≫
        (F.map θ.hom ▷ (path P ⊗ path V) ≫
          F.obj Z ◁ (appIso (fun x : C => x) P V).inv) := by
        rw [S.braiding_naturality_right g (path P) hP θ.hom]
        simp only [F]; monoidal
    _ = _ := by
        rw [← whisker_exchange]
        simp only [BookCells.carry, carryCell, F, path, listObj, Functor.mapIso_hom]
        monoidal

/-- A trivial cut behind an edge. -/
theorem cutCarry_unit (hp : S.grading.component g (path [a])) (R : List C) :
    cutCarry S (cutEdge (λ_ x).inv R) hp =
      (λ_ (path (a :: x :: R))).inv ≫ ε (S.action.F g) ▷ path (a :: x :: R) := by
  have hu : (S.braiding g (path [a]) hp (𝟙_ C)).hom =
      (ρ_ (path [a])).hom ≫ (λ_ (path [a])).inv ≫ ε (S.action.F g) ▷ path [a] := by
    rw [← reassoc_of% S.braiding_unit_right g (path [a]) hp, ← comp_whiskerRight,
      Functor.Monoidal.η_ε]
    simp
  rw [cutEdge_unit]
  simp only [cutCarry, hu, path, List.cons_append, List.nil_append, appIso_cons_hom,
    appIso_cons_inv, appIso_nil_hom, appIso_nil_inv, listObj]
  monoidal

/-- **A cut behind an edge, between a step before a further edge and one behind the first**, may
be given to the second of them. -/
theorem moveCut {y : C} {φ : path U ⊗ A ⟶ path [Z, a, x]}
    {ψ : path [x, y] ⊗ B ⟶ path (X :: W)} {Q : C} (κ : x ⟶ Q ⊗ x)
    (hA : (NeutralBraiding.ofCrossed S).mem A) (ha : S.grading.component g (path [a])) :
    TwoFactors (𝟙 (A ⊗ B))
        (before (.ofCrossed S) (postCut φ (cutCarry S (cutEdge κ []) ha)) hA [y])
        (carry S (P := [a]) ψ ha)
        (before (.ofCrossed S) φ hA [y]) (carry S (P := [a]) (preCut (cutEdge κ [y]) ψ) ha) ∧
      TwoFactors (𝟙 (A ⊗ B))
        (before (.ofCrossed S) φ hA [y]) (carry S (P := [a]) (preCut (cutEdge κ [y]) ψ) ha)
        (before (.ofCrossed S) (postCut φ (cutCarry S (cutEdge κ []) ha)) hA [y])
        (carry S (P := [a]) ψ ha) := by
  have e₁ : Similar (V := [a, x, y])
      (before (.ofCrossed S) (postCut φ (cutCarry S (cutEdge κ []) ha)) hA [y])
      (postCut (before (.ofCrossed S) φ hA [y]) (cutCarry S (P := [a]) (cutEdge κ [y]) ha)) := by
    refine ⟨Iso.refl _, ?_⟩
    rw [before_postCut, cutBefore_cutCarry]
    simp [path]
  have e₂ : Similar (carry S (P := [a]) (preCut (cutEdge κ [y]) ψ) ha)
      (preCut (cutCarry S (P := [a]) (cutEdge κ [y]) ha) (carry S (P := [a]) ψ ha)) :=
    ⟨⟨μ (S.action.F g) Q X, δ (S.action.F g) Q X, Functor.Monoidal.μ_δ _ _ _,
      Functor.Monoidal.δ_μ _ _ _⟩, carry_preCut S (P := [a]) _ ψ ha⟩
  exact ⟨(TwoFactors.move (TwoFactors.refl _ _)).similar e₁ (.refl _) (.refl _) e₂,
    (TwoFactors.moveRightBack (TwoFactors.refl _ _)).similar (.refl _) e₂ e₁ (.refl _)⟩

/-- A cut between two steps behind further edges may be given to the second of them. -/
theorem moveCutBehind {y : C} {φ : path U ⊗ A ⟶ path [Z, x]}
    {ψ : path [x] ⊗ B ⟶ path (X :: W)} {Q : C} (κ : x ⟶ Q ⊗ x)
    (ha : S.grading.component g (path [y])) :
    TwoFactors (𝟙 (A ⊗ B)) (carry S (postCut φ (cutEdge κ [])) ha) (carry S ψ ha)
        (carry S φ ha) (carry S (preCut (cutEdge κ []) ψ) ha) ∧
      TwoFactors (𝟙 (A ⊗ B)) (carry S φ ha) (carry S (preCut (cutEdge κ []) ψ) ha)
        (carry S (postCut φ (cutEdge κ [])) ha) (carry S ψ ha) := by
  have h₁ : TwoFactors (𝟙 (A ⊗ B)) (postCut φ (cutEdge κ [])) ψ φ (preCut (cutEdge κ []) ψ) :=
    TwoFactors.move (TwoFactors.refl _ _)
  have h₂ : TwoFactors (𝟙 (A ⊗ B)) φ (preCut (cutEdge κ []) ψ) (postCut φ (cutEdge κ [])) ψ :=
    TwoFactors.moveRightBack (TwoFactors.refl _ _)
  obtain ⟨_, h₁⟩ := h₁
  obtain ⟨_, h₂⟩ := h₂
  exact ⟨⟨_, carry_twoSteps S h₁ ha⟩, ⟨_, carry_twoSteps S h₂ ha⟩⟩

end Holes

namespace Step

variable {k : Type w} [Field k] {G : Type w'} [Group G] {C : Type u} [Category.{v} C]
  [Preadditive C] [Linear k C] [MonoidalCategory C] {S : BraidedGCrossed k G C} {z g : G}
  {U V : List C} {A a b x : C}

/-- The two steps are similar. -/
def Sim (φ ψ : Step S z U A V) : Prop :=
  Similar φ.map ψ.map

/-- A step with its upper short edge cut trivially. -/
theorem sim_fallHigh_trivial (φ : Step S 1 U A [a, x]) (ha : S.grading.component g a)
    (K : EdgeCut S x) (hK : K = ⟨𝟙_ C, S.grading.unit_mem, (λ_ x).inv⟩) :
    Sim (φ.fallHigh ha K) φ := by
  subst hK
  exact similar_postCut_unit _ _ (Functor.Monoidal.εIso (S.action.F g))
    (cutCarry_unit S (component_path_singleton S ha) [])

/-- A step with its long edge cut trivially after it. -/
theorem sim_riseHigh_trivial (φ : Step S 1 U A [x]) (K : EdgeCut S x)
    (hK : K = ⟨𝟙_ C, S.grading.unit_mem, (λ_ x).inv⟩) : Sim (φ.riseHigh K) φ := by
  subst hK
  exact similar_postCut_unit _ _ (Iso.refl _) ((cutEdge_unit x []).trans (by simp [path]))

/-- A step with its lower short edge cut trivially. -/
theorem sim_riseLow_trivial (φ : Step S 1 [x, b] A V) (K : EdgeCut S x)
    (hK : K = ⟨𝟙_ C, S.grading.unit_mem, (λ_ x).inv⟩) : Sim (φ.riseLow K) φ := by
  subst hK
  show Similar (preCut (cutEdge (λ_ x).inv [b]) φ.map) φ.map
  rw [cutEdge_unit]
  exact similar_preCut_unit _

end Step

end DefectTQFT.BookCells

end
