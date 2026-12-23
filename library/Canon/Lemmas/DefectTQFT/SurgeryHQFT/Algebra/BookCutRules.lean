/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.DefectTQFT.SurgeryHQFT.Algebra.BookCutRun

/-!
# Two steps of a sweep inside a longer path

A factorisation of two neighbouring steps holds also before and behind further edges.  A flip of
two cells without holes is one, and so is an exchange of two steps at separate places, in both
directions.

## Main results

* `DefectTQFT.BookCells.before_twoSteps`, `carry_twoSteps`: the two lifts.
* `DefectTQFT.BookCells.plain_twoSteps`: cells without holes.
* `DefectTQFT.BookCells.exchange_twoSteps`: the exchange of two steps.
-/

open CategoryTheory MonoidalCategory TensorCat Autonomous
open Functor.LaxMonoidal Functor.OplaxMonoidal
open DefectTQFT.BookCells.Run (twoSteps frontMap)

noncomputable section

universe w w' v u

namespace DefectTQFT.BookCells

section Plain

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] (N : NeutralBraiding C)
  {A A' B B' Z Z' X X' : C} {U V V' W : List C}

/-- A morphism of two things in front, before further edges. -/
theorem before_frontMap {D : C} (x : path U ⊗ D ⟶ path (Z' :: X' :: W)) (hD : N.mem D)
    (τ : Z' ⊗ X' ⟶ Z ⊗ X) (R : List C) :
    before N (x ≫ frontMap τ W) hD R = before N x hD R ≫ frontMap τ (W ++ R) := by
  calc before N (x ≫ frontMap τ W) hD R
      = (appIso _ U R).hom ▷ D ≫ rightCell N x hD (path R) ⊗≫
          (τ ▷ (path W ⊗ path R) ≫ (Z ⊗ X) ◁ (appIso _ W R).inv) ⊗≫
          𝟙 (Z ⊗ (X ⊗ path (W ++ R))) := by
        simp only [before, rightCell, Run.frontMap, path, List.cons_append, appIso_cons_inv,
          listObj]
        monoidal
    _ = _ := by
        rw [← whisker_exchange]
        simp only [before, rightCell, Run.frontMap, path, List.cons_append, appIso_cons_inv,
          listObj]
        monoidal

/-- **Two steps before further edges.** -/
theorem before_twoSteps {φ : path U ⊗ A ⟶ path (Z :: V)} {ψ : path V ⊗ B ⟶ path (X :: W)}
    {φ' : path U ⊗ A' ⟶ path (Z' :: V')} {ψ' : path V' ⊗ B' ⟶ path (X' :: W)}
    {f : A' ⊗ B' ⟶ A ⊗ B} {τ : Z' ⊗ X' ⟶ Z ⊗ X}
    (h : path U ◁ f ≫ twoSteps φ ψ = twoSteps φ' ψ' ≫ frontMap τ W)
    (hA : N.mem A) (hB : N.mem B) (hA' : N.mem A') (hB' : N.mem B') (R : List C) :
    path (U ++ R) ◁ f ≫
        twoSteps (U := U ++ R) (V := V ++ R) (W := W ++ R) (Z := Z) (X := X)
          (before N φ hA R) (before N ψ hB R) =
      twoSteps (U := U ++ R) (V := V' ++ R) (W := W ++ R) (Z := Z') (X := X')
          (before N φ' hA' R) (before N ψ' hB' R) ≫ frontMap τ (W ++ R) := by
  have e : ∀ {D E : C} {Y₁ Y₂ : C} {V₀ : List C} (φ₀ : path U ⊗ D ⟶ path (Y₁ :: V₀))
      (ψ₀ : path V₀ ⊗ E ⟶ path (Y₂ :: W)) (hD : N.mem D) (hE : N.mem E),
      twoSteps (U := U ++ R) (V := V₀ ++ R) (W := W ++ R) (Z := Y₁) (X := Y₂)
          (before N φ₀ hD R) (before N ψ₀ hE R) =
        before N (twoSteps φ₀ ψ₀) (N.tensor_mem hD hE) R := by
    intro D E Y₁ Y₂ V₀ φ₀ ψ₀ hD hE
    refine Eq.trans ?_ (before_pairCell N φ₀ (behind [Y₁] ψ₀) hD hE R).symm
    exact congrArg (pairCell (before N φ₀ hD R)) (before_behind N Y₁ ψ₀ hE R).symm
  rw [e φ ψ hA hB, e φ' ψ' hA' hB',
    whiskerLeft_before N f _ _ (N.tensor_mem hA' hB'), ← before_frontMap, h]

variable {k : Type w} [Semiring k] [Preadditive C] [Linear k C] [MonoidalPreadditive C]
  [MonoidalLinear k C] {d : k}

/-- A cell without a hole, leaving the unit behind. -/
def plain (φ : path U ⊗ A ⟶ path V) : path U ⊗ A ⟶ path (𝟙_ C :: V) :=
  φ ≫ (λ_ (path V)).inv

/-- **A flip of two cells without holes.** -/
theorem plain_twoSteps {φ : path U ⊗ A ⟶ path V} {ψ : path V ⊗ B ⟶ path W}
    {φ' : path U ⊗ A' ⟶ path V'} {ψ' : path V' ⊗ B' ⟶ path W} {f : A' ⊗ B' ⟶ A ⊗ B}
    (h : path U ◁ f ≫ pairCell φ ψ = d • pairCell φ' ψ') :
    path U ◁ f ≫ twoSteps (plain φ) (plain ψ) =
      twoSteps (plain φ') (plain ψ') ≫ frontMap (d • 𝟙 (𝟙_ C ⊗ 𝟙_ C)) W := by
  have e : ∀ {D E : C} {V₀ : List C} (φ₀ : path U ⊗ D ⟶ path V₀) (ψ₀ : path V₀ ⊗ E ⟶ path W),
      twoSteps (plain φ₀) (plain ψ₀) =
        pairCell φ₀ ψ₀ ≫ (λ_ (path W)).inv ≫ (λ_ (𝟙_ C ⊗ path W)).inv := by
    intro D E V₀ φ₀ ψ₀
    simp only [Run.twoSteps, plain, pairCell, behind_cons, behind_nil, leftCell, path, listObj]
    monoidal
  rw [e φ ψ, e φ' ψ', reassoc_of% h]
  simp [frontMap, MonoidalLinear.smul_whiskerRight, Linear.comp_smul, Linear.smul_comp, path]

end Plain

section Holes

variable {k : Type w} [Field k] {G : Type w'} [Group G] {C : Type u} [Category.{v} C]
  [Preadditive C] [Linear k C] [MonoidalCategory C] (S : BraidedGCrossed k G C)
  {g h m : G} {A A' B B' Z Z' X X' : C} {U V V' W P R R' : List C}

/-- What two steps leave behind passes a piece of path. -/
def carryFront (hP : S.grading.component g (path P)) (Z X : C) (W : List C) :
    path P ⊗ path (Z :: X :: W) ⟶
      path ((S.action.F g).obj Z :: (S.action.F g).obj X :: (P ++ W)) :=
  path P ◁ (α_ Z X (path W)).inv ≫ (α_ (path P) (Z ⊗ X) (path W)).inv ≫
    (S.braiding g (path P) hP (Z ⊗ X)).hom ▷ path W ≫ δ (S.action.F g) Z X ▷ path P ▷ path W ≫
    (α_ _ (path P) (path W)).hom ≫ (α_ _ _ _).hom ≫
    (S.action.F g).obj Z ◁ (S.action.F g).obj X ◁ (appIso _ P W).inv

/-- Two steps behind further edges in one. -/
theorem twoSteps_carry (φ : path U ⊗ A ⟶ path (Z :: V)) (ψ : path V ⊗ B ⟶ path (X :: W))
    (hP : S.grading.component g (path P)) :
    twoSteps (carry S φ hP) (carry S ψ hP) =
      (appIso _ P U).hom ▷ (A ⊗ B) ≫ leftCell (twoSteps φ ψ) (path P) ≫
        carryFront S hP Z X W := by
  let F := S.action.F g
  let b : ∀ Y : C, path P ⊗ Y ⟶ F.obj Y ⊗ path P := fun Y => (S.braiding g (path P) hP Y).hom
  have hf : (b (Z ⊗ X)) ≫ δ F Z X ▷ path P =
      (α_ (path P) Z X).inv ≫ b Z ▷ X ≫ (α_ _ _ _).hom ≫ F.obj Z ◁ b X ≫ (α_ _ _ _).inv := by
    have := S.hexagon_forward g (path P) hP Z X
    rw [Iso.eq_inv_comp, ← cancel_mono (α_ (F.obj Z) (F.obj X) (path P)).hom]
    simpa [F, b] using this
  have e : carryFront S hP Z X W = 𝟙 _ ⊗≫ (b (Z ⊗ X) ≫ δ F Z X ▷ path P) ▷ path W ⊗≫
      F.obj Z ◁ F.obj X ◁ (appIso _ P W).inv := by
    simp only [carryFront, b, F, path, listObj]; monoidal
  rw [e, hf]
  calc _ = (appIso _ P U).hom ▷ (A ⊗ B) ≫
        (𝟙 _ ⊗≫ path P ◁ φ ▷ B ⊗≫ b Z ▷ (path V ⊗ B) ⊗≫
          F.obj Z ◁ ((appIso (fun x : C => x) P V).inv ≫ (appIso _ P V).hom) ▷ B ⊗≫
          (F.obj Z ⊗ path P) ◁ ψ ⊗≫
          F.obj Z ◁ b X ▷ path W ⊗≫ F.obj Z ◁ F.obj X ◁ (appIso _ P W).inv) := by
        simp only [Run.twoSteps, pairCell, carry, carryCell, behind_cons, behind_nil, leftCell,
          path, listObj, comp_whiskerRight, MonoidalCategory.whiskerLeft_comp, Category.assoc,
          b, F]
        rw [← associator_inv_naturality_left_assoc]
        monoidal
    _ = (appIso _ P U).hom ▷ (A ⊗ B) ≫
        (𝟙 _ ⊗≫ path P ◁ φ ▷ B ⊗≫ (b Z ▷ (path V ⊗ B) ≫ (F.obj Z ⊗ path P) ◁ ψ) ⊗≫
          F.obj Z ◁ b X ▷ path W ⊗≫ F.obj Z ◁ F.obj X ◁ (appIso _ P W).inv) := by
        rw [Iso.inv_hom_id]; monoidal
    _ = _ := by
        rw [← whisker_exchange]
        simp only [Run.twoSteps, pairCell, behind_cons, behind_nil, leftCell, path, listObj]
        monoidal

/-- **Two steps behind further edges.** -/
theorem carry_twoSteps {φ : path U ⊗ A ⟶ path (Z :: V)} {ψ : path V ⊗ B ⟶ path (X :: W)}
    {φ' : path U ⊗ A' ⟶ path (Z' :: V')} {ψ' : path V' ⊗ B' ⟶ path (X' :: W)}
    {f : A' ⊗ B' ⟶ A ⊗ B} {τ : Z' ⊗ X' ⟶ Z ⊗ X}
    (h : path U ◁ f ≫ twoSteps φ ψ = twoSteps φ' ψ' ≫ frontMap τ W)
    (hP : S.grading.component g (path P)) :
    path (P ++ U) ◁ f ≫ twoSteps (carry S φ hP) (carry S ψ hP) =
      twoSteps (carry S φ' hP) (carry S ψ' hP) ≫
        frontMap (μ (S.action.F g) Z' X' ≫ (S.action.F g).map τ ≫ δ (S.action.F g) Z X)
          (P ++ W) := by
  let F := S.action.F g
  have hn : path P ◁ frontMap τ W ≫ carryFront S hP Z X W =
      carryFront S hP Z' X' W ≫
        frontMap (μ F Z' X' ≫ F.map τ ≫ δ F Z X) (P ++ W) := by
    calc path P ◁ frontMap τ W ≫ carryFront S hP Z X W
        = 𝟙 _ ⊗≫ (path P ◁ τ ≫ (S.braiding g (path P) hP (Z ⊗ X)).hom) ▷ path W ⊗≫
            δ F Z X ▷ (path P ⊗ path W) ⊗≫ F.obj Z ◁ F.obj X ◁ (appIso _ P W).inv := by
          simp only [carryFront, Run.frontMap, F, path, listObj]; monoidal
      _ = 𝟙 _ ⊗≫ ((S.braiding g (path P) hP (Z' ⊗ X')).hom ≫
            (δ F Z' X' ≫ μ F Z' X') ▷ path P ≫ F.map τ ▷ path P) ▷ path W ⊗≫
            δ F Z X ▷ (path P ⊗ path W) ⊗≫ F.obj Z ◁ F.obj X ◁ (appIso _ P W).inv := by
          rw [S.braiding_naturality_right, Functor.Monoidal.δ_μ]; simp [F]
      _ = 𝟙 _ ⊗≫ ((S.braiding g (path P) hP (Z' ⊗ X')).hom ≫ δ F Z' X' ▷ path P) ▷ path W ⊗≫
            ((μ F Z' X' ≫ F.map τ ≫ δ F Z X) ▷ (path P ⊗ path W) ≫
              (F.obj Z ⊗ F.obj X) ◁ (appIso _ P W).inv) ⊗≫ 𝟙 _ := by monoidal
      _ = _ := by
          rw [← whisker_exchange]
          simp only [carryFront, Run.frontMap, F, path, listObj]; monoidal
  rw [twoSteps_carry, twoSteps_carry, whisker_exchange_assoc, leftCell, leftCell]
  simp only [Category.assoc]
  rw [associator_naturality_right_assoc, ← MonoidalCategory.whiskerLeft_comp_assoc, h,
    MonoidalCategory.whiskerLeft_comp, Category.assoc, hn]

/-- **Two steps at separate places** may be taken in either order, the objects exchanged or
exchanged back: what they leave behind crosses. -/
theorem exchange_twoSteps (φ : path U ⊗ A ⟶ path (Z :: V)) (hA : S.grading.component 1 A)
    (ψ : path R ⊗ B ⟶ path (X :: R')) (hm : g * h = m) (hU : S.grading.component m (path U))
    (hZ : S.grading.component g Z) (hV : S.grading.component h (path V)) :
    ∃ τ : Z ⊗ (S.action.F h).obj X ≅ (S.action.F m).obj X ⊗ Z,
      path (U ++ R) ◁ (S.trivialBraiding A hA B).hom ≫
          twoSteps (carry S ψ hU) (before (.ofCrossed S) φ hA R') =
        twoSteps (U := U ++ R) (V := V ++ R) (before (.ofCrossed S) φ hA R) (carry S ψ hV) ≫
          frontMap τ.hom (V ++ R') ∧
      path (U ++ R) ◁ (S.trivialBraiding A hA B).inv ≫
          twoSteps (U := U ++ R) (V := V ++ R) (before (.ofCrossed S) φ hA R) (carry S ψ hV) =
        twoSteps (carry S ψ hU) (before (.ofCrossed S) φ hA R') ≫
          frontMap τ.inv (V ++ R') := by
  subst hm
  let τ : Z ⊗ (S.action.F h).obj X ≅ (S.action.F (g * h)).obj X ⊗ Z :=
    S.braiding g Z hZ _ ≪≫ whiskerRightIso ((S.action.γ g h).app X) Z
  have e : path (U ++ R) ◁ (S.trivialBraiding A hA B).hom ≫
      twoSteps (carry S ψ hU) (before (.ofCrossed S) φ hA R') =
      twoSteps (U := U ++ R) (V := V ++ R) (before (.ofCrossed S) φ hA R) (carry S ψ hV) ≫
        frontMap τ.hom (V ++ R') :=
    (hole_interchange S hA φ ψ hU hZ hV).symm
  refine ⟨τ, e, ?_⟩
  calc _ = path (U ++ R) ◁ (S.trivialBraiding A hA B).inv ≫
        (twoSteps (U := U ++ R) (V := V ++ R) (before (.ofCrossed S) φ hA R) (carry S ψ hV) ≫
          frontMap τ.hom (V ++ R')) ≫ frontMap τ.inv (V ++ R') := by
        simp [Run.frontMap, ← comp_whiskerRight_assoc]
    _ = _ := by
        rw [← e]
        simp [← MonoidalCategory.whiskerLeft_comp_assoc]

/-- A step behind several edges is one behind the first of a step behind the others, up to
the composition of the action on what it leaves behind. -/
theorem carry_cons {p : C} {B : C} (ψ : path R ⊗ B ⟶ path (X :: R')) (hm : g * h = m)
    (hp : S.grading.component g p) (hp1 : S.grading.component g (path [p]))
    (hP : S.grading.component h (path P)) (hpP : S.grading.component m (path (p :: P))) :
    ∃ θ : (S.action.F g).obj ((S.action.F h).obj X) ≅ (S.action.F m).obj X,
      carry S (P := p :: P) ψ hpP =
        carry S (P := [p]) (R := P ++ R) (R' := P ++ R') (carry S ψ hP) hp1 ≫
          θ.hom ▷ path (p :: (P ++ R')) ∧
      carry S (P := [p]) (R := P ++ R) (R' := P ++ R') (carry S ψ hP) hp1 =
        carry S (P := p :: P) ψ hpP ≫ θ.inv ▷ path (p :: (P ++ R')) := by
  subst hm
  let θ : (S.action.F g).obj ((S.action.F h).obj X) ≅ (S.action.F (g * h)).obj X :=
    (S.action.γ g h).app X
  have hu : (S.braiding g (path [p]) hp1 ((S.action.F h).obj X)).hom =
      (ρ_ p).hom ▷ _ ≫ (S.braiding g p hp ((S.action.F h).obj X)).hom ≫ _ ◁ (ρ_ p).inv := by
    rw [← Category.assoc, S.braiding_naturality_left g hp1 hp (ρ_ p).hom ((S.action.F h).obj X)]
    simp
  let b₁ := (S.braiding g p hp ((S.action.F h).obj X)).hom
  let b₂ := (S.braiding h (path P) hP X).hom
  let F₁ := (S.action.F g).obj ((S.action.F h).obj X)
  let aR := (appIso (fun x : C => x) P R).hom
  let aR' := (appIso (fun x : C => x) P R').inv
  have e : carry S (P := p :: P) ψ hpP =
      carry S (P := [p]) (R := P ++ R) (R' := P ++ R') (carry S ψ hP) hp1 ≫
        θ.hom ▷ path (p :: (P ++ R')) := by
    calc _ = 𝟙 ((p ⊗ path (P ++ R)) ⊗ B) ⊗≫ p ◁ aR ▷ B ⊗≫ (p ⊗ path P) ◁ ψ ⊗≫
          p ◁ b₂ ▷ path R' ⊗≫ b₁ ▷ (path P ⊗ path R') ⊗≫
          (θ.hom ▷ (p ⊗ (path P ⊗ path R')) ≫
            (S.action.F (g * h)).obj X ◁ (p ◁ aR')) ⊗≫
          𝟙 ((S.action.F (g * h)).obj X ⊗ (p ⊗ path (P ++ R'))) := by
          simp only [carry, carryCell, θ, b₁, b₂, aR, aR', path, List.cons_append, appIso_cons_hom,
            appIso_cons_inv, listObj,
            braiding_tensor_hom S hp hP, Iso.app_hom]
          monoidal
      _ = 𝟙 ((p ⊗ path (P ++ R)) ⊗ B) ⊗≫ p ◁ aR ▷ B ⊗≫ (p ⊗ path P) ◁ ψ ⊗≫
          p ◁ b₂ ▷ path R' ⊗≫ (b₁ ▷ (path P ⊗ path R') ≫
            (F₁ ⊗ p) ◁ aR') ⊗≫ θ.hom ▷ (p ⊗ path (P ++ R')) ⊗≫ 𝟙 _ := by
          rw [← whisker_exchange]; monoidal
      _ = _ := by
          rw [← whisker_exchange]
          simp only [carry, carryCell, hu, θ, b₁, b₂, F₁, aR, aR', path, List.cons_append,
            List.nil_append, appIso_cons_hom, appIso_cons_inv, appIso_nil_hom, appIso_nil_inv,
            listObj, Iso.app_hom]
          monoidal
  refine ⟨θ, e, ?_⟩
  rw [e, Category.assoc, ← comp_whiskerRight, θ.hom_inv_id, id_whiskerRight]
  exact (Category.comp_id _).symm

end Holes

end DefectTQFT.BookCells

end
