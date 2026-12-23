/-
1-morphisms into an object split off by an adjunction, as modules over its monad.
-/
import Mathlib.CategoryTheory.Idempotents.Basic
import Mathlib.CategoryTheory.Bicategory.Adjunction.Basic
import Mathlib.Tactic.CategoryTheory.Bicategory.Basic

/-!
# 1-morphisms into the target of a split counit

Let `l : a ⟶ Y` and `rr : Y ⟶ a` come with `ε : rr ≫ l ⟶ 𝟙 Y`. The composite `g ≫ rr` of a
1-morphism `g` into `Y` is acted on by `l ≫ rr`, through `ε`. When `ε` has a section, 2-morphisms
into `Y` are the 2-morphisms of the composites commuting with the actions, and every module over
the monad comes from a 1-morphism into `Y`.

## Main definitions and results

* `CategoryTheory.Bicategory.rightAct`: the action on `g ≫ rr`.
* `CategoryTheory.Bicategory.exists_whiskerRight_eq_of_rightAct`: fullness.
* `CategoryTheory.Bicategory.exists_rightAct_iso`: essential surjectivity.
-/

universe w v u

open CategoryTheory Bicategory

noncomputable section

namespace CategoryTheory.Bicategory

variable {B : Type u} [Bicategory.{w, v} B] {a Y z z' : B} {l : a ⟶ Y} {rr : Y ⟶ a}

/-- The action of `l ≫ rr` on a composite with `rr`. -/
def rightAct (ε : rr ≫ l ⟶ 𝟙 Y) (g : z ⟶ Y) : (g ≫ rr) ≫ l ≫ rr ⟶ g ≫ rr :=
  𝟙 _ ⊗≫ g ◁ ε ▷ rr ⊗≫ 𝟙 _

@[reassoc]
theorem rightAct_naturality (ε : rr ≫ l ⟶ 𝟙 Y) {g g' : z ⟶ Y} (γ : g ⟶ g') :
    γ ▷ rr ▷ (l ≫ rr) ≫ rightAct ε g' = rightAct ε g ≫ γ ▷ rr := by
  calc γ ▷ rr ▷ (l ≫ rr) ≫ rightAct ε g'
      = 𝟙 _ ⊗≫ (γ ▷ (rr ≫ l) ≫ g' ◁ ε) ▷ rr ⊗≫ 𝟙 _ := by rw [rightAct]; bicategory
    _ = 𝟙 _ ⊗≫ (g ◁ ε ≫ γ ▷ 𝟙 Y) ▷ rr ⊗≫ 𝟙 _ := by rw [whisker_exchange]
    _ = _ := by rw [rightAct]; bicategory

/-- The action after a 1-morphism. -/
theorem rightAct_comp (ε : rr ≫ l ⟶ 𝟙 Y) (c : z' ⟶ z) (g : z ⟶ Y) :
    rightAct ε (c ≫ g) =
      (α_ c g rr).hom ▷ (l ≫ rr) ≫ (α_ c (g ≫ rr) (l ≫ rr)).hom ≫ c ◁ rightAct ε g ≫
        (α_ c g rr).inv := by
  simp only [rightAct]
  bicategory

/-- The action is associative. -/
theorem rightAct_assoc (ε : rr ≫ l ⟶ 𝟙 Y) (g : z ⟶ Y) :
    rightAct ε g ▷ (l ≫ rr) ≫ rightAct ε g =
      (α_ _ _ _).hom ≫ (g ≫ rr) ◁ rightAct ε l ≫ rightAct ε g := by
  calc rightAct ε g ▷ (l ≫ rr) ≫ rightAct ε g
      = 𝟙 _ ⊗≫ g ◁ (ε ▷ (rr ≫ l) ≫ 𝟙 Y ◁ ε) ▷ rr ⊗≫ 𝟙 _ := by rw [rightAct]; bicategory
    _ = 𝟙 _ ⊗≫ g ◁ ((rr ≫ l) ◁ ε ≫ ε ▷ 𝟙 Y) ▷ rr ⊗≫ 𝟙 _ := by rw [whisker_exchange]
    _ = _ := by simp only [rightAct]; bicategory

/-- The action is unital. -/
theorem rightAct_unit (adj : l ⊣ rr) (g : z ⟶ Y) :
    (g ≫ rr) ◁ adj.unit ≫ rightAct adj.counit g = (ρ_ (g ≫ rr)).hom := by
  calc (g ≫ rr) ◁ adj.unit ≫ rightAct adj.counit g
      = 𝟙 _ ⊗≫ g ◁ rightZigzag adj.unit adj.counit ⊗≫ 𝟙 _ := by
        rw [rightAct, rightZigzag]; bicategory
    _ = _ := by rw [adj.right_triangle]; bicategory

variable {ε : rr ≫ l ⟶ 𝟙 Y} {σ : 𝟙 Y ⟶ rr ≫ l}

/-- 2-morphisms into `Y` agree as soon as they agree after `rr`. -/
theorem eq_of_whiskerRight_eq_of_counit (h : σ ≫ ε = 𝟙 _) {g g' : z ⟶ Y} {γ γ' : g ⟶ g'}
    (e : γ ▷ rr = γ' ▷ rr) : γ = γ' := by
  have key (t : g ⟶ g') :
      t = 𝟙 _ ⊗≫ g ◁ σ ⊗≫ (t ▷ rr) ▷ l ⊗≫ g' ◁ ε ⊗≫ 𝟙 _ := by
    symm
    calc 𝟙 _ ⊗≫ g ◁ σ ⊗≫ (t ▷ rr) ▷ l ⊗≫ g' ◁ ε ⊗≫ 𝟙 _
        = 𝟙 _ ⊗≫ g ◁ σ ⊗≫ (t ▷ (rr ≫ l) ≫ g' ◁ ε) ⊗≫ 𝟙 _ := by bicategory
      _ = 𝟙 _ ⊗≫ g ◁ (σ ≫ ε) ⊗≫ t ⊗≫ 𝟙 _ := by rw [← whisker_exchange]; bicategory
      _ = t := by rw [h]; bicategory
  rw [key γ, key γ', e]

/-- 2-morphisms of the composites commuting with the actions come from 2-morphisms into `Y`. -/
theorem exists_whiskerRight_eq_of_rightAct (h : σ ≫ ε = 𝟙 _) {g g' : z ⟶ Y}
    (f : g ≫ rr ⟶ g' ≫ rr) (hf : f ▷ (l ≫ rr) ≫ rightAct ε g' = rightAct ε g ≫ f) :
    ∃ γ : g ⟶ g', γ ▷ rr = f := by
  refine ⟨𝟙 _ ⊗≫ g ◁ σ ⊗≫ f ▷ l ⊗≫ g' ◁ ε ⊗≫ 𝟙 _, ?_⟩
  calc (𝟙 g ⊗≫ g ◁ σ ⊗≫ f ▷ l ⊗≫ g' ◁ ε ⊗≫ 𝟙 g') ▷ rr
      = 𝟙 _ ⊗≫ g ◁ σ ▷ rr ⊗≫ (f ▷ (l ≫ rr) ≫ rightAct ε g') ⊗≫ 𝟙 _ := by
        rw [rightAct]; bicategory
    _ = 𝟙 _ ⊗≫ g ◁ σ ▷ rr ⊗≫ (rightAct ε g ≫ f) ⊗≫ 𝟙 _ := by rw [hf]
    _ = 𝟙 _ ⊗≫ g ◁ (σ ≫ ε) ▷ rr ⊗≫ f ⊗≫ 𝟙 _ := by rw [rightAct]; bicategory
    _ = f := by rw [h]; bicategory

/-- Isomorphisms of the composites commuting with the actions come from isomorphisms into `Y`. -/
theorem exists_iso_whiskerRight_eq_of_rightAct (h : σ ≫ ε = 𝟙 _) {g g' : z ⟶ Y}
    (f : g ≫ rr ≅ g' ≫ rr)
    (hf : f.hom ▷ (l ≫ rr) ≫ rightAct ε g' = rightAct ε g ≫ f.hom) :
    ∃ γ : g ≅ g', γ.hom ▷ rr = f.hom ∧ γ.inv ▷ rr = f.inv := by
  have hf' : f.inv ▷ (l ≫ rr) ≫ rightAct ε g = rightAct ε g' ≫ f.inv := by
    rw [← cancel_mono f.hom, Category.assoc, Category.assoc, f.inv_hom_id, Category.comp_id,
      ← hf, ← comp_whiskerRight_assoc, f.inv_hom_id, id_whiskerRight, Category.id_comp]
  obtain ⟨u, hu⟩ := exists_whiskerRight_eq_of_rightAct h f.hom hf
  obtain ⟨v, hv⟩ := exists_whiskerRight_eq_of_rightAct h f.inv hf'
  exact ⟨⟨u, v, eq_of_whiskerRight_eq_of_counit h (by rw [comp_whiskerRight, hu, hv]; simp),
    eq_of_whiskerRight_eq_of_counit h (by rw [comp_whiskerRight, hu, hv]; simp)⟩, hu, hv⟩

/-- Every module over the monad of an adjunction with split counit is a composite with `rr`. -/
theorem exists_rightAct_iso (adj : l ⊣ rr) (h : σ ≫ adj.counit = 𝟙 _)
    (hY : IsIdempotentComplete (z ⟶ Y)) (N : z ⟶ a) (ac : N ≫ l ≫ rr ⟶ N)
    (assoc : ac ▷ (l ≫ rr) ≫ ac = (α_ _ _ _).hom ≫ N ◁ rightAct adj.counit l ≫ ac)
    (unit : N ◁ adj.unit ≫ ac = (ρ_ N).hom) :
    ∃ (P : z ⟶ Y) (φ : P ≫ rr ≅ N),
      rightAct adj.counit P ≫ φ.hom = φ.hom ▷ (l ≫ rr) ≫ ac := by
  let E : N ≫ l ⟶ N ≫ l := 𝟙 _ ⊗≫ (N ≫ l) ◁ σ ⊗≫ ac ▷ l
  let q : (N ≫ l) ≫ rr ⟶ N := (α_ _ _ _).hom ≫ ac
  let s : N ⟶ (N ≫ l) ≫ rr := (ρ_ N).inv ≫ N ◁ adj.unit ≫ (α_ _ _ _).inv
  have hsq : s ≫ q = 𝟙 N := by simp [s, q, unit]
  have hEq : E ▷ rr ≫ q = q := by
    calc E ▷ rr ≫ q = 𝟙 _ ⊗≫ (N ≫ l) ◁ σ ▷ rr ⊗≫ (ac ▷ (l ≫ rr) ≫ ac) := by
          simp only [E, q]; bicategory
      _ = 𝟙 _ ⊗≫ N ◁ l ◁ (σ ≫ adj.counit) ▷ rr ⊗≫ ac := by
          rw [assoc, rightAct]; bicategory
      _ = q := by rw [h]; simp only [q]; bicategory
  have hqE : q ≫ s ≫ E ▷ rr = E ▷ rr := by
    calc q ≫ s ≫ E ▷ rr
        = 𝟙 _ ⊗≫ (ac ▷ 𝟙 a ≫ N ◁ adj.unit) ⊗≫ (N ≫ l) ◁ σ ▷ rr ⊗≫ ac ▷ (l ≫ rr) ⊗≫ 𝟙 _ := by
          simp only [q, s, E]; bicategory
      _ = 𝟙 _ ⊗≫ (N ≫ l ≫ rr) ◁ adj.unit ⊗≫
            (ac ▷ (l ≫ 𝟙 Y) ≫ N ◁ (l ◁ σ)) ▷ rr ⊗≫ ac ▷ (l ≫ rr) ⊗≫ 𝟙 _ := by
          rw [← whisker_exchange]; bicategory
      _ = 𝟙 _ ⊗≫ (N ≫ l ≫ rr) ◁ adj.unit ⊗≫ (N ≫ l ≫ rr ≫ l) ◁ σ ▷ rr ⊗≫
            (ac ▷ (l ≫ rr) ≫ ac) ▷ (l ≫ rr) ⊗≫ 𝟙 _ := by
          rw [← whisker_exchange]; bicategory
      _ = 𝟙 _ ⊗≫ (N ≫ l) ◁ (rr ◁ adj.unit) ⊗≫
            (N ≫ l) ◁ ((rr ≫ l) ◁ σ ≫ adj.counit ▷ (rr ≫ l)) ▷ rr ⊗≫
            ac ▷ (l ≫ rr) ⊗≫ 𝟙 _ := by
          rw [assoc, rightAct]; bicategory
      _ = 𝟙 _ ⊗≫ (N ≫ l) ◁ rightZigzag adj.unit adj.counit ⊗≫ (N ≫ l) ◁ σ ▷ rr ⊗≫
            ac ▷ (l ≫ rr) ⊗≫ 𝟙 _ := by
          rw [whisker_exchange, rightZigzag]; bicategory
      _ = _ := by rw [adj.right_triangle]; simp only [E]; bicategory
  have hidem : E ≫ E = E :=
    eq_of_whiskerRight_eq_of_counit h (by
      conv_lhs => rw [comp_whiskerRight]; arg 2; rw [← hqE]
      rw [reassoc_of% hEq, hqE])
  obtain ⟨P, ι, π, hιπ, hπι⟩ := hY.idempotents_split _ E hidem
  have hι : ι ≫ E = ι := by rw [← hπι, ← Category.assoc, hιπ, Category.id_comp]
  have hπ : E ≫ π = π := by rw [← hπι, Category.assoc, hιπ, Category.comp_id]
  have hπr : π ▷ rr ≫ ι ▷ rr ≫ q = q := by
    rw [← comp_whiskerRight_assoc, hπι, hEq]
  refine ⟨P, ⟨ι ▷ rr ≫ q, s ≫ π ▷ rr, ?_, ?_⟩, ?_⟩
  · rw [← hπ, comp_whiskerRight, ← hπι, comp_whiskerRight]
    simp only [Category.assoc]
    rw [← comp_whiskerRight_assoc, hπι, ← Category.assoc s, ← Category.assoc q, hqE,
      ← comp_whiskerRight, hπ, ← comp_whiskerRight, hιπ, id_whiskerRight]
  · rw [Category.assoc, hπr, hsq]
  · calc rightAct adj.counit P ≫ ι ▷ rr ≫ q
        = ι ▷ rr ▷ (l ≫ rr) ≫ rightAct adj.counit (N ≫ l) ≫ q := by
          rw [← rightAct_naturality_assoc]
      _ = ι ▷ rr ▷ (l ≫ rr) ≫ ((α_ _ _ _).hom ▷ (l ≫ rr) ≫
            (α_ _ _ _).hom ≫ N ◁ rightAct adj.counit l ≫ ac) := by
          simp [rightAct_comp, q]
      _ = _ := by rw [← assoc, comp_whiskerRight]; simp [q]

end CategoryTheory.Bicategory

end
