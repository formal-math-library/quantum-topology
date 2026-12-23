/-
Filling wells by states.
-/
import Canon.Lemmas.CircleCore.Columns.Fillers
import Canon.Lemmas.CircleCore.Labels.Sheets

/-!
# Filling wells by states

A state can be put into the wells of a sheet, in an essentially unique way.

## Main results

* `AdditionalLemmas.CircleCore.rlp_toLabelledWells`: wells can be filled by states.
-/

universe u

open CategoryTheory Simplicial Opposite Limits HigherCat HigherCat.NUpleSimplicialSpace
open Published3 (IsInjectivelyFibrant)
open MorphismProperty (monomorphisms)
open scoped Prod

noncomputable section

namespace AdditionalLemmas.CircleCore

/-- The faces of a chain that a state has: its first vertex, and the face opposite to it. -/
def stateFaces (b : ℕ) : ∀ j : Bool, op ⦋b + 1⦌ ⟶ (bif j then op ⦋b⦌ else op ⦋0⦌)
  | true => (SimplexCategory.δ 0).op
  | false => vertices (b + 1) 0

/-- The first vertex is not in the face opposite to it. -/
theorem stateFaces_comp_eq {b : ℕ} : ∀ {j j' : Bool} {e : SimplexCategoryᵒᵖ}
    {t : (bif j then op ⦋b⦌ else op ⦋0⦌) ⟶ e} {t' : (bif j' then op ⦋b⦌ else op ⦋0⦌) ⟶ e},
    stateFaces b j ≫ t = stateFaces b j' ≫ t' → j = j' ∧ t ≍ t' := by
  have h₀ {b : ℕ} {e : SimplexCategoryᵒᵖ} {t : op ⦋b⦌ ⟶ e} {t' : op ⦋0⦌ ⟶ e}
      (h : (SimplexCategory.δ 0).op ≫ t = vertices (b + 1) 0 ≫ t') : False :=
    Fin.succ_ne_zero _ (congrArg (fun g => g.unop.toOrderHom 0) h)
  rintro (_ | _) (_ | _) e t t' h
  · exact ⟨rfl, heq_of_eq (vertices_comp_eq h).2⟩
  · exact (h₀ h.symm).elim
  · exact (h₀ h).elim
  · exact ⟨rfl, heq_of_eq ((cancel_epi (SimplexCategory.δ (0 : Fin (b + 2))).op).1 h)⟩

variable {n : ℕ} {R : SegalGamma ⥤ NUpleSimplicialSpace.{u} (n + 2)} {x : (R.obj (1 : ℕ)).Obj}
  {a : SimplexCategory} {b : ℕ}

variable (hR : IsInjectivelyFibrant (Functor.uncurry.obj R)) (hR' : IsSymmetricMonoidal R)
  (hS : ∀ m, IsNUpleSegal (R.obj m)) (h₀ : ∀ K L, Subsingleton (((R.obj (0 : ℕ)).obj K).obj L))
  {A B : NUpleSimplicialSpace.{u} n} (i : A ⟶ B) [Mono i] {u : A ⟶ (filledWells b).space x a}
  {v : B ⟶ (labelledWells b).space x a} (sq : u ≫ toLabelledWells = i ≫ v)

include hR hR' h₀ sq

/-- A line can be put beside a state. -/
theorem exists_beside : ∃ P : B ⟶ (grids R).obj ((2 : ℕ), op a, op ⦋b + 1⦌),
    i ≫ P = u ≫ filledWells.beside x a b ∧ IsWalled x (SegalGamma.insertion 0) P ∧
      P ≫ (grids R).map (SegalGamma.segalMorphism 2 0 ×ₘ 𝟙 _ ×ₘ 𝟙 _) = constAt x (𝟙 _) _ _ _ ∧
      P ≫ (grids R).map (SegalGamma.segalMorphism 2 1 ×ₘ 𝟙 _ ×ₘ 𝟙 _) =
        v ≫ labelledWells.state x a b ∧
      P ≫ (grids R).map (𝟙 _ ×ₘ 𝟙 _ ×ₘ vertices (b + 1) 0) =
        constAt x (SegalGamma.insertion 0) _ _ _ ∧
      P ≫ (grids R).map (𝟙 _ ×ₘ 𝟙 _ ×ₘ (SimplexCategory.δ 0).op) =
        v ≫ labelledWells.floor x a b := by
  have hv : (v ≫ labelledWells.state x a b) ≫ (grids R).map (𝟙 _ ×ₘ 𝟙 _ ×ₘ vertices (b + 1) 0) =
      constAt x SegalGamma.collapse _ _ _ :=
    (Category.assoc _ _ _).trans (congrArg (v ≫ ·) (labelledWells.state_low x a b))
  obtain ⟨P, h₁, h₂, h₃, h₄⟩ := exists_walled_parts (x := x) (ξ := SegalGamma.insertion 0)
    (φ := SegalGamma.segalMorphism 2) (w := stateFaces b) hR i h₀ surjective_segalMorphism
    (fun _ _ x => segalMorphism_eq_zero x) (hR'.2 2) (u := u ≫ filledWells.beside x a b)
    (y := ![constAt x (𝟙 _) _ _ _, v ≫ labelledWells.state x a b])
    (z := fun
      | true => v ≫ labelledWells.floor x a b
      | false => constAt x (SegalGamma.insertion 0) _ _ _)
    (IsWalled.comp (filledWells.beside_wall x a b) u)
    (Fin.forall_fin_two.2 ⟨by
      rw [SegalGamma.insertion_comp_segalMorphism_self]
      exact isWalled_constAt, by
      rw [insertion_comp_segalMorphism_one]
      exact IsWalled.comp (labelledWells.state_wall x a b) v⟩)
    (fun
      | true => IsWalled.comp (labelledWells.floor_wall x a b) v
      | false => isWalled_constAt)
    (Fin.forall_fin_two.2 ⟨fun
      | true => by
        rw [Category.assoc]
        exact (constAt_comp x (𝟙 _ ×ₘ 𝟙 _ ×ₘ (SimplexCategory.δ 0).op) (Category.comp_id _)).trans
          (congrArg (v ≫ ·) (labelledWells.floor_line x a b)).symm
      | false => (constAt_comp x (𝟙 _ ×ₘ 𝟙 _ ×ₘ vertices (b + 1) 0) (Category.comp_id _)).trans
          (constAt_comp x (SegalGamma.segalMorphism 2 0 ×ₘ 𝟙 _ ×ₘ 𝟙 _)
            (SegalGamma.insertion_comp_segalMorphism_self 0)).symm, fun
      | true => (Category.assoc _ _ _).trans ((congrArg (v ≫ ·)
          (labelledWells.state_upper x a b)).trans (Category.assoc _ _ _).symm)
      | false => hv.trans (constAt_comp x (SegalGamma.segalMorphism 2 1 ×ₘ 𝟙 _ ×ₘ 𝟙 _)
          insertion_comp_segalMorphism_one).symm⟩)
    (fun {l l' e} t t' h => by
      obtain ⟨rfl, h⟩ := stateFaces_comp_eq h
      rw [eq_of_heq h])
    (Fin.forall_fin_two.2 ⟨by
      rw [Category.assoc]
      exact (congrArg (u ≫ ·) (filledWells.beside_line x a b)).symm,
      ((reassoc_of% sq) _).symm.trans ((congrArg (u ≫ ·) toLabelledWells_comp_state).trans
        (Category.assoc _ _ _).symm)⟩)
    fun
      | true => by
        rw [Category.assoc]
        exact ((reassoc_of% sq) _).symm
      | false => by
        rw [Category.assoc]
        exact (congrArg (u ≫ ·) (filledWells.beside_low x a b)).symm
  exact ⟨P, h₁, h₂, h₃ 0, h₃ 1, h₄ false, h₄ true⟩

include hS in
/-- **Wells can be filled by states**, relative to a part of a family. -/
theorem exists_filledWells : ∃ w : B ⟶ (filledWells b).space x a,
    i ≫ w = u ∧ w ≫ toLabelledWells = v := by
  obtain ⟨P, hP, hl, hP₀, hP₁, hP₂, hP₃⟩ := exists_beside hR hR' h₀ i sq
  have hf : IsWalled x (𝟙 _) (P ≫ (grids R).map (SegalGamma.fold ×ₘ 𝟙 _ ×ₘ 𝟙 _)) :=
    hl.map (insertion_comp_fold 0)
  obtain ⟨T, hT, hl', hT₁, hT₂⟩ := exists_walled_strip hR hS i (u := u ≫ filledWells.whole x a b)
    (IsWalled.comp (filledWells.whole_wall x a b) u) hf
    (IsWalled.comp (labelledWells.sheet_wall x a b) v)
    ((map_comp_map_eq (label_comp_step _ _)).trans ((congrArg (· ≫ (grids R).map _) hP₃).trans
      ((Category.assoc _ _ _).trans ((congrArg (v ≫ ·) (labelledWells.floor_fold x a b)).trans
        (Category.assoc _ _ _).symm))))
    (((reassoc_of% hP) _).trans ((congrArg (u ≫ ·) (filledWells.beside_fold x a b)).trans
      (Category.assoc _ _ _).symm))
    (((reassoc_of% sq) _).symm.trans ((congrArg (u ≫ ·) toLabelledWells_comp_sheet).trans
      (Category.assoc _ _ _).symm))
  replace hT₂ : T ≫ (grids R).map (𝟙 _ ×ₘ 𝟙 _ ×ₘ (SimplexCategory.δ 0).op) =
    v ≫ labelledWells.sheet x a b := hT₂
  exact ⟨filledWells.lift P T hT₁.symm hP₂ hP₀ (by
    rw [← outer_comp_top, hT₂, Category.assoc]
    exact congrArg (v ≫ ·) (labelledWells.sheet_top x a b)) hl hl', filledWells.hom_ext hP hT,
      labelledWells.hom_ext hP₁ hP₃ hT₂⟩

omit sq in
include hS in
/-- **Wells can be filled by states**, in an essentially unique way. -/
theorem rlp_toLabelledWells : (monomorphisms (NUpleSimplicialSpace.{u} n)).rlp
    (toLabelledWells (R := R) (x := x) (a := a) (b := b)) := fun _ _ i hi =>
  have : Mono i := hi
  ⟨fun sq => let ⟨w, h, h'⟩ := exists_filledWells hR hR' hS h₀ i sq.w
    ⟨⟨w, h, h'⟩⟩⟩

end AdditionalLemmas.CircleCore

end
