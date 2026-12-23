/-
Walled cells with chosen faces.
-/
import Canon.Lemmas.CircleCore.Columns.Walled

/-!
# Walled cells with chosen faces

Cells with any number of columns and constant lines can be chosen with given outer faces in the
second direction, with three of the faces of a tetrahedron, and with given parts and faces.

## Main results

* `AdditionalLemmas.CircleCore.exists_walled_strip`: two outer faces.
* `AdditionalLemmas.CircleCore.exists_walled_horn`: the faces of a tetrahedron opposite to `0`, `1` and
  `3`.
* `AdditionalLemmas.CircleCore.exists_walled_parts`: given parts and faces in the second direction.
-/

universe u

open CategoryTheory Simplicial Opposite HigherCat HigherCat.NUpleSimplicialSpace
open Published3 (IsInjectivelyFibrant)
open MorphismProperty (monomorphisms)
open scoped Prod

noncomputable section

namespace AdditionalLemmas.CircleCore

variable {n : ℕ} {R : SegalGamma ⥤ NUpleSimplicialSpace.{u} (n + 2)} {x : (R.obj (1 : ℕ)).Obj}
  {Y Y' : NUpleSimplicialSpace.{u} n} {a : SimplexCategory} {m : SegalGamma}
  {ξ : @Quiver.Hom SegalGamma _ (1 : ℕ) m}

/-- Faces opposite to given vertices, and lines. -/
theorem rlp_linedFaces_opposite {N : ℕ} {ι : Type} {v : ι → Fin (N + 2)}
    (hR : IsInjectivelyFibrant (Functor.uncurry.obj R)) (hS : ∀ m, IsNUpleSegal (R.obj m))
    (h₀ : ∃ j, v j = 0) (h₁ : ∃ j, v j = Fin.last _) {p : Fin (N + 2)} (hp : ∀ j, v j ≠ p) :
    (monomorphisms (NUpleSimplicialSpace.{u} n)).rlp
      (toFaces (grids R) (linedFaces (fun j => 𝟙 m ×ₘ opposite v j) a)) :=
  rlp_toFaces_grids_second hR hS h₀ h₁ hp _
    (fun {x} f => ∃ v : ⦋0⦌ ⟶ a, ∃ t : (m, op ⦋0⦌) ⟶ x, (𝟙 m ×ₘ v.op) ≫ t = f) fun {x} f => by
      constructor
      · rintro ⟨j | v, t, rfl⟩
        · exact .inl ⟨j, t.2.2, rfl⟩
        · exact .inr ⟨v, t.1 ×ₘ t.2.1, rfl⟩
      · rintro (⟨j, t, h⟩ | ⟨v, t, h⟩)
        · exact ⟨.inl j, f.1 ×ₘ f.2.1 ×ₘ t, Prod.ext (Category.id_comp _)
            (Prod.ext (Category.id_comp _) h)⟩
        · exact ⟨.inr v, t.1 ×ₘ t.2 ×ₘ f.2.2, Prod.ext (congrArg (fun g => g.1) h)
            (Prod.ext (congrArg (fun g => g.2) h) (Category.id_comp _))⟩

/-- Cells that agree at the common face of two faces agree at its faces. -/
theorem comp_stepMap_eq_of_le {N : ℕ} {i j : Fin (N + 2)} (hij : i ≤ j)
    {y y' : Y ⟶ (grids R).obj (m, op a, op ⦋N + 1⦌)}
    (h : y ≫ stepMap (𝟙 m) (SimplexCategory.δ i).op =
      y' ≫ stepMap (𝟙 m) (SimplexCategory.δ j).op)
    {d : SegalGamma × SimplexCategoryᵒᵖ} (t t' : (m, op ⦋N + 1⦌) ⟶ d)
    (e : (𝟙 m ×ₘ (SimplexCategory.δ j.succ).op) ≫ t =
      (𝟙 m ×ₘ (SimplexCategory.δ i.castSucc).op) ≫ t') :
    y ≫ stepMap t.1 t.2 =
      y' ≫ stepMap t'.1 t'.2 := by
  obtain ⟨g, hg, hg'⟩ := exists_comp_eq_of_le hij (congrArg (fun g => g.2) e)
  have h₁ : t.1 = t'.1 := (Category.id_comp _).symm.trans
    ((congrArg (fun g => g.1) e).trans (Category.id_comp _))
  exact comp_map_eq_comp_map h (t.1 ×ₘ 𝟙 _ ×ₘ g)
    (Prod.ext (Category.id_comp _) (Prod.ext (Category.id_comp _) hg))
    (Prod.ext ((Category.id_comp _).trans h₁) (Prod.ext (Category.id_comp _) hg'))

/-- A face opposite to a vertex is determined by it. -/
theorem eq_of_opposite_comp {N : ℕ} {i : Fin (N + 2)} {d : SegalGamma × SimplexCategoryᵒᵖ}
    {t t' : (m, op ⦋N⦌) ⟶ d} (e : (𝟙 m ×ₘ (SimplexCategory.δ i).op) ≫ t =
      (𝟙 m ×ₘ (SimplexCategory.δ i).op) ≫ t') : t = t' :=
  Prod.ext ((Category.id_comp _).symm.trans
    ((congrArg (fun g => g.1) e).trans (Category.id_comp _)))
      ((cancel_epi _).1 (congrArg (fun g => g.2) e))

variable (hR : IsInjectivelyFibrant (Functor.uncurry.obj R)) (hS : ∀ m, IsNUpleSegal (R.obj m))
  (i : Y' ⟶ Y) [Mono i]

include hR hS

/-- **Two walled strips that fit together have a composite.** -/
theorem exists_walled_strip {N : ℕ} {u : Y' ⟶ (grids R).obj (m, op a, op ⦋N + 2⦌)}
    (hu : IsWalled x ξ u) {y y' : Y ⟶ (grids R).obj (m, op a, op ⦋N + 1⦌)} (hy : IsWalled x ξ y)
    (hy' : IsWalled x ξ y')
    (h : y ≫ stepMap (𝟙 m) (SimplexCategory.δ 0).op =
      y' ≫ stepMap (𝟙 m) (SimplexCategory.δ (Fin.last _)).op)
    (hi : i ≫ y = u ≫ stepMap (𝟙 m) (SimplexCategory.δ (Fin.last _)).op)
    (hi' : i ≫ y' = u ≫ stepMap (𝟙 m) (SimplexCategory.δ 0).op) :
    ∃ T : Y ⟶ (grids R).obj (m, op a, op ⦋N + 2⦌), i ≫ T = u ∧ IsWalled x ξ T ∧
      T ≫ stepMap (𝟙 m) (SimplexCategory.δ (Fin.last _)).op = y ∧
        T ≫ stepMap (𝟙 m) (SimplexCategory.δ 0).op = y' := by
  have hs := rlp_linedFaces_opposite (a := a) (m := m) (v := ![Fin.last (N + 2), 0]) hR hS ⟨1, rfl⟩
    ⟨0, rfl⟩ (p := 1) (by
      intro j
      fin_cases j
      · exact fun h => by simpa using congrArg Fin.val h
      · exact fun h => by simpa using congrArg Fin.val h)
  have hξ {z : Y ⟶ (grids R).obj (m, op a, op ⦋N + 1⦌)} (hz : IsWalled x ξ z) :
      IsWalled x (ξ ≫ 𝟙 m) z := by rwa [Category.comp_id]
  obtain ⟨T, h₁, h₂, h₃⟩ := exists_walled hs i hu (y := ![y, y']) (by
    intro j
    fin_cases j
    · exact hξ hy
    · exact hξ hy') (fun {j j' d} t t' e => by
    fin_cases j <;> fin_cases j'
    · rw [eq_of_opposite_comp e]
    · exact comp_stepMap_eq_of_le (i := 0) (j := Fin.last _) (Fin.zero_le _) h t t' e
    · exact (comp_stepMap_eq_of_le (i := 0) (j := Fin.last _) (Fin.zero_le _) h t' t e.symm).symm
    · rw [eq_of_opposite_comp e]) (by
    intro j
    fin_cases j
    · exact hi
    · exact hi')
  exact ⟨T, h₁, h₂, h₃ 0, h₃ 1⟩

/-- **Walled cells with three faces of a tetrahedron**: those opposite to `3`, `0` and `1`. -/
theorem exists_walled_horn {u : Y' ⟶ (grids R).obj (m, op a, op ⦋3⦌)} (hu : IsWalled x ξ u)
    {y₃ y₀ y₁ : Y ⟶ (grids R).obj (m, op a, op ⦋2⦌)} (h₃ : IsWalled x ξ y₃) (h₀ : IsWalled x ξ y₀)
    (h₁ : IsWalled x ξ y₁)
    (h₃₀ : y₃ ≫ stepMap (𝟙 m) (SimplexCategory.δ 0).op =
      y₀ ≫ stepMap (𝟙 m) (SimplexCategory.δ 2).op)
    (h₃₁ : y₃ ≫ stepMap (𝟙 m) (SimplexCategory.δ 1).op =
      y₁ ≫ stepMap (𝟙 m) (SimplexCategory.δ 2).op)
    (h₁₀ : y₁ ≫ stepMap (𝟙 m) (SimplexCategory.δ 0).op =
      y₀ ≫ stepMap (𝟙 m) (SimplexCategory.δ 0).op)
    (i₃ : i ≫ y₃ = u ≫ stepMap (𝟙 m) (SimplexCategory.δ 3).op)
    (i₀ : i ≫ y₀ = u ≫ stepMap (𝟙 m) (SimplexCategory.δ 0).op)
    (i₁ : i ≫ y₁ = u ≫ stepMap (𝟙 m) (SimplexCategory.δ 1).op) :
    ∃ T : Y ⟶ (grids R).obj (m, op a, op ⦋3⦌), i ≫ T = u ∧ IsWalled x ξ T ∧
      T ≫ stepMap (𝟙 m) (SimplexCategory.δ 3).op = y₃ ∧
        T ≫ stepMap (𝟙 m) (SimplexCategory.δ 0).op = y₀ ∧
          T ≫ stepMap (𝟙 m) (SimplexCategory.δ 1).op = y₁ := by
  have hs := rlp_linedFaces_opposite (N := 2) (a := a) (m := m) (v := ![3, 0, 1]) hR hS ⟨1, rfl⟩
    ⟨0, rfl⟩ (p := 2) (by decide)
  have hξ {z : Y ⟶ (grids R).obj (m, op a, op ⦋2⦌)} (hz : IsWalled x ξ z) :
      IsWalled x (ξ ≫ 𝟙 m) z := by rwa [Category.comp_id]
  obtain ⟨T, k₁, k₂, k₃⟩ := exists_walled hs i hu (y := ![y₃, y₀, y₁]) (by
    intro j
    fin_cases j
    · exact hξ h₃
    · exact hξ h₀
    · exact hξ h₁) (fun {j j' d} t t' e => by
    fin_cases j <;> fin_cases j'
    · rw [eq_of_opposite_comp e]
    · exact comp_stepMap_eq_of_le (i := 0) (j := 2) (by decide) h₃₀ t t' e
    · exact comp_stepMap_eq_of_le (i := 1) (j := 2) (by decide) h₃₁ t t' e
    · exact (comp_stepMap_eq_of_le (i := 0) (j := 2) (by decide) h₃₀ t' t e.symm).symm
    · rw [eq_of_opposite_comp e]
    · exact (comp_stepMap_eq_of_le (i := 0) (j := 0) (by decide) h₁₀ t' t e.symm).symm
    · exact (comp_stepMap_eq_of_le (i := 1) (j := 2) (by decide) h₃₁ t' t e.symm).symm
    · exact comp_stepMap_eq_of_le (i := 0) (j := 0) (by decide) h₁₀ t t' e
    · rw [eq_of_opposite_comp e]) (by
    intro j
    fin_cases j
    · exact i₃
    · exact i₀
    · exact i₁)
  exact ⟨T, k₁, k₂, k₃ 0, k₃ 1, k₃ 2⟩

omit hS

/-- **Walled cells with given parts** and given faces in the second direction. -/
theorem exists_walled_parts {b : SimplexCategoryᵒᵖ} {ι κ : Type} {k : ι → SegalGamma}
    {φ : ∀ j, m ⟶ k j}
    {d : κ → SimplexCategoryᵒᵖ} {w : ∀ l, b ⟶ d l}
    (hR₀ : ∀ K L, Subsingleton (((R.obj (0 : ℕ)).obj K).obj L))
    (hφ : ∀ j, Function.Surjective (φ j).hom.toFun)
    (hφ' : ∀ i j x, i ≠ j → (φ i).hom.toFun x = 0 ∨ (φ j).hom.toFun x = 0)
    (hw : ∀ K, IsWeakEquivalence (Limits.Pi.lift fun j => (R.map (φ j)).app K))
    {u : Y' ⟶ (grids R).obj (m, op a, b)} (hu : IsWalled x ξ u)
    {y : ∀ j, Y ⟶ (grids R).obj (k j, op a, b)} {z : ∀ l, Y ⟶ (grids R).obj (m, op a, d l)}
    (hy : ∀ j, IsWalled x (ξ ≫ φ j) (y j)) (hz : ∀ l, IsWalled x ξ (z l))
    (hyz : ∀ j l, y j ≫ stepMap (𝟙 (k j)) (w l) =
      z l ≫ stepMap (φ j) (𝟙 (d l)))
    (hzz : ∀ {l l' e} (t : d l ⟶ e) (t' : d l' ⟶ e), w l ≫ t = w l' ≫ t' →
      z l ≫ stepMap (𝟙 m) t = z l' ≫ stepMap (𝟙 m) t')
    (hiy : ∀ j, i ≫ y j = u ≫ stepMap (φ j) (𝟙 b))
    (hiz : ∀ l, i ≫ z l = u ≫ stepMap (𝟙 m) (w l)) :
    ∃ T : Y ⟶ (grids R).obj (m, op a, b), i ≫ T = u ∧ IsWalled x ξ T ∧
      (∀ j, T ≫ stepMap (φ j) (𝟙 b) = y j) ∧
        ∀ l, T ≫ stepMap (𝟙 m) (w l) = z l := by
  have hs : (monomorphisms (NUpleSimplicialSpace.{u} n)).rlp
      (toFaces (grids R) (linedFaces (prodFaces φ w) a)) :=
    rlp_toFaces_grids_parts hR hR₀ hφ hφ' hw _ (fun {x} f => (∃ l, ∃ t : d l ⟶ x.2, w l ≫ t = f.2) ∨
      ∃ v : ⦋0⦌ ⟶ a, ∃ t : op ⦋0⦌ ⟶ x.1, v.op ≫ t = f.1) fun {x} f => by
        constructor
        · rintro ⟨(j | l) | v, t, rfl⟩
          · exact .inl ⟨j, t.1, rfl⟩
          · exact .inr (.inl ⟨l, t.2.2, rfl⟩)
          · exact .inr (.inr ⟨v, t.2.1, rfl⟩)
        · rintro (⟨j, t, h⟩ | ⟨l, t, h⟩ | ⟨v, t, h⟩)
          · exact ⟨.inl (.inl j), t ×ₘ f.2.1 ×ₘ f.2.2, Prod.ext h
              (Prod.ext (Category.id_comp _) (Category.id_comp _))⟩
          · exact ⟨.inl (.inr l), f.1 ×ₘ f.2.1 ×ₘ t, Prod.ext (Category.id_comp _)
              (Prod.ext (Category.id_comp _) h)⟩
          · exact ⟨.inr v, f.1 ×ₘ t ×ₘ f.2.2, Prod.ext (Category.id_comp _)
              (Prod.ext h (Category.id_comp _))⟩
  have hyy {j j' : ι} {e : SegalGamma} (t : k j ⟶ e) (t' : k j' ⟶ e) (h : φ j ≫ t = φ j' ≫ t') :
      y j ≫ (grids R).map (t ×ₘ 𝟙 (op a) ×ₘ 𝟙 b) =
        y j' ≫ (grids R).map (t' ×ₘ 𝟙 (op a) ×ₘ 𝟙 b) := by
    ext K L x
    exact map_eq_of_parts (Z := Prod.sectL _ (op a, b) ⋙ grids R) (fun K L => hR₀ _ L) hφ hφ'
      (fun j => ((y j).app K).app L x) t t' h
  obtain ⟨T, h₁, h₂, h₃⟩ := exists_walled (y := Sum.rec y z) hs i hu
    (Sum.rec hy fun l => by
      have := hz l
      rwa [← Category.comp_id ξ] at this)
    (fun {j j' e} t t' h => by
      have h₁ := congrArg (fun g => g.1) h
      have h₂ := congrArg (fun g => g.2) h
      obtain j | l := j <;> obtain j' | l' := j'
      · exact comp_map_eq_comp_map (hyy t.1 t'.1 h₁) (𝟙 _ ×ₘ 𝟙 _ ×ₘ t.2)
          (Prod.ext (Category.comp_id _) (Prod.ext (Category.id_comp _) (Category.id_comp _)))
          (Prod.ext (Category.comp_id _) (Prod.ext (Category.id_comp _)
            (h₂.trans (Category.id_comp _))))
      · exact comp_map_eq_comp_map (hyz j l') (t.1 ×ₘ 𝟙 _ ×ₘ t'.2)
          (Prod.ext (Category.id_comp _) (Prod.ext (Category.id_comp _)
            (h₂.symm.trans (Category.id_comp _))))
          (Prod.ext (h₁.trans (Category.id_comp _)) (Prod.ext (Category.id_comp _)
            (Category.id_comp _)))
      · exact comp_map_eq_comp_map (hyz j' l).symm (t'.1 ×ₘ 𝟙 _ ×ₘ t.2)
          (Prod.ext (h₁.symm.trans (Category.id_comp _)) (Prod.ext (Category.id_comp _)
            (Category.id_comp _)))
          (Prod.ext (Category.id_comp _) (Prod.ext (Category.id_comp _)
            (h₂.trans (Category.id_comp _))))
      · exact comp_map_eq_comp_map (hzz t.2 t'.2 h₂) (t.1 ×ₘ 𝟙 _ ×ₘ 𝟙 _)
          (Prod.ext (Category.id_comp _) (Prod.ext (Category.id_comp _) (Category.comp_id _)))
          (Prod.ext (h₁.trans (Category.id_comp _)) (Prod.ext (Category.id_comp _)
            (Category.comp_id _))))
    (Sum.rec hiy hiz)
  exact ⟨T, h₁, h₂, fun j => h₃ (.inl j), fun l => h₃ (.inr l)⟩

end AdditionalLemmas.CircleCore

end
