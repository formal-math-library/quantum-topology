import Canon.HigherCat.Adjoints
import Canon.HigherCat.NUple
import Mathlib.AlgebraicTopology.SimplexCategory.Basic

/-!
# Maps to the multi-indices of a line

A line in the direction `i` of an n-uple simplicial space is its restriction along the functor
that puts a variable simplex `[N]` at place `i` of a fixed multi-index.  A map to such a multi-index
whose values at place `i` lie in the front `{0, …, a}` or in the back `{a, …, a + b}` of `[a + b]`
factors through this part, and a map from the index of 1-morphisms that passes over a vertex `c` is
the long side of a triangle with `c` as its middle vertex.

## Main results

* `ComparisonTheorems.TCPresentation.exists_comp_front`, `ComparisonTheorems.TCPresentation.exists_comp_back`
* `ComparisonTheorems.TCPresentation.exists_triangle`
-/

open CategoryTheory Simplicial HigherCat
open scoped CategoryTheory.Prod

namespace ComparisonTheorems.TCPresentation


variable {n : ℕ}

/-- A map to an entry of a slice factors through an injective map of the variable simplex if its
values do. -/
theorem exists_comp_map_of_eq {F : SimplexCategory ⥤ SimplexCategory}
    (hF : F = 𝟭 _ ∨ ∃ c, F = (Functor.const _).obj c) {I : SimplexCategory} {a N : ℕ}
    (s : ⦋a⦌ ⟶ ⦋N⦌) (hs : Function.Injective s.toOrderHom) (g : I ⟶ F.obj ⦋N⦌)
    (h : F = 𝟭 _ → ∀ x, ∃ y, (s.toOrderHom y : ℕ) = (g.toOrderHom x : ℕ)) :
    ∃ g' : I ⟶ F.obj ⦋a⦌, g' ≫ F.map s = g := by
  obtain rfl | ⟨c, rfl⟩ := hF
  · choose y hy using h rfl
    have hy' : ∀ x, s.toOrderHom (y x) = g.toOrderHom x := fun x => Fin.ext (hy x)
    refine ⟨SimplexCategory.Hom.mk ⟨y, fun x x' hx => ?_⟩, ?_⟩
    · exact (s.toOrderHom.monotone.strictMono_of_injective hs).le_iff_le.1
        ((hy' x).trans_le ((g.toOrderHom.monotone hx).trans_eq (hy' x').symm))
    · exact SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext hy'))
  · exact ⟨g, Category.comp_id _⟩

/-- A map to a slice factors through an injective map of the variable simplex if its values do. -/
theorem exists_comp_sliceFunctor_map (i : Fin n) (K : Fin n → SimplexCategory)
    {I : Fin n → SimplexCategory} {a N : ℕ} (s : ⦋a⦌ ⟶ ⦋N⦌) (hs : Function.Injective s.toOrderHom)
    (g : I ⟶ (sliceFunctor i K).obj ⦋N⦌)
    (h : ∀ x, ∃ y, (s.toOrderHom y : ℕ) = ((g i).toOrderHom x : ℕ)) :
    ∃ g' : I ⟶ (sliceFunctor i K).obj ⦋a⦌, g' ≫ (sliceFunctor i K).map s = g := by
  have key : ∀ j, ∃ g' : I j ⟶ (sliceFunctor i K).obj ⦋a⦌ j,
      g' ≫ (sliceFunctor i K).map s j = g j := fun j => by
    refine exists_comp_map_of_eq (F := if j = i then 𝟭 SimplexCategory else
      (Functor.const SimplexCategory).obj (K j)) ?_ s hs (g j) fun hF => ?_
    · split_ifs
      exacts [.inl rfl, .inr ⟨_, rfl⟩]
    · by_cases hj : j = i
      · subst hj
        exact h
      · rw [if_neg hj] at hF
        have := congrArg (fun F : SimplexCategory ⥤ SimplexCategory =>
          (F.obj ⦋(K j).len + 1⦌).len) hF
        simp at this
  choose g' hg' using key
  exact ⟨g', funext hg'⟩

/-- A map to a slice whose values are small factors through the front. -/
theorem exists_comp_front (i : Fin n) (K : Fin n → SimplexCategory) {I : Fin n → SimplexCategory}
    {a b : ℕ} (g : I ⟶ (sliceFunctor i K).obj ⦋a + b⦌)
    (h : ∀ x, ((g i).toOrderHom x : ℕ) ≤ a) : ∃ g' : I ⟶ (sliceFunctor i K).obj ⦋a⦌,
      g' ≫ (sliceFunctor i K).map (SimplexCategory.subinterval (n := a + b) 0 a (by omega)) = g :=
  by
  refine exists_comp_sliceFunctor_map i K _ (fun x y e => Fin.ext ?_) g fun x =>
    ⟨⟨(g i).toOrderHom x, Nat.lt_succ_of_le (h x)⟩, rfl⟩
  have e' := congrArg Fin.val e
  exact e'

/-- A map to a slice whose values are large factors through the back. -/
theorem exists_comp_back (i : Fin n) (K : Fin n → SimplexCategory) {I : Fin n → SimplexCategory}
    {a b : ℕ} (g : I ⟶ (sliceFunctor i K).obj ⦋a + b⦌)
    (h : ∀ x, a ≤ ((g i).toOrderHom x : ℕ)) : ∃ g' : I ⟶ (sliceFunctor i K).obj ⦋b⦌,
      g' ≫ (sliceFunctor i K).map (SimplexCategory.subinterval (n := a + b) a b le_rfl) = g := by
  have hlen : ((sliceFunctor i K).obj ⦋a + b⦌ i).len = a + b :=
    congrArg (fun F : SimplexCategory ⥤ SimplexCategory => (F.obj ⦋a + b⦌).len) (if_pos rfl)
  refine exists_comp_sliceFunctor_map i K _ (fun x y e => Fin.ext ?_) g fun x =>
    ⟨⟨(g i).toOrderHom x - a, ?_⟩, Nat.sub_add_cancel (h x)⟩
  · exact Nat.add_right_cancel (congrArg Fin.val e : (x : ℕ) + a = y + a)
  · have h₁ := ((g i).toOrderHom x).isLt
    have h₂ := h x
    show _ < b + 1
    omega

/-- An edge whose ends lie on the two sides of a vertex is the long side of a triangle with this
vertex in the middle. -/
theorem exists_triangle_fst {F : SimplexCategory ⥤ SimplexCategory} (hF : F = 𝟭 _)
    {G : SimplexCategory × SimplexCategory ⥤ SimplexCategory} (hG : G = CategoryTheory.Prod.fst _ _)
    {N : ℕ} (c : Fin (N + 1)) (g : G.obj (⦋1⦌, ⦋0⦌) ⟶ F.obj ⦋N⦌)
    (h₀ : ∀ x : Fin _, (x : ℕ) = 0 → (g.toOrderHom x : ℕ) ≤ c)
    (h₁ : ∀ x : Fin _, (x : ℕ) = 1 → (c : ℕ) ≤ g.toOrderHom x) :
    ∃ h : G.obj (⦋2⦌, ⦋0⦌) ⟶ F.obj ⦋N⦌, G.map (SimplexCategory.δ 1 ×ₘ 𝟙 ⦋0⦌) ≫ h = g ∧
      (∀ x, ((G.map (SimplexCategory.δ 2 ×ₘ 𝟙 ⦋0⦌) ≫ h).toOrderHom x : ℕ) ≤ c) ∧
        ∀ x, (c : ℕ) ≤ (G.map (SimplexCategory.δ 0 ×ₘ 𝟙 ⦋0⦌) ≫ h).toOrderHom x := by
  subst hF hG
  let p : Fin 2 → Fin (N + 1) := fun x => g.toOrderHom x
  have hp₀ : p 0 ≤ c := h₀ (0 : Fin 2) rfl
  have hp₁ : c ≤ p 1 := h₁ (1 : Fin 2) rfl
  have hm : Monotone ![p 0, c, p 1] := by
    rw [Fin.monotone_iff_le_succ]
    intro i
    fin_cases i
    exacts [hp₀, hp₁]
  refine ⟨SimplexCategory.Hom.mk ⟨![p 0, c, p 1], hm⟩, ?_, fun x => ?_, fun x => ?_⟩
  · refine SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun x => ?_))
    change Fin 2 at x
    fin_cases x <;> rfl
  · change Fin 2 at x
    fin_cases x
    exacts [hp₀, le_rfl]
  · change Fin 2 at x
    fin_cases x
    exacts [le_rfl, hp₁]

/-- The multi-index of 1-morphisms has the entry `1` at the first place and `0` at the others. -/
theorem len_cellIndexFunctor (i : Fin n) :
    ((cellIndexFunctor 1 n).obj (⦋1⦌, ⦋0⦌) i).len = if (i : ℕ) = 0 then 1 else 0 := by
  change (Functor.obj (if (i : ℕ) + 1 < 1 then (Functor.const _).obj ⦋1⦌
    else if (i : ℕ) + 1 = 1 then CategoryTheory.Prod.fst _ _
    else if (i : ℕ) = 1 then CategoryTheory.Prod.snd _ _
    else (Functor.const _).obj ⦋0⦌) (⦋1⦌, ⦋0⦌)).len = _
  split_ifs <;> first | rfl | omega

/-- A 1-morphism of a string of composable ones that passes over an inner vertex is the long side of
a triangle with this vertex in the middle. -/
theorem exists_triangle (i : Fin n) (K : Fin n → SimplexCategory) {N : ℕ} (c : Fin (N + 1))
    (g : (cellIndexFunctor 1 n).obj (⦋1⦌, ⦋0⦌) ⟶ (sliceFunctor i K).obj ⦋N⦌) {x y : Fin _}
    (hy : ((g i).toOrderHom y : ℕ) < c) (hx : (c : ℕ) < (g i).toOrderHom x) :
    ∃ h : (cellIndexFunctor 1 n).obj (⦋2⦌, ⦋0⦌) ⟶ (sliceFunctor i K).obj ⦋N⦌,
      (cellIndexFunctor 1 n).map (SimplexCategory.δ 1 ×ₘ 𝟙 ⦋0⦌) ≫ h = g ∧
      (∀ x, ((((cellIndexFunctor 1 n).map (SimplexCategory.δ 2 ×ₘ 𝟙 ⦋0⦌) ≫ h) i).toOrderHom x
        : ℕ) ≤ c) ∧
        ∀ x, (c : ℕ) ≤
          (((cellIndexFunctor 1 n).map (SimplexCategory.δ 0 ×ₘ 𝟙 ⦋0⦌) ≫ h) i).toOrderHom x := by
  have hyx : (y : ℕ) < x := lt_of_not_ge fun h =>
    ((hy.trans hx).trans_le ((g i).toOrderHom.monotone h : (g i).toOrderHom x ≤ _)).false
  have hlen := len_cellIndexFunctor i
  have hi : (i : ℕ) = 0 := by
    by_contra hi
    rw [if_neg hi] at hlen
    omega
  rw [if_pos hi] at hlen
  have h₀ : ∀ x' : Fin _, (x' : ℕ) = 0 → ((g i).toOrderHom x' : ℕ) ≤ c := fun x' hx' => by
    obtain rfl : x' = y := Fin.ext (by omega)
    exact hy.le
  have h₁ : ∀ x' : Fin _, (x' : ℕ) = 1 → (c : ℕ) ≤ (g i).toOrderHom x' := fun x' hx' => by
    obtain rfl : x' = x := Fin.ext (by omega)
    exact hx.le
  have key : ∀ j, ∃ h : (cellIndexFunctor 1 n).obj (⦋2⦌, ⦋0⦌) j ⟶ (sliceFunctor i K).obj ⦋N⦌ j,
      (cellIndexFunctor 1 n).map (SimplexCategory.δ 1 ×ₘ 𝟙 ⦋0⦌) j ≫ h = g j ∧ (j = i →
      (∀ x, (((cellIndexFunctor 1 n).map (SimplexCategory.δ 2 ×ₘ 𝟙 ⦋0⦌) j ≫ h).toOrderHom x : ℕ) ≤
        c) ∧
        ∀ x, (c : ℕ) ≤
          ((cellIndexFunctor 1 n).map (SimplexCategory.δ 0 ×ₘ 𝟙 ⦋0⦌) j ≫ h).toOrderHom x) := by
    intro j
    by_cases hj : j = i
    · subst hj
      obtain ⟨h, e, h'⟩ := exists_triangle_fst (F := if j = j then 𝟭 SimplexCategory else
        (Functor.const SimplexCategory).obj (K j)) (if_pos rfl)
        (G := if (j : ℕ) + 1 < 1 then (Functor.const _).obj ⦋1⦌
          else if (j : ℕ) + 1 = 1 then CategoryTheory.Prod.fst _ _
          else if (j : ℕ) = 1 then CategoryTheory.Prod.snd _ _
          else (Functor.const _).obj ⦋0⦌) (by rw [if_neg (by omega), if_pos (by omega)]) c (g j)
        h₀ h₁
      exact ⟨h, e, fun _ => h'⟩
    · have hj' : (j : ℕ) ≠ 0 := fun h => hj (Fin.ext (h.trans hi.symm))
      have aux : ∀ (G : SimplexCategory × SimplexCategory ⥤ SimplexCategory)
          (_ : G = CategoryTheory.Prod.snd _ _ ∨ G = (Functor.const _).obj ⦋0⦌)
          (X : SimplexCategory) (g : G.obj (⦋1⦌, ⦋0⦌) ⟶ X), ∃ h : G.obj (⦋2⦌, ⦋0⦌) ⟶ X,
            G.map (SimplexCategory.δ 1 ×ₘ 𝟙 ⦋0⦌) ≫ h = g := by
        rintro _ (rfl | rfl) X g
        · exact ⟨g, Category.id_comp _⟩
        · exact ⟨g, Category.id_comp _⟩
      obtain ⟨h, e⟩ := aux (if (j : ℕ) + 1 < 1 then (Functor.const _).obj ⦋1⦌
          else if (j : ℕ) + 1 = 1 then CategoryTheory.Prod.fst _ _
          else if (j : ℕ) = 1 then CategoryTheory.Prod.snd _ _
          else (Functor.const _).obj ⦋0⦌) (by
            rw [if_neg (by omega), if_neg (by omega)]
            split_ifs
            exacts [.inl rfl, .inr rfl]) _ (g j)
      exact ⟨h, e, fun h => (hj h).elim⟩
  choose h hh hh' using key
  exact ⟨h, funext hh, hh' i rfl⟩

end ComparisonTheorems.TCPresentation
