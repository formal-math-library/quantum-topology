import Canon.CobordismLurie.LabelledSimplex
import Canon.CobordismLurie.LabelledSimplex.Category
import Canon.CobordismLurie.LabelledSimplex.Triangle
import Canon.Lemmas.CobordismLurie.LabelledSimplex.IndiscreteNerve

/-!
# Tests of labelled simplices

A labelled simplex of dimension `N` is a word of `N + 1` labels, and a map is a monotone map of
positions that keeps every label. Over one label this is the simplex category; over two labels
`0 ≠ 1` there is a map from the edge `00` to the point `0` and none from the edge `01`. Over every
set of labels they are the simplices of the nerve of the indiscrete category on the labels.
-/

namespace CobordismLurie.LabelledSimplex

namespace Tests

universe u

open CategoryTheory Simplicial Opposite

variable {O : Type u}

/-- The simplices of dimension `N` are the words of `N + 1` labels. -/
theorem nonempty_word_equiv (N : ℕ) :
    Nonempty ({s : LabelledSimplex O // s.len = N} ≃ (Fin (N + 1) → O)) :=
  ⟨{ toFun := fun s => fun i => s.1.vert (Fin.cast (by rw [s.2]) i)
     invFun := fun v => ⟨⟨N, v⟩, rfl⟩
     left_inv := by rintro ⟨⟨M, v⟩, rfl⟩; rfl
     right_inv := fun _ => rfl }⟩

/-- Over a point the maps are those of the simplex category. -/
theorem bijective_val_of_subsingleton [Subsingleton O] (s t : LabelledSimplex O) :
    Function.Bijective (fun f : s ⟶ t => f.1) :=
  ⟨fun _ _ => Subtype.ext, fun θ => ⟨⟨θ, fun _ => Subsingleton.elim _ _⟩, rfl⟩⟩

/-- A map keeps the label of every vertex. -/
theorem vert_pos {s t : LabelledSimplex O} (f : s ⟶ t) (i : Fin (s.len + 1)) :
    t.vert (pos f i) = s.vert i :=
  f.2 i

/-- A composite moves a vertex by the first map, then by the second. -/
theorem pos_comp {r s t : LabelledSimplex O} (f : r ⟶ s) (g : s ⟶ t) (i : Fin (r.len + 1)) :
    pos (f ≫ g) i = pos g (pos f i) :=
  rfl

/-- A monotone map that keeps the labels is a map, in exactly one way. -/
theorem existsUnique_hom {s t : LabelledSimplex O} (φ : Fin (s.len + 1) →o Fin (t.len + 1))
    (h : ∀ i, t.vert (φ i) = s.vert i) : ∃! f : s ⟶ t, ∀ i, pos f i = φ i :=
  ⟨⟨SimplexCategory.Hom.mk φ, h⟩, fun _ => rfl, fun _ hg => ext_pos hg⟩

/-- An edge between distinct labels has no map to a point. -/
theorem isEmpty_pair_point {a b c : O} (h : a ≠ b) : IsEmpty (pair a b ⟶ point c) :=
  ⟨fun f => h ((vert_pos f 0).symm.trans
    ((congrArg (![c] : Fin 1 → O) (Subsingleton.elim (α := Fin 1) _ _)).trans (vert_pos f 1)))⟩

/-- The edge `aa` has a map to the point `a`: degeneracies are maps. -/
theorem nonempty_pair_point (a : O) : Nonempty (pair a a ⟶ point a) :=
  ⟨degen a⟩

/-- An edge between distinct labels does not reverse. -/
theorem isEmpty_pair_reverse {a b : O} (h : a ≠ b) : IsEmpty (pair a b ⟶ pair b a) := by
  refine ⟨fun f => ?_⟩
  have h0 := vert_pos f 0
  have h1 := vert_pos f 1
  have hm : pos f 0 ≤ pos f 1 := f.1.toOrderHom.monotone (Fin.zero_le _)
  revert h0 h1 hm
  generalize pos f 0 = p
  generalize pos f 1 = q
  intro h0 h1 hm
  match p, q with
  | ⟨0, _⟩, _ => exact h h0.symm
  | ⟨1, _⟩, ⟨0, _⟩ => exact absurd hm (by simp)
  | ⟨1, _⟩, ⟨1, _⟩ => exact h h1

/-- The word `001` over two labels has edges `00` and `01` and no edge `10`. -/
theorem exists_word :
    ∃ t : LabelledSimplex (Fin 2), t.len = 2 ∧ Nonempty (pair 0 0 ⟶ t) ∧
      Nonempty (pair (0 : Fin 2) 1 ⟶ t) ∧ IsEmpty (pair (1 : Fin 2) 0 ⟶ t) := by
  refine ⟨triple 0 0 1, rfl, ⟨(triple 0 0 1).edge 0 1⟩, ⟨(triple 0 0 1).edge 0 2⟩, ⟨fun f => ?_⟩⟩
  have h0 := vert_pos f 0
  have h1 := vert_pos f 1
  have hm : pos f 0 ≤ pos f 1 := f.1.toOrderHom.monotone (Fin.zero_le _)
  revert h0 h1 hm
  generalize pos f 0 = p
  generalize pos f 1 = q
  revert p q
  decide

/-- The category of labelled simplices is that of the simplices of the nerve of the indiscrete
category on the labels, that is the opposite of the category of elements of this nerve: some
equivalence keeps dimensions, labels and maps of positions. -/
theorem exists_equivalence_simplices_nerve (O : Type u) :
    ∃ (e : LabelledSimplex O ≌ (nerve (Codiscrete O)).Elementsᵒᵖ)
      (h : ∀ s, (e.functor.obj s).unop.1.unop.len = s.len),
      (∀ s i, ((e.functor.obj s).unop.2.obj i).as =
        s.vert (Fin.cast (congrArg (· + 1) (h s)) i)) ∧
      ∀ {s t : LabelledSimplex O} (f : s ⟶ t) i,
        ((e.functor.map f).unop.val.unop.toOrderHom i : ℕ) =
          (pos f (Fin.cast (congrArg (· + 1) (h s)) i) : ℕ) :=
  exists_equivalence_elements_nerve O

/-- A triangle is its three edges: in the 2-simplex `aaa` the edge `01` is not the long edge of
`01` followed by `12`, and the edge `12` does not come before the edge `01`. -/
theorem triangleOn_aaa (a : O) :
    Nonempty (TriangleOn (edge₀₁ a a a) (edge₁₂ a a a) (edge₀₂ a a a)) ∧
      IsEmpty (TriangleOn (edge₀₁ a a a) (edge₁₂ a a a) (edge₀₁ a a a)) ∧
        IsEmpty (TriangleOn (edge₁₂ a a a) (edge₀₁ a a a) (edge₀₂ a a a)) :=
  ⟨⟨⟨𝟙 _, Category.comp_id _, Category.comp_id _, Category.comp_id _⟩⟩,
    ⟨fun s => absurd (congrArg Fin.val s.values.2.2) (by decide : ¬ (1 : ℕ) = 2)⟩,
    ⟨fun s => absurd (congrArg Fin.val s.values.1) (by decide : ¬ (0 : ℕ) = 1)⟩⟩

end Tests

end CobordismLurie.LabelledSimplex
