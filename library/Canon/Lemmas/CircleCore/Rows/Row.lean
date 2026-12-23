/-
Cells whose members lie in given columns.
-/
import Canon.Lemmas.CircleCore.Rows.Groups

/-!
# Rows of cells

Let the sides of a cell with one column be cells of the unit. If each of its members is assigned to
one of several columns, the cell is the long face of a cell with these columns, in which each member
lies in its own one. This is how closed curves beside each other are separated by lines, and with
them the states on them.

## Main definitions and results

* `AdditionalLemmas.CircleCore.IsRow s v x`: the members of `v` lie in the columns of `x` given by `s`.
* `AdditionalLemmas.CircleCore.IsGroupedRow γ s v x`: members in the same column may lie there together.
* `AdditionalLemmas.CircleCore.exists_isGroupedRow`: there is such an `x`, with prescribed faces in the
  second direction.
-/

universe u

open CategoryTheory Simplicial Opposite HigherCat HigherCat.NUpleSimplicialSpace
open Published3 (IsInjectivelyFibrant)
open scoped Prod

noncomputable section

namespace AdditionalLemmas.CircleCore

section

variable {D : Type*} [Category* D] {Z : SegalGamma × SimplexCategoryᵒᵖ × SimplexCategoryᵒᵖ ⥤ D}
  {X Y : D}

/-- Two faces after each other are one face. -/
theorem comp_map_comp_map {J : Type*} [Category* J] {Z : J ⥤ D} {c d e : J} (x : X ⟶ Z.obj c)
    (f : c ⟶ d) (g : d ⟶ e) {h : c ⟶ e} (hh : f ≫ g = h) :
    (x ≫ Z.map f) ≫ Z.map g = x ≫ Z.map h := by
  rw [← hh, Functor.map_comp, Category.assoc]

/-- The map is constant at the cell of the unit. -/
def IsUnitMap {m : SegalGamma} {x : SimplexCategoryᵒᵖ × SimplexCategoryᵒᵖ}
    (g : X ⟶ Z.obj (m, x)) : Prop :=
  ∃ s : X ⟶ Z.obj ((0 : ℕ), x), s ≫ Z.map (SegalGamma.unitHom m ×ₘ 𝟙 x) = g

theorem IsUnitMap.eq (h₀ : ∀ {X x} (f g : X ⟶ Z.obj ((0 : ℕ), x)), f = g) {m : SegalGamma}
    {x : SimplexCategoryᵒᵖ × SimplexCategoryᵒᵖ} {f g : X ⟶ Z.obj (m, x)}
    (hf : IsUnitMap f) (hg : IsUnitMap g) : f = g := by
  obtain ⟨s, rfl⟩ := hf
  obtain ⟨t, rfl⟩ := hg
  rw [h₀ s t]

/-- A face of a map with a face that is constant at the unit. -/
theorem IsUnitMap.of_comp {m m' : SegalGamma} {x x' x'' : SimplexCategoryᵒᵖ × SimplexCategoryᵒᵖ}
    {v : X ⟶ Z.obj (m, x)} {t : x ⟶ x'} (hv : IsUnitMap (v ≫ Z.map (𝟙 m ×ₘ t)))
    (g : m ⟶ m') {t'' : x ⟶ x''} (t' : x' ⟶ x'') (ht : t ≫ t' = t'') :
    IsUnitMap (v ≫ Z.map (g ×ₘ t'')) := by
  obtain ⟨s, hs⟩ := hv
  refine ⟨s ≫ Z.map (𝟙 _ ×ₘ t'), ?_⟩
  have h := congrArg (· ≫ Z.map (g ×ₘ t')) hs
  simp only [Category.assoc, ← Functor.map_comp] at h ⊢
  refine Eq.trans (congrArg (s ≫ Z.map ·) (Prod.ext (SegalGamma.hom_zero_ext _ _)
    ((Category.comp_id _).trans (Category.id_comp _).symm))) (h.trans (congrArg (v ≫ Z.map ·)
      (Prod.ext (Category.id_comp _) ht)))

theorem isUnitMap_comp_map {m m' : SegalGamma} {x x' : SimplexCategoryᵒᵖ × SimplexCategoryᵒᵖ}
    (f : X ⟶ Z.obj (m, x)) {g : m ⟶ m'} (hg : ∀ x, g.hom.toFun x = 0) (t : x ⟶ x') :
    IsUnitMap (f ≫ Z.map (g ×ₘ t)) :=
  ⟨f ≫ Z.map (SegalGamma.zeroHom m ×ₘ t), by
    rw [Category.assoc, ← Functor.map_comp, eq_zeroHom_comp_unitHom hg]
    exact congrArg (f ≫ Z.map ·) (Prod.ext rfl (Category.comp_id _))⟩

variable {m : ℕ} {a a' : SimplexCategory} {b b' : SimplexCategoryᵒᵖ}

/-- Keep the members whose column lies between the ends of `α`. -/
abbrev between (s : Fin m → (a ⟶ ⦋1⦌)) (α : ⦋1⦌ ⟶ a) : @Quiver.Hom SegalGamma _ m m :=
  keep fun i => α ≫ s i = 𝟙 _

theorem between_succ (s : Fin m → (a ⟶ ⦋1⦌)) (α : ⦋1⦌ ⟶ a) (i : Fin m) :
    (between s α).hom.toFun i.succ = if α ≫ s i = 𝟙 _ then i.succ else 0 :=
  rfl

variable {ι : Type} [DecidableEq ι]

/-- **Cells in a row**: the cell `x` consists of the members of `v`, and those of the group `j` lie
together in the column `s j`. -/
structure IsGroupedRow (γ : Fin m → ι) (s : ι → (a ⟶ ⦋1⦌)) (v : X ⟶ Z.obj (m, op ⦋1⦌, b))
    (x : X ⟶ Z.obj (m, op a, b)) : Prop where
  group (j : ι) : x ≫ Z.map (keep (fun i => γ i = j) ×ₘ 𝟙 _ ×ₘ 𝟙 b) =
    v ≫ Z.map (keep (fun i => γ i = j) ×ₘ (s j).op ×ₘ 𝟙 b)
  column (α : ⦋1⦌ ⟶ a) : x ≫ Z.map (𝟙 _ ×ₘ α.op ×ₘ 𝟙 b) =
    v ≫ Z.map (between (fun i => s (γ i)) α ×ₘ 𝟙 _ ×ₘ 𝟙 b)

/-- Cells in a row, each member for itself. -/
abbrev IsRow (s : Fin m → (a ⟶ ⦋1⦌)) (v : X ⟶ Z.obj (m, op ⦋1⦌, b))
    (x : X ⟶ Z.obj (m, op a, b)) : Prop :=
  IsGroupedRow id s v x

theorem IsRow.column {s : Fin m → (a ⟶ ⦋1⦌)} {v : X ⟶ Z.obj (m, op ⦋1⦌, b)}
    {x : X ⟶ Z.obj (m, op a, b)} (h : IsRow s v x) (α : ⦋1⦌ ⟶ a) :
    x ≫ Z.map (𝟙 _ ×ₘ α.op ×ₘ 𝟙 b) = v ≫ Z.map (between s α ×ₘ 𝟙 _ ×ₘ 𝟙 b) :=
  IsGroupedRow.column h α

namespace IsGroupedRow

variable {γ : Fin m → ι} {s : ι → (a ⟶ ⦋1⦌)} {v : X ⟶ Z.obj (m, op ⦋1⦌, b)}
  {x : X ⟶ Z.obj (m, op a, b)} (h : IsGroupedRow γ s v x)

include h

theorem comp (e : Y ⟶ X) : IsGroupedRow γ s (e ≫ v) (e ≫ x) :=
  ⟨fun i => by rw [Category.assoc, Category.assoc, h.group], fun α => by
    rw [Category.assoc, Category.assoc, h.column]⟩

theorem comp_groupHom (j : ι) : x ≫ Z.map (groupHom γ j ×ₘ 𝟙 _ ×ₘ 𝟙 b) =
    v ≫ Z.map (groupHom γ j ×ₘ (s j).op ×ₘ 𝟙 b) :=
  comp_map_eq_comp_map (h.group j) (groupHom γ j ×ₘ 𝟙 _ ×ₘ 𝟙 b)
    (Prod.ext (keep_comp_groupHom γ j) (Prod.ext (Category.comp_id _) (Category.comp_id _)))
    (Prod.ext (keep_comp_groupHom γ j) (Prod.ext (Category.comp_id _) (Category.comp_id _)))

/-- A part of a row. -/
theorem restrict (φ : a' ⟶ a) :
    IsGroupedRow γ (fun i => φ ≫ s i) v (x ≫ Z.map (𝟙 _ ×ₘ φ.op ×ₘ 𝟙 b)) where
  group i := by
    have h' := congrArg (· ≫ Z.map (𝟙 _ ×ₘ φ.op ×ₘ 𝟙 b)) (h.group i)
    simp only [Category.assoc, ← Functor.map_comp] at h' ⊢
    refine Eq.trans (congrArg (x ≫ Z.map ·) (Prod.ext ?_ (Prod.ext ?_ rfl))) (h'.trans
      (congrArg (v ≫ Z.map ·) (Prod.ext (Category.comp_id _) (Prod.ext rfl (Category.comp_id _)))))
    · exact (Category.id_comp _).trans (Category.comp_id _).symm
    · exact (Category.comp_id _).trans (Category.id_comp _).symm
  column α := by
    rw [Category.assoc, ← Functor.map_comp]
    refine (congrArg (x ≫ Z.map ·) (Prod.ext (Category.comp_id _) (Prod.ext rfl
      (Category.comp_id _)))).trans ((h.column (α ≫ φ)).trans ?_)
    refine congrArg (fun g => v ≫ Z.map (g ×ₘ 𝟙 _ ×ₘ 𝟙 b)) ?_
    exact keep_congr fun i => by rw [Category.assoc]

/-- A part of a row in the second direction. -/
theorem second (w : b ⟶ b') :
    IsGroupedRow γ s (v ≫ Z.map (𝟙 _ ×ₘ 𝟙 _ ×ₘ w)) (x ≫ Z.map (𝟙 _ ×ₘ 𝟙 _ ×ₘ w)) := by
  have key {c : SimplexCategoryᵒᵖ} {k : SegalGamma} {g g' : @Quiver.Hom SegalGamma _ m k}
      {t : op a ⟶ c} {t' : op ⦋1⦌ ⟶ c}
      (h : x ≫ Z.map (g ×ₘ t ×ₘ 𝟙 b) = v ≫ Z.map (g' ×ₘ t' ×ₘ 𝟙 b)) :
      (x ≫ Z.map (𝟙 _ ×ₘ 𝟙 _ ×ₘ w)) ≫ Z.map (g ×ₘ t ×ₘ 𝟙 b') =
        (v ≫ Z.map (𝟙 _ ×ₘ 𝟙 _ ×ₘ w)) ≫ Z.map (g' ×ₘ t' ×ₘ 𝟙 b') := by
    have e {c' : SimplexCategoryᵒᵖ} (g : @Quiver.Hom SegalGamma _ m k) (t : c' ⟶ c) :
        (𝟙 _ ×ₘ 𝟙 _ ×ₘ w) ≫ (g ×ₘ t ×ₘ 𝟙 b') = (g ×ₘ t ×ₘ 𝟙 b) ≫ (𝟙 _ ×ₘ 𝟙 _ ×ₘ w) :=
      Prod.ext ((Category.id_comp _).trans (Category.comp_id _).symm)
        (Prod.ext ((Category.id_comp _).trans (Category.comp_id _).symm)
          ((Category.comp_id _).trans (Category.id_comp _).symm))
    rw [Category.assoc, Category.assoc, ← Functor.map_comp, ← Functor.map_comp, e, e,
      Functor.map_comp, Functor.map_comp, reassoc_of% h]
  exact ⟨fun i => key (h.group i), fun α => key (h.column α)⟩

omit h in
/-- Nothing changes if there is a single column. -/
theorem eq {x : X ⟶ Z.obj (m, op ⦋1⦌, b)} (h : IsGroupedRow γ (fun _ => 𝟙 _) v x) : x = v := by
  have e : between (fun i => (fun _ => 𝟙 ⦋1⦌ : ι → (⦋1⦌ ⟶ ⦋1⦌)) (γ i)) (𝟙 _) = 𝟙 _ :=
    (keep_congr fun _ => iff_true_intro (Category.comp_id _)).trans keep_true
  have h' := h.column (𝟙 _)
  rw [e] at h'
  exact (Category.comp_id x).symm.trans ((congrArg (x ≫ ·) (Z.map_id _).symm).trans (h'.trans
    ((congrArg (v ≫ ·) (Z.map_id _)).trans (Category.comp_id v))))

/-- Each member of a row lies in its column. -/
theorem isRow : IsRow (fun i => s (γ i)) v x where
  group i := by
    have e : (keep fun i' => γ i' = γ i) ≫ (keep fun i' => i' = i) = keep fun i' => i' = i :=
      (keep_comp_keep _ _).trans (keep_congr fun i' => ⟨And.right, fun e => ⟨congrArg γ e, e⟩⟩)
    exact comp_map_eq_comp_map (h.group (γ i)) ((keep fun i' => i' = i) ×ₘ 𝟙 _ ×ₘ 𝟙 b)
      (Prod.ext e (Prod.ext (Category.comp_id _) (Category.comp_id _)))
      (Prod.ext e (Prod.ext (Category.comp_id _) (Category.comp_id _)))
  column := h.column

end IsGroupedRow

theorem IsUnitMap.comp_map {k k' : SegalGamma} {y y' : SimplexCategoryᵒᵖ × SimplexCategoryᵒᵖ}
    {f : X ⟶ Z.obj (k, y)} (hf : IsUnitMap f) (g : k ⟶ k') (t : y ⟶ y') :
    IsUnitMap (f ≫ Z.map (g ×ₘ t)) := by
  have h : f ≫ Z.map (𝟙 k ×ₘ 𝟙 y) = f :=
    (congrArg (f ≫ ·) (Z.map_id _)).trans (Category.comp_id f)
  exact IsUnitMap.of_comp (t := 𝟙 y) (h.symm ▸ hf) g t (Category.id_comp t)

/-- Cells of the unit form a row. -/
theorem isGroupedRow_of_isUnitMap (h₀ : ∀ {X x} (f g : X ⟶ Z.obj ((0 : ℕ), x)), f = g)
    (γ : Fin m → ι) (s : ι → (a ⟶ ⦋1⦌)) {v : X ⟶ Z.obj (m, op ⦋1⦌, b)} (hv : IsUnitMap v)
    {x : X ⟶ Z.obj (m, op a, b)} (hx : IsUnitMap x) : IsGroupedRow γ s v x :=
  ⟨fun _ => (hx.comp_map _ _).eq h₀ (hv.comp_map _ _),
    fun _ => (hx.comp_map _ _).eq h₀ (hv.comp_map _ _)⟩

/-- The line of a constant edge meets no member. -/
theorem between_const (s : Fin m → (a ⟶ ⦋1⦌)) {α : ⦋1⦌ ⟶ a}
    (h : α.toOrderHom 0 = α.toOrderHom 1) (x) : (between s α).hom.toFun x = 0 := by
  induction x using Fin.cases with
  | zero => exact (between s α).hom.map_point
  | succ i =>
    refine (between_succ s α i).trans (if_neg fun h' => ?_)
    have h₀ := congrArg (fun g => g.toOrderHom 0) h'
    have h₁ := congrArg (fun g => g.toOrderHom 1) h'
    exact zero_ne_one (h₀.symm.trans ((congrArg (s i).toOrderHom h).trans h₁) : (0 : Fin 2) = 1)

/-- The members of a group between two lines. -/
theorem between_comp_groupHom {γ : Fin m → ι} (s : ι → (a ⟶ ⦋1⦌)) {α : ⦋1⦌ ⟶ a} {j : ι}
    (h : α ≫ s j = 𝟙 _) : between (fun i => s (γ i)) α ≫ groupHom γ j = groupHom γ j := by
  rw [← keep_comp_groupHom, ← Category.assoc, keep_comp_keep]
  exact congrArg (· ≫ groupHom γ j)
    (keep_congr fun i => ⟨And.right, fun e => ⟨(congrArg (α ≫ s ·) e).trans h, e⟩⟩)

theorem between_comp_groupHom_eq_zero {γ : Fin m → ι} (s : ι → (a ⟶ ⦋1⦌)) {α : ⦋1⦌ ⟶ a} {j : ι}
    (h : α ≫ s j ≠ 𝟙 _) (x) : (between (fun i => s (γ i)) α ≫ groupHom γ j).hom.toFun x = 0 := by
  induction x using Fin.cases with
  | zero => exact (between (fun i => s (γ i)) α ≫ groupHom γ j).hom.map_point
  | succ i =>
    refine (congrArg (groupHom γ j).hom.toFun (keep_succ _ i)).trans ?_
    split_ifs with h'
    · exact groupHom_succ_of_ne fun e => h (e ▸ h')
    · exact (groupHom γ j).hom.map_point

end

/-- Edges with a common part that is not constant are equal. -/
theorem eq_of_comp_eq {a d : SimplexCategory} {α α' : ⦋1⦌ ⟶ a} {t t' : d ⟶ ⦋1⦌}
    (h : t ≫ α = t' ≫ α') (hα : α.toOrderHom 0 ≠ α.toOrderHom 1) {i i' : Fin (d.len + 1)}
    (hi : t.toOrderHom i = 0) (hi' : t.toOrderHom i' = 1) : α = α' ∧ t = t' := by
  have h' (j) : α.toOrderHom (t.toOrderHom j) = α'.toOrderHom (t'.toOrderHom j) :=
    congrArg (fun g => g.toOrderHom j) h
  have h₀ := h' i
  have h₁ := h' i'
  rw [hi] at h₀
  rw [hi'] at h₁
  have hlt : t'.toOrderHom i < t'.toOrderHom i' := by
    refine lt_of_not_ge fun hle => hα (le_antisymm (α.toOrderHom.monotone (Fin.zero_le 1)) ?_)
    rw [h₀, h₁]
    exact α'.toOrderHom.monotone hle
  obtain ⟨e₀, e₁⟩ : t'.toOrderHom i = 0 ∧ t'.toOrderHom i' = 1 := by
    generalize t'.toOrderHom i = x, t'.toOrderHom i' = x' at hlt
    change Fin 2 at x x'
    fin_cases x <;> fin_cases x' <;> simp_all
  rw [e₀] at h₀
  rw [e₁] at h₁
  have hαα : α = α' := by
    refine SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun x => ?_))
    change Fin 2 at x
    fin_cases x
    exacts [h₀, h₁]
  subst hαα
  refine ⟨rfl, SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun x => ?_))⟩
  have := h' x
  generalize t.toOrderHom x = y, t'.toOrderHom x = y' at this
  change Fin 2 at y y'
  fin_cases y <;> fin_cases y'
  exacts [rfl, (hα this).elim, (hα this.symm).elim, rfl]

/-- The lines between the columns of a row are cells of the unit. -/
theorem IsRow.isUnitMap {D : Type*} [Category* D]
    {Z : SegalGamma × SimplexCategoryᵒᵖ × SimplexCategoryᵒᵖ ⥤ D} {X : D} {m : ℕ}
    {a : SimplexCategory} {b : SimplexCategoryᵒᵖ} {s : Fin m → (a ⟶ ⦋1⦌)}
    {v : X ⟶ Z.obj (m, op ⦋1⦌, b)} {x : X ⟶ Z.obj (m, op a, b)} (h : IsRow s v x) {k : SegalGamma}
    (g : @Quiver.Hom SegalGamma _ m k) (l : ⦋0⦌ ⟶ a) :
    IsUnitMap (x ≫ Z.map (g ×ₘ l.op ×ₘ 𝟙 b)) := by
  have h' : IsUnitMap (x ≫ Z.map (𝟙 _ ×ₘ (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0 ≫ l).op ×ₘ 𝟙 b)) := by
    rw [h.column]
    exact isUnitMap_comp_map v (between_const s rfl) _
  refine h'.of_comp g ((SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op ×ₘ 𝟙 b)
    (Prod.ext (congrArg Quiver.Hom.op ?_) (Category.comp_id _))
  exact (Category.assoc (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0) (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0)
    l).symm.trans ((congrArg (· ≫ l) (SimplexCategory.isTerminalZero.hom_ext _ (𝟙 _))).trans
      (Category.id_comp l))

/-- A map to an edge is constant, or it meets both ends. -/
theorem exists_const_or {d : SimplexCategory} (t : d ⟶ ⦋1⦌) :
    (∃ j, t = SimplexCategory.const d ⦋0⦌ 0 ≫ SimplexCategory.const ⦋0⦌ ⦋1⦌ j) ∨
      ∃ i i', t.toOrderHom i = 0 ∧ t.toOrderHom i' = 1 := by
  by_cases h : ∃ i i', t.toOrderHom i = 0 ∧ t.toOrderHom i' = 1
  · exact .inr h
  · refine .inl ⟨t.toOrderHom 0,
      SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun x => ?_))⟩
    change t.toOrderHom x = t.toOrderHom 0
    have h₁ := fun e e' => h ⟨x, 0, e, e'⟩
    have h₂ := fun e e' => h ⟨0, x, e, e'⟩
    generalize t.toOrderHom x = y, t.toOrderHom 0 = y' at h₁ h₂
    change Fin 2 at y y'
    fin_cases y <;> fin_cases y'
    exacts [rfl, (h₁ rfl rfl).elim, (h₂ rfl rfl).elim, rfl]

variable {n : ℕ} {R : SegalGamma ⥤ NUpleSimplicialSpace.{u} (n + 2)} {m : ℕ} {a : SimplexCategory}
  {b : SimplexCategoryᵒᵖ} {ι : Type} [DecidableEq ι]

/-- Maps to the cells over `⟨0⟩` are equal if there is a single one. -/
theorem hom_ext_of_subsingleton (h₀ : ∀ K L, Subsingleton (((R.obj (0 : ℕ)).obj K).obj L))
    {x : SimplexCategoryᵒᵖ × SimplexCategoryᵒᵖ} {X : NUpleSimplicialSpace.{u} n}
    (f g : X ⟶ (grids R).obj ((0 : ℕ), x)) : f = g := by
  ext K L z
  exact (h₀ (op ((consFunctor (n + 1)).obj (x.1.unop, (consFunctor n).obj (x.2.unop, K.unop))))
    L).elim _ _

/-- Groups of members of cells are always compatible. -/
theorem comp_map_eq_of_groups (h₀ : ∀ K L, Subsingleton (((R.obj (0 : ℕ)).obj K).obj L))
    {x : SimplexCategoryᵒᵖ × SimplexCategoryᵒᵖ} {X : NUpleSimplicialSpace.{u} n} {γ : Fin m → ι}
    (p : ∀ j, X ⟶ (grids R).obj (Fintype.card {i // γ i = j}, x)) {i j : ι} {d : SegalGamma}
    (t : @Quiver.Hom SegalGamma _ (Fintype.card {i' // γ i' = i}) d)
    (t' : @Quiver.Hom SegalGamma _ (Fintype.card {i // γ i = j}) d)
    (h : groupHom γ i ≫ t = groupHom γ j ≫ t') :
    p i ≫ (grids R).map (t ×ₘ 𝟙 x) = p j ≫ (grids R).map (t' ×ₘ 𝟙 x) := by
  have h' (x) : t.hom.toFun ((groupHom γ i).hom.toFun x) =
      t'.hom.toFun ((groupHom γ j).hom.toFun x) :=
    congrArg (fun f => f.hom.toFun x) h
  by_cases hij : i = j
  · subst hij
    have : t = t' := InducedCategory.hom_ext (Pointed.Hom.ext (funext fun y => by
      obtain ⟨x, rfl⟩ := surjective_groupHom γ i y
      exact h' x))
    rw [this]
  · have ht (y) : t.hom.toFun y = 0 := by
      obtain ⟨x, rfl⟩ := surjective_groupHom γ i y
      exact (groupHom_eq_zero x hij).elim (fun e => (congrArg _ e).trans t.hom.map_point)
        fun e => (h' x).trans ((congrArg _ e).trans t'.hom.map_point)
    have ht' (y) : t'.hom.toFun y = 0 := by
      obtain ⟨x, rfl⟩ := surjective_groupHom γ j y
      exact (h' x).symm.trans (ht _)
    exact (isUnitMap_comp_map _ ht _).eq (hom_ext_of_subsingleton h₀) (isUnitMap_comp_map _ ht' _)

/-- **Members can be put into columns**, with prescribed faces in the second direction. -/
theorem exists_isGroupedRow [Finite ι] (hR : IsInjectivelyFibrant (Functor.uncurry.obj R))
    (hR' : IsSymmetricMonoidal R) (h₀ : ∀ K L, Subsingleton (((R.obj (0 : ℕ)).obj K).obj L))
    (γ : Fin m → ι) (s : ι → (a ⟶ ⦋1⦌)) {κ : Type} {q : κ → SimplexCategoryᵒᵖ} (w : ∀ c, b ⟶ q c)
    {A X : NUpleSimplicialSpace.{u} n} (i : A ⟶ X) [Mono i]
    {y : A ⟶ (grids R).obj ((m : ℕ), op a, b)}
    {v : X ⟶ (grids R).obj ((m : ℕ), op ⦋1⦌, b)}
    (hv : ∀ j, IsUnitMap (v ≫ (grids R).map (𝟙 _ ×ₘ vertices 1 j ×ₘ 𝟙 b)))
    (hy : IsGroupedRow γ s (i ≫ v) y) {u : ∀ c, X ⟶ (grids R).obj ((m : ℕ), op a, q c)}
    (hu : ∀ c, IsGroupedRow γ s (v ≫ (grids R).map (𝟙 _ ×ₘ 𝟙 _ ×ₘ w c)) (u c))
    (huy : ∀ c, i ≫ u c = y ≫ (grids R).map (𝟙 _ ×ₘ 𝟙 _ ×ₘ w c))
    (huu : ∀ {c c' d} (t : q c ⟶ d) (t' : q c' ⟶ d), w c ≫ t = w c' ≫ t' →
      u c ≫ (grids R).map (𝟙 _ ×ₘ 𝟙 _ ×ₘ t) = u c' ≫ (grids R).map (𝟙 _ ×ₘ 𝟙 _ ×ₘ t')) :
    ∃ x : X ⟶ (grids R).obj ((m : ℕ), op a, b), i ≫ x = y ∧ IsGroupedRow γ s v x ∧
      ∀ c, x ≫ (grids R).map (𝟙 _ ×ₘ 𝟙 _ ×ₘ w c) = u c := by
  let W := prodFaces (fun α : ⦋1⦌ ⟶ a => α.op) w
  have hl := rlp_toFaces_groups (x := (op a, b)) γ hR hR' h₀ W i inferInstance
  let p (j : ι) : X ⟶ (grids R).obj (Fintype.card {i // γ i = j}, op a, b) :=
    v ≫ (grids R).map (groupHom γ j ×ₘ (s j).op ×ₘ 𝟙 b)
  let z (α : ⦋1⦌ ⟶ a) : X ⟶ (grids R).obj ((m : ℕ), op ⦋1⦌, b) :=
    v ≫ (grids R).map (between (fun i => s (γ i)) α ×ₘ 𝟙 _ ×ₘ 𝟙 b)
  have unit {k : SegalGamma} (g : @Quiver.Hom SegalGamma _ m k) {d : SimplexCategory}
      (t : d ⟶ ⦋1⦌) : IsUnitMap (v ≫ (grids R).map (g ×ₘ t.op ×ₘ 𝟙 b)) ∨
        ∃ i i', t.toOrderHom i = 0 ∧ t.toOrderHom i' = 1 :=
    (exists_const_or t).imp_left fun ⟨j, hj⟩ => (hv j).of_comp g
      ((SimplexCategory.const d ⦋0⦌ 0).op ×ₘ 𝟙 b)
      (Prod.ext (congrArg Quiver.Hom.op hj).symm (Category.comp_id _))
  have hpz (j α) : p j ≫ (grids R).map (𝟙 _ ×ₘ α.op ×ₘ 𝟙 b) =
      z α ≫ (grids R).map (groupHom γ j ×ₘ 𝟙 _ ×ₘ 𝟙 b) := by
    refine (comp_map_comp_map v _ _ (h := groupHom γ j ×ₘ (α ≫ s j).op ×ₘ 𝟙 b)
      (Prod.ext (Category.comp_id _) (Prod.ext rfl (Category.comp_id _)))).trans (Eq.trans ?_
        (comp_map_comp_map v _ _
          (h := (between (fun i => s (γ i)) α ≫ groupHom γ j) ×ₘ 𝟙 _ ×ₘ 𝟙 b)
          (Prod.ext rfl (Prod.ext (Category.comp_id _) (Category.comp_id _)))).symm)
    by_cases h : α ≫ s j = 𝟙 _
    · rw [h, between_comp_groupHom s h, op_id]
    · refine IsUnitMap.eq (hom_ext_of_subsingleton h₀) ((unit _ _).resolve_right ?_)
        (isUnitMap_comp_map v (between_comp_groupHom_eq_zero s h) _)
      rintro ⟨i, i', hi, hi'⟩
      exact h (eq_of_comp_eq (t' := 𝟙 _) (α := 𝟙 ⦋1⦌)
        ((Category.comp_id _).trans (Category.id_comp _).symm) (by decide) hi hi').2
  have hzz {α α' : ⦋1⦌ ⟶ a} {d : SimplexCategoryᵒᵖ} (t t' : op ⦋1⦌ ⟶ d)
      (h : α.op ≫ t = α'.op ≫ t') :
      z α ≫ (grids R).map (𝟙 _ ×ₘ t ×ₘ 𝟙 b) = z α' ≫ (grids R).map (𝟙 _ ×ₘ t' ×ₘ 𝟙 b) := by
    have hc (α : ⦋1⦌ ⟶ a) (t : op ⦋1⦌ ⟶ d) := comp_map_comp_map v
      (between (fun i => s (γ i)) α ×ₘ 𝟙 (op ⦋1⦌) ×ₘ 𝟙 b) (𝟙 _ ×ₘ t ×ₘ 𝟙 b)
      (h := between (fun i => s (γ i)) α ×ₘ t ×ₘ 𝟙 b)
      (Prod.ext (Category.comp_id _) (Prod.ext (Category.id_comp _) (Category.comp_id _)))
    refine (hc α t).trans (Eq.trans ?_ (hc α' t').symm)
    have h' : t.unop ≫ α = t'.unop ≫ α' := congrArg Quiver.Hom.unop h
    have hu (α : ⦋1⦌ ⟶ a) (t : op ⦋1⦌ ⟶ d) :
        IsUnitMap (v ≫ (grids R).map (between (fun i => s (γ i)) α ×ₘ t ×ₘ 𝟙 b)) ∨
          α.toOrderHom 0 ≠ α.toOrderHom 1 ∧
            ∃ i i', t.unop.toOrderHom i = 0 ∧ t.unop.toOrderHom i' = 1 := by
      by_cases h : α.toOrderHom 0 = α.toOrderHom 1
      · exact .inl (isUnitMap_comp_map v (between_const _ h) _)
      · exact (unit _ t.unop).imp_right fun h' => ⟨h, h'⟩
    obtain h₁ | ⟨h₁, i, i', hi, hi'⟩ := hu α t
    · obtain h₂ | ⟨h₂, i, i', hi, hi'⟩ := hu α' t'
      · exact h₁.eq (hom_ext_of_subsingleton h₀) h₂
      · obtain ⟨rfl, e⟩ := eq_of_comp_eq h'.symm h₂ hi hi'
        rw [Quiver.Hom.unop_inj e]
    · obtain ⟨rfl, e⟩ := eq_of_comp_eq h' h₁ hi hi'
      rw [Quiver.Hom.unop_inj e]
  have hpu (j c) : p j ≫ (grids R).map (𝟙 _ ×ₘ 𝟙 _ ×ₘ w c) =
      u c ≫ (grids R).map (groupHom γ j ×ₘ 𝟙 _ ×ₘ 𝟙 _) :=
    (comp_map_comp_map v _ _ (h := groupHom γ j ×ₘ (s j).op ×ₘ w c)
      (Prod.ext (Category.comp_id _) (Prod.ext (Category.comp_id _) (Category.id_comp _)))).trans
        (((hu c).comp_groupHom j).trans (comp_map_comp_map v _ _ (Prod.ext (Category.id_comp _)
          (Prod.ext (Category.id_comp _) (Category.comp_id _))))).symm
  have hzu (α c) : z α ≫ (grids R).map (𝟙 _ ×ₘ 𝟙 _ ×ₘ w c) =
      u c ≫ (grids R).map (𝟙 _ ×ₘ α.op ×ₘ 𝟙 _) :=
    (comp_map_comp_map v _ _ (h := between (fun i => s (γ i)) α ×ₘ 𝟙 _ ×ₘ w c)
      (Prod.ext (Category.comp_id _) (Prod.ext (Category.comp_id _) (Category.id_comp _)))).trans
        (((hu c).column α).trans (comp_map_comp_map v _ _
          (h := between (fun i => s (γ i)) α ×ₘ 𝟙 _ ×ₘ w c) (Prod.ext (Category.id_comp _)
            (Prod.ext (Category.id_comp _) (Category.comp_id _))))).symm
  let Y : SimplexCategoryᵒᵖ × SimplexCategoryᵒᵖ ⥤ NUpleSimplicialSpace.{u} n :=
    Prod.sectR (C := SegalGamma) m _ ⋙ grids R
  let g (c : (⦋1⦌ ⟶ a) ⊕ κ) :
      X ⟶ Y.obj (c.elim (fun _ => (op ⦋1⦌, b)) fun k => (op a, q k)) := Sum.rec z u c
  let d : X ⟶ faces (grids R) (prodFaces (groupHom γ) W) :=
    faces.lift (fun x => Sum.rec p g x) fun {c c' d} t t' e =>
      comp_map_eq_of_prodFaces (Z := grids R) (fun x => Sum.rec p g x)
        (fun {i j d} t t' e => comp_map_eq_of_groups h₀ p t t' e)
        (fun i c => by
          obtain α | c := c
          exacts [hpz i α, hpu i c])
        (fun {c c' d} t t' e => comp_map_eq_of_prodFaces (Z := Y) g
          (fun {j j' _} t t' e => hzz t t' e) hzu (fun {c c' d} t t' e => huu t t' e) t t' e) t t' e
  have comp' {c d : SegalGamma × SimplexCategoryᵒᵖ × SimplexCategoryᵒᵖ} (f : c ⟶ d)
      (x : X ⟶ (grids R).obj c) : i ≫ x ≫ (grids R).map f = (i ≫ x) ≫ (grids R).map f :=
    (Category.assoc _ _ _).symm
  have sq : CommSq y i (toFaces (grids R) (prodFaces (groupHom γ) W)) d :=
    ⟨faces.hom_ext fun c => by
      obtain j | α | c := c
      · exact (hy.comp_groupHom j).trans (comp' _ v).symm
      · exact (hy.column α).trans (comp' _ v).symm
      · exact (huy c).symm⟩
  refine ⟨sq.lift, sq.fac_left, ⟨fun j => ?_, fun α => ?_⟩, fun c => ?_⟩
  · refine comp_map_eq_comp_map (congrArg (· ≫ faces.proj (grids R) (prodFaces _ W) (.inl j))
      sq.fac_right) (groupIncl γ j ×ₘ 𝟙 _ ×ₘ 𝟙 b) ?_ ?_
    · exact Prod.ext (groupHom_comp_incl γ j) (Prod.ext (Category.comp_id _) (Category.comp_id _))
    · exact Prod.ext (groupHom_comp_incl γ j) (Prod.ext (Category.comp_id _) (Category.comp_id _))
  · exact congrArg (· ≫ faces.proj (grids R) (prodFaces _ W) (.inr (.inl α))) sq.fac_right
  · exact congrArg (· ≫ faces.proj (grids R) (prodFaces _ W) (.inr (.inr c))) sq.fac_right

end AdditionalLemmas.CircleCore

end
