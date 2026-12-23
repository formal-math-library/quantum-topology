/-
Faces of cells in their labels and in the second direction, and maps of systems of columns.
-/
import Canon.Lemmas.CircleCore.Columns.Walled

/-!
# Maps of systems of columns

The cells of one system of columns can be faces of the cells of another one, in their labels and in
the second direction. This gives a map between the families of cells of the two systems, for any
number of columns.

## Main definitions

* `AdditionalLemmas.CircleCore.part y γ β`: a face of a cell in its labels and in the second direction.
* `AdditionalLemmas.CircleCore.ColumnSystem.ofWalled`: families of cells with constant lines.
* `AdditionalLemmas.CircleCore.ColumnSystem.derived`: the map to the families of cells of a system that
  are faces of those of another one.
-/

universe u

open CategoryTheory Simplicial Opposite HigherCat HigherCat.NUpleSimplicialSpace
open scoped Prod

noncomputable section

namespace AdditionalLemmas.CircleCore

variable {n : ℕ} {R : SegalGamma ⥤ NUpleSimplicialSpace.{u} (n + 2)} {x : (R.obj (1 : ℕ)).Obj}
  {Y Y' : NUpleSimplicialSpace.{u} n} {a : SimplexCategory}

/-- The face of a cell in its labels and in the second direction. -/
def part {m m' : SegalGamma} {b b' : SimplexCategoryᵒᵖ} (y : Y ⟶ (grids R).obj (m, op a, b))
    (γ : m ⟶ m') (β : b ⟶ b') : Y ⟶ (grids R).obj (m', op a, b') :=
  y ≫ (grids R).map (γ ×ₘ 𝟙 (op a) ×ₘ β)

theorem part_part {m m' m'' : SegalGamma} {b b' b'' : SimplexCategoryᵒᵖ}
    (y : Y ⟶ (grids R).obj (m, op a, b)) (γ : m ⟶ m') (β : b ⟶ b') (γ' : m' ⟶ m'') (β' : b' ⟶ b'') :
    part (part y γ β) γ' β' = part y (γ ≫ γ') (β ≫ β') := by
  rw [part, part, part, Category.assoc, ← Functor.map_comp]
  exact congrArg (fun g => y ≫ (grids R).map g) (Prod.ext rfl (Prod.ext (Category.id_comp _) rfl))

/-- Two ways to take a face of a face. -/
theorem part_part_eq {m m₁ m₂ m' : SegalGamma} {b b₁ b₂ b' : SimplexCategoryᵒᵖ}
    {y : Y ⟶ (grids R).obj (m, op a, b)} {γ₁ : m ⟶ m₁} {β₁ : b ⟶ b₁} {γ₂ : m ⟶ m₂} {β₂ : b ⟶ b₂}
    {γ₁' : m₁ ⟶ m'} {β₁' : b₁ ⟶ b'} {γ₂' : m₂ ⟶ m'} {β₂' : b₂ ⟶ b'} (h₁ : γ₁ ≫ γ₁' = γ₂ ≫ γ₂')
    (h₂ : β₁ ≫ β₁' = β₂ ≫ β₂') : part (part y γ₁ β₁) γ₁' β₁' = part (part y γ₂ β₂) γ₂' β₂' := by
  rw [part_part, h₁, h₂, part_part]

theorem part_eq {m m' : SegalGamma} {b b' : SimplexCategoryᵒᵖ}
    {y : Y ⟶ (grids R).obj (m, op a, b)} {γ γ' : m ⟶ m'} {β β' : b ⟶ b'} (h₁ : γ = γ')
    (h₂ : β = β') : part y γ β = part y γ' β' := by
  rw [h₁, h₂]

theorem part_id {m : SegalGamma} {b : SimplexCategoryᵒᵖ} (y : Y ⟶ (grids R).obj (m, op a, b)) :
    part y (𝟙 _) (𝟙 _) = y :=
  (congrArg (y ≫ ·) ((grids R).map_id _)).trans (Category.comp_id _)

theorem comp_part {m m' : SegalGamma} {b b' : SimplexCategoryᵒᵖ} (f : Y' ⟶ Y)
    (y : Y ⟶ (grids R).obj (m, op a, b)) (γ : m ⟶ m') (β : b ⟶ b') :
    f ≫ part y γ β = part (f ≫ y) γ β :=
  (Category.assoc _ _ _).symm

/-- Cells with a common face have the faces of this face in common. -/
theorem part_congr {m₁ m₂ m m' : SegalGamma} {b₁ b₂ b b' : SimplexCategoryᵒᵖ}
    {y₁ : Y ⟶ (grids R).obj (m₁, op a, b₁)} {y₂ : Y ⟶ (grids R).obj (m₂, op a, b₂)}
    {γ₁ : m₁ ⟶ m} {β₁ : b₁ ⟶ b} {γ₂ : m₂ ⟶ m} {β₂ : b₂ ⟶ b} (h : part y₁ γ₁ β₁ = part y₂ γ₂ β₂)
    (γ : m ⟶ m') (β : b ⟶ b') {γ₁' : m₁ ⟶ m'} {β₁' : b₁ ⟶ b'} {γ₂' : m₂ ⟶ m'} {β₂' : b₂ ⟶ b'}
    (h₁ : γ₁ ≫ γ = γ₁') (h₂ : β₁ ≫ β = β₁') (h₃ : γ₂ ≫ γ = γ₂') (h₄ : β₂ ≫ β = β₂') :
    part y₁ γ₁' β₁' = part y₂ γ₂' β₂' := by
  subst h₁ h₂ h₃ h₄
  rw [← part_part, h, part_part]

variable (x) in
/-- All cells are the same degenerate image of `x`. -/
def IsConstant {m : SegalGamma} {b : SimplexCategoryᵒᵖ} (y : Y ⟶ (grids R).obj (m, op a, b)) :
    Prop :=
  ∃ r, y = constAt x r _ _ _

/-- A face of a constant face is constant. -/
theorem IsConstant.part {m₁ m m' : SegalGamma} {b₁ b b' : SimplexCategoryᵒᵖ}
    {y : Y ⟶ (grids R).obj (m₁, op a, b₁)} {γ₁ : m₁ ⟶ m} {β₁ : b₁ ⟶ b}
    (h : IsConstant x (part y γ₁ β₁)) (γ : m ⟶ m') (β : b ⟶ b') {γ' : m₁ ⟶ m'} {β' : b₁ ⟶ b'}
    (h₁ : γ₁ ≫ γ = γ') (h₂ : β₁ ≫ β = β') : IsConstant x (CircleCore.part y γ' β') := by
  obtain ⟨r, h⟩ := h
  subst h₁ h₂
  rw [← part_part, h]
  exact ⟨_, constAt_comp x _ rfl⟩

/-- A face of a face is constant if it is a face of a constant face. -/
theorem IsConstant.part_part {m₁ m₂ m m' : SegalGamma} {b₁ b₂ b b' : SimplexCategoryᵒᵖ}
    {y : Y ⟶ (grids R).obj (m₁, op a, b₁)} {γ₁ : m₁ ⟶ m} {β₁ : b₁ ⟶ b}
    (h : IsConstant x (CircleCore.part y γ₁ β₁)) {γ₂ : m₁ ⟶ m₂} {β₂ : b₁ ⟶ b₂} {γ₃ : m₂ ⟶ m'}
    {β₃ : b₂ ⟶ b'} (γ : m ⟶ m') (β : b ⟶ b') (h₁ : γ₁ ≫ γ = γ₂ ≫ γ₃) (h₂ : β₁ ≫ β = β₂ ≫ β₃) :
    IsConstant x (CircleCore.part (CircleCore.part y γ₂ β₂) γ₃ β₃) := by
  rw [CircleCore.part_part]
  exact h.part γ β h₁ h₂

theorem part_constAt {m m' : SegalGamma} {b b' : SimplexCategoryᵒᵖ}
    (r : @Quiver.Hom SegalGamma _ (1 : ℕ) m) (γ : m ⟶ m') (β : b ⟶ b') :
    CircleCore.part (constAt x r (op a) b Y) γ β = constAt x (r ≫ γ) _ _ _ :=
  constAt_comp x _ rfl

theorem IsConstant.comp_part {m m' : SegalGamma} {b b' : SimplexCategoryᵒᵖ}
    {y : Y ⟶ (grids R).obj (m, op a, b)} {γ : m ⟶ m'} {β : b ⟶ b'}
    (h : IsConstant x (CircleCore.part y γ β)) (f : Y' ⟶ Y) :
    IsConstant x (CircleCore.part (f ≫ y) γ β) := by
  obtain ⟨r, h⟩ := h
  exact ⟨r, (CircleCore.comp_part f y γ β).symm.trans (congrArg (f ≫ ·) h)⟩

/-- The lines of a face of a cell are degenerate images of the same object. -/
theorem IsWalled.face {m m' : SegalGamma} {b b' : SimplexCategoryᵒᵖ}
    {ξ : @Quiver.Hom SegalGamma _ (1 : ℕ) m} {y : Y ⟶ (grids R).obj (m, op a, b)}
    (h : IsWalled x ξ y) (γ : m ⟶ m') (β : b ⟶ b') : IsWalled x (ξ ≫ γ) (part y γ β) :=
  h.map rfl

/-- In a constant cell the object has the same place as in the lines. -/
theorem IsWalled.eq_constAt {m : SegalGamma} {b : SimplexCategoryᵒᵖ}
    {ξ : @Quiver.Hom SegalGamma _ (1 : ℕ) m} {y : Y ⟶ (grids R).obj (m, op a, b)}
    (h : IsWalled x ξ y) (h' : IsConstant x y) : y = constAt x ξ _ _ _ := by
  obtain ⟨r, h'⟩ := h'
  let v : (m, op a, b) ⟶ (m, op ⦋0⦌, b) := 𝟙 m ×ₘ (SimplexCategory.const ⦋0⦌ a 0).op ×ₘ 𝟙 b
  let w : (m, op ⦋0⦌, b) ⟶ (m, op a, b) := 𝟙 m ×ₘ (SimplexCategory.const a ⦋0⦌ 0).op ×ₘ 𝟙 b
  have h₀ : y ≫ (grids R).map v = constAt x ξ (op ⦋0⦌) b Y := h _
  have h₁ : constAt x r (op a) b Y ≫ (grids R).map v = constAt x r (op ⦋0⦌) b Y :=
    constAt_comp x v (Category.comp_id r)
  have h₂ (r : @Quiver.Hom SegalGamma _ (1 : ℕ) m) :
      constAt x r (op ⦋0⦌) b Y ≫ (grids R).map w = constAt x r (op a) b Y :=
    constAt_comp x w (Category.comp_id r)
  rw [← h₂ ξ, ← h₀, h', h₁, h₂]

/-- The faces of a cell with other columns. -/
theorem part_comp_map {a' : SimplexCategory} (φ : a' ⟶ a) {m m' : SegalGamma}
    {b b' : SimplexCategoryᵒᵖ} (y : Y ⟶ (grids R).obj (m, op a, b)) (γ : m ⟶ m') (β : b ⟶ b') :
    part y γ β ≫ (grids R).map (𝟙 _ ×ₘ φ.op ×ₘ 𝟙 _) =
      part (y ≫ (grids R).map (𝟙 _ ×ₘ φ.op ×ₘ 𝟙 _)) γ β :=
  map_comp_map_eq (face_comp_line _ _ _)

namespace ColumnSystem

variable {S T : ColumnSystem} {j : T.ι → S.ι} {u : ∀ i, S.c (j i) ⟶ T.c i}

/-- The lines of the cells in a system of columns. -/
theorem isWalled_proj (i : S.ι) : IsWalled x (S.ξ i) (S.proj x a i) :=
  fun v => proj_line i v

/-- Walled cells with the given equations and constant faces. -/
def ofWalled (y : ∀ i, Y ⟶ (grids R).obj ((S.c i).1, op a, (S.c i).2))
    (hy : ∀ i, IsWalled x (S.ξ i) (y i))
    (h : ∀ k, part (y (S.s k)) (S.f k).1 (S.f k).2 = part (y (S.t k)) (S.g k).1 (S.g k).2)
    (h' : ∀ k, IsConstant x (part (y (S.r k)) (S.p k).1 (S.p k).2)) : Y ⟶ S.space x a :=
  lift y h (fun k => ((hy (S.r k)).face _ _).eq_constAt (h' k)) hy

theorem ofWalled_proj (y : ∀ i, Y ⟶ (grids R).obj ((S.c i).1, op a, (S.c i).2)) (hy h h')
    (i : S.ι) : ofWalled (x := x) y hy h h' ≫ S.proj x a i = y i :=
  rfl

variable (j u) in
/-- The families of cells of a system that are faces of the cells of another one. -/
def derived (hξ : ∀ i, S.ξ (j i) ≫ (u i).1 = T.ξ i)
    (h : ∀ k, part (S.proj x a (j (T.s k))) ((u (T.s k)).1 ≫ (T.f k).1)
      ((u (T.s k)).2 ≫ (T.f k).2) = part (S.proj x a (j (T.t k))) ((u (T.t k)).1 ≫ (T.g k).1)
        ((u (T.t k)).2 ≫ (T.g k).2))
    (h' : ∀ k, IsConstant x (part (S.proj x a (j (T.r k))) ((u (T.r k)).1 ≫ (T.p k).1)
      ((u (T.r k)).2 ≫ (T.p k).2))) : S.space x a ⟶ T.space x a :=
  ofWalled (fun i => part (S.proj x a (j i)) (u i).1 (u i).2)
    (fun i => hξ i ▸ (isWalled_proj (j i)).face _ _)
    (fun k => (part_part _ _ _ _ _).trans ((h k).trans (part_part _ _ _ _ _).symm))
    fun k => (part_part _ _ _ _ _).symm ▸ h' k

theorem derived_proj (hξ) (h) (h') (i : T.ι) :
    derived (x := x) (a := a) j u hξ h h' ≫ T.proj x a i =
      part (S.proj x a (j i)) (u i).1 (u i).2 :=
  rfl

/-- Faces of cells are compatible with a change of columns. -/
theorem restrict_comp_derived {a' : SimplexCategory} (φ : a' ⟶ a) (hξ) (h) (h') (h₁) (h₁') :
    restrict φ ≫ derived (x := x) j u hξ h h' = derived j u hξ h₁ h₁' ≫ restrict φ :=
  hom_ext fun _ => (part_comp_map φ _ _ _).symm

end ColumnSystem

end AdditionalLemmas.CircleCore

end
