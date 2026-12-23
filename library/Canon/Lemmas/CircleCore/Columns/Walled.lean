/-
Cells whose lines are degenerate images of an object.
-/
import Canon.Lemmas.CircleCore.Fillers.Chosen
import Canon.Lemmas.CircleCore.Labels.Points

/-!
# Cells between constant lines

Let `x` be an object of a symmetric monoidal higher category `R`, which is injectively fibrant and
has a single cell over `⟨0⟩` in every level. The cells of the grids of `R` with any number of
columns whose lines in the first direction are degenerate images of `x` can be chosen with given
faces, if the faces have such lines too: lines need not be prescribed.

## Main definitions and results

* `AdditionalLemmas.CircleCore.stepMap γ β`: a change of labels and steps, for any number of columns.
* `AdditionalLemmas.CircleCore.IsWalled x ξ f`: the lines of the cells are degenerate images of `x`, put
  in at the place `ξ` of the labels.
* `AdditionalLemmas.CircleCore.exists_walled`: walled cells with given walled faces.
-/

universe u

open CategoryTheory Simplicial Opposite HigherCat HigherCat.NUpleSimplicialSpace
open MorphismProperty (monomorphisms)
open SimplexCategory (δ)
open scoped Prod

noncomputable section

namespace AdditionalLemmas.CircleCore

variable {n : ℕ} {R : SegalGamma ⥤ NUpleSimplicialSpace.{u} (n + 2)} (x : (R.obj (1 : ℕ)).Obj)
  {Y Y' : NUpleSimplicialSpace.{u} n} {a : SimplexCategory} {m m' m'' : SegalGamma}
  {b b' b'' : SimplexCategoryᵒᵖ}

/-- A change of labels and of steps in the second direction, for cells with `a` columns. -/
def stepMap (γ : m ⟶ m') (β : b ⟶ b') :
    (grids R).obj (m, op a, b) ⟶ (grids R).obj (m', op a, b') :=
  (grids R).map (γ ×ₘ 𝟙 (op a) ×ₘ β)

theorem stepMap_comp (γ : m ⟶ m') (β : b ⟶ b') (γ' : m' ⟶ m'') (β' : b' ⟶ b'') :
    stepMap (R := R) (a := a) γ β ≫ stepMap γ' β' = stepMap (γ ≫ γ') (β ≫ β') :=
  ((grids R).map_comp _ _).symm.trans (congrArg (grids R).map
    (Prod.ext rfl (Prod.ext (Category.id_comp _) rfl)))

theorem constAt_comp_stepMap (ξ : @Quiver.Hom SegalGamma _ (1 : ℕ) m) (γ : m ⟶ m') (β : b ⟶ b') :
    constAt x ξ (op a) b Y ≫ stepMap γ β = constAt x (ξ ≫ γ) (op a) b' Y :=
  constAt_comp x _ rfl

theorem stepMap_stepMap (f : Y ⟶ (grids R).obj (m, op a, b)) (γ : m ⟶ m') (β : b ⟶ b')
    (γ' : m' ⟶ m'') (β' : b' ⟶ b'') :
    (f ≫ stepMap γ β) ≫ stepMap γ' β' = f ≫ stepMap (γ ≫ γ') (β ≫ β') := by
  rw [Category.assoc, stepMap_comp]

/-- A face of a face. -/
theorem comp_stepMap_of_eq {f : Y ⟶ (grids R).obj (m, op a, b)} {γ : m ⟶ m'} {β : b ⟶ b'} {f'}
    (h : f ≫ stepMap γ β = f') (γ' : m' ⟶ m'') (β' : b' ⟶ b'') {t : m ⟶ m''} {s : b ⟶ b''}
    (h₁ : γ ≫ γ' = t) (h₂ : β ≫ β' = s) : f ≫ stepMap t s = f' ≫ stepMap γ' β' := by
  rw [← h, stepMap_stepMap, h₁, h₂]

/-- Cells that agree at a common face agree at its faces. -/
theorem comp_stepMap_eq {m₁ m₂ m₃ m₄ : SegalGamma} {b₁ b₂ b₃ b₄ : SimplexCategoryᵒᵖ}
    {y : Y ⟶ (grids R).obj (m₁, op a, b₁)} {y' : Y ⟶ (grids R).obj (m₂, op a, b₂)} {γ : m₁ ⟶ m₃}
    {β : b₁ ⟶ b₃} {γ' : m₂ ⟶ m₃} {β' : b₂ ⟶ b₃} (h : y ≫ stepMap γ β = y' ≫ stepMap γ' β')
    (γ₀ : m₃ ⟶ m₄) (β₀ : b₃ ⟶ b₄) {t : m₁ ⟶ m₄} {s : b₁ ⟶ b₄} {t' : m₂ ⟶ m₄} {s' : b₂ ⟶ b₄}
    (h₁ : γ ≫ γ₀ = t) (h₂ : β ≫ β₀ = s) (h₃ : γ' ≫ γ₀ = t') (h₄ : β' ≫ β₀ = s') :
    y ≫ stepMap t s = y' ≫ stepMap t' s' := by
  rw [← h₁, ← h₂, ← h₃, ← h₄, ← stepMap_comp, ← stepMap_comp, reassoc_of% h]

theorem id_comm {C : Type*} [Category* C] {X Y : C} (f : X ⟶ Y) : f ≫ 𝟙 Y = 𝟙 X ≫ f :=
  (Category.comp_id f).trans (Category.id_comp f).symm

theorem op_comp_vertices {b b' : ℕ} (f : ⦋b⦌ ⟶ ⦋b'⦌) {i : Fin (b + 1)} {j : Fin (b' + 1)}
    (h : f.toOrderHom i = j) : f.op ≫ vertices b i = vertices b' j := by
  subst h
  rfl

/-- The faces opposite to the first and the last vertex commute. -/
theorem δ_last_op_comp_δ_zero_op (N : ℕ) : (δ (Fin.last (N + 2))).op ≫ (δ 0).op =
    (δ 0).op ≫ (δ (Fin.last (N + 1))).op := by
  refine Quiver.Hom.unop_inj ?_
  ext i
  simp [δ]

variable {x} in
/-- Faces of constant cells are constant. -/
theorem comp_stepMap_eq_constAt {m₁ m₃ m₄ : SegalGamma}
    {b₁ b₃ b₄ : SimplexCategoryᵒᵖ} {y : Y ⟶ (grids R).obj (m₁, op a, b₁)} {γ : m₁ ⟶ m₃}
    {β : b₁ ⟶ b₃} {ξ : @Quiver.Hom SegalGamma _ (1 : ℕ) m₃}
      (h : y ≫ stepMap γ β = constAt x ξ _ _ _)
    (γ₀ : m₃ ⟶ m₄) (β₀ : b₃ ⟶ b₄) {t : m₁ ⟶ m₄} {s : b₁ ⟶ b₄}
    {ξ' : @Quiver.Hom SegalGamma _ (1 : ℕ) m₄} (h₁ : γ ≫ γ₀ = t) (h₂ : β ≫ β₀ = s)
    (h₃ : ξ ≫ γ₀ = ξ') : y ≫ stepMap t s = constAt x ξ' _ _ _ := by
  rw [← h₁, ← h₂, ← h₃, ← stepMap_comp, reassoc_of% h]
  exact constAt_comp_stepMap x _ _ _

variable {x} in
/-- Cells in which all labels are forgotten are constant. -/
theorem comp_stepMap_zero (hR₀ : ∀ K L, Subsingleton (((R.obj (0 : ℕ)).obj K).obj L))
    (f : Y ⟶ (grids R).obj (m, op a, b)) {γ : m ⟶ m'} (hγ : ∀ y, γ.hom.toFun y = 0) (β : b ⟶ b')
    {ξ : @Quiver.Hom SegalGamma _ (1 : ℕ) m'} (hξ : ∀ y, ξ.hom.toFun y = 0) :
    f ≫ stepMap γ β = constAt x ξ (op a) b' Y := by
  have h : stepMap (R := R) (a := a) γ β = stepMap (SegalGamma.zeroHom m) β ≫
      stepMap (SegalGamma.unitHom m') (𝟙 b') := by
    rw [stepMap_comp, Category.comp_id, eq_zeroHom_comp_unitHom hγ]
  have h' : constAt x ξ (op a) b' Y =
      constAt x (SegalGamma.zeroHom (1 : ℕ)) (op a) b' Y ≫ stepMap (SegalGamma.unitHom m') (𝟙 b') :=
        by
    rw [constAt_comp_stepMap, eq_zeroHom_comp_unitHom hξ]
  rw [h, h', ← Category.assoc]
  refine congrArg (· ≫ _) ?_
  ext K L z
  exact (hR₀ (op ((consFunctor (n + 1)).obj (a, (consFunctor n).obj (b'.unop, K.unop)))) L).elim _ _

/-- The lines of the cells in the first direction are degenerate images of `x`, put in at the
place `ξ`. -/
def IsWalled (ξ : @Quiver.Hom SegalGamma _ (1 : ℕ) m) (f : Y ⟶ (grids R).obj (m, op a, b)) : Prop :=
  ∀ v : ⦋0⦌ ⟶ a, f ≫ (grids R).map (𝟙 m ×ₘ v.op ×ₘ 𝟙 b) = constAt x ξ _ _ _

variable {x} {ξ : @Quiver.Hom SegalGamma _ (1 : ℕ) m}

theorem IsWalled.map {f : Y ⟶ (grids R).obj (m, op a, b)} (h : IsWalled x ξ f) {γ : m ⟶ m'}
    {β : b ⟶ b'} {ξ' : @Quiver.Hom SegalGamma _ (1 : ℕ) m'} (hξ : ξ ≫ γ = ξ') :
    IsWalled x ξ' (f ≫ stepMap γ β) := fun v => by
  have e : (γ ×ₘ 𝟙 (op a) ×ₘ β) ≫ (𝟙 m' ×ₘ v.op ×ₘ 𝟙 b') =
      (𝟙 m ×ₘ v.op ×ₘ 𝟙 b) ≫ (γ ×ₘ 𝟙 (op ⦋0⦌) ×ₘ β) := by simp
  rw [stepMap, Category.assoc, ← (grids R).map_comp, e, (grids R).map_comp, ← Category.assoc, h v]
  exact constAt_comp x _ hξ

theorem IsWalled.comp {f : Y ⟶ (grids R).obj (m, op a, b)} (h : IsWalled x ξ f) (g : Y' ⟶ Y) :
    IsWalled x ξ (g ≫ f) := fun v =>
  (Category.assoc _ _ _).trans (congrArg (g ≫ ·) (h v))

theorem isWalled_constAt : IsWalled x ξ (constAt x ξ (op a) b Y) := fun _ =>
  constAt_comp x _ (Category.comp_id ξ)

section Lines

variable {ι : Type} {c : ι → SegalGamma × SimplexCategoryᵒᵖ}

/-- Faces in the labels and in the second direction, together with all lines in the first one. -/
def linedFaces (s : ∀ j, (m, b) ⟶ c j) (a : SimplexCategory) :
    ∀ k : ι ⊕ (⦋0⦌ ⟶ a), (m, op a, b) ⟶
      (k.elim (fun j => ((c j).1, op a, (c j).2)) fun _ => (m, op ⦋0⦌, b) :
        SegalGamma × SimplexCategoryᵒᵖ × SimplexCategoryᵒᵖ)
  | .inl j => (s j).1 ×ₘ 𝟙 _ ×ₘ (s j).2
  | .inr v => 𝟙 _ ×ₘ v.op ×ₘ 𝟙 _

variable {s : ∀ j, (m, b) ⟶ c j} {y : ∀ j, Y ⟶ (grids R).obj ((c j).1, op a, (c j).2)}

/-- A face of a walled cell agrees with the lines. -/
theorem map_eq_constAt_map (hy : ∀ j, IsWalled x (ξ ≫ (s j).1) (y j)) (j : ι) (v : ⦋0⦌ ⟶ a)
    {d : SegalGamma × SimplexCategoryᵒᵖ × SimplexCategoryᵒᵖ} (t : ((c j).1, op a, (c j).2) ⟶ d)
    (t' : (m, op ⦋0⦌, b) ⟶ d)
    (h : ((s j).1 ×ₘ 𝟙 (op a) ×ₘ (s j).2) ≫ t = (𝟙 m ×ₘ v.op ×ₘ 𝟙 b) ≫ t') :
    y j ≫ (grids R).map t = constAt x ξ (op ⦋0⦌) b Y ≫ (grids R).map t' := by
  have h₀ : (s j).1 ≫ t.1 = t'.1 := (congrArg (fun g => g.1) h).trans (Category.id_comp _)
  have h₁ : t.2.1 = v.op ≫ t'.2.1 :=
    (Category.id_comp _).symm.trans (congrArg (fun g => g.2.1) h)
  let g : ((c j).1, op ⦋0⦌, (c j).2) ⟶ d := t.1 ×ₘ t'.2.1 ×ₘ t.2.2
  have e : (𝟙 (c j).1 ×ₘ v.op ×ₘ 𝟙 (c j).2) ≫ g = t :=
    Prod.ext (Category.id_comp _) (Prod.ext h₁.symm (Category.id_comp _))
  rw [← e, (grids R).map_comp, ← Category.assoc, hy j v]
  exact (constAt_comp x g ((Category.assoc _ _ _).trans (congrArg (ξ ≫ ·) h₀))).trans
    (constAt_comp x _ rfl).symm

/-- Compatible walled faces and constant lines. -/
def linedFaces.lift (hy : ∀ j, IsWalled x (ξ ≫ (s j).1) (y j))
    (hyy : ∀ {j j' d} (t : c j ⟶ d) (t' : c j' ⟶ d), s j ≫ t = s j' ≫ t' →
      y j ≫ stepMap t.1 t.2 = y j' ≫ stepMap t'.1 t'.2) :
    Y ⟶ faces (grids R) (linedFaces s a) :=
  faces.lift (Sum.rec y fun _ => constAt x ξ (op ⦋0⦌) b Y) fun {k k' d} t t' h => by
    obtain j | v := k <;> obtain j' | v' := k'
    · have h₁ : t.2.1 = t'.2.1 := (Category.id_comp _).symm.trans
        ((congrArg (fun g => g.2.1) h).trans (Category.id_comp _))
      refine comp_map_eq_comp_map (hyy (t.1 ×ₘ t.2.2) (t'.1 ×ₘ t'.2.2) (Prod.ext
        (congrArg (fun g => g.1) h) (congrArg (fun g => g.2.2) h))) (𝟙 _ ×ₘ t.2.1 ×ₘ 𝟙 _) ?_ ?_
      · exact Prod.ext (Category.comp_id _) (Prod.ext (Category.id_comp _) (Category.comp_id _))
      · exact Prod.ext (Category.comp_id _)
          (Prod.ext ((Category.id_comp _).trans h₁) (Category.comp_id _))
    · exact map_eq_constAt_map hy j v' t t' h
    · exact (map_eq_constAt_map hy j' v t' t h.symm).symm
    · exact (constAt_comp x _ rfl).trans (constAt_comp x _ (congrArg (ξ ≫ ·)
        ((Category.id_comp _).symm.trans
          ((congrArg (fun g => g.1) h).trans (Category.id_comp _))).symm)).symm

/-- **Walled cells with given walled faces.** -/
theorem exists_walled
    (hs : (monomorphisms (NUpleSimplicialSpace.{u} n)).rlp (toFaces (grids R) (linedFaces s a)))
    (i : Y' ⟶ Y) [Mono i] {u : Y' ⟶ (grids R).obj (m, op a, b)} (hu : IsWalled x ξ u)
    (hy : ∀ j, IsWalled x (ξ ≫ (s j).1) (y j))
    (hyy : ∀ {j j' d} (t : c j ⟶ d) (t' : c j' ⟶ d), s j ≫ t = s j' ≫ t' →
      y j ≫ stepMap t.1 t.2 = y j' ≫ stepMap t'.1 t'.2)
    (hiu : ∀ j, i ≫ y j = u ≫ stepMap (s j).1 (s j).2) :
    ∃ T : Y ⟶ (grids R).obj (m, op a, b), i ≫ T = u ∧ IsWalled x ξ T ∧
      ∀ j, T ≫ stepMap (s j).1 (s j).2 = y j := by
  have := hs i (MorphismProperty.monomorphisms.infer_property i)
  have sq : CommSq u i (toFaces (grids R) (linedFaces s a)) (linedFaces.lift hy hyy) :=
    ⟨faces.hom_ext fun k => by
      obtain j | v := k
      · exact (hiu j).symm
      · exact hu v⟩
  exact ⟨sq.lift, sq.fac_left,
    fun v => congrArg (· ≫ faces.proj (grids R) (linedFaces s a) (.inr v)) sq.fac_right,
    fun j => congrArg (· ≫ faces.proj (grids R) (linedFaces s a) (.inl j)) sq.fac_right⟩

end Lines

end AdditionalLemmas.CircleCore

end
