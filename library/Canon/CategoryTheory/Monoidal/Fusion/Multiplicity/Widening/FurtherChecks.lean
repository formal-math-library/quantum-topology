import Canon.CategoryTheory.Monoidal.Fusion.Multiplicity
import Mathlib.CategoryTheory.Monoidal.Free.Basic

namespace CategoryTheory.MonoidalCategory

universe w v u

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-- The coherence isomorphism `X ⊗ (Y ⊗ Z) ≅ (X ⊗ Y) ⊗ Z` of `tensorListAppendIso` for the lists
`[X, Y]` and `[Z]` is the inverse associator.
See more: kirillov-balsam-turaev-viro-extended-tqft, Equation (1.4).
Catalogue: qt-not-graphical-calculus-for-pivotal-tensor-categories. -/
theorem tensorListAppendIso_pair_singleton (X Y Z : C) :
    (tensorListAppendIso [X, Y] [Z]).hom = (α_ X Y Z).inv := by
  change X ◁ 𝟙 (Y ⊗ Z) ≫ (α_ X Y Z).inv = (α_ X Y Z).inv
  rw [whiskerLeft_id, Category.id_comp]

/-- The projection `FreeMonoidalCategory.projectObj V` of the free monoidal category on `S` to
`C` sends the boundary object of a list of generators to the boundary object of the list of their
images: `tensorList` is carried through the projection, bracketing and all. Naturality is not
claimed.
See more: kirillov-balsam-turaev-viro-extended-tqft, §1, prose, unnumbered.
Catalogue: qt-not-graphical-calculus-for-pivotal-tensor-categories. -/
theorem projectObj_tensorList {S : Type} (V : S → C) (l : List S) :
    FreeMonoidalCategory.projectObj V (tensorList (l.map FreeMonoidalCategory.of)) =
      tensorList (l.map V) := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    cases l with
    | nil => rfl
    | cons b l =>
      change V a ⊗ FreeMonoidalCategory.projectObj V
        (tensorList ((b :: l).map FreeMonoidalCategory.of)) = V a ⊗ tensorList ((b :: l).map V)
      rw [ih]

variable (k : Type w) [Field k] [Preadditive C] [Linear k C] [MonoidalPreadditive C]

/-- The `n`-fold tensor product of morphisms is additive in its `i`-th factor.
See more: kirillov-balsam-turaev-viro-extended-tqft, Equation (1.2).
Catalogue: qt-def-multiplicity-space-v1-vn. -/
theorem tensorTupleFunctor_map_update_add :
    ∀ (n : ℕ) {V W : Fin n → C} (f : V ⟶ W) (i : Fin n) (g g' : V i ⟶ W i),
      (tensorTupleFunctor C n).map (Function.update f i (g + g')) =
        (tensorTupleFunctor C n).map (Function.update f i g) +
          (tensorTupleFunctor C n).map (Function.update f i g')
  | 0, _, _, _, i, _, _ => i.elim0
  | 1, V, W, f, i, g, g' => by
    obtain rfl : i = 0 := Subsingleton.elim _ _
    change Function.update f 0 (g + g') 0 =
      Function.update f 0 g 0 + Function.update f 0 g' 0
    rw [Function.update_self, Function.update_self, Function.update_self]
  | n + 2, V, W, f, i, g, g' => by
    change (Function.update f i (g + g') 0 ⊗ₘ (tensorTupleFunctor C (n + 1)).map
        (fun j : Fin (n + 1) => Function.update f i (g + g') j.succ)) =
      (Function.update f i g 0 ⊗ₘ (tensorTupleFunctor C (n + 1)).map
        (fun j : Fin (n + 1) => Function.update f i g j.succ)) +
      (Function.update f i g' 0 ⊗ₘ (tensorTupleFunctor C (n + 1)).map
        (fun j : Fin (n + 1) => Function.update f i g' j.succ))
    induction i using Fin.cases with
    | zero =>
      have h : ∀ x : V 0 ⟶ W 0, (fun j : Fin (n + 1) => Function.update f 0 x j.succ) =
          fun j : Fin (n + 1) => f j.succ :=
        fun x => funext fun j => Function.update_of_ne (Fin.succ_ne_zero j) _ _
      rw [h, h, h, Function.update_self, Function.update_self, Function.update_self,
        MonoidalPreadditive.add_tensor]
    | succ j =>
      rw [Function.update_of_ne (Fin.succ_ne_zero j).symm,
        Function.update_of_ne (Fin.succ_ne_zero j).symm,
        Function.update_of_ne (Fin.succ_ne_zero j).symm,
        Function.update_comp_eq_of_injective' f (Fin.succ_injective _) j,
        Function.update_comp_eq_of_injective' f (Fin.succ_injective _) j,
        Function.update_comp_eq_of_injective' f (Fin.succ_injective _) j,
        tensorTupleFunctor_map_update_add (n + 1) (V := fun j => V j.succ)
          (W := fun j => W j.succ) (fun j => f j.succ) j g g',
        MonoidalPreadditive.tensor_add]

/-- The multiplicity functor is additive in each argument: adding in the `i`-th component of a
morphism of tuples adds the images. The additive twin of `multiplicityFunctor_map_update_smul`.
See more: kirillov-balsam-turaev-viro-extended-tqft, Equation (1.2).
Catalogue: qt-def-multiplicity-space-v1-vn. -/
theorem multiplicityFunctor_map_update_add (n : ℕ) {V W : Fin n → C} (f : V ⟶ W) (i : Fin n)
    (g g' : V i ⟶ W i) :
    (multiplicityFunctor C k n).map (Function.update f i (g + g')) =
      (multiplicityFunctor C k n).map (Function.update f i g) +
        (multiplicityFunctor C k n).map (Function.update f i g') := by
  refine ModuleCat.hom_ext (LinearMap.ext fun (φ : 𝟙_ C ⟶ (tensorTupleFunctor C n).obj V) => ?_)
  change φ ≫ (tensorTupleFunctor C n).map (Function.update f i (g + g')) =
    φ ≫ (tensorTupleFunctor C n).map (Function.update f i g) +
      φ ≫ (tensorTupleFunctor C n).map (Function.update f i g')
  rw [tensorTupleFunctor_map_update_add, Preadditive.comp_add]

variable [MonoidalLinear k C]

/-- The `n`-fold tensor product of morphisms is `k`-linear in its `i`-th factor: scalars.
See more: kirillov-balsam-turaev-viro-extended-tqft, Equation (1.2).
Catalogue: qt-def-multiplicity-space-v1-vn. -/
theorem tensorTupleFunctor_map_update_smul :
    ∀ (n : ℕ) {V W : Fin n → C} (f : V ⟶ W) (i : Fin n) (a : k) (g : V i ⟶ W i),
      (tensorTupleFunctor C n).map (Function.update f i (a • g)) =
        a • (tensorTupleFunctor C n).map (Function.update f i g)
  | 0, _, _, _, i, _, _ => i.elim0
  | 1, V, W, f, i, a, g => by
    obtain rfl : i = 0 := Subsingleton.elim _ _
    change Function.update f 0 (a • g) 0 = a • Function.update f 0 g 0
    rw [Function.update_self, Function.update_self]
  | n + 2, V, W, f, i, a, g => by
    change (Function.update f i (a • g) 0 ⊗ₘ (tensorTupleFunctor C (n + 1)).map
        (fun j : Fin (n + 1) => Function.update f i (a • g) j.succ)) =
      a • (Function.update f i g 0 ⊗ₘ (tensorTupleFunctor C (n + 1)).map
        (fun j : Fin (n + 1) => Function.update f i g j.succ))
    induction i using Fin.cases with
    | zero =>
      have h : ∀ x : V 0 ⟶ W 0, (fun j : Fin (n + 1) => Function.update f 0 x j.succ) =
          fun j : Fin (n + 1) => f j.succ :=
        fun x => funext fun j => Function.update_of_ne (Fin.succ_ne_zero j) _ _
      rw [h, h, Function.update_self, Function.update_self, tensorHom_def, tensorHom_def,
        MonoidalLinear.smul_whiskerRight, Linear.smul_comp]
    | succ j =>
      rw [Function.update_of_ne (Fin.succ_ne_zero j).symm,
        Function.update_of_ne (Fin.succ_ne_zero j).symm,
        Function.update_comp_eq_of_injective' f (Fin.succ_injective _) j,
        Function.update_comp_eq_of_injective' f (Fin.succ_injective _) j,
        tensorTupleFunctor_map_update_smul (n + 1) (V := fun j => V j.succ)
          (W := fun j => W j.succ) (fun j => f j.succ) j a g,
        tensorHom_def, tensorHom_def, MonoidalLinear.whiskerLeft_smul, Linear.comp_smul]

/-- The multiplicity functor is `k`-linear in each argument: rescaling the `i`-th component of a
morphism of tuples rescales its image. With `multiplicityFunctor_map_update_add`, the functor is
multilinear on tuples of morphisms.
See more: kirillov-balsam-turaev-viro-extended-tqft, Equation (1.2).
Catalogue: qt-def-multiplicity-space-v1-vn. -/
theorem multiplicityFunctor_map_update_smul (n : ℕ) {V W : Fin n → C} (f : V ⟶ W) (i : Fin n)
    (a : k) (g : V i ⟶ W i) :
    (multiplicityFunctor C k n).map (Function.update f i (a • g)) =
      a • (multiplicityFunctor C k n).map (Function.update f i g) := by
  refine ModuleCat.hom_ext (LinearMap.ext fun (φ : 𝟙_ C ⟶ (tensorTupleFunctor C n).obj V) => ?_)
  change φ ≫ (tensorTupleFunctor C n).map (Function.update f i (a • g)) =
    a • (φ ≫ (tensorTupleFunctor C n).map (Function.update f i g))
  rw [tensorTupleFunctor_map_update_smul, Linear.comp_smul]

/-- For two strands, rescaling the first factor of `f₀ ⊗ f₁` rescales the action of the
multiplicity functor on a coupon `φ : 𝟙 ⟶ V₀ ⊗ V₁`.
See more: kirillov-balsam-turaev-viro-extended-tqft, Equation (1.2).
Catalogue: qt-def-multiplicity-space-v1-vn. -/
theorem multiplicityFunctor_map_two_smul_left (V W : Fin 2 → C) (f : V ⟶ W) (a : k)
    (φ : 𝟙_ C ⟶ V 0 ⊗ V 1) :
    φ ≫ ((a • f 0) ⊗ₘ f 1) = a • ((multiplicityFunctor C k 2).map f).hom φ := by
  change _ = a • (φ ≫ (f 0 ⊗ₘ f 1))
  rw [tensorHom_def, tensorHom_def, MonoidalLinear.smul_whiskerRight, Linear.smul_comp,
    Linear.comp_smul]

end CategoryTheory.MonoidalCategory
