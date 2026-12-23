import Canon.CategoryTheory.Enriched.Tensored
import Canon.Lemmas.CategoryTheory.Enriched.FlipLoop
import Canon.Models.GSetBicomplete
import Mathlib.CategoryTheory.Monoidal.Closed.Types
import Mathlib.CategoryTheory.Types.Basic

/-!
# Tests of tensors and cotensors

A closed monoidal category is tensored over itself, a symmetric one also cotensored; over sets
the tensor is the product and the cotensor the set of maps; the monoid `ℕ`, as a category
enriched over sets, is neither tensored nor cotensored. Tensors are unique up to isomorphism,
associative, and functorial in both arguments with natural isomorphisms. They are more than a
bijection on maps from the point: over sets with an involution the two differ.
-/

section Tests

universe w u u₁

open CategoryTheory MonoidalCategory

namespace CategoryTheory.TensoredSanity

open scoped MonoidalClosed

section General

variable {V : Type u} [Category.{w} V] [MonoidalCategory V] [MonoidalClosed V]
  {M : Type u₁} [EnrichedCategory V M]

/-- A closed monoidal category is tensored over itself. -/
theorem tensored_closed : EnrichedCategory.Tensored V V :=
  EquivariantTopologicalSanity.tensored_self V

/-- A symmetric monoidal closed category is cotensored over itself. -/
theorem cotensored_closed [SymmetricCategory V] : EnrichedCategory.Cotensored V V :=
  EquivariantTopologicalSanity.cotensored_self V

/-- Every object is the tensor of itself with the unit. -/
theorem nonempty_tensor_unit (m : M) :
    ∃ T : EnrichedTensor V (𝟙_ V) m, T.obj = m ∧ HEq T.unit (eId V m) := by
  refine ⟨⟨m, eId V m, fun n => ?_⟩, rfl, HEq.rfl⟩
  have e : eId V m ▷ (m ⟶[V] n) ≫ eComp V m m n = (λ_ _).hom := by
    rw [← Iso.inv_comp_eq_id]; exact e_id_comp V m n
  have h : tensorComparison V (eId V m) n = (MonoidalClosed.unitNatIso.app (m ⟶[V] n)).hom := by
    rw [tensorComparison, e, MonoidalClosed.curry_eq]
    simp [MonoidalClosed.unitNatIso, conjugateEquiv_apply_app]
  rw [h]; infer_instance

/-- The isomorphisms of a tensor are natural in the target. -/
theorem homIso_natural {v : V} {m : M} (T : EnrichedTensor V v m) {n n' : M}
    (g : 𝟙_ V ⟶ (n ⟶[V] n')) :
    (ρ_ _).inv ≫ _ ◁ g ≫ eComp V T.obj n n' ≫ (T.homIso n').hom =
      (T.homIso n).hom ≫ (ihom v).map ((ρ_ _).inv ≫ _ ◁ g ≫ eComp V m n n') := by
  change (ρ_ _).inv ≫ _ ◁ g ≫ eComp V T.obj n n' ≫ tensorComparison V T.unit n' =
    tensorComparison V T.unit n ≫ _
  simp only [tensorComparison]
  rw [← MonoidalClosed.curry_natural_right]
  simp only [← MonoidalClosed.curry_natural_left]
  congr 1
  simp only [Category.assoc]
  rw [whisker_exchange_assoc, whisker_exchange_assoc, whisker_exchange_assoc,
    rightUnitor_inv_naturality_assoc, ← whisker_exchange_assoc (eComp V m T.obj n) g,
    ← e_assoc V m T.obj n n', associator_inv_naturality_right_assoc,
    whiskerLeft_rightUnitor_inv_assoc, Iso.hom_inv_id_assoc]

/-- Maps out of a tensor correspond to maps `v ⟶ M(m, n)`, by composition with the unit. -/
theorem existsUnique_desc {v : V} {m : M} (T : EnrichedTensor V v m) (n : M)
    (φ : v ⟶ (m ⟶[V] n)) :
    ∃! g : 𝟙_ V ⟶ (T.obj ⟶[V] n),
      T.unit ≫ (ρ_ _).inv ≫ _ ◁ g ≫ eComp V m T.obj n = φ := by
  have h : ∀ g : 𝟙_ V ⟶ (T.obj ⟶[V] n),
      T.unit ≫ (ρ_ _).inv ≫ _ ◁ g ≫ eComp V m T.obj n =
        (ρ_ v).inv ≫ MonoidalClosed.uncurry (g ≫ (T.homIso n).hom) := by
    intro g
    change _ = (ρ_ v).inv ≫ MonoidalClosed.uncurry (g ≫ tensorComparison V T.unit n)
    rw [MonoidalClosed.uncurry_natural_left, tensorComparison, MonoidalClosed.uncurry_curry,
      whisker_exchange_assoc, rightUnitor_inv_naturality_assoc]
  refine ⟨MonoidalClosed.curry ((ρ_ v).hom ≫ φ) ≫ (T.homIso n).inv, ?_, fun g hg => ?_⟩
  · dsimp only
    rw [h, Category.assoc, Iso.inv_hom_id, Category.comp_id, MonoidalClosed.uncurry_curry,
      Iso.inv_hom_id_assoc]
  · rw [← hg, h, Iso.hom_inv_id_assoc, MonoidalClosed.curry_uncurry, Category.assoc,
      Iso.hom_inv_id, Category.comp_id]

/-- Tensors are associative: a tensor of `w` with a tensor of `v` and `m` is a tensor of `v ⊗ w`
and `m`. -/
theorem nonempty_tensor_assoc {v w : V} {m : M} (T : EnrichedTensor V v m)
    (S : EnrichedTensor V w T.obj) :
    ∃ R : EnrichedTensor V (v ⊗ w) m, R.obj = S.obj ∧
      HEq R.unit ((T.unit ⊗ₘ S.unit) ≫ eComp V m T.obj S.obj) := by
  refine ⟨⟨S.obj, (T.unit ⊗ₘ S.unit) ≫ eComp V m T.obj S.obj, fun n => ?_⟩, rfl, HEq.rfl⟩
  refine isIso_of_yoneda_map_bijective _ fun Z => ?_
  have hS := (isIso_iff_yoneda_map_bijective _).1 (S.isIso_comparison n) Z
  have hT := (isIso_iff_yoneda_map_bijective _).1 (T.isIso_comparison n) (w ⊗ Z)
  let e : (Z ⟶ (ihom w).obj (T.obj ⟶[V] n)) ≃ (w ⊗ Z ⟶ (T.obj ⟶[V] n)) :=
    ⟨MonoidalClosed.uncurry, MonoidalClosed.curry, MonoidalClosed.curry_uncurry,
      MonoidalClosed.uncurry_curry⟩
  let f : (w ⊗ Z ⟶ (ihom v).obj (m ⟶[V] n)) ≃ (Z ⟶ (ihom (v ⊗ w)).obj (m ⟶[V] n)) :=
    ⟨fun y => MonoidalClosed.curry ((α_ v w Z).hom ≫ MonoidalClosed.uncurry y),
      fun x => MonoidalClosed.curry ((α_ v w Z).inv ≫ MonoidalClosed.uncurry x),
      fun y => by simp [MonoidalClosed.curry_uncurry],
      fun x => by simp [MonoidalClosed.curry_uncurry]⟩
  have h : (fun x : Z ⟶ (S.obj ⟶[V] n) =>
      x ≫ tensorComparison V ((T.unit ⊗ₘ S.unit) ≫ eComp V m T.obj S.obj) n) =
      f ∘ (fun y => y ≫ tensorComparison V T.unit n) ∘ e ∘
        fun x => x ≫ tensorComparison V S.unit n := by
    funext x
    refine MonoidalClosed.uncurry_injective ?_
    simp only [Function.comp_apply, e, f, Equiv.coe_fn_mk, MonoidalClosed.uncurry_curry,
      MonoidalClosed.uncurry_natural_left, tensorComparison]
    simp only [whiskerLeft_comp, Category.assoc]
    rw [whisker_exchange_assoc T.unit (eComp V T.obj S.obj n), ← e_assoc]
    rw [tensorHom_def']
    simp only [comp_whiskerRight, Category.assoc, tensor_whiskerLeft, whisker_assoc,
      whiskerRight_tensor, Iso.inv_hom_id_assoc, Iso.hom_inv_id_assoc]
  rw [h]
  exact f.bijective.comp (hT.comp (e.bijective.comp hS))

/-- A map `f : v ⟶ v'` induces exactly one map of tensors compatible with the units. -/
theorem existsUnique_map {v v' : V} {m : M} (T : EnrichedTensor V v m)
    (T' : EnrichedTensor V v' m) (f : v ⟶ v') :
    ∃! g : 𝟙_ V ⟶ (T.obj ⟶[V] T'.obj),
      T.unit ≫ (ρ_ _).inv ≫ _ ◁ g ≫ eComp V m T.obj T'.obj = f ≫ T'.unit :=
  existsUnique_desc T T'.obj (f ≫ T'.unit)

/-- The isomorphisms of tensors are natural in `v`, along the induced map of tensors. -/
theorem homIso_natural_tensor {v v' : V} {m n : M} (T : EnrichedTensor V v m)
    (T' : EnrichedTensor V v' m) (f : v ⟶ v') (g : 𝟙_ V ⟶ (T.obj ⟶[V] T'.obj))
    (hg : T.unit ≫ (ρ_ _).inv ≫ _ ◁ g ≫ eComp V m T.obj T'.obj = f ≫ T'.unit) :
    (λ_ _).inv ≫ g ▷ _ ≫ eComp V T.obj T'.obj n ≫ (T.homIso n).hom =
      (T'.homIso n).hom ≫ (MonoidalClosed.pre f).app (m ⟶[V] n) := by
  change (λ_ _).inv ≫ g ▷ _ ≫ eComp V T.obj T'.obj n ≫ tensorComparison V T.unit n =
    tensorComparison V T'.unit n ≫ _
  refine MonoidalClosed.uncurry_injective ?_
  simp only [tensorComparison, MonoidalClosed.uncurry_natural_left, MonoidalClosed.uncurry_curry,
    MonoidalClosed.uncurry_pre]
  rw [whisker_exchange_assoc f, ← MonoidalClosed.uncurry_eq, MonoidalClosed.uncurry_curry,
    ← comp_whiskerRight_assoc, ← hg]
  simp only [comp_whiskerRight, Category.assoc]
  rw [whisker_exchange_assoc, whisker_exchange_assoc, whisker_exchange_assoc, ← e_assoc]
  monoidal

/-- A map `h : m' ⟶ m` induces exactly one map of tensors compatible with the units. -/
theorem existsUnique_map_right {v : V} {m m' : M} (T : EnrichedTensor V v m)
    (T' : EnrichedTensor V v m') (h : 𝟙_ V ⟶ (m' ⟶[V] m)) :
    ∃! g : 𝟙_ V ⟶ (T'.obj ⟶[V] T.obj),
      T'.unit ≫ (ρ_ _).inv ≫ _ ◁ g ≫ eComp V m' T'.obj T.obj =
        T.unit ≫ (λ_ _).inv ≫ h ▷ _ ≫ eComp V m' m T.obj :=
  existsUnique_desc T' T.obj (T.unit ≫ (λ_ _).inv ≫ h ▷ _ ≫ eComp V m' m T.obj)

/-- The isomorphisms of tensors are natural in `m`, along the induced map of tensors. -/
theorem homIso_natural_right {v : V} {m m' n : M} (T : EnrichedTensor V v m)
    (T' : EnrichedTensor V v m') (h : 𝟙_ V ⟶ (m' ⟶[V] m)) (g : 𝟙_ V ⟶ (T'.obj ⟶[V] T.obj))
    (hg : T'.unit ≫ (ρ_ _).inv ≫ _ ◁ g ≫ eComp V m' T'.obj T.obj =
      T.unit ≫ (λ_ _).inv ≫ h ▷ _ ≫ eComp V m' m T.obj) :
    (λ_ _).inv ≫ g ▷ _ ≫ eComp V T'.obj T.obj n ≫ (T'.homIso n).hom =
      (T.homIso n).hom ≫ (ihom v).map ((λ_ _).inv ≫ h ▷ _ ≫ eComp V m' m n) := by
  change (λ_ _).inv ≫ g ▷ _ ≫ eComp V T'.obj T.obj n ≫ tensorComparison V T'.unit n =
    tensorComparison V T.unit n ≫ _
  refine MonoidalClosed.uncurry_injective ?_
  simp only [tensorComparison]
  rw [← MonoidalClosed.curry_natural_right]
  simp only [MonoidalClosed.uncurry_natural_left, MonoidalClosed.uncurry_curry]
  rw [whisker_exchange_assoc, whisker_exchange_assoc, whisker_exchange_assoc]
  rw [← e_assoc V m' T'.obj T.obj n, Category.assoc, leftUnitor_inv_naturality_assoc,
    whisker_exchange_assoc, ← e_assoc V m' m T.obj n]
  have hg' := congrArg (fun k => k ▷ (T.obj ⟶[V] n) ≫ eComp V m' T.obj n) hg
  simp only [comp_whiskerRight, Category.assoc] at hg'
  simp only [associator_inv_naturality_middle_assoc, associator_inv_naturality_left_assoc,
    leftUnitor_inv_whiskerRight, Category.assoc] at hg' ⊢
  rw [← hg', triangle_assoc_comp_left_inv_assoc]

end General

/-- Over sets, the tensor of `A` and `m` is the product `m × A`. -/
theorem type_obj_equiv {A m : Type} (T : EnrichedTensor (Type) A m) :
    Nonempty (T.obj ≃ m × A) := by
  let f : m × A → T.obj := fun p => (show A ⟶ (m ⟶ T.obj) from T.unit) p.2 p.1
  have hb := fun n : Type => (isIso_iff_bijective _).1 (T.isIso_comparison n)
  have hi : Function.Injective f := by
    obtain ⟨g, hg⟩ := (hb (m × A)).2 (↾fun a => ↾fun x => (x, a) : A ⟶ (m ⟶ (m × A : Type)))
    intro p q h
    have e : ∀ r : m × A, (show T.obj ⟶ (m × A : Type) from g) (f r) = r := fun r =>
      congrArg (fun k : A ⟶ (m ⟶ (m × A : Type)) => k r.2 r.1) hg
    rw [← e p, ← e q, h]
  have hs : Function.Surjective f := by
    intro y
    by_contra hy
    have := congrArg (fun k : T.obj ⟶ Prop => k y) ((hb Prop).1
      (a₁ := (↾fun z => ∃ p, f p = z : T.obj ⟶ Prop)) (a₂ := (↾fun _ => True : T.obj ⟶ Prop))
      (ConcreteCategory.hom_ext (C := Type) _ _ fun a => ConcreteCategory.hom_ext (C := Type) _ _
        fun x => propext ⟨fun _ => trivial, fun _ => ⟨(x, a), rfl⟩⟩))
    exact hy (of_eq_true this)
  exact ⟨(Equiv.ofBijective f ⟨hi, hs⟩).symm⟩

/-- Over sets, the cotensor of `A` and `n` is the set of maps from `A` to `n`. -/
theorem type_cotensor_obj_equiv {A n : Type} (P : EnrichedCotensor (Type) A n) :
    Nonempty (P.obj ≃ (A → n)) := by
  have hb := (isIso_iff_bijective _).1 (P.isIso_comparison PUnit)
  let e : (PUnit ⟶ P.obj) ≃ (A ⟶ (PUnit ⟶ n)) := Equiv.ofBijective _ hb
  exact ⟨{ toFun := fun p a => (e (↾fun _ => p) : A ⟶ (PUnit ⟶ n)) a PUnit.unit
           invFun := fun φ => e.symm (↾fun a => ↾fun _ => φ a) PUnit.unit
           left_inv := fun p => by
             have h : e.symm (↾fun a => ↾fun _ =>
                 (e (↾fun _ => p) : A ⟶ (PUnit ⟶ n)) a PUnit.unit) = ↾fun _ => p := by
               rw [Equiv.symm_apply_eq]; rfl
             exact congrArg (fun k : PUnit ⟶ P.obj => k PUnit.unit) h
           right_inv := fun φ => by
             funext a
             have h : e.symm (↾fun a => ↾fun _ => φ a) = ↾fun _ =>
                 e.symm (↾fun a => ↾fun _ => φ a) PUnit.unit := rfl
             simp only [← h, Equiv.apply_symm_apply]; rfl }⟩

/-- A one-object type carrying `ℕ` as its endomorphisms. -/
structure NatLoop : Type where
  mk ::

instance : EnrichedCategory (Type) NatLoop where
  Hom _ _ := ℕ
  id _ := ↾fun _ => (0 : ℕ)
  comp _ _ _ := ↾fun p => (p.1 + p.2 : ℕ)
  id_comp _ _ := by ext x; exact Nat.zero_add x
  comp_id _ _ := by ext x; exact Nat.add_zero x
  assoc _ _ _ _ := by ext ⟨x, y, z⟩; exact Nat.add_assoc x y z

/-- The monoid `ℕ` has no tensor with the empty set. -/
theorem not_tensored_natLoop : ¬ EnrichedCategory.Tensored (Type) NatLoop := fun h => by
  obtain ⟨T⟩ := h.nonempty_tensor PEmpty NatLoop.mk
  have hb := (isIso_iff_bijective _).1 (T.isIso_comparison NatLoop.mk)
  exact absurd (hb.1 (ConcreteCategory.hom_ext (C := Type) (X := PEmpty) (Y := ℕ)
    (tensorComparison (Type) T.unit NatLoop.mk (0 : ℕ))
    (tensorComparison (Type) T.unit NatLoop.mk (1 : ℕ)) fun a => a.elim)) Nat.zero_ne_one

/-- The monoid `ℕ` has no cotensor with the empty set. -/
theorem not_cotensored_natLoop : ¬ EnrichedCategory.Cotensored (Type) NatLoop := fun h => by
  obtain ⟨T⟩ := h.nonempty_cotensor PEmpty NatLoop.mk
  have hb := (isIso_iff_bijective _).1 (T.isIso_comparison NatLoop.mk)
  exact absurd (hb.1 (ConcreteCategory.hom_ext (C := Type) (X := PEmpty) (Y := ℕ)
    (cotensorComparison (Type) T.counit NatLoop.mk (0 : ℕ))
    (cotensorComparison (Type) T.counit NatLoop.mk (1 : ℕ)) fun a => a.elim)) Nat.zero_ne_one

section Involution

attribute [local instance] Functor.monoidalClosed

open FlipLoop

/-- Over sets with an involution, `FlipLoop` has no tensor with the empty set. Its hom-object and
the internal hom out of the empty set each have one map from the point, but they are not
isomorphic, and a tensor asks for an isomorphism. -/
theorem isEmpty_tensor_flipLoop : IsEmpty (EnrichedTensor Flip emptyObj (Obj.mk)) := by
  refine ⟨fun T => ?_⟩
  obtain ⟨f, g, hfg⟩ := exists_ne_endObj
  have := T.isIso_comparison Obj.mk
  refine hfg ((cancel_mono (tensorComparison Flip T.unit Obj.mk)).1 ?_)
  let : Closed emptyObj := MonoidalClosed.closed emptyObj
  refine MonoidalClosed.uncurry_injective ?_
  refine hom_ext_of_isEmpty (X := emptyObj ⊗ endObj) (fun a => ?_) _ _
  exact ⟨fun x => PEmpty.elim (x : PEmpty × ZMod 3).1⟩

end Involution

end CategoryTheory.TensoredSanity

end Tests
