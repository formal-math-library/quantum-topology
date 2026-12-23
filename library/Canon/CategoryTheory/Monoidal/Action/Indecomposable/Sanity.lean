import Canon.CategoryTheory.Monoidal.Action.Indecomposable
import Canon.Lemmas.TensorCat.IndecomposableModule
import Canon.TensorCat.ModuleEnd
import Canon.Lemmas.TensorCat.StrongFrobenius.Connected
import Canon.Lemmas.TensorCat.StrongFrobenius.Regular
import Mathlib.RepresentationTheory.FDRep
import Mathlib.CategoryTheory.Monoidal.Discrete
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.Group.TypeTags.Finite
import Mathlib.Algebra.Group.Nat.Defs
import Mathlib.Algebra.Group.TypeTags.Basic
import Mathlib.CategoryTheory.Category.Preorder
import Mathlib.Data.Bool.Basic
import Mathlib.Order.Iterate

/-!
# Tests for indecomposable module categories

* Examples: `Vec_ℚ` over itself; a fusion category over itself; the cyclic group of order four
  over itself, which only the action keeps from decomposing.
  The square `Bool × Bool` with the exchange of its coordinates, which lax linearity would
  decompose.
* Non-examples: the zero module category and a direct sum of two nonzero module categories.
* Properties: for a nonzero module category the condition is that no direct sum of two nonzero ones
  is equivalent to it; in the linear setting it is the absence of a decomposition into two
  stable classes of objects; for semisimple module categories over multitensor categories it is
  the connectedness of the simple objects under the action.
* Zero module categories: the unit of the dual category is a zero object, so the theorems on
  indecomposable module categories do not hold for them.
-/

namespace CategoryTheory

universe w v₁ u₁ v₂ u₂

open MonoidalCategory MonoidalCategory.MonoidalLeftAction Limits

section Discrete

/-- In the direct sum `C ⊕ C` for `C = Discrete (Multiplicative ℕ)`, `C` acts on the second summand
too: `(1 ⊙ (0, 0)).2 = 1`. -/
theorem prodLeftAction_actionObj_snd :
    ((⟨Multiplicative.ofAdd 1⟩ : Discrete (Multiplicative ℕ)) ⊙ₗ
      ((⟨Multiplicative.ofAdd 0⟩, ⟨Multiplicative.ofAdd 0⟩) :
        Discrete (Multiplicative ℕ) × Discrete (Multiplicative ℕ))).2.as =
      Multiplicative.ofAdd 1 := rfl

/-- The zero module category (`Discrete PUnit` acting on itself, whose object is a zero object) is
not indecomposable. -/
theorem not_isIndecomposableModuleCategory_zero :
    ¬ IsIndecomposableModuleCategory (Discrete PUnit.{1}) (Discrete PUnit.{1}) := fun h =>
  h.1 fun _ => ⟨fun _ => ⟨⟨⟨eqToHom (Subsingleton.elim _ _)⟩, fun _ => Subsingleton.elim _ _⟩⟩,
    fun _ => ⟨⟨⟨eqToHom (Subsingleton.elim _ _)⟩, fun _ => Subsingleton.elim _ _⟩⟩⟩

end Discrete

section General

variable {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C]

/-- The two projections of a direct sum `M₁ ⊕ M₂` are `C`-module functors, with identity
lineators: `c ⊙ m` has components `c ⊙ m₁` and `c ⊙ m₂`, and the associativity and unit
constraints of `M₁ ⊕ M₂` project to those of `M₁` and `M₂`. -/
theorem nonempty_leftLinear_prod_fst_snd (M₁ : Type u₂) [Category.{v₂} M₁]
    [MonoidalLeftAction C M₁] (M₂ : Type u₂) [Category.{v₂} M₂] [MonoidalLeftAction C M₂] :
    Nonempty ((Prod.fst M₁ M₂).LeftLinear C) ∧ Nonempty ((Prod.snd M₁ M₂).LeftLinear C) :=
  ⟨⟨{ μₗ := fun _ _ => 𝟙 _
      δₗ := fun _ _ => 𝟙 _
      μₗ_naturality_left := fun _ _ => by simp only [Category.comp_id, Category.id_comp]; rfl
      μₗ_naturality_right := fun _ _ _ _ => by
        simp only [Category.comp_id, Category.id_comp]; rfl
      μₗ_associativity := fun _ _ _ => by
        simp only [Category.comp_id, Category.id_comp, MonoidalLeftAction.actionHomRight_id]; rfl
      μₗ_unitality := fun _ => by simp only [Category.id_comp]; rfl
      δₗ_naturality_left := fun _ _ => by simp only [Category.comp_id, Category.id_comp]; rfl
      δₗ_naturality_right := fun _ _ _ _ => by
        simp only [Category.comp_id, Category.id_comp]; rfl
      δₗ_associativity := fun _ _ _ => by
        simp only [Category.comp_id, Category.id_comp, MonoidalLeftAction.actionHomRight_id]; rfl
      δₗ_unitality_inv := fun _ => by simp only [Category.comp_id]; rfl
      μₗ_comp_δₗ := fun _ _ => Category.comp_id _
      δₗ_comp_μₗ := fun _ _ => Category.comp_id _ }⟩,
    ⟨{ μₗ := fun _ _ => 𝟙 _
       δₗ := fun _ _ => 𝟙 _
       μₗ_naturality_left := fun _ _ => by simp only [Category.comp_id, Category.id_comp]; rfl
       μₗ_naturality_right := fun _ _ _ _ => by
         simp only [Category.comp_id, Category.id_comp]; rfl
       μₗ_associativity := fun _ _ _ => by
         simp only [Category.comp_id, Category.id_comp, MonoidalLeftAction.actionHomRight_id]; rfl
       μₗ_unitality := fun _ => by simp only [Category.id_comp]; rfl
       δₗ_naturality_left := fun _ _ => by simp only [Category.comp_id, Category.id_comp]; rfl
       δₗ_naturality_right := fun _ _ _ _ => by
         simp only [Category.comp_id, Category.id_comp]; rfl
       δₗ_associativity := fun _ _ _ => by
         simp only [Category.comp_id, Category.id_comp, MonoidalLeftAction.actionHomRight_id]; rfl
       δₗ_unitality_inv := fun _ => by simp only [Category.comp_id]; rfl
       μₗ_comp_δₗ := fun _ _ => Category.comp_id _
       δₗ_comp_μₗ := fun _ _ => Category.comp_id _ }⟩⟩

/-- A direct sum `M₁ ⊕ M₂` of two nonzero module categories is not indecomposable. -/
theorem not_isIndecomposableModuleCategory_prod (M₁ M₂ : Type u₂) [Category.{v₂} M₁]
    [Category.{v₂} M₂] [MonoidalLeftAction C M₁] [MonoidalLeftAction C M₂]
    (h₁ : ∃ m : M₁, ¬ IsZero m) (h₂ : ∃ m : M₂, ¬ IsZero m) :
    ¬ IsIndecomposableModuleCategory C (M₁ × M₂) := fun h => by
  obtain ⟨m₁, hm₁⟩ := h₁
  obtain ⟨m₂, hm₂⟩ := h₂
  let : (𝟭 (M₁ × M₂)).LeftLinear C := TensorCat.ModuleEnd.idLeftLinear
  rcases h.2 M₁ M₂ (𝟭 _) with h' | h'
  · exact hm₁ (h' m₁)
  · exact hm₂ (h' m₂)

/-- For a module category `M` that is not zero, indecomposability is the condition of the
literature: no direct sum of two nonzero module categories is equivalent to `M`. -/
theorem isIndecomposableModuleCategory_iff_of_exists_not_isZero {M : Type u₂} [Category.{v₂} M]
    [MonoidalLeftAction C M] (hM : ∃ m : M, ¬ IsZero m) :
    IsIndecomposableModuleCategory C M ↔
      ¬ ∃ (M₁ M₂ : Type u₂) (_ : Category.{v₂} M₁) (_ : Category.{v₂} M₂)
        (_ : MonoidalLeftAction C M₁) (_ : MonoidalLeftAction C M₂) (F : M ⥤ M₁ × M₂)
        (_ : F.LeftLinear C), F.IsEquivalence ∧ (∃ m : M₁, ¬ IsZero m) ∧
          ∃ m : M₂, ¬ IsZero m := by
  constructor
  · rintro h ⟨M₁, M₂, _, _, _, _, F, _, _, ⟨m₁, h₁⟩, m₂, h₂⟩
    exact (h.2 M₁ M₂ F).elim (fun h' => h₁ (h' m₁)) fun h' => h₂ (h' m₂)
  · refine fun h => ⟨fun h0 => hM.elim fun m hm => hm (h0 m), fun M₁ M₂ _ _ _ _ F _ _ => ?_⟩
    by_contra hne
    push Not at hne
    exact h ⟨M₁, M₂, _, _, _, _, F, ‹_›, ‹_›, hne⟩

/-- The theorems on indecomposable module categories need the clause that the category is not
zero. The dual category `C*_M` of a fusion category `C` with respect to an indecomposable
semisimple module category `M` is a fusion category, with simple unit; when all objects of `M`
are zero objects, so is the unit of `C*_M`. -/
theorem isZero_tensorUnit_moduleEnd_of_forall_isZero (k : Type w) [Semiring k] {M : Type u₂}
    [Category.{v₂} M] [Preadditive M] [Linear k M] [MonoidalLeftAction C M]
    (hM : ∀ m : M, IsZero m) : IsZero (𝟙_ (TensorCat.ModuleEnd k C M)) :=
  have h : ∀ (F G : TensorCat.ModuleEnd k C M), Nonempty (Unique (F ⟶ G)) := fun _ _ =>
    ⟨⟨⟨⟨{ app := fun _ => (hM _).to_ _, naturality := fun _ _ _ => (hM _).eq_of_src _ _ },
      fun _ _ => (hM _).eq_of_src _ _⟩⟩,
      fun _ => TensorCat.ModuleEnd.hom_ext fun _ => (hM _).eq_of_src _ _⟩⟩
  ⟨fun G => h _ G, fun F => h F _⟩

end General

section Indecomposable

namespace IndecomposableSanity

/-- A retract of a zero object is a zero object. -/
theorem isZero_of_retract {D : Type u₁} [Category.{v₁} D] {X Z : D} (hZ : IsZero Z)
    (i : X ⟶ Z) (r : Z ⟶ X) (h : i ≫ r = 𝟙 X) : IsZero X :=
  ⟨fun Y => ⟨⟨⟨i ≫ hZ.to_ Y⟩, fun f => by
      change f = i ≫ hZ.to_ Y
      rw [← Category.id_comp f, ← h, Category.assoc, hZ.eq_of_src (r ≫ f) (hZ.to_ Y)]⟩⟩,
    fun Y => ⟨⟨⟨hZ.from_ Y ≫ r⟩, fun f => by
      change f = hZ.from_ Y ≫ r
      rw [← Category.comp_id f, ← h, ← Category.assoc, hZ.eq_of_tgt (f ≫ i) (hZ.from_ Y)]⟩⟩⟩

/-- An equivalence sends zero objects to zero objects. -/
theorem isZero_obj_of_isEquivalence {D : Type u₁} [Category.{v₁} D] {E : Type u₂}
    [Category.{v₂} E] (F : D ⥤ E) [F.IsEquivalence] {X : D} (hX : IsZero X) :
    IsZero (F.obj X) :=
  ⟨fun Y => ⟨@Equiv.unique _ _ (hX.unique_to _).some
      (F.asEquivalence.toAdjunction.homEquiv X Y)⟩,
    fun Y => ⟨@Equiv.unique _ _ (hX.unique_from _).some
      (F.asEquivalence.symm.toAdjunction.homEquiv Y X).symm⟩⟩

/-- The components of a zero object of a product category are zero objects. -/
theorem isZero_fst_snd {D : Type u₁} [Category.{v₁} D] {E : Type u₂} [Category.{v₂} E]
    {X : D × E} (hX : IsZero X) : IsZero X.1 ∧ IsZero X.2 :=
  ⟨⟨fun Y => ⟨⟨⟨(hX.to_ (Y, X.2)).1⟩, fun f => by
        change f = (hX.to_ (Y, X.2)).1
        exact congrArg _root_.Prod.fst (hX.eq_of_src ((f, 𝟙 X.2) : X ⟶ (Y, X.2)) (hX.to_ _))⟩⟩,
      fun Y => ⟨⟨⟨(hX.from_ (Y, X.2)).1⟩, fun f => by
        change f = (hX.from_ (Y, X.2)).1
        exact congrArg _root_.Prod.fst
          (hX.eq_of_tgt ((f, 𝟙 X.2) : (Y, X.2) ⟶ X) (hX.from_ _))⟩⟩⟩,
    ⟨fun Y => ⟨⟨⟨(hX.to_ (X.1, Y)).2⟩, fun f => by
        change f = (hX.to_ (X.1, Y)).2
        exact congrArg _root_.Prod.snd (hX.eq_of_src ((𝟙 X.1, f) : X ⟶ (X.1, Y)) (hX.to_ _))⟩⟩,
      fun Y => ⟨⟨⟨(hX.from_ (X.1, Y)).2⟩, fun f => by
        change f = (hX.from_ (X.1, Y)).2
        exact congrArg _root_.Prod.snd
          (hX.eq_of_tgt ((𝟙 X.1, f) : (X.1, Y) ⟶ X) (hX.from_ _))⟩⟩⟩⟩

/-- `ℚ` as an object of `Vec_ℚ`. -/
abbrev vecQ : FGModuleCat.{0} ℚ := FGModuleCat.of ℚ ℚ

/-- The zero space as an object of `Vec_ℚ`. -/
abbrev vecZero : FGModuleCat.{0} ℚ := FGModuleCat.of ℚ PUnit

/-- An object of `Vec_ℚ` whose carrier is a subsingleton is a zero object. -/
theorem isZero_vec_of_subsingleton (V : FGModuleCat.{0} ℚ) [Subsingleton V] : IsZero V := by
  refine ⟨fun Y => ⟨⟨⟨0⟩, fun f => FGModuleCat.hom_ext (LinearMap.ext fun v => ?_)⟩⟩,
    fun Y => ⟨⟨⟨0⟩, fun f => FGModuleCat.hom_ext (LinearMap.ext fun v => ?_)⟩⟩⟩
  · rw [Subsingleton.elim v 0]; simp only [map_zero]
  · exact Subsingleton.elim (α := V) _ _

/-- The zero space is a zero object of `Vec_ℚ`. -/
theorem isZero_vecZero : IsZero vecZero :=
  have : Subsingleton vecZero := inferInstanceAs (Subsingleton PUnit)
  isZero_vec_of_subsingleton vecZero

/-- An object of `Vec_ℚ` receiving at most one morphism from `ℚ` is a zero object. -/
theorem isZero_of_subsingleton_hom_vecQ (V : FGModuleCat.{0} ℚ) (h : Subsingleton (vecQ ⟶ V)) :
    IsZero V := by
  have : Subsingleton V := ⟨fun v w => by
    have hv := congrArg (fun f : vecQ ⟶ V => f.hom.hom 1)
      (h.elim (FGModuleCat.ofHom (LinearMap.toSpanSingleton ℚ V v))
        (FGModuleCat.ofHom (LinearMap.toSpanSingleton ℚ V w)))
    change LinearMap.toSpanSingleton ℚ V v 1 = LinearMap.toSpanSingleton ℚ V w 1 at hv
    simpa only [LinearMap.toSpanSingleton_apply, one_smul] using hv⟩
  exact isZero_vec_of_subsingleton V

/-- An idempotent endomorphism of `ℚ` in `Vec_ℚ` factors through `0` or is `1` (`ℚ` has
only the idempotents `0` and `1`). -/
theorem idem_vecQ (p : vecQ ⟶ vecQ) (hp : p ≫ p = p) :
    p = isZero_vecZero.from_ vecQ ≫ isZero_vecZero.to_ vecQ ∨ p = 𝟙 _ := by
  have key : ∀ x : ℚ, p.hom.hom x = x * p.hom.hom 1 := fun x => by
    conv_lhs => rw [← mul_one x]
    exact (p.hom.hom.map_smul x 1)
  have hc : p.hom.hom 1 * p.hom.hom 1 = p.hom.hom 1 := by
    have := congrArg (fun f : vecQ ⟶ vecQ => f.hom.hom 1) hp
    change p.hom.hom (p.hom.hom 1) = p.hom.hom 1 at this
    rwa [key (p.hom.hom 1)] at this
  rcases mul_eq_zero.1 (show p.hom.hom 1 * (p.hom.hom 1 - 1) = 0 by linear_combination hc)
    with h0 | h1
  · left
    refine FGModuleCat.hom_ext (LinearMap.ext fun x => ?_)
    change p.hom.hom x = (isZero_vecZero.to_ vecQ).hom.hom ((isZero_vecZero.from_ vecQ).hom.hom x)
    rw [key, h0, mul_zero,
      Subsingleton.elim (α := PUnit) ((isZero_vecZero.from_ vecQ).hom.hom x) 0, map_zero]
  · right
    refine FGModuleCat.hom_ext (LinearMap.ext fun x => ?_)
    rw [key, sub_eq_zero.1 h1, mul_one]
    rfl

end IndecomposableSanity

open IndecomposableSanity in
/-- `Vec_ℚ` (finite-dimensional `ℚ`-vector spaces) acting on itself is an indecomposable module
category (EGNO's example: a module category with one simple object). If `F : Vec_ℚ ≌ M₁ ⊕ M₂`,
the idempotent `(1, 0)` of `End (F ℚ)` comes from an idempotent of `End ℚ = ℚ`, so one component
of `F ℚ` is zero; every object of that summand then receives a unique morphism from `F ℚ`, so it
is the image of a space with a unique morphism from `ℚ`, the zero space. -/
theorem isIndecomposableModuleCategory_vec :
    IsIndecomposableModuleCategory (FGModuleCat.{0} ℚ) (FGModuleCat.{0} ℚ) := by
  refine ⟨fun h => one_ne_zero (α := ℚ) ?_, ?_⟩
  · have := congrArg (fun f : vecQ ⟶ vecQ => f.hom.hom 1) ((h vecQ).eq_of_src (𝟙 _) 0)
    simp at this
  intro M₁ M₂ _ _ _ _ F _ _
  obtain ⟨hz₁, hz₂⟩ := isZero_fst_snd (isZero_obj_of_isEquivalence F isZero_vecZero)
  set z := F.obj vecZero
  set a := (F.obj vecQ).1
  set b := (F.obj vecQ).2
  let e : F.obj vecQ ⟶ F.obj vecQ := (𝟙 a, hz₂.from_ b ≫ hz₂.to_ b)
  have he : e ≫ e = e := Prod.hom_ext (Category.comp_id _) (by
    change (hz₂.from_ b ≫ hz₂.to_ b) ≫ hz₂.from_ b ≫ hz₂.to_ b = hz₂.from_ b ≫ hz₂.to_ b
    rw [Category.assoc, ← Category.assoc (hz₂.to_ b),
      hz₂.eq_of_src (hz₂.to_ b ≫ hz₂.from_ b) (𝟙 _), Category.id_comp])
  let p := F.preimage e
  have hp : p ≫ p = p := F.map_injective (by simp only [p, Functor.map_comp,
    Functor.map_preimage, he])
  have hab : IsZero a ∨ IsZero b := by
    rcases idem_vecQ p hp with h0 | h1
    · left
      have : e = F.map (isZero_vecZero.from_ vecQ) ≫ F.map (isZero_vecZero.to_ vecQ) := by
        rw [← F.map_comp, ← h0, Functor.map_preimage]
      exact isZero_of_retract hz₁ (F.map (isZero_vecZero.from_ vecQ)).1
        (F.map (isZero_vecZero.to_ vecQ)).1 (congrArg _root_.Prod.fst this).symm
    · right
      have : e = 𝟙 _ := by rw [← F.map_preimage e]; change F.map p = _; rw [h1, F.map_id]
      exact isZero_of_retract hz₂ (hz₂.from_ b) (hz₂.to_ b) (congrArg _root_.Prod.snd this)
  rcases hab with ha | hb
  · left
    intro m
    have hV : IsZero (F.objPreimage (m, z.2)) :=
      isZero_of_subsingleton_hom_vecQ _ ⟨fun f g => F.map_injective
        ((cancel_mono (F.objObjPreimageIso (m, z.2)).hom).1
          (Prod.hom_ext (ha.eq_of_src _ _) (hz₂.eq_of_tgt _ _)))⟩
    exact (isZero_fst_snd ((isZero_obj_of_isEquivalence F hV).of_iso
      (F.objObjPreimageIso (m, z.2)).symm)).1
  · right
    intro m
    have hV : IsZero (F.objPreimage (z.1, m)) :=
      isZero_of_subsingleton_hom_vecQ _ ⟨fun f g => F.map_injective
        ((cancel_mono (F.objObjPreimageIso (z.1, m)).hom).1
          (Prod.hom_ext (hz₁.eq_of_tgt _ _) (hb.eq_of_src _ _)))⟩
    exact (isZero_fst_snd ((isZero_obj_of_isEquivalence F hV).of_iso
      (F.objObjPreimageIso (z.1, m)).symm)).2

end Indecomposable

section Linear

open TensorCat

variable (k : Type w) [Field k] {C : Type u₁} [Category.{v₁} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] {M : Type u₂} [Category.{v₂} M] [Preadditive M] [Linear k M]
  [MonoidalLeftAction C M]

include k in
/-- For a linear module category with a zero object and binary biproducts, indecomposability
is the absence of two nonzero stable classes of objects whose sum is the category. -/
theorem isIndecomposableModuleCategory_iff_action [ActionLinear k C M] [HasZeroObject M]
    [HasBinaryBiproducts M] :
    IsIndecomposableModuleCategory C M ↔ IsIndecomposableAction C M :=
  isIndecomposableModuleCategory_iff_isIndecomposableAction k

include k in
/-- In the setting of a multitensor category and a module category over it, semisimple or not,
indecomposability says: not zero, and in any splitting of every object as a biproduct over two
stable classes with no morphisms between them, one class consists of zero objects. -/
theorem isIndecomposableModuleCategory_iff_splitting [IsMultitensor k C]
    [IsModuleCategory k C M] :
    IsIndecomposableModuleCategory C M ↔ (∃ m : M, ¬ IsZero m) ∧
      ∀ P Q : ObjectProperty M,
        (∀ (X : C) (m : M), P m → P (X ⊙ₗ m)) → (∀ (X : C) (m : M), Q m → Q (X ⊙ₗ m)) →
        (∀ m : M, ∃ (p q : M) (b : BinaryBicone p q),
          P p ∧ Q q ∧ Nonempty b.IsBilimit ∧ Nonempty (m ≅ b.pt)) →
        (∀ p q : M, P p → Q q → ∀ f : p ⟶ q, f = 0) →
        (∀ p q : M, P p → Q q → ∀ f : q ⟶ p, f = 0) →
          (∀ m : M, P m → IsZero m) ∨ (∀ m : M, Q m → IsZero m) := by
  obtain ⟨a, ha⟩ := IsLocallyFinite.abelian (k := k) (C := M)
  have := IsLocallyFinite.hasFiniteBiproducts k M
  have := hasBinaryBiproducts_of_finite_biproducts M
  have : HasZeroObject M := hasZeroObject_of_hasFiniteBiproducts M
  exact isIndecomposableModuleCategory_iff_isIndecomposableAction k

include k in
/-- A semisimple module category over a multitensor category is indecomposable exactly when it
is not zero and any two of its simple objects are connected by the action. -/
theorem isIndecomposableModuleCategory_iff_connected [IsMultitensor k C]
    [IsModuleCategory k C M] [IsSemisimple M] :
    IsIndecomposableModuleCategory C M ↔ (∃ m : M, ¬ IsZero m) ∧
      ∀ m n : M, Simple m → Simple n → ∃ (X : C) (f : n ⟶ X ⊙ₗ m), f ≠ 0 := by
  have := IsLocallyFinite.hasFiniteBiproducts k M
  have := hasBinaryBiproducts_of_finite_biproducts M
  rw [isIndecomposableModuleCategory_iff_isIndecomposableAction k,
    isIndecomposableAction_iff_exists_hom_ne_zero k]

include k in
/-- A fusion category is an indecomposable module category over itself. -/
theorem isIndecomposableModuleCategory_regular [IsFusion k C] :
    IsIndecomposableModuleCategory C C := by
  have := IsLocallyFinite.hasFiniteBiproducts k C
  have := hasBinaryBiproducts_of_finite_biproducts C
  have : MonoidalPreadditive C := IsMultitensor.monoidalPreadditiveB k
  have : MonoidalLinear k C := IsMultitensor.monoidalLinear
  exact (isIndecomposableModuleCategory_iff_isIndecomposableAction k).2
    (TensorCat.isIndecomposableAction_regular k C)

end Linear

section Cyclic

namespace IndecomposableSanity

/-- In a category with at most one morphism between two objects, an object isomorphic
to every object is a zero object. -/
theorem isZero_of_forall_iso {D : Type*} [Category D] (thin : ∀ (a b : D) (f g : a ⟶ b), f = g)
    {a : D} (h : ∀ b : D, Nonempty (a ≅ b)) : IsZero a :=
  ⟨fun b => ⟨⟨⟨(h b).some.hom⟩, fun _ => thin _ _ _ _⟩⟩,
    fun b => ⟨⟨⟨(h b).some.inv⟩, fun _ => thin _ _ _ _⟩⟩⟩

/-- The product of two objects with isomorphic components. -/
theorem nonempty_prod_iso {D E : Type*} [Category D] [Category E] {p q : D × E}
    (h₁ : Nonempty (p.1 ≅ q.1)) (h₂ : Nonempty (p.2 ≅ q.2)) : Nonempty (p ≅ q) :=
  ⟨Iso.prod h₁.some h₂.some⟩

/-- Two non-isomorphic objects, listed, are told apart by isomorphism. -/
theorem iso_eq₂ {D : Type*} [Category D] {a b : D} (h : ¬ Nonempty (a ≅ b)) :
    ∀ i j, Nonempty (![a, b] i ≅ ![a, b] j) → i = j := by
  intro i j
  fin_cases i <;> fin_cases j <;> intro e
  exacts [rfl, (h e).elim, (h ⟨e.some.symm⟩).elim, rfl]

/-- Three pairwise non-isomorphic objects, listed, are told apart by isomorphism. -/
theorem iso_eq₃ {D : Type*} [Category D] {a b c : D} (h₁ : ¬ Nonempty (a ≅ b))
    (h₂ : ¬ Nonempty (b ≅ c)) (h₃ : ¬ Nonempty (a ≅ c)) :
    ∀ i j, Nonempty (![a, b, c] i ≅ ![a, b, c] j) → i = j := by
  intro i j
  fin_cases i <;> fin_cases j <;> intro e
  exacts [rfl, (h₁ e).elim, (h₃ e).elim, (h₁ ⟨e.some.symm⟩).elim, rfl, (h₂ e).elim,
    (h₃ ⟨e.some.symm⟩).elim, (h₂ ⟨e.some.symm⟩).elim, rfl]

/-- The generator of the cyclic group of order four, as an object. -/
abbrev cycGen : Discrete (Multiplicative (ZMod 4)) := ⟨Multiplicative.ofAdd 1⟩

/-- When the cyclic group of order four acts on a category without three pairwise
non-isomorphic objects, the square of the generator fixes every object up to isomorphism. -/
theorem nonempty_sq_iso {D : Type*} [Category D]
    [MonoidalLeftAction (Discrete (Multiplicative (ZMod 4))) D]
    (two : ∀ a b c : D, Nonempty (a ≅ b) ∨ Nonempty (b ≅ c) ∨ Nonempty (a ≅ c)) (x : D) :
    Nonempty (cycGen ⊙ₗ (cycGen ⊙ₗ x) ≅ x) := by
  let s : D ⥤ D := (curriedAction (Discrete (Multiplicative (ZMod 4))) D).obj cycGen
  have four : ∀ y : D, Nonempty (s.obj (s.obj (s.obj (s.obj y))) ≅ y) := fun y =>
    ⟨(αₗ cycGen cycGen (cycGen ⊙ₗ (cycGen ⊙ₗ y))).symm ≪≫
      ((curriedAction (Discrete (Multiplicative (ZMod 4))) D).obj (cycGen ⊗ cycGen)).mapIso
        (αₗ cycGen cycGen y).symm ≪≫
      (αₗ (cycGen ⊗ cycGen) (cycGen ⊗ cycGen) y).symm ≪≫
      eqToIso (congrArg (· ⊙ₗ y) (show (cycGen ⊗ cycGen) ⊗ (cycGen ⊗ cycGen) =
        𝟙_ (Discrete (Multiplicative (ZMod 4))) from Discrete.ext (by decide))) ≪≫ λₗ y⟩
  rcases two x (s.obj x) (s.obj (s.obj x)) with h | h | h <;> obtain ⟨e⟩ := h
  · exact ⟨s.mapIso e.symm ≪≫ e.symm⟩
  · obtain ⟨f⟩ := four x
    obtain ⟨f'⟩ := four (s.obj x)
    let e' : x ≅ s.obj x := f.symm ≪≫ s.mapIso (s.mapIso (s.mapIso e)) ≪≫ f'
    exact ⟨s.mapIso e'.symm ≪≫ e'.symm⟩
  · exact ⟨e.symm⟩

end IndecomposableSanity

open IndecomposableSanity in
/-- The cyclic group of order four, as a discrete category acting on itself, is indecomposable,
although as a category alone it is a product of two categories with two objects: no such
decomposition commutes with the action of a generator. -/
theorem isIndecomposableModuleCategory_discrete_zmod_four :
    IsIndecomposableModuleCategory (Discrete (Multiplicative (ZMod 4)))
      (Discrete (Multiplicative (ZMod 4))) := by
  refine ⟨fun h => absurd (Discrete.eq_of_hom ((h ⟨1⟩).to_ cycGen)) (by decide), ?_⟩
  intro M₁ M₂ _ _ _ _ F _ _
  by_contra hne
  push Not at hne
  obtain ⟨⟨a₀, ha₀⟩, b₀, hb₀⟩ := hne
  let idx : M₁ × M₂ → Multiplicative (ZMod 4) := fun p => (F.objPreimage p).as
  have idx_iso : ∀ p q, idx p = idx q → Nonempty (p ≅ q) := fun p q h =>
    ⟨(F.objObjPreimageIso p).symm ≪≫ eqToIso (congrArg F.obj (Discrete.ext h)) ≪≫
      F.objObjPreimageIso q⟩
  have thin : ∀ (p q : M₁ × M₂) (f g : p ⟶ q), f = g := fun p q f g =>
    (cancel_epi (F.objObjPreimageIso p).hom).1 ((cancel_mono (F.objObjPreimageIso q).inv).1 (by
      obtain ⟨u, hu⟩ := F.map_surjective
        (((F.objObjPreimageIso p).hom ≫ f) ≫ (F.objObjPreimageIso q).inv)
      obtain ⟨v, hv⟩ := F.map_surjective
        (((F.objObjPreimageIso p).hom ≫ g) ≫ (F.objObjPreimageIso q).inv)
      rw [← hu, ← hv, Subsingleton.elim u v]))
  have thin₁ : ∀ (a a' : M₁) (f g : a ⟶ a'), f = g := fun a a' f g =>
    congrArg _root_.Prod.fst (thin (a, b₀) (a', b₀) (f, 𝟙 _) (g, 𝟙 _))
  have thin₂ : ∀ (b b' : M₂) (f g : b ⟶ b'), f = g := fun b b' f g =>
    congrArg _root_.Prod.snd (thin (a₀, b) (a₀, b') (𝟙 _, f) (𝟙 _, g))
  obtain ⟨a₁, ha⟩ := not_forall.1 fun h => ha₀ (isZero_of_forall_iso thin₁ h)
  obtain ⟨b₁, hb⟩ := not_forall.1 fun h => hb₀ (isZero_of_forall_iso thin₂ h)
  have count : ∀ {n m : ℕ} (u : Fin n → M₁) (v : Fin m → M₂),
      (∀ i j, Nonempty (u i ≅ u j) → i = j) → (∀ i j, Nonempty (v i ≅ v j) → i = j) →
      n * m ≤ 4 := fun {n m} u v hu hv => by
    have inj : Function.Injective fun p : Fin n × Fin m => idx (u p.1, v p.2) :=
      fun p q h => by
        obtain ⟨e⟩ := idx_iso _ _ h
        exact _root_.Prod.ext (hu _ _ ⟨(Prod.fst M₁ M₂).mapIso e⟩)
          (hv _ _ ⟨(Prod.snd M₁ M₂).mapIso e⟩)
    simpa using Fintype.card_le_of_injective _ inj
  have two₁ : ∀ a b c : M₁, Nonempty (a ≅ b) ∨ Nonempty (b ≅ c) ∨ Nonempty (a ≅ c) := by
    intro a b c
    by_contra h
    simp only [not_or] at h
    exact absurd (count ![a, b, c] ![b₀, b₁] (iso_eq₃ h.1 h.2.1 h.2.2) (iso_eq₂ hb)) (by decide)
  have two₂ : ∀ a b c : M₂, Nonempty (a ≅ b) ∨ Nonempty (b ≅ c) ∨ Nonempty (a ≅ c) := by
    intro a b c
    by_contra h
    simp only [not_or] at h
    exact absurd (count ![a₀, a₁] ![a, b, c] (iso_eq₂ ha) (iso_eq₃ h.1 h.2.1 h.2.2)) (by decide)
  let z : Discrete (Multiplicative (ZMod 4)) := ⟨1⟩
  let e : F.obj (cycGen ⊙ₗ (cycGen ⊙ₗ z)) ≅ cycGen ⊙ₗ (cycGen ⊙ₗ F.obj z) :=
    (Functor.LeftLinear.μₗIso F cycGen (cycGen ⊙ₗ z)).symm ≪≫
      ((curriedAction (Discrete (Multiplicative (ZMod 4))) (M₁ × M₂)).obj cycGen).mapIso
        (Functor.LeftLinear.μₗIso F cycGen z).symm
  obtain ⟨e'⟩ := nonempty_prod_iso (p := cycGen ⊙ₗ (cycGen ⊙ₗ F.obj z)) (q := F.obj z)
    (nonempty_sq_iso two₁ (F.obj z).1) (nonempty_sq_iso two₂ (F.obj z).2)
  exact absurd (Discrete.eq_of_hom (F.preimage (e ≪≫ e').hom)) (by decide)

end Cyclic

section Square

namespace IndecomposableSanity

/-- The square of the order `false < true`. -/
def Square : Type := Bool × Bool

instance : PartialOrder Square := inferInstanceAs (PartialOrder (Bool × Bool))

/-- The point of the square with the given coordinates. -/
abbrev sq (a b : Bool) : Square := (a, b)

theorem sq_le_sq {a b a' b' : Bool} : sq a b ≤ sq a' b' ↔ a ≤ a' ∧ b ≤ b' := Iff.rfl

/-- The generator of `ℕ` exchanges the two coordinates of the square. -/
def swapPow (n : ℕ) : Square → Square := (fun x : Square => sq x.2 x.1)^[n]

theorem monotone_swapPow (n : ℕ) : Monotone (swapPow n) :=
  Monotone.iterate (fun _ _ h => sq_le_sq.2 ⟨h.2, h.1⟩) n

/-- `ℕ` acts on the square by powers of the exchange of the two coordinates. -/
local instance squareAction : MonoidalLeftAction (Discrete (Multiplicative ℕ)) Square where
  actionObj c m := swapPow c.as.toAdd m
  actionHomLeft f m := eqToHom (by rw [Discrete.eq_of_hom f])
  actionHomRight c _ _ g := (monotone_swapPow c.as.toAdd (leOfHom g)).hom
  actionHom {c c'} {m m'} f g := (le_of_le_of_eq (monotone_swapPow c.as.toAdd (leOfHom g))
    (by rw [Discrete.eq_of_hom f])).hom
  actionAssocIso c c' m := eqToIso (Function.iterate_add_apply _ c.as.toAdd c'.as.toAdd m)
  actionUnitIso m := eqToIso rfl

/-- The square with the exchange of the coordinates is indecomposable over `ℕ`. -/
theorem isIndecomposableModuleCategory_square :
    IsIndecomposableModuleCategory (Discrete (Multiplicative ℕ)) Square := by
  refine ⟨fun h => absurd (leOfHom ((h (sq true true)).to_ (sq false false))) (by simp [sq_le_sq]), ?_⟩
  intro M₁ M₂ _ _ _ _ F _ _
  by_contra hne
  push Not at hne
  obtain ⟨⟨a₀, ha₀⟩, b₀, hb₀⟩ := hne
  let idx : M₁ × M₂ → Square := fun p => F.objPreimage p
  have thin : ∀ p q : M₁ × M₂, Subsingleton (p ⟶ q) := fun p q =>
    ⟨fun f g => by
      obtain ⟨u, hu⟩ := F.map_surjective
        (((F.objObjPreimageIso p).hom ≫ f) ≫ (F.objObjPreimageIso q).inv)
      obtain ⟨v, hv⟩ := F.map_surjective
        (((F.objObjPreimageIso p).hom ≫ g) ≫ (F.objObjPreimageIso q).inv)
      exact (cancel_epi _).1 ((cancel_mono _).1 (by rw [← hu, ← hv, Subsingleton.elim u v]))⟩
  have thin₁ : ∀ a a' : M₁, Subsingleton (a ⟶ a') := fun a a' => ⟨fun f g =>
    congrArg _root_.Prod.fst ((thin (a, b₀) (a', b₀)).elim (f, 𝟙 _) (g, 𝟙 _))⟩
  have thin₂ : ∀ b b' : M₂, Subsingleton (b ⟶ b') := fun b b' => ⟨fun f g =>
    congrArg _root_.Prod.snd ((thin (a₀, b) (a₀, b')).elim (𝟙 _, f) (𝟙 _, g))⟩
  have iso₁ : ∀ {a a' : M₁}, (a ⟶ a') → (a' ⟶ a) → Nonempty (a ≅ a') := fun {a a'} f g =>
    ⟨⟨f, g, (thin₁ a a).elim _ _, (thin₁ a' a').elim _ _⟩⟩
  have iso₂ : ∀ {a a' : M₂}, (a ⟶ a') → (a' ⟶ a) → Nonempty (a ≅ a') := fun {a a'} f g =>
    ⟨⟨f, g, (thin₂ a a).elim _ _, (thin₂ a' a').elim _ _⟩⟩
  let o := F.obj (sq false false)
  let u := F.obj (sq true true)
  have lo : ∀ p, Nonempty (o ⟶ p) := fun p =>
    ⟨F.map (homOfLE (show (sq false false) ≤ idx p from
      ⟨Bool.false_le _, Bool.false_le _⟩)) ≫ (F.objObjPreimageIso p).hom⟩
  have hi : ∀ p, Nonempty (p ⟶ u) := fun p =>
    ⟨(F.objObjPreimageIso p).inv ≫ F.map (homOfLE (show idx p ≤ (sq true true) from
      ⟨Bool.le_true _, Bool.le_true _⟩))⟩
  have h₁ : ¬ Nonempty (u.1 ⟶ o.1) := fun ⟨k⟩ => ha₀ ⟨fun a =>
    ⟨⟨⟨(hi (a₀, b₀)).some.1 ≫ k ≫ (lo (a, b₀)).some.1⟩, fun _ => (thin₁ _ _).elim _ _⟩⟩,
    fun a => ⟨⟨⟨(hi (a, b₀)).some.1 ≫ k ≫ (lo (a₀, b₀)).some.1⟩,
      fun _ => (thin₁ _ _).elim _ _⟩⟩⟩
  have h₂ : ¬ Nonempty (u.2 ⟶ o.2) := fun ⟨k⟩ => hb₀ ⟨fun a =>
    ⟨⟨⟨(hi (a₀, b₀)).some.2 ≫ k ≫ (lo (a₀, a)).some.2⟩, fun _ => (thin₂ _ _).elim _ _⟩⟩,
    fun a => ⟨⟨⟨(hi (a₀, a)).some.2 ≫ k ≫ (lo (a₀, b₀)).some.2⟩,
      fun _ => (thin₂ _ _).elim _ _⟩⟩⟩
  let g : Discrete (Multiplicative ℕ) := ⟨Multiplicative.ofAdd 1⟩
  let e : ∀ x : Square, g ⊙ₗ F.obj x ≅ F.obj (sq x.2 x.1) := fun x =>
    Functor.LeftLinear.μₗIso F g x
  -- the mixed object `(o.1, u.2)` is fixed by the action, but it comes from `(false, true)` or
  -- `(true, false)`, which are exchanged
  let w : M₁ × M₂ := (o.1, u.2)
  obtain ⟨ew⟩ : Nonempty (g ⊙ₗ w ≅ w) := ⟨Iso.prod
    ((Prod.fst M₁ M₂).mapIso (e (sq false false))) ((Prod.snd M₁ M₂).mapIso (e (sq true true)))⟩
  let r := F.objObjPreimageIso w
  have hfix : (sq (idx w).2 (idx w).1) = idx w := by
    obtain ⟨i⟩ : Nonempty (F.obj (sq (idx w).2 (idx w).1) ≅ F.obj (idx w)) :=
      ⟨(e (idx w)).symm ≪≫ ((curriedAction _ (M₁ × M₂)).obj g).mapIso r ≪≫ ew ≪≫ r.symm⟩
    exact le_antisymm (leOfHom (F.preimage i.hom)) (leOfHom (F.preimage i.inv))
  rcases h : idx w with ⟨_ | _, _ | _⟩ <;> rw [h] at hfix
  · exact h₂ ⟨(r.inv ≫ eqToHom (congrArg F.obj h)).2⟩
  · exact Bool.noConfusion (congrArg _root_.Prod.fst hfix)
  · exact Bool.noConfusion (congrArg _root_.Prod.fst hfix)
  · exact h₁ ⟨(eqToHom (congrArg F.obj h).symm ≫ r.hom).1⟩

end IndecomposableSanity

end Square

end CategoryTheory
