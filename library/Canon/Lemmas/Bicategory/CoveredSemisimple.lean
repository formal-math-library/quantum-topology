/-
Finite semisimple categories of 1-morphisms at covered objects.
-/
import Canon.CategoryTheory.Bicategory.Linear.Basic
import Canon.Lemmas.Bicategory.CoveredEquivalence
import Canon.Lemmas.HigherFusion.FusionTwo.Reduction.NaturalRetract

/-!
# Semisimplicity at covered objects

Let the identity of an object of a locally linear bicategory be a summand of a sum of composites
through objects `a i`.  If the 1-morphisms into or out of the `a i` form finite semisimple
categories, then so do those into or out of the object.

* `CategoryTheory.Linear.IsFiniteSemisimple.of_naturalSum`: a category whose identity is a natural
  retract of a sum of functors through finite semisimple categories is finite semisimple.
* `CategoryTheory.Bicategory.isFiniteSemisimple_of_cover_left`,
  `CategoryTheory.Bicategory.isFiniteSemisimple_of_cover_right`: the 1-morphisms out of and into the
  object.
-/

universe t w v u v₁ v₂ u₁ u₂

open CategoryTheory Limits

namespace CategoryTheory

variable {k : Type t} [Field k]

/-- **A category with finite biproducts and split idempotents whose identity is a natural retract of
a sum of functors through finite semisimple categories is finite semisimple.** -/
theorem Linear.IsFiniteSemisimple.of_naturalSum {A : Type u₁} [Category.{v₁} A] [Preadditive A]
    [Linear k A] [HasFiniteBiproducts A] [IsIdempotentComplete A] {I : Type*} [Fintype I]
    {B : I → Type u₂} [∀ i, Category.{v₂} (B i)] [∀ i, Preadditive (B i)] [∀ i, Linear k (B i)]
    (h : ∀ i, IsFiniteSemisimple k (B i)) (F : ∀ i, A ⥤ B i) [∀ i, (F i).Additive]
    [∀ i, (F i).Linear k] (G : ∀ i, B i ⥤ A) [∀ i, (G i).Additive] (s : ∀ i, 𝟭 A ⟶ F i ⋙ G i)
    (r : ∀ i, F i ⋙ G i ⟶ 𝟭 A) (hsr : ∀ a, ∑ i, (s i).app a ≫ (r i).app a = 𝟙 a) :
    IsFiniteSemisimple k A := by
  have hcut {a b : A} (f : a ⟶ b) :
      ∑ i, (s i).app a ≫ (G i).map ((F i).map f) ≫ (r i).app b = f := by
    have h₁ (i : I) : (s i).app a ≫ (G i).map ((F i).map f) ≫ (r i).app b =
        ((s i).app a ≫ (r i).app a) ≫ f :=
      (congrArg (_ ≫ ·) ((r i).naturality f)).trans (Category.assoc _ _ _).symm
    rw [Finset.sum_congr rfl fun i _ => h₁ i, ← Preadditive.sum_comp, hsr]
    exact Category.id_comp f
  have hreg {a b : A} (f : a ⟶ b) : ∃ g : b ⟶ a, f ≫ g ≫ f = f := by
    choose g hg using fun i => (h i).exists_regular ((F i).map f)
    have h₁ (i : I) : f ≫ ((s i).app b ≫ (G i).map (g i) ≫ (r i).app a) ≫ f =
        (s i).app a ≫ (G i).map ((F i).map f) ≫ (r i).app b := by
      have h₂ := (r i).naturality f
      have h₃ := (s i).naturality f
      simp only [Functor.id_map, Functor.comp_map] at h₂ h₃
      rw [Category.assoc, Category.assoc, ← h₂, reassoc_of% h₃, ← (G i).map_comp_assoc,
        ← (G i).map_comp_assoc, Category.assoc, hg]
    refine ⟨∑ i, (s i).app b ≫ (G i).map (g i) ≫ (r i).app a, ?_⟩
    rw [Preadditive.sum_comp, Preadditive.comp_sum, Finset.sum_congr rfl fun i _ => h₁ i, hcut]
  have hfin (a b : A) : Module.Finite k (a ⟶ b) := by
    have (i : I) := (h i).2.1 ((F i).obj a) ((F i).obj b)
    refine Module.Finite.of_injective (LinearMap.pi fun i =>
      ((F i).mapLinearMap k : (a ⟶ b) →ₗ[k] _)) fun f g hfg => ?_
    rw [← hcut f, ← hcut g]
    exact Finset.sum_congr rfl fun i _ => congrArg (fun z => _ ≫ (G i).map z ≫ _) (congrFun hfg i)
  choose S hS using fun i => (h i).2.2
  have hG (a : A) (ha : 𝟙 a ≠ 0) : ∃ (j : Σ i, S i) (f : (G j.1).obj j.2.1 ⟶ a), f ≠ 0 := by
    by_contra! hcon
    refine ha ?_
    rw [← hsr a]
    refine Finset.sum_eq_zero fun i _ => ?_
    obtain ⟨n, T, ι, p, hT, hsum⟩ := (h i).exists_cover ((F i).obj a)
    have h₀ : (r i).app a = 0 := by
      rw [← Category.id_comp ((r i).app a)]
      change 𝟙 ((G i).obj ((F i).obj a)) ≫ (r i).app a = 0
      rw [← (G i).map_id, ← hsum, (G i).map_sum, Preadditive.sum_comp]
      refine Finset.sum_eq_zero fun j _ => ?_
      obtain ⟨U, hU, ⟨e⟩⟩ := hS i (T j) (hT j)
      rw [← Category.id_comp (ι j), ← e.hom_inv_id, Category.assoc, ← Category.assoc (p j),
        (G i).map_comp, Category.assoc]
      exact (congrArg (_ ≫ ·) (hcon ⟨i, U, hU⟩ ((G i).map (e.inv ≫ ι j) ≫ (r i).app a))).trans
        comp_zero
    rw [h₀, comp_zero]
  have := SemisimpleAbelian.isFiniteAbelian_of_regular k hreg hfin
    (fun j : Σ i, S i => (G j.1).obj j.2.1) hG
  have := SemisimpleAbelian.isSemisimple_of_regular k hreg fun a : A => hfin a a
  exact TensorCat.linearIsFiniteSemisimple_of_isFiniteAbelian k A

namespace Bicategory

variable {B : Type u} [Bicategory.{w, v} B] [∀ a b : B, Preadditive (a ⟶ b)]
  [∀ a b : B, Linear k (a ⟶ b)] [LocallyLinear k B] {I : Type*} [Fintype I] {x : B} {a : I → B}
  {f : ∀ i, x ⟶ a i} {g : ∀ i, a i ⟶ x} {s : ∀ i, 𝟙 x ⟶ f i ≫ g i} {r : ∀ i, f i ≫ g i ⟶ 𝟙 x}
  (h : ∑ i, s i ≫ r i = 𝟙 (𝟙 x))

include h

/-- The 1-morphisms out of a covered object form a finite semisimple category if those out of the
objects of the cover do. -/
theorem isFiniteSemisimple_of_cover_left {y : B} [HasFiniteBiproducts (x ⟶ y)]
    [IsIdempotentComplete (x ⟶ y)] (ha : ∀ i, Linear.IsFiniteSemisimple k (a i ⟶ y)) :
    Linear.IsFiniteSemisimple k (x ⟶ y) := by
  have : LocallyPreadditive B :=
    ⟨LocallyLinear.whiskerLeft_add (k := k), LocallyLinear.add_whiskerRight (k := k)⟩
  have {b c : B} (p : b ⟶ c) : (precomp y p).Additive := ⟨LocallyPreadditive.whiskerLeft_add p _ _⟩
  have {b c : B} (p : b ⟶ c) : (precomp y p).Linear k :=
    ⟨fun η c => LocallyLinear.whiskerLeft_smul p c η⟩
  refine .of_naturalSum ha (fun i => precomp y (g i)) (fun i => precomp y (f i))
    (fun i => precompUnit (s i) y) (fun i => precompCounit (r i) y) fun u => ?_
  have h' := congr_app (sum_precompUnit h y) u
  rwa [NatTrans.app_sum] at h'

/-- The 1-morphisms into a covered object form a finite semisimple category if those into the
objects of the cover do. -/
theorem isFiniteSemisimple_of_cover_right {y : B} [HasFiniteBiproducts (y ⟶ x)]
    [IsIdempotentComplete (y ⟶ x)] (ha : ∀ i, Linear.IsFiniteSemisimple k (y ⟶ a i)) :
    Linear.IsFiniteSemisimple k (y ⟶ x) := by
  have : LocallyPreadditive B :=
    ⟨LocallyLinear.whiskerLeft_add (k := k), LocallyLinear.add_whiskerRight (k := k)⟩
  have {b c : B} (p : b ⟶ c) : (postcomp y p).Additive :=
    ⟨LocallyPreadditive.add_whiskerRight _ _ p⟩
  have {b c : B} (p : b ⟶ c) : (postcomp y p).Linear k :=
    ⟨fun η c => LocallyLinear.smul_whiskerRight c η p⟩
  refine .of_naturalSum ha (fun i => postcomp y (f i)) (fun i => postcomp y (g i))
    (fun i => postcompUnit (s i) y) (fun i => postcompCounit (r i) y) fun u => ?_
  have h' := congr_app (sum_postcompUnit h y) u
  rwa [NatTrans.app_sum] at h'

end Bicategory

end CategoryTheory
