/-
Functors with the values on objects of a linear equivalence.
-/
import Mathlib.CategoryTheory.Bicategory.Basic
import Mathlib.CategoryTheory.Linear.LinearFunctor
import Mathlib.CategoryTheory.Preadditive.Biproducts
import Mathlib.LinearAlgebra.FiniteDimensional.Basic

/-!
# Functors with the values on objects of a linear functor

A functor `F` that has on objects the values of a fully faithful linear functor `G` into a category
with finite-dimensional spaces of morphisms keeps zero and biproducts, so it is additive. If it
commutes with composition on the left in a bicategory and the endomorphisms of its value at an
identity are scalars, it is semilinear. An additive semilinear such functor carries spanning
endomorphisms of a sum of objects with scalar endomorphisms to spanning ones.

## Main results

* `CategoryTheory.Functor.additive_of_obj_iso`: **it is additive.**
* `CategoryTheory.Bicategory.exists_map_smul_eq_of_whiskerLeft`: **it is semilinear.**
* `CategoryTheory.Functor.exists_eq_sum_smul_map`: **it carries spanning families to such.**
-/

namespace CategoryTheory

open Limits

universe w v v' w' u u'

namespace Functor

variable {k : Type*} [Field k] {C : Type*} [Category C] [Preadditive C] [CategoryTheory.Linear k C]
  {D : Type*} [Category D] [Preadditive D] [CategoryTheory.Linear k D]
  {F G : C ⥤ D} [G.Additive] (e : ∀ X, F.obj X ≅ G.obj X)

include e in
/-- A functor with the values on objects of an additive functor keeps zero. -/
theorem map_zero_of_obj_iso [HasZeroObject C] (X Y : C) : F.map (0 : X ⟶ Y) = 0 := by
  obtain ⟨Z, hZ⟩ := HasZeroObject.zero (C := C)
  have hz : IsZero (F.obj Z) := (G.map_isZero hZ).of_iso (e Z)
  rw [show (0 : X ⟶ Y) = (0 : X ⟶ Z) ≫ (0 : Z ⟶ Y) from zero_comp.symm, F.map_comp,
    hz.eq_of_tgt (F.map (0 : X ⟶ Z)) 0, zero_comp]

omit [Preadditive C] [CategoryTheory.Linear k C] in
/-- Where morphisms form finite-dimensional spaces, a section of an endomorphism is an inverse. -/
theorem comp_eq_id_of_comp_eq_id [∀ X Y : D, Module.Finite k (X ⟶ Y)] {X : D} {f g : X ⟶ X}
    (h : f ≫ g = 𝟙 X) : g ≫ f = 𝟙 X := by
  have hi : Function.Injective (CategoryTheory.Linear.rightComp k X f) := fun a b hab => by
    simpa [CategoryTheory.Linear.rightComp, h] using congrArg (· ≫ g) hab
  obtain ⟨c, hc⟩ := LinearMap.injective_iff_surjective.1 hi (𝟙 X)
  have hc' : c ≫ f = 𝟙 X := hc
  calc g ≫ f = (c ≫ f) ≫ g ≫ f := by rw [hc', Category.id_comp]
    _ = c ≫ f := by rw [Category.assoc, reassoc_of% h]
    _ = 𝟙 X := hc'

variable [HasZeroObject C] [HasBinaryBiproducts C] [∀ X Y : D, Module.Finite k (X ⟶ Y)]

omit [CategoryTheory.Linear k C] in
include k e in
/-- **Values on objects make additive.** -/
theorem additive_of_obj_iso : F.Additive where
  map_add {X Y f g} := by
    let m : G.obj (Y ⊞ Y) ⟶ F.obj (Y ⊞ Y) := G.map biprod.fst ≫ (e Y).inv ≫ F.map biprod.inl +
      G.map biprod.snd ≫ (e Y).inv ≫ F.map biprod.inr
    let r : F.obj (Y ⊞ Y) ⟶ G.obj (Y ⊞ Y) := F.map biprod.fst ≫ (e Y).hom ≫ G.map biprod.inl +
      F.map biprod.snd ≫ (e Y).hom ≫ G.map biprod.inr
    have hmr : m ≫ r = 𝟙 _ := by
      simp only [m, r, Preadditive.add_comp, Preadditive.comp_add, Category.assoc,
        ← F.map_comp_assoc, biprod.inl_fst, biprod.inl_snd, biprod.inr_fst, biprod.inr_snd,
        F.map_id, map_zero_of_obj_iso e, Category.id_comp, zero_comp, comp_zero, add_zero,
        zero_add, Iso.inv_hom_id_assoc, ← G.map_comp, ← G.map_add, biprod.total, G.map_id]
    have hrm : r ≫ m = 𝟙 _ := by
      have h := comp_eq_id_of_comp_eq_id (k := k) (f := m ≫ (e _).hom)
        (g := (e _).inv ≫ r) (by simpa using hmr)
      simpa using congrArg (fun t => (e (Y ⊞ Y)).hom ≫ t ≫ (e (Y ⊞ Y)).inv) h
    have he : F.map biprod.fst ≫ F.map biprod.inl + F.map biprod.snd ≫ F.map biprod.inr =
        𝟙 (F.obj (Y ⊞ Y)) := by
      rw [← hrm]
      simp only [m, r, Preadditive.add_comp, Preadditive.comp_add, Category.assoc,
        ← G.map_comp_assoc, biprod.inl_fst, biprod.inl_snd, biprod.inr_fst, biprod.inr_snd,
        G.map_id, G.map_zero, Category.id_comp, zero_comp, comp_zero, add_zero,
        zero_add, Iso.hom_inv_id_assoc]
    calc F.map (f + g) = F.map (biprod.lift f g) ≫ 𝟙 _ ≫ F.map (biprod.desc (𝟙 Y) (𝟙 Y)) := by
          rw [Category.id_comp, ← F.map_comp]
          simp [biprod.lift_desc]
      _ = F.map f + F.map g := by
          rw [← he]
          simp only [Preadditive.add_comp, Preadditive.comp_add, Category.assoc, ← F.map_comp,
            biprod.inl_desc, biprod.inr_desc, Category.comp_id, biprod.lift_fst, biprod.lift_snd]

omit [HasZeroObject C] [HasBinaryBiproducts C] [∀ X Y : D, Module.Finite k (X ⟶ Y)] in
include e in
/-- **Spanning families go to spanning families.** Let `Y` be a sum of objects between any two
of which there are no morphisms or the multiples of one isomorphism. An additive semilinear functor
with the values on objects of a fully faithful linear one carries endomorphisms spanning those of
`Y` to endomorphisms spanning those of its value. -/
theorem exists_eq_sum_smul_map [F.Additive] [G.Linear k] [G.Full] {σ : k → k}
    (hσ : ∀ {X Y : C} (c : k) (f : X ⟶ Y), F.map (c • f) = σ c • F.map f) {Y : C} {ι : Type*}
    [Fintype ι] {S : ι → C} (p : ∀ a, Y ⟶ S a) (q : ∀ a, S a ⟶ Y) (hsum : ∑ a, p a ≫ q a = 𝟙 Y)
    (hline : ∀ a b, (∀ f : S a ⟶ S b, f = 0) ∨
      ∃ i : S a ≅ S b, ∀ f : S a ⟶ S b, ∃ c : k, f = c • i.hom)
    {I : Type*} [Fintype I] {A : I → (Y ⟶ Y)} (hA : ∀ φ : Y ⟶ Y, ∃ c : I → k, φ = ∑ i, c i • A i)
    (φ : F.obj Y ⟶ F.obj Y) : ∃ c : I → k, φ = ∑ i, c i • F.map (A i) := by
  have hmem : ∀ ψ : Y ⟶ Y, F.map ψ ∈ Submodule.span k (Set.range fun i => F.map (A i)) := by
    intro ψ
    obtain ⟨c, rfl⟩ := hA ψ
    rw [F.map_sum]
    exact Submodule.sum_mem _ fun i _ => hσ (c i) (A i) ▸
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  have hblock : ∀ a b (ψ : F.obj (S a) ⟶ F.obj (S b)), ∃ (c : k) (f : S a ⟶ S b),
      ψ = c • F.map f := by
    intro a b ψ
    rcases hline a b with h | ⟨i, hi⟩
    · refine ⟨0, 0, ?_⟩
      rw [zero_smul, ← cancel_epi (e (S a)).inv, ← cancel_mono (e (S b)).hom, Category.assoc,
        ← G.map_preimage ((e (S a)).inv ≫ ψ ≫ (e (S b)).hom), h (G.preimage _), G.map_zero]
      simp
    · obtain ⟨c, hc⟩ := hi (G.preimage ((e (S a)).inv ≫ ψ ≫ (F.mapIso i).inv ≫ (e (S a)).hom) ≫
        i.hom)
      refine ⟨c, i.hom, ?_⟩
      have h := congrArg (fun t => (e (S a)).hom ≫ G.map (t ≫ i.inv) ≫ (e (S a)).inv ≫ F.map i.hom)
        hc
      simpa [CategoryTheory.Linear.smul_comp, CategoryTheory.Linear.comp_smul, G.map_smul, ← F.map_comp] using h
  have hφ : φ ∈ Submodule.span k (Set.range fun i => F.map (A i)) := by
    have h1 : 𝟙 (F.obj Y) = ∑ a, F.map (p a) ≫ F.map (q a) := by
      simp only [← F.map_comp, ← F.map_sum, hsum, F.map_id]
    rw [← Category.id_comp φ, ← Category.comp_id φ, h1]
    simp only [Preadditive.sum_comp, Preadditive.comp_sum, Category.assoc]
    refine Submodule.sum_mem _ fun a _ => Submodule.sum_mem _ fun b _ => ?_
    obtain ⟨c, f, hf⟩ := hblock _ _ (F.map (q _) ≫ φ ≫ F.map (p _))
    rw [reassoc_of% hf]
    simp only [CategoryTheory.Linear.smul_comp, CategoryTheory.Linear.comp_smul, ← F.map_comp]
    exact Submodule.smul_mem _ _ (hmem _)
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun k).1 hφ
  exact ⟨c, hc.symm⟩

end Functor

namespace Bicategory

variable {k : Type*} [Field k] {T : Type u} [Bicategory.{w, v} T] {T' : Type u'}
  [Bicategory.{w', v'} T'] [∀ a b : T, Preadditive (a ⟶ b)] [∀ a b : T, Linear k (a ⟶ b)]
  [∀ a b : T', Preadditive (a ⟶ b)] [∀ a b : T', Linear k (a ⟶ b)] {q o : T} {x y z : T'}
  (F : (q ⟶ o) ⥤ (x ⟶ z)) (F₀ : (o ⟶ o) ⥤ (y ⟶ z)) (g : (q ⟶ o) → (x ⟶ y))
  (ι : ∀ b u, g b ≫ F₀.obj u ≅ F.obj (b ≫ u))

/-- **Commuting with composition makes semilinear.** If a functor commutes with composition on the
left by way of a functor on the endomorphisms of the end, whose value at the identity has scalar
endomorphisms, it multiplies scalars by one function. -/
theorem exists_map_smul_eq_of_whiskerLeft [∀ b : q ⟶ o, (precomp o b).Linear k]
    [∀ b : x ⟶ y, (precomp z b).Linear k]
    (hι : ∀ b {u u' : o ⟶ o} (φ : u ⟶ u'),
      g b ◁ F₀.map φ ≫ (ι b u').hom = (ι b u).hom ≫ F.map (b ◁ φ))
    (hscalar : ∀ φ : F₀.obj (𝟙 o) ⟶ F₀.obj (𝟙 o), ∃ a : k, φ = a • 𝟙 _) :
    ∃ σ : k → k, ∀ {b b' : q ⟶ o} (c : k) (γ : b ⟶ b'), F.map (c • γ) = σ c • F.map γ := by
  choose σ hσ using fun c : k => hscalar (F₀.map (c • 𝟙 (𝟙 o)))
  refine ⟨σ, fun {b b'} c γ => ?_⟩
  have h₁ : c • γ = γ ≫ (ρ_ b').inv ≫ b' ◁ (c • 𝟙 (𝟙 o)) ≫ (ρ_ b').hom := by
    rw [show b' ◁ (c • 𝟙 (𝟙 o)) = c • b' ◁ 𝟙 (𝟙 o) from (precomp o b').map_smul (R := k) _ _]
    simp
  have h₂ : F.map (b' ◁ (c • 𝟙 (𝟙 o))) = σ c • 𝟙 _ := by
    rw [← cancel_epi (ι b' (𝟙 o)).hom, ← hι, hσ,
      show g b' ◁ (σ c • 𝟙 (F₀.obj (𝟙 o))) = σ c • g b' ◁ 𝟙 (F₀.obj (𝟙 o)) from
        (precomp z (g b')).map_smul (R := k) _ _]
    simp
  rw [h₁, Functor.map_comp, Functor.map_comp, Functor.map_comp, h₂]
  simp [← Functor.map_comp]

end Bicategory

end CategoryTheory
