/-
Pretriangulated categories from rotation in one direction.
-/
import Mathlib.CategoryTheory.Triangulated.Pretriangulated

/-!
# Pretriangulated categories from rotation in one direction

Of the rotation axiom of a pretriangulated category only one direction has to be assumed: if a
class of triangles is closed under isomorphisms and rotation, contains the contractible triangles,
completes morphisms and has the completion property for morphisms of triangles, then a triangle
is in the class as soon as its rotation is.  Indeed, the triangle on its first morphism that lies
in the class becomes isomorphic to it after three rotations, by the five lemma for the represented
long exact sequences, and the shift is fully faithful.

## Main results

* `CategoryTheory.Pretriangulated.mem_of_rotate_mem`: the converse direction of rotation.
* `CategoryTheory.Pretriangulated.ofRotate`: the resulting pretriangulated structure.
-/

noncomputable section

namespace CategoryTheory.Pretriangulated

open Category Limits ZeroObject Preadditive

universe v u

variable {C : Type u} [Category.{v} C] [HasZeroObject C] [HasShift C ℤ] [Preadditive C]
  [∀ n : ℤ, Functor.Additive (shiftFunctor C n)] {D : Set (Triangle C)}

omit [∀ n : ℤ, Functor.Additive (shiftFunctor C n)] in
/-- In a class of triangles with the completion property that contains the contractible
triangles, the first two morphisms of a triangle compose to zero. -/
lemma comp_eq_zero_of_mem (hc : ∀ X : C, contractibleTriangle X ∈ D)
    (hm : ∀ (T₁ T₂ : Triangle C), T₁ ∈ D → T₂ ∈ D → ∀ (a : T₁.obj₁ ⟶ T₂.obj₁)
      (b : T₁.obj₂ ⟶ T₂.obj₂), T₁.mor₁ ≫ b = a ≫ T₂.mor₁ →
      ∃ c : T₁.obj₃ ⟶ T₂.obj₃, T₁.mor₂ ≫ c = b ≫ T₂.mor₂ ∧ T₁.mor₃ ≫ a⟦1⟧' = c ≫ T₂.mor₃)
    {T : Triangle C} (hT : T ∈ D) : T.mor₁ ≫ T.mor₂ = 0 := by
  obtain ⟨c, hc₁, -⟩ := hm _ T (hc T.obj₁) hT (𝟙 T.obj₁) T.mor₁ rfl
  exact hc₁.symm.trans zero_comp

omit [∀ n : ℤ, Functor.Additive (shiftFunctor C n)] in
/-- In a class of triangles closed under rotation, with the completion property and containing
the contractible triangles, the functors `Hom(W, -)` are exact at the middle term of each
triangle. -/
lemma exists_lift_of_comp_eq_zero (hc : ∀ X : C, contractibleTriangle X ∈ D)
    (hr : ∀ T ∈ D, T.rotate ∈ D)
    (hm : ∀ (T₁ T₂ : Triangle C), T₁ ∈ D → T₂ ∈ D → ∀ (a : T₁.obj₁ ⟶ T₂.obj₁)
      (b : T₁.obj₂ ⟶ T₂.obj₂), T₁.mor₁ ≫ b = a ≫ T₂.mor₁ →
      ∃ c : T₁.obj₃ ⟶ T₂.obj₃, T₁.mor₂ ≫ c = b ≫ T₂.mor₂ ∧ T₁.mor₃ ≫ a⟦1⟧' = c ≫ T₂.mor₃)
    {T : Triangle C} (hT : T ∈ D) {W : C} (a : W ⟶ T.obj₂) (ha : a ≫ T.mor₂ = 0) :
    ∃ b : W ⟶ T.obj₁, b ≫ T.mor₁ = a := by
  obtain ⟨c, hc₂⟩ : ∃ c : W⟦(1 : ℤ)⟧ ⟶ T.obj₁⟦(1 : ℤ)⟧,
      (-(𝟙 W)⟦(1 : ℤ)⟧' ) ≫ a⟦(1 : ℤ)⟧' = c ≫ (-T.mor₁⟦(1 : ℤ)⟧' ) := by
    obtain ⟨c, -, hc₂⟩ := hm _ _ (hr _ (hc W)) (hr _ hT) a 0 (comp_zero.trans ha.symm)
    exact ⟨c, hc₂⟩
  refine ⟨(shiftFunctor C (1 : ℤ)).preimage c, (shiftFunctor C (1 : ℤ)).map_injective ?_⟩
  rw [neg_comp, comp_neg, neg_inj, Functor.map_id, id_comp] at hc₂
  rw [Functor.map_comp, Functor.map_preimage]
  exact hc₂.symm

omit [∀ n : ℤ, Functor.Additive (shiftFunctor C n)] in
/-- The five lemma: in such a class, a morphism between third objects that is compatible with
identities on the first two is an isomorphism. -/
lemma isIso_of_mem_of_comm (hc : ∀ X : C, contractibleTriangle X ∈ D)
    (hr : ∀ T ∈ D, T.rotate ∈ D)
    (hm : ∀ (T₁ T₂ : Triangle C), T₁ ∈ D → T₂ ∈ D → ∀ (a : T₁.obj₁ ⟶ T₂.obj₁)
      (b : T₁.obj₂ ⟶ T₂.obj₂), T₁.mor₁ ≫ b = a ≫ T₂.mor₁ →
      ∃ c : T₁.obj₃ ⟶ T₂.obj₃, T₁.mor₂ ≫ c = b ≫ T₂.mor₂ ∧ T₁.mor₃ ≫ a⟦1⟧' = c ≫ T₂.mor₃)
    {X Y Z Z' : C} {f : X ⟶ Y} {g : Y ⟶ Z} {h : Z ⟶ X⟦(1 : ℤ)⟧} {g' : Y ⟶ Z'}
    {h' : Z' ⟶ X⟦(1 : ℤ)⟧} (hT : Triangle.mk f g h ∈ D) (hT' : Triangle.mk f g' h' ∈ D)
    (ψ : Z ⟶ Z') (hg : g ≫ ψ = g') (hh : ψ ≫ h' = h) : IsIso ψ := by
  have hinj : ∀ {W : C} (z : W ⟶ Z), z ≫ ψ = 0 → z = 0 := by
    intro W z hz
    obtain ⟨y, hy⟩ : ∃ y : W ⟶ Y, y ≫ g = z :=
      exists_lift_of_comp_eq_zero hc hr hm (hr _ hT) z
        (show z ≫ h = 0 by rw [← hh, ← assoc, hz, zero_comp])
    obtain ⟨x, hx⟩ : ∃ x : W ⟶ X, x ≫ f = y :=
      exists_lift_of_comp_eq_zero hc hr hm hT' y
        (show y ≫ g' = 0 by rw [← hg, ← assoc, hy, hz])
    rw [← hy, ← hx, assoc]
    exact (congrArg (x ≫ ·) (comp_eq_zero_of_mem hc hm hT)).trans comp_zero
  have hz₃ : h' ≫ f⟦(1 : ℤ)⟧' = 0 := by
    have := comp_eq_zero_of_mem hc hm (hr _ (hr _ hT'))
    change h' ≫ (-f⟦(1 : ℤ)⟧' ) = 0 at this
    rwa [comp_neg, neg_eq_zero] at this
  obtain ⟨z, hz⟩ : ∃ z : Z' ⟶ Z, z ≫ h = h' :=
    exists_lift_of_comp_eq_zero hc hr hm (hr _ (hr _ hT)) h'
      (show h' ≫ (-f⟦(1 : ℤ)⟧' ) = 0 by rw [comp_neg, hz₃, neg_zero])
  obtain ⟨y, hy⟩ : ∃ y : Z' ⟶ Y, y ≫ g' = 𝟙 Z' - z ≫ ψ :=
    exists_lift_of_comp_eq_zero hc hr hm (hr _ hT') (𝟙 Z' - z ≫ ψ)
      (show (𝟙 Z' - z ≫ ψ) ≫ h' = 0 by rw [sub_comp, id_comp, assoc, hh, hz, sub_self])
  have hs : (z + y ≫ g) ≫ ψ = 𝟙 Z' := by
    rw [add_comp, assoc, hg, hy, add_sub_cancel]
  refine ⟨z + y ≫ g, ?_, hs⟩
  rw [← sub_eq_zero]
  apply hinj
  rw [sub_comp, assoc, hs, comp_id, id_comp, sub_self]

/-- A triangle lies in such a class if its rotation does. -/
lemma mem_of_rotate_mem (hi : ∀ T₁ ∈ D, ∀ T₂ : Triangle C, (T₂ ≅ T₁) → T₂ ∈ D)
    (hc : ∀ X : C, contractibleTriangle X ∈ D)
    (he : ∀ {X Y : C} (f : X ⟶ Y), ∃ (Z : C) (g : Y ⟶ Z) (h : Z ⟶ X⟦(1 : ℤ)⟧),
      Triangle.mk f g h ∈ D)
    (hr : ∀ T ∈ D, T.rotate ∈ D)
    (hm : ∀ (T₁ T₂ : Triangle C), T₁ ∈ D → T₂ ∈ D → ∀ (a : T₁.obj₁ ⟶ T₂.obj₁)
      (b : T₁.obj₂ ⟶ T₂.obj₂), T₁.mor₁ ≫ b = a ≫ T₂.mor₁ →
      ∃ c : T₁.obj₃ ⟶ T₂.obj₃, T₁.mor₂ ≫ c = b ≫ T₂.mor₂ ∧ T₁.mor₃ ≫ a⟦1⟧' = c ≫ T₂.mor₃)
    {T : Triangle C} (hT : T.rotate ∈ D) : T ∈ D := by
  obtain ⟨Z', g', h', hT'⟩ := he T.mor₁
  have h₁ : Triangle.mk (-T.mor₁⟦(1 : ℤ)⟧' ) (-T.mor₂⟦(1 : ℤ)⟧' ) (-T.mor₃⟦(1 : ℤ)⟧' ) ∈ D :=
    hr _ (hr _ hT)
  have h₂ : Triangle.mk (-T.mor₁⟦(1 : ℤ)⟧' ) (-g'⟦(1 : ℤ)⟧' ) (-h'⟦(1 : ℤ)⟧' ) ∈ D :=
    hr _ (hr _ (hr _ hT'))
  obtain ⟨c, hc₁, hc₂⟩ : ∃ c : T.obj₃⟦(1 : ℤ)⟧ ⟶ Z'⟦(1 : ℤ)⟧,
      (-T.mor₂⟦(1 : ℤ)⟧' ) ≫ c = 𝟙 _ ≫ (-g'⟦(1 : ℤ)⟧' ) ∧
      (-T.mor₃⟦(1 : ℤ)⟧' ) ≫ (𝟙 (T.obj₁⟦(1 : ℤ)⟧))⟦(1 : ℤ)⟧' = c ≫ (-h'⟦(1 : ℤ)⟧' ) :=
    hm _ _ h₁ h₂ (𝟙 _) (𝟙 _) ((comp_id _).trans (id_comp _).symm)
  rw [id_comp] at hc₁
  rw [Functor.map_id, comp_id] at hc₂
  have := isIso_of_mem_of_comm hc hr hm h₁ h₂ c hc₁ hc₂.symm
  obtain ⟨ψ, rfl⟩ := (shiftFunctor C (1 : ℤ)).map_surjective c
  have hψ : IsIso ψ := isIso_of_fully_faithful (shiftFunctor C (1 : ℤ)) ψ
  refine hi _ hT' T (Triangle.isoMk _ _ (Iso.refl _) (Iso.refl _) (@asIso _ _ _ _ ψ hψ)
    ((comp_id _).trans (id_comp _).symm) ?_ ?_)
  · show T.mor₂ ≫ ψ = 𝟙 T.obj₂ ≫ g'
    rw [id_comp]
    apply (shiftFunctor C (1 : ℤ)).map_injective
    rw [Functor.map_comp, ← neg_inj, ← neg_comp]
    exact hc₁
  · show T.mor₃ ≫ (𝟙 T.obj₁)⟦(1 : ℤ)⟧' = ψ ≫ h'
    rw [Functor.map_id, comp_id]
    apply (shiftFunctor C (1 : ℤ)).map_injective
    rw [Functor.map_comp, ← neg_inj, ← comp_neg]
    exact hc₂

/-- A pretriangulated structure from a class of triangles whose closure under rotation is known
in one direction only. -/
@[instance_reducible]
def ofRotate (D : Set (Triangle C)) (hi : ∀ T₁ ∈ D, ∀ T₂ : Triangle C, (T₂ ≅ T₁) → T₂ ∈ D)
    (hc : ∀ X : C, contractibleTriangle X ∈ D)
    (he : ∀ {X Y : C} (f : X ⟶ Y), ∃ (Z : C) (g : Y ⟶ Z) (h : Z ⟶ X⟦(1 : ℤ)⟧),
      Triangle.mk f g h ∈ D)
    (hr : ∀ T ∈ D, T.rotate ∈ D)
    (hm : ∀ (T₁ T₂ : Triangle C), T₁ ∈ D → T₂ ∈ D → ∀ (a : T₁.obj₁ ⟶ T₂.obj₁)
      (b : T₁.obj₂ ⟶ T₂.obj₂), T₁.mor₁ ≫ b = a ≫ T₂.mor₁ →
      ∃ c : T₁.obj₃ ⟶ T₂.obj₃, T₁.mor₂ ≫ c = b ≫ T₂.mor₂ ∧ T₁.mor₃ ≫ a⟦1⟧' = c ≫ T₂.mor₃) :
    Pretriangulated C where
  distinguishedTriangles := D
  isomorphic_distinguished := hi
  contractible_distinguished := hc
  distinguished_cocone_triangle := he
  rotate_distinguished_triangle _ := ⟨hr _, mem_of_rotate_mem hi hc he hr hm⟩
  complete_distinguished_triangle_morphism := hm

end CategoryTheory.Pretriangulated
