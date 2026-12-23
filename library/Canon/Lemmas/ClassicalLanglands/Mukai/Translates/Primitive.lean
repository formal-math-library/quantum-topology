import Canon.Lemmas.ClassicalLanglands.VectorField.Displacement

/-!
# Primitives of cocycles of functions

For functions `c i j` on the double intersections of a family of opens `W i`, a primitive on an
open `O` is a family of functions `b i` on `O ∩ W i` with `b j - b i = c i j`. Two primitives differ
by a function on `O` when the `W i` cover it, and primitives agreeing on overlaps glue.

## Main results

* `ClassicalLanglands.IsPrimitive.existsUnique_sub`: two primitives differ by a function.
* `ClassicalLanglands.IsPrimitive.exists_glue`: gluing primitives.
-/

noncomputable section

universe u w

open AlgebraicGeometry CategoryTheory MonoidalCategory CartesianMonoidalCategory Opposite
  TopologicalSpace DerivedGeometry

namespace ClassicalLanglands

attribute [local instance] sectionsAlgebra

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {k : Type u} [CommRing k] {X X' : Over (Spec (CommRingCat.of k))}

/-- Restriction of functions along a composite inclusion. -/
theorem restrictSections_restrictSections {U V W : X.left.Opens} (h : V ≤ U) (h' : W ≤ V)
    (x : Γ(X.left, U)) : restrictSections X h' (restrictSections X h x) =
      restrictSections X (h'.trans h) x := by
  change (X.left.presheaf.map _ ≫ X.left.presheaf.map _) x = _
  rw [← Functor.map_comp]
  rfl

/-- Pullback of functions commutes with restriction. -/
theorem restrictSections_pullSection (g : X' ⟶ X) {U U' : X.left.Opens} {V V' : X'.left.Opens}
    (h : V ≤ g.left ⁻¹ᵁ U) (hV : V' ≤ V) (h' : V' ≤ g.left ⁻¹ᵁ U') (hU : U' ≤ U)
    (x : Γ(X.left, U)) : restrictSections X' hV (pullSection g h x) =
      pullSection g h' (restrictSections X hU x) := by
  change (g.left.appLE U V h ≫ X'.left.presheaf.map _) x =
    (X.left.presheaf.map _ ≫ g.left.appLE U' V' h') x
  rw [Scheme.Hom.appLE_map, Scheme.Hom.map_appLE]

/-- Pullback of functions along a composite. -/
theorem pullSection_pullSection {X'' : Over (Spec (CommRingCat.of k))} (g : X'' ⟶ X') (f : X' ⟶ X)
    {U : X.left.Opens} {V : X'.left.Opens} {V' : X''.left.Opens} (h : V' ≤ g.left ⁻¹ᵁ V)
    (h' : V ≤ f.left ⁻¹ᵁ U) (x : Γ(X.left, U)) :
    pullSection g h (pullSection f h' x) =
      pullSection (g ≫ f) (h.trans (g.left.preimage_mono h')) x :=
  ConcreteCategory.congr_hom (Scheme.Hom.appLE_comp_appLE g.left f.left U V V' h' h) x

variable {ι : Type w} {W : ι → X.left.Opens}

/-- A primitive on `O` of a family of functions on the double intersections of a cover. -/
def IsPrimitive (c : ∀ i j, Γ(X.left, W i ⊓ W j)) (O : X.left.Opens)
    (b : ∀ i, Γ(X.left, O ⊓ W i)) : Prop :=
  ∀ i j (V : X.left.Opens) (hO : V ≤ O) (hi : V ≤ W i) (hj : V ≤ W j),
    restrictSections X (le_inf hO hj) (b j) - restrictSections X (le_inf hO hi) (b i) =
      restrictSections X (le_inf hi hj) (c i j)

variable {c : ∀ i j, Γ(X.left, W i ⊓ W j)}

/-- A primitive restricts to smaller opens. -/
theorem IsPrimitive.mono {O O' : X.left.Opens} {b : ∀ i, Γ(X.left, O ⊓ W i)}
    (hb : IsPrimitive c O b) (h : O' ≤ O) :
    IsPrimitive c O' fun i => restrictSections X (inf_le_inf_right (W i) h) (b i) := by
  intro i j V hO hi hj
  rw [restrictSections_restrictSections, restrictSections_restrictSections]
  exact hb i j V (hO.trans h) hi hj

/-- Adding a function gives a primitive. -/
theorem IsPrimitive.add {O : X.left.Opens} {b : ∀ i, Γ(X.left, O ⊓ W i)}
    (hb : IsPrimitive c O b) (θ : Γ(X.left, O)) :
    IsPrimitive c O fun i => b i + restrictSections X inf_le_left θ := by
  intro i j V hO hi hj
  rw [map_add, map_add, restrictSections_restrictSections, restrictSections_restrictSections,
    ← hb i j V hO hi hj]
  ring

/-- A primitive pulls back along a morphism. -/
theorem IsPrimitive.pullback {O : X.left.Opens} {b : ∀ i, Γ(X.left, O ⊓ W i)}
    (hb : IsPrimitive c O b) (g : X' ⟶ X) {O' : X'.left.Opens} (h : O' ≤ g.left ⁻¹ᵁ O) :
    IsPrimitive (W := fun i => g.left ⁻¹ᵁ W i) (fun i j => pullSection g le_rfl (c i j)) O'
      fun i => pullSection g (inf_le_inf_right (g.left ⁻¹ᵁ W i) h) (b i) := by
  intro i j V hO hi hj
  have hV : V ≤ g.left ⁻¹ᵁ (O ⊓ (W i ⊓ W j)) := le_inf (hO.trans h) (le_inf hi hj)
  refine Eq.trans ?_ (restrictSections_pullSection g _ _ hV inf_le_right _).symm
  rw [restrictSections_pullSection g _ _ hV (inf_le_inf_left O inf_le_right),
    restrictSections_pullSection g _ _ hV (inf_le_inf_left O inf_le_left), ← map_sub,
    hb i j _ inf_le_left (inf_le_right.trans inf_le_left) (inf_le_right.trans inf_le_right)]

/-- Two primitives differ by a unique function on an open covered by the family. -/
theorem IsPrimitive.existsUnique_sub [Small.{u} ι] {O : X.left.Opens} (hW : O ≤ ⨆ i, W i)
    {b b' : ∀ i, Γ(X.left, O ⊓ W i)} (hb : IsPrimitive c O b) (hb' : IsPrimitive c O b') :
    ∃! θ : Γ(X.left, O), ∀ i, restrictSections X inf_le_left θ = b i - b' i := by
  refine X.left.sheaf.existsUnique_gluing' (fun i => O ⊓ W i) O (fun i => homOfLE inf_le_left)
    (fun x hx => ?_) (fun i => b i - b' i) fun i j => ?_
  · obtain ⟨i, hi⟩ := Opens.mem_iSup.1 (hW hx)
    exact Opens.mem_iSup.2 ⟨i, hx, hi⟩
  · change restrictSections X inf_le_left (b i - b' i) = restrictSections X inf_le_right (b j - b' j)
    have h1 := hb i j ((O ⊓ W i) ⊓ (O ⊓ W j)) (inf_le_left.trans inf_le_left)
      (inf_le_left.trans inf_le_right) (inf_le_right.trans inf_le_right)
    have h2 := hb' i j ((O ⊓ W i) ⊓ (O ⊓ W j)) (inf_le_left.trans inf_le_left)
      (inf_le_left.trans inf_le_right) (inf_le_right.trans inf_le_right)
    rw [map_sub, map_sub]
    linear_combination h2 - h1

/-- Primitives agreeing on overlaps glue. -/
theorem IsPrimitive.exists_glue {κ : Type*} [Small.{u} κ] {O : κ → X.left.Opens}
    {U : X.left.Opens} (hOU : ∀ a, O a ≤ U) (hU : U ≤ ⨆ a, O a)
    {b : ∀ a i, Γ(X.left, O a ⊓ W i)} (hb : ∀ a, IsPrimitive c (O a) (b a))
    (heq : ∀ a a' i (V : X.left.Opens) (ha : V ≤ O a) (ha' : V ≤ O a') (hi : V ≤ W i),
      restrictSections X (le_inf ha hi) (b a i) = restrictSections X (le_inf ha' hi) (b a' i)) :
    ∃ B : ∀ i, Γ(X.left, U ⊓ W i), IsPrimitive c U B := by
  have hex : ∀ i, ∃ B : Γ(X.left, U ⊓ W i), ∀ a,
      restrictSections X (inf_le_inf_right (W i) (hOU a)) B = b a i := fun i => by
    refine (X.left.sheaf.existsUnique_gluing' (fun a => O a ⊓ W i) (U ⊓ W i)
      (fun a => homOfLE (inf_le_inf_right (W i) (hOU a))) (fun x hx => ?_) (fun a => b a i)
      fun a a' => ?_).exists
    · obtain ⟨a, ha⟩ := Opens.mem_iSup.1 (hU hx.1)
      exact Opens.mem_iSup.2 ⟨a, ha, hx.2⟩
    · exact heq a a' i _ (inf_le_left.trans inf_le_left) (inf_le_right.trans inf_le_left)
        (inf_le_left.trans inf_le_right)
  choose B hB using hex
  refine ⟨B, fun i j V hO hi hj => ?_⟩
  refine X.left.sheaf.eq_of_locally_eq' (fun a => O a ⊓ V) V (fun a => homOfLE inf_le_right)
    (fun x hx => ?_) _ _ fun a => ?_
  · obtain ⟨a, ha⟩ := Opens.mem_iSup.1 (hU (hO hx))
    exact Opens.mem_iSup.2 ⟨a, ha, hx⟩
  · change restrictSections X inf_le_right _ = restrictSections X inf_le_right _
    have hBa : ∀ l (h : O a ⊓ V ≤ U ⊓ W l) (h' : O a ⊓ V ≤ O a ⊓ W l),
        restrictSections X h (B l) = restrictSections X h' (b a l) := fun l h h' => by
      rw [← hB l a, restrictSections_restrictSections]
    rw [map_sub, restrictSections_restrictSections, restrictSections_restrictSections,
      restrictSections_restrictSections, hBa j _ (le_inf inf_le_left (inf_le_right.trans hj)),
      hBa i _ (le_inf inf_le_left (inf_le_right.trans hi))]
    exact hb a i j _ inf_le_left (inf_le_right.trans hi) (inf_le_right.trans hj)

end ClassicalLanglands

end
