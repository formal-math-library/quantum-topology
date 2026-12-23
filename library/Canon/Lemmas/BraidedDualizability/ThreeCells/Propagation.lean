/-
Adjointability spreads from the endomorphisms of an object to the 1-morphisms out of it and
into it.
-/
import Canon.Lemmas.BraidedDualizability.ThreeCells.BinaryAdjoint
import Canon.Lemmas.BraidedDualizability.ThreeCells.BraidedRigid
import Mathlib.CategoryTheory.Bicategory.End

/-!
# Propagation of adjoints in linear bicategories

`IsBinaryAdjunction η ε` collects properties of a unit and a counit that involve composites of
two 1-morphisms only, so that they pass between bicategories with the same composition functors.
If every endomorphism of `a` is a right adjoint and `f : a ⟶ b` has finite-dimensional
endomorphisms, binary data make `f` a left adjoint; the same holds with `b` in place of `a`. In
a braided category `a ⟶ a` of bounded growth binary data make an object a left adjoint, and a
1-morphism is a right adjoint if a unit with binary data comes from a left adjoint.
-/

namespace BraidedDualizability.ThreeCells

open CategoryTheory Bicategory Category

universe w v u

variable {B : Type u} [Bicategory.{w, v} B] [∀ a b : B, Preadditive (a ⟶ b)] {a b : B}
  {f : a ⟶ b} {g : b ⟶ a}

/-- The properties of a unit and a counit of an adjunction that only involve binary composites. -/
structure IsBinaryAdjunction (η : 𝟙 a ⟶ f ≫ g) (ε : g ≫ f ⟶ 𝟙 b) : Prop where
  /-- Morphisms out of `f` are those of the unit into composites with `g`. -/
  unit_right : ∀ f' : a ⟶ b, Function.Bijective fun j : f ⟶ f' => η ≫ j ▷ g
  /-- Morphisms out of `g` are those of the unit into composites with `f`. -/
  unit_left : ∀ g' : b ⟶ a, Function.Bijective fun j : g ⟶ g' => η ≫ f ◁ j
  /-- Morphisms into `f` are those of composites with `g` into the counit. -/
  counit_left : ∀ f' : a ⟶ b, Function.Surjective fun j : f' ⟶ f => g ◁ j ≫ ε
  /-- Whiskering the counit detects zero. -/
  counit_detect : ∀ e : f ⟶ f, f ◁ (g ◁ e ≫ ε) = 0 → e = 0
  /-- Whiskering the unit detects zero. -/
  unit_detect : ∀ e : f ⟶ f, (η ≫ e ▷ g) ▷ f = 0 → e = 0

omit [∀ a b : B, Preadditive (a ⟶ b)] in
/-- Isomorphic 1-morphisms have the same left adjoints. -/
theorem isRightAdjoint_of_iso {g' : b ⟶ a} (e : g ≅ g') [IsRightAdjoint g] :
    IsRightAdjoint g' := by
  let adj := Adjunction.ofIsRightAdjoint g
  refine IsRightAdjoint.mk (f := leftAdjoint g)
    { unit := adj.unit ≫ leftAdjoint g ◁ e.hom
      counit := e.inv ▷ leftAdjoint g ≫ adj.counit
      left_triangle := ?_, right_triangle := ?_ }
  · calc _ = adj.unit ▷ leftAdjoint g ⊗≫
          leftAdjoint g ◁ ((e.hom ≫ e.inv) ▷ leftAdjoint g ≫ adj.counit) := by
          simp only [leftZigzag]; bicategory
      _ = leftZigzag adj.unit adj.counit := by rw [e.hom_inv_id]; bicategory
      _ = _ := adj.left_triangle
  · calc _ = 𝟙 _ ⊗≫ g' ◁ adj.unit ⊗≫
          ((g' ≫ leftAdjoint g) ◁ e.hom ≫ (e.inv ▷ leftAdjoint g ≫ adj.counit) ▷ g') ⊗≫
            𝟙 _ := by
          simp only [rightZigzag]; bicategory
      _ = 𝟙 _ ⊗≫ (g' ◁ adj.unit ≫ e.inv ▷ (leftAdjoint g ≫ g)) ⊗≫
          adj.counit ▷ g ⊗≫ e.hom ⊗≫ 𝟙 _ := by
          rw [whisker_exchange]; bicategory
      _ = 𝟙 _ ⊗≫ e.inv ⊗≫ rightZigzag adj.unit adj.counit ⊗≫ e.hom ⊗≫ 𝟙 _ := by
          rw [whisker_exchange]; simp only [rightZigzag]; bicategory
      _ = 𝟙 _ ⊗≫ (e.inv ≫ e.hom) ⊗≫ 𝟙 _ := by rw [adj.right_triangle]; bicategory
      _ = _ := by rw [e.inv_hom_id]; bicategory

omit [∀ a b : B, Preadditive (a ⟶ b)] in
/-- A 1-morphism with binary unit data as right 1-morphism of a left adjoint is a right
adjoint. -/
theorem isRightAdjoint_of_unit (η : 𝟙 a ⟶ f ≫ g)
    (hη : ∀ g' : b ⟶ a, Function.Bijective fun j : g ⟶ g' => η ≫ f ◁ j) [IsLeftAdjoint f] :
    IsRightAdjoint g := by
  obtain ⟨e⟩ := nonempty_iso_of_unit η hη (Adjunction.ofIsLeftAdjoint f)
  have := IsRightAdjoint.mk (Adjunction.ofIsLeftAdjoint f)
  exact isRightAdjoint_of_iso e

variable {k : Type*} [Field k] [∀ a b : B, Linear k (a ⟶ b)]

/-- Out of an object all of whose endomorphisms are right adjoints, binary data give right
adjoints. -/
theorem isLeftAdjoint_of_source
    (hwl : ∀ {a b c : B} (f : a ⟶ b) (g h : b ⟶ c), f ◁ (0 : g ⟶ h) = 0)
    (ha : ∀ A : a ⟶ a, IsRightAdjoint A) {η : 𝟙 a ⟶ f ≫ g} {ε : g ≫ f ⟶ 𝟙 b}
    (h : IsBinaryAdjunction η ε) [FiniteDimensional k (f ⟶ f)] : IsLeftAdjoint f := by
  have := ha (f ≫ g)
  obtain ⟨j, hj⟩ := exists_whiskerLeft_counit_factor η ε (fun f' => (h.unit_right f').2)
  have hz : IsIso (zigzag η ε) := by
    refine isIso_of_left_regular (k := k) _ fun e he => h.counit_detect e ?_
    have h0 : ((f ≫ g) ◁ e) ≫ (α_ f g f).hom ≫ f ◁ ε ≫ (ρ_ f).hom = 0 := by
      rw [hj, ← assoc, ← Bicategory.whiskerLeft_comp, he, hwl, Limits.zero_comp]
    rw [← cancel_epi (α_ f g f).hom, ← cancel_mono (ρ_ f).hom, Limits.comp_zero,
      Limits.zero_comp, ← h0]
    simp
  exact isLeftAdjoint_of_isIso_zigzag η ε (h.unit_left g).1

/-- Into an object all of whose endomorphisms are right adjoints, binary data give right
adjoints. -/
theorem isLeftAdjoint_of_target
    (hwr : ∀ {a b c : B} (f g : a ⟶ b) (h : b ⟶ c), (0 : f ⟶ g) ▷ h = 0)
    (hb : ∀ A : b ⟶ b, IsRightAdjoint A) {η : 𝟙 a ⟶ f ≫ g} {ε : g ≫ f ⟶ 𝟙 b}
    (h : IsBinaryAdjunction η ε) [FiniteDimensional k (f ⟶ f)] : IsLeftAdjoint f := by
  have := hb (g ≫ f)
  obtain ⟨j, hj⟩ := exists_whiskerRight_unit_factor η ε h.counit_left
  have hz : IsIso (zigzag η ε) := by
    refine isIso_of_right_regular (k := k) _ fun e he => h.unit_detect e ?_
    have h0 : ((λ_ f).inv ≫ η ▷ f ≫ (α_ f g f).hom) ≫ e ▷ (g ≫ f) = 0 := by
      rw [hj, assoc, ← Bicategory.comp_whiskerRight, he, hwr, Limits.comp_zero]
    rw [← cancel_epi (λ_ f).inv, ← cancel_mono (α_ f g f).hom, Limits.comp_zero,
      Limits.zero_comp, ← h0]
    simp
  exact isLeftAdjoint_of_isIso_zigzag η ε (h.unit_left g).1

/-- In a braided category of endomorphisms of bounded growth, binary data give right adjoints. -/
theorem isLeftAdjoint_of_braided [BraidedCategory (a ⟶ a)] [MonoidalPreadditive (a ⟶ a)]
    {x G : a ⟶ a} {η : 𝟙 a ⟶ x ≫ G} {ε : G ≫ x ⟶ 𝟙 a} (h : IsBinaryAdjunction η ε)
    [FiniteDimensional k (x ⟶ x)] (hreg : ∀ φ : G ≫ x ⟶ 𝟙 a, ∃ s, φ ≫ s ≫ φ = φ)
    (F : (a ⟶ a) ⥤ ModuleCat k) [F.Additive] [F.Faithful]
    [∀ Z, FiniteDimensional k (F.obj Z)] (c : ℕ)
    (hc : ∀ (Z : a ⟶ a) (e : Z ⟶ Z), e ≫ e = e →
      Module.finrank k (LinearMap.range (F.map (G ◁ x ◁ e)).hom) ≤
        c * Module.finrank k (LinearMap.range (F.map e).hom)) :
    IsLeftAdjoint x := by
  have hz : IsIso (zigzag η ε) :=
    isIso_zigzag_of_bounded_growth (C := (a ⟶ a)) (x := x) (G := G)
      (fun φ => (h.unit_right x).2 φ) hreg h.counit_detect F c hc
  exact isLeftAdjoint_of_isIso_zigzag η ε (h.unit_left G).1

end BraidedDualizability.ThreeCells
