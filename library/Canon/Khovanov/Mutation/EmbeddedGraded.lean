/-
The quantum grading on Wehrli's category of decorated cobordisms.
-/
import Canon.AlgebraicTopology.EulerCharacteristic
import Canon.Khovanov.Mutation
import Canon.Khovanov.Mutation.Embedded
import Canon.Lemmas.ComparisonTheorems.WehrliEmbedded.EulerMeasureCurve
import Canon.Lemmas.ComparisonTheorems.WehrliEmbedded.EulerMeasureStack
import Mathlib.CategoryTheory.Category.Cat

/-!
# Quantum gradings for embedded decorated cobordisms

An object of the graded category is a curve in the disc together with an integer.  A decorated
cobordism from `(O₁, n₁)` to `(O₂, n₂)` has a quantum degree, made from its Euler characteristic,
its dots and the difference of the two integers.  The degree of a stack is the sum of the degrees,
and the identity has degree zero.  So the sums of decorated cobordisms of degree zero are the
morphisms of a category.

## Main definitions

* `ComparisonTheorems.WehrliEmbedded.DecoratedCobordism.degree`: the quantum degree.
* `ComparisonTheorems.WehrliEmbedded.EmbeddedShiftedEll P`: the graded category.
* `ComparisonTheorems.WehrliEmbedded.IsRestriction`: a functor between the graded categories is the
  restriction of a functor between the categories without gradings.

## Main results

* `DecoratedCobordism.degree_id`, `DecoratedCobordism.degree_comp`: the degree is additive.
-/

open Set CategoryTheory AlgebraicTopology BarNatan BarNatan.CylinderCobordism KhovanovB.Wehrli

noncomputable section

namespace ComparisonTheorems.WehrliEmbedded

variable {P : Set ℂ}

namespace DecoratedCobordism

variable {O₁ O₂ O₃ : Set ℂ}

/-- The Euler measure `e(S)`: the Euler characteristic of the surface minus half the number of the
boundary points `P`. -/
def eulerMeasure (S : DecoratedCobordism P O₁ O₂) : ℚ :=
  eulerCharacteristic S.surface - P.ncard / 2

/-- The quantum degree `e(S) - 2 d(S) + n₂ - n₁` of a decorated cobordism `S` from `(O₁, n₁)` to
`(O₂, n₂)`, where `e(S)` is the Euler measure and `d(S)` the number of dots. -/
def degree (S : DecoratedCobordism P O₁ O₂) (n₁ n₂ : ℤ) : ℚ :=
  S.eulerMeasure - 2 * S.dots.ncard + n₂ - n₁

/-- The Euler measure of the curtain over a curve is zero. -/
theorem eulerMeasure_id (h : IsSmoothing P O₁) : (DecoratedCobordism.id h).eulerMeasure = 0 := by
  obtain ⟨N, hN⟩ := exists_isHomologyFinite_of_isSmoothing h
  have := (convex_Icc (0 : ℝ) 1).contractibleSpace ⟨0, by simp⟩
  have h1 : eulerCharacteristic (DecoratedCobordism.id h).surface = eulerCharacteristic O₁ :=
    (eulerCharacteristic_eq_of_homeomorph (Homeomorph.Set.prod O₁ (Icc (0 : ℝ) 1))).trans
      (hN.prod_of_contractibleSpace (Y := Icc (0 : ℝ) 1)).2
  have h2 : (2 : ℚ) * eulerCharacteristic O₁ = P.ncard := by
    exact_mod_cast two_mul_eulerCharacteristic h
  rw [eulerMeasure, h1]
  linarith

/-- The Euler measure of a stack is the sum of the Euler measures. -/
theorem eulerMeasure_comp (S : DecoratedCobordism P O₁ O₂) (T : DecoratedCobordism P O₂ O₃) :
    (S.comp T).eulerMeasure = S.eulerMeasure + T.eulerMeasure := by
  have h1 : (eulerCharacteristic (S.comp T).surface : ℚ) =
      eulerCharacteristic T.surface + eulerCharacteristic S.surface - eulerCharacteristic O₂ := by
    exact_mod_cast
      eulerCharacteristic_stack T.isCobordism T.isVertical S.isCobordism S.isVertical
  have h2 : (2 : ℚ) * eulerCharacteristic O₂ = P.ncard := by
    exact_mod_cast two_mul_eulerCharacteristic T.isCobordism.1
  unfold eulerMeasure
  linarith

/-- The number of dots on a stack is the sum of the numbers of dots. -/
theorem ncard_dots_comp (S : DecoratedCobordism P O₁ O₂) (T : DecoratedCobordism P O₂ O₃) :
    (S.comp T).dots.ncard = S.dots.ncard + T.dots.ncard := by
  have hS : Function.Injective fun p : ℂ × ℝ => (p.1, p.2 / 2) := fun p q h => by
    rw [Prod.mk.injEq] at h
    exact Prod.ext h.1 (by linarith [h.2])
  have hT : Function.Injective fun p : ℂ × ℝ => (p.1, (p.2 + 1) / 2) := fun p q h => by
    rw [Prod.mk.injEq] at h
    exact Prod.ext h.1 (by linarith [h.2])
  have h : (S.comp T).dots = (fun p : ℂ × ℝ => (p.1, p.2 / 2)) '' S.dots ∪
      (fun p : ℂ × ℝ => (p.1, (p.2 + 1) / 2)) '' T.dots := EmbeddedCob3.stack_eq_union _ _
  rw [h, ncard_union_eq ?_ (S.finite_dots.image _) (T.finite_dots.image _),
    ncard_image_of_injective _ hS, ncard_image_of_injective _ hT]
  rw [disjoint_left]
  rintro _ ⟨p, hp, rfl⟩ ⟨q, hq, h⟩
  have h1 := (S.dots_subset hp).2
  have h2 := (T.dots_subset hq).2
  rw [interior_solidCylinder] at h1 h2
  have h3 : (q.2 + 1) / 2 = p.2 / 2 := congrArg Prod.snd h
  linarith [h1.2.2, h2.2.1]

/-- The curtain over a curve has degree zero. -/
theorem degree_id (h : IsSmoothing P O₁) (n : ℤ) : (DecoratedCobordism.id h).degree n n = 0 := by
  have h1 : (DecoratedCobordism.id h).dots = ∅ := rfl
  rw [degree, eulerMeasure_id, h1, ncard_empty]
  simp

/-- The degree of a stack is the sum of the degrees. -/
theorem degree_comp (S : DecoratedCobordism P O₁ O₂) (T : DecoratedCobordism P O₂ O₃)
    (n₁ n₂ n₃ : ℤ) : (S.comp T).degree n₁ n₃ = S.degree n₁ n₂ + T.degree n₂ n₃ := by
  simp only [degree, eulerMeasure_comp, ncard_dots_comp, Nat.cast_add]
  ring

end DecoratedCobordism

namespace EmbeddedShiftedEll

/-- The pairs `(O, n)` of a curve `O` and an integer `n`. -/
def Obj (P : Set ℂ) : Type :=
  EmbeddedCobEll P × ℤ

/-- The sums of decorated cobordisms from `O₁` to `O₂` each of which has degree zero as a cobordism
from `(O₁, n₁)` to `(O₂, n₂)`. -/
def Hom (X Y : Obj P) : Submodule (ZMod 2) (X.1 ⟶ Y.1) :=
  Submodule.span (ZMod 2) {f | ∃ S : DecoratedCobordism P X.1.curve Y.1.curve,
    S.degree X.2 Y.2 = 0 ∧ f = EmbeddedCobEll.homMk S}

/-- The cylinder over a curve has degree zero. -/
theorem id_mem_hom (X : Obj P) : 𝟙 X.1 ∈ Hom X X :=
  Submodule.subset_span ⟨_, DecoratedCobordism.degree_id X.1.isSmoothing_curve X.2,
    (EmbeddedCobEll.homMk_id X.1).symm⟩

/-- Degree zero is kept when cobordisms are stacked. -/
theorem comp_mem_hom {X Y Z : Obj P} {f : X.1 ⟶ Y.1} {g : Y.1 ⟶ Z.1} (hf : f ∈ Hom X Y)
    (hg : g ∈ Hom Y Z) : f ≫ g ∈ Hom X Z := by
  induction hf using Submodule.span_induction with
  | mem f hf =>
    obtain ⟨S, hS, rfl⟩ := hf
    induction hg using Submodule.span_induction with
    | mem g hg =>
      obtain ⟨T, hT, rfl⟩ := hg
      refine Submodule.subset_span ⟨S.comp T, ?_, EmbeddedCobEll.homMk_comp S T⟩
      rw [S.degree_comp T X.2 Y.2 Z.2, hS, hT, add_zero]
    | zero => simp
    | add g h _ _ hg hh => simpa only [Preadditive.comp_add] using add_mem hg hh
    | smul c g _ hg => simpa only [Linear.comp_smul] using Submodule.smul_mem _ c hg
  | zero => simp
  | add f h _ _ hf hh => simpa only [Preadditive.add_comp] using add_mem hf hh
  | smul c f _ hf => simpa only [Linear.smul_comp] using Submodule.smul_mem _ c hf

/-- Sums of decorated cobordisms of degree zero are composed by stacking. -/
instance instCategory (P : Set ℂ) : Category.{0} (Obj P) where
  Hom X Y := Hom X Y
  id X := ⟨𝟙 X.1, id_mem_hom X⟩
  comp f g := ⟨f.1 ≫ g.1, comp_mem_hom f.2 g.2⟩
  id_comp _ := Subtype.ext (Category.id_comp _)
  comp_id _ := Subtype.ext (Category.comp_id _)
  assoc _ _ _ := Subtype.ext (Category.assoc _ _ _)

end EmbeddedShiftedEll

/-- **Wehrli's category with quantum gradings**, for a finite set `P` of points of the unit circle.
The objects are the pairs `(O, n)` of a curve `O` in the closed unit disc, properly embedded with
boundary `P`, and an integer `n`.  The morphisms from `(O₁, n₁)` to `(O₂, n₂)` are the sums of
decorated cobordisms `S` from `O₁` to `O₂` with `e(S) - 2 d(S) + n₂ - n₁ = 0`, modulo the three
local relations.  Here `e(S)` is the Euler characteristic of the surface minus half the number of
points of `P`, and `d(S)` is the number of dots.

See more: wehrli-mutation-invariance-khovanov p.6
Convention: `U` is the closed unit disc of `ℂ`; surfaces, isotopies and the local relations are those of `EmbeddedCobEll`; a morphism of degree zero is a sum of decorated cobordisms each of which has degree zero. -/
abbrev EmbeddedShiftedEll (P : Set ℂ) : Cat.{0, 0} :=
  ⟨EmbeddedShiftedEll.Obj P, EmbeddedShiftedEll.instCategory P⟩

namespace EmbeddedShiftedEll

instance instPreadditive : Preadditive (EmbeddedShiftedEll P) where
  homGroup X Y := inferInstanceAs (AddCommGroup (Hom X Y))
  add_comp _ _ _ _ _ _ := Subtype.ext (Preadditive.add_comp _ _ _ _ _ _)
  comp_add _ _ _ _ _ _ := Subtype.ext (Preadditive.comp_add _ _ _ _ _ _)

instance instLinear : Linear (ZMod 2) (EmbeddedShiftedEll P) where
  homModule X Y := inferInstanceAs (Module (ZMod 2) (Hom X Y))
  smul_comp _ _ _ _ _ _ := Subtype.ext (Linear.smul_comp _ _ _ _ _ _)
  comp_smul _ _ _ _ _ _ := Subtype.ext (Linear.comp_smul _ _ _ _ _ _)

/-- The functor that forgets the integers. -/
def forget (P : Set ℂ) : EmbeddedShiftedEll P ⥤ EmbeddedCobEll P where
  obj X := X.1
  map f := f.1

end EmbeddedShiftedEll

/-- The functor `G` between the graded categories is the **restriction** of the functor `F` to the
morphisms of degree zero: on curves and on morphisms of degree zero it is `F`, and it keeps the
integers.

See more: standard textbooks -/
def IsRestriction {k : ℕ} (F : EmbeddedCobEll P ⥤ CobEll k)
    (G : EmbeddedShiftedEll P ⥤ ShiftedEll k) : Prop :=
  G ⋙ ShiftedEll.forget k = EmbeddedShiftedEll.forget P ⋙ F ∧ ∀ X, (G.obj X).shift = X.2

end ComparisonTheorems.WehrliEmbedded
