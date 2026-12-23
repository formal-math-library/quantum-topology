/-
Tests of Gray operations with duals: an indiscrete Gray category with duals, one with even and odd
2-morphisms in which the Z is not straight, coloured lines on which each axiom of folds and
triangulators can fail alone, the braided case, strict functors that preserve duals, and operations
with a wrong dual, triangulator, evaluation or coevaluation.
-/
import Canon.DefectTQFT.Gray.DualOperations
import Canon.DefectTQFT.Gray.Operations.Sanity
import Canon.Lemmas.DefectTQFT.Gray.IndiscreteModel
import Canon.Lemmas.DefectTQFT.Gray.SuperLineModel
import Canon.Lemmas.FurtherTheory.Gray.FunctorCells
import Canon.Lemmas.FurtherTheory.Gray.OneMorphism
import Canon.Models.FurtherTheory.Gray.BraidedLines
import Mathlib.Algebra.Field.Rat
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Star.Free
import Mathlib.CategoryTheory.Bicategory.End
import Mathlib.CategoryTheory.Monoidal.Braided.Basic
import Mathlib.CategoryTheory.Monoidal.Rigid.Basic
import Mathlib.Data.ZMod.Basic

/-!
# Tests of Gray operations with duals
-/

namespace DefectTQFT.DualOperationsSanity

open CategoryTheory Bicategory FurtherTheory.GrayComparison FurtherNotions.GrayDuals

universe w v u u₀

variable (k : Type w) [Field k] (A : Type v) [AddCommGroup A]

/-- Operations on one object, the elements of `A` as 1-morphisms, one 2-morphism between any two
and the scalars as 3-morphisms, with a chosen involution `s` as dual and chosen scalars for the
evaluations, the coevaluations and the triangulators. -/
noncomputable def scalarOperations (s : A → A) (hs : Function.Involutive s) (e c t : k) :
    GrayDualOperations.{w, 0, v, 0} k False where
  Obj := PUnit.{1}
  Hom₁ _ _ := IndiscreteGray.Hom₁ k A
  Hom₂ _ _ := IndiscreteGray.Arrow k A
  Hom₃ _ _ := k
  id₁ _ := ⟨0⟩
  comp₁ f g := ⟨f.val + g.val⟩
  id₂ _ := ⟨⟩
  comp₂ _ _ := ⟨⟩
  box₂ _ _ := ⟨⟩
  id₃ _ := (1 : k)
  comp₃ := LinearMap.mul k k
  hcomp₃ := LinearMap.mul k k
  box₃ := LinearMap.mul k k
  tensorator _ _ := (1 : k)
  sharp f := ⟨s f.val⟩
  dagger _ := ⟨⟩
  ev _ := e
  coev _ := c
  fold _ := ⟨⟩
  zorro _ := ⟨⟩
  straight _ := ⟨⟩
  zorro_eq f := ⟨congrArg IndiscreteGray.Hom₁.mk (hs f.val),
    congrArg IndiscreteGray.Hom₁.mk (add_assoc _ _ _).symm, rfl⟩
  straight_eq f := ⟨congrArg IndiscreteGray.Hom₁.mk (add_zero f.val).symm,
    congrArg IndiscreteGray.Hom₁.mk (zero_add f.val).symm, rfl⟩
  triangulator _ := t

/-- The first half of the Z: beside `f` its fold opens, so that `f` alone leads to `f` followed by
its dual and `f` again. -/
theorem fold_beside (O : GrayDualOperations.{0, 0, 0, 0} ℚ False) {a b : O.Obj} (f : O.Hom₁ a b) :
    Nonempty (O.Hom₂ (O.comp₁ f (O.id₁ b)) (O.comp₁ f (O.comp₁ (O.sharp f) f))) :=
  ⟨O.box₂ (O.id₂ f) (O.fold f)⟩

/-- The cells of the operations need not be equal to those of a linear Gray category with duals: it
is enough that they correspond to them. -/
theorem isLinearGrayCategoryWithDuals_iff_comparison {k : Type*} [Field k]
    {O : GrayDualOperations.{w, v, u, u₀} k False} :
    O.IsLinearGrayCategoryWithDuals ↔ Nonempty (Comparison O) :=
  ⟨fun ⟨T, h⟩ => ⟨h ▸ FurtherNotions.GrayDuals.self T⟩, fun ⟨R⟩ =>
    have : Fact O.toGrayOperations.IsCoherent :=
      ⟨FurtherTheory.GrayRealisation.isCoherent R.toRealisation⟩
    (FurtherTheory.GrayDuals.hasTriangulatorLaws R).isLinearGrayCategoryWithDuals⟩

/-- With the negative as dual and all scalars `1` they form a linear Gray category with duals. -/
theorem isLinearGrayCategoryWithDuals_scalarOperations :
    (scalarOperations k A Neg.neg neg_neg 1 1 1).IsLinearGrayCategoryWithDuals :=
  isLinearGrayCategoryWithDuals_iff_comparison.2
  ⟨{ G := IndiscreteGray.gray k A
     e₀ := Equiv.refl _
     e₁ := Equiv.refl _
     e₂ := Equiv.refl _
     e₃ := LinearEquiv.refl k k
     map_id₁ := fun _ => rfl
     map_comp₁ := fun _ _ => rfl
     map_id₂ := fun _ => rfl
     map_comp₂ := fun _ _ => rfl
     map_box₂ := fun _ _ => heq_of_eq rfl
     map_id₃ := fun _ => rfl
     map_comp₃ := fun _ _ => rfl
     map_hcomp₃ := fun _ _ => heq_of_eq rfl
     map_box₃ := fun φ ψ => heq_of_eq
       (congrArg₂ (fun x y : k => x * y) (@mul_one k _ φ).symm (@one_mul k _ ψ).symm)
     map_tensorator := fun _ _ => heq_of_eq (by
       refine Eq.trans (b := (1 : k)) rfl (Eq.symm ?_)
       repeat' first | exact rfl | refine (congrArg₂ (· * ·) ?_ ?_).trans (mul_one 1))
     duals := IndiscreteGray.duals k A
     map_sharp := fun _ => rfl
     map_dagger := fun _ => rfl
     map_ev := fun _ => heq_of_eq rfl
     map_coev := fun _ => heq_of_eq rfl
     map_fold := fun _ => heq_of_eq rfl
     map_zorro := fun _ => heq_of_eq rfl
     map_straight := fun _ => heq_of_eq rfl
     map_triangulator := fun _ => heq_of_eq rfl }⟩

variable {k}

/-- In a linear Gray category a counit or a unit that vanishes makes the identity of the adjoint
vanish. -/
theorem id_eq_zero_of_adjunction {H : GrayCategory.{w, v, u, u₀}}
    [∀ a b (f g : H.Hom a b), Preadditive (f ⟶ g)]
    [∀ a b (f g : H.Hom a b), Linear k (f ⟶ g)] (hH : H.IsLinear k) {a b : H.Obj}
    {f g : H.Hom a b} {l : f ⟶ g} {r : g ⟶ f} (A : l ⊣ r)
    (h : A.unit = 0 ∨ A.counit = 0) : 𝟙 l = 0 := by
  have hz : leftZigzag A.unit A.counit = 0 := by
    rcases h with h | h
    · rw [leftZigzag, h, show (0 : 𝟙 f ⟶ l ≫ r) ▷ l = 0 from
        (hH.whiskerRight _ _ l).map_zero]
      simp [bicategoricalComp]
    · rw [leftZigzag, h, show l ◁ (0 : r ≫ l ⟶ 𝟙 g) = 0 from
        (hH.whiskerLeft l _ _).map_zero]
      simp [bicategoricalComp]
  have h₁ : (λ_ l).hom ≫ (ρ_ l).inv = 0 := A.left_triangle.symm.trans hz
  calc 𝟙 l = (λ_ l).inv ≫ ((λ_ l).hom ≫ (ρ_ l).inv) ≫ (ρ_ l).hom := by simp
    _ = 0 := by simp [h₁]

/-- In a linear Gray category with duals an evaluation or a coevaluation that vanishes makes an
identity vanish: zigzags are part of the claim. -/
theorem id₃_eq_zero_of_ev_eq_zero {O : GrayDualOperations.{w, v, u, u₀} k False}
    (h : O.IsLinearGrayCategoryWithDuals) {a b : O.Obj} {f g : O.Hom₁ a b} (X : O.Hom₂ f g)
    (h₀ : O.ev X = 0 ∨ O.coev X = 0) : O.id₃ (O.dagger X) = 0 := by
  obtain ⟨T, rfl⟩ := h
  have key {a b : T.G.Obj} {f g : T.G.Hom a b} (X : f ⟶ g) :=
    id_eq_zero_of_adjunction T.isLinear ((T.duals.pivotal a b).adj X)
  exact key X h₀.symm

/-- A zero evaluation does not give a Gray category with duals. -/
theorem not_isLinearGrayCategoryWithDuals_zero_ev :
    ¬ (scalarOperations k A Neg.neg neg_neg 0 1 1).IsLinearGrayCategoryWithDuals := fun h =>
  one_ne_zero (α := k) (id₃_eq_zero_of_ev_eq_zero h (a := PUnit.unit) (b := PUnit.unit)
    (f := ⟨0⟩) (g := ⟨0⟩) ⟨⟩ (Or.inl rfl))

/-- A zero coevaluation does not give a Gray category with duals either. -/
theorem not_isLinearGrayCategoryWithDuals_zero_coev :
    ¬ (scalarOperations k A Neg.neg neg_neg 1 0 1).IsLinearGrayCategoryWithDuals := fun h =>
  one_ne_zero (α := k) (id₃_eq_zero_of_ev_eq_zero h (a := PUnit.unit) (b := PUnit.unit)
    (f := ⟨0⟩) (g := ⟨0⟩) ⟨⟩ (Or.inr rfl))

/-- In a linear Gray category with duals the triangulator of an identity 1-morphism is an
identity. -/
theorem triangulator_unit {O : GrayDualOperations.{w, v, u, u₀} k False}
    (h : O.IsLinearGrayCategoryWithDuals) (a : O.Obj) :
    HEq (O.triangulator (O.id₁ a)) (O.id₃ (O.id₂ (O.id₁ a))) := by
  obtain ⟨T, rfl⟩ := h
  exact T.duals.triangulator_id a

/-- On the identity 1-morphism the triangulator must be the identity, so any other scalar
fails. -/
theorem not_isLinearGrayCategoryWithDuals_triangulator {t : k} (ht : t ≠ 1) :
    ¬ (scalarOperations k A Neg.neg neg_neg 1 1 t).IsLinearGrayCategoryWithDuals := fun h =>
  ht (eq_of_heq (triangulator_unit h PUnit.unit))

/-- In operations that form a Gray category with duals both duals are involutions, and sharp
reverses composition. -/
theorem duals_involutive {O : GrayDualOperations.{w, v, u, u₀} k False}
    (h : O.IsLinearGrayCategoryWithDuals) {a b c : O.Obj} (f : O.Hom₁ a b) (g : O.Hom₁ b c)
    {f' : O.Hom₁ a b} (X : O.Hom₂ f f') :
    O.sharp (O.sharp f) = f ∧ O.sharp (O.id₁ a) = O.id₁ a ∧
      O.sharp (O.comp₁ f g) = O.comp₁ (O.sharp g) (O.sharp f) ∧ O.dagger (O.dagger X) = X := by
  obtain ⟨T, rfl⟩ := h
  have key {a b : T.G.Obj} {f f' : T.G.Hom a b} (X : f ⟶ f') := (T.duals.pivotal a b).dual_dual X
  exact ⟨T.duals.sharp_sharp f, T.duals.sharp_id a, T.duals.sharp_comp f g, key X⟩

/-- An involution that does not fix the unit 1-morphism fails as dual, although folds of every
type exist. -/
theorem not_isLinearGrayCategoryWithDuals_shifted_sharp :
    ¬ (scalarOperations ℚ (ZMod 3) (fun x => 1 - x) (fun x => sub_sub_cancel 1 x) 1 1
      1).IsLinearGrayCategoryWithDuals := fun h => by
  have h₁ := congrArg IndiscreteGray.Hom₁.val
    (duals_involutive h (a := PUnit.unit) (b := PUnit.unit) (c := PUnit.unit)
      (⟨0⟩ : IndiscreteGray.Hom₁ ℚ (ZMod 3)) ⟨0⟩ (f' := ⟨0⟩) ⟨⟩).2.1
  exact absurd (show (1 : ZMod 3) - 0 = 0 from h₁) (by decide)

/-- Rewriting the source of a 3-morphism is composition with an identification. -/
theorem castSource_operations (T : GrayDualOperations.Realisation.{w, v, u, u₀} k) {a b : T.G.Obj}
    {f g : T.G.Hom a b} {X X' Y : f ⟶ g} (e : X = X') (φ : X ⟶ Y) :
    T.operations.toGrayOperations.castSource (a := a) (b := b) (f := f) (g := g) e φ =
      eqToHom e.symm ≫ φ := by
  subst e
  exact (Category.id_comp φ).symm

/-- In a linear Gray category with duals the coevaluation of a 2-morphism beside its dual, followed
by its evaluation beside its dual, is the identity of the dual. -/
theorem zigzag {O : GrayDualOperations.{w, v, u, u₀} k False} (h : O.IsLinearGrayCategoryWithDuals)
    {a b : O.Obj} {f g : O.Hom₁ a b} (X : O.Hom₂ f g)
    (e : O.comp₂ (O.dagger X) (O.comp₂ X (O.dagger X)) =
      O.comp₂ (O.comp₂ (O.dagger X) X) (O.dagger X)) :
    HEq (O.comp₃ (O.hcomp₃ (O.coev X) (O.id₃ (O.dagger X)))
        (O.toGrayOperations.castSource e (O.hcomp₃ (O.id₃ (O.dagger X)) (O.ev X))))
      (O.id₃ (O.dagger X)) := by
  obtain ⟨T, rfl⟩ := h
  have key {a b : T.G.Obj} {f g : T.G.Hom a b} {X : f ⟶ g} {l : g ⟶ f} (A : l ⊣ X)
      (e : l ≫ X ≫ l = (l ≫ X) ≫ l) :
      HEq ((A.unit ▷ l ≫ (l ≫ X) ◁ 𝟙 l) ≫ eqToHom e.symm ≫ 𝟙 l ▷ (X ≫ l) ≫ l ◁ A.counit)
        (𝟙 l) := by
    simp only [whiskerLeft_id, id_whiskerRight, Category.comp_id, Category.id_comp]
    rw [FurtherTheory.GrayDuals.left_zigzag A]
    exact (eqToHom_heq_id_dom _ _ _).trans (congr_arg_heq (fun W => 𝟙 W) (Strict.id_comp l))
  have key' {a b : T.G.Obj} {f g : T.G.Hom a b} (X : f ⟶ g) := key ((T.duals.pivotal a b).adj X)
  exact (heq_of_eq (congrArg _ (castSource_operations T e _))).trans (key' X e)

/-- An evaluation and a coevaluation that are not inverse in the zigzag fail, although neither
vanishes. -/
theorem not_isLinearGrayCategoryWithDuals_doubled :
    ¬ (scalarOperations ℚ A Neg.neg neg_neg 2 2 1).IsLinearGrayCategoryWithDuals := fun h => by
  have h := zigzag h (a := PUnit.unit) (b := PUnit.unit) (f := ⟨0⟩) (g := ⟨0⟩) ⟨⟩ rfl
  have h' : (2 : ℚ) * 1 * (1 * 2) = 1 := eq_of_heq h
  norm_num at h'

/-- Even and odd lines form a linear Gray category with duals in which exchanging two odd
2-morphisms is a sign, the evaluation and coevaluation of an odd one are `-1` and the Z of a
1-morphism is another 2-morphism than the straight one. -/
theorem isLinearGrayCategoryWithDuals_superLines :
    SuperLines.operations.IsLinearGrayCategoryWithDuals ∧
      SuperLines.operations.zorro (a := ()) (b := ()) (1 : ℤ) ≠
        SuperLines.operations.straight (a := ()) (b := ()) (1 : ℤ) :=
  ⟨SuperLines.isLinearGrayCategoryWithDuals_operations, (by decide : (1 : ℤ) + 1 ≠ 0)⟩

/-- The evaluation and coevaluation of an odd 2-morphism are `-1`, as is the exchange of two. -/
theorem superLines_signs :
    (SuperLines.operations.ev (a := ()) (b := ()) (f := (0 : ℤ)) (g := (0 : ℤ)) (1 : ℤ) :
        SuperLines.cells _ _).1 = -1 ∧
      (SuperLines.operations.coev (a := ()) (b := ()) (f := (0 : ℤ)) (g := (0 : ℤ)) (1 : ℤ) :
        SuperLines.cells _ _).1 = -1 ∧
      (SuperLines.operations.tensorator (a := ()) (b := ()) (c := ()) (f := (0 : ℤ)) (f' := (0 : ℤ))
        (g := (0 : ℤ)) (g' := (0 : ℤ)) (1 : ℤ) (1 : ℤ) : SuperLines.cells _ _).1 = -1 := by
  refine ⟨?_, ?_, ?_⟩ <;>
    simp [SuperLines.operations, SuperLines.cell, SuperLines.sign]

/-- The straight 2-morphism, at which a triangulator ends, is the identity. -/
theorem straight_heq_id₂ (O : GrayDualOperations.{0, 0, 0, 0} ℚ False) {a b : O.Obj}
    (f : O.Hom₁ a b) : HEq (O.straight f) (O.id₂ f) := by
  obtain ⟨h₁, h₂, h⟩ := O.straight_eq f
  rw [h]
  exact cast_heq _ _

/-- A Gray category with duals may have a Z that is not straight, so the triangulator is not in
general an endomorphism. -/
theorem exists_zorro_ne_straight :
    ∃ (O : GrayDualOperations.{0, 0, 0, 0} ℚ False) (a b : O.Obj) (f : O.Hom₁ a b),
      O.IsLinearGrayCategoryWithDuals ∧ O.zorro f ≠ O.straight f :=
  ⟨SuperLines.operations, (), (), (1 : ℤ), isLinearGrayCategoryWithDuals_superLines⟩

/-- In a Gray category with duals the exchange of two 2-morphisms need not be an identity. -/
theorem exists_exchange_ne_id :
    ∃ (O : GrayDualOperations.{0, 0, 0, 0} ℚ False) (a : O.Obj) (X Y : O.Hom₂ (O.id₁ a) (O.id₁ a)),
      O.IsLinearGrayCategoryWithDuals ∧ ¬ HEq (O.tensorator X Y)
        (O.id₃ (O.comp₂ (O.box₂ X (O.id₂ (O.id₁ a))) (O.box₂ (O.id₂ (O.id₁ a)) Y))) := by
  refine ⟨SuperLines.operations, (), (1 : ℤ), (1 : ℤ),
    SuperLines.isLinearGrayCategoryWithDuals_operations, fun h => ?_⟩
  have h : (SuperLines.sign (1 * 1) : ℚ) = 1 := congrArg Subtype.val (eq_of_heq h)
  norm_num [SuperLines.sign] at h

/-- The Z of `f` begins with the fold of `f` and ends with the reversed fold of `f#`: with
integers as 2-morphisms, added in every composition, it is the fold of `f` less that of the
reversed `f`, whatever the operations otherwise are. -/
theorem zorro_eq_sub (O : GrayDualOperations.{0, 0, 0, 0} ℚ False)
    (val : ∀ {a b : O.Obj} {f g : O.Hom₁ a b}, O.Hom₂ f g → ℤ)
    (hid : ∀ {a b : O.Obj} (f : O.Hom₁ a b), val (O.id₂ f) = 0)
    (hcomp : ∀ {a b : O.Obj} {f g h : O.Hom₁ a b} (X : O.Hom₂ f g) (Y : O.Hom₂ g h),
      val (O.comp₂ X Y) = val X + val Y)
    (hbox : ∀ {a b c : O.Obj} {f f' : O.Hom₁ a b} {g g' : O.Hom₁ b c} (X : O.Hom₂ f f')
      (Y : O.Hom₂ g g'), val (O.box₂ X Y) = val X + val Y)
    (hdagger : ∀ {a b : O.Obj} {f g : O.Hom₁ a b} (X : O.Hom₂ f g),
      val (O.dagger X) = -val X)
    {a b : O.Obj} (f : O.Hom₁ a b) :
    val (O.zorro f) = val (O.fold f) - val (O.fold (O.sharp f)) := by
  obtain ⟨h₁, h₂, h⟩ := O.zorro_eq f
  have hc : ∀ {a b : O.Obj} {f g f' g' : O.Hom₁ a b} (ef : f = f') (eg : g = g')
      (e : O.Hom₂ f g = O.Hom₂ f' g') (X : O.Hom₂ f g), val (cast e X) = val X := by
    intro a b f g f' g' ef eg e X; subst ef eg; rfl
  rw [h, hcomp, hbox, hc rfl h₂, hbox, hid, hc (by rw [h₁]) rfl, hdagger]
  ring

section DualLawsRealised

variable {k : Type*} [Field k] {O : GrayDualOperations.{w, v, u, u₀} k False}

/-- In operations that form a Gray category with duals the dagger is a contravariant 2-functor
on the nose: it fixes identities and reverses horizontal composites. -/
theorem dagger_functorial (h : O.IsLinearGrayCategoryWithDuals) {a b : O.Obj}
    {f g l : O.Hom₁ a b} (X : O.Hom₂ f g) (Y : O.Hom₂ g l) :
    O.dagger (O.id₂ f) = O.id₂ f ∧
      O.dagger (O.comp₂ X Y) = O.comp₂ (O.dagger Y) (O.dagger X) := by
  obtain ⟨T, rfl⟩ := h
  exact ⟨(T.duals.pivotal _ _).dual_id _, (T.duals.pivotal _ _).dual_comp _ _⟩

/-- In operations that form a Gray category with duals whiskering with a 1-morphism on either
side commutes with the dagger. -/
theorem dagger_whiskering (h : O.IsLinearGrayCategoryWithDuals) {a b c : O.Obj}
    {f f' : O.Hom₁ a b} (X : O.Hom₂ f f') {g g' : O.Hom₁ b c} (Y : O.Hom₂ g g') :
    O.dagger (O.box₂ X (O.id₂ g)) = O.box₂ (O.dagger X) (O.id₂ g) ∧
      O.dagger (O.box₂ (O.id₂ f) Y) = O.box₂ (O.id₂ f) (O.dagger Y) := by
  obtain ⟨T, rfl⟩ := h
  refine ⟨(congrArg (T.duals.pivotal _ _).dual (grayProduct_id T.G X g)).trans ?_,
    (congrArg (T.duals.pivotal _ _).dual (id_grayProduct T.G f Y)).trans ?_⟩
  · exact (T.duals.compRight_pivotal a g X).symm.trans (grayProduct_id T.G _ g).symm
  · exact (T.duals.compLeft_pivotal c f Y).symm.trans (id_grayProduct T.G f _).symm

/-- In operations that form a Gray category with duals the fold of an identity 1-morphism is
an identity 2-morphism. -/
theorem fold_unit (h : O.IsLinearGrayCategoryWithDuals) (a : O.Obj) :
    HEq (O.fold (O.id₁ a)) (O.id₂ (O.id₁ a)) := by
  obtain ⟨T, rfl⟩ := h
  exact T.duals.fold_id a

/-- In operations that form a Gray category with duals the triangulator is invertible. -/
theorem triangulator_invertible (h : O.IsLinearGrayCategoryWithDuals) {a b : O.Obj}
    (f : O.Hom₁ a b) : ∃ τ : O.Hom₃ (O.straight f) (O.zorro f),
      O.comp₃ (O.triangulator f) τ = O.id₃ (O.zorro f) ∧
        O.comp₃ τ (O.triangulator f) = O.id₃ (O.straight f) := by
  obtain ⟨T, rfl⟩ := h
  exact ⟨(T.duals.triangulator f).inv, (T.duals.triangulator f).hom_inv_id,
    (T.duals.triangulator f).inv_hom_id⟩

end DualLawsRealised

section Laws

open FurtherTheory

section Axioms

variable {k : Type*} [Field k] {O : GrayDualOperations.{w, v, u, u₀} k False}

/-- Operations form a linear Gray category with duals exactly if they satisfy the axioms written out
in terms of the operations. -/
theorem isLinearGrayCategoryWithDuals_iff_axioms : O.IsLinearGrayCategoryWithDuals ↔
    ∃ (_ : Fact O.toGrayOperations.IsCoherent) (h : O.HasDualLaws),
      GrayDualOperations.HasTriangulatorLaws h :=
  GrayDuals.isLinearGrayCategoryWithDuals_iff

/-- The fold of a composite is the fold of the second factor, followed by that of the first between
the second factor and its dual. -/
theorem fold_comp (h : O.IsLinearGrayCategoryWithDuals) {a b c : O.Obj} (f : O.Hom₁ a b)
    (g : O.Hom₁ b c) {X : O.Hom₂ (O.comp₁ (O.sharp g) g)
      (O.comp₁ (O.sharp g) (O.comp₁ (O.comp₁ (O.sharp f) f) g))}
    (hX : HEq X (O.box₂ (O.id₂ (O.sharp g)) (O.box₂ (O.fold f) (O.id₂ g)))) :
    HEq (O.fold (O.comp₁ f g)) (O.comp₂ (O.fold g) X) := by
  obtain ⟨_, h, -⟩ := isLinearGrayCategoryWithDuals_iff_axioms.1 h
  exact (h.fold_comp f g).trans (heq_of_eq (congrArg (O.comp₂ (O.fold g))
    (eq_of_heq ((eqToHom_comp_heq _ _).trans hX.symm))))

end Axioms

section Lines

variable {k : Type w} [Field k] {A : Type u} [Monoid A] [StarMul A] {B : Type v} [AddCommGroup B]
  [DecidableEq B]

/-- One object, the elements of a monoid `A` with involution as 1-morphisms, lines of colours in `B`
as 2-morphisms and scalars as 3-morphisms. With the scalar `χ x y` for a line `x` passing through a
line `y`, the fold `φ f` and the triangulator `t f`, these operations form a linear Gray category
with duals exactly if `χ` is multiplicative in both lines, `φ` is additive and takes the same value
on `f` and its dual, the triangulator of a composite is the product of those of the factors with the
scalar of their folds, and the triangulators of `f` and its dual multiply to the scalar of the fold
passing through itself. -/
theorem isLinearGrayCategoryWithDuals_lines_iff (χ : B → B → kˣ) (φ : A → B) (t : A → k) :
    (BraidedLines.operations χ φ t).IsLinearGrayCategoryWithDuals ↔
      ((∀ x y z, χ (x + y) z = χ x z * χ y z) ∧ ∀ x y z, χ x (y + z) = χ x y * χ x z) ∧
        ((∀ f g, φ (f * g) = φ f + φ g) ∧ ∀ f, φ (star f) = φ f) ∧
          (∀ f g, t (f * g) = χ (φ g) (φ f) * (t f * t g)) ∧
            ∀ f, t f * t (star f) = χ (φ f) (φ f) :=
  BraidedLines.isLinearGrayCategoryWithDuals_iff

/-- Words of `n` letters with the fold of colour `n` and the triangulator `r ^ n ^ 2`. Here the
triangulator of a composite is not the product of those of the factors, as the tensorator of their
folds is not the identity. -/
theorem isLinearGrayCategoryWithDuals_words (r : kˣ) :
    (BraidedLines.operations (fun x y : ℤ => r ^ (2 * x * y))
      (fun f : FreeMonoid Unit => (f.length : ℤ))
      fun f => (r ^ (f.length : ℤ) ^ 2 : kˣ)).IsLinearGrayCategoryWithDuals := by
  have h (f : FreeMonoid Unit) : (star f).length = f.length := List.length_reverse
  refine (isLinearGrayCategoryWithDuals_lines_iff _ _ _).2 ⟨⟨fun x y z => ?_, fun x y z => ?_⟩,
    ⟨fun f g => ?_, fun f => ?_⟩, fun f g => ?_, fun f => ?_⟩ <;>
  simp only [h, FreeMonoid.length_mul, ← Units.val_mul, ← zpow_add, Nat.cast_add] <;> ring_nf

/-- The axiom of the folds of composites matters: the fold of colour 1 for every nonempty word is
refused, although the identity has the trivial fold and all other axioms hold. -/
theorem not_isLinearGrayCategoryWithDuals_fold :
    ¬ (BraidedLines.operations (fun _ _ : ℤ => (1 : ℚˣ))
      (fun f : FreeMonoid Unit => if f.length = 0 then 0 else 1)
      fun _ => 1).IsLinearGrayCategoryWithDuals := by
  rw [isLinearGrayCategoryWithDuals_lines_iff]
  rintro ⟨-, ⟨h, -⟩, -⟩
  simpa using h (.of ()) (.of ())

/-- The axiom of the triangulators of composites matters: the triangulator -1 for every nonempty
word is refused, although it is 1 for the identity and the untwisting axiom holds. -/
theorem not_isLinearGrayCategoryWithDuals_triangulator_comp :
    ¬ (BraidedLines.operations (fun _ _ : ℤ => (1 : ℚˣ)) (fun _ : FreeMonoid Unit => 0)
      fun f => if f.length = 0 then 1 else -1).IsLinearGrayCategoryWithDuals := by
  rw [isLinearGrayCategoryWithDuals_lines_iff]
  rintro ⟨-, -, h, -⟩
  have := h (.of ()) (.of ())
  norm_num at this

/-- The untwisting axiom matters: the triangulator 2 for every letter is refused, although the axiom
of the triangulators of composites holds. -/
theorem not_isLinearGrayCategoryWithDuals_untwist :
    ¬ (BraidedLines.operations (fun _ _ : ℤ => (1 : ℚˣ)) (fun _ : FreeMonoid Unit => 0)
      fun f => 2 ^ f.length).IsLinearGrayCategoryWithDuals := by
  rw [isLinearGrayCategoryWithDuals_lines_iff]
  rintro ⟨-, -, -, h⟩
  have := h (.of ())
  norm_num at this

end Lines

section Braided

open scoped GrayOperations.IsCoherent

variable {k : Type*} [Field k]

/-- The endomorphisms of an identity 1-morphism of a linear Gray category form a braided category
with the tensorator as braiding. -/
theorem exists_braidedCategory {O : GrayOperations.{w, v, u, u₀} k False} [hO : Fact O.IsCoherent]
    (a : O.Obj) : ∃ B : BraidedCategory (O.id₁ a ⟶ O.id₁ a),
      ∀ X Y : O.id₁ a ⟶ O.id₁ a, HEq (O.tensorator X Y) (B.braiding X Y).hom := by
  obtain ⟨β, hβ, hi, hn, h₁, h₂, h₃⟩ := GrayOperationsSanity.exists_braiding
    ((GrayOperationsSanity.isLinearGrayCategory_iff_axioms O).2 hO.out) a
  choose t ht ht' using hi
  let b (X Y : O.id₁ a ⟶ O.id₁ a) : X ≫ Y ≅ Y ≫ X := ⟨β X Y, t X Y, ht X Y, ht' X Y⟩
  refine ⟨{ braiding := b, braiding_naturality_right := fun _ _ _ _ => hn _ _,
            braiding_naturality_left := fun _ _ => hn _ _, hexagon_forward := fun X Y Z => ?_,
            hexagon_reverse := fun X Y Z => ?_ }, hβ⟩
  · have h : (b X (Y ≫ Z)).hom = eqToHom (Strict.assoc X Y Z).symm ≫ ((b X Y).hom ▷ Z ≫
        eqToHom (Strict.assoc Y X Z) ≫ Y ◁ (b X Z).hom) ≫ eqToHom (Strict.assoc Y Z X).symm := by
      refine GrayOperations.IsCoherent.eq_conj_of_heq (Strict.assoc X Y Z).symm
        (Strict.assoc Y Z X) ((h₃ X Y Z).trans (heq_of_eq ?_))
      erw [GrayOperations.IsCoherent.castSource_eq]
      rfl
    show eqToHom (Strict.assoc X Y Z) ≫ (b X (Y ≫ Z)).hom ≫ eqToHom (Strict.assoc Y Z X) =
      (b X Y).hom ▷ Z ≫ eqToHom (Strict.assoc Y X Z) ≫ Y ◁ (b X Z).hom
    rw [h]
    simp
  · have h : (b (X ≫ Y) Z).hom = eqToHom (Strict.assoc X Y Z) ≫ (X ◁ (b Y Z).hom ≫
        eqToHom (Strict.assoc X Z Y).symm ≫ (b X Z).hom ▷ Y) ≫ eqToHom (Strict.assoc Z X Y) := by
      refine GrayOperations.IsCoherent.eq_conj_of_heq (Strict.assoc X Y Z)
        (Strict.assoc Z X Y).symm ((h₂ X Y Z).trans (heq_of_eq ?_))
      erw [GrayOperations.IsCoherent.castSource_eq]
      rfl
    show eqToHom (Strict.assoc X Y Z).symm ≫ (b (X ≫ Y) Z).hom ≫
      eqToHom (Strict.assoc Z X Y).symm =
        X ◁ (b Y Z).hom ≫ eqToHom (Strict.assoc X Z Y).symm ≫ (b X Z).hom ▷ Y
    rw [h]
    simp

variable {O : GrayDualOperations.{w, v, u, u₀} k False}

/-- The endomorphisms of an identity 1-morphism of a linear Gray category with duals form a braided
category with duals: the braiding is the tensorator, and the dagger with the given evaluation and
coevaluation is a dual. -/
theorem exists_braidedCategory_exactPairing (h : O.IsLinearGrayCategoryWithDuals) (a : O.Obj) :
    ∃ (_ : Fact O.toGrayOperations.IsCoherent) (B : BraidedCategory (O.id₁ a ⟶ O.id₁ a))
      (E : ∀ X : O.id₁ a ⟶ O.id₁ a, ExactPairing (O.daggerHom X) X),
      (∀ X Y : O.id₁ a ⟶ O.id₁ a, HEq (O.tensorator X Y) (B.braiding X Y).hom) ∧
        ∀ X : O.id₁ a ⟶ O.id₁ a,
          (E X).coevaluation' = O.coev X ∧ (E X).evaluation' = O.ev X := by
  obtain ⟨hO, h, -⟩ := isLinearGrayCategoryWithDuals_iff_axioms.1 h
  obtain ⟨B, hB⟩ := exists_braidedCategory a
  refine ⟨hO, B, fun X => ⟨O.coev X, O.ev X, ?_, ?_⟩, hB, fun X => ⟨rfl, rfl⟩⟩
  · exact (h.zigzag X).trans (eqToHom_trans (Strict.comp_id X) (Strict.id_comp X).symm).symm
  · exact (h.zigzag_dagger X).trans
      (eqToHom_trans (Strict.id_comp (O.daggerHom X)) (Strict.comp_id _).symm).symm

/-- With one object and one 1-morphism, operations form a linear Gray category with duals exactly if
they form a linear Gray category, the daggers with the given evaluations and coevaluations are a
strictly pivotal structure, and the fold and the triangulator are identities. -/
theorem isLinearGrayCategoryWithDuals_iff_strictPivotal [Subsingleton O.Obj]
    [∀ a b : O.Obj, Subsingleton (O.Hom₁ a b)] : O.IsLinearGrayCategoryWithDuals ↔
      ∃ _ : Fact O.toGrayOperations.IsCoherent,
        (∀ a b : O.Obj, ∃ P : StrictPivotal (O.Hom₁ a b), ∀ (f g : O.Hom₁ a b) (X : f ⟶ g),
          P.dual X = O.dagger X ∧ HEq (P.adj X).unit (O.coev X) ∧
            HEq (P.adj X).counit (O.ev X)) ∧
        ∀ a : O.Obj, HEq (O.fold (O.id₁ a)) (O.id₂ (O.id₁ a)) ∧
          HEq (O.triangulator (O.id₁ a)) (O.id₃ (O.id₂ (O.id₁ a))) :=
  GrayDuals.isLinearGrayCategoryWithDuals_iff_of_subsingleton

end Braided

end Laws

/-- In a strictly pivotal 2-category the unit and the counit at an identity are identities. -/
theorem unit_counit_id {B : Type*} [Bicategory B] [Bicategory.Strict B] (P : StrictPivotal B)
    (a : B) : HEq (P.adj (𝟙 a)).unit (𝟙 (𝟙 a)) ∧ HEq (P.adj (𝟙 a)).counit (𝟙 (𝟙 a)) := by
  have key : ∀ {l : a ⟶ a} (A : l ⊣ 𝟙 a) (e : 𝟙 a = l),
      (conjugateIsoEquiv A (Adjunction.id a)).symm (Iso.refl _) = eqToIso e →
      HEq A.unit (𝟙 (𝟙 a)) ∧ HEq A.counit (𝟙 (𝟙 a)) := by
    intro l A e h
    subst e
    have h₁ : (conjugateEquiv A (Adjunction.id a)).symm (𝟙 _) = 𝟙 _ := congrArg Iso.hom h
    have h₂ := (Equiv.symm_apply_eq _).1 h₁
    have h₃ : A.unit ≫ (ρ_ (𝟙 a)).hom = 𝟙 (𝟙 a) := by
      rw [← h₁, Bicategory.conjugateEquiv_adjunction_id_symm, whiskerLeft_id]
      exact congrArg _ (Category.id_comp _).symm
    have h₄ : (ρ_ (𝟙 a)).inv ≫ A.counit = 𝟙 (𝟙 a) := by
      rw [h₂, Bicategory.conjugateEquiv_adjunction_id, whiskerLeft_id]
      exact congrArg _ (Category.id_comp _).symm
    rw [Strict.rightUnitor_eqToIso] at h₃ h₄
    exact ⟨(heq_of_eq (((Iso.eq_comp_inv _).2 h₃).trans (Category.id_comp _))).trans
        (eqToHom_heq_id_dom _ _ (Strict.comp_id (𝟙 a)).symm),
      (heq_of_eq (((Iso.inv_comp_eq _).1 h₄).trans (Category.comp_id _))).trans
        (eqToHom_heq_id_cod _ _ (Strict.comp_id (𝟙 a)))⟩
  exact key _ (P.dual_id a).symm (P.dualIdIso_eq a)

/-- In operations that form a Gray category with duals the evaluation and the coevaluation of an
identity 2-morphism are identities: the two cannot be rescaled against each other. -/
theorem ev_coev_id₂ {k : Type w} [Field k] {O : GrayDualOperations.{w, v, u, u₀} k False}
    (h : O.IsLinearGrayCategoryWithDuals) {a b : O.Obj} (f : O.Hom₁ a b) :
    HEq (O.ev (O.id₂ f)) (O.id₃ (O.id₂ f)) ∧ HEq (O.coev (O.id₂ f)) (O.id₃ (O.id₂ f)) := by
  obtain ⟨T, rfl⟩ := h
  have key {a b : T.G.Obj} (f : T.G.Hom a b) := unit_counit_id (T.duals.pivotal a b) f
  exact (key f).symm

/-- Scalars as evaluation, coevaluation and triangulator give a linear Gray category with duals
exactly when all three are `1`. -/
theorem isLinearGrayCategoryWithDuals_scalar_iff {k : Type w} [Field k] {A : Type v}
    [AddCommGroup A] {e c t : k} :
    (scalarOperations k A Neg.neg neg_neg e c t).IsLinearGrayCategoryWithDuals ↔
      e = 1 ∧ c = 1 ∧ t = 1 := by
  refine ⟨fun h => ?_, fun ⟨he, hc, ht⟩ => ?_⟩
  · have h' := ev_coev_id₂ h (a := PUnit.unit) (b := PUnit.unit) ⟨0⟩
    have he : e = 1 := eq_of_heq h'.1
    have hc : c = 1 := eq_of_heq h'.2
    subst he hc
    exact ⟨rfl, rfl, by_contra fun ht => not_isLinearGrayCategoryWithDuals_triangulator A ht h⟩
  · subst he hc ht
    exact isLinearGrayCategoryWithDuals_scalarOperations k A

section Forget

variable {k : Type*} [Field k]

/-- Without its duals a linear Gray category with duals is a linear Gray category. -/
theorem isLinearGrayCategory_of_duals {O : GrayDualOperations.{w, v, u, u₀} k False}
    (h : O.IsLinearGrayCategoryWithDuals) : O.toGrayOperations.IsLinearGrayCategory := by
  obtain ⟨R⟩ := isLinearGrayCategoryWithDuals_iff_comparison.1 h
  exact ⟨R.toRealisation⟩

end Forget

section Duals

open scoped CategoryTheory.Prod

variable {k : Type*} [Field k]

/-- The operations of a linear Gray category with duals, without the laws. -/
def data (O : GrayDualOperations.{w, v, u, u₀} k) : GrayDualOperations.{w, v, u, u₀} k False :=
  { O with exists_duals := False.elim }

/-- The operations of a linear Gray category with duals correspond to those of some `GrayCategory`
with duals. -/
theorem nonempty_comparison_data (O : GrayDualOperations.{w, v, u, u₀} k) :
    Nonempty (Comparison (data O)) := by
  obtain ⟨R, D, hs, hd, he, hc, hf, ht⟩ := O.exists_duals trivial
  exact ⟨{ R with
    duals := D
    map_sharp := hs
    map_dagger := hd
    map_ev := he
    map_coev := hc
    map_fold := hf
    map_zorro := map_zorro (O := data O) R D hs hd hf
    map_straight := map_straight (O := data O) R
    map_triangulator := ht }⟩

/-- **The laws.** Operations are those of a linear Gray category with duals exactly if they form
one. -/
theorem exists_data_eq_iff (O : GrayDualOperations.{w, v, u, u₀} k False) :
    (∃ O' : GrayDualOperations.{w, v, u, u₀} k, data O' = O) ↔ O.IsLinearGrayCategoryWithDuals := by
  rw [isLinearGrayCategoryWithDuals_iff_comparison]
  constructor
  · rintro ⟨O', rfl⟩
    exact nonempty_comparison_data O'
  · rintro ⟨R⟩
    exact ⟨{ O with
      exists_duals := fun _ => ⟨R.toRealisation, R.duals, R.map_sharp, R.map_dagger, R.map_ev,
        R.map_coev, R.map_fold, R.map_triangulator⟩ }, rfl⟩

/-- In a linear Gray category with duals the evaluation and the coevaluation of an identity
2-morphism are identities. -/
theorem ev_coev_identity {k : Type w} [Field k] (O : GrayDualOperations.{w, v, u, u₀} k)
    {a b : O.Obj} (f : O.Hom₁ a b) :
    HEq (O.ev (O.id₂ f)) (O.id₃ (O.id₂ f)) ∧ HEq (O.coev (O.id₂ f)) (O.id₃ (O.id₂ f)) :=
  ev_coev_id₂ ((exists_data_eq_iff (data O)).1 ⟨O, rfl⟩) f

/-- **The cells and operations of a Gray category can be written out exactly if it is a linear Gray
category with duals.** -/
theorem exists_comparison_iff (G : GrayCategory.{w, v, u, u₀}) :
    (∃ (O : GrayDualOperations.{w, v, u, u₀} k) (R : Comparison (data O)), R.G = G) ↔
      ∃ T : GrayDualOperations.Realisation k, T.G = G := by
  constructor
  · rintro ⟨O, R, h⟩
    exact ⟨{ FurtherTheory.GrayRealisation.isLinear R.toRealisation with
      G := R.G
      duals := R.duals }, h⟩
  · rintro ⟨T, rfl⟩
    obtain ⟨O, h⟩ := (exists_data_eq_iff T.operations).2 ⟨T, rfl⟩
    refine ⟨O, ?_⟩
    rw [h]
    exact ⟨FurtherNotions.GrayDuals.self T, rfl⟩

/-- A Gray category is a `k`-linear Gray category with duals exactly if it has duals and a linear
structure on its 3-morphisms for which all their compositions are linear. -/
theorem exists_realisation_iff {k : Type*} [Field k] (G : GrayCategory.{w, v, u, u₀}) :
    (∃ T : GrayDualOperations.Realisation k, T.G = G) ↔
      Nonempty G.Duals ∧ ∃ (_ : ∀ a b (f g : G.Hom a b), Preadditive (f ⟶ g))
        (_ : ∀ a b (f g : G.Hom a b), Linear k (f ⟶ g)), G.IsLinear k :=
  ⟨fun ⟨T, h⟩ => h ▸ ⟨⟨T.duals⟩, T.preadditive, T.linear, T.isLinear⟩,
    fun ⟨⟨D⟩, _, _, h⟩ => ⟨{ h with G := G, duals := D }, rfl⟩⟩

/-- The naturals with addition and their order form a linear Gray category without duals, as there is
no 2-morphism from 1 to 0. -/
theorem not_exists_realisation_natGray (k : Type*) [Field k] :
    ¬ ∃ T : GrayDualOperations.Realisation k, T.G = GrayCategory.Sanity.natGray :=
  fun ⟨T, h⟩ => GrayCategory.isEmpty_duals_natGray.false (h ▸ T.duals)

/-- The field matters: the Gray category with duals whose 3-morphisms are the field with two elements
is linear over it, but not over the rationals. -/
theorem not_exists_realisation_rat (A : Type) [AddCommGroup A] :
    (∃ T : GrayDualOperations.Realisation (ZMod 2), T.G = IndiscreteGray.gray (ZMod 2) A) ∧
      ¬ ∃ T : GrayDualOperations.Realisation ℚ, T.G = IndiscreteGray.gray (ZMod 2) A := by
  refine ⟨(exists_realisation_iff _).2 ⟨⟨IndiscreteGray.duals _ A⟩, _, _,
    IndiscreteGray.isLinear _ A⟩, fun h => ?_⟩
  obtain ⟨-, P, L, -⟩ := (exists_realisation_iff _).1 h
  let f := (IndiscreteGray.gray (ZMod 2) A).id PUnit.unit
  let _ := P _ _ f f
  let _ := L _ _ f f
  have h₀ (x : 𝟙 f ⟶ 𝟙 f) : x = 0 := by
    have hx : Nat.card (𝟙 f ⟶ 𝟙 f) • x = 0 := card_nsmul_eq_zero'
    rw [show Nat.card (𝟙 f ⟶ 𝟙 f) = 2 from Nat.card_zmod 2, ← Nat.cast_smul_eq_nsmul ℚ,
      smul_eq_zero] at hx
    exact hx.resolve_left (by norm_num)
  exact zero_ne_one (α := ZMod 2) ((h₀ (0 : ZMod 2)).trans (h₀ (1 : ZMod 2)).symm)

/-- Even and odd lines are the operations of a linear Gray category with duals. -/
theorem exists_data_eq_superLines :
    ∃ O : GrayDualOperations.{0, 0, 0, 0} ℚ, data O = SuperLines.operations :=
  (exists_data_eq_iff _).2 SuperLines.isLinearGrayCategoryWithDuals_operations

/-- Scalars as evaluation, coevaluation and triangulator are those of duals on a Gray category exactly
when all three are `1`. -/
theorem exists_data_eq_scalar_iff (e c t : ℚ) :
    (∃ O : GrayDualOperations.{0, 0, 0, 0} ℚ,
      data O = scalarOperations ℚ ℤ Neg.neg neg_neg e c t) ↔ e = 1 ∧ c = 1 ∧ t = 1 :=
  (exists_data_eq_iff _).trans isLinearGrayCategoryWithDuals_scalar_iff

/-- For data whose laws are still to be proved no law is asked for: some form no linear Gray
category with duals. -/
theorem exists_not_isLinearGrayCategoryWithDuals :
    ∃ O : GrayDualOperations.{0, 0, 0, 0} ℚ False, ¬ O.IsLinearGrayCategoryWithDuals :=
  ⟨scalarOperations ℚ ℤ Neg.neg neg_neg 0 1 1, not_isLinearGrayCategoryWithDuals_zero_ev ℤ⟩

end Duals

section Functors

open FurtherTheory.GrayComparison

variable {k : Type*} [Field k]

/-- Two linear Gray categories with duals to which the same operations correspond are related by a
linear strict functor that preserves the duals of 1- and 2-morphisms, folds and triangulators and is
an equivalence. It maps each 1-morphism of the first to the one of the second with the same name. -/
theorem exists_isDualEquivalence {O : GrayDualOperations.{w, v, u, u₀} k False}
    (R S : Comparison O) :
    ∃ F : R.G.StrictFunctor S.G, F.IsLinear k ∧ F.IsDualEquivalence R.duals S.duals ∧
      ∀ {a b : O.Obj} (f : O.Hom₁ a b), HEq ((F.mapHom _ _).obj (R.e₁ f)) (S.e₁ f) :=
  ⟨comparison R.toRealisation S.toRealisation, comparison_isLinear _ _,
    ⟨comparison_preservesDuals R S, (comparison_isBijective _ _).isEquivalence⟩,
    fun _ => mapHom_obj _ _ rfl rfl HEq.rfl⟩

/-- The cells and operations of a linear Gray category with duals determine it up to an equivalence
that preserves the duals. -/
theorem exists_isDualEquivalence_of_operations {T T' : GrayDualOperations.Realisation.{w, v, u, u₀} k}
    (h : T.operations = T'.operations) :
    ∃ F : T.G.StrictFunctor T'.G, F.IsLinear k ∧ F.IsDualEquivalence T.duals T'.duals := by
  have key : ∀ {O O' : GrayDualOperations.{w, v, u, u₀} k False} (_ : O = O')
      (R : Comparison O) (S : Comparison O'),
      ∃ F : R.G.StrictFunctor S.G, F.IsLinear k ∧ F.IsDualEquivalence R.duals S.duals := by
    rintro O _ rfl R S
    obtain ⟨F, h, h', -⟩ := exists_isDualEquivalence R S
    exact ⟨F, h, h'⟩
  exact key h (FurtherNotions.GrayDuals.self T) (FurtherNotions.GrayDuals.self T')

end Functors

end DefectTQFT.DualOperationsSanity
