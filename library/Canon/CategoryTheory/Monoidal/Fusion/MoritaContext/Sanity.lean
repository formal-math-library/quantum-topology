import Canon.CategoryTheory.Monoidal.Fusion.MoritaContext
import Canon.Lemmas.ComplementaryLemmas.Morita.ChangeOfScalars
import Canon.Lemmas.ComplementaryLemmas.Morita.Conjugation
import Canon.Lemmas.ComplementaryLemmas.Morita.LinearContext
import Canon.Lemmas.ComplementaryLemmas.Morita.VectorSpaces
import Canon.Lemmas.CategoryTheory.Monoidal.ScalarFrobenius
import Mathlib.CategoryTheory.Monoidal.Conv
import Mathlib.CategoryTheory.Bicategory.LocallyDiscrete
import Mathlib.CategoryTheory.Bicategory.SingleObj
import Mathlib.CategoryTheory.CodiscreteCategory
import Mathlib.CategoryTheory.Monoidal.End
import Mathlib.CategoryTheory.SingleObj
import Mathlib.Algebra.Category.ModuleCat.Simple
import Mathlib.Algebra.Category.ModuleCat.Abelian
import Mathlib.Algebra.Category.FGModuleCat.Basic
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Symmetric
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Closed
import Mathlib.CategoryTheory.Monoidal.Closed.Braided
import Mathlib.Algebra.Algebra.Prod
import Mathlib.LinearAlgebra.Prod
import Mathlib.RingTheory.TensorProduct.Basic
import Mathlib.CategoryTheory.Monoidal.Discrete

universe w v u w₀ v₀ u₀ v₁ u₁ v₂ u₂

namespace CategoryTheory.MoritaContextSanity

open CategoryTheory Bicategory

/-- An adjunction `f ⊣ g` transported along an isomorphism `φ : g ≅ g'`, with unit
`η ≫ f ◁ φ` and counit `φ⁻¹ ▷ f ≫ ε`. -/
def adjOfIso {B : Type u} [Bicategory.{w, v} B] {a b : B} {f : a ⟶ b} {g g' : b ⟶ a}
    (adj : Bicategory.Adjunction f g) (φ : g ≅ g') : Bicategory.Adjunction f g' where
  unit := adj.unit ≫ f ◁ φ.hom
  counit := φ.inv ▷ f ≫ adj.counit
  left_triangle := by
    rw [← adj.left_triangle]
    simp [leftZigzag, bicategoricalComp]
  right_triangle := by
    calc _ = g' ◁ adj.unit ⊗≫ ((g' ≫ f) ◁ φ.hom ≫ (φ.inv ▷ f) ▷ g') ⊗≫ adj.counit ▷ g' := by
          simp only [rightZigzag]; bicategory
      _ = g' ◁ adj.unit ⊗≫ ((φ.inv ▷ f) ▷ g ≫ (g ≫ f) ◁ φ.hom) ⊗≫ adj.counit ▷ g' := by
          rw [whisker_exchange]
      _ = φ.inv ▷ 𝟙 a ≫ rightZigzag adj.unit adj.counit ≫ 𝟙 b ◁ φ.hom := by
          conv_rhs => simp only [rightZigzag, bicategoricalComp, Category.assoc]
                      rw [← whisker_exchange_assoc, ← whisker_exchange]
          bicategory
      _ = _ := by
          rw [adj.right_triangle]
          simp

open ComplementaryLemmas.Morita in
/-- In a strong Morita context the unit of `J ⊣ J̄` is invertible, so that `J` and `J̄` are inverse to
each other. -/
theorem isIso_unit_of_isStrong {B : Type u} [Bicategory.{w, v} B] (E : Bicategory.MoritaContext B)
    (h : E.IsStrong) : IsIso E.adj.unit := by
  have := E.isIso_bubble_b
  obtain ⟨-, -, h₁, h₂⟩ := h
  refine ⟨E.adj'.counit, ?_, ?_⟩
  · have e : 𝟙 (E.Jbar ≫ E.J) ⊗≫ E.Jbar ◁ (E.adj.unit ≫ E.adj'.counit) ▷ E.J ⊗≫
        𝟙 (E.Jbar ≫ E.J) = 𝟙 _ := Eq.trans (by bicategory) h₁
    refine whiskerRight_injective E.adj.unit E.adj'.counit _ _
      (whiskerLeft_injective E.adj.unit E.adj'.counit _ _ ?_)
    calc E.Jbar ◁ (E.adj.unit ≫ E.adj'.counit) ▷ E.J = 𝟙 _ ⊗≫ (𝟙 (E.Jbar ≫ E.J) ⊗≫
          E.Jbar ◁ (E.adj.unit ≫ E.adj'.counit) ▷ E.J ⊗≫ 𝟙 (E.Jbar ≫ E.J)) ⊗≫ 𝟙 _ := by
            bicategory
      _ = E.Jbar ◁ 𝟙 (𝟙 E.b) ▷ E.J := by rw [e]; bicategory
  · have e : 𝟙 ((E.Jbar ≫ E.J) ≫ E.Jbar ≫ E.J) ⊗≫ E.Jbar ◁ (E.adj'.counit ≫ E.adj.unit) ▷ E.J ⊗≫
        𝟙 ((E.Jbar ≫ E.J) ≫ E.Jbar ≫ E.J) = 𝟙 _ := Eq.trans (by bicategory) h₂
    refine whiskerRight_injective E.adj.unit E.adj'.counit _ _
      (whiskerLeft_injective E.adj.unit E.adj'.counit _ _ ?_)
    calc E.Jbar ◁ (E.adj'.counit ≫ E.adj.unit) ▷ E.J =
          𝟙 _ ⊗≫ (𝟙 ((E.Jbar ≫ E.J) ≫ E.Jbar ≫ E.J) ⊗≫ E.Jbar ◁ (E.adj'.counit ≫ E.adj.unit) ▷ E.J ⊗≫
            𝟙 ((E.Jbar ≫ E.J) ≫ E.Jbar ≫ E.J)) ⊗≫ 𝟙 _ := by bicategory
      _ = E.Jbar ◁ 𝟙 (E.J ≫ E.Jbar) ▷ E.J := by rw [e]; bicategory

end CategoryTheory.MoritaContextSanity

open CategoryTheory MonoidalCategory Limits

noncomputable section

namespace CategoryTheory.MoritaContextSanity

attribute [local instance] endofunctorMonoidalCategory

section Modules

attribute [local instance] Bimod.monBicategory

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [HasCoequalizers C]
  [∀ X : C, PreservesColimitsOfSize.{0, 0} (tensorLeft X)]
  [∀ X : C, PreservesColimitsOfSize.{0, 0} (tensorRight X)] (Q : Mon C)

open Mon.ModuleBicategory MonObj

/-- The identity 1-cell of `B` is the regular bimodule `Q`. -/
theorem moduleBicategory_id_B :
    𝟙 (B Q) = Bicategory.InducedBicategory.mkHom (C := Mon C) (Bimod.regular Q) :=
  rfl

/-- The identity 1-cell of `A` is the regular bimodule of the trivial algebra `𝟙_ C`. -/
theorem moduleBicategory_id_A :
    𝟙 (A Q) = (show A Q ⟶ A Q from
      Bicategory.InducedBicategory.mkHom (C := Mon C) (Bimod.regular (Mon.trivial C))) :=
  rfl

omit [HasCoequalizers C] [∀ X : C, PreservesColimitsOfSize.{0, 0} (tensorLeft X)]
  [∀ X : C, PreservesColimitsOfSize.{0, 0} (tensorRight X)] in
/-- The unit of the trivial algebra is `𝟙`. -/
theorem one_trivial : η[(Mon.trivial C).X] = 𝟙 (𝟙_ C) := rfl

omit [HasCoequalizers C] [∀ X : C, PreservesColimitsOfSize.{0, 0} (tensorLeft X)]
  [∀ X : C, PreservesColimitsOfSize.{0, 0} (tensorRight X)] in
/-- The multiplication of the trivial algebra is the unitor. -/
theorem mul_trivial : μ[(Mon.trivial C).X] = (λ_ (𝟙_ C)).hom := rfl

/-- The forgetful functor `HOM(A, A) ⥤ C`: the underlying object of a `𝟙_ C`-bimodule. -/
def forgetHomA : (A Q ⟶ A Q) ⥤ C where
  obj M := M.hom.X
  map f := f.hom.hom

/-- The left action of a 1-cell `A ⟶ A` is the left unitor. -/
theorem actLeft_eq (M : A Q ⟶ A Q) : M.hom.actLeft = (λ_ M.hom.X).hom := by
  have h := M.hom.one_actLeft
  erw [one_trivial, id_whiskerRight, Category.id_comp] at h
  exact h

/-- The right action of a 1-cell `A ⟶ A` is the right unitor. -/
theorem actRight_eq (M : A Q ⟶ A Q) : M.hom.actRight = (ρ_ M.hom.X).hom := by
  have h := M.hom.actRight_one
  erw [one_trivial, MonoidalCategory.whiskerLeft_id, Category.id_comp] at h
  exact h

/-- An object `X` of `C` as a 1-cell `A ⟶ A`, acted on through the unitors. -/
def unitBimod (X : C) : A Q ⟶ A Q :=
  Bicategory.InducedBicategory.mkHom (C := Mon C) (show Bimod (Mon.trivial C) (Mon.trivial C) from
    { X := X, actLeft := (λ_ X).hom, actRight := (ρ_ X).hom
      one_actLeft := by simp only [one_trivial]; monoidal
      left_assoc := by simp only [mul_trivial]; monoidal
      actRight_one := by simp only [one_trivial]; monoidal
      right_assoc := by simp only [mul_trivial]; monoidal
      middle_assoc := by monoidal })

instance : (forgetHomA Q).EssSurj := ⟨fun X => ⟨unitBimod Q X, ⟨Iso.refl _⟩⟩⟩

instance : (forgetHomA Q).Faithful where
  map_injective h := Bicategory.InducedBicategory.hom₂_ext (Bimod.hom_ext _ _ h)

instance : (forgetHomA Q).Full where
  map_surjective {M N} g := by
    refine ⟨⟨{ hom := g, left_act_hom := ?_, right_act_hom := ?_ }⟩, rfl⟩
    · rw [actLeft_eq, actLeft_eq]; exact (leftUnitor_naturality g).symm
    · rw [actRight_eq, actRight_eq]; exact (rightUnitor_naturality g).symm

/-- `HOM(A, A) ≌ C`: the forgetful functor from 1-cells `A ⟶ A` (bimodules over the trivial
algebra) to `C` is an equivalence. -/
theorem isEquivalence_forgetHomA : (forgetHomA Q).IsEquivalence where

end Modules

/-- The locally discrete bicategory on the codiscrete category on `Bool`. -/
abbrev Cod : Type := LocallyDiscrete (Codiscrete Bool)

/-- A Morita context on `Cod`: `J`, `J̄` the unique 1-cells, all 2-cells identities. -/
def codContext : Bicategory.MoritaContext Cod where
  a := ⟨⟨false⟩⟩
  b := ⟨⟨true⟩⟩
  a_ne_b h := by cases h
  eq_or_eq x := by
    rcases x with ⟨⟨_ | _⟩⟩
    exacts [Or.inl rfl, Or.inr rfl]
  isIdempotentComplete _ _ :=
    ⟨fun X _ _ => ⟨X, 𝟙 X, 𝟙 X, Subsingleton.elim _ _, Subsingleton.elim _ _⟩⟩
  J := ⟨⟨⟩⟩
  Jbar := ⟨⟨⟩⟩
  adj := ⟨⟨⟨rfl⟩⟩, ⟨⟨rfl⟩⟩, Subsingleton.elim _ _, Subsingleton.elim _ _⟩
  adj' := ⟨⟨⟨rfl⟩⟩, ⟨⟨rfl⟩⟩, Subsingleton.elim _ _, Subsingleton.elim _ _⟩
  isIso_bubble_a := ⟨⟨𝟙 _, Subsingleton.elim _ _, Subsingleton.elim _ _⟩⟩
  isIso_bubble_b := ⟨⟨𝟙 _, Subsingleton.elim _ _, Subsingleton.elim _ _⟩⟩

/-- A Morita context exists (on `Cod`). -/
theorem nonempty_moritaContext_cod : Nonempty (Bicategory.MoritaContext Cod) := ⟨codContext⟩

/-- A one-object bicategory carries no Morita context. -/
theorem isEmpty_moritaContext_monoidalSingleObj (C : Type u) [Category.{v} C]
    [MonoidalCategory C] : IsEmpty (Bicategory.MoritaContext (MonoidalSingleObj C)) :=
  ⟨fun E => E.a_ne_b (Subsingleton.elim (α := Unit) _ _)⟩

/-- In a Morita context the identities of the two objects are retracts of the two composites of `J`
and `J̄`. -/
theorem nonempty_retract_id {B : Type u} [Bicategory.{w, v} B] (E : Bicategory.MoritaContext B) :
    Nonempty (Retract (𝟙 E.a) (E.Jbar ≫ E.J)) ∧ Nonempty (Retract (𝟙 E.b) (E.J ≫ E.Jbar)) := by
  have := E.isIso_bubble_a
  have := E.isIso_bubble_b
  exact ⟨⟨E.adj'.unit, E.adj.counit ≫ inv (E.adj'.unit ≫ E.adj.counit), by
      rw [← Category.assoc, IsIso.hom_inv_id]⟩,
    ⟨E.adj.unit, E.adj'.counit ≫ inv (E.adj.unit ≫ E.adj'.counit), by
      rw [← Category.assoc, IsIso.hom_inv_id]⟩⟩

/-- Objects `Bool`, every hom-category `C`, composition `⊗`. -/
def TwoPt (C : Type u) [Category.{v} C] [MonoidalCategory C] : Type := Bool

/-- The bicategory structure of `TwoPt C`, as for Mathlib's `MonoidalSingleObj`. -/
instance (C : Type u) [Category.{v} C] [MonoidalCategory C] : Bicategory (TwoPt C) where
  Hom _ _ := C
  id _ := 𝟙_ C
  comp X Y := X ⊗ Y
  whiskerLeft X _ _ f := X ◁ f
  whiskerRight f Z := f ▷ Z
  associator X Y Z := α_ X Y Z
  leftUnitor X := λ_ X
  rightUnitor X := ρ_ X
  whisker_exchange := whisker_exchange

/-- The hom-categories of `TwoPt C` are preadditive when `C` is. -/
instance (C : Type u) [Category.{v} C] [MonoidalCategory C] [Preadditive C] (x y : TwoPt C) :
    Preadditive (x ⟶ y) :=
  inferInstanceAs (Preadditive C)

section TwoPt

variable (C : Type u) [Category.{v} C] [MonoidalCategory C]

/-- The adjunction `𝟙 ⊣ 𝟙` between two objects of `TwoPt C`, copied from `Adjunction.id`. -/
def unitAdj (x y : TwoPt C) : Bicategory.Adjunction (a := x) (b := y) (𝟙_ C) (𝟙_ C) where
  unit := (Bicategory.Adjunction.id x).unit
  counit := (Bicategory.Adjunction.id x).counit
  left_triangle := (Bicategory.Adjunction.id x).left_triangle
  right_triangle := (Bicategory.Adjunction.id x).right_triangle

/-- Müger's trivial Morita context of `C`: all four hom-categories `C`, `J = J̄ = 𝟙`. -/
def trivialContext [IsIdempotentComplete C] : Bicategory.MoritaContext (TwoPt C) where
  a := false
  b := true
  a_ne_b h := by cases h
  eq_or_eq x := by
    cases x
    exacts [Or.inl rfl, Or.inr rfl]
  isIdempotentComplete _ _ := ‹IsIdempotentComplete C›
  J := 𝟙_ C
  Jbar := 𝟙_ C
  adj := unitAdj C true false
  adj' := unitAdj C false true
  isIso_bubble_a := (inferInstance : IsIso ((ρ_ (𝟙_ C)).inv ≫ (ρ_ (𝟙_ C)).hom))
  isIso_bubble_b := (inferInstance : IsIso ((ρ_ (𝟙_ C)).inv ≫ (ρ_ (𝟙_ C)).hom))

end TwoPt

section Dim

open PivotalCategory

variable {B : Type u} [Bicategory.{w, v} B] [∀ x y : B, Preadditive (x ⟶ y)]
  (E : Bicategory.MoritaContext B) [LeftRigidCategory (E.a ⟶ E.a)] [PivotalCategory (E.a ⟶ E.a)]

/-- With no simple 1-cells `a ⟶ a`, the dimension is `0`. -/
theorem dim_eq_zero_of_isEmpty [IsSpherical (E.a ⟶ E.a)] [IsEmpty (SimpleClass (E.a ⟶ E.a))] :
    E.dim = 0 :=
  finsum_of_isEmpty fun X : SimpleClass (E.a ⟶ E.a) => leftDim X.1.out ≫ leftDim X.1.out

omit [∀ x y : B, Preadditive (x ⟶ y)] in
/-- The left trace is cyclic, `tr_L(f ≫ g) = tr_L(g ≫ f)`. -/
theorem leftTrace_comp_comm {X Y : E.a ⟶ E.a} (f : X ⟶ Y) (g : Y ⟶ X) :
    leftTrace (f ≫ g) = leftTrace (g ≫ f) := by
  simp only [leftTrace]
  rw [Category.assoc, pivot_naturality g]
  simp only [MonoidalCategory.whiskerLeft_comp, Category.assoc]
  rw [leftAdjointMate_comp_evaluation, ← coevaluation_comp_leftAdjointMate_assoc f,
    whisker_exchange_assoc, ← comp_whiskerRight_assoc, ← comp_leftAdjointMate,
    coevaluation_comp_leftAdjointMate_assoc, MonoidalCategory.whiskerLeft_comp_assoc]

omit [∀ x y : B, Preadditive (x ⟶ y)] in
/-- Dimensions are invariant under isomorphism. -/
theorem leftDim_eq_of_iso {X Y : E.a ⟶ E.a} (e : X ≅ Y) : leftDim X = leftDim Y := by
  simp only [leftDim]
  rw [← e.hom_inv_id, leftTrace_comp_comm, e.inv_hom_id]

/-- If every simple 1-cell `a ⟶ a` is isomorphic to a simple `X`, then `dim E = d(X)²`, whatever
representative of the single class the sum uses (by invariance of `d` under isomorphism). -/
theorem dim_eq_of_forall_iso [IsSpherical (E.a ⟶ E.a)] (X : E.a ⟶ E.a) [Simple X]
    (h : ∀ Y : E.a ⟶ E.a, Simple Y → Nonempty (Y ≅ X)) :
    E.dim = leftDim X ≫ leftDim X := by
  let X₀ : SimpleClass (E.a ⟶ E.a) :=
    ⟨⟦X⟧, Simple.of_iso (Quotient.mk_out (s := isIsomorphicSetoid _) X).some⟩
  have hu : ∀ Y : SimpleClass (E.a ⟶ E.a), Y = X₀ := fun Y =>
    Subtype.ext <| (_root_.Quotient.out_eq Y.1).symm.trans
      (_root_.Quotient.sound (s := isIsomorphicSetoid _) (h _ Y.2))
  rw [Bicategory.MoritaContext.dim, @finsum_unique _ _ _ ⟨⟨X₀⟩, hu⟩]
  change leftDim X₀.1.out ≫ leftDim X₀.1.out = _
  rw [leftDim_eq_of_iso E (h _ X₀.2).some]

end Dim

/-- The trivial Morita context of `ModuleCat ℚ` is irreducible: `J = ℚ` is simple. -/
theorem isIrreducible_trivialContext_rat :
    (trivialContext (ModuleCat.{0} ℚ)).IsIrreducible :=
  simple_of_finrank_eq_one (k := ℚ) (V := 𝟙_ (ModuleCat.{0} ℚ)) (Module.finrank_self ℚ)

/-- The trivial Morita context of the zero category `ModuleCat PUnit` is not irreducible:
`J = 0`. -/
theorem not_isIrreducible_trivialContext_zero :
    ¬ (trivialContext (ModuleCat.{0} PUnit.{1})).IsIrreducible := by
  intro h
  have : Subsingleton (𝟙_ (ModuleCat.{0} PUnit.{1})) := inferInstanceAs (Subsingleton PUnit)
  exact @Simple.not_isZero _ _ _ _ h
    (ModuleCat.isZero_of_subsingleton (𝟙_ (ModuleCat.{0} PUnit.{1})))

/-- A Morita context with `J ≅ JJ̄J` has depth two. -/
theorem hasDepthTwo_of_iso {B : Type u} [Bicategory.{w, v} B] [∀ x y : B, Preadditive (x ⟶ y)]
    (E : Bicategory.MoritaContext B) (e : E.J ≅ E.J ≫ E.Jbar ≫ E.J) : E.HasDepthTwo :=
  fun _ _ ⟨r⟩ => ⟨⟨r.i ≫ e.inv, e.hom ≫ r.r, by
    simp only [Category.assoc, Iso.inv_hom_id_assoc, Retract.retract]⟩⟩

/-- The trivial Morita context of a preadditive `C` has depth two. -/
theorem hasDepthTwo_trivialContext (C : Type u) [Category.{v} C] [MonoidalCategory C]
    [Preadditive C] [IsIdempotentComplete C] : (trivialContext C).HasDepthTwo :=
  hasDepthTwo_of_iso _ ((λ_ (𝟙_ C)).symm ≪≫ whiskerLeftIso (𝟙_ C) (λ_ (𝟙_ C)).symm)

/-- The trivial Morita context of an idempotent-complete monoidal category is strong: `v`, `v′`
are the unitors `ρ⁻¹`, `ρ` of `𝟙`, and `w`, `w′` are mutually inverse composites of unitors and
associators. -/
theorem isStrong_trivialContext (C : Type u) [Category.{v} C] [MonoidalCategory C]
    [IsIdempotentComplete C] : (trivialContext C).IsStrong := by
  refine ⟨(ρ_ (𝟙_ C)).inv_hom_id, (ρ_ (𝟙_ C)).hom_inv_id, ?_, ?_⟩
  · change ((ρ_ (𝟙_ C)).inv ▷ 𝟙_ C ≫ (𝟙_ C ◁ (ρ_ (𝟙_ C)).inv) ▷ 𝟙_ C ≫
        (α_ (𝟙_ C) (𝟙_ C) (𝟙_ C)).inv ▷ 𝟙_ C ≫ (α_ (𝟙_ C ⊗ 𝟙_ C) (𝟙_ C) (𝟙_ C)).hom) ≫
      ((α_ (𝟙_ C ⊗ 𝟙_ C) (𝟙_ C) (𝟙_ C)).inv ≫ (α_ (𝟙_ C) (𝟙_ C) (𝟙_ C)).hom ▷ 𝟙_ C ≫
        (𝟙_ C ◁ (ρ_ (𝟙_ C)).hom) ▷ 𝟙_ C ≫ (ρ_ (𝟙_ C)).hom ▷ 𝟙_ C) = 𝟙 _
    monoidal
  · change ((α_ (𝟙_ C ⊗ 𝟙_ C) (𝟙_ C) (𝟙_ C)).inv ≫ (α_ (𝟙_ C) (𝟙_ C) (𝟙_ C)).hom ▷ 𝟙_ C ≫
        (𝟙_ C ◁ (ρ_ (𝟙_ C)).hom) ▷ 𝟙_ C ≫ (ρ_ (𝟙_ C)).hom ▷ 𝟙_ C) ≫
      ((ρ_ (𝟙_ C)).inv ▷ 𝟙_ C ≫ (𝟙_ C ◁ (ρ_ (𝟙_ C)).inv) ▷ 𝟙_ C ≫
        (α_ (𝟙_ C) (𝟙_ C) (𝟙_ C)).inv ▷ 𝟙_ C ≫ (α_ (𝟙_ C ⊗ 𝟙_ C) (𝟙_ C) (𝟙_ C)).hom) = 𝟙 _
    monoidal

/-- The scalar `2` as an automorphism of the unit object `ℚ` of `ModuleCat ℚ`. -/
def twoIso : 𝟙_ (ModuleCat.{0} ℚ) ≅ 𝟙_ (ModuleCat.{0} ℚ) where
  hom := (2 : ℚ) • 𝟙 _
  inv := (2⁻¹ : ℚ) • 𝟙 _
  hom_inv_id := by
    rw [Linear.smul_comp, Linear.comp_smul, Category.id_comp, smul_smul]; norm_num
  inv_hom_id := by
    rw [Linear.smul_comp, Linear.comp_smul, Category.id_comp, smul_smul]; norm_num

/-- The trivial Morita context of `ModuleCat ℚ` with `J ⊣ J̄` rescaled: unit `2 ε_J`, counit
`2⁻¹ η_J`. The triangle identities still hold and the two bubbles are `2⁻¹` and `2`, both
invertible, so it is a Morita context. -/
def twistedContext : Bicategory.MoritaContext (TwoPt (ModuleCat.{0} ℚ)) where
  a := false
  b := true
  a_ne_b h := by cases h
  eq_or_eq x := by
    cases x
    exacts [Or.inl rfl, Or.inr rfl]
  isIdempotentComplete _ _ := inferInstanceAs (IsIdempotentComplete (ModuleCat.{0} ℚ))
  J := 𝟙_ (ModuleCat.{0} ℚ)
  Jbar := 𝟙_ (ModuleCat.{0} ℚ)
  adj := adjOfIso (unitAdj _ true false) twoIso
  adj' := unitAdj _ false true
  isIso_bubble_a := by
    change IsIso ((ρ_ (𝟙_ (ModuleCat.{0} ℚ))).inv ≫ twoIso.inv ▷ 𝟙_ (ModuleCat.{0} ℚ) ≫
      (ρ_ (𝟙_ (ModuleCat.{0} ℚ))).hom)
    infer_instance
  isIso_bubble_b := by
    change IsIso (((ρ_ (𝟙_ (ModuleCat.{0} ℚ))).inv ≫ 𝟙_ (ModuleCat.{0} ℚ) ◁ twoIso.hom) ≫
      (ρ_ (𝟙_ (ModuleCat.{0} ℚ))).hom)
    infer_instance

/-- A Morita context need not be strong: in the rescaled trivial context of `ModuleCat ℚ`,
`v ≫ v′ = 2⁻¹ ≠ 1`. -/
theorem not_isStrong_twistedContext : ¬ twistedContext.IsStrong := by
  intro h
  have h1 : (ρ_ (𝟙_ (ModuleCat.{0} ℚ))).inv ≫ twoIso.inv ▷ 𝟙_ (ModuleCat.{0} ℚ) ≫
      (ρ_ (𝟙_ (ModuleCat.{0} ℚ))).hom = 𝟙 _ := h.1
  rw [rightUnitor_naturality, Iso.inv_hom_id_assoc] at h1
  have h2 := congrArg (fun f => ModuleCat.Hom.hom f (1 : ℚ)) h1
  norm_num [twoIso] at h2

/-- In a strong Morita context, `Q = J̄ ≫ J ≅ 𝟙_a`. -/
theorem nonempty_iso_of_isStrong {B : Type u} [Bicategory.{w, v} B]
    (E : Bicategory.MoritaContext B) (h : E.IsStrong) : Nonempty (E.Jbar ≫ E.J ≅ 𝟙 E.a) :=
  ⟨⟨E.adj.counit, E.adj'.unit, h.2.1, h.1⟩⟩

/-- The Morita context on `Cod` is strong. -/
theorem isStrong_codContext : codContext.IsStrong :=
  ⟨Subsingleton.elim _ _, Subsingleton.elim _ _, Subsingleton.elim _ _, Subsingleton.elim _ _⟩

/-- A full and faithful `F` out of an idempotent-complete category every object of whose
target is a retract of an image is essentially surjective: the idempotent of the retract lifts
along `F` and splits. -/
theorem essSurj_of_retract {C : Type u₁} [Category.{v₁} C] {D : Type u₂} [Category.{v₂} D]
    [IsIdempotentComplete C] (F : C ⥤ D) [F.Full] [F.Faithful]
    (h : ∀ Y : D, ∃ X : C, Nonempty (Retract Y (F.obj X))) : F.EssSurj where
  mem_essImage Y := by
    obtain ⟨X, ⟨r⟩⟩ := h Y
    have hq : F.preimage (r.r ≫ r.i) ≫ F.preimage (r.r ≫ r.i) = F.preimage (r.r ≫ r.i) :=
      F.map_injective (by
        simp only [Functor.map_comp, Functor.map_preimage, Category.assoc, r.retract_assoc])
    obtain ⟨X', i, p, hip, hpi⟩ := IsIdempotentComplete.idempotents_split X _ hq
    have key : F.map p ≫ F.map i = r.r ≫ r.i := by rw [← F.map_comp, hpi, F.map_preimage]
    refine ⟨X', ⟨⟨F.map i ≫ r.r, r.i ≫ F.map p, ?_, ?_⟩⟩⟩
    · calc (F.map i ≫ r.r) ≫ r.i ≫ F.map p = F.map i ≫ (F.map p ≫ F.map i) ≫ F.map p := by
            rw [key]; simp only [Category.assoc]
        _ = F.map ((i ≫ p) ≫ i ≫ p) := by simp only [F.map_comp, Category.assoc]
        _ = 𝟙 _ := by rw [hip, Category.comp_id, F.map_id]
    · calc (r.i ≫ F.map p) ≫ F.map i ≫ r.r = r.i ≫ (F.map p ≫ F.map i) ≫ r.r := by
            simp only [Category.assoc]
        _ = 𝟙 Y := by rw [key, Category.assoc, r.retract_assoc, r.retract]

section Completion

open ComplementaryLemmas

variable {k : Type*} [CommRing k] {C : Type*} [Category* C] [MonoidalCategory C] [Preadditive C]
  [Linear k C]

/-- The identity functor of a linear monoidal category is a completion. -/
theorem isMonoidalCompletion_id : IsMonoidalCompletion k (𝟭 C) :=
  ⟨⟨inferInstance⟩, inferInstance, inferInstance, inferInstance, inferInstance,
    fun Y => ⟨1, fun _ => Y, fun _ => 𝟙 Y, fun _ => 𝟙 Y, by simp⟩⟩

variable {D : Type*} [Category* D] [MonoidalCategory D] [Preadditive D] [Linear k D] {F : C ⥤ D}

/-- A completion followed by a linear monoidal equivalence is a completion. -/
theorem isMonoidalCompletion_comp (h : IsMonoidalCompletion k F) {D' : Type*} [Category* D']
    [MonoidalCategory D'] [Preadditive D'] [Linear k D'] (G : D ⥤ D') [G.Monoidal] [G.Additive]
    [G.Linear k] [G.IsEquivalence] : IsMonoidalCompletion k (F ⋙ G) := by
  obtain ⟨⟨_⟩, _, _, _, _, h⟩ := h
  refine ⟨⟨inferInstance⟩, inferInstance, inferInstance, inferInstance, inferInstance, fun Y => ?_⟩
  obtain ⟨n, X, p, q, hpq⟩ := h (G.objPreimage Y)
  let e := G.objObjPreimageIso Y
  refine ⟨n, X, fun i => e.inv ≫ G.map (p i), fun i => G.map (q i) ≫ e.hom, ?_⟩
  calc _ = e.inv ≫ G.map (∑ i, p i ≫ q i) ≫ e.hom := by
        simp only [G.map_sum, Preadditive.sum_comp, Preadditive.comp_sum, G.map_comp,
          Category.assoc]
    _ = 𝟙 Y := by rw [hpq]; simp

/-- A completion of a category that has finite direct sums and in which idempotents split is an
equivalence. -/
theorem isEquivalence_of_isMonoidalCompletion [HasFiniteBiproducts C] [IsIdempotentComplete C]
    (h : IsMonoidalCompletion k F) : F.IsEquivalence := by
  obtain ⟨-, _, -, _, _, h⟩ := h
  have : F.EssSurj := essSurj_of_retract F fun Y => by
    obtain ⟨n, X, p, q, hpq⟩ := h Y
    refine ⟨⨁ X, ⟨⟨∑ i, p i ≫ F.map (biproduct.ι X i), ∑ i, F.map (biproduct.π X i) ≫ q i, ?_⟩⟩⟩
    rw [Preadditive.sum_comp, ← hpq]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Preadditive.comp_sum, Finset.sum_eq_single i]
    · rw [Category.assoc, ← F.map_comp_assoc, biproduct.ι_π_self, F.map_id, Category.id_comp]
    · intro j _ hj
      rw [Category.assoc, ← F.map_comp_assoc, biproduct.ι_π_ne _ hj.symm, F.map_zero, zero_comp,
        comp_zero]
    · exact fun hi => (hi (Finset.mem_univ i)).elim
  exact { }

end Completion

section TwoPt

variable (C : Type u) [Category.{v} C] [MonoidalCategory C]

/-- The identity functor `C ⥤ END(x)` of `TwoPt C` (whose `END(x)` is `C` with its own tensor
product, associator and unitors), monoidal with identity structure isomorphisms. -/
def endCoreMonoidal (x : TwoPt C) :
    @Functor.CoreMonoidal C _ _ (x ⟶ x) _ (instMonoidalCategoryHom x) (𝟭 C) :=
  @Functor.CoreMonoidal.mk C _ _ (x ⟶ x) _ (instMonoidalCategoryHom x) (𝟭 C)
    (Iso.refl (𝟙_ C)) (fun X Y => Iso.refl (X ⊗ Y))
    (fun f Z => by
      show f ▷ Z ≫ 𝟙 _ = 𝟙 _ ≫ f ▷ Z
      simp only [Category.comp_id, Category.id_comp])
    (fun Z f => by
      show Z ◁ f ≫ 𝟙 _ = 𝟙 _ ≫ Z ◁ f
      simp only [Category.comp_id, Category.id_comp])
    (fun X Y Z => by
      show 𝟙 (X ⊗ Y) ▷ Z ≫ 𝟙 _ ≫ (α_ X Y Z).hom = (α_ X Y Z).hom ≫ X ◁ 𝟙 (Y ⊗ Z) ≫ 𝟙 _
      simp only [id_whiskerRight, MonoidalCategory.whiskerLeft_id, Category.id_comp,
        Category.comp_id])
    (fun X => by
      show (λ_ X).hom = 𝟙 (𝟙_ C) ▷ X ≫ 𝟙 _ ≫ (λ_ X).hom
      simp only [id_whiskerRight, Category.id_comp])
    (fun X => by
      show (ρ_ X).hom = X ◁ 𝟙 (𝟙_ C) ≫ 𝟙 _ ≫ (ρ_ X).hom
      simp only [MonoidalCategory.whiskerLeft_id, Category.id_comp])

variable (k : Type*) [CommRing k] [Preadditive C] [Linear k C]

instance (x y : TwoPt C) : Linear k (x ⟶ y) := inferInstanceAs (Linear k C)

/-- For a `k`-linear monoidal category `C` the bicategory `TwoPt C` is `k`-linear. -/
instance [MonoidalPreadditive C] [MonoidalLinear k C] : BicategoryLinear k (TwoPt C) where
  whiskerLeft_add f _ _ := MonoidalPreadditive.whiskerLeft_add (C := C) (X := f)
  whiskerLeft_smul f _ _ := MonoidalLinear.whiskerLeft_smul (C := C) f
  add_whiskerRight η θ _ := MonoidalPreadditive.add_whiskerRight (C := C) η θ
  smul_whiskerRight r η h := MonoidalLinear.smul_whiskerRight (C := C) r η h

variable {C} {k}

/-- A completion to `C` is a completion to each category `END(x)` of `TwoPt C`. -/
theorem isMonoidalCompletion_twoPt {D : Type*} [Category* D] [MonoidalCategory D] [Preadditive D]
    [Linear k D] {F : D ⥤ C} (h : ComplementaryLemmas.IsMonoidalCompletion k F) (x : TwoPt C) :
    @ComplementaryLemmas.IsMonoidalCompletion k _ D _ _ _ _ (x ⟶ x) _ (instMonoidalCategoryHom x) _ _ F :=
  @isMonoidalCompletion_comp k _ D _ _ _ _ C _ _ _ _ F h (x ⟶ x) _ (instMonoidalCategoryHom x) _ _
    (𝟭 C) (@Functor.CoreMonoidal.toMonoidal C _ _ _ _ (instMonoidalCategoryHom x) (𝟭 C)
      (endCoreMonoidal C x)) (inferInstanceAs (𝟭 C).Additive) (inferInstanceAs ((𝟭 C).Linear k))
    (inferInstanceAs (𝟭 C).IsEquivalence)

end TwoPt

section Laws

open ComplementaryLemmas

/-- The category of endomorphisms of an object of a `k`-linear bicategory has a bilinear tensor
product. -/
theorem monoidalLinear_end (k : Type*) [CommRing k] {B : Type u} [Bicategory.{w, v} B]
    [∀ x y : B, Preadditive (x ⟶ y)] [∀ x y : B, Linear k (x ⟶ y)] [BicategoryLinear k B] (a : B) :
    ∃ _ : MonoidalPreadditive (a ⟶ a), MonoidalLinear k (a ⟶ a) := by
  have hl {X Y Z : a ⟶ a} : Bicategory.whiskerLeft X (0 : Y ⟶ Z) = 0 := by
    rw [← zero_smul k (0 : Y ⟶ Z), BicategoryLinear.whiskerLeft_smul, zero_smul]
  have hr {X Y Z : a ⟶ a} : Bicategory.whiskerRight (0 : Y ⟶ Z) X = 0 := by
    rw [← zero_smul k (0 : Y ⟶ Z), BicategoryLinear.smul_whiskerRight, zero_smul]
  have h : MonoidalPreadditive (a ⟶ a) :=
    ⟨hl, hr, BicategoryLinear.whiskerLeft_add k _,
      fun f g => BicategoryLinear.add_whiskerRight k f g _⟩
  exact ⟨h, ⟨fun X _ _ => BicategoryLinear.whiskerLeft_smul X,
    fun r _ _ f X => BicategoryLinear.smul_whiskerRight r f X⟩⟩

/-- For any Morita context in a `k`-linear bicategory, `END(a)` and `END(b)` are weakly monoidally
Morita equivalent. -/
theorem weaklyMonoidallyMoritaEquivalent_end (k : Type*) [CommRing k] {B : Type u}
    [Bicategory.{w, v} B] [∀ x y : B, Preadditive (x ⟶ y)] [∀ x y : B, Linear k (x ⟶ y)]
    [BicategoryLinear k B] (E : Bicategory.MoritaContext B) :
    WeaklyMonoidallyMoritaEquivalent.{_, w, v, u} k (E.a ⟶ E.a) (E.b ⟶ E.b) :=
  ⟨B, inferInstance, inferInstance, inferInstance, inferInstance, E, ⟨_, isMonoidalCompletion_id⟩,
    _, isMonoidalCompletion_id⟩

variable {k : Type w} [CommRing k] {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C]
  [Preadditive C] [Linear k C] {D : Type u₂} [Category.{v₂} D] [MonoidalCategory D] [Preadditive D]
  [Linear k D]

/-- A strong monoidal Morita equivalence is a weak one. -/
theorem weaklyMonoidallyMoritaEquivalent_of_strongly
    (h : StronglyMonoidallyMoritaEquivalent.{w, w₀, v₀, u₀} k C D) :
    WeaklyMonoidallyMoritaEquivalent.{w, w₀, v₀, u₀} k C D := by
  obtain ⟨B, _, _, _, _, E, -, hE⟩ := h
  exact ⟨B, _, _, _, inferInstance, E, hE⟩

/-- The tensor product of a category in a weak monoidal Morita equivalence is bilinear. -/
theorem monoidalLinear_of_weaklyMonoidallyMoritaEquivalent
    (h : WeaklyMonoidallyMoritaEquivalent.{w, w₀, v₀, u₀} k C D) :
    ∃ _ : MonoidalPreadditive C, MonoidalLinear k C := by
  obtain ⟨B, _, _, _, _, E, ⟨F, ⟨_⟩, _, _, -, _, -⟩, -⟩ := h
  obtain ⟨_, _⟩ := monoidalLinear_end k E.a
  have := monoidalPreadditive_of_faithful F
  exact ⟨this, MonoidalLinear.ofFaithful k F⟩

/-- Strongly monoidally Morita equivalent categories have a common `k`-linear monoidal completion. -/
theorem exists_completion_of_strongly
    (h : StronglyMonoidallyMoritaEquivalent.{w, w₀, v₀, u₀} k C D) :
    ∃ (M : Type v₀) (_ : Category.{w₀} M) (_ : MonoidalCategory M) (_ : Preadditive M)
      (_ : Linear k M) (_ : MonoidalPreadditive M), MonoidalLinear k M ∧ IsIdempotentComplete M ∧
      (∃ F : C ⥤ M, IsMonoidalCompletion k F) ∧ ∃ G : D ⥤ M, IsMonoidalCompletion k G := by
  obtain ⟨B, _, _, _, _, E, hE, ⟨F, hF⟩, G, hG⟩ := h
  obtain ⟨_, h⟩ := monoidalLinear_end k E.b
  have := isIso_unit_of_isStrong E hE
  have : IsIso E.adj.counit := ⟨E.adj'.unit, hE.2.1, hE.1⟩
  let _ := (Morita.conjCoreMonoidal E.adj).toMonoidal
  have := Morita.additive_conj k E.J E.Jbar
  have := Morita.linear_conj k E.J E.Jbar
  have := Morita.isEquivalence_conj (asIso E.adj.unit) (asIso E.adj.counit).symm
  exact ⟨_, _, _, _, _, _, h, E.isIdempotentComplete _ _,
    ⟨_, isMonoidalCompletion_comp hF (Morita.conj E.J E.Jbar)⟩, G, hG⟩

/-- Two `k`-linear monoidal categories are strongly monoidally Morita equivalent exactly if they have
a common `k`-linear monoidal completion. -/
theorem stronglyMonoidallyMoritaEquivalent_iff :
    StronglyMonoidallyMoritaEquivalent.{w, w₀, v₀, 0} k C D ↔
      ∃ (M : Type v₀) (_ : Category.{w₀} M) (_ : MonoidalCategory M) (_ : Preadditive M)
        (_ : Linear k M) (_ : MonoidalPreadditive M), MonoidalLinear k M ∧ IsIdempotentComplete M ∧
        (∃ F : C ⥤ M, IsMonoidalCompletion k F) ∧ ∃ G : D ⥤ M, IsMonoidalCompletion k G := by
  refine ⟨exists_completion_of_strongly, ?_⟩
  rintro ⟨M, _, _, _, _, _, _, _, ⟨F, hF⟩, G, hG⟩
  exact ⟨TwoPt M, inferInstance, inferInstance, inferInstance, inferInstance, trivialContext M,
    isStrong_trivialContext M, ⟨F, isMonoidalCompletion_twoPt hF _⟩,
    G, isMonoidalCompletion_twoPt hG _⟩

/-- The units of strongly monoidally Morita equivalent categories have the same endomorphisms. -/
theorem nonempty_end_equiv_of_strongly
    (h : StronglyMonoidallyMoritaEquivalent.{w, w₀, v₀, u₀} k C D) :
    Nonempty ((𝟙_ C ⟶ 𝟙_ C) ≃ₗ[k] (𝟙_ D ⟶ 𝟙_ D)) := by
  obtain ⟨M, _, _, _, _, -, -, -, ⟨F, ⟨_⟩, _, _, _, _, -⟩, G, ⟨_⟩, _, _, _, _, -⟩ :=
    exists_completion_of_strongly h
  let eF := LinearEquiv.ofBijective (F.mapLinearMap k (X := 𝟙_ C) (Y := 𝟙_ C))
    ⟨F.map_injective, F.map_surjective⟩
  let eG := LinearEquiv.ofBijective (G.mapLinearMap k (X := 𝟙_ D) (Y := 𝟙_ D))
    ⟨G.map_injective, G.map_surjective⟩
  let i : F.obj (𝟙_ C) ≅ G.obj (𝟙_ D) :=
    (Functor.Monoidal.εIso F).symm ≪≫ Functor.Monoidal.εIso G
  exact ⟨eF ≪≫ₗ Linear.homCongr k i i ≪≫ₗ eG.symm⟩

/-- A `k`-linear monoidal category with split idempotents is strongly monoidally Morita equivalent to
itself. -/
theorem stronglyMonoidallyMoritaEquivalent_self [MonoidalPreadditive C] [h : MonoidalLinear k C]
    [IsIdempotentComplete C] : StronglyMonoidallyMoritaEquivalent.{w, v₁, u₁, 0} k C C :=
  stronglyMonoidallyMoritaEquivalent_iff.2 ⟨C, _, _, _, _, _, h, inferInstance,
    ⟨_, isMonoidalCompletion_id⟩, _, isMonoidalCompletion_id⟩

/-- Over a field, finite-dimensional morphism spaces pass along a weak monoidal Morita equivalence. -/
theorem finiteDimensional_hom_of_weaklyMonoidallyMoritaEquivalent {k : Type w} [Field k]
    [Linear k C] [Linear k D] (h : WeaklyMonoidallyMoritaEquivalent.{w, w₀, v₀, u₀} k C D)
    (hC : ∀ X X' : C, FiniteDimensional k (X ⟶ X')) (Y Y' : D) : FiniteDimensional k (Y ⟶ Y') := by
  obtain ⟨B, _, _, _, _, E, ⟨F, -, _, _, _, -, hF⟩, G, -, _, _, -, _, -⟩ := h
  have := E.isIso_bubble_b
  exact ComplementaryLemmas.Morita.finiteDimensional_hom_of_faithful k G
    (ComplementaryLemmas.Morita.finiteDimensional_hom k E.adj.unit E.adj'.counit
      (ComplementaryLemmas.Morita.finiteDimensional_hom_of_sum_retract k F hC hF)) Y Y'

end Laws

open ComplementaryLemmas.Morita.SpaceCount in
/-- A Morita context of the rational vector spaces with the pairs of rational vector spaces: `J` takes
a pair to its sum, and `J̄` a vector space to the pair of it with itself. -/
def spacesContext : Bicategory.MoritaContext ComplementaryLemmas.Morita.SpaceCount where
  a := one
  b := two
  a_ne_b h := by cases h
  eq_or_eq x := by
    cases x
    exacts [Or.inl rfl, Or.inr rfl]
  isIdempotentComplete _ _ := inferInstance
  J := total _ _
  Jbar := total _ _
  adj := totalAdj _ _
  adj' := totalAdj _ _
  isIso_bubble_a := isIso_totalUnit_comp_totalCounit _ _
  isIso_bubble_b := isIso_totalUnit_comp_totalCounit _ _

/-- The additive endofunctors of the rational vector spaces and those of the pairs of rational vector
spaces are weakly but not strongly monoidally Morita equivalent: the endomorphisms of the first unit
are the scalars, those of the second unit are not. -/
theorem exists_weakly_not_strongly :
    ∃ (C : Type 1) (_ : Category.{1} C) (_ : MonoidalCategory C) (_ : Preadditive C) (_ : Linear ℚ C)
      (D : Type 1) (_ : Category.{1} D) (_ : MonoidalCategory D) (_ : Preadditive D)
      (_ : Linear ℚ D), WeaklyMonoidallyMoritaEquivalent.{0, 1, 1, 0} ℚ C D ∧
        ¬ StronglyMonoidallyMoritaEquivalent.{0, w₀, v₀, u₀} ℚ C D :=
  ⟨spacesContext.a ⟶ spacesContext.a, inferInstance, inferInstance, inferInstance, inferInstance,
    spacesContext.b ⟶ spacesContext.b, inferInstance, inferInstance, inferInstance, inferInstance,
    weaklyMonoidallyMoritaEquivalent_end ℚ spacesContext,
    fun h => (nonempty_end_equiv_of_strongly h).elim
      ComplementaryLemmas.Morita.SpaceCount.isEmpty_end_equiv.false⟩

/-- The finite-dimensional vector spaces over some field are not weakly monoidally Morita equivalent
to the same monoidal category with the scalars changed along an endomorphism of the field. -/
theorem exists_not_weaklyMonoidallyMoritaEquivalent :
    ∃ (k : Type) (_ : Field k) (σ : k →+* k),
      ¬ @WeaklyMonoidallyMoritaEquivalent.{0, w₀, v₀, u₀} k _ (FGModuleCat.{0} k) _ _ _ _
        (FGModuleCat.{0} k) _ _ _ (FinSemisimpleLinCat.linearComp σ (FGModuleCat.{0} k)) := by
  obtain ⟨k, _, σ, hσ⟩ := ComplementaryLemmas.Morita.exists_ringHom_not_finite
  refine ⟨k, inferInstance, σ, fun h => ?_⟩
  exact ComplementaryLemmas.Morita.not_finite_hom_linearComp hσ (f := 𝟙 (𝟙_ (FGModuleCat.{0} k)))
    (fun h0 => one_ne_zero (α := k) (congrArg (fun f => f.hom.hom (1 : k)) h0))
    (@finiteDimensional_hom_of_weaklyMonoidallyMoritaEquivalent (FGModuleCat.{0} k) _ _ _
      (FGModuleCat.{0} k) _ _ _ k _ _ (FinSemisimpleLinCat.linearComp σ (FGModuleCat.{0} k)) h
      inferInstance _ _)

section Dual

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] (Q : C) [FrobeniusObj Q]

/-- The unit `ι_Y = (η ▷ Y) ∘ λ_Y⁻¹ ∘ ρ_Y ∘ (Y ◁ ε) : YQ ⟶ QY` is a right unit for the
composition product: `s` followed by `ι_Y` is `s`. -/
theorem moritaComp_unit_right {X Y : C} (s : X ⊗ Q ⟶ Q ⊗ Y) :
    FrobeniusObj.moritaComp Q s
      (Y ◁ ComonObj.counit ≫ (ρ_ Y).hom ≫ (λ_ Y).inv ≫ MonObj.one ▷ Y) = s := by
  unfold FrobeniusObj.moritaComp
  simp only [MonoidalCategory.whiskerLeft_comp, Category.assoc]
  rw [associator_inv_naturality_middle_assoc, ← comp_whiskerRight, MonObj.mul_one,
    ← associator_naturality_right_assoc, ← whisker_exchange_assoc,
    ← associator_inv_naturality_right_assoc, ← whiskerLeft_comp_assoc, ComonObj.comul_counit]
  monoidal

/-- The unit `ι_X = (η ▷ X) ∘ λ_X⁻¹ ∘ ρ_X ∘ (X ◁ ε) : XQ ⟶ QX` is a left unit for the
composition product: `ι_X` followed by `s` is `s`. -/
theorem moritaComp_unit_left {X Y : C} (s : X ⊗ Q ⟶ Q ⊗ Y) :
    FrobeniusObj.moritaComp Q
      (X ◁ ComonObj.counit ≫ (ρ_ X).hom ≫ (λ_ X).inv ≫ MonObj.one ▷ X) s = s := by
  unfold FrobeniusObj.moritaComp
  simp only [comp_whiskerRight, Category.assoc]
  rw [associator_naturality_left_assoc, ← whisker_exchange_assoc,
    associator_inv_naturality_left_assoc, ← comp_whiskerRight, MonObj.one_mul,
    ← associator_inv_naturality_middle_assoc, ← whiskerLeft_comp_assoc, ComonObj.counit_comul]
  monoidal

open MonObj ComonObj in
/-- The product `×` of units is the unit: `ι_X × ι_Y = ι_{XQY}`, with `ι` the unit of
`moritaComp_unit_left` and `moritaComp_unit_right`. So the tensor product of `B` sends the
identity of `(X, ι_X)` and `(Y, ι_Y)` to the identity of their tensor product. -/
theorem moritaTensorHom_unit {X Y : C} :
    FrobeniusObj.moritaTensorHom Q (X ◁ ε[Q] ≫ (ρ_ X).hom ≫ (λ_ X).inv ≫ η[Q] ▷ X)
      (Y ◁ ε[Q] ≫ (ρ_ Y).hom ≫ (λ_ Y).inv ≫ η[Q] ▷ Y) =
    (X ⊗ Q ⊗ Y) ◁ ε[Q] ≫ (ρ_ _).hom ≫ (λ_ _).inv ≫ η[Q] ▷ (X ⊗ Q ⊗ Y) := by
  calc _ = 𝟙 _ ⊗≫ X ◁ (Δ[Q] ≫ ε[Q] ▷ Q) ▷ (Y ⊗ Q) ⊗≫
          (η[Q] ▷ ((X ⊗ Q ⊗ Y) ⊗ Q) ≫ Q ◁ (X ⊗ Q ⊗ Y) ◁ ε[Q]) ⊗≫
          (Q ⊗ X) ◁ (Q ◁ η[Q] ≫ μ[Q]) ▷ Y ⊗≫ 𝟙 _ := by
        unfold FrobeniusObj.moritaTensorHom; monoidal
    _ = _ := by
        rw [ComonObj.counit_comul, MonObj.mul_one, ← whisker_exchange]; monoidal

open MonObj ComonObj in
/-- The object `(X, ι_X)` of Müger's `B`, `ι_X = (η ▷ X) ∘ λ_X⁻¹ ∘ ρ_X ∘ (X ◁ ε)` the unit of the
composition product (`moritaComp_unit_left` with `s = ι_X` gives `ι_X • ι_X = ι_X`): the image
of `X` under the canonical functor `A → B`, `X ↦ (X, ι_X)`. -/
def unitDualObj (X : C) : FrobeniusObj.MoritaDualObj Q :=
  ⟨X, X ◁ ε[Q] ≫ (ρ_ X).hom ≫ (λ_ X).inv ≫ η[Q] ▷ X, moritaComp_unit_left Q _⟩

end Dual

section Inhabitants

/-- Degenerate: the object `(𝟙, ι_𝟙)` of the dual of `Mod_ℚ` with respect to the trivial
Frobenius object `Q = 𝟙` (`FrobeniusObj.instTensorUnit`); the genuine object, for `Q = ℚ × ℚ`, is
`moritaDualObjPairQQ`. -/
def unitDualObjTrivialRat :
    @FrobeniusObj.MoritaDualObj (ModuleCat.{0} ℚ) _ _ (𝟙_ (ModuleCat.{0} ℚ))
      FrobeniusObj.instTensorUnit :=
  @unitDualObj (ModuleCat.{0} ℚ) _ _ (𝟙_ (ModuleCat.{0} ℚ)) FrobeniusObj.instTensorUnit
    (𝟙_ (ModuleCat.{0} ℚ))

end Inhabitants

end CategoryTheory.MoritaContextSanity

open MonObj ComonObj

open scoped TensorProduct

namespace CategoryTheory.MoritaContextSanity

namespace Prep

/-- `ℚ × ℚ` as an object of `ModuleCat ℚ`. -/
abbrev QQ : ModuleCat.{0} ℚ := ModuleCat.of ℚ (ℚ × ℚ)

/-- `e₀ = (1, 0)`. -/
abbrev e0 : ℚ × ℚ := (1, 0)
/-- `e₁ = (0, 1)`. -/
abbrev e1 : ℚ × ℚ := (0, 1)

/-- `Δ(x, y) = x e₀ ⊗ e₀ + y e₁ ⊗ e₁`. -/
def comulQQ : ℚ × ℚ →ₗ[ℚ] (ℚ × ℚ) ⊗[ℚ] (ℚ × ℚ) :=
  LinearMap.coprod (LinearMap.toSpanSingleton ℚ _ (e0 ⊗ₜ e0))
    (LinearMap.toSpanSingleton ℚ _ (e1 ⊗ₜ e1))

/-- `ε(x, y) = x + y`. -/
def counitQQ : ℚ × ℚ →ₗ[ℚ] ℚ := LinearMap.coprod LinearMap.id LinearMap.id

@[simp] lemma comulQQ_apply (x y : ℚ) :
    comulQQ (x, y) = x • (e0 ⊗ₜ e0) + y • (e1 ⊗ₜ e1) := by
  simp [comulQQ]

@[simp] lemma counitQQ_apply (x y : ℚ) : counitQQ (x, y) = x + y := rfl

local notation "Q2" => ℚ × ℚ

attribute [local simp] TensorProduct.tmul_add TensorProduct.add_tmul TensorProduct.tmul_smul
  TensorProduct.smul_tmul' LinearMap.rTensor_tmul LinearMap.lTensor_tmul TensorProduct.lid_tmul
  TensorProduct.rid_tmul TensorProduct.assoc_tmul TensorProduct.assoc_symm_tmul Prod.mk_zero_zero

lemma one_mul_QQ : LinearMap.mul' ℚ Q2 ∘ₗ (Algebra.linearMap ℚ Q2).rTensor Q2 =
    (TensorProduct.lid ℚ Q2).toLinearMap := by
  refine TensorProduct.ext <| LinearMap.ext_ring <| LinearMap.prod_ext ?_ ?_ <;>
    refine LinearMap.ext_ring ?_ <;> simp

lemma mul_one_QQ : LinearMap.mul' ℚ Q2 ∘ₗ (Algebra.linearMap ℚ Q2).lTensor Q2 =
    (TensorProduct.rid ℚ Q2).toLinearMap := by
  refine TensorProduct.ext <| LinearMap.prod_ext ?_ ?_ <;>
    refine LinearMap.ext_ring <| LinearMap.ext_ring ?_ <;> simp

lemma mul_assoc_QQ : LinearMap.mul' ℚ Q2 ∘ₗ (LinearMap.mul' ℚ Q2).rTensor Q2 =
    LinearMap.mul' ℚ Q2 ∘ₗ (LinearMap.mul' ℚ Q2).lTensor Q2 ∘ₗ
      (TensorProduct.assoc ℚ Q2 Q2 Q2).toLinearMap := by
  refine TensorProduct.ext_threefold fun x y z => ?_
  simp [_root_.mul_assoc]

lemma counit_comul_QQ : counitQQ.rTensor Q2 ∘ₗ comulQQ =
    (TensorProduct.lid ℚ Q2).symm.toLinearMap := by
  refine LinearMap.prod_ext ?_ ?_ <;> refine LinearMap.ext_ring ?_ <;> simp

lemma comul_counit_QQ : counitQQ.lTensor Q2 ∘ₗ comulQQ =
    (TensorProduct.rid ℚ Q2).symm.toLinearMap := by
  refine LinearMap.prod_ext ?_ ?_ <;> refine LinearMap.ext_ring ?_ <;> simp

lemma comul_assoc_QQ : comulQQ.lTensor Q2 ∘ₗ comulQQ =
    (TensorProduct.assoc ℚ Q2 Q2 Q2).toLinearMap ∘ₗ comulQQ.rTensor Q2 ∘ₗ comulQQ := by
  refine LinearMap.prod_ext ?_ ?_ <;> refine LinearMap.ext_ring ?_ <;> simp

lemma mul_comul_QQ : comulQQ ∘ₗ LinearMap.mul' ℚ Q2 =
    (LinearMap.mul' ℚ Q2).lTensor Q2 ∘ₗ (TensorProduct.assoc ℚ Q2 Q2 Q2).toLinearMap ∘ₗ
      comulQQ.rTensor Q2 := by
  refine TensorProduct.ext <| LinearMap.prod_ext ?_ ?_ <;>
    refine LinearMap.ext_ring <| LinearMap.prod_ext ?_ ?_ <;>
    refine LinearMap.ext_ring ?_ <;> simp

lemma mul_comul'_QQ : comulQQ ∘ₗ LinearMap.mul' ℚ Q2 =
    (LinearMap.mul' ℚ Q2).rTensor Q2 ∘ₗ (TensorProduct.assoc ℚ Q2 Q2 Q2).symm.toLinearMap ∘ₗ
      comulQQ.lTensor Q2 := by
  refine TensorProduct.ext <| LinearMap.prod_ext ?_ ?_ <;>
    refine LinearMap.ext_ring <| LinearMap.prod_ext ?_ ?_ <;>
    refine LinearMap.ext_ring ?_ <;> simp

section Frob

variable {C : Type*} [Category C] [MonoidalCategory C] (Q : C) [FrobeniusObj Q]

/-- The first snake identity of the self-duality `(η ≫ Δ, μ ≫ ε)` of a Frobenius
object. -/
theorem frob_snake_left : (η[Q] ≫ Δ[Q]) ▷ Q ≫ (α_ Q Q Q).hom ≫ Q ◁ (μ[Q] ≫ ε[Q]) =
    (λ_ Q).hom ≫ (ρ_ Q).inv := by
  calc _ = η[Q] ▷ Q ≫ (Δ[Q] ▷ Q ≫ (α_ Q Q Q).hom ≫ Q ◁ μ[Q]) ≫ Q ◁ ε[Q] := by
        simp only [MonoidalCategory.comp_whiskerRight, MonoidalCategory.whiskerLeft_comp,
          Category.assoc]
    _ = _ := by
        rw [← FrobeniusObj.mul_comul, ← Category.assoc, ← Category.assoc, MonObj.one_mul,
          Category.assoc, ComonObj.comul_counit]

/-- The second snake identity of the self-duality `(η ≫ Δ, μ ≫ ε)` of a Frobenius
object. -/
theorem frob_snake_right : Q ◁ (η[Q] ≫ Δ[Q]) ≫ (α_ Q Q Q).inv ≫ (μ[Q] ≫ ε[Q]) ▷ Q =
    (ρ_ Q).hom ≫ (λ_ Q).inv := by
  calc _ = Q ◁ η[Q] ≫ (Q ◁ Δ[Q] ≫ (α_ Q Q Q).inv ≫ μ[Q] ▷ Q) ≫ ε[Q] ▷ Q := by
        simp only [MonoidalCategory.comp_whiskerRight, MonoidalCategory.whiskerLeft_comp,
          Category.assoc]
    _ = _ := by
        rw [← FrobeniusObj.mul_comul', ← Category.assoc, ← Category.assoc, MonObj.mul_one,
          Category.assoc, ComonObj.counit_comul]

end Frob

/-- A left zigzag is `u ▷ f ≫ α ≫ f ◁ c`. -/
theorem leftZigzag_eq {B : Type*} [Bicategory B] {a b : B} {f : a ⟶ b} {g : b ⟶ a}
    (u : 𝟙 a ⟶ f ≫ g) (c : g ≫ f ⟶ 𝟙 b) :
    Bicategory.leftZigzag u c = Bicategory.whiskerRight u f ≫
      (Bicategory.associator f g f).hom ≫ Bicategory.whiskerLeft f c := by
  simp only [Bicategory.leftZigzag]
  bicategory

/-- A right zigzag is `g ◁ u ≫ α⁻¹ ≫ c ▷ g`. -/
theorem rightZigzag_eq {B : Type*} [Bicategory B] {a b : B} {f : a ⟶ b} {g : b ⟶ a}
    (u : 𝟙 a ⟶ f ≫ g) (c : g ≫ f ⟶ 𝟙 b) :
    Bicategory.rightZigzag u c = Bicategory.whiskerLeft g u ≫
      (Bicategory.associator g f g).inv ≫ Bicategory.whiskerRight c g := by
  simp only [Bicategory.rightZigzag]
  bicategory

/-- The Frobenius algebra `ℚ²` of `ModuleCat ℚ`: pointwise product, unit `(1, 1)`,
`Δ(eᵢ) = eᵢ ⊗ eᵢ`, `ε(x, y) = x + y`. -/
abbrev frobQQ : FrobeniusObj QQ where
  one := ModuleCat.ofHom (Algebra.linearMap ℚ (ℚ × ℚ))
  mul := ModuleCat.ofHom (LinearMap.mul' ℚ (ℚ × ℚ))
  counit := ModuleCat.ofHom counitQQ
  comul := ModuleCat.ofHom comulQQ
  one_mul := ModuleCat.hom_ext one_mul_QQ
  mul_one := ModuleCat.hom_ext mul_one_QQ
  mul_assoc := ModuleCat.hom_ext mul_assoc_QQ
  counit_comul := ModuleCat.hom_ext counit_comul_QQ
  comul_counit := ModuleCat.hom_ext comul_counit_QQ
  comul_assoc := ModuleCat.hom_ext comul_assoc_QQ
  mul_comul := ModuleCat.hom_ext mul_comul_QQ
  mul_comul' := ModuleCat.hom_ext mul_comul'_QQ

end Prep

attribute [local instance] Prep.frobQQ

namespace Prep

/-- `ℚ²` as a monoid of `ModuleCat ℚ`. -/
abbrev monQQ : Mon (ModuleCat.{0} ℚ) := Mon.mk QQ

/-- A Frobenius object `Q` is its own two-sided dual, as an adjunction `Q ⊣ Q` between
any two objects of `TwoPt C`: unit `η ≫ Δ`, counit `μ ≫ ε`. -/
def frobAdj {C : Type*} [Category C] [MonoidalCategory C] (Q : C) [FrobeniusObj Q]
    (x y : TwoPt C) : Bicategory.Adjunction (a := x) (b := y) Q Q where
  unit := η[Q] ≫ Δ[Q]
  counit := μ[Q] ≫ ε[Q]
  left_triangle := (leftZigzag_eq _ _).trans (frob_snake_left Q)
  right_triangle := (rightZigzag_eq _ _).trans (frob_snake_right Q)

/-- The bubble `ε μ Δ η` of `ℚ²` is its dimension `2`. -/
theorem bubbleQQ : (η[QQ] ≫ Δ[QQ]) ≫ μ[QQ] ≫ ε[QQ] = twoIso.hom := by
  refine ModuleCat.hom_ext (LinearMap.ext_ring ?_)
  change counitQQ (LinearMap.mul' ℚ (ℚ × ℚ) (comulQQ (Algebra.linearMap ℚ (ℚ × ℚ) 1))) =
    (2 : ℚ) • (1 : ℚ)
  simp
  norm_num

/-- The unit `ι_X = (η ▷ X) ∘ λ_X⁻¹ ∘ ρ_X ∘ (X ◁ ε) : XQ ⟶ QX` for `Q = ℚ²`. -/
def iotaQQ (X : ModuleCat.{0} ℚ) : X ⊗ QQ ⟶ QQ ⊗ X :=
  X ◁ ε[QQ] ≫ (ρ_ X).hom ≫ (λ_ X).inv ≫ η[QQ] ▷ X

end Prep

open Prep

/-- Müger's object `B` of the bicategory `Ẽ` of modules over the (non-trivial, two-dimensional)
algebra `ℚ²` in `Vect_ℚ`: `HOM(B, B)` is the category of `ℚ²`-`ℚ²`-bimodules.
Catalogue: qt-con-bicategory-of-modules-and-bimodules-over-an-algebra-in-a-ten. -/
def moduleBicatBQQ : Mon.ModuleBicategory monQQ :=
  Mon.ModuleBicategory.B monQQ

/-- `A` and `B` are distinct objects of `Ẽ`: `A` carries the trivial algebra (`isB = false`), `B`
the algebra `ℚ²` (`isB = true`). Catches an `A` that carries `Q` (the same object as `B`), which
collapses `Ẽ` to one object with `HOM(A, A)` the `Q`-`Q`-bimodules instead of `C`.
Catalogue: qt-con-bicategory-of-modules-and-bimodules-over-an-algebra-in-a-ten. -/
theorem moduleBicategory_isB_A_ne_B :
    (Mon.ModuleBicategory.A monQQ).isB ≠ (Mon.ModuleBicategory.B monQQ).isB :=
  Bool.false_ne_true

/-- The Morita context on `TwoPt Vect_ℚ` (objects `a`, `b`, every hom-category `Vect_ℚ`,
composition `⊗`) with `J = J̄ = ℚ²`, the Frobenius algebra of functions on two points: both
`J ⊣ J̄` and `J̄ ⊣ J` are its self-duality, unit `η ≫ Δ`, counit `μ ≫ ε`, so Müger's algebra
`Q = J̄J` is `ℚ² ⊗ ℚ² ≅ M₂(ℚ)` and both bubbles are `dim ℚ² = 2`, invertible in `ℚ`.
Catalogue: qt-def-morita-context-2. -/
def moritaContextFrobQQ : Bicategory.MoritaContext (TwoPt (ModuleCat.{0} ℚ)) where
  a := false
  b := true
  a_ne_b h := by cases h
  eq_or_eq x := by
    cases x
    exacts [Or.inl rfl, Or.inr rfl]
  isIdempotentComplete _ _ := inferInstanceAs (IsIdempotentComplete (ModuleCat.{0} ℚ))
  J := QQ
  Jbar := QQ
  adj := frobAdj QQ true false
  adj' := frobAdj QQ false true
  isIso_bubble_a := by
    change IsIso ((η[QQ] ≫ Δ[QQ]) ≫ μ[QQ] ≫ ε[QQ])
    rw [bubbleQQ]
    infer_instance
  isIso_bubble_b := by
    change IsIso ((η[QQ] ≫ Δ[QQ]) ≫ μ[QQ] ≫ ε[QQ])
    rw [bubbleQQ]
    infer_instance

/-- `J = ℚ²` in `moritaContextFrobQQ` is not the unit `ℚ`: it is two-dimensional.
Catalogue: qt-def-morita-context-2. -/
theorem moritaContextFrobQQ_J_ne_unit :
    ¬ Nonempty (moritaContextFrobQQ.J ≅ 𝟙_ (ModuleCat.{0} ℚ)) := by
  rintro ⟨e⟩
  have h := e.toLinearEquiv.finrank_eq
  change Module.finrank ℚ (ℚ × ℚ) = Module.finrank ℚ ℚ at h
  simp at h

/-- The object `(ℚ², ι_{ℚ²})` of Müger's dual category `B` built directly from the Frobenius
algebra `Q = ℚ²` of `Vect_ℚ` (not the trivial `Q = 𝟙`): `ι` is idempotent for the composition
product, being its unit.
Catalogue: qt-con-direct-construction-of-the-morita-dual-tensor-category-b-fro. -/
def moritaDualObjPairQQ : FrobeniusObj.MoritaDualObj QQ where
  X := QQ
  p := iotaQQ QQ
  idem := moritaComp_unit_left QQ _

end CategoryTheory.MoritaContextSanity

namespace CategoryTheory.MoritaContextSanity

/-- The discrete monoidal category on the free monoid on two letters: objects are words and `⊗`
is concatenation, so `X ⊗ Y ≠ Y ⊗ X` for distinct letters. -/
abbrev Words : Type := Discrete (FreeMonoid (Fin 2))

/-- The one-letter word `a` as an object of `Words`. -/
def letter (a : Fin 2) : Words := ⟨FreeMonoid.of a⟩

/-- The empty word `𝟙` of `Words` as the trivial Frobenius object `(𝟙, λ, 𝟙, λ⁻¹, 𝟙)`. -/
instance frobeniusObjWordsUnit : FrobeniusObj (𝟙_ Words) := FrobeniusObj.instTensorUnit

/-- Müger's tensor product of `B` has underlying object `XQY`, in that order: in the dual of the
word category with respect to `Q = 𝟙` (the empty word), `(a, ι_a) ⊗ (b, ι_b)` has underlying
word `a · b`, not `b · a`. Catches a tensor product of `B` with its factors swapped,
`(X, p) ⊗ (Y, q) = (YQX, q × p)`, which agrees with the right one only on commuting objects.
Catalogue: qt-con-direct-construction-of-the-morita-dual-tensor-category-b-fro. -/
theorem toList_moritaDualObj_tensor_letters :
    FreeMonoid.toList ((FrobeniusObj.MoritaDualObj.tensor (𝟙_ Words)).obj
      (unitDualObj (𝟙_ Words) (letter 0), unitDualObj (𝟙_ Words) (letter 1))).X.as =
      [0, 1] := by
  decide

end CategoryTheory.MoritaContextSanity

namespace CategoryTheory.MoritaContextSanity

section Laws

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] (Q : C) [FrobeniusObj Q]

open FrobeniusObj

/-- The product `•` is associative: `(r • s) • t = r • (s • t)`, by coassociativity of `w` and
associativity of `w′`. -/
theorem moritaComp_moritaComp {W X Y Z : C} (r : W ⊗ Q ⟶ Q ⊗ X) (s : X ⊗ Q ⟶ Q ⊗ Y)
    (t : Y ⊗ Q ⟶ Q ⊗ Z) :
    moritaComp Q (moritaComp Q r s) t = moritaComp Q r (moritaComp Q s t) :=
  moritaComp_assoc Q r s t

/-- The source's formula for `×`, with `s`, `id_Q` and `t` applied side by side:
`s × t = (id_{QX′} ⊗ w′ ⊗ id_{Y′}) ∘ (s ⊗ id_Q ⊗ t) ∘ (id_X ⊗ w ⊗ id_{YQ})`. -/
theorem moritaTensorHom_eq_tensorHom {X X' Y Y' : C} (s : X ⊗ Q ⟶ Q ⊗ X') (t : Y ⊗ Q ⟶ Q ⊗ Y') :
    moritaTensorHom Q s t =
      𝟙 _ ⊗≫ X ◁ Δ[Q] ▷ (Y ⊗ Q) ⊗≫ (s ⊗ₘ 𝟙 Q ⊗ₘ t) ⊗≫ (Q ⊗ X') ◁ μ[Q] ▷ Y' ⊗≫ 𝟙 _ := by
  unfold moritaTensorHom
  rw [id_tensorHom, MonoidalCategory.tensorHom_def]
  monoidal

/-- The product `×` with every associator written out. -/
theorem moritaTensorHom_eq {X X' Y Y' : C} (s : X ⊗ Q ⟶ Q ⊗ X') (t : Y ⊗ Q ⟶ Q ⊗ Y') :
    moritaTensorHom Q s t =
      (α_ X (Q ⊗ Y) Q).hom ≫ X ◁ (α_ Q Y Q).hom ≫ X ◁ Δ[Q] ▷ (Y ⊗ Q) ≫
        X ◁ (α_ Q Q (Y ⊗ Q)).hom ≫ (α_ X Q (Q ⊗ Y ⊗ Q)).inv ≫ s ▷ (Q ⊗ Y ⊗ Q) ≫
        (α_ Q X' (Q ⊗ Y ⊗ Q)).hom ≫ Q ◁ X' ◁ Q ◁ t ≫ Q ◁ X' ◁ (α_ Q Q Y').inv ≫
        Q ◁ X' ◁ μ[Q] ▷ Y' := by
  unfold moritaTensorHom
  monoidal

/-- An endomorphism `f` of `Q` as a morphism `𝟙Q ⟶ Q𝟙`, through the unitors. -/
def unitHom (f : Q ⟶ Q) : 𝟙_ C ⊗ Q ⟶ Q ⊗ 𝟙_ C :=
  (λ_ Q).hom ≫ f ≫ (ρ_ Q).inv

/-- On `X = Y = Z = 𝟙` the product `•` is Mathlib's convolution product of endomorphisms of
`Q`, `f * g = Δ ≫ (f ⊗ g) ≫ μ`. -/
theorem moritaComp_unitHom (f g : Conv Q Q) :
    moritaComp Q (unitHom Q f) (unitHom Q g) = unitHom Q (f * g) := by
  have key (f g : Q ⟶ Q) : moritaComp Q (unitHom Q f) (unitHom Q g) =
      unitHom Q (Δ[Q] ≫ f ▷ Q ≫ Q ◁ g ≫ μ[Q]) := by
    unfold moritaComp unitHom
    monoidal
  exact key f g

/-- The unit `ι_𝟙` of `•` on the unit object is the unit `ε ≫ η` of the convolution monoid. -/
theorem unitHom_one :
    unitHom Q (1 : Conv Q Q) = 𝟙_ C ◁ ε[Q] ≫ (ρ_ _).hom ≫ (λ_ _).inv ≫ η[Q] ▷ 𝟙_ C := by
  show (λ_ Q).hom ≫ (ε[Q] ≫ η[Q]) ≫ (ρ_ Q).inv = _
  monoidal

/-- Every `s : XQ ⟶ QY` is a morphism `(X, ι_X) ⟶ (Y, ι_Y)` of `B`, as `ι_Y • s • ι_X = s`
by the two unit laws. -/
def unitDualHom {X Y : C} (s : X ⊗ Q ⟶ Q ⊗ Y) : unitDualObj Q X ⟶ unitDualObj Q Y :=
  ⟨s, (congrArg (moritaComp Q · _) (moritaComp_unit_left Q s)).trans (moritaComp_unit_right Q s)⟩

/-- The morphisms `(X, ι_X) ⟶ (Y, ι_Y)` of `B` are all of `Hom_A(XQ, QY)`. -/
def unitDualHomEquiv (X Y : C) : (X ⊗ Q ⟶ Q ⊗ Y) ≃ (unitDualObj Q X ⟶ unitDualObj Q Y) where
  toFun := unitDualHom Q
  invFun s := s.1
  left_inv _ := rfl
  right_inv _ := rfl

/-- The identity of an object `(X, p)` of `B` is `p`. -/
theorem moritaDualObj_id_val (P : MoritaDualObj Q) : (𝟙 P : P ⟶ P).1 = P.p :=
  rfl

/-- Morphisms of `B` are composed by `•`. -/
theorem moritaDualObj_comp_val {P P' P'' : MoritaDualObj Q} (s : P ⟶ P') (t : P' ⟶ P'') :
    (s ≫ t).1 = moritaComp Q s.1 t.1 :=
  rfl

/-- A morphism `s : (X, p) ⟶ (Y, q)` of `B` absorbs `p`: `s • p = s` in the source's order. -/
theorem moritaComp_p_val {P P' : MoritaDualObj Q} (s : P ⟶ P') : moritaComp Q P.p s.1 = s.1 :=
  congrArg Subtype.val (Category.id_comp s)

/-- A morphism `s : (X, p) ⟶ (Y, q)` of `B` absorbs `q`: `q • s = s` in the source's order. -/
theorem moritaComp_val_p {P P' : MoritaDualObj Q} (s : P ⟶ P') : moritaComp Q s.1 P'.p = s.1 :=
  congrArg Subtype.val (Category.comp_id s)

/-- For any `s : XQ ⟶ QY`, the sandwich `q • s • p` is a morphism `(X, p) ⟶ (Y, q)` of `B`. -/
def sandwich (P P' : MoritaDualObj Q) (s : P.X ⊗ Q ⟶ Q ⊗ P'.X) : P ⟶ P' :=
  ⟨moritaComp Q (moritaComp Q P.p s) P'.p, by
    rw [moritaComp_assoc, moritaComp_assoc, P'.idem, ← moritaComp_assoc, ← moritaComp_assoc,
      P.idem]⟩

/-- The interchange law of `•` and `×`: `(s • s′) × (t • t′)` is `(s × t) • (s′ × t′)`, both
products read in diagrammatic order. -/
theorem moritaTensorHom_moritaComp {X X' X'' Y Y' Y'' : C} (s : X ⊗ Q ⟶ Q ⊗ X')
    (s' : X' ⊗ Q ⟶ Q ⊗ X'') (t : Y ⊗ Q ⟶ Q ⊗ Y') (t' : Y' ⊗ Q ⟶ Q ⊗ Y'') :
    moritaTensorHom Q (moritaComp Q s s') (moritaComp Q t t') =
      moritaComp Q (moritaTensorHom Q s t) (moritaTensorHom Q s' t') :=
  (moritaComp_moritaTensorHom Q s s' t t').symm

omit [FrobeniusObj Q] in
/-- `f ↦ unitHom f` is injective, the unitors being isomorphisms. -/
theorem unitHom_injective : Function.Injective (unitHom Q) := fun f g h => by
  have h' := congrArg (fun k => (λ_ Q).inv ≫ k ≫ (ρ_ Q).hom) h
  simpa [unitHom] using h'

/-- `s × t` for `X = X′ = Y = Y′ = 𝟙`, read through the unitors as an endomorphism of
`QQ`. -/
def unitTensorHom (f g : Q ⟶ Q) : Q ⊗ Q ⟶ Q ⊗ Q :=
  ((ρ_ Q).inv ≫ (λ_ _).inv) ▷ Q ≫ moritaTensorHom Q (unitHom Q f) (unitHom Q g) ≫
    Q ◁ ((λ_ _).hom ≫ (ρ_ Q).hom)

/-- On unit objects, `s × t` first doubles the left factor by `w`, then applies `s` to its first
copy and `t` to the right factor, and last multiplies the second copy into the result of `t`. -/
theorem unitTensorHom_eq (f g : Q ⟶ Q) :
    unitTensorHom Q f g =
      Δ[Q] ▷ Q ≫ (α_ Q Q Q).hom ≫ f ▷ (Q ⊗ Q) ≫ Q ◁ Q ◁ g ≫ Q ◁ μ[Q] := by
  unfold unitTensorHom moritaTensorHom unitHom
  monoidal

end Laws

section Pair

open Prep FrobeniusObj

attribute [local instance] Prep.frobQQ

/-- The endomorphism of the object `ℚ²` of `Vec_ℚ` with `e₀ ↦ (a, b)`, `e₁ ↦ (c, d)`. -/
def matQQ (a b c d : ℚ) : QQ ⟶ QQ :=
  ModuleCat.ofHom ((LinearMap.fst ℚ ℚ ℚ).smulRight ((a, b) : ℚ × ℚ) +
    (LinearMap.snd ℚ ℚ ℚ).smulRight ((c, d) : ℚ × ℚ))

/-- The values of `matQQ`. -/
theorem matQQ_apply (a b c d x y : ℚ) :
    (matQQ a b c d).hom (x, y) = (x * a + y * c, x * b + y * d) := by
  simp [matQQ]

/-- `matQQ` determines its four entries. -/
theorem matQQ_inj {a b c d a' b' c' d' : ℚ} :
    matQQ a b c d = matQQ a' b' c' d' ↔ a = a' ∧ b = b' ∧ c = c' ∧ d = d' := by
  refine ⟨fun h => ?_, fun ⟨h₁, h₂, h₃, h₄⟩ => by rw [h₁, h₂, h₃, h₄]⟩
  have h0 := congrArg (fun f : QQ ⟶ QQ => f.hom (1, 0)) h
  have h1 := congrArg (fun f : QQ ⟶ QQ => f.hom (0, 1)) h
  have h0' : (1 * a + 0 * c, 1 * b + 0 * d) = (1 * a' + 0 * c', 1 * b' + 0 * d') :=
    (matQQ_apply a b c d 1 0).symm.trans (h0.trans (matQQ_apply a' b' c' d' 1 0))
  have h1' : (0 * a + 1 * c, 0 * b + 1 * d) = (0 * a' + 1 * c', 0 * b' + 1 * d') :=
    (matQQ_apply a b c d 0 1).symm.trans (h1.trans (matQQ_apply a' b' c' d' 0 1))
  rw [Prod.mk.injEq] at h0' h1'
  exact ⟨by linarith [h0'.1], by linarith [h0'.2], by linarith [h1'.1], by linarith [h1'.2]⟩

/-- The convolution of two endomorphisms of `ℚ²` multiplies their matrices entry by
entry. -/
theorem conv_matQQ (a b c d a' b' c' d' : ℚ) :
    Δ[QQ] ≫ matQQ a b c d ▷ QQ ≫ QQ ◁ matQQ a' b' c' d' ≫ μ[QQ] =
      matQQ (a * a') (b * b') (c * c') (d * d') := by
  refine ModuleCat.hom_ext (LinearMap.prod_ext (LinearMap.ext_ring ?_) (LinearMap.ext_ring ?_))
  · change LinearMap.mul' ℚ (ℚ × ℚ) (LinearMap.lTensor (ℚ × ℚ) (matQQ a' b' c' d').hom
      (LinearMap.rTensor (ℚ × ℚ) (matQQ a b c d).hom (comulQQ (1, 0)))) =
        (matQQ (a * a') (b * b') (c * c') (d * d')).hom (1, 0)
    simp [e0, e1, matQQ]
  · change LinearMap.mul' ℚ (ℚ × ℚ) (LinearMap.lTensor (ℚ × ℚ) (matQQ a' b' c' d').hom
      (LinearMap.rTensor (ℚ × ℚ) (matQQ a b c d).hom (comulQQ (0, 1)))) =
        (matQQ (a * a') (b * b') (c * c') (d * d')).hom (0, 1)
    simp [e0, e1, matQQ]

/-- In `Vec_ℚ` with `Q = ℚ²` and `X = Y = Z = ℚ`, a morphism `XQ ⟶ QY` is a `2 × 2` matrix and
`•` multiplies matrices entry by entry; it is not the matrix product. -/
theorem moritaComp_matQQ (a b c d a' b' c' d' : ℚ) :
    moritaComp QQ (unitHom QQ (matQQ a b c d)) (unitHom QQ (matQQ a' b' c' d')) =
      unitHom QQ (matQQ (a * a') (b * b') (c * c') (d * d')) :=
  (moritaComp_unitHom QQ (matQQ a b c d) (matQQ a' b' c' d')).trans
    (congrArg (unitHom QQ) (conv_matQQ a b c d a' b' c' d'))

/-- The unit `ι_ℚ` of `•` is the matrix with all four entries `1`, not the identity matrix. -/
theorem iotaQQ_unit : iotaQQ (𝟙_ (ModuleCat.{0} ℚ)) = unitHom QQ (matQQ 1 1 1 1) := by
  rw [iotaQQ, ← unitHom_one]
  refine congrArg (unitHom QQ) (ModuleCat.hom_ext (LinearMap.prod_ext (LinearMap.ext_ring ?_)
    (LinearMap.ext_ring ?_)))
  · change Algebra.linearMap ℚ (ℚ × ℚ) (counitQQ (1, 0)) = (matQQ 1 1 1 1).hom (1, 0)
    simp [matQQ]
  · change Algebra.linearMap ℚ (ℚ × ℚ) (counitQQ (0, 1)) = (matQQ 1 1 1 1).hom (0, 1)
    simp [matQQ]

/-- The coordinate swap of `ℚ²` is idempotent for `•`, although its matrix square is the
identity. -/
theorem moritaComp_swap :
    moritaComp QQ (unitHom QQ (matQQ 0 1 1 0)) (unitHom QQ (matQQ 0 1 1 0)) =
      unitHom QQ (matQQ 0 1 1 0) := by
  rw [moritaComp_matQQ]
  norm_num

/-- A matrix is idempotent for `•` exactly when its entries are idempotent, so that there are
sixteen objects `(ℚ, p)` of `B`; the rank one projection with all entries `1/2` is not among
them. -/
theorem moritaComp_matQQ_self_iff (a b c d : ℚ) :
    moritaComp QQ (unitHom QQ (matQQ a b c d)) (unitHom QQ (matQQ a b c d)) =
        unitHom QQ (matQQ a b c d) ↔
      a * a = a ∧ b * b = b ∧ c * c = c ∧ d * d = d := by
  rw [moritaComp_matQQ, (unitHom_injective QQ).eq_iff, matQQ_inj]

/-- The object `(ℚ, p)` of `B` with `p` the identity matrix: the diagonal bimodule `ℚ²`. -/
def diagDualObj : MoritaDualObj QQ where
  X := 𝟙_ (ModuleCat.{0} ℚ)
  p := unitHom QQ (matQQ 1 0 0 1)
  idem := by
    rw [moritaComp_matQQ]
    norm_num

/-- The endomorphisms of `(ℚ, p)`, `p` the identity matrix, are the diagonal matrices: the
condition `p • s • p = s` removes the off-diagonal entries, and the coordinate swap is not a
morphism. -/
theorem exists_end_diagDualObj_iff (a b c d : ℚ) :
    (∃ s : diagDualObj ⟶ diagDualObj, s.1 = unitHom QQ (matQQ a b c d)) ↔ b = 0 ∧ c = 0 := by
  constructor
  · rintro ⟨s, hs⟩
    have h := s.2
    rw [hs] at h
    change moritaComp QQ (moritaComp QQ (unitHom QQ (matQQ 1 0 0 1)) (unitHom QQ (matQQ a b c d)))
      (unitHom QQ (matQQ 1 0 0 1)) = _ at h
    rw [moritaComp_matQQ, moritaComp_matQQ, (unitHom_injective QQ).eq_iff, matQQ_inj] at h
    exact ⟨by linarith [h.2.1], by linarith [h.2.2.1]⟩
  · rintro ⟨rfl, rfl⟩
    refine ⟨⟨unitHom QQ (matQQ a 0 0 d), ?_⟩, rfl⟩
    change moritaComp QQ (moritaComp QQ (unitHom QQ (matQQ 1 0 0 1)) (unitHom QQ (matQQ a 0 0 d)))
      (unitHom QQ (matQQ 1 0 0 1)) = _
    rw [moritaComp_matQQ, moritaComp_matQQ]
    norm_num

/-- In `Vec_ℚ` with `Q = ℚ²`, on unit objects `s × t` sends `e₀ ⊗ y` to `s(e₀) ⊗ e₀ t(y)`: the
second copy of `e₀` made by `w` is multiplied into the value of `t`. -/
theorem unitTensorHom_e0 (f g : QQ ⟶ QQ) (y : ℚ × ℚ) :
    (unitTensorHom QQ f g).hom (e0 ⊗ₜ[ℚ] y) = f.hom e0 ⊗ₜ[ℚ] (e0 * g.hom y) := by
  rw [unitTensorHom_eq]
  change LinearMap.lTensor (ℚ × ℚ) (LinearMap.mul' ℚ (ℚ × ℚ))
    (LinearMap.lTensor (ℚ × ℚ) (LinearMap.lTensor (ℚ × ℚ) g.hom)
      (LinearMap.rTensor ((ℚ × ℚ) ⊗[ℚ] (ℚ × ℚ)) f.hom
        (TensorProduct.assoc ℚ (ℚ × ℚ) (ℚ × ℚ) (ℚ × ℚ)
          (LinearMap.rTensor (ℚ × ℚ) comulQQ (e0 ⊗ₜ[ℚ] y))))) = _
  simp [e0, e1]

/-- Likewise `s × t` sends `e₁ ⊗ y` to `s(e₁) ⊗ e₁ t(y)`. -/
theorem unitTensorHom_e1 (f g : QQ ⟶ QQ) (y : ℚ × ℚ) :
    (unitTensorHom QQ f g).hom (e1 ⊗ₜ[ℚ] y) = f.hom e1 ⊗ₜ[ℚ] (e1 * g.hom y) := by
  rw [unitTensorHom_eq]
  change LinearMap.lTensor (ℚ × ℚ) (LinearMap.mul' ℚ (ℚ × ℚ))
    (LinearMap.lTensor (ℚ × ℚ) (LinearMap.lTensor (ℚ × ℚ) g.hom)
      (LinearMap.rTensor ((ℚ × ℚ) ⊗[ℚ] (ℚ × ℚ)) f.hom
        (TensorProduct.assoc ℚ (ℚ × ℚ) (ℚ × ℚ) (ℚ × ℚ)
          (LinearMap.rTensor (ℚ × ℚ) comulQQ (e1 ⊗ₜ[ℚ] y))))) = _
  simp [e0, e1]

/-- With `σ` the coordinate swap of `ℚ²`, `σ × id` sends `e₀ ⊗ e₀` to `e₁ ⊗ e₀`. -/
theorem unitTensorHom_swap_id :
    (unitTensorHom QQ (matQQ 0 1 1 0) (𝟙 QQ)).hom (e0 ⊗ₜ[ℚ] e0) = e1 ⊗ₜ[ℚ] e0 := by
  rw [unitTensorHom_e0]
  simp [e0, e1, matQQ]

/-- The product `×` is not symmetric in its two arguments: `id × σ` sends `e₀ ⊗ e₀` to `0`. -/
theorem unitTensorHom_id_swap :
    (unitTensorHom QQ (𝟙 QQ) (matQQ 0 1 1 0)).hom (e0 ⊗ₜ[ℚ] e0) = 0 := by
  rw [unitTensorHom_e0]
  simp [e0, matQQ, Prod.mk_zero_zero]

end Pair

section Scalar

open ScalarFrobenius FrobeniusObj

/-- In the one-object category of rational scalars with `η = 1/2`, `μ = 2`, `Δ = 3`, `ε = 1/3`,
the product `•` of two scalars is `6 s t`: one factor `Δ`, one factor `μ`, and no unit or
counit. -/
theorem val_moritaComp_scalar (s t : Obj.pt ⊗ Obj.pt ⟶ Obj.pt ⊗ Obj.pt) :
    val (moritaComp Obj.pt s t) = 6 * val s * val t := by
  simp only [moritaComp, val_comp, val_whiskerLeft, val_whiskerRight, val_associator_hom,
    val_associator_inv, val_comul, val_mul]
  ring

/-- In the scalar model the product `×` of two scalars is `6 s t` as well. -/
theorem val_moritaTensorHom_scalar (s t : Obj.pt ⊗ Obj.pt ⟶ Obj.pt ⊗ Obj.pt) :
    val (moritaTensorHom Obj.pt s t) = 6 * val s * val t := by
  rw [moritaTensorHom_eq]
  simp only [val_comp, val_whiskerLeft, val_whiskerRight, val_associator_hom,
    val_associator_inv, val_comul, val_mul]
  ring

/-- In the scalar model an object `(pt, p)` of `B` has `p = 0` or `p = 1/6`, the two solutions of
`6 p² = p`. -/
theorem val_p_scalar (P : MoritaDualObj Obj.pt) : val P.p = 0 ∨ val P.p = 1 / 6 := by
  have h := congrArg val P.idem
  rw [val_moritaComp_scalar] at h
  rcases eq_or_ne (val P.p) 0 with h0 | h0
  · exact Or.inl h0
  · refine Or.inr ?_
    field_simp at h ⊢
    linarith

/-- The object `(pt, 1/6)` of `B` in the scalar model; `1/6` is the unit of `•`. -/
def scalarUnitObj : MoritaDualObj Obj.pt :=
  ⟨.pt, hom _ _ (1 / 6), val_injective (by rw [val_moritaComp_scalar, val_hom]; norm_num)⟩

/-- The object `(pt, 0)` of `B` in the scalar model. -/
def scalarZeroObj : MoritaDualObj Obj.pt :=
  ⟨.pt, hom _ _ 0, val_injective (by rw [val_moritaComp_scalar, val_hom]; norm_num)⟩

/-- In the scalar model the only morphism from `(pt, 1/6)` to `(pt, 0)` is `0`: a morphism absorbs
the idempotent of its target as well as that of its source. -/
theorem subsingleton_hom_scalar :
    Subsingleton (MoritaDualObj.Hom Obj.pt scalarUnitObj scalarZeroObj) := by
  refine ⟨fun s t => Subtype.ext (val_injective ?_)⟩
  have hs := congrArg val s.2
  have ht := congrArg val t.2
  rw [val_moritaComp_scalar] at hs ht
  have h0 : val scalarZeroObj.p = 0 := rfl
  rw [h0, mul_zero] at hs ht
  rw [← hs, ← ht]

/-- In the scalar model every scalar is an endomorphism of `(pt, 1/6)`. -/
theorem exists_end_scalarUnitObj (q : ℚ) :
    ∃ s : MoritaDualObj.Hom Obj.pt scalarUnitObj scalarUnitObj, val s.1 = q := by
  refine ⟨⟨hom _ _ q, val_injective ?_⟩, rfl⟩
  have h1 : val scalarUnitObj.p = 1 / 6 := rfl
  rw [val_moritaComp_scalar, val_moritaComp_scalar, h1, val_hom]
  ring

end Scalar

end CategoryTheory.MoritaContextSanity

namespace CategoryTheory.MoritaContextSanity

section UnitObject

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] (Q : C) [FrobeniusObj Q]

open FrobeniusObj

/-- A change of the middle object may be moved from one factor of `•` to the other. -/
theorem moritaComp_whisker_middle {X Y Y' Z : C} (s : X ⊗ Q ⟶ Q ⊗ Y) (f : Y ⟶ Y')
    (t : Y' ⊗ Q ⟶ Q ⊗ Z) :
    moritaComp Q (s ≫ Q ◁ f) t = moritaComp Q s (f ▷ Q ≫ t) := by
  unfold moritaComp
  monoidal

/-- A change of the source is carried through `•`. -/
theorem moritaComp_whisker_left {W X Y Z : C} (f : W ⟶ X) (s : X ⊗ Q ⟶ Q ⊗ Y)
    (t : Y ⊗ Q ⟶ Q ⊗ Z) :
    moritaComp Q (f ▷ Q ≫ s) t = f ▷ Q ≫ moritaComp Q s t := by
  unfold moritaComp
  rw [comp_whiskerRight, Category.assoc, ← associator_inv_naturality_left_assoc,
    ← whisker_exchange_assoc]

/-- A change of the target is carried through `•`. -/
theorem moritaComp_whisker_right {X Y Z W : C} (s : X ⊗ Q ⟶ Q ⊗ Y) (t : Y ⊗ Q ⟶ Q ⊗ Z)
    (g : Z ⟶ W) :
    moritaComp Q s (t ≫ Q ◁ g) = moritaComp Q s t ≫ Q ◁ g := by
  unfold moritaComp
  simp only [MonoidalCategory.whiskerLeft_comp, Category.assoc,
    associator_inv_naturality_right_assoc, whisker_exchange]

variable {Q} (h : Δ[Q] ≫ μ[Q] = 𝟙 Q)
include h

/-- For `w′w = id_Q` the identity of `Q`, read as a morphism `1Q ⟶ Q1`, is idempotent for `•`. -/
theorem moritaComp_unitHom_id :
    moritaComp Q (unitHom Q (𝟙 Q)) (unitHom Q (𝟙 Q)) = unitHom Q (𝟙 Q) :=
  calc _ = 𝟙 _ ⊗≫ (Δ[Q] ≫ μ[Q]) ⊗≫ 𝟙 _ := by
        unfold moritaComp unitHom; monoidal
    _ = _ := by rw [h]; unfold unitHom; monoidal

/-- The unit object of `B` for a Frobenius algebra with `w′w = id_Q`: `(1, id_Q)`. -/
abbrev unitObj : MoritaDualObj Q := ⟨𝟙_ C, unitHom Q (𝟙 Q), moritaComp_unitHom_id h⟩

omit h

/-- The map `1QX · Q ⟶ QX` of the left unit constraint: `p`, then `w′`. -/
abbrev leftUnitVal (P : MoritaDualObj Q) : (𝟙_ C ⊗ Q ⊗ P.X) ⊗ Q ⟶ Q ⊗ P.X :=
  𝟙 _ ⊗≫ Q ◁ P.p ⊗≫ μ[Q] ▷ P.X ⊗≫ 𝟙 _

/-- The map `XQ ⟶ Q · 1QX` of the inverse left unit constraint: `p`, then `w`. -/
abbrev leftUnitInvVal (P : MoritaDualObj Q) : P.X ⊗ Q ⟶ Q ⊗ 𝟙_ C ⊗ Q ⊗ P.X :=
  𝟙 _ ⊗≫ P.p ⊗≫ Δ[Q] ▷ P.X ⊗≫ 𝟙 _

/-- The map `XQ1 · Q ⟶ QX` of the right unit constraint: `w′`, then `p`. -/
abbrev rightUnitVal (P : MoritaDualObj Q) : (P.X ⊗ Q ⊗ 𝟙_ C) ⊗ Q ⟶ Q ⊗ P.X :=
  𝟙 _ ⊗≫ P.X ◁ μ[Q] ⊗≫ P.p ⊗≫ 𝟙 _

/-- The map `XQ ⟶ Q · XQ1` of the inverse right unit constraint: `w`, then `p`. -/
abbrev rightUnitInvVal (P : MoritaDualObj Q) : P.X ⊗ Q ⟶ Q ⊗ P.X ⊗ Q ⊗ 𝟙_ C :=
  𝟙 _ ⊗≫ P.X ◁ Δ[Q] ⊗≫ P.p ▷ Q ⊗≫ 𝟙 _

/-- A morphism of `B` with a two-sided inverse, from the four equations that determine it. -/
abbrev isoOfInverse {P P' : MoritaDualObj Q} (a : P.X ⊗ Q ⟶ Q ⊗ P'.X) (b : P'.X ⊗ Q ⟶ Q ⊗ P.X)
    (ha : moritaComp Q a P'.p = a) (hb : moritaComp Q P'.p b = b)
    (hab : moritaComp Q a b = P.p) (hba : moritaComp Q b a = P'.p) : P ≅ P' where
  hom := ⟨a, by rw [← hab, moritaComp_assoc Q a b a, hba, ha, ha]⟩
  inv := ⟨b, by rw [hb, ← hab, ← moritaComp_assoc, hba, hb]⟩
  hom_inv_id := Subtype.ext hab
  inv_hom_id := Subtype.ext hba

theorem leftUnitVal_comp (P : MoritaDualObj Q) :
    moritaComp Q (leftUnitVal P) P.p = leftUnitVal P :=
  calc _ = 𝟙 _ ⊗≫ (Q ⊗ P.X) ◁ Δ[Q] ⊗≫ Q ◁ P.p ▷ Q ⊗≫
          (μ[Q] ▷ (P.X ⊗ Q) ≫ Q ◁ P.p) ⊗≫ μ[Q] ▷ P.X ⊗≫ 𝟙 _ := by
        unfold leftUnitVal moritaComp; monoidal
    _ = 𝟙 _ ⊗≫ (Q ⊗ P.X) ◁ Δ[Q] ⊗≫ Q ◁ P.p ▷ Q ⊗≫ (Q ⊗ Q) ◁ P.p ⊗≫
          (μ[Q] ▷ Q ≫ μ[Q]) ▷ P.X ⊗≫ 𝟙 _ := by
        rw [← whisker_exchange]; monoidal
    _ = 𝟙 _ ⊗≫ Q ◁ moritaComp Q P.p P.p ⊗≫ μ[Q] ▷ P.X ⊗≫ 𝟙 _ := by
        rw [MonObj.mul_assoc]; unfold moritaComp; monoidal
    _ = _ := by rw [P.idem]

theorem comp_leftUnitInvVal (P : MoritaDualObj Q) :
    moritaComp Q P.p (leftUnitInvVal P) = leftUnitInvVal P :=
  calc _ = 𝟙 _ ⊗≫ P.X ◁ Δ[Q] ⊗≫ P.p ▷ Q ⊗≫ Q ◁ P.p ⊗≫
          (Q ◁ Δ[Q] ≫ (α_ Q Q Q).inv ≫ μ[Q] ▷ Q) ▷ P.X ⊗≫ 𝟙 _ := by
        unfold leftUnitInvVal moritaComp; monoidal
    _ = 𝟙 _ ⊗≫ moritaComp Q P.p P.p ⊗≫ Δ[Q] ▷ P.X ⊗≫ 𝟙 _ := by
        rw [← FrobeniusObj.mul_comul']; unfold moritaComp; monoidal
    _ = _ := by rw [P.idem]

/-- The identity of `1_B ⊗ (X, p)`: `(id_Q × p)` is `p`, then `w′`, then `w`. -/
theorem unit_moritaTensorHom (P : MoritaDualObj Q) :
    moritaTensorHom Q (unitHom Q (𝟙 Q)) P.p =
      𝟙 _ ⊗≫ Q ◁ P.p ⊗≫ (μ[Q] ≫ Δ[Q]) ▷ P.X ⊗≫ 𝟙 _ :=
  calc _ = 𝟙 _ ⊗≫ (Δ[Q] ▷ (P.X ⊗ Q) ≫ (Q ⊗ Q) ◁ P.p) ⊗≫ Q ◁ μ[Q] ▷ P.X ⊗≫ 𝟙 _ := by
        unfold moritaTensorHom unitHom; monoidal
    _ = _ := by rw [← whisker_exchange, FrobeniusObj.mul_comul]; monoidal

/-- The identity of `(X, p) ⊗ 1_B`: `(p × id_Q)` is `w′`, then `w`, then `p`. -/
theorem moritaTensorHom_unitObj (P : MoritaDualObj Q) :
    moritaTensorHom Q P.p (unitHom Q (𝟙 Q)) =
      𝟙 _ ⊗≫ P.X ◁ (μ[Q] ≫ Δ[Q]) ⊗≫ P.p ▷ Q ⊗≫ 𝟙 _ :=
  calc _ = 𝟙 _ ⊗≫ P.X ◁ Δ[Q] ▷ Q ⊗≫ (P.p ▷ (Q ⊗ Q) ≫ (Q ⊗ P.X) ◁ μ[Q]) ⊗≫ 𝟙 _ := by
        unfold moritaTensorHom unitHom; monoidal
    _ = _ := by rw [← whisker_exchange, FrobeniusObj.mul_comul]; monoidal

theorem leftUnitVal_leftUnitInvVal (P : MoritaDualObj Q) :
    moritaComp Q (leftUnitVal P) (leftUnitInvVal P) =
      moritaTensorHom Q (unitHom Q (𝟙 Q)) P.p :=
  calc _ = 𝟙 _ ⊗≫ (Q ⊗ P.X) ◁ Δ[Q] ⊗≫ Q ◁ P.p ▷ Q ⊗≫
          (μ[Q] ▷ (P.X ⊗ Q) ≫ Q ◁ P.p) ⊗≫
          (Q ◁ Δ[Q] ≫ (α_ Q Q Q).inv ≫ μ[Q] ▷ Q) ▷ P.X ⊗≫ 𝟙 _ := by
        unfold leftUnitVal leftUnitInvVal moritaComp; monoidal
    _ = 𝟙 _ ⊗≫ (Q ⊗ P.X) ◁ Δ[Q] ⊗≫ Q ◁ P.p ▷ Q ⊗≫ (Q ⊗ Q) ◁ P.p ⊗≫
          (μ[Q] ▷ Q ≫ μ[Q]) ▷ P.X ⊗≫ Δ[Q] ▷ P.X ⊗≫ 𝟙 _ := by
        rw [← whisker_exchange, ← FrobeniusObj.mul_comul']; monoidal
    _ = 𝟙 _ ⊗≫ Q ◁ moritaComp Q P.p P.p ⊗≫ (μ[Q] ≫ Δ[Q]) ▷ P.X ⊗≫ 𝟙 _ := by
        rw [MonObj.mul_assoc]; unfold moritaComp; monoidal
    _ = _ := by rw [P.idem, unit_moritaTensorHom]

theorem rightUnitVal_comp (P : MoritaDualObj Q) :
    moritaComp Q (rightUnitVal P) P.p = rightUnitVal P :=
  calc _ = 𝟙 _ ⊗≫ P.X ◁ (Q ◁ Δ[Q] ≫ (α_ Q Q Q).inv ≫ μ[Q] ▷ Q) ⊗≫ P.p ▷ Q ⊗≫ Q ◁ P.p ⊗≫
          μ[Q] ▷ P.X ⊗≫ 𝟙 _ := by
        unfold rightUnitVal moritaComp; monoidal
    _ = 𝟙 _ ⊗≫ P.X ◁ μ[Q] ⊗≫ moritaComp Q P.p P.p ⊗≫ 𝟙 _ := by
        rw [← FrobeniusObj.mul_comul']; unfold moritaComp; monoidal
    _ = _ := by rw [P.idem]

theorem comp_rightUnitInvVal (P : MoritaDualObj Q) :
    moritaComp Q P.p (rightUnitInvVal P) = rightUnitInvVal P :=
  calc _ = 𝟙 _ ⊗≫ P.X ◁ Δ[Q] ⊗≫ (P.p ▷ Q ≫ (Q ⊗ P.X) ◁ Δ[Q]) ⊗≫ Q ◁ P.p ▷ Q ⊗≫
          μ[Q] ▷ (P.X ⊗ Q) ⊗≫ 𝟙 _ := by
        unfold rightUnitInvVal moritaComp; monoidal
    _ = 𝟙 _ ⊗≫ P.X ◁ (Δ[Q] ≫ Q ◁ Δ[Q]) ⊗≫ P.p ▷ (Q ⊗ Q) ⊗≫ Q ◁ P.p ▷ Q ⊗≫
          μ[Q] ▷ (P.X ⊗ Q) ⊗≫ 𝟙 _ := by
        rw [← whisker_exchange]; monoidal
    _ = 𝟙 _ ⊗≫ P.X ◁ Δ[Q] ⊗≫ moritaComp Q P.p P.p ▷ Q ⊗≫ 𝟙 _ := by
        rw [ComonObj.comul_assoc]; unfold moritaComp; monoidal
    _ = _ := by rw [P.idem]

theorem rightUnitVal_rightUnitInvVal (P : MoritaDualObj Q) :
    moritaComp Q (rightUnitVal P) (rightUnitInvVal P) =
      moritaTensorHom Q P.p (unitHom Q (𝟙 Q)) :=
  calc _ = 𝟙 _ ⊗≫ P.X ◁ (Q ◁ Δ[Q] ≫ (α_ Q Q Q).inv ≫ μ[Q] ▷ Q) ⊗≫
          (P.p ▷ Q ≫ (Q ⊗ P.X) ◁ Δ[Q]) ⊗≫ Q ◁ P.p ▷ Q ⊗≫ μ[Q] ▷ (P.X ⊗ Q) ⊗≫ 𝟙 _ := by
        unfold rightUnitVal rightUnitInvVal moritaComp; monoidal
    _ = 𝟙 _ ⊗≫ P.X ◁ μ[Q] ⊗≫ P.X ◁ (Δ[Q] ≫ Q ◁ Δ[Q]) ⊗≫ P.p ▷ (Q ⊗ Q) ⊗≫
          Q ◁ P.p ▷ Q ⊗≫ μ[Q] ▷ (P.X ⊗ Q) ⊗≫ 𝟙 _ := by
        rw [← whisker_exchange, ← FrobeniusObj.mul_comul']; monoidal
    _ = 𝟙 _ ⊗≫ P.X ◁ (μ[Q] ≫ Δ[Q]) ⊗≫ moritaComp Q P.p P.p ▷ Q ⊗≫ 𝟙 _ := by
        rw [ComonObj.comul_assoc]; unfold moritaComp; monoidal
    _ = _ := by rw [P.idem, moritaTensorHom_unitObj]

include h

theorem leftUnitInvVal_leftUnitVal (P : MoritaDualObj Q) :
    moritaComp Q (leftUnitInvVal P) (leftUnitVal P) = P.p :=
  calc _ = 𝟙 _ ⊗≫ P.X ◁ Δ[Q] ⊗≫ P.p ▷ Q ⊗≫ (Δ[Q] ▷ (P.X ⊗ Q) ≫ (Q ⊗ Q) ◁ P.p) ⊗≫
          (Q ◁ μ[Q]) ▷ P.X ⊗≫ μ[Q] ▷ P.X ⊗≫ 𝟙 _ := by
        unfold leftUnitVal leftUnitInvVal moritaComp; monoidal
    _ = 𝟙 _ ⊗≫ P.X ◁ Δ[Q] ⊗≫ P.p ▷ Q ⊗≫ Q ◁ P.p ⊗≫
          ((Δ[Q] ▷ Q ≫ (α_ Q Q Q).hom ≫ Q ◁ μ[Q]) ≫ μ[Q]) ▷ P.X ⊗≫ 𝟙 _ := by
        rw [← whisker_exchange]; monoidal
    _ = moritaComp Q P.p P.p := by
        rw [← FrobeniusObj.mul_comul, Category.assoc, h, Category.comp_id]
        unfold moritaComp; monoidal
    _ = _ := P.idem

theorem rightUnitInvVal_rightUnitVal (P : MoritaDualObj Q) :
    moritaComp Q (rightUnitInvVal P) (rightUnitVal P) = P.p :=
  calc _ = 𝟙 _ ⊗≫ P.X ◁ Δ[Q] ⊗≫ P.X ◁ Δ[Q] ▷ Q ⊗≫ (P.p ▷ (Q ⊗ Q) ≫ (Q ⊗ P.X) ◁ μ[Q]) ⊗≫
          Q ◁ P.p ⊗≫ μ[Q] ▷ P.X ⊗≫ 𝟙 _ := by
        unfold rightUnitVal rightUnitInvVal moritaComp; monoidal
    _ = 𝟙 _ ⊗≫ P.X ◁ (Δ[Q] ≫ (Δ[Q] ▷ Q ≫ (α_ Q Q Q).hom ≫ Q ◁ μ[Q])) ⊗≫ P.p ▷ Q ⊗≫
          Q ◁ P.p ⊗≫ μ[Q] ▷ P.X ⊗≫ 𝟙 _ := by
        rw [← whisker_exchange]; monoidal
    _ = moritaComp Q P.p P.p := by
        rw [← FrobeniusObj.mul_comul, reassoc_of% h]
        unfold moritaComp; monoidal
    _ = _ := P.idem

/-- Müger's left unit constraint `1_B ⊗ (X, p) ≅ (X, p)` of `B`. -/
abbrev leftUnitIso (P : MoritaDualObj Q) :
    (MoritaDualObj.tensor Q).obj (unitObj h, P) ≅ P :=
  isoOfInverse (leftUnitVal P) (leftUnitInvVal P) (leftUnitVal_comp P) (comp_leftUnitInvVal P)
    (leftUnitVal_leftUnitInvVal P) (leftUnitInvVal_leftUnitVal h P)

/-- Müger's right unit constraint `(X, p) ⊗ 1_B ≅ (X, p)` of `B`. -/
abbrev rightUnitIso (P : MoritaDualObj Q) :
    (MoritaDualObj.tensor Q).obj (P, unitObj h) ≅ P :=
  isoOfInverse (rightUnitVal P) (rightUnitInvVal P) (rightUnitVal_comp P) (comp_rightUnitInvVal P)
    (rightUnitVal_rightUnitInvVal P) (rightUnitInvVal_rightUnitVal h P)

omit h

/-- The reassociation `(XQY)QZ ≅ XQ(YQZ)`. -/
abbrev reassoc (X Y Z : C) : (X ⊗ Q ⊗ Y) ⊗ Q ⊗ Z ≅ X ⊗ Q ⊗ Y ⊗ Q ⊗ Z :=
  α_ X (Q ⊗ Y) (Q ⊗ Z) ≪≫ whiskerLeftIso X (α_ Q Y (Q ⊗ Z))

/-- `(s × t) × u` is `s × (t × u)`, reassociated. -/
theorem moritaTensorHom_assoc {X X' Y Y' Z Z' : C} (s : X ⊗ Q ⟶ Q ⊗ X') (t : Y ⊗ Q ⟶ Q ⊗ Y')
    (u : Z ⊗ Q ⟶ Q ⊗ Z') :
    moritaTensorHom Q (moritaTensorHom Q s t) u ≫ Q ◁ (reassoc X' Y' Z').hom =
      (reassoc X Y Z).hom ▷ Q ≫ moritaTensorHom Q s (moritaTensorHom Q t u) := by
  let R : (Y' ⊗ Q) ⊗ Z ⊗ Q ⟶ Y' ⊗ Q ⊗ Z' := 𝟙 _ ⊗≫ (Y' ⊗ Q) ◁ u ⊗≫ Y' ◁ μ[Q] ▷ Z' ⊗≫ 𝟙 _
  calc _ = 𝟙 _ ⊗≫ (X ⊗ Q ⊗ Y) ◁ Δ[Q] ▷ (Z ⊗ Q) ⊗≫ X ◁ Δ[Q] ▷ ((Y ⊗ Q) ⊗ Q ⊗ Z ⊗ Q) ⊗≫
          s ▷ (Q ⊗ (Y ⊗ Q) ⊗ Q ⊗ Z ⊗ Q) ⊗≫ (Q ⊗ X' ⊗ Q) ◁ t ▷ (Q ⊗ Z ⊗ Q) ⊗≫
          (Q ⊗ X') ◁ (μ[Q] ▷ ((Y' ⊗ Q) ⊗ Z ⊗ Q) ≫ Q ◁ R) ⊗≫ 𝟙 _ := by
        unfold moritaTensorHom; simp only [R, reassoc, Iso.trans_hom, whiskerLeftIso_hom]; monoidal
    _ = 𝟙 _ ⊗≫ X ◁ ((Q ◁ Y ◁ Δ[Q] ≫ Δ[Q] ▷ (Y ⊗ Q ⊗ Q)) ▷ (Z ⊗ Q)) ⊗≫
          s ▷ (Q ⊗ (Y ⊗ Q) ⊗ Q ⊗ Z ⊗ Q) ⊗≫ (Q ⊗ X' ⊗ Q) ◁ t ▷ (Q ⊗ Z ⊗ Q) ⊗≫
          (Q ⊗ X' ⊗ Q ⊗ Q) ◁ R ⊗≫ (Q ⊗ X') ◁ μ[Q] ▷ (Y' ⊗ Q ⊗ Z') ⊗≫ 𝟙 _ := by
        rw [← whisker_exchange]; monoidal
    _ = 𝟙 _ ⊗≫ X ◁ Δ[Q] ▷ (Y ⊗ Q ⊗ Z ⊗ Q) ⊗≫
          (X ⊗ Q) ◁ Q ◁ Y ◁ Δ[Q] ▷ (Z ⊗ Q) ⊗≫
          s ▷ (Q ⊗ (Y ⊗ Q) ⊗ Q ⊗ Z ⊗ Q) ⊗≫ (Q ⊗ X' ⊗ Q) ◁ t ▷ (Q ⊗ Z ⊗ Q) ⊗≫
          (Q ⊗ X' ⊗ Q ⊗ Q) ◁ R ⊗≫ (Q ⊗ X') ◁ μ[Q] ▷ (Y' ⊗ Q ⊗ Z') ⊗≫ 𝟙 _ := by
        rw [whisker_exchange]; monoidal
    _ = 𝟙 _ ⊗≫ X ◁ Δ[Q] ▷ (Y ⊗ Q ⊗ Z ⊗ Q) ⊗≫
          ((X ⊗ Q) ◁ (Q ◁ Y ◁ Δ[Q] ▷ (Z ⊗ Q)) ≫ s ▷ (Q ⊗ Y ⊗ (Q ⊗ Q) ⊗ Z ⊗ Q)) ⊗≫
          (Q ⊗ X' ⊗ Q) ◁ t ▷ (Q ⊗ Z ⊗ Q) ⊗≫
          (Q ⊗ X' ⊗ Q ⊗ Q) ◁ R ⊗≫ (Q ⊗ X') ◁ μ[Q] ▷ (Y' ⊗ Q ⊗ Z') ⊗≫ 𝟙 _ := by monoidal
    _ = _ := by
        rw [whisker_exchange]; unfold moritaTensorHom
        simp only [R, reassoc, Iso.trans_hom, whiskerLeftIso_hom]; monoidal

/-- Müger's associativity constraint `((X, p) ⊗ (Y, q)) ⊗ (Z, r) ≅ (X, p) ⊗ ((Y, q) ⊗ (Z, r))`
of `B`, by reassociation. -/
theorem nonempty_associatorIso (P P' P'' : MoritaDualObj Q) :
    Nonempty ((MoritaDualObj.tensor Q).obj ((MoritaDualObj.tensor Q).obj (P, P'), P'') ≅
      (MoritaDualObj.tensor Q).obj (P, (MoritaDualObj.tensor Q).obj (P', P''))) := by
  have hA := moritaTensorHom_assoc P.p P'.p P''.p
  have hL := ((MoritaDualObj.tensor Q).obj ((MoritaDualObj.tensor Q).obj (P, P'), P'')).idem
  have hR := ((MoritaDualObj.tensor Q).obj (P, (MoritaDualObj.tensor Q).obj (P', P''))).idem
  dsimp only [MoritaDualObj.tensor] at hL hR
  set L := moritaTensorHom Q (moritaTensorHom Q P.p P'.p) P''.p
  set R := moritaTensorHom Q P.p (moritaTensorHom Q P'.p P''.p)
  set A := reassoc P.X P'.X P''.X
  have hA' : R ≫ Q ◁ A.inv = A.inv ▷ Q ≫ L := by
    rw [← cancel_epi (A.hom ▷ Q), ← reassoc_of% hA]
    simp
  refine ⟨isoOfInverse (L ≫ Q ◁ A.hom) (R ≫ Q ◁ A.inv) ?_ ?_ ?_ ?_⟩
  · change moritaComp Q (L ≫ Q ◁ A.hom) R = _
    rw [moritaComp_whisker_middle, ← hA, moritaComp_whisker_right, hL]
    rfl
  · change moritaComp Q R (R ≫ Q ◁ A.inv) = _
    rw [moritaComp_whisker_right, hR]
    rfl
  · change moritaComp Q (L ≫ Q ◁ A.hom) (R ≫ Q ◁ A.inv) = L
    rw [moritaComp_whisker_middle, hA', ← comp_whiskerRight_assoc, A.hom_inv_id,
      MonoidalCategory.id_whiskerRight, Category.id_comp, hL]
  · change moritaComp Q (R ≫ Q ◁ A.inv) (L ≫ Q ◁ A.hom) = R
    rw [moritaComp_whisker_middle, hA, ← comp_whiskerRight_assoc, A.inv_hom_id,
      MonoidalCategory.id_whiskerRight, Category.id_comp, hR]

end UnitObject

end CategoryTheory.MoritaContextSanity

namespace CategoryTheory.MoritaContextSanity

open Prep FrobeniusObj

attribute [local instance] Prep.frobQQ

/-- The hypothesis `w′w = id` holds for `Q = ℚ²`. -/
theorem comul_mul_QQ : Δ[QQ] ≫ μ[QQ] = 𝟙 QQ := by
  ext : 1
  refine LinearMap.ext fun ⟨x, y⟩ => ?_
  change LinearMap.mul' ℚ (ℚ × ℚ) (comulQQ (x, y)) = (x, y)
  simp [comulQQ, e0, e1]

/-- For `Q = ℚ²`, where `w′w = id`, the unit object of `B` is `(ℚ, id_{ℚ²})`, the diagonal
bimodule, whose endomorphisms are the diagonal matrices; it is not `(ℚ, ι_ℚ)`. -/
theorem unitObj_QQ :
    unitObj comul_mul_QQ = diagDualObj ∧ (unitObj comul_mul_QQ).p ≠ iotaQQ (𝟙_ (ModuleCat.{0} ℚ)) := by
  have h1 : matQQ 1 0 0 1 = 𝟙 QQ := by
    ext : 1
    exact LinearMap.ext fun ⟨x, y⟩ => by simp [matQQ]
  refine ⟨by simp only [diagDualObj, h1], ?_⟩
  change unitHom QQ (𝟙 QQ) ≠ _
  rw [iotaQQ_unit, ← h1, Ne, (unitHom_injective QQ).eq_iff, matQQ_inj]
  norm_num

end CategoryTheory.MoritaContextSanity

namespace CategoryTheory.MoritaContextSanity

section Canonical

open FrobeniusObj

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-- An endomorphism of `𝟙` as a scalar on `X`, acting from the left. -/
abbrev scalarHom (c : 𝟙_ C ⟶ 𝟙_ C) (X : C) : X ⟶ X :=
  (λ_ X).inv ≫ c ▷ X ≫ (λ_ X).hom

/-- Scalars commute with every morphism. -/
theorem scalarHom_naturality (c : 𝟙_ C ⟶ 𝟙_ C) {X Y : C} (f : X ⟶ Y) :
    f ≫ scalarHom c Y = scalarHom c X ≫ f := by
  simp only [scalarHom, Category.assoc, leftUnitor_inv_naturality_assoc,
    ← leftUnitor_naturality, whisker_exchange_assoc]

/-- Scalars compose as endomorphisms of `𝟙`. -/
theorem scalarHom_comp (c d : 𝟙_ C ⟶ 𝟙_ C) (X : C) :
    scalarHom c X ≫ scalarHom d X = scalarHom (c ≫ d) X := by
  simp [scalarHom]

/-- The scalar `1`. -/
theorem scalarHom_id (X : C) : scalarHom (𝟙 (𝟙_ C)) X = 𝟙 X := by
  simp [scalarHom]

/-- A scalar of a tensor product acts on its left factor. -/
theorem scalarHom_whiskerRight (c : 𝟙_ C ⟶ 𝟙_ C) (X Y : C) :
    scalarHom c X ▷ Y = scalarHom c (X ⊗ Y) := by
  unfold scalarHom; monoidal

variable [IsEndUnitLinear C]

/-- With scalars central, a scalar of a tensor product acts on its right factor as well. -/
theorem whiskerLeft_scalarHom (c : 𝟙_ C ⟶ 𝟙_ C) (X Y : C) :
    X ◁ scalarHom c Y = scalarHom c (X ⊗ Y) := by
  have h : scalarHom c X = (ρ_ X).inv ≫ X ◁ c ≫ (ρ_ X).hom := by
    simpa [scalarHom] using IsEndUnitLinear.tensorHom_eq c (𝟙 X)
  rw [← scalarHom_whiskerRight, h]
  unfold scalarHom; monoidal

variable {Q : C} [FrobeniusObj Q] {l m : 𝟙_ C ⟶ 𝟙_ C} (h : Δ[Q] ≫ μ[Q] = scalarHom l Q)
include h

/-- For `w′w = l · id_Q` and `m = l⁻¹`, the scalar `m · id_Q`, read as a morphism `1Q ⟶ Q1`, is
idempotent for `•`. -/
theorem moritaComp_unitHom_scalar (hml : l ≫ m = 𝟙 _) :
    moritaComp Q (unitHom Q (scalarHom m Q)) (unitHom Q (scalarHom m Q)) =
      unitHom Q (scalarHom m Q) := by
  calc _ = unitHom Q (Δ[Q] ≫ scalarHom m Q ▷ Q ≫ Q ◁ scalarHom m Q ≫ μ[Q]) :=
        moritaComp_unitHom Q (scalarHom m Q) (scalarHom m Q)
    _ = unitHom Q (((Δ[Q] ≫ μ[Q]) ≫ scalarHom m Q) ≫ scalarHom m Q) := by
        rw [scalarHom_whiskerRight, whiskerLeft_scalarHom, ← scalarHom_naturality m μ[Q],
          ← Category.assoc (scalarHom m (Q ⊗ Q)), ← scalarHom_naturality m μ[Q]]
        simp only [Category.assoc]
    _ = _ := by rw [h, scalarHom_comp, hml, scalarHom_id, Category.id_comp]

omit h in
/-- The identity of `1_B ⊗ (X, p)` for a canonical Frobenius algebra: `m` times that for
`w′w = id`. -/
theorem scalar_moritaTensorHom (P : MoritaDualObj Q) :
    moritaTensorHom Q (unitHom Q (scalarHom m Q)) P.p =
      moritaTensorHom Q (unitHom Q (𝟙 Q)) P.p ≫ Q ◁ scalarHom m (𝟙_ C ⊗ Q ⊗ P.X) := by
  have hu : unitHom Q (scalarHom m Q) = unitHom Q (𝟙 Q) ≫ Q ◁ scalarHom m (𝟙_ C) := by
    rw [whiskerLeft_scalarHom, scalarHom_naturality]
    simp only [unitHom, Category.id_comp]
    rw [← Category.assoc (scalarHom _ _), ← scalarHom_naturality, Category.assoc,
      ← Category.assoc, scalarHom_naturality]
  rw [hu, ← scalarHom_whiskerRight m (𝟙_ C) (Q ⊗ P.X)]
  calc _ = 𝟙 _ ⊗≫ 𝟙_ C ◁ Δ[Q] ▷ (P.X ⊗ Q) ⊗≫ unitHom Q (𝟙 Q) ▷ (Q ⊗ P.X ⊗ Q) ⊗≫
        Q ◁ (scalarHom m (𝟙_ C) ▷ (Q ⊗ P.X ⊗ Q) ≫ 𝟙_ C ◁ Q ◁ P.p) ⊗≫
        (Q ⊗ 𝟙_ C) ◁ μ[Q] ▷ P.X ⊗≫ 𝟙 _ := by
        unfold moritaTensorHom; monoidal
    _ = 𝟙 _ ⊗≫ 𝟙_ C ◁ Δ[Q] ▷ (P.X ⊗ Q) ⊗≫ unitHom Q (𝟙 Q) ▷ (Q ⊗ P.X ⊗ Q) ⊗≫
        (Q ⊗ 𝟙_ C ⊗ Q) ◁ P.p ⊗≫
        Q ◁ (scalarHom m (𝟙_ C) ▷ ((Q ⊗ Q) ⊗ P.X) ≫ 𝟙_ C ◁ μ[Q] ▷ P.X) ⊗≫ 𝟙 _ := by
        rw [← whisker_exchange]; monoidal
    _ = _ := by
        rw [← whisker_exchange]; unfold moritaTensorHom; monoidal

omit [IsEndUnitLinear C] in
/-- For a canonical Frobenius algebra, `p`, then `w`, composed with `p`, then `w′`, is `l · p`. -/
theorem leftUnitInvVal_leftUnitVal_scalar (P : MoritaDualObj Q) :
    moritaComp Q (leftUnitInvVal P) (leftUnitVal P) = P.p ≫ scalarHom l (Q ⊗ P.X) :=
  calc _ = 𝟙 _ ⊗≫ P.X ◁ Δ[Q] ⊗≫ P.p ▷ Q ⊗≫ (Δ[Q] ▷ (P.X ⊗ Q) ≫ (Q ⊗ Q) ◁ P.p) ⊗≫
          (Q ◁ μ[Q]) ▷ P.X ⊗≫ μ[Q] ▷ P.X ⊗≫ 𝟙 _ := by
        unfold leftUnitVal leftUnitInvVal moritaComp; monoidal
    _ = 𝟙 _ ⊗≫ P.X ◁ Δ[Q] ⊗≫ P.p ▷ Q ⊗≫ Q ◁ P.p ⊗≫
          ((Δ[Q] ▷ Q ≫ (α_ Q Q Q).hom ≫ Q ◁ μ[Q]) ≫ μ[Q]) ▷ P.X ⊗≫ 𝟙 _ := by
        rw [← whisker_exchange]; monoidal
    _ = moritaComp Q P.p P.p ≫ scalarHom l Q ▷ P.X := by
        rw [← FrobeniusObj.mul_comul, Category.assoc, h]
        unfold moritaComp; monoidal
    _ = _ := by rw [P.idem, scalarHom_whiskerRight]

omit h

/-- Over a canonical Frobenius algebra `B` has a unit object: with `w′w = l · id_Q` it is
`(1, l⁻¹ · id_Q)`, and `1_B ⊗ (X, p) ≅ (X, p)` for every object. -/
theorem exists_unitObj_of_isCanonical [IsCanonical Q] :
    ∃ U : MoritaDualObj Q, U.X = 𝟙_ C ∧
      ∀ P : MoritaDualObj Q, Nonempty ((MoritaDualObj.tensor Q).obj (U, P) ≅ P) := by
  obtain ⟨l, hl, h⟩ := IsCanonical.exists_comul_mul (Q := Q)
  have hml : l ≫ inv l = 𝟙 _ := IsIso.hom_inv_id l
  refine ⟨⟨𝟙_ C, unitHom Q (scalarHom (inv l) Q), moritaComp_unitHom_scalar h hml⟩, rfl,
    fun P => ?_⟩
  have hp : scalarHom (inv l) P.X ▷ Q ≫ P.p = P.p ≫ Q ◁ scalarHom (inv l) P.X := by
    rw [scalarHom_whiskerRight, whiskerLeft_scalarHom, scalarHom_naturality]
  refine ⟨isoOfInverse (leftUnitVal P ≫ Q ◁ scalarHom (inv l) P.X) (leftUnitInvVal P) ?_
    (comp_leftUnitInvVal P) ?_ ?_⟩
  · exact (moritaComp_whisker_middle Q _ _ P.p).trans ((congrArg (moritaComp Q _) hp).trans
      ((moritaComp_whisker_right Q _ P.p _).trans
        (congrArg (· ≫ Q ◁ scalarHom (inv l) P.X) (leftUnitVal_comp P))))
  · have hb : scalarHom (inv l) P.X ▷ Q ≫ leftUnitInvVal P =
        leftUnitInvVal P ≫ Q ◁ scalarHom (inv l) (𝟙_ C ⊗ Q ⊗ P.X) := by
      rw [scalarHom_whiskerRight, whiskerLeft_scalarHom, scalarHom_naturality]
    exact (moritaComp_whisker_middle Q _ _ _).trans ((congrArg (moritaComp Q _) hb).trans
      ((moritaComp_whisker_right Q _ _ _).trans
        ((congrArg (· ≫ Q ◁ scalarHom (inv l) _) (leftUnitVal_leftUnitInvVal P)).trans
          (scalar_moritaTensorHom P).symm)))
  · refine (moritaComp_whisker_right Q _ _ _).trans
      ((congrArg (· ≫ Q ◁ scalarHom (inv l) P.X) (leftUnitInvVal_leftUnitVal_scalar h P)).trans ?_)
    rw [whiskerLeft_scalarHom, Category.assoc, scalarHom_comp, hml, scalarHom_id,
      Category.comp_id]

end Canonical

end CategoryTheory.MoritaContextSanity
