/-
The values of sentences and paragraphs do not depend on the chosen adjoint inverses of the structure
1-cells, up to a canonical conjugation.
-/
import Canon.CategoryTheory.Bicategory.Monoidal.FreeSymmetric.Eval
import Canon.Lemmas.Bicategory.FreeSymmetric.IdInverse

/-!
# Chosen adjoint inverses are harmless

An interpretation `κ` of a symmetric monoidal 2-computad in a symmetric monoidal bicategory `N`
reads the formal inverse `x*` of each structure 1-cell `x` as an adjoint inverse of its own choice
(`SymmetricMonoidalBicat.InverseChoice`). The functions `SymMonBicat.evalSentence` and
`SymMonBicat.evalParagraph` read it as the adjoint inverse that `N` carries. The two values of a
binary sentence `f` are joined by an invertible 2-cell `sentenceIso f`, made of the comparisons
`InverseChoice.invIso`, and these 2-cells commute with the values of all paragraphs.

* `AdditionalLemmas.evalSymbol₂_comp_sentenceIso`: they commute with the values of the symbols of
  Table 2.5.
* `AdditionalLemmas.evalParagraph_eq_iff`: two paragraphs have the same value under `κ` exactly when
  they have the same value with the adjoint inverses of `N`.
* `AdditionalLemmas.withInverses`: the interpretation with given adjoint inverses and given values of the
  generators.
-/

universe u

open CategoryTheory Bicategory CategoryTheory.Bicategory
open scoped Pseudofunctor.StrongTrans CategoryTheory.Prod

namespace AdditionalLemmas

section Adjunctions

variable {B : Type*} [Bicategory B] {a b : B} {f : a ⟶ b}

/-- The comparison `g ⟶ g'` of two adjoint inverses of `f`, built from the unit of `g'` and the
counit of `g`, carries the unit of `g` to that of `g'`. -/
theorem unit_comp_inverseComparison {g g' : b ⟶ a} (η : 𝟙 a ⟶ f ≫ g) (ε : g ≫ f ⟶ 𝟙 b)
    (h : leftZigzag η ε = (λ_ f).hom ≫ (ρ_ f).inv) (η' : 𝟙 a ⟶ f ≫ g') :
    η ≫ f ◁ ((ρ_ g).inv ≫ g ◁ η' ≫ (α_ g f g').inv ≫ ε ▷ g' ≫ (λ_ g').hom) = η' := by
  calc
    _ = 𝟙 _ ⊗≫ (η ▷ 𝟙 a ≫ (f ≫ g) ◁ η') ⊗≫ f ◁ ε ▷ g' ⊗≫ 𝟙 _ := by bicategory
    _ = η' ⊗≫ leftZigzag η ε ▷ g' ⊗≫ 𝟙 _ := by rw [← whisker_exchange]; bicategory
    _ = η' := by rw [h]; bicategory

/-- The comparison `g ⟶ g'` of two adjoint inverses of `f`, built from the unit of `g'` and the
counit of `g`, carries the counit of `g'` back to that of `g`. -/
theorem inverseComparison_comp_counit {g g' : b ⟶ a} (ε : g ≫ f ⟶ 𝟙 b) (η' : 𝟙 a ⟶ f ≫ g')
    (ε' : g' ≫ f ⟶ 𝟙 b) (h : leftZigzag η' ε' = (λ_ f).hom ≫ (ρ_ f).inv) :
    ((ρ_ g).inv ≫ g ◁ η' ≫ (α_ g f g').inv ≫ ε ▷ g' ≫ (λ_ g').hom) ▷ f ≫ ε' = ε := by
  calc
    _ = 𝟙 _ ⊗≫ g ◁ η' ▷ f ⊗≫ (ε ▷ (g' ≫ f) ≫ 𝟙 b ◁ ε') ⊗≫ 𝟙 _ := by bicategory
    _ = 𝟙 _ ⊗≫ g ◁ leftZigzag η' ε' ⊗≫ ε ⊗≫ 𝟙 _ := by rw [← whisker_exchange]; bicategory
    _ = ε := by rw [h]; bicategory

/-- Mathlib's correction of a counit leaves the counit of an adjoint equivalence as it is. -/
theorem adjointifyCounit_eq {g : b ⟶ a} (η : 𝟙 a ≅ f ≫ g) (ε : g ≫ f ≅ 𝟙 b)
    (h : leftZigzag η.hom ε.hom = (λ_ f).hom ≫ (ρ_ f).inv) : adjointifyCounit η ε = ε := by
  have h' : rightZigzagIso ε.symm η.symm = ρ_ f ≪≫ (λ_ f).symm := by
    rw [← leftZigzagIso_symm, (Iso.ext h : leftZigzagIso η ε = λ_ f ≪≫ (ρ_ f).symm)]; rfl
  ext
  simp [adjointifyCounit, h']

/-- The counit of a component of an adjoint equivalence of homomorphisms is the component of its
counit. -/
theorem appEquivalence_counit {C : Type*} [Bicategory C] {F G : B ⥤ᵖ C} (e : F ≌ G) (x : B) :
    (e.appEquivalence x).counit = e.counitAppIso x :=
  adjointifyCounit_eq (e.unitAppIso x) (e.counitAppIso x) (e.appAdjunction x).left_triangle

/-- The counit of the reverse of an adjoint equivalence is the inverse of its unit. -/
theorem symm_counit (e : a ≌ b) : e.symm.counit = e.unit.symm :=
  adjointifyCounit_eq e.counit.symm e.unit.symm (by
    rw [← leftZigzagIso_hom, ← rightZigzagIso_symm, e.right_triangle]; rfl)

end Adjunctions

section Squares

variable {M : Type*} [Bicategory M] {a b c d : M}

/-- If `θ` carries the unit `η` to `η'`, and `s`, `t` carry `η'` to `η''`, then `s` and `θ ≫ t`
carry `η` to `η''`. -/
theorem unit_square_trans {f f' : a ⟶ b} {g g' g'' : b ⟶ a} (s : f ⟶ f') (t : g' ⟶ g'')
    (θ : g ⟶ g') {η : 𝟙 a ⟶ f ≫ g} {η' : 𝟙 a ⟶ f ≫ g'} {η'' : 𝟙 a ⟶ f' ≫ g''}
    (h : η ≫ f ◁ θ = η') (h' : η' ≫ s ▷ g' ≫ f' ◁ t = η'') :
    η ≫ s ▷ g ≫ f' ◁ (θ ≫ t) = 𝟙 _ ≫ η'' := by
  rw [Category.id_comp, ← h', ← h, whiskerLeft_comp, Category.assoc, whisker_exchange_assoc]

/-- If `θ` carries the counit `ε'` back to `ε`, and `s`, `t` carry `ε''` back to `ε'`, then `s` and
`θ ≫ t` carry `ε''` back to `ε`. -/
theorem counit_square_trans {f f' : a ⟶ b} {g g' g'' : b ⟶ a} (s : f ⟶ f') (t : g' ⟶ g'')
    (θ : g ⟶ g') {ε : g ≫ f ⟶ 𝟙 b} {ε' : g' ≫ f ⟶ 𝟙 b} {ε'' : g'' ≫ f' ⟶ 𝟙 b}
    (h : θ ▷ f ≫ ε' = ε) (h' : t ▷ f ≫ g'' ◁ s ≫ ε'' = ε') :
    ε ≫ 𝟙 _ = ((θ ≫ t) ▷ f ≫ g'' ◁ s) ≫ ε'' := by
  rw [Category.comp_id, ← h, ← h', comp_whiskerRight, Category.assoc, Category.assoc]

/-- Whiskered identities after a 2-cell change nothing. -/
theorem comp_whisker_id {f : a ⟶ b} {g : b ⟶ a} {η η' : 𝟙 a ⟶ f ≫ g} (h : η = η') :
    η ≫ 𝟙 f ▷ g ≫ f ◁ 𝟙 g = η' := by
  rw [h, id_whiskerRight, whiskerLeft_id, Category.comp_id, Category.comp_id]

/-- Whiskered identities before a 2-cell change nothing. -/
theorem whisker_id_comp {f : a ⟶ b} {g : b ⟶ a} {ε ε' : g ≫ f ⟶ 𝟙 b} (h : ε = ε') :
    𝟙 g ▷ f ≫ g ◁ 𝟙 f ≫ ε = ε' := by
  rw [h, id_whiskerRight, whiskerLeft_id, Category.id_comp, Category.id_comp]

/-- The inverse right unitor of an identity, in the form of the unit of the identity adjunction. -/
theorem rightUnitor_id_inv (a : M) : (ρ_ (𝟙 a)).inv = 𝟙 (𝟙 a) ≫ (λ_ (𝟙 a)).inv := by
  rw [Category.id_comp, unitors_inv_equal]

/-- The naturality squares of the associator commute with 2-cells in its three arguments. -/
theorem assocNat_square (S : TensorAssociator M) {X X' Y Y' Z Z' : M} {f f₁ : X ⟶ X'}
    {g g₁ : Y ⟶ Y'} {h h₁ : Z ⟶ Z'} (u : f ⟶ f₁) (v : g ⟶ g₁) (w : h ⟶ h₁) :
    tensorMap₂ S.tensor (tensorMap₂ S.tensor u v) w ▷ S.assocApp X' Y' Z' ≫
        (S.assocNat f₁ g₁ h₁).hom =
      (S.assocNat f g h).hom ≫
        S.assocApp X Y Z ◁ tensorMap₂ S.tensor u (tensorMap₂ S.tensor v w) :=
  S.associator.hom.naturality_naturality
    (show ((f ×ₘ g) ×ₘ h) ⟶ ((f₁ ×ₘ g₁) ×ₘ h₁) from (u ×ₘ v) ×ₘ w)

/-- The naturality squares of the braiding commute with 2-cells in its two arguments. -/
theorem bNat_square {S : TensorAssociator M} (β : Braiding S) {X X' Y Y' : M} {f f₁ : X ⟶ X'}
    {g g₁ : Y ⟶ Y'} (u : f ⟶ f₁) (v : g ⟶ g₁) :
    tensorMap₂ S.tensor u v ▷ β.bApp X' Y' ≫ (β.bNat f₁ g₁).hom =
      (β.bNat f g).hom ≫ β.bApp X Y ◁ tensorMap₂ S.tensor v u :=
  β.hom.naturality_naturality (show (f ×ₘ g) ⟶ (f₁ ×ₘ g₁) from u ×ₘ v)

/-- The inverse of the mate of a square, written out. -/
theorem mateNatIso_symm {b' : M} {u : a ⟶ c} {u' : c ⟶ a} {v : b ⟶ b'} {v' : b' ⟶ b}
    {p : a ⟶ b} {q : c ⟶ b'} (ε : u' ≫ u ≅ 𝟙 c) (η' : 𝟙 b ≅ v ≫ v') (n : p ≫ v ≅ u ≫ q) :
    (mateNatIso ε η' n).symm =
      whiskerLeftIso u' ((ρ_ p).symm ≪≫ whiskerLeftIso p η' ≪≫ (α_ _ _ _).symm ≪≫
        whiskerRightIso n v' ≪≫ α_ _ _ _) ≪≫ (α_ _ _ _).symm ≪≫ whiskerRightIso ε _ ≪≫ λ_ _ := by
  ext
  simp [mateNatIso]

/-- The mate of a 2-cell `t : l ≫ x ≅ r` along an equivalence `r' ⊣ r` and an inverse `y` of `x`,
written in two ways. -/
theorem symm_mate_eq {r' : a ⟶ b} {r : b ⟶ a} {l : b ⟶ c} {x : c ⟶ a} {y : a ⟶ c} {z z' : c ⟶ c}
    (ε : r' ≫ r ≅ 𝟙 a) (t : l ≫ x ≅ r) (e₁ : x ≫ y ≅ z) (e₂ : z ≅ z') (e₃ : z' ≅ 𝟙 c) :
    (whiskerLeftIso r' ((ρ_ l).symm ≪≫ whiskerLeftIso l (e₃.symm ≪≫ e₂.symm ≪≫ e₁.symm) ≪≫
        (α_ _ _ _).symm ≪≫ whiskerRightIso t y) ≪≫ (α_ _ _ _).symm ≪≫ whiskerRightIso ε y ≪≫
        λ_ y).symm =
      (λ_ _).symm ≪≫ whiskerRightIso ε.symm _ ≪≫
        whiskerRightIso (whiskerLeftIso r' t.symm) _ ≪≫ α_ _ _ _ ≪≫
        whiskerLeftIso _ (α_ _ _ _ ≪≫ whiskerLeftIso _ (e₁ ≪≫ e₂ ≪≫ e₃) ≪≫ ρ_ _) := by
  ext
  simp

/-- A 2-cell `S`, carried along changes of three of the 1-cells at its boundary, commutes with
these changes. -/
theorem hexS_square {e k₀ : M} {i i' : a ⟶ b} {x : b ⟶ c} {k k' : c ⟶ d} {y : a ⟶ e}
    {j j' : e ⟶ k₀} {z : k₀ ⟶ d} (u : i ≅ i') (w : k ≅ k') (v : j ≅ j')
    (S : i' ≫ x ≫ k' ≅ y ≫ j' ≫ z) {p : y ⟶ y} {q : z ⟶ z} (hp : p = 𝟙 y) (hq : q = 𝟙 z) :
    (whiskerRightIso u (x ≫ k) ≪≫ whiskerLeftIso i' (whiskerLeftIso x w) ≪≫ S ≪≫
        whiskerLeftIso y (whiskerRightIso v.symm z)).hom ≫
        p ▷ (j ≫ z) ≫ y ◁ ((v.hom ≫ 𝟙 j') ▷ z ≫ j' ◁ q) =
      ((u.hom ≫ 𝟙 i') ▷ (x ≫ k) ≫ i' ◁ (𝟙 x ▷ k ≫ x ◁ (w.hom ≫ 𝟙 k'))) ≫ S.hom := by
  simp [hp, hq]

end Squares

section Conjugation

variable {C : Type*} [Category C] {f g h f' g' h' : C}

/-- Vertical composition of two commutative squares. -/
theorem vcomp_square {u : f ⟶ g} {v : g ⟶ h} {u' : f' ⟶ g'} {v' : g' ⟶ h'} {X : f ⟶ f'}
    {Y : g ⟶ g'} {Z : h ⟶ h'} (hu : u ≫ Y = X ≫ u') (hv : v ≫ Z = Y ≫ v') :
    (u ≫ v) ≫ Z = X ≫ u' ≫ v' := by
  rw [Category.assoc, hv, reassoc_of% hu]

/-- A commutative square with two invertible opposite sides, read backwards. -/
theorem inv_square {e : f ≅ g} {e' : f' ≅ g'} {X : f ⟶ f'} {Y : g ⟶ g'}
    (h : e.hom ≫ Y = X ≫ e'.hom) : e.inv ≫ X = Y ≫ e'.inv := by
  rw [Iso.inv_comp_eq, ← Category.assoc, h, Category.assoc, e'.hom_inv_id, Category.comp_id]

/-- Parallel sides of two commutative squares with the same invertible sides are equal exactly when
the opposite sides are. -/
theorem eq_iff_of_squares {u v : f ⟶ g} {u' v' : f' ⟶ g'} (X : f ≅ f') (Y : g ≅ g')
    (hu : u ≫ Y.hom = X.hom ≫ u') (hv : v ≫ Y.hom = X.hom ≫ v') : u = v ↔ u' = v' := by
  rw [← cancel_mono Y.hom, hu, hv, cancel_epi]

/-- Conjugation by invertible morphisms, there and back. -/
theorem inv_conj_hom (X : f ≅ f') (Y : g ≅ g') (u : f' ⟶ g') :
    X.inv ≫ (X.hom ≫ u ≫ Y.inv) ≫ Y.hom = u := by
  simp

end Conjugation

/-- A symmetric monoidal bicategory in the bundle in which the constituents of the monoidal part are
one field. -/
abbrev toSymMonBicat (N : SymmetricMonoidalBicat.{u, u, u}) : SymMonBicat.{u, u, u} where
  carrier := N.carrier
  monoidal :=
    { toTensorAssociator := N.tensor
      pentagonator := N.pentagonator
      associahedron := N.associahedron
      tensorUnit := N.unit
      twoUnitors := N.unitors
      unitPrism₂ := N.unitPrism₂
      unitPrism₃ := N.unitPrism₃ }
  sylleptic := N.str.toSyllepticMonoidalBicategory
  isSymmetric := N.str.symmetric

variable (N : SymmetricMonoidalBicat.{u, u, u}) {G₀ : Type u} (o : G₀ → N.carrier)
  (ι : N.InverseChoice o) {G₁ : FreeMonoidalCategory G₀ → FreeMonoidalCategory G₀ → Type u}
  (m : ∀ {a b : FreeMonoidalCategory G₀}, G₁ a b → (N.evalObj o a ⟶ N.evalObj o b))

/- The values `N.evalObj o a` and `(toSymMonBicat N).evalWord o a` of a word `a` are given by the
same recursion. They agree by definition, but Lean sees this for a variable `a` only when it
unfolds both to the recursor. -/
set_option smartUnfolding false

/-- The equivalence named by a symbol of Table 2.4 has for its 1-cell the canonical value of the
symbol. -/
def symbolIso : {a b : FreeMonoidalCategory G₀} → (x : BinaryWord₁.Symbol G₀ a b) →
    ((N.evalSymbol₁ o x).hom ≅
      ((toSymMonBicat N).evalSymbolHom o x : N.evalObj o a ⟶ N.evalObj o b))
  | _, _, .id a => Iso.refl (𝟙 (N.evalObj o a))
  | _, _, .assoc a b c =>
    Iso.refl (N.tensor.associator.hom.app ((N.evalObj o a, N.evalObj o b), N.evalObj o c))
  | _, _, .leftUnitor a => Iso.refl (N.unit.leftUnitor.hom.app (N.evalObj o a))
  | _, _, .rightUnitor a => Iso.refl (N.unit.rightUnitor.inv.app (N.evalObj o a))
  | _, _, .braid a b => Iso.refl (N.str.braiding.hom.app (N.evalObj o a, N.evalObj o b))

/-- The equivalence named by a symbol `x` of Table 2.4 has for its inverse the canonical value of
the formal inverse `x*`. -/
def symbolInvIso : {a b : FreeMonoidalCategory G₀} → (x : BinaryWord₁.Symbol G₀ a b) →
    ((N.evalSymbol₁ o x).inv ≅
      ((toSymMonBicat N).evalSymbolInv o (fun _ => 𝟙 _) x : N.evalObj o b ⟶ N.evalObj o a))
  | _, _, .id a => Iso.refl (𝟙 (N.evalObj o a))
  | _, _, .assoc a b c =>
    Iso.refl (N.tensor.associator.inv.app ((N.evalObj o a, N.evalObj o b), N.evalObj o c))
  | _, _, .leftUnitor a => Iso.refl (N.unit.leftUnitor.inv.app (N.evalObj o a))
  | _, _, .rightUnitor a => Iso.refl (N.unit.rightUnitor.hom.app (N.evalObj o a))
  | _, _, .braid a b => Iso.refl (N.str.braiding.inv.app (N.evalObj o a, N.evalObj o b))

/-- The invertible 2-cell from the value of a binary sentence with the adjoint inverses chosen by
`ι` to its value with the adjoint inverses of `N`: at each formal inverse it is the comparison
`InverseChoice.invIso`. -/
noncomputable def sentenceIso : {a b : FreeMonoidalCategory G₀} → (f : BinarySentence G₁ a b) →
    (N.evalSentence o ι m f ≅
      ((toSymMonBicat N).evalSentence o m f : N.evalObj o a ⟶ N.evalObj o b))
  | _, _, .word (.gen f) => Iso.refl (m f)
  | _, _, .word (.sym x) => symbolIso N o x
  | _, _, .word (.symInv x) =>
    SymmetricMonoidalBicat.InverseChoice.invIso N o ι x ≪≫ symbolInvIso N o x
  | _, _, .comp f g => whiskerRightIso (sentenceIso g) _ ≪≫ whiskerLeftIso _ (sentenceIso f)
  | _, _, .tensor f g => N.tensor.tensorHomIso (sentenceIso f) (sentenceIso g)

/-- The comparison `x• ≅ x⁻¹` carries the chosen unit to the unit of the equivalence that `N`
carries. -/
theorem unit_comp_invIso {a b : FreeMonoidalCategory G₀} (x : BinaryWord₁.Symbol G₀ a b) :
    (ι.unit x).hom ≫ _ ◁ (SymmetricMonoidalBicat.InverseChoice.invIso N o ι x).hom =
      (N.evalSymbol₁ o x).unit.hom := by
  simpa [SymmetricMonoidalBicat.InverseChoice.invIso] using
    unit_comp_inverseComparison (ι.unit x).hom (ι.counit x).hom
      (congrArg Iso.hom (ι.left_triangle x)) (N.evalSymbol₁ o x).unit.hom

/-- The comparison `x• ≅ x⁻¹` carries the counit of the equivalence that `N` carries back to the
chosen counit. -/
theorem invIso_comp_counit {a b : FreeMonoidalCategory G₀} (x : BinaryWord₁.Symbol G₀ a b) :
    (SymmetricMonoidalBicat.InverseChoice.invIso N o ι x).hom ▷ _ ≫
      (N.evalSymbol₁ o x).counit.hom = (ι.counit x).hom := by
  simpa [SymmetricMonoidalBicat.InverseChoice.invIso] using
    inverseComparison_comp_counit (ι.counit x).hom (N.evalSymbol₁ o x).unit.hom
      (N.evalSymbol₁ o x).counit.hom (N.evalSymbol₁ o x).left_triangle_hom

/-- The unit of the equivalence named by a symbol `x` of Table 2.4 is the canonical value of
`η_x`. -/
theorem evalSymbol₁_unit {a b : FreeMonoidalCategory G₀} (x : BinaryWord₁.Symbol G₀ a b) :
    (N.evalSymbol₁ o x).unit.hom ≫ (symbolIso N o x).hom ▷ _ ≫ _ ◁ (symbolInvIso N o x).hom =
      (show 𝟙 (N.evalObj o a) ⟶ (toSymMonBicat N).evalSymbolHom o x ≫
          (toSymMonBicat N).evalSymbolInv o (fun _ => 𝟙 _) x from
        ((toSymMonBicat N).evalSymbolUnit o (fun _ => 𝟙 _) (fun _ => Iso.refl _) x).hom) := by
  cases x with
  | id a => exact comp_whisker_id (rightUnitor_id_inv (N.evalObj o a))
  | rightUnitor a =>
    exact comp_whisker_id (congrArg Iso.inv (appEquivalence_counit N.unit.rightUnitor _))
  | _ => exact comp_whisker_id rfl

/-- The counit of the equivalence named by a symbol `x` of Table 2.4 is the canonical value of
`ε_x`. -/
theorem evalSymbol₁_counit {a b : FreeMonoidalCategory G₀} (x : BinaryWord₁.Symbol G₀ a b) :
    (symbolInvIso N o x).hom ▷ _ ≫ _ ◁ (symbolIso N o x).hom ≫
      (show (toSymMonBicat N).evalSymbolInv o (fun _ => 𝟙 _) x ≫
          (toSymMonBicat N).evalSymbolHom o x ⟶ 𝟙 (N.evalObj o b) from
        ((toSymMonBicat N).evalSymbolCounit o (fun _ => 𝟙 _) (fun _ => Iso.refl _) x).hom) =
      (N.evalSymbol₁ o x).counit.hom := by
  cases x with
  | id a => exact whisker_id_comp (Category.comp_id (ρ_ (𝟙 (N.evalObj o a))).hom)
  | assoc a b c =>
    exact whisker_id_comp (congrArg Iso.hom (appEquivalence_counit N.tensor.associator _)).symm
  | leftUnitor a =>
    exact whisker_id_comp (congrArg Iso.hom (appEquivalence_counit N.unit.leftUnitor _)).symm
  | rightUnitor a =>
    exact whisker_id_comp (congrArg Iso.hom
      (symm_counit (N.unit.rightUnitor.appEquivalence (N.evalObj o a)))).symm
  | braid a b =>
    exact whisker_id_comp (congrArg Iso.hom (appEquivalence_counit N.str.braiding _)).symm

/-- The naturality symbol of `r` is read as the naturality 2-cell of `r• : A → A ⊗ 1`. -/
theorem evalSymbol₂_rightUnitNat {a b : FreeMonoidalCategory G₀} (f : BinarySentence G₁ a b) :
    N.evalSymbol₂ o ι m (.rightUnitNat f) =
      (N.unit.rightUnitor.inv.naturality (N.evalSentence o ι m f)).symm := by
  rw [Equivalence.inv_naturality_eq_mateNatIso, mateNatIso_symm,
    ← appEquivalence_counit N.unit.rightUnitor]
  rfl

/-- The symbol `μ` is read as the 2-cell `SymMonBicat.middleUnitorIso`. -/
theorem evalSymbol₂_middleUnitor (a b : FreeMonoidalCategory G₀) :
    N.evalSymbol₂ o ι m (.middleUnitor a b) =
      (toSymMonBicat N).middleUnitorIso (N.evalObj o a) (N.evalObj o b) := by
  rw [SymMonBicat.middleUnitorIso, ← appEquivalence_counit N.unit.rightUnitor]
  rfl

/-- The symbol `ρ` is read as the 2-cell `SymMonBicat.rightUnitorIso₂`. -/
theorem evalSymbol₂_rightUnitor₂ (a b : FreeMonoidalCategory G₀) :
    N.evalSymbol₂ o ι m (.rightUnitor₂ a b) =
      (toSymMonBicat N).rightUnitorIso₂ (N.evalObj o a) (N.evalObj o b) := by
  rw [SymMonBicat.rightUnitorIso₂, ← appEquivalence_counit N.unit.rightUnitor]
  refine Eq.trans ?_ (symm_mate_eq _ _ _ _ _)
  rfl

/-- The value of a symbol of Table 2.5 commutes with the change of the adjoint inverses. -/
theorem evalSymbol₂_comp_sentenceIso {a b : FreeMonoidalCategory G₀}
    {f g : BinarySentence G₁ a b} (x : BinaryWord₂.Symbol G₁ f g) :
    (N.evalSymbol₂ o ι m x).hom ≫ (sentenceIso N o ι m g).hom =
      (sentenceIso N o ι m f).hom ≫
        (show ((toSymMonBicat N).evalSentence o m f : N.evalObj o a ⟶ N.evalObj o b) ⟶
          (toSymMonBicat N).evalSentence o m g from ((toSymMonBicat N).evalSymbol₂ o m x).hom) := by
  cases x with
  | id f => exact (Category.id_comp _).trans (Category.comp_id _).symm
  | assocComp f f' f'' => exact associator_inv_square _ _ _
  | rightUnitComp f => exact leftUnitor_square _
  | leftUnitComp f => exact rightUnitor_square _
  | unit x => exact unit_square_trans _ _ _ (unit_comp_invIso N o ι x) (evalSymbol₁_unit N o x)
  | counit x =>
    exact counit_square_trans _ _ _ (invIso_comp_counit N o ι x) (evalSymbol₁_counit N o x)
  | tensorator f g f' g' => exact tensorator_naturality N.tensor.tensor _ _ _ _
  | tensorUnit a a' => exact square_of_eq_id _ rfl (tensorMap₂_eq_id _ rfl rfl)
  | assocNat f g h =>
    exact natSquare_inv _ _ _ _ (assocNat_square N.tensor (sentenceIso N o ι m f).hom
      (sentenceIso N o ι m g).hom (sentenceIso N o ι m h).hom)
  | leftUnitNat f =>
    exact natSquare_inv _ _ _ _
      (N.unit.leftUnitor.hom.naturality_naturality (sentenceIso N o ι m f).hom)
  | rightUnitNat f =>
    rw [evalSymbol₂_rightUnitNat]
    exact natSquare_inv _ _ _ _
      (N.unit.rightUnitor.inv.naturality_naturality (sentenceIso N o ι m f).hom)
  | braidNat f g =>
    exact natSquare_inv _ _ _ _ (bNat_square N.str.braiding (sentenceIso N o ι m f).hom
      (sentenceIso N o ι m g).hom)
  | pentagonator a b c d =>
    exact square_of_eq_id _
      (whisker_eq_id (tensorMap₂_eq_id _ rfl rfl)
        (whisker_eq_id rfl (tensorMap₂_eq_id _ rfl rfl)))
      (whisker_eq_id rfl rfl)
  | middleUnitor a b =>
    rw [evalSymbol₂_middleUnitor]
    exact square_of_eq_id _
      (whisker_eq_id (tensorMap₂_eq_id _ rfl rfl)
        (whisker_eq_id rfl (tensorMap₂_eq_id _ rfl rfl))) rfl
  | leftUnitor₂ a b =>
    exact square_of_eq_id _ (tensorMap₂_eq_id _ rfl rfl) (whisker_eq_id rfl rfl)
  | rightUnitor₂ a b =>
    rw [evalSymbol₂_rightUnitor₂]
    exact square_of_eq_id _ (tensorMap₂_eq_id _ rfl rfl) (whisker_eq_id rfl rfl)
  | hexR a b c =>
    exact square_of_eq_id _ (whisker_eq_id rfl (whisker_eq_id rfl rfl))
      (whisker_eq_id (tensorMap₂_eq_id _ rfl rfl)
        (whisker_eq_id rfl (tensorMap₂_eq_id _ rfl rfl)))
  | hexS a b c =>
    exact hexS_square _ _ _ (N.str.hexagonators.hexS _ _ _) (tensorMap₂_eq_id _ rfl rfl)
      (tensorMap₂_eq_id _ rfl rfl)
  | syllepsis a b => exact square_of_eq_id _ rfl (whisker_eq_id rfl rfl)

variable {N} {G₂ : ∀ {a b : FreeMonoidalCategory G₀}, BinarySentence G₁ a b →
    BinarySentence G₁ a b → Type u} (κ : N.Interpretation G₂)

/-- The value of a generating 2-morphism under an interpretation, carried over to a 2-cell between
the values of its source and target with the adjoint inverses of `N`. -/
noncomputable def canonicalHom₂ {a b : FreeMonoidalCategory G₀} {f g : BinarySentence G₁ a b}
    (e : G₂ f g) : (toSymMonBicat N).evalSentence κ.obj κ.hom f ⟶
      (toSymMonBicat N).evalSentence κ.obj κ.hom g :=
  (sentenceIso N κ.obj κ.inverses κ.hom f).inv ≫ κ.hom₂ e ≫
    (sentenceIso N κ.obj κ.inverses κ.hom g).hom

mutual

/-- The value of a paragraph under an interpretation commutes with the change of the adjoint
inverses. -/
theorem evalParagraph_comp_sentenceIso : ∀ {a b : FreeMonoidalCategory G₀}
    {f g : BinarySentence G₁ a b} (p : Paragraph G₂ f g),
    κ.evalParagraph p ≫ (sentenceIso N κ.obj κ.inverses κ.hom g).hom =
      (sentenceIso N κ.obj κ.inverses κ.hom f).hom ≫
        (show ((toSymMonBicat N).evalSentence κ.obj κ.hom f :
            N.evalObj κ.obj a ⟶ N.evalObj κ.obj b) ⟶
          (toSymMonBicat N).evalSentence κ.obj κ.hom g from
          (toSymMonBicat N).evalParagraph κ.obj κ.hom (canonicalHom₂ κ) p)
  | _, _, _, _, .single x => evalAtom_comp_sentenceIso x
  | _, _, _, _, .cons x p =>
    vcomp_square (evalParagraph_comp_sentenceIso p) (evalAtom_comp_sentenceIso x)

/-- The value of a paragraph that is not a concatenation commutes with the change of the adjoint
inverses. -/
theorem evalAtom_comp_sentenceIso : ∀ {a b : FreeMonoidalCategory G₀}
    {f g : BinarySentence G₁ a b} (x : Paragraph.Atom G₂ f g),
    κ.evalAtom x ≫ (sentenceIso N κ.obj κ.inverses κ.hom g).hom =
      (sentenceIso N κ.obj κ.inverses κ.hom f).hom ≫
        (show ((toSymMonBicat N).evalSentence κ.obj κ.hom f :
            N.evalObj κ.obj a ⟶ N.evalObj κ.obj b) ⟶
          (toSymMonBicat N).evalSentence κ.obj κ.hom g from
          (toSymMonBicat N).evalAtomWith κ.obj (fun _ => 𝟙 _) (fun _ => Iso.refl _) κ.hom
            (canonicalHom₂ κ) x)
  | _, _, _, _, .word (.gen _) =>
    ((sentenceIso N κ.obj κ.inverses κ.hom _).hom_inv_id_assoc _).symm
  | _, _, _, _, .word (.sym x) => evalSymbol₂_comp_sentenceIso N κ.obj κ.inverses κ.hom x
  | _, _, _, _, .word (.symInv x) =>
    inv_square (evalSymbol₂_comp_sentenceIso N κ.obj κ.inverses κ.hom x)
  | _, _, _, _, .hcomp p p' =>
    hcomp_square (evalParagraph_comp_sentenceIso p) (evalParagraph_comp_sentenceIso p')
  | _, _, _, _, .tensor p p' =>
    tensorMap₂_square N.tensor.tensor (evalParagraph_comp_sentenceIso p)
      (evalParagraph_comp_sentenceIso p')

end

/-- Two paragraphs have the same value under an interpretation exactly when they have the same
value with the adjoint inverses of `N`. -/
theorem evalParagraph_eq_iff {a b : FreeMonoidalCategory G₀} {f g : BinarySentence G₁ a b}
    (p q : Paragraph G₂ f g) : κ.evalParagraph p = κ.evalParagraph q ↔
      (toSymMonBicat N).evalParagraph κ.obj κ.hom (canonicalHom₂ κ) p =
        (toSymMonBicat N).evalParagraph κ.obj κ.hom (canonicalHom₂ κ) q :=
  eq_iff_of_squares (sentenceIso N κ.obj κ.inverses κ.hom f)
    (sentenceIso N κ.obj κ.inverses κ.hom g) (evalParagraph_comp_sentenceIso κ p)
    (evalParagraph_comp_sentenceIso κ q)

variable (N) (t : ∀ {a b : FreeMonoidalCategory G₀} {f g : BinarySentence G₁ a b}, G₂ f g →
  ((toSymMonBicat N).evalSentence o m f ⟶ (toSymMonBicat N).evalSentence o m g))

/-- The interpretation in `N` with the adjoint inverses `ι` and given values of the generators,
those of the generating 2-morphisms carried over from the values of sentences with the adjoint
inverses of `N`. -/
noncomputable def withInverses : N.Interpretation G₂ where
  obj := o
  inverses := ι
  hom := m
  hom₂ e := (sentenceIso N o ι m _).hom ≫ t e ≫ (sentenceIso N o ι m _).inv

/-- The values of the generating 2-morphisms under `withInverses` are the given ones. -/
theorem canonicalHom₂_withInverses : @canonicalHom₂ N _ _ _ (withInverses N o ι m t) = @t := by
  funext a b f g e
  exact inv_conj_hom _ _ _

/-- The value of a paragraph under `withInverses` is conjugate to its value in `N` for the given
values of the generators. -/
theorem withInverses_comp_sentenceIso {a b : FreeMonoidalCategory G₀} {f g : BinarySentence G₁ a b}
    (p : Paragraph G₂ f g) :
    (withInverses N o ι m t).evalParagraph p ≫ (sentenceIso N o ι m g).hom =
      (sentenceIso N o ι m f).hom ≫
        (show ((toSymMonBicat N).evalSentence o m f : N.evalObj o a ⟶ N.evalObj o b) ⟶
          (toSymMonBicat N).evalSentence o m g from (toSymMonBicat N).evalParagraph o m t p) := by
  refine (evalParagraph_comp_sentenceIso (withInverses N o ι m t) p).trans ?_
  rw [canonicalHom₂_withInverses]
  rfl

/-- Two paragraphs have the same value under `withInverses` exactly when they have the same value in
`N` for the given values of the generators. -/
theorem withInverses_eq_iff {a b : FreeMonoidalCategory G₀} {f g : BinarySentence G₁ a b}
    (p q : Paragraph G₂ f g) :
    (withInverses N o ι m t).evalParagraph p = (withInverses N o ι m t).evalParagraph q ↔
      (toSymMonBicat N).evalParagraph o m t p = (toSymMonBicat N).evalParagraph o m t q :=
  eq_iff_of_squares (sentenceIso N o ι m f) (sentenceIso N o ι m g)
    (withInverses_comp_sentenceIso N o ι m t p) (withInverses_comp_sentenceIso N o ι m t q)

end AdditionalLemmas
