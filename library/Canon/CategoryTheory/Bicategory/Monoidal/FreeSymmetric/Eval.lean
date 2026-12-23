/-
Evaluation of binary words, binary sentences and paragraphs of a symmetric monoidal computad
in a symmetric monoidal bicategory, and models of a presentation.
-/
import Canon.CategoryTheory.Bicategory.Monoidal.Presentation
import Canon.CategoryTheory.Bicategory.Monoidal.SymmetricHomomorphism
import Canon.CategoryTheory.Bicategory.Monoidal.FreeSymmetric.Mate

/-!
# Values of words, sentences and paragraphs in a symmetric monoidal bicategory

Given a symmetric monoidal bicategory `N` and values for the generators of a symmetric monoidal
computad, every binary word has a value (an object of `N`), every binary sentence a value (a
1-cell) and every paragraph a value (a 2-cell), obtained by reading the formal expression in
`N`. The formal inverse `x*` of a structure 1-cell `a`, `l`, `r`, `b` is read as the adjoint
inverse that `N` itself carries and that of an identity symbol as the identity, which is its own
adjoint inverse; `η_x`, `ε_x` are read as the unit and counit of that adjoint equivalence.

The free symmetric monoidal bicategory on the computad has `I_u*` as a 1-cell of its own,
isomorphic to the identity by `η`. To describe it, the same recursion is available with a given
1-cell `j u` and isomorphism `θ u : 𝟙 ≅ j u` for each binary word `u`: these are the functions
whose names end in `With`.

* `SymMonBicat.evalWord`, `SymMonBicat.evalSentence`, `SymMonBicat.evalSymbol₂`,
  `SymMonBicat.evalParagraph`: the values.
* `SymMonBicat.evalSentenceWith`, `SymMonBicat.evalSymbol₂With`,
  `SymMonBicat.evalParagraphWith`: the same with given values of the formal inverses of the
  identity symbols.
* `SymmetricMonoidalPresentation.Model`: values for the generators of a presentation that
  satisfy its relations.
-/

universe w v u₁ u

open CategoryTheory Bicategory
open scoped Pseudofunctor.StrongTrans CategoryTheory.Prod

namespace CategoryTheory.Bicategory

/-- The tensor product `η ⊗ η'` of two 2-cells under a tensor homomorphism `T : M × M ⥤ᵖ M`. -/
abbrev tensorMap₂ {M : Type*} [Bicategory M] (T : M × M ⥤ᵖ M) {A B A' B' : M} {f g : A ⟶ B}
    {f' g' : A' ⟶ B'} (η : f ⟶ g) (η' : f' ⟶ g') : T.map (f ×ₘ f') ⟶ T.map (g ×ₘ g') :=
  T.map₂ (η ×ₘ η')

namespace SymMonBicat

variable (N : SymMonBicat.{w, v, u₁})

/-- The 1-cell `r_A : A → A ⊗ 1` of `N`: the component of the adjoint inverse of the right
unitor `A ⊗ 1 → A`. -/
def rightUnitorInvApp (A : N.carrier) :
    A ⟶ N.monoidal.tensorObj A N.monoidal.tensorUnit.unit :=
  N.monoidal.tensorUnit.rightUnitor.inv.app A

/-- The invertible 2-cell `μ_{A,B}` of `N` in the form of Schommer-Pries's Table 2.5, with the
right unitor read as `r : A → A ⊗ 1`: from `(r_A ⊗ 1_B) ≫ a_{A,1,B} ≫ (1_A ⊗ l_B)` to the
identity of `A ⊗ B`. -/
def middleUnitorIso (A B : N.carrier) :
    N.monoidal.tensorHom (N.rightUnitorInvApp A) (𝟙 B) ≫
        N.monoidal.assocApp A N.monoidal.tensorUnit.unit B ≫
          N.monoidal.tensorHom (𝟙 A) (N.monoidal.tensorUnit.lApp B) ≅
      𝟙 (N.monoidal.tensorObj A B) :=
  whiskerLeftIso _ (N.monoidal.twoUnitors.middleApp A B) ≪≫
    tensorator N.monoidal.tensor (N.rightUnitorInvApp A) (N.monoidal.tensorUnit.rApp A) (𝟙 B)
      (𝟙 B) ≪≫
    N.monoidal.tensorHomIso (N.monoidal.tensorUnit.rightUnitor.counitAppIso A) (λ_ (𝟙 B)) ≪≫
    N.monoidal.tensorIdIso A B

/-- The invertible 2-cell `ρ_{A,B}` of `N` in the form of Schommer-Pries's Table 2.5, with the
right unitor read as `r : A → A ⊗ 1`: from `1_A ⊗ r_B` to `r_{A ⊗ B} ≫ a_{A,B,1}`. -/
def rightUnitorIso₂ (A B : N.carrier) :
    N.monoidal.tensorHom (𝟙 A) (N.rightUnitorInvApp B) ≅
      N.rightUnitorInvApp (N.monoidal.tensorObj A B) ≫
        N.monoidal.assocApp A B N.monoidal.tensorUnit.unit :=
  (λ_ _).symm ≪≫
    whiskerRightIso (N.monoidal.tensorUnit.rightUnitor.counitAppIso
      (N.monoidal.tensorObj A B)).symm _ ≪≫
    whiskerRightIso (whiskerLeftIso (N.rightUnitorInvApp (N.monoidal.tensorObj A B))
      (N.monoidal.twoUnitors.rightApp A B).symm) _ ≪≫
    α_ _ _ _ ≪≫
    whiskerLeftIso _ (α_ _ _ _ ≪≫
      whiskerLeftIso _ (tensorator N.monoidal.tensor (𝟙 A) (𝟙 A) (N.monoidal.tensorUnit.rApp B)
          (N.rightUnitorInvApp B) ≪≫
        N.monoidal.tensorHomIso (λ_ (𝟙 A))
          (N.monoidal.tensorUnit.rightUnitor.unitAppIso B).symm ≪≫
        N.monoidal.tensorIdIso A (N.monoidal.tensorObj B N.monoidal.tensorUnit.unit)) ≪≫
      ρ_ _)

variable {G₀ : Type u} (o : G₀ → N.carrier)

/-- The value in `N` of a binary word in `G₀`, given values `o` of the generating objects: the
word `1` is the unit object and `u ⊗ v` is the tensor product of the values. -/
def evalWord : FreeMonoidalCategory G₀ → N.carrier
  | .of x => o x
  | .unit => N.monoidal.tensorUnit.unit
  | .tensor a b => N.monoidal.tensorObj (evalWord a) (evalWord b)

/-- The value in `N` of a structure symbol of Table 2.4: the identity, the associator `a`, the
left unitor `l`, the adjoint inverse `r : A → A ⊗ 1` of the right unitor, the braiding `b`. -/
def evalSymbolHom : {a b : FreeMonoidalCategory G₀} → BinaryWord₁.Symbol G₀ a b →
    (N.evalWord o a ⟶ N.evalWord o b)
  | _, _, .id _ => 𝟙 _
  | _, _, .assoc a b c => N.monoidal.assocApp (N.evalWord o a) (N.evalWord o b) (N.evalWord o c)
  | _, _, .leftUnitor a => N.monoidal.tensorUnit.lApp (N.evalWord o a)
  | _, _, .rightUnitor a => N.rightUnitorInvApp (N.evalWord o a)
  | _, _, .braid a b => N.symmetric.braiding.bApp (N.evalWord o a) (N.evalWord o b)

variable (j : ∀ a : FreeMonoidalCategory G₀, N.evalWord o a ⟶ N.evalWord o a)

/-- The value in `N` of the formal inverse `x*` of a structure symbol of Table 2.4: the adjoint
inverse that `N` carries (for `r`, the right unitor `A ⊗ 1 → A` itself), and for an identity
symbol `I_u` the given 1-cell `j u`. -/
def evalSymbolInv : {a b : FreeMonoidalCategory G₀} → BinaryWord₁.Symbol G₀ a b →
    (N.evalWord o b ⟶ N.evalWord o a)
  | _, _, .id a => j a
  | _, _, .assoc a b c =>
    N.monoidal.assocInvApp (N.evalWord o a) (N.evalWord o b) (N.evalWord o c)
  | _, _, .leftUnitor a => N.monoidal.tensorUnit.leftUnitor.inv.app (N.evalWord o a)
  | _, _, .rightUnitor a => N.monoidal.tensorUnit.rApp (N.evalWord o a)
  | _, _, .braid a b => N.symmetric.braiding.bInvApp (N.evalWord o a) (N.evalWord o b)

variable (θ : ∀ a : FreeMonoidalCategory G₀, 𝟙 (N.evalWord o a) ≅ j a)

/-- The value in `N` of `η_x`, for a structure symbol `x` of Table 2.4: the unit
`𝟙 ≅ x ≫ x*` of the adjoint equivalence that `N` carries, and for an identity symbol `I_u` the
unit `𝟙 ≅ 𝟙 ≫ j u` that the given isomorphism `θ u : 𝟙 ≅ j u` induces. -/
def evalSymbolUnit : {a b : FreeMonoidalCategory G₀} → (x : BinaryWord₁.Symbol G₀ a b) →
    (𝟙 (N.evalWord o a) ≅ N.evalSymbolHom o x ≫ N.evalSymbolInv o j x)
  | _, _, .id a => θ a ≪≫ (λ_ (j a)).symm
  | _, _, .assoc a b c =>
    N.monoidal.associator.unitAppIso ((N.evalWord o a, N.evalWord o b), N.evalWord o c)
  | _, _, .leftUnitor a => N.monoidal.tensorUnit.leftUnitor.unitAppIso (N.evalWord o a)
  | _, _, .rightUnitor a => (N.monoidal.tensorUnit.rightUnitor.counitAppIso (N.evalWord o a)).symm
  | _, _, .braid a b => N.symmetric.braiding.unitAppIso (N.evalWord o a, N.evalWord o b)

/-- The value in `N` of `ε_x`, for a structure symbol `x` of Table 2.4: the counit
`x* ≫ x ≅ 𝟙` of the adjoint equivalence that `N` carries, and for an identity symbol `I_u` the
counit `j u ≫ 𝟙 ≅ 𝟙` that the given isomorphism `θ u : 𝟙 ≅ j u` induces. -/
def evalSymbolCounit : {a b : FreeMonoidalCategory G₀} → (x : BinaryWord₁.Symbol G₀ a b) →
    (N.evalSymbolInv o j x ≫ N.evalSymbolHom o x ≅ 𝟙 (N.evalWord o b))
  | _, _, .id a => ρ_ (j a) ≪≫ (θ a).symm
  | _, _, .assoc a b c =>
    N.monoidal.associator.counitAppIso ((N.evalWord o a, N.evalWord o b), N.evalWord o c)
  | _, _, .leftUnitor a => N.monoidal.tensorUnit.leftUnitor.counitAppIso (N.evalWord o a)
  | _, _, .rightUnitor a => (N.monoidal.tensorUnit.rightUnitor.unitAppIso (N.evalWord o a)).symm
  | _, _, .braid a b => N.symmetric.braiding.counitAppIso (N.evalWord o a, N.evalWord o b)

variable {G₁ : FreeMonoidalCategory G₀ → FreeMonoidalCategory G₀ → Type u}
  (m : ∀ {a b : FreeMonoidalCategory G₀}, G₁ a b → (N.evalWord o a ⟶ N.evalWord o b))

/-- The value in `N` of a binary sentence in `G₁`, given values `o`, `m` of the generating
objects and 1-morphisms and values `j` of the formal inverses of the identity symbols: a
generator has its given value, a structure symbol its structure 1-cell, `f ∘ g` is the composite
(first `g`, then `f`) and `f ⊗ g` the tensor product. The symbol `r` is read as the adjoint
inverse `A → A ⊗ 1` of the right unitor of `N`, as in Table 2.4. -/
def evalSentenceWith : {a b : FreeMonoidalCategory G₀} → BinarySentence G₁ a b →
    (N.evalWord o a ⟶ N.evalWord o b)
  | _, _, .word (.gen f) => m f
  | _, _, .word (.sym x) => N.evalSymbolHom o x
  | _, _, .word (.symInv x) => N.evalSymbolInv o j x
  | _, _, .comp f g => evalSentenceWith g ≫ evalSentenceWith f
  | _, _, .tensor f g => N.monoidal.tensorHom (evalSentenceWith f) (evalSentenceWith g)

/-- The value in `N` of a structure symbol of Table 2.5, an invertible 2-cell between the values
of its source and target: identities and the constraints of the bicategory `N`, the units and
counits of the structure equivalences, the tensorator and unit comparison of `⊗`, the naturality
cells of `a`, `l`, `r`, `b`, and the cells `π`, `μ`, `λ`, `ρ`, `R`, `S`, `σ`. For `μ`, `ρ`, `σ`
and the naturality cells of `r`, whose Table 2.5 forms use `r : A → A ⊗ 1` or differ from the
cells of `N` by a mate, this is the mate of the cell of `N`. -/
def evalSymbol₂With : {a b : FreeMonoidalCategory G₀} → {f g : BinarySentence G₁ a b} →
    BinaryWord₂.Symbol G₁ f g → (N.evalSentenceWith o j m f ≅ N.evalSentenceWith o j m g)
  | _, _, _, _, .id _ => Iso.refl _
  | _, _, _, _, .assocComp f f' f'' =>
    (α_ (N.evalSentenceWith o j m f'') (N.evalSentenceWith o j m f') (N.evalSentenceWith o j m f)).symm
  | _, _, _, _, .rightUnitComp f => λ_ (N.evalSentenceWith o j m f)
  | _, _, _, _, .leftUnitComp f => ρ_ (N.evalSentenceWith o j m f)
  | _, _, _, _, .unit x => N.evalSymbolUnit o j θ x
  | _, _, _, _, .counit x => N.evalSymbolCounit o j θ x
  | _, _, _, _, .tensorator f g f' g' =>
    tensorator N.monoidal.tensor (N.evalSentenceWith o j m f') (N.evalSentenceWith o j m f)
      (N.evalSentenceWith o j m g') (N.evalSentenceWith o j m g)
  | _, _, _, _, .tensorUnit a a' => (N.monoidal.tensorIdIso (N.evalWord o a) (N.evalWord o a')).symm
  | _, _, _, _, .assocNat f g h =>
    (N.monoidal.assocNat (N.evalSentenceWith o j m f) (N.evalSentenceWith o j m g)
      (N.evalSentenceWith o j m h)).symm
  | _, _, _, _, .leftUnitNat f => (N.monoidal.tensorUnit.lNat (N.evalSentenceWith o j m f)).symm
  | _, _, _, _, .rightUnitNat f =>
    (N.monoidal.tensorUnit.rightUnitor.inv.naturality (N.evalSentenceWith o j m f)).symm
  | _, _, _, _, .braidNat f g =>
    (N.symmetric.braiding.bNat (N.evalSentenceWith o j m f) (N.evalSentenceWith o j m g)).symm
  | _, _, _, _, .pentagonator a b c d =>
    N.monoidal.pentagonator.app (N.evalWord o a) (N.evalWord o b) (N.evalWord o c)
      (N.evalWord o d)
  | _, _, _, _, .middleUnitor a b => N.middleUnitorIso (N.evalWord o a) (N.evalWord o b)
  | _, _, _, _, .leftUnitor₂ a b =>
    (N.monoidal.twoUnitors.leftApp (N.evalWord o a) (N.evalWord o b)).symm
  | _, _, _, _, .rightUnitor₂ a b => N.rightUnitorIso₂ (N.evalWord o a) (N.evalWord o b)
  | _, _, _, _, .hexR a b c =>
    N.symmetric.hexagonators.hexR (N.evalWord o a) (N.evalWord o b) (N.evalWord o c)
  | _, _, _, _, .hexS a b c =>
    N.symmetric.hexagonators.hexS (N.evalWord o a) (N.evalWord o b) (N.evalWord o c)
  | _, _, _, _, .syllepsis a b =>
    (N.symmetric.syllepsis.fullTwistIso (N.evalWord o a) (N.evalWord o b)).symm

variable (σ : ∀ {a b : FreeMonoidalCategory G₀} {f g : BinarySentence G₁ a b},
  BinaryWord₂.Symbol G₁ f g → (N.evalSentenceWith o j m f ≅ N.evalSentenceWith o j m g))
  {G₂ : ∀ {a b : FreeMonoidalCategory G₀}, BinarySentence G₁ a b →
    BinarySentence G₁ a b → Type u}
  (t : ∀ {a b : FreeMonoidalCategory G₀} {f g : BinarySentence G₁ a b}, G₂ f g →
    (N.evalSentenceWith o j m f ⟶ N.evalSentenceWith o j m g))

mutual
/-- The value in `N` of a paragraph in `G₂`, given values `σ` of the symbols of Table 2.5 and
`t` of the generators: a concatenation `x ∘ p` is the vertical composite (first `p`, then
`x`). -/
def evalParagraphOf : {a b : FreeMonoidalCategory G₀} → {f g : BinarySentence G₁ a b} →
    Paragraph G₂ f g → (N.evalSentenceWith o j m f ⟶ N.evalSentenceWith o j m g)
  | _, _, _, _, .single x => evalAtomOf x
  | _, _, _, _, .cons x p => evalParagraphOf p ≫ evalAtomOf x

/-- The value in `N` of a paragraph that is not a concatenation: a generator has its given
value, a structure symbol the value `σ` and `x⁻¹` the inverse 2-cell; `p ∗ p'` is the
horizontal composite and `p ⊗ p'` the tensor product of the values. -/
def evalAtomOf : {a b : FreeMonoidalCategory G₀} → {f g : BinarySentence G₁ a b} →
    Paragraph.Atom G₂ f g → (N.evalSentenceWith o j m f ⟶ N.evalSentenceWith o j m g)
  | _, _, _, _, .word (.gen e) => t e
  | _, _, _, _, .word (.sym x) => (σ x).hom
  | _, _, _, _, .word (.symInv x) => (σ x).inv
  | _, _, _, _, .hcomp p p' => evalParagraphOf p' ▷ _ ≫ _ ◁ evalParagraphOf p
  | _, _, _, _, .tensor p p' => tensorMap₂ N.monoidal.tensor (evalParagraphOf p) (evalParagraphOf p')
end

/-- The value of a concatenation of paragraphs is the vertical composite of the values. -/
theorem evalParagraphOf_append :
    ∀ {a b : FreeMonoidalCategory G₀} {f g h : BinarySentence G₁ a b} (p : Paragraph G₂ g h)
      (q : Paragraph G₂ f g),
      N.evalParagraphOf o j m σ t (p.append q) =
        N.evalParagraphOf o j m σ t q ≫ N.evalParagraphOf o j m σ t p
  | _, _, _, _, _, .single _, _ => rfl
  | _, _, _, _, _, .cons x p, q => by
    simp only [Paragraph.append, evalParagraphOf, evalParagraphOf_append p q, Category.assoc]

/-- The value in `N` of a paragraph with given values `j`, `θ` of the formal inverses of the
identity symbols: the symbols of Table 2.5 are read by `evalSymbol₂With`. -/
abbrev evalParagraphWith {a b : FreeMonoidalCategory G₀} {f g : BinarySentence G₁ a b}
    (p : Paragraph G₂ f g) : N.evalSentenceWith o j m f ⟶ N.evalSentenceWith o j m g :=
  N.evalParagraphOf o j m (fun x => N.evalSymbol₂With o j θ m x) t p

/-- The value in `N` of a paragraph that is not a concatenation, with given values `j`, `θ` of
the formal inverses of the identity symbols. -/
abbrev evalAtomWith {a b : FreeMonoidalCategory G₀} {f g : BinarySentence G₁ a b}
    (x : Paragraph.Atom G₂ f g) : N.evalSentenceWith o j m f ⟶ N.evalSentenceWith o j m g :=
  N.evalAtomOf o j m (fun y => N.evalSymbol₂With o j θ m y) t x

/-- The value of a concatenation of paragraphs, with given values of the formal inverses of the
identity symbols, is the vertical composite of the values. -/
theorem evalParagraphWith_append {a b : FreeMonoidalCategory G₀} {f g h : BinarySentence G₁ a b}
    (p : Paragraph G₂ g h) (q : Paragraph G₂ f g) :
    N.evalParagraphWith o j θ m t (p.append q) =
      N.evalParagraphWith o j θ m t q ≫ N.evalParagraphWith o j θ m t p :=
  N.evalParagraphOf_append o j m (fun x => N.evalSymbol₂With o j θ m x) t p q

end SymMonBicat

namespace SymMonBicat

variable (N : SymMonBicat.{w, v, u₁}) {G₀ : Type u} (o : G₀ → N.carrier)
  {G₁ : FreeMonoidalCategory G₀ → FreeMonoidalCategory G₀ → Type u}
  (m : ∀ {a b : FreeMonoidalCategory G₀}, G₁ a b → (N.evalWord o a ⟶ N.evalWord o b))

/-- The value in `N` of a binary sentence in `G₁` (the canonical extension `φ̃` of values `φ` of
the generators, on binary sentences): `evalSentenceWith`, the formal inverse `I_u*` of every
identity symbol being read as the identity 1-cell. -/
abbrev evalSentence {a b : FreeMonoidalCategory G₀} (f : BinarySentence G₁ a b) :
    N.evalWord o a ⟶ N.evalWord o b :=
  N.evalSentenceWith o (fun _ => 𝟙 _) m f

/-- The value in `N` of a structure symbol of Table 2.5 (the canonical extension `φ̃`, on the
symbols), an invertible 2-cell between the values of its source and target, found from the
structure of `N` alone. The units and counits `η`, `ε` of an identity symbol `I_u` are those of
the identity adjunction: the unitors of `𝟙`.

See more: schommer-pries-thesis-2d-extended-tqft p.177
Convention: each symbol is read as the structure 2-cell of `N` with the source and target of Table 2.5; for `μ`, `ρ`, `σ` and the naturality cells of `r`, whose Table 2.5 forms use `r : A → A ⊗ 1` or differ from the cells of `N` by a mate, this is the mate of the cell of `N`. -/
abbrev evalSymbol₂ {a b : FreeMonoidalCategory G₀} {f g : BinarySentence G₁ a b}
    (x : BinaryWord₂.Symbol G₁ f g) : N.evalSentence o m f ≅ N.evalSentence o m g :=
  N.evalSymbol₂With o (fun _ => 𝟙 _) (fun _ => Iso.refl _) m x

variable {G₂ : ∀ {a b : FreeMonoidalCategory G₀}, BinarySentence G₁ a b →
    BinarySentence G₁ a b → Type u}
  (t : ∀ {a b : FreeMonoidalCategory G₀} {f g : BinarySentence G₁ a b}, G₂ f g →
    (N.evalSentence o m f ⟶ N.evalSentence o m g))

/-- The value in `N` of a paragraph in `G₂` (the canonical extension `φ̃` of values `φ` of the
generators, which uses nothing beyond the symmetric monoidal structure of `N`): a generating
2-morphism has its given value, a structure symbol of Table 2.5 the corresponding structure
2-cell of `N` and `x⁻¹` its inverse, `p ∗ p'` the horizontal composite and `p ⊗ p'` the tensor
product of the values, and a concatenation `x ∘ p` the vertical composite (first `p`, then `x`).

See more: schommer-pries-thesis-2d-extended-tqft p.177
Convention: the formal inverse `I_u*` of an identity symbol is evaluated as the identity, the adjoint inverse of an identity 1-cell, with the unitors for its unit and counit. -/
abbrev evalParagraph {a b : FreeMonoidalCategory G₀} {f g : BinarySentence G₁ a b}
    (p : Paragraph G₂ f g) : N.evalSentence o m f ⟶ N.evalSentence o m g :=
  N.evalParagraphOf o (fun _ => 𝟙 _) m (fun x => N.evalSymbol₂ o m x) t p

/-- The value of a concatenation of paragraphs is the vertical composite of the values. -/
theorem evalParagraph_append {a b : FreeMonoidalCategory G₀} {f g h : BinarySentence G₁ a b}
    (p : Paragraph G₂ g h) (q : Paragraph G₂ f g) :
    N.evalParagraph o m t (p.append q) =
      N.evalParagraph o m t q ≫ N.evalParagraph o m t p :=
  N.evalParagraphOf_append o (fun _ => 𝟙 _) m (fun x => N.evalSymbol₂ o m x) t p q

end SymMonBicat

namespace SymmetricMonoidalPresentation

/-- A *model* of a symmetric monoidal presentation `P = (G, R)` in a symmetric monoidal
bicategory `N` (an object of the bicategory `P(N)` of `P`-shaped data in `N`): an object of `N`
for each generating object, a 1-cell for each generating 1-morphism and a 2-cell for each
generating 2-morphism, each between the values in `N` of its source and target under the
canonical extension, such that the two paragraphs of every generating relation have the same
value.

See more: schommer-pries-thesis-2d-extended-tqft p.177 -/
structure Model (P : SymmetricMonoidalPresentation.{u}) (N : SymMonBicat.{w, v, u₁}) where
  /-- The values of the generating objects. -/
  obj : P.gen₀ → N.carrier
  /-- The values of the generating 1-morphisms. -/
  hom {a b : FreeMonoidalCategory P.gen₀} : P.gen₁ a b → (N.evalWord obj a ⟶ N.evalWord obj b)
  /-- The values of the generating 2-morphisms. -/
  hom₂ {a b : FreeMonoidalCategory P.gen₀} {f g : BinarySentence P.gen₁ a b} : P.gen₂ f g →
    (N.evalSentence obj hom f ⟶ N.evalSentence obj hom g)
  /-- The generating relations hold among the values. -/
  rel_eq {a b : FreeMonoidalCategory P.gen₀} {f g : BinarySentence P.gen₁ a b}
    (r s : Paragraph P.gen₂ f g) : P.rel r s →
      N.evalParagraph obj hom hom₂ r = N.evalParagraph obj hom hom₂ s

variable {P : SymmetricMonoidalPresentation.{u}} {N : SymMonBicat.{w, v, u₁}}

/-- The value of a binary word under a model. -/
abbrev Model.word (κ : P.Model N) (a : FreeMonoidalCategory P.gen₀) : N.carrier :=
  N.evalWord κ.obj a

/-- The value of a binary sentence under a model. -/
abbrev Model.sentence (κ : P.Model N) {a b : FreeMonoidalCategory P.gen₀}
    (f : BinarySentence P.gen₁ a b) : κ.word a ⟶ κ.word b :=
  N.evalSentence κ.obj κ.hom f

/-- The value of a paragraph under a model. -/
abbrev Model.paragraph (κ : P.Model N) {a b : FreeMonoidalCategory P.gen₀}
    {f g : BinarySentence P.gen₁ a b} (p : Paragraph P.gen₂ f g) :
    κ.sentence f ⟶ κ.sentence g :=
  N.evalParagraph κ.obj κ.hom κ.hom₂ p

end SymmetricMonoidalPresentation

end CategoryTheory.Bicategory
