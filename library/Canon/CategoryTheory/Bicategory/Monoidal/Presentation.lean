import Canon.CategoryTheory.Bicategory.Monoidal.Defs
import Canon.CategoryTheory.Bicategory.Monoidal.SymBicat
import Mathlib.CategoryTheory.Monoidal.Free.Basic

universe w v u

open CategoryTheory Bicategory
open scoped Pseudofunctor.StrongTrans CategoryTheory.Prod

namespace CategoryTheory.Bicategory

local notation "BW" => FreeMonoidalCategory

variable {G₀ : Type u}

/-- The structure symbols of Table 2.4: `I_u : u → u`, `α_{u,v,w} : (u ⊗ v) ⊗ w → u ⊗ (v ⊗ w)`,
`ℓ_u : 1 ⊗ u → u`, `r_u : u → u ⊗ 1`, `β_{u,v} : u ⊗ v → v ⊗ u`.
See more: Schommer-Pries, The classification of two-dimensional extended TQFTs, Definition 2.71.
Catalogue: qt-def-binary-word-in-a-set-of-generating-1-morphisms. -/
inductive BinaryWord₁.Symbol (G₀ : Type u) : BW G₀ → BW G₀ → Type u
  | id (a : BW G₀) : BinaryWord₁.Symbol G₀ a a
  | assoc (a b c : BW G₀) : BinaryWord₁.Symbol G₀ ((a.tensor b).tensor c) (a.tensor (b.tensor c))
  | leftUnitor (a : BW G₀) : BinaryWord₁.Symbol G₀ (.tensor .unit a) a
  | rightUnitor (a : BW G₀) : BinaryWord₁.Symbol G₀ a (a.tensor .unit)
  | braid (a b : BW G₀) : BinaryWord₁.Symbol G₀ (a.tensor b) (b.tensor a)

/-- A binary word in `G₁`: a generator `(f)`, a structure symbol `(x)` of Table 2.4, or its
formal inverse `(x*)` (including `I_u*`), with source and target binary words in `G₀`.
A set `G1` with `s, t : G1 → BW(G₀)` is read as its family of fibres
`G₁ a b = {f // s f = a ∧ t f = b}`, in bijection both ways with `Σ a b, G₁ a b`
(`BinaryWord₁.exists_sigmaEquiv_of_sourceTarget`).
See more: Schommer-Pries, The classification of two-dimensional extended TQFTs, Definition 2.71.
Catalogue: qt-def-binary-word-in-a-set-of-generating-1-morphisms. -/
inductive BinaryWord₁ (G₁ : BW G₀ → BW G₀ → Type u) : BW G₀ → BW G₀ → Type u
  | gen {a b : BW G₀} (f : G₁ a b) : BinaryWord₁ G₁ a b
  | sym {a b : BW G₀} (x : BinaryWord₁.Symbol G₀ a b) : BinaryWord₁ G₁ a b
  | symInv {a b : BW G₀} (x : BinaryWord₁.Symbol G₀ a b) : BinaryWord₁ G₁ b a

/-- A binary sentence in `G₁`: a binary word, a composite `f ∘ g` (when `s f = t g`), or a
tensor `f ⊗ g` of binary sentences.
See more: Schommer-Pries, The classification of two-dimensional extended TQFTs, Definition 2.71.
Catalogue: qt-def-binary-sentence-in-a-set-of-generating-1-morphisms. -/
inductive BinarySentence (G₁ : BW G₀ → BW G₀ → Type u) : BW G₀ → BW G₀ → Type u
  | word {a b : BW G₀} (f : BinaryWord₁ G₁ a b) : BinarySentence G₁ a b
  | comp {a b c : BW G₀} (f : BinarySentence G₁ b c) (g : BinarySentence G₁ a b) :
      BinarySentence G₁ a c
  | tensor {a b a' b' : BW G₀} (f : BinarySentence G₁ a b) (g : BinarySentence G₁ a' b') :
      BinarySentence G₁ (a.tensor a') (b.tensor b')

local notation "BS" => BinarySentence
local infixr:80 " ⊚ " => BinarySentence.comp
local infixr:70 " ⊠ " => BinarySentence.tensor
local notation "𝔦[" a "]" => BinarySentence.word (BinaryWord₁.sym (BinaryWord₁.Symbol.id a))
local notation "𝔞[" a ", " b ", " c "]" =>
  BinarySentence.word (BinaryWord₁.sym (BinaryWord₁.Symbol.assoc a b c))
local notation "𝔞*[" a ", " b ", " c "]" =>
  BinarySentence.word (BinaryWord₁.symInv (BinaryWord₁.Symbol.assoc a b c))
local notation "𝔩[" a "]" =>
  BinarySentence.word (BinaryWord₁.sym (BinaryWord₁.Symbol.leftUnitor a))
local notation "𝔯[" a "]" =>
  BinarySentence.word (BinaryWord₁.sym (BinaryWord₁.Symbol.rightUnitor a))
local notation "𝔟[" a ", " b "]" =>
  BinarySentence.word (BinaryWord₁.sym (BinaryWord₁.Symbol.braid a b))

/-- The nineteen structure symbols of Table 2.5, with their sources and targets: `id_f`, `aᶜ`,
`rᶜ`, `ℓᶜ`, `η_x`, `ε_x` (for the structure 1-symbols `x`), `φ⊗`, `φ⊗_{a,a'}`, the naturality
cells `α_{f,g,h}`, `ℓ_f`, `r_f`, `β_{f,g}`, and `π`, `μ`, `λ`, `ρ`, `R`, `S`, `σ`.
Table 2.5 prints η_f, ε_f for a binary sentence f; here the unit and counit η_x, ε_x are
indexed only by Table 2.4 symbols x (including I_u), since the print defines (x*) only for these;
there is none for generators, composites or (x*). The indices in π are filled as
α_{a,b,c}⊗I_d, α_{a,b⊗c,d}, I_a⊗α_{b,c,d} → α_{a⊗b,c,d}, α_{a,b,c⊗d}.
See more: Schommer-Pries, The classification of two-dimensional extended TQFTs, Definition 2.72.
Catalogue: qt-def-binary-word-in-a-set-of-generating-2-morphisms. -/
inductive BinaryWord₂.Symbol (G₁ : BW G₀ → BW G₀ → Type u) :
    {a b : BW G₀} → BS G₁ a b → BS G₁ a b → Type u
  | id {a b : BW G₀} (f : BS G₁ a b) : BinaryWord₂.Symbol G₁ f f
  | assocComp {a b c d : BW G₀} (f : BS G₁ c d) (f' : BS G₁ b c) (f'' : BS G₁ a b) :
      BinaryWord₂.Symbol G₁ ((f ⊚ f') ⊚ f'') (f ⊚ (f' ⊚ f''))
  | rightUnitComp {a b : BW G₀} (f : BS G₁ a b) : BinaryWord₂.Symbol G₁ (f ⊚ 𝔦[a]) f
  | leftUnitComp {a b : BW G₀} (f : BS G₁ a b) : BinaryWord₂.Symbol G₁ (𝔦[b] ⊚ f) f
  | unit {a b : BW G₀} (x : BinaryWord₁.Symbol G₀ a b) :
      BinaryWord₂.Symbol G₁ 𝔦[a] (.word (.symInv x) ⊚ .word (.sym x))
  | counit {a b : BW G₀} (x : BinaryWord₁.Symbol G₀ a b) :
      BinaryWord₂.Symbol G₁ (.word (.sym x) ⊚ .word (.symInv x)) 𝔦[b]
  | tensorator {a b c a' b' c' : BW G₀} (f : BS G₁ b c) (g : BS G₁ b' c') (f' : BS G₁ a b)
      (g' : BS G₁ a' b') : BinaryWord₂.Symbol G₁ ((f ⊠ g) ⊚ (f' ⊠ g')) ((f ⊚ f') ⊠ (g ⊚ g'))
  | tensorUnit (a a' : BW G₀) : BinaryWord₂.Symbol G₁ 𝔦[a.tensor a'] (𝔦[a] ⊠ 𝔦[a'])
  | assocNat {a b c a' b' c' : BW G₀} (f : BS G₁ a a') (g : BS G₁ b b') (h : BS G₁ c c') :
      BinaryWord₂.Symbol G₁ ((f ⊠ (g ⊠ h)) ⊚ 𝔞[a, b, c]) (𝔞[a', b', c'] ⊚ ((f ⊠ g) ⊠ h))
  | leftUnitNat {a b : BW G₀} (f : BS G₁ a b) :
      BinaryWord₂.Symbol G₁ (f ⊚ 𝔩[a]) (𝔩[b] ⊚ (𝔦[.unit] ⊠ f))
  | rightUnitNat {a b : BW G₀} (f : BS G₁ a b) :
      BinaryWord₂.Symbol G₁ ((f ⊠ 𝔦[.unit]) ⊚ 𝔯[a]) (𝔯[b] ⊚ f)
  | braidNat {a b a' b' : BW G₀} (f : BS G₁ a a') (g : BS G₁ b b') :
      BinaryWord₂.Symbol G₁ ((g ⊠ f) ⊚ 𝔟[a, b]) (𝔟[a', b'] ⊚ (f ⊠ g))
  | pentagonator (a b c d : BW G₀) : BinaryWord₂.Symbol G₁
      (((𝔦[a] ⊠ 𝔞[b, c, d]) ⊚ 𝔞[a, b.tensor c, d]) ⊚ (𝔞[a, b, c] ⊠ 𝔦[d]))
      (𝔞[a, b, c.tensor d] ⊚ 𝔞[a.tensor b, c, d])
  | middleUnitor (a b : BW G₀) : BinaryWord₂.Symbol G₁
      (((𝔦[a] ⊠ 𝔩[b]) ⊚ 𝔞[a, .unit, b]) ⊚ (𝔯[a] ⊠ 𝔦[b])) 𝔦[a.tensor b]
  | leftUnitor₂ (a b : BW G₀) :
      BinaryWord₂.Symbol G₁ (𝔩[a] ⊠ 𝔦[b]) (𝔩[a.tensor b] ⊚ 𝔞[.unit, a, b])
  | rightUnitor₂ (a b : BW G₀) :
      BinaryWord₂.Symbol G₁ (𝔦[a] ⊠ 𝔯[b]) (𝔞[a, b, .unit] ⊚ 𝔯[a.tensor b])
  | hexR (a b c : BW G₀) : BinaryWord₂.Symbol G₁ ((𝔞[b, c, a] ⊚ 𝔟[a, b.tensor c]) ⊚ 𝔞[a, b, c])
      (((𝔦[b] ⊠ 𝔟[a, c]) ⊚ 𝔞[b, a, c]) ⊚ (𝔟[a, b] ⊠ 𝔦[c]))
  | hexS (a b c : BW G₀) : BinaryWord₂.Symbol G₁
      ((𝔞*[c, a, b] ⊚ 𝔟[a.tensor b, c]) ⊚ 𝔞*[a, b, c])
      (((𝔟[a, c] ⊠ 𝔦[b]) ⊚ 𝔞*[a, c, b]) ⊚ (𝔦[a] ⊠ 𝔟[b, c]))
  | syllepsis (a b : BW G₀) : BinaryWord₂.Symbol G₁ 𝔦[a.tensor b] (𝔟[b, a] ⊚ 𝔟[a, b])

/-- A symmetric monoidal 2-computad `(G₀, G₁, G₂)`: generating objects, generating 1-morphisms
between binary words in `G₀`, and generating 2-morphisms between parallel binary sentences in `G₁`.
It is the datum with which Definition 2.72 opens. The binary words in `G₂`, which that definition
then builds from it, are notions of their own: `BinaryWord₂` is clauses (1)–(3), and the list of
symbols of Table 2.5 is `BinaryWord₂.Symbol`.
The printed triple of sets is read through fibres: G₁ = Σ a b, gen₁ a b and
G₂ = Σ a b (f g : BS gen₁ a b), gen₂ f g, with source and target maps the projections, so
globularity is automatic. Conversely a triple with s s = s t, t s = t t gives the computad of
fibres (`SymmetricMonoidalComputad.exists_sigmaEquiv_of_triple`,
`SymmetricMonoidalComputad.exists_genEquiv_fiber`; in general `Equiv.sigmaFiberEquiv`).
See more: schommer-pries-thesis-2d-extended-tqft p.173
Convention: the notion is the computad alone, `G₂` with source and target as fibres over parallel sentences; the binary words and paragraphs that Definition 2.72 goes on to build from a computad are `BinaryWord₂` and `Paragraph`. -/
structure SymmetricMonoidalComputad where
  /-- The generating objects `G₀`. -/
  gen₀ : Type u
  /-- The generating 1-morphisms `G₁`, indexed by source and target. -/
  gen₁ : BW gen₀ → BW gen₀ → Type u
  /-- The generating 2-morphisms `G₂`, indexed by (parallel) source and target. -/
  gen₂ : {a b : BW gen₀} → BS gen₁ a b → BS gen₁ a b → Type u

variable {G₁ : BW G₀ → BW G₀ → Type u}

/-- A binary word in `G₂`: a generator `(e)`, a symbol `(x)` of Table 2.5, or its formal inverse
`(x⁻¹)`, with source and target binary sentences in `G₁`.
symInv x is the printed (x⁻¹); id_f⁻¹ and the other inverted symbols are words distinct from
id_f and the symbols they invert. The printed set G₂ is Σ a b (f g : BS G₁ a b), G₂ f g, with
source and target the projections (`SymmetricMonoidalComputad.exists_sigmaEquiv_of_triple`,
`SymmetricMonoidalComputad.exists_genEquiv_fiber`; in general `Equiv.sigmaFiberEquiv`).
The words inherit from `BinaryWord₂.Symbol` its reading of η_f, ε_f: the unit and counit are
indexed only by Table 2.4 symbols x.
See more: Schommer-Pries, The classification of two-dimensional extended TQFTs, Definition 2.72.
Catalogue: qt-def-binary-word-in-a-set-of-generating-2-morphisms. -/
inductive BinaryWord₂ (G₂ : ∀ {a b : BW G₀}, BS G₁ a b → BS G₁ a b → Type u) :
    {a b : BW G₀} → BS G₁ a b → BS G₁ a b → Type u
  | gen {a b : BW G₀} {f g : BS G₁ a b} (e : G₂ f g) : BinaryWord₂ G₂ f g
  | sym {a b : BW G₀} {f g : BS G₁ a b} (x : BinaryWord₂.Symbol G₁ f g) : BinaryWord₂ G₂ f g
  | symInv {a b : BW G₀} {f g : BS G₁ a b} (x : BinaryWord₂.Symbol G₁ f g) : BinaryWord₂ G₂ g f

mutual
/-- An atom of a paragraph in `G₂`: a binary word `(ε)`, a horizontal composite `(p)∗(p′)` or a
tensor product `(p) ⊗ (p′)` of paragraphs, with a source and a target sentence.
Def. 2.72 (pp. 174–175) prints only ⸢paragraph⸣, by four clauses; `Paragraph.Atom` is
clauses (i)–(iii), a paragraph that is not a proper concatenation. Clause (iv), the non-binary
word `p₀ p₁ ⋯ p_k`, is `Paragraph.single`/`Paragraph.cons`, concatenated by `Paragraph.append`.
The cells `η_x`, `ε_x` enter through `word`, as typed in `BinaryWord₂.Symbol`.
See more: Schommer-Pries, The classification of two-dimensional extended TQFTs, Definition 2.72.
Catalogue: qt-def-paragraph-in-a-set-of-generating-2-morphisms. -/
inductive Paragraph.Atom (G₂ : ∀ {a b : BW G₀}, BS G₁ a b → BS G₁ a b → Type u) :
    {a b : BW G₀} → BS G₁ a b → BS G₁ a b → Type u
  | word {a b : BW G₀} {f g : BS G₁ a b} (e : BinaryWord₂ @G₂ f g) : Paragraph.Atom @G₂ f g
  | hcomp {a b c : BW G₀} {f g : BS G₁ b c} {f' g' : BS G₁ a b} (p : Paragraph @G₂ f g)
      (p' : Paragraph @G₂ f' g') : Paragraph.Atom @G₂ (f ⊚ f') (g ⊚ g')
  | tensor {a b a' b' : BW G₀} {f g : BS G₁ a b} {f' g' : BS G₁ a' b'} (p : Paragraph @G₂ f g)
      (p' : Paragraph @G₂ f' g') : Paragraph.Atom @G₂ (f ⊠ f') (g ⊠ g')

/-- A paragraph in `G₂`: a composable non-empty (non-binary) word `p₀ p₁ ⋯ p_k` of atoms,
`s(pᵢ₋₁) = t(pᵢ)`; `cons x p` is `x ∘ p`.
See more: Schommer-Pries, The classification of two-dimensional extended TQFTs, Definition 2.72.
Catalogue: qt-def-paragraph-in-a-set-of-generating-2-morphisms. -/
inductive Paragraph (G₂ : ∀ {a b : BW G₀}, BS G₁ a b → BS G₁ a b → Type u) :
    {a b : BW G₀} → BS G₁ a b → BS G₁ a b → Type u
  | single {a b : BW G₀} {f g : BS G₁ a b} (x : Paragraph.Atom @G₂ f g) : Paragraph @G₂ f g
  | cons {a b : BW G₀} {f g h : BS G₁ a b} (x : Paragraph.Atom @G₂ g h) (p : Paragraph @G₂ f g) :
      Paragraph @G₂ f h
end

variable {G₂ : ∀ {a b : BW G₀}, BS G₁ a b → BS G₁ a b → Type u}

/-- Vertical composition of paragraphs `p ∘ q`: concatenation of words.
See more: Schommer-Pries, The classification of two-dimensional extended TQFTs, Definition 2.72.
Catalogue: qt-def-paragraph-in-a-set-of-generating-2-morphisms. -/
def Paragraph.append {a b : BW G₀} {f g h : BS G₁ a b} :
    Paragraph G₂ g h → Paragraph G₂ f g → Paragraph G₂ f h
  | .single x, q => .cons x q
  | .cons x p, q => .cons x (p.append q)

/-- The component `F x ≌ G x` of an adjoint equivalence `F ≌ G` of pseudofunctors (the counit
re-adjointified).
See more: Schommer-Pries, The classification of two-dimensional extended TQFTs, Definition 2.73.
Catalogue: qt-def-free-symmetric-monoidal-bicategory-on-a-symmetric-monoidal-2. -/
def Equivalence.appEquivalence {B C : Type*} [Bicategory B] [Bicategory C] {F G : B ⥤ᵖ C}
    (e : F ≌ G) (x : B) : F.obj x ≌ G.obj x :=
  .mkOfAdjointifyCounit
    ⟨e.unit.hom.as.app x, e.unit.inv.as.app x, congrArg (fun m => m.as.app x) e.unit.hom_inv_id,
      congrArg (fun m => m.as.app x) e.unit.inv_hom_id⟩
    ⟨e.counit.hom.as.app x, e.counit.inv.as.app x,
      congrArg (fun m => m.as.app x) e.counit.hom_inv_id,
      congrArg (fun m => m.as.app x) e.counit.inv_hom_id⟩

/-- The reverse `b ≌ a` of an adjoint equivalence `a ≌ b` (the counit re-adjointified).
See more: Schommer-Pries, The classification of two-dimensional extended TQFTs, Definition 2.3.
Catalogue: qt-def-free-symmetric-monoidal-bicategory-on-a-symmetric-monoidal-2. -/
def Equivalence.symm {B : Type*} [Bicategory B] {a b : B} (e : a ≌ b) : b ≌ a :=
  .mkOfAdjointifyCounit e.counit.symm e.unit.symm

namespace SymmetricMonoidalBicat

variable (N : SymmetricMonoidalBicat.{u, u, u})

/-- The value of a binary word in `G₀` under `o : G₀ → N` (`1 ↦ I`, `u ⊗ v ↦ 𝔢[u] ⊗ 𝔢[v]`).
See more: Schommer-Pries, The classification of two-dimensional extended TQFTs, Definition 2.73.
Catalogue: qt-def-free-symmetric-monoidal-bicategory-on-a-symmetric-monoidal-2. -/
def evalObj (o : G₀ → N.carrier) : BW G₀ → N.carrier
  | .of x => o x
  | .unit => N.unit.unit
  | .tensor a b => N.tensor.tensorObj (evalObj o a) (evalObj o b)

variable (o : G₀ → N.carrier)

/-- The adjoint equivalence named by a Table 2.4 symbol: identity, `a`, `l`, `r•`, `b`.
See more: Schommer-Pries, The classification of two-dimensional extended TQFTs, Definition 2.73.
Catalogue: qt-def-free-symmetric-monoidal-bicategory-on-a-symmetric-monoidal-2. -/
def evalSymbol₁ : {a b : BW G₀} → BinaryWord₁.Symbol G₀ a b → (N.evalObj o a ≌ N.evalObj o b)
  | _, _, .id a => Equivalence.id _
  | _, _, .assoc a b c => N.tensor.associator.appEquivalence
      ((N.evalObj o a, N.evalObj o b), N.evalObj o c)
  | _, _, .leftUnitor a => N.unit.leftUnitor.appEquivalence (N.evalObj o a)
  | _, _, .rightUnitor a => (N.unit.rightUnitor.appEquivalence (N.evalObj o a)).symm
  | _, _, .braid a b => N.str.braiding.appEquivalence (N.evalObj o a, N.evalObj o b)

/-- A choice of adjoint inverse for the value of each Table 2.4 symbol `x`: a 1-cell `x•`, the
value of the formal inverse `x*`, with an invertible unit and an invertible counit (the values of
`η_x`, `ε_x`) that satisfy the triangle identity. A strict homomorphism out of F(G) sends `x*` to
the inverse chosen in its target, so the choice is part of an interpretation; in particular `I_u*`
need not go to `𝟙`. Which paragraphs an interpretation identifies does not depend on the choice
(`PresentationSanity.exists_canonical_inverses`).
Def. 2.3 names such adjoint inverses `α∗`, `ℓ∗`, `r∗` only. Table 2.4 also lists the formal
inverses of `I_u` and `β`, and no clause of Def. 2.73 relates their `η` and `ε`; they are adjoint
inverses here as well. Without that triangle identity the loop made of `η` and `ε` at an identity
would be a nontrivial 2-morphism of the free symmetric monoidal bicategory on no generators. The
inverse of `β` need not be `β` with the syllepsis (Remark 2.4), to which it is isomorphic.
See more: Schommer-Pries, The classification of two-dimensional extended TQFTs, Definition 2.73.
See more: Schommer-Pries, The classification of two-dimensional extended TQFTs, Definition 2.3
and Remark 2.4.
Catalogue: qt-def-free-symmetric-monoidal-bicategory-on-a-symmetric-monoidal-2. -/
structure InverseChoice where
  /-- The chosen inverse `x•`. -/
  inv {a b : BW G₀} (x : BinaryWord₁.Symbol G₀ a b) : N.evalObj o b ⟶ N.evalObj o a
  /-- The unit `𝟙 ≅ x ≫ x•`. -/
  unit {a b : BW G₀} (x : BinaryWord₁.Symbol G₀ a b) : 𝟙 _ ≅ (N.evalSymbol₁ o x).hom ≫ inv x
  /-- The counit `x• ≫ x ≅ 𝟙`. -/
  counit {a b : BW G₀} (x : BinaryWord₁.Symbol G₀ a b) : inv x ≫ (N.evalSymbol₁ o x).hom ≅ 𝟙 _
  /-- The triangle identity: `x` with `x•` is an adjoint equivalence. -/
  left_triangle {a b : BW G₀} (x : BinaryWord₁.Symbol G₀ a b) :
    leftZigzagIso (unit x) (counit x) = λ_ _ ≪≫ (ρ_ _).symm

/-- The canonical choice of adjoint inverses: those of the equivalences `evalSymbol₁` (so
`I_u* ↦ 𝟙`).
See more: Schommer-Pries, The classification of two-dimensional extended TQFTs, Definition 2.73.
Catalogue: qt-def-free-symmetric-monoidal-bicategory-on-a-symmetric-monoidal-2. -/
def InverseChoice.canonical : N.InverseChoice o where
  inv x := (N.evalSymbol₁ o x).inv
  unit x := (N.evalSymbol₁ o x).unit
  counit x := (N.evalSymbol₁ o x).counit
  left_triangle x := (N.evalSymbol₁ o x).left_triangle

/-- The chosen adjoint inverse `x•` is isomorphic to the canonical one, through the units and
counits: `x• ≅ x• ≫ x ≫ x⁻¹ ≅ x⁻¹`.
See more: Schommer-Pries, The classification of two-dimensional extended TQFTs, Definition 2.73.
Catalogue: qt-def-free-symmetric-monoidal-bicategory-on-a-symmetric-monoidal-2. -/
def InverseChoice.invIso (ι : N.InverseChoice o) {a b : BW G₀} (x : BinaryWord₁.Symbol G₀ a b) :
    ι.inv x ≅ (N.evalSymbol₁ o x).inv :=
  (ρ_ _).symm ≪≫ whiskerLeftIso _ (N.evalSymbol₁ o x).unit ≪≫ (α_ _ _ _).symm ≪≫
    whiskerRightIso (ι.counit x) _ ≪≫ λ_ _

variable (ι : N.InverseChoice o) (m : ∀ {a b : BW G₀}, G₁ a b → (N.evalObj o a ⟶ N.evalObj o b))

/-- The value of a binary sentence: words by `m` and Table 2.4, `𝔢[f ∘ g] = 𝔢[g] ≫ 𝔢[f]`,
`𝔢[f ⊗ g] = 𝔢[f] ⊗ 𝔢[g]`; a formal inverse `x*` is the adjoint inverse chosen by `ι`.
See more: Schommer-Pries, The classification of two-dimensional extended TQFTs, Definition 2.73.
Catalogue: qt-def-free-symmetric-monoidal-bicategory-on-a-symmetric-monoidal-2. -/
def evalSentence : {a b : BW G₀} → BS G₁ a b → (N.evalObj o a ⟶ N.evalObj o b)
  | _, _, .word (.gen f) => m f
  | _, _, .word (.sym x) => (N.evalSymbol₁ o x).hom
  | _, _, .word (.symInv x) => ι.inv x
  | _, _, .comp f g => evalSentence g ≫ evalSentence f
  | _, _, .tensor f g => N.tensor.tensorHom (evalSentence f) (evalSentence g)

local notation "𝔢[" f "]" => evalSentence N o ι m f

/-- The invertible 2-cell named by a Table 2.5 symbol (`r_f`, `μ`, `ρ` are mates of the library's
cells along `r ⊣ r•`).
See more: Schommer-Pries, The classification of two-dimensional extended TQFTs, Definition 2.73.
Catalogue: qt-def-free-symmetric-monoidal-bicategory-on-a-symmetric-monoidal-2. -/
def evalSymbol₂ : {a b : BW G₀} → {f g : BS G₁ a b} → BinaryWord₂.Symbol G₁ f g → (𝔢[f] ≅ 𝔢[g])
  | _, _, _, _, .id f => Iso.refl _
  | _, _, _, _, .assocComp f f' f'' => (α_ 𝔢[f''] 𝔢[f'] 𝔢[f]).symm
  | _, _, _, _, .rightUnitComp f => λ_ 𝔢[f]
  | _, _, _, _, .leftUnitComp f => ρ_ 𝔢[f]
  | _, _, _, _, .unit x => ι.unit x
  | _, _, _, _, .counit x => ι.counit x
  | _, _, _, _, .tensorator f g f' g' => tensorator N.tensor.tensor 𝔢[f'] 𝔢[f] 𝔢[g'] 𝔢[g]
  | _, _, _, _, .tensorUnit a a' => (N.tensor.tensorIdIso (N.evalObj o a) (N.evalObj o a')).symm
  | _, _, _, _, .assocNat f g h => (N.tensor.assocNat 𝔢[f] 𝔢[g] 𝔢[h]).symm
  | _, _, _, _, .leftUnitNat f => (N.unit.lNat 𝔢[f]).symm
  | _, _, _, _, @BinaryWord₂.Symbol.rightUnitNat _ _ a b f =>
    whiskerLeftIso _ ((ρ_ _).symm ≪≫
        whiskerLeftIso _ (N.unit.rightUnitor.appEquivalence (N.evalObj o b)).unit ≪≫
        (α_ _ _ _).symm ≪≫ whiskerRightIso (N.unit.rNat 𝔢[f]) _ ≪≫ α_ _ _ _) ≪≫
      (α_ _ _ _).symm ≪≫
      whiskerRightIso (N.unit.rightUnitor.appEquivalence (N.evalObj o a)).counit _ ≪≫ λ_ _
  | _, _, _, _, .braidNat f g => (N.str.braiding.bNat 𝔢[f] 𝔢[g]).symm
  | _, _, _, _, .pentagonator a b c d =>
    N.pentagonator.app (N.evalObj o a) (N.evalObj o b) (N.evalObj o c) (N.evalObj o d)
  | _, _, _, _, .middleUnitor a b =>
    whiskerLeftIso _ (N.unitors.middleApp (N.evalObj o a) (N.evalObj o b)) ≪≫
      tensorator N.tensor.tensor (N.unit.rightUnitor.appEquivalence (N.evalObj o a)).inv
        (N.unit.rightUnitor.appEquivalence (N.evalObj o a)).hom (𝟙 _) (𝟙 (N.evalObj o b)) ≪≫
      N.tensor.tensorHomIso (N.unit.rightUnitor.appEquivalence (N.evalObj o a)).counit
        (λ_ _) ≪≫ N.tensor.tensorIdIso (N.evalObj o a) (N.evalObj o b)
  | _, _, _, _, .leftUnitor₂ a b => (N.unitors.leftApp (N.evalObj o a) (N.evalObj o b)).symm
  | _, _, _, _, .rightUnitor₂ a b =>
    (whiskerLeftIso _ ((ρ_ _).symm ≪≫ whiskerLeftIso _ ((N.tensor.tensorIdIso (N.evalObj o a)
        (N.tensor.tensorObj (N.evalObj o b) N.unit.unit)).symm ≪≫
        N.tensor.tensorHomIso (λ_ _).symm
          (N.unit.rightUnitor.appEquivalence (N.evalObj o b)).unit ≪≫
        (tensorator N.tensor.tensor (𝟙 _) (𝟙 (N.evalObj o a)) (N.unit.rApp (N.evalObj o b))
          (N.unit.rightUnitor.appEquivalence (N.evalObj o b)).inv).symm) ≪≫ (α_ _ _ _).symm ≪≫
        whiskerRightIso (N.unitors.rightApp (N.evalObj o a) (N.evalObj o b)) _) ≪≫
      (α_ _ _ _).symm ≪≫ whiskerRightIso (N.unit.rightUnitor.appEquivalence
        (N.tensor.tensorObj (N.evalObj o a) (N.evalObj o b))).counit _ ≪≫ λ_ _).symm
  | _, _, _, _, .hexR a b c =>
    N.str.hexagonators.hexR (N.evalObj o a) (N.evalObj o b) (N.evalObj o c)
  | _, _, _, _, .hexS a b c =>
    whiskerRightIso (InverseChoice.invIso N o ι (.assoc a b c)) _ ≪≫
      whiskerLeftIso _ (whiskerLeftIso _ (InverseChoice.invIso N o ι (.assoc c a b))) ≪≫
      N.str.hexagonators.hexS (N.evalObj o a) (N.evalObj o b) (N.evalObj o c) ≪≫
      whiskerLeftIso _ (whiskerRightIso (InverseChoice.invIso N o ι (.assoc a c b)).symm _)
  | _, _, _, _, .syllepsis a b =>
    (N.str.syllepsis.fullTwistIso (N.evalObj o a) (N.evalObj o b)).symm

/-- An interpretation of a 2-computad `(G₀, G₁, G₂)` in `N`: an object for each generating
object, a choice of adjoint inverses for the structure 1-cells, a 1-cell for each generating
1-morphism and a 2-cell for each generating 2-morphism, between the values of their sources and
targets.
See more: Schommer-Pries, The classification of two-dimensional extended TQFTs, Definition 2.73.
Catalogue: qt-def-free-symmetric-monoidal-bicategory-on-a-symmetric-monoidal-2. -/
structure Interpretation (G₂ : ∀ {a b : BW G₀}, BS G₁ a b → BS G₁ a b → Type u) where
  /-- The generating objects. -/
  obj : G₀ → N.carrier
  /-- The adjoint inverses of the values of the Table 2.4 symbols. -/
  inverses : N.InverseChoice obj
  /-- The generating 1-morphisms. -/
  hom {a b : BW G₀} : G₁ a b → (N.evalObj obj a ⟶ N.evalObj obj b)
  /-- The generating 2-morphisms. -/
  hom₂ {a b : BW G₀} {f g : BS G₁ a b} : G₂ f g →
    (N.evalSentence obj inverses hom f ⟶ N.evalSentence obj inverses hom g)

variable {N}

mutual
/-- The value of a paragraph: concatenation is vertical composition, `x⁻¹ ↦` the inverse cell.
See more: Schommer-Pries, The classification of two-dimensional extended TQFTs, Definition 2.73.
Catalogue: qt-def-free-symmetric-monoidal-bicategory-on-a-symmetric-monoidal-2. -/
def Interpretation.evalParagraph (κ : N.Interpretation G₂) : {a b : BW G₀} → {f g : BS G₁ a b} →
    Paragraph G₂ f g →
      (N.evalSentence κ.obj κ.inverses κ.hom f ⟶ N.evalSentence κ.obj κ.inverses κ.hom g)
  | _, _, _, _, .single x => κ.evalAtom x
  | _, _, _, _, .cons x p => κ.evalParagraph p ≫ κ.evalAtom x

/-- The value of an atom: `𝔢[p ∗ p'] = 𝔢[p'] ▷ f ≫ g' ◁ 𝔢[p]` and `𝔢[p ⊗ p'] = 𝔢[p] ⊗ 𝔢[p']`.
See more: Schommer-Pries, The classification of two-dimensional extended TQFTs, Definition 2.73.
Catalogue: qt-def-free-symmetric-monoidal-bicategory-on-a-symmetric-monoidal-2. -/
def Interpretation.evalAtom (κ : N.Interpretation G₂) : {a b : BW G₀} → {f g : BS G₁ a b} →
    Paragraph.Atom G₂ f g →
      (N.evalSentence κ.obj κ.inverses κ.hom f ⟶ N.evalSentence κ.obj κ.inverses κ.hom g)
  | _, _, _, _, .word (.gen e) => κ.hom₂ e
  | _, _, _, _, .word (.sym x) => (N.evalSymbol₂ κ.obj κ.inverses κ.hom x).hom
  | _, _, _, _, .word (.symInv x) => (N.evalSymbol₂ κ.obj κ.inverses κ.hom x).inv
  | _, _, _, _, .hcomp p p' => κ.evalParagraph p' ▷ _ ≫ _ ◁ κ.evalParagraph p
  | _, _, _, _, .tensor p p' => N.tensor.tensor.map₂ (κ.evalParagraph p ×ₘ κ.evalParagraph p')
end

end SymmetricMonoidalBicat

/-- The identification `~` on paragraphs of Def. 2.73: equal values under every interpretation in
every symmetric monoidal bicategory. The source gives it from below, as the finest congruence whose
classes form a symmetric monoidal bicategory; that is the same relation
(`PresentationSanity.freeRel_iff_finest`).
See more: Schommer-Pries, The classification of two-dimensional extended TQFTs, Definition 2.73.
Catalogue: qt-def-free-symmetric-monoidal-bicategory-on-a-symmetric-monoidal-2. -/
def SymmetricMonoidalComputad.FreeRel (G : SymmetricMonoidalComputad.{u}) {a b : BW G.gen₀}
    {f g : BS G.gen₁ a b} (p q : Paragraph G.gen₂ f g) : Prop :=
  ∀ (N : SymmetricMonoidalBicat.{u, u, u}), ∀ κ : N.Interpretation G.gen₂,
    κ.evalParagraph p = κ.evalParagraph q

/-- The congruence `~` on the 2-morphisms of `M` generated by a set `R` of parallel pairs:
the finest equivalence relation containing `R` and closed under `η ∘ - ∘ ζ`, `- ∗ ζ`, `η ∗ -`,
`- ⊗ ζ` and `η ⊗ -`.
See more: Schommer-Pries, The classification of two-dimensional extended TQFTs, §2.10, unnumbered
(between Definition 2.73 and Proposition 2.74).
Catalogue: qt-def-generating-relations-and-the-congruence-they-generate-on-2-m. -/
inductive SymmetricMonoidalBicat.TwoCellCongr (M : SymmetricMonoidalBicat.{w, v, u})
    (R : ∀ {a b : M.carrier} {f g : a ⟶ b}, (f ⟶ g) → (f ⟶ g) → Prop) :
    ∀ {a b : M.carrier} {f g : a ⟶ b}, (f ⟶ g) → (f ⟶ g) → Prop
  | of {a b : M.carrier} {f g : a ⟶ b} {θ θ' : f ⟶ g} : R θ θ' → TwoCellCongr M R θ θ'
  | refl {a b : M.carrier} {f g : a ⟶ b} (θ : f ⟶ g) : TwoCellCongr M R θ θ
  | symm {a b : M.carrier} {f g : a ⟶ b} {θ θ' : f ⟶ g} :
      TwoCellCongr M R θ θ' → TwoCellCongr M R θ' θ
  | trans {a b : M.carrier} {f g : a ⟶ b} {θ θ' θ'' : f ⟶ g} :
      TwoCellCongr M R θ θ' → TwoCellCongr M R θ' θ'' → TwoCellCongr M R θ θ''
  | comp {a b : M.carrier} {f f' g' g : a ⟶ b} (η : f ⟶ f') {θ θ' : f' ⟶ g'} (ζ : g' ⟶ g) :
      TwoCellCongr M R θ θ' → TwoCellCongr M R (η ≫ θ ≫ ζ) (η ≫ θ' ≫ ζ)
  | hcompLeft {a b c : M.carrier} {f f' : a ⟶ b} {g g' : b ⟶ c} {θ θ' : f ⟶ f'} (ζ : g ⟶ g') :
      TwoCellCongr M R θ θ' → TwoCellCongr M R (θ ▷ g ≫ f' ◁ ζ) (θ' ▷ g ≫ f' ◁ ζ)
  | hcompRight {a b c : M.carrier} {f f' : a ⟶ b} {g g' : b ⟶ c} (η : f ⟶ f') {θ θ' : g ⟶ g'} :
      TwoCellCongr M R θ θ' → TwoCellCongr M R (η ▷ g ≫ f' ◁ θ) (η ▷ g ≫ f' ◁ θ')
  | tensorLeft {a b a' b' : M.carrier} {f f' : a ⟶ b} {g g' : a' ⟶ b'} {θ θ' : f ⟶ f'}
      (ζ : g ⟶ g') : TwoCellCongr M R θ θ' →
        TwoCellCongr M R (M.tensor.tensor.map₂ (show ((f, g) : (a, a') ⟶ (b, b')) ⟶ (f', g')
          from (θ, ζ))) (M.tensor.tensor.map₂ (show ((f, g) : (a, a') ⟶ (b, b')) ⟶ (f', g')
          from (θ', ζ)))
  | tensorRight {a b a' b' : M.carrier} {f f' : a ⟶ b} {g g' : a' ⟶ b'} (η : f ⟶ f')
      {θ θ' : g ⟶ g'} : TwoCellCongr M R θ θ' →
        TwoCellCongr M R (M.tensor.tensor.map₂ (show ((f, g) : (a, a') ⟶ (b, b')) ⟶ (f', g')
          from (η, θ))) (M.tensor.tensor.map₂ (show ((f, g) : (a, a') ⟶ (b, b')) ⟶ (f', g')
          from (η, θ')))

/-- See more: Schommer-Pries, The classification of two-dimensional extended TQFTs, §2.10, unnumbered
(just before Proposition 2.74).
Catalogue: qt-def-quotient-of-a-symmetric-monoidal-bicategory-by-a-set-of-gene. -/
structure SymmetricMonoidalBicat.QuotientBy (M : SymmetricMonoidalBicat.{w, v, u})
    (R : ∀ {a b : M.carrier} {f g : a ⟶ b}, (f ⟶ g) → (f ⟶ g) → Prop) where
  /-- The quotient symmetric monoidal bicategory. -/
  quotient : SymmetricMonoidalBicat.{w, v, u}
  /-- The quotient homomorphism. -/
  proj : SymmetricMonoidalHomomorphismData M.str quotient.str
  /-- The quotient homomorphism is strict. -/
  isStrict : proj.IsStrict
  /-- It is bijective on objects. -/
  obj_bijective : Function.Bijective proj.obj
  /-- It is bijective on each set of 1-morphisms. -/
  map_bijective (a b : M.carrier) : Function.Bijective (fun f : a ⟶ b => proj.map f)
  /-- It is surjective on each set of 2-morphisms. -/
  map₂_surjective {a b : M.carrier} (f g : a ⟶ b) :
    Function.Surjective (fun θ : f ⟶ g => proj.map₂ θ)
  /-- Two 2-morphisms have the same image exactly when they are related by `~`. -/
  map₂_eq_iff {a b : M.carrier} {f g : a ⟶ b} (θ θ' : f ⟶ g) :
    proj.map₂ θ = proj.map₂ θ' ↔ M.TwoCellCongr R θ θ'
  /-- `π` of `M/R` is the image of `π` of `M` (up to the transports of `IsStrict`). -/
  map₂_pentagonator (A B C D : M.carrier) : HEq (proj.map₂ (M.pentagonator.app A B C D).hom)
    (quotient.pentagonator.app (proj.obj A) (proj.obj B) (proj.obj C) (proj.obj D)).hom
  /-- The 2-unitor `λ` of `M/R` is the image of that of `M`. -/
  map₂_leftApp (A B : M.carrier) : HEq (proj.map₂ (M.unitors.leftApp A B).hom)
    (quotient.unitors.leftApp (proj.obj A) (proj.obj B)).hom
  /-- The 2-unitor `μ` of `M/R` is the image of that of `M`. -/
  map₂_middleApp (A B : M.carrier) : HEq (proj.map₂ (M.unitors.middleApp A B).hom)
    (quotient.unitors.middleApp (proj.obj A) (proj.obj B)).hom
  /-- The 2-unitor `ρ` of `M/R` is the image of that of `M`. -/
  map₂_rightApp (A B : M.carrier) : HEq (proj.map₂ (M.unitors.rightApp A B).hom)
    (quotient.unitors.rightApp (proj.obj A) (proj.obj B)).hom
  /-- The hexagonator `R` of `M/R` is the image of that of `M`. -/
  map₂_hexR (A B C : M.carrier) : HEq (proj.map₂ (M.str.hexagonators.hexR A B C).hom)
    (quotient.str.hexagonators.hexR (proj.obj A) (proj.obj B) (proj.obj C)).hom
  /-- The hexagonator `S` of `M/R` is the image of that of `M`. -/
  map₂_hexS (A B C : M.carrier) : HEq (proj.map₂ (M.str.hexagonators.hexS A B C).hom)
    (quotient.str.hexagonators.hexS (proj.obj A) (proj.obj B) (proj.obj C)).hom
  /-- The adjoint inverse `a•` of `M/R` is the image of that of `M`. -/
  map_assocInvApp (A B C : M.carrier) : HEq (proj.map (M.tensor.assocInvApp A B C))
    (quotient.tensor.assocInvApp (proj.obj A) (proj.obj B) (proj.obj C))
  /-- The unit `1 ≅ a ≫ a•` of `M/R` is the image of that of `M`. -/
  map₂_assocUnit (A B C : M.carrier) : HEq (proj.map₂ (M.tensor.assocUnitIso A B C).hom)
    (quotient.tensor.assocUnitIso (proj.obj A) (proj.obj B) (proj.obj C)).hom
  /-- The counit `a• ≫ a ≅ 1` of `M/R` is the image of that of `M`. -/
  map₂_assocCounit (A B C : M.carrier) : HEq (proj.map₂ (M.tensor.assocCounitIso A B C).hom)
    (quotient.tensor.assocCounitIso (proj.obj A) (proj.obj B) (proj.obj C)).hom
  /-- The adjoint inverse `l•` of `M/R` is the image of that of `M`. -/
  map_leftUnitorInv (A : M.carrier) : HEq (proj.map (M.unit.leftUnitor.inv.app A))
    (quotient.unit.leftUnitor.inv.app (proj.obj A))
  /-- The unit `1 ≅ l ≫ l•` of `M/R` is the image of that of `M`. -/
  map₂_leftUnitorUnit (A : M.carrier) : HEq (proj.map₂ (M.unit.leftUnitor.unit.hom.as.app A))
    (quotient.unit.leftUnitor.unit.hom.as.app (proj.obj A))
  /-- The counit `l• ≫ l ≅ 1` of `M/R` is the image of that of `M`. -/
  map₂_leftUnitorCounit (A : M.carrier) :
    HEq (proj.map₂ (M.unit.leftUnitor.counit.hom.as.app A))
      (quotient.unit.leftUnitor.counit.hom.as.app (proj.obj A))
  /-- The adjoint inverse `r•` of `M/R` is the image of that of `M`. -/
  map_rightUnitorInv (A : M.carrier) : HEq (proj.map (M.unit.rightUnitor.inv.app A))
    (quotient.unit.rightUnitor.inv.app (proj.obj A))
  /-- The unit `1 ≅ r ≫ r•` of `M/R` is the image of that of `M`. -/
  map₂_rightUnitorUnit (A : M.carrier) :
    HEq (proj.map₂ (M.unit.rightUnitor.unit.hom.as.app A))
      (quotient.unit.rightUnitor.unit.hom.as.app (proj.obj A))
  /-- The counit `r• ≫ r ≅ 1` of `M/R` is the image of that of `M`. -/
  map₂_rightUnitorCounit (A : M.carrier) :
    HEq (proj.map₂ (M.unit.rightUnitor.counit.hom.as.app A))
      (quotient.unit.rightUnitor.counit.hom.as.app (proj.obj A))
  /-- The adjoint inverse `b•` of `M/R` is the image of that of `M`. -/
  map_bInvApp (A B : M.carrier) : HEq (proj.map (M.str.braiding.bInvApp A B))
    (quotient.str.braiding.bInvApp (proj.obj A) (proj.obj B))
  /-- The unit `1 ≅ b ≫ b•` of `M/R` is the image of that of `M`. -/
  map₂_braidingUnit (A B : M.carrier) :
    HEq (proj.map₂ (M.str.braiding.unit.hom.as.app (A, B)))
      (quotient.str.braiding.unit.hom.as.app (proj.obj A, proj.obj B))
  /-- The counit `b• ≫ b ≅ 1` of `M/R` is the image of that of `M`. -/
  map₂_braidingCounit (A B : M.carrier) :
    HEq (proj.map₂ (M.str.braiding.bCounitIso A B).hom)
      (quotient.str.braiding.bCounitIso (proj.obj A) (proj.obj B)).hom

/-- A symmetric monoidal 3-computad (presentation) `P = (G, R)`: a 2-computad with generating
relations, parallel pairs of paragraphs (representatives of 2-morphisms of F(G)).
See more: Schommer-Pries, The classification of two-dimensional extended TQFTs, Definition 2.75.
See more: Pstrągowski, On dualizable objects in monoidal bicategories, p. 50, prose.
Catalogue: qt-def-presentation-of-a-symmetric-monoidal-bicategory-symmetric-mo.

See more: schommer-pries-thesis-2d-extended-tqft p.176 -/
structure SymmetricMonoidalPresentation extends SymmetricMonoidalComputad.{u} where
  /-- The generating relations `R`. -/
  rel {a b : BW gen₀} {f g : BS gen₁ a b} : Paragraph gen₂ f g → Paragraph gen₂ f g → Prop

/-- The identification on paragraphs of `F(P) = F(G)/R`: equal values under every
interpretation, in every symmetric monoidal bicategory, that identifies the pairs of `R`. It is the
finest congruence on paragraphs that contains `~` and `R` (`PresentationSanity.rel_iff_finest`).
See more: Schommer-Pries, The classification of two-dimensional extended TQFTs, Definition 2.75.
See more: Pstrągowski, On dualizable objects in monoidal bicategories, p. 50, prose.
Catalogue: qt-def-presentation-of-a-symmetric-monoidal-bicategory-symmetric-mo. -/
def SymmetricMonoidalPresentation.Rel (P : SymmetricMonoidalPresentation.{u}) {a b : BW P.gen₀}
    {f g : BS P.gen₁ a b} (p q : Paragraph P.gen₂ f g) : Prop :=
  ∀ (N : SymmetricMonoidalBicat.{u, u, u}), ∀ κ : N.Interpretation P.gen₂,
    (∀ {a b : BW P.gen₀} {f g : BS P.gen₁ a b} (r s : Paragraph P.gen₂ f g),
      P.rel r s → κ.evalParagraph r = κ.evalParagraph s) → κ.evalParagraph p = κ.evalParagraph q

end CategoryTheory.Bicategory
