import Mathlib.CategoryTheory.Monoidal.Free.Basic

/-!
# Generating data of monoidal bicategories

A free generating datum consists of generating objects, of generating 1-cells between words in the
objects, and of generating 2-cells between sentences in the 1-cells. The words and sentences are
written with all the constraint cells of a monoidal bicategory as symbols, so that a monoidal
bicategory is presented by the datum together with relations between its 2-cells.

## Main definitions

* `CategoryTheory.Bicategory.MonoidalGeneratingDatum₀`,
  `CategoryTheory.Bicategory.MonoidalGeneratingDatum₁`,
  `CategoryTheory.Bicategory.MonoidalGeneratingDatum`: the data in dimensions up to zero, one and
  two.
* `CategoryTheory.Bicategory.MonoidalGeneratingDatum₁.BinarySentence`: the formal 1-cells.
* `CategoryTheory.Bicategory.MonoidalGeneratingDatum.BinarySentence`: the formal 2-cells.
-/

universe u

namespace CategoryTheory.Bicategory

local notation "BW" => FreeMonoidalCategory

/-- A 0-truncated generating datum: a set `G₀` of generating objects (words: `BW(G₀)`).
See more: Pstrągowski, On dualizable objects in monoidal bicategories, Definition A.1.
See more: Schommer-Pries, The classification of two-dimensional extended TQFTs, Definition 2.70.
Catalogue: qt-def-computad. -/
structure MonoidalGeneratingDatum₀ where
  /-- The generating objects `G₀`. -/
  gen₀ : Type u

/-- Table 3: `l_X : I ⊗ X → X`, `r_X : X ⊗ I → X`, `a_{X,Y,Z} : (X ⊗ Y) ⊗ Z → X ⊗ (Y ⊗ Z)`.
See more: Pstrągowski, On dualizable objects in monoidal bicategories, §A.1, unnumbered (within
Definition A.2, using Table 3).
Catalogue: qt-def-binary-words-in-a-1-truncated-generating-datum. -/
inductive MonoidalGeneratingDatum₀.Symbol (G : MonoidalGeneratingDatum₀.{u}) :
    BW G.gen₀ → BW G.gen₀ → Type u
  /-- The left unitor `l_X`. -/
  | leftUnitor (X : BW G.gen₀) : MonoidalGeneratingDatum₀.Symbol G (.tensor .unit X) X
  /-- The right unitor `r_X`. -/
  | rightUnitor (X : BW G.gen₀) : MonoidalGeneratingDatum₀.Symbol G (.tensor X .unit) X
  /-- The associator `a_{X,Y,Z}`. -/
  | associator (X Y Z : BW G.gen₀) :
      MonoidalGeneratingDatum₀.Symbol G (.tensor (.tensor X Y) Z) (.tensor X (.tensor Y Z))

/-- A 1-truncated generating datum `(G₀, G₁)`: a set `G₁` of generating 1-cells, with a source and a
target in the words `BW(G₀)`.
See more: Pstrągowski, On dualizable objects in monoidal bicategories, Definition A.2.
See more: Schommer-Pries, The classification of two-dimensional extended TQFTs, Definition 2.71.
Catalogue: qt-def-1-computad-1-truncated-generating-datum. -/
structure MonoidalGeneratingDatum₁ extends MonoidalGeneratingDatum₀.{u} where
  /-- The generating 1-cells `G₁`. -/
  gen₁ : Type u
  /-- The source and target maps `s, t : G₁ → BW(G₀)`. -/
  (src tgt : gen₁ → BW gen₀)

namespace MonoidalGeneratingDatum₁

/-- The binary words `BW(G₁)`: `id_X : X → X`, a Table 3 symbol `x`, its formal inverse `x•`
(source and target exchanged), and each generator `f : s(f) → t(f)`.
See more: Pstrągowski, On dualizable objects in monoidal bicategories, §A.1, unnumbered (within
Definition A.2, using Table 3).
Catalogue: qt-def-binary-words-in-a-1-truncated-generating-datum. -/
inductive BinaryWord (G : MonoidalGeneratingDatum₁.{u}) : BW G.gen₀ → BW G.gen₀ → Type u
  /-- The identity `id_X`. -/
  | id (X : BW G.gen₀) : BinaryWord G X X
  /-- A symbol of Table 3. -/
  | sym {X Y : BW G.gen₀} (x : G.Symbol X Y) : BinaryWord G X Y
  /-- The formal inverse `x•` of a symbol of Table 3. -/
  | symInv {X Y : BW G.gen₀} (x : G.Symbol X Y) : BinaryWord G Y X
  /-- A generating 1-cell. -/
  | gen (f : G.gen₁) : BinaryWord G (G.src f) (G.tgt f)

/-- The binary sentences `BS(G₁)`: binary words, composites `(g) ∘ (f)` when `t(f) = s(g)`, and
tensor products `f ⊗ g : s(f) ⊗ s(g) → t(f) ⊗ t(g)`.
See more: Pstrągowski, On dualizable objects in monoidal bicategories, §A.1, unnumbered (within
Definition A.2).
Catalogue: qt-def-binary-sentences-in-a-1-truncated-generating-datum. -/
inductive BinarySentence (G : MonoidalGeneratingDatum₁.{u}) : BW G.gen₀ → BW G.gen₀ → Type u
  /-- A binary word. -/
  | word {X Y : BW G.gen₀} (f : G.BinaryWord X Y) : BinarySentence G X Y
  /-- The composite `g ∘ f`. -/
  | comp {X Y Z : BW G.gen₀} (g : BinarySentence G Y Z) (f : BinarySentence G X Y) :
      BinarySentence G X Z
  /-- The tensor product `f ⊗ g`. -/
  | tensor {X Y X' Y' : BW G.gen₀} (f : BinarySentence G X Y) (g : BinarySentence G X' Y') :
      BinarySentence G (.tensor X X') (.tensor Y Y')

end MonoidalGeneratingDatum₁

open MonoidalGeneratingDatum₀ MonoidalGeneratingDatum₁

local notation "BS(" G ")" => Σ X Y : BW (gen₀ (toMonoidalGeneratingDatum₀ G)), BinarySentence G X Y
local notation "⌜" f "⌝" => Sigma.mk _ (Sigma.mk _ f)
local infixr:80 " ⊚ " => BinarySentence.comp
local infixr:70 " ⊠ " => BinarySentence.tensor
local notation "𝔦[" X "]" => BinarySentence.word (BinaryWord.id X)
local notation "𝔵[" x "]" => BinarySentence.word (BinaryWord.sym x)
local notation "𝔵•[" x "]" => BinarySentence.word (BinaryWord.symInv x)
local notation "𝔩[" X "]" => 𝔵[Symbol.leftUnitor X]
local notation "𝔯[" X "]" => 𝔵[Symbol.rightUnitor X]
local notation "𝔯•[" X "]" => 𝔵•[Symbol.rightUnitor X]
local notation "𝔞[" X ", " Y ", " Z "]" => 𝔵[Symbol.associator X Y Z]

namespace MonoidalGeneratingDatum₁

/-- The constraint symbols of Tables 4–6, with their sources and targets: `id_f`, `ac`, `rᶜ`,
`lᶜ` (Table 4); `φ⊗_{(f,g),(f',g')}`, `α_{f,g,h}`, `l_f`, `r_f` (Table 5); `φ⊗_{(A,B)}`, `π`, `μ`,
`λ`, `ρ` (Table 6). Our readings of likely misprints: (1) `ac` takes `f'' : A → B`, `f' : B → C`, `f : C → D`;
(2) Table 5, the source of `φ⊗` is read `(f ⊗ g) ∘ (f' ⊗ g')`; (3) `r_f` has target `f ∘ r_B`; (4),
(5) `μ`, `ρ` use `r•` where the source writes `r`; (6) Table 6, the target of `λ` printed ⸢lA⊗B ◦
1,A,B⸣ is read `l_{A⊗B} ∘ a_{I,A,B}`.
See more: Pstrągowski, On dualizable objects in monoidal bicategories, §A.1, unnumbered (within
Definition A.3, using Tables 4-6).
Catalogue: qt-def-binary-words-in-g2-for-a-free-generating-datum. -/
inductive ConstraintSymbol (G : MonoidalGeneratingDatum₁.{u}) : BS(G) → BS(G) → Type u
  /-- The identity 2-cell `id_f`. -/
  | id {A B : BW G.gen₀} (f : G.BinarySentence A B) : ConstraintSymbol G ⌜f⌝ ⌜f⌝
  /-- The associativity `ac` of the composition of 1-cells. -/
  | assoc {A B C D : BW G.gen₀} (f : G.BinarySentence C D) (f' : G.BinarySentence B C)
      (f'' : G.BinarySentence A B) : ConstraintSymbol G ⌜(f ⊚ f') ⊚ f''⌝ ⌜f ⊚ (f' ⊚ f'')⌝
  /-- The right unit law `rᶜ` of the composition of 1-cells. -/
  | rightUnit {A B : BW G.gen₀} (f : G.BinarySentence A B) : ConstraintSymbol G ⌜f ⊚ 𝔦[A]⌝ ⌜f⌝
  /-- The left unit law `lᶜ` of the composition of 1-cells. -/
  | leftUnit {A B : BW G.gen₀} (f : G.BinarySentence A B) : ConstraintSymbol G ⌜𝔦[B] ⊚ f⌝ ⌜f⌝
  /-- The interchange `φ⊗` of composites and tensor products. -/
  | tensorator {A B C X Y Z : BW G.gen₀} (f : G.BinarySentence B C) (f' : G.BinarySentence A B)
      (g : G.BinarySentence Y Z) (g' : G.BinarySentence X Y) :
      ConstraintSymbol G ⌜(f ⊠ g) ⊚ (f' ⊠ g')⌝ ⌜(f ⊚ f') ⊠ (g ⊚ g')⌝
  /-- The naturality cell `α_{f,g,h}` of the associator. -/
  | assocNat {B C Y Z P Q : BW G.gen₀} (f : G.BinarySentence B C) (g : G.BinarySentence Y Z)
      (h : G.BinarySentence P Q) :
      ConstraintSymbol G ⌜𝔞[C, Z, Q] ⊚ ((f ⊠ g) ⊠ h)⌝ ⌜(f ⊠ (g ⊠ h)) ⊚ 𝔞[B, Y, P]⌝
  /-- The naturality cell `l_f` of the left unitor. -/
  | leftUnitorNat {B C : BW G.gen₀} (f : G.BinarySentence B C) :
      ConstraintSymbol G ⌜𝔩[C] ⊚ (𝔦[.unit] ⊠ f)⌝ ⌜f ⊚ 𝔩[B]⌝
  /-- The naturality cell `r_f` of the right unitor. -/
  | rightUnitorNat {B C : BW G.gen₀} (f : G.BinarySentence B C) :
      ConstraintSymbol G ⌜𝔯[C] ⊚ (f ⊠ 𝔦[.unit])⌝ ⌜f ⊚ 𝔯[B]⌝
  /-- The comparison `φ⊗_{(A,B)}` of the identity of `A ⊗ B` with `id_A ⊗ id_B`. -/
  | tensorUnit (A B : BW G.gen₀) : ConstraintSymbol G ⌜𝔦[A.tensor B]⌝ ⌜𝔦[A] ⊠ 𝔦[B]⌝
  /-- The pentagonator `π`. -/
  | pentagonator (A B C D : BW G.gen₀) : ConstraintSymbol G
      ⌜((𝔦[A] ⊠ 𝔞[B, C, D]) ⊚ 𝔞[A, B.tensor C, D]) ⊚ (𝔞[A, B, C] ⊠ 𝔦[D])⌝
      ⌜𝔞[A, B, C.tensor D] ⊚ 𝔞[A.tensor B, C, D]⌝
  /-- The middle 2-unitor `μ`. -/
  | middleUnitor (A B : BW G.gen₀) : ConstraintSymbol G
      ⌜((𝔦[A] ⊠ 𝔩[B]) ⊚ 𝔞[A, .unit, B]) ⊚ (𝔯•[A] ⊠ 𝔦[B])⌝ ⌜𝔦[A.tensor B]⌝
  /-- The left 2-unitor `λ`. -/
  | leftUnitor₂ (A B : BW G.gen₀) :
      ConstraintSymbol G ⌜𝔩[A] ⊠ 𝔦[B]⌝ ⌜𝔩[A.tensor B] ⊚ 𝔞[.unit, A, B]⌝
  /-- The right 2-unitor `ρ`. -/
  | rightUnitor₂ (A B : BW G.gen₀) :
      ConstraintSymbol G ⌜𝔦[A] ⊠ 𝔯•[B]⌝ ⌜𝔞[A, B, .unit] ⊚ 𝔯•[A.tensor B]⌝

end MonoidalGeneratingDatum₁

/-- A free generating datum `(G₀, G₁, G₂)`: a 1-truncated datum, a set `G₂` of generating 2-cells
and maps `s, t : G₂ → BS(G₁)` with `s(s(ζ)) = s(t(ζ))`, `t(s(ζ)) = t(t(ζ))` (globularity).
See more: Pstrągowski, On dualizable objects in monoidal bicategories, Definition A.3.
See more: Schommer-Pries, The classification of two-dimensional extended TQFTs, Definition 2.72
(the symmetric variant, a different notion whose `BS(G₁)` also has braidings; that variant is
`SymmetricMonoidalComputad` in `Canon.CategoryTheory.Bicategory.Monoidal.Presentation`).
Catalogue: qt-def-computad-for-a-monoidal-bicategory. -/
structure MonoidalGeneratingDatum where
  /-- The underlying 1-truncated generating datum `(G₀, G₁)`, the 1-truncation. -/
  trunc₁ : MonoidalGeneratingDatum₁.{u}
  /-- The generating 2-cells `G₂`. -/
  gen₂ : Type u
  /-- The source and target maps `s, t : G₂ → BS(G₁)`. -/
  (src₂ tgt₂ : gen₂ → BS(trunc₁))
  /-- Globularity: `s(s(ζ)) = s(t(ζ))`. -/
  src_src₂ (ζ : gen₂) : (src₂ ζ).1 = (tgt₂ ζ).1
  /-- Globularity: `t(s(ζ)) = t(t(ζ))`. -/
  tgt_src₂ (ζ : gen₂) : (src₂ ζ).2.1 = (tgt₂ ζ).2.1

namespace MonoidalGeneratingDatum

/-- The binary words in `G₂`: `μ_x : id_{s(x)} ⇒ x• ∘ x`, `ε_x : x ∘ x• ⇒ id_{t(x)}` (Table 3
`x`) and their formal inverses `μ_x⁻¹`, `ε_x⁻¹`; a constraint symbol `x` (Tables 4–6) and `x⁻¹`;
each generator `ζ : s(ζ) ⇒ t(ζ)`.
See more: Pstrągowski, On dualizable objects in monoidal bicategories, §A.1, unnumbered (within
Definition A.3, using Tables 4-6).
Catalogue: qt-def-binary-words-in-g2-for-a-free-generating-datum.
Convention: the unit `μ_x` and counit `ε_x` of a Table 3 symbol `x` have formal inverses too, as `x` is to be an equivalence with inverse `x•` (so in the symmetric case, Schommer-Pries, Table 2.5); Definition A.3 lists them without inverses. -/
inductive BinaryWord (G : MonoidalGeneratingDatum.{u}) : BS(G.trunc₁) → BS(G.trunc₁) → Type u
  /-- The unit `μ_x` of a symbol `x` of Table 3 and its inverse `x•`. -/
  | unit {X Y : BW G.trunc₁.gen₀} (x : G.trunc₁.Symbol X Y) :
      BinaryWord G ⌜𝔦[X]⌝ ⌜𝔵•[x] ⊚ 𝔵[x]⌝
  /-- The formal inverse of `μ_x`. -/
  | unitInv {X Y : BW G.trunc₁.gen₀} (x : G.trunc₁.Symbol X Y) :
      BinaryWord G ⌜𝔵•[x] ⊚ 𝔵[x]⌝ ⌜𝔦[X]⌝
  /-- The counit `ε_x` of a symbol `x` of Table 3 and its inverse `x•`. -/
  | counit {X Y : BW G.trunc₁.gen₀} (x : G.trunc₁.Symbol X Y) :
      BinaryWord G ⌜𝔵[x] ⊚ 𝔵•[x]⌝ ⌜𝔦[Y]⌝
  /-- The formal inverse of `ε_x`. -/
  | counitInv {X Y : BW G.trunc₁.gen₀} (x : G.trunc₁.Symbol X Y) :
      BinaryWord G ⌜𝔦[Y]⌝ ⌜𝔵[x] ⊚ 𝔵•[x]⌝
  /-- A constraint symbol. -/
  | sym {s t : BS(G.trunc₁)} (x : G.trunc₁.ConstraintSymbol s t) : BinaryWord G s t
  /-- The formal inverse of a constraint symbol. -/
  | symInv {s t : BS(G.trunc₁)} (x : G.trunc₁.ConstraintSymbol s t) : BinaryWord G t s
  /-- A generating 2-cell. -/
  | gen (ζ : G.gen₂) : BinaryWord G (G.src₂ ζ) (G.tgt₂ ζ)

mutual
/-- A non-composite binary sentence in `G₂`: a binary word, a horizontal composite `β ∗ α`
(`t(t(α)) = s(s(β))`) of sentences with source `s(β) ∘ s(α)`, or a tensor product `u ⊗ v`.
See more: Pstrągowski, On dualizable objects in monoidal bicategories, §A.1, unnumbered (within
Definition A.3).
Catalogue: qt-def-binary-sentences-in-g2-for-a-free-generating-datum. -/
inductive BinarySentence.Atom (G : MonoidalGeneratingDatum.{u}) :
    BS(G.trunc₁) → BS(G.trunc₁) → Type u
  /-- A binary word. -/
  | word {s t : BS(G.trunc₁)} (α : G.BinaryWord s t) : BinarySentence.Atom G s t
  /-- The horizontal composite `β ∗ α`. -/
  | hcomp {X Y Z : BW G.trunc₁.gen₀} {f f' : G.trunc₁.BinarySentence X Y}
      {g g' : G.trunc₁.BinarySentence Y Z} (β : BinarySentence G ⌜g⌝ ⌜g'⌝)
      (α : BinarySentence G ⌜f⌝ ⌜f'⌝) : BinarySentence.Atom G ⌜g ⊚ f⌝ ⌜g' ⊚ f'⌝
  /-- The tensor product `u ⊗ v`. -/
  | tensor {X Y X' Y' : BW G.trunc₁.gen₀} {f f' : G.trunc₁.BinarySentence X Y}
      {g g' : G.trunc₁.BinarySentence X' Y'} (u : BinarySentence G ⌜f⌝ ⌜f'⌝)
      (v : BinarySentence G ⌜g⌝ ⌜g'⌝) : BinarySentence.Atom G ⌜f ⊠ g⌝ ⌜f' ⊠ g'⌝

/-- The binary sentences `BS(G₂)`: non-empty composable strings `p_k ⋯ p₀` of non-composite
sentences, `s(pᵢ) = t(pᵢ₋₁)`, with source `s(p₀)` and target `t(p_k)`; `cons p q` is `p q`.
See more: Pstrągowski, On dualizable objects in monoidal bicategories, §A.1, unnumbered (within
Definition A.3).
Catalogue: qt-def-binary-sentences-in-g2-for-a-free-generating-datum. -/
inductive BinarySentence (G : MonoidalGeneratingDatum.{u}) :
    BS(G.trunc₁) → BS(G.trunc₁) → Type u
  /-- One sentence that is not a composite. -/
  | single {s t : BS(G.trunc₁)} (p : BinarySentence.Atom G s t) : BinarySentence G s t
  /-- The composite `p q` of a sentence `q` with a further one `p` that is not a composite. -/
  | cons {s t r : BS(G.trunc₁)} (p : BinarySentence.Atom G t r) (q : BinarySentence G s t) :
      BinarySentence G s r
end

/-- The composite `p ∘ q` of composable binary sentences in `G₂`: the concatenation `p q`.
See more: Pstrągowski, On dualizable objects in monoidal bicategories, §A.1, unnumbered (within
Definition A.3).
Catalogue: qt-def-binary-sentences-in-g2-for-a-free-generating-datum. -/
def BinarySentence.vcomp {G : MonoidalGeneratingDatum.{u}} {r s t : BS(G.trunc₁)} :
    G.BinarySentence s t → G.BinarySentence r s → G.BinarySentence r t
  | .single p, q => .cons p q
  | .cons p p', q => .cons p (p'.vcomp q)

end MonoidalGeneratingDatum

end CategoryTheory.Bicategory
