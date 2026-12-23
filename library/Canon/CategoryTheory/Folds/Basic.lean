import Canon.CategoryTheory.Reedy.Inverse
import Mathlib.CategoryTheory.ComposableArrows.Basic
import Mathlib.CategoryTheory.PathCategory.Basic
import Mathlib.CategoryTheory.Quotient
import Mathlib.Data.Fin.VecNotation
import Mathlib.Order.Lattice.Nat

universe w w' v u

open CategoryTheory MorphismProperty

namespace CategoryTheory

variable {C : Type u} [Category.{v} C]

/-- The nonidentity arrows `p : X ⟶ K_p` with domain `X`: the dependencies of `X`.
Original citation: Riehl, Verity, Elements of ∞-Category Theory, Definition 11.2.1.
See more: Makkai, First Order Logic with Dependent Sorts, with Applications to Category Theory, §1.
Catalogue: ht-def-simple-inverse-category. -/
abbrev NonidArrow (X : C) : Type (max u v) := {p : Σ Y : C, X ⟶ Y // ¬ identities C p.2}

variable (C) in
/-- A simple inverse category: an inverse category in which each object has only finitely many
nonidentity arrows out of it (finite fan-out).
Original citation: Riehl, Verity, Elements of ∞-Category Theory, Definition 11.2.1.
See more: Makkai, First Order Logic with Dependent Sorts, with Applications to Category Theory, §1.
Catalogue: ht-def-simple-inverse-category. -/
structure IsSimpleInverse : Prop where
  nonempty_inverseStructure : Nonempty (HomotopicalAlgebra.InverseStructure C)
  finite_nonidArrow (X : C) : Finite (NonidArrow X)

/-- An object is maximal when it is the codomain of no nonidentity arrow.
Original citation: Riehl, Verity, Elements of ∞-Category Theory, Definition 11.2.1.
See more: Makkai, First Order Logic with Dependent Sorts, with Applications to Category Theory, §1.
Catalogue: ht-def-simple-inverse-category. -/
def IsMaximalObject (X : C) : Prop := ∀ ⦃Y : C⦄ (f : Y ⟶ X), identities C f

/-- The canonical degree of a simple inverse category: `deg X` is the least number exceeding the
degree of the codomain of every nonidentity arrow out of `X` (so `0` if there is none).
Original citation: Riehl, Verity, Elements of ∞-Category Theory, Definition 11.2.1.
See more: Makkai, First Order Logic with Dependent Sorts, with Applications to Category Theory, §1.
Catalogue: ht-def-simple-inverse-category. -/
noncomputable def IsSimpleInverse.deg (h : IsSimpleInverse C) : C → ℕ :=
  WellFounded.fix (r := fun Y X : C ↦ ∃ f : X ⟶ Y, ¬ identities C f)
    (h.1.elim fun r ↦ Subrelation.wf (fun {_ _} ⟨f, hf⟩ ↦ r.lt₁ f trivial hf)
      (InvImage.wf r.deg wellFounded_lt))
    fun X deg ↦ ⨆ p : NonidArrow X, deg p.1.1 ⟨p.1.2, p.2⟩ + 1

variable (C) in
/-- A FOLDS signature: a simple inverse category together with a predicate singling out some
maximal objects, the relation symbols; the other objects are the kinds.
Original citation: Riehl, Verity, Elements of ∞-Category Theory, Definition 11.2.2.
See more: Makkai, First Order Logic with Dependent Sorts, with Applications to Category Theory, §1.
Catalogue: ht-def-folds-signature. -/
structure FoldsSignature where
  isSimpleInverse : IsSimpleInverse C
  IsRelation : C → Prop
  isMaximalObject {R : C} : IsRelation R → IsMaximalObject R

namespace FoldsSignature

variable (L : FoldsSignature C)

/-- An `ℐ`-structure: a functor `M : ℐ ⥤ Type` such that, for every relation symbol `R`, the
map sending `x : M R` to the family `(M p x)`, indexed by the nonidentity arrows `p : R → K_p`,
is injective.
Original citation: Riehl, Verity, Elements of ∞-Category Theory, Definition 11.2.5.
See more: Makkai, First Order Logic with Dependent Sorts, with Applications to Category Theory
(preprint, 1995), §1, p. 16.
Catalogue: ht-def-structure-model-of-a-folds-signature. -/
def IsStructure (M : C ⥤ Type w) : Prop :=
  ∀ ⦃R : C⦄, L.IsRelation R →
    Function.Injective fun (x : M.obj R) (p : NonidArrow R) ↦ M.map p.1.2 x

/-- The matching object `∂_K Γ`: families `⟨x_p⟩` indexed by the nonidentity arrows
`p : K → K_p`, compatible along every `g` with `p ≫ g = q`.
Original citation: Riehl, Verity, Elements of ∞-Category Theory, Definition 11.2.9.
See more: Makkai, First Order Logic with Dependent Sorts, with Applications to Category Theory
(preprint, 1995), §1, p. 16, formula (1), and pp. 20, 25; Rădulescu-Banu, Cofibrations in homotopy
theory, arXiv:math/0610009, Definition 9.1.3.
Catalogue: ht-def-dependent-sort-makkai. -/
def matching (Γ : C ⥤ Type w) (K : C) : Set ((p : NonidArrow K) → Γ.obj p.1.1) :=
  {y | ∀ (p q : NonidArrow K) (g : p.1.1 ⟶ q.1.1), p.1.2 ≫ g = q.1.2 → Γ.map g (y p) = y q}

/-- The sort `K⟨x_p⟩`: its variables are the elements of the fibre of the matching map
`Γ K → ∂_K Γ` over the compatible family `⟨x_p⟩`.
Original citation: Riehl, Verity, Elements of ∞-Category Theory, Definition 11.2.9.
See more: Makkai, First Order Logic with Dependent Sorts, with Applications to Category Theory
(preprint, 1995), §1, p. 16, formula (1), and pp. 20, 25; Rădulescu-Banu, Cofibrations in homotopy
theory, arXiv:math/0610009, Definition 9.1.3.
Catalogue: ht-def-dependent-sort-makkai. -/
def sort (Γ : C ⥤ Type w) (K : C) (y : matching Γ K) : Set (Γ.obj K) :=
  {x | ∀ p, Γ.map p.1.2 x = y.1 p}

/-- A variable of the context `Γ`: an element of some `Γ K`, tagged by `K`.
Original citation: Riehl, Verity, Elements of ∞-Category Theory, Definition 11.2.15.
See more: Makkai, First Order Logic with Dependent Sorts, with Applications to Category Theory
(preprint, 1995), §1, pp. 20, 25.
Catalogue: ht-def-formula-free-variable-sentence-folds. -/
abbrev Var (Γ : C ⥤ Type w) : Type (max u w) := Σ K : C, Γ.obj K

/-- `dep(x)`: the variables `x_p = Γ p x` on which a variable `x` depends.
Original citation: Riehl, Verity, Elements of ∞-Category Theory, Definition 11.2.15.
See more: Makkai, First Order Logic with Dependent Sorts, with Applications to Category Theory
(preprint, 1995), §1, pp. 20, 25.
Catalogue: ht-def-formula-free-variable-sentence-folds. -/
def dep {Γ : C ⥤ Type w} (x : Var Γ) : Set (Var Γ) :=
  Set.range fun p : NonidArrow x.1 ↦ (⟨p.1.1, Γ.map p.1.2 x.2⟩ : Var Γ)

/-- An atomic formula `Ṙ⟨x_p⟩`: a relation symbol `Ṙ` and a compatible family `⟨x_p⟩ ∈ ∂_Ṙ Γ`.
Original citation: Riehl, Verity, Elements of ∞-Category Theory, Definition 11.2.12.
See more: Makkai, First Order Logic with Dependent Sorts, with Applications to Category Theory
(preprint, 1995), §1, pp. 24–25; Kowalski, Exponential sums over definable subsets of finite fields,
arXiv:math/0504316.
Catalogue: ht-def-atomic-formula-folds. -/
structure AtomicFormula (Γ : C ⥤ Type w) where
  rel : C
  isRelation : L.IsRelation rel
  args : matching Γ rel

/-- Formulae over the context `Γ`: atomic formulae, `⊤`, `⊥`, `∧`, `∨`, `→`, `∀x`, `∃x`.
Original citation: Riehl, Verity, Elements of ∞-Category Theory, Definition 11.2.15.
See more: Makkai, First Order Logic with Dependent Sorts, with Applications to Category Theory
(preprint, 1995), §1, pp. 20, 25.
Catalogue: ht-def-formula-free-variable-sentence-folds. -/
inductive Formula (Γ : C ⥤ Type w)
  | atom (a : L.AtomicFormula Γ)
  | top
  | bot
  | and (φ ψ : Formula Γ)
  | or (φ ψ : Formula Γ)
  | imp (φ ψ : Formula Γ)
  | all (x : Var Γ) (φ : Formula Γ)
  | ex (x : Var Γ) (φ : Formula Γ)

namespace Formula

variable {L} {Γ : C ⥤ Type w}

/-- The free variables `var(φ)`; `var(∀xφ) = var(∃xφ) = (var(φ) − {x}) ∪ dep(x)`.
Original citation: Riehl, Verity, Elements of ∞-Category Theory, Definition 11.2.15.
See more: Makkai, First Order Logic with Dependent Sorts, with Applications to Category Theory
(preprint, 1995), §1, pp. 20, 25.
Catalogue: ht-def-formula-free-variable-sentence-folds. -/
def vars : L.Formula Γ → Set (Var Γ)
  | atom a => Set.range fun p ↦ ⟨p.1.1, a.args.1 p⟩
  | top | bot => ∅
  | and φ ψ | or φ ψ | imp φ ψ => φ.vars ∪ ψ.vars
  | all x φ | ex x φ => (φ.vars \ {x}) ∪ dep x

/-- Well-formedness: `∀xφ` and `∃xφ` are formed only when `x` is a variable of a kind (a sort
`K⟨x_p⟩` exists only for a kind `K`, Definition 11.2.9; `Var Γ` also tags elements of `Γ Ṙ` for
relation symbols `Ṙ`, and these are never bound) and no variable of `φ` depends on `x`.
Original citation: Riehl, Verity, Elements of ∞-Category Theory, Definition 11.2.9.
See more: Makkai, First Order Logic with Dependent Sorts, with Applications to Category Theory
(preprint, 1995), §1, p. 16, formula (1), and pp. 20, 25; Rădulescu-Banu, Cofibrations in homotopy
theory, arXiv:math/0610009, Definition 9.1.3.
Original citation: Riehl, Verity, Elements of ∞-Category Theory, Definition 11.2.15.
See more: Makkai, First Order Logic with Dependent Sorts, with Applications to Category Theory
(preprint, 1995), §1, pp. 20, 25.
Catalogue: ht-def-formula-free-variable-sentence-folds. -/
def WellFormed : L.Formula Γ → Prop
  | atom _ | top | bot => True
  | and φ ψ | or φ ψ | imp φ ψ => φ.WellFormed ∧ ψ.WellFormed
  | all x φ | ex x φ => ¬ L.IsRelation x.1 ∧ φ.WellFormed ∧ ∀ z ∈ φ.vars, x ∉ dep z

/-- A sentence: a well-formed formula with no free variables.
Original citation: Riehl, Verity, Elements of ∞-Category Theory, Definition 11.2.15.
See more: Makkai, First Order Logic with Dependent Sorts, with Applications to Category Theory
(preprint, 1995), §1, pp. 20, 25.
Catalogue: ht-def-formula-free-variable-sentence-folds. -/
def IsSentence (φ : L.Formula Γ) : Prop := φ.WellFormed ∧ φ.vars = ∅

open Classical in
/-- `M ⊧ φ[α]` under an interpretation `α : var(φ) → M` of the free variables of `φ`: `Ṙ⟨x_p⟩` holds
when `⟨α x_p⟩` lies in `M Ṙ`; connectives are read classically; `∀x`/`∃x` range over the fibre of
`M K → ∂_K M` over `⟨α x_p⟩`. The variables that a quantifier binds have no value beforehand, so a
sentence has a truth value in every `M`, also where `M K` is empty. `α` is any family of elements;
the usual interpretations are those that respect dependencies (`α` sends `x : K⟨x_p⟩` into the
fibre over `⟨α x_p⟩`), and the value at any other family is a default.
Original citation: Riehl, Verity, Elements of ∞-Category Theory, Definition 11.2.16.
See more: Makkai, First Order Logic with Dependent Sorts, with Applications to Category Theory, §1,
pp. 26–27 (semantics).
Original citation: Riehl, Verity, Elements of ∞-Category Theory, Definition 11.2.17.
See more: Makkai, First Order Logic with Dependent Sorts, with Applications to Category Theory, §1,
pp. 26–27 (semantics); Poonen, Hilbert's tenth problem over rings of number-theoretic interest.
Original citation: Riehl, Verity, Elements of ∞-Category Theory, Definition 11.2.18.
See more: Makkai, First Order Logic with Dependent Sorts, with Applications to Category Theory, §1,
pp. 26–27 (semantics).
Catalogue: ht-def-satisfaction-relation-folds. -/
def Satisfies (M : C ⥤ Type w') : (φ : L.Formula Γ) → ((z : φ.vars) → M.obj z.1.1) → Prop
  | atom a, α => ∃ m : M.obj a.rel, ∀ p, M.map p.1.2 m = α ⟨⟨p.1.1, a.args.1 p⟩, p, rfl⟩
  | top, _ => True
  | bot, _ => False
  | and φ ψ, α => φ.Satisfies M (fun z ↦ α ⟨z, .inl z.2⟩) ∧ ψ.Satisfies M (fun z ↦ α ⟨z, .inr z.2⟩)
  | or φ ψ, α => φ.Satisfies M (fun z ↦ α ⟨z, .inl z.2⟩) ∨ ψ.Satisfies M (fun z ↦ α ⟨z, .inr z.2⟩)
  | imp φ ψ, α => φ.Satisfies M (fun z ↦ α ⟨z, .inl z.2⟩) → ψ.Satisfies M (fun z ↦ α ⟨z, .inr z.2⟩)
  | all x φ, α => ∀ a : M.obj x.1,
      (∀ p : NonidArrow x.1, M.map p.1.2 a = α ⟨⟨p.1.1, Γ.map p.1.2 x.2⟩, .inr ⟨p, rfl⟩⟩) →
        φ.Satisfies M fun z ↦ if h : z.1 = x then h ▸ a else α ⟨z, .inl ⟨z.2, h⟩⟩
  | ex x φ, α => ∃ a : M.obj x.1,
      (∀ p : NonidArrow x.1, M.map p.1.2 a = α ⟨⟨p.1.1, Γ.map p.1.2 x.2⟩, .inr ⟨p, rfl⟩⟩) ∧
        φ.Satisfies M fun z ↦ if h : z.1 = x then h ▸ a else α ⟨z, .inl ⟨z.2, h⟩⟩

end Formula

/-- A fibrewise surjection `σ : P ⟶ M`: every relative matching map
`P K → ∂_K P ×_{∂_K M} M K` is surjective.
Original citation: Riehl, Verity, Elements of ∞-Category Theory, Definition 11.2.25.
See more: Makkai, First Order Logic with Dependent Sorts, with Applications to Category Theory
(preprint, 1995), §5, pp. 59–63.
Catalogue: ht-def-equivalence-in-context-makkai. -/
def IsFiberwiseSurjective {P M : C ⥤ Type w} (σ : P ⟶ M) : Prop :=
  ∀ (K : C) (x : M.obj K) (y : matching P K),
    (∀ p, σ.app p.1.1 (y.1 p) = M.map p.1.2 x) → ∃ z ∈ sort P K y, σ.app K z = x

/-- `M ≃^Γ_ℐ N`: a span of fibrewise surjections `M ← P → N` of `ℐ`-structures under `Γ`.
Original citation: Riehl, Verity, Elements of ∞-Category Theory, Definition 11.2.25.
See more: Makkai, First Order Logic with Dependent Sorts, with Applications to Category Theory
(preprint, 1995), §5, pp. 59–63.
Catalogue: ht-def-equivalence-in-context-makkai. -/
def EquivalentInContext {Γ M N : C ⥤ Type w} (α : Γ ⟶ M) (β : Γ ⟶ N) : Prop :=
  ∃ (P : C ⥤ Type w) (_ : L.IsStructure P) (γ : Γ ⟶ P) (σ : P ⟶ M) (ρ : P ⟶ N),
    IsFiberwiseSurjective σ ∧ IsFiberwiseSurjective ρ ∧ γ ≫ σ = α ∧ γ ≫ ρ = β

end FoldsSignature

/-- The objects of `ℐ_Cat`: kinds `O`, `A`; relation symbols `I` (İ), `T` (Ṫ), `E` (Ė).
Original citation: Riehl, Verity, Elements of ∞-Category Theory, Example 11.2.3.
See more: Ahrens, North, Shulman, Tsementzis, The Univalence Principle, arXiv:2102.06275, §3.1, Figure
1.
Catalogue: ht-con-folds-signature-for-the-theory-of-categories. -/
inductive CatSig | O | A | I | T | E
  deriving DecidableEq

namespace CatSig

/-- The arrows of `ℐ_Cat`: `s, t : A → O`, `i : İ → A`, `ℓ, c, r : Ṫ → A`, `ℓ, r : Ė → A`, and
the composites into `O` they determine under `s·i = t·i`, `s·c = s·ℓ`, `t·c = t·r`, `t·ℓ = s·r`,
`s·ℓ = s·r`, `t·ℓ = t·r` (`io`; `t0, t1, t2` the vertices of Ṫ; `e0, e1`).
Original citation: Riehl, Verity, Elements of ∞-Category Theory, Example 11.2.3.
See more: Ahrens, North, Shulman, Tsementzis, The Univalence Principle, arXiv:2102.06275, §3.1, Figure
1.
Catalogue: ht-con-folds-signature-for-the-theory-of-categories. -/
inductive Hom : CatSig → CatSig → Type
  | id (X : CatSig) : Hom X X
  | s : Hom A O | t : Hom A O | i : Hom I A | io : Hom I O
  | tl : Hom T A | tc : Hom T A | tr : Hom T A | t0 : Hom T O | t1 : Hom T O | t2 : Hom T O
  | el : Hom E A | er : Hom E A | e0 : Hom E O | e1 : Hom E O

/-- Composition in `ℐ_Cat` (diagrammatic order).
Original citation: Riehl, Verity, Elements of ∞-Category Theory, Example 11.2.3.
See more: Ahrens, North, Shulman, Tsementzis, The Univalence Principle, arXiv:2102.06275, §3.1, Figure
1.
Catalogue: ht-con-folds-signature-for-the-theory-of-categories. -/
def Hom.comp : {X Y Z : CatSig} → Hom X Y → Hom Y Z → Hom X Z
  | _, _, _, .id _, g => g
  | _, _, _, f, .id _ => f
  | _, _, _, .i, .s => .io | _, _, _, .i, .t => .io
  | _, _, _, .tl, .s => .t0 | _, _, _, .tl, .t => .t1 | _, _, _, .tc, .s => .t0
  | _, _, _, .tc, .t => .t2 | _, _, _, .tr, .s => .t1 | _, _, _, .tr, .t => .t2
  | _, _, _, .el, .s => .e0 | _, _, _, .el, .t => .e1 | _, _, _, .er, .s => .e0
  | _, _, _, .er, .t => .e1

/-- `ℐ_Cat` as a category.
Original citation: Riehl, Verity, Elements of ∞-Category Theory, Example 11.2.3.
See more: Ahrens, North, Shulman, Tsementzis, The Univalence Principle, arXiv:2102.06275, §3.1, Figure
1.
Catalogue: ht-con-folds-signature-for-the-theory-of-categories. -/
instance : SmallCategory CatSig where
  Hom := Hom
  id := Hom.id
  comp := Hom.comp
  id_comp _ := rfl
  comp_id f := by cases f <;> rfl
  assoc f g h := by cases f <;> cases g <;> cases h <;> rfl

/-- The relation symbols of `ℐ_Cat`: İ, Ṫ, Ė.
Original citation: Riehl, Verity, Elements of ∞-Category Theory, Example 11.2.3.
See more: Ahrens, North, Shulman, Tsementzis, The Univalence Principle, arXiv:2102.06275, §3.1, Figure
1.
Catalogue: ht-con-folds-signature-for-the-theory-of-categories. -/
def IsRel : CatSig → Prop
  | I | T | E => True
  | _ => False

/-- The FOLDS signature `ℐ_Cat` for categories (degrees `O ↦ 0`, `A ↦ 1`, relations `↦ 2`).
Original citation: Riehl, Verity, Elements of ∞-Category Theory, Example 11.2.3.
See more: Ahrens, North, Shulman, Tsementzis, The Univalence Principle, arXiv:2102.06275, §3.1, Figure
1.
Catalogue: ht-con-folds-signature-for-the-theory-of-categories. -/
def foldsSignature : FoldsSignature CatSig where
  isSimpleInverse :=
    { nonempty_inverseStructure := ⟨{
        deg := fun | O => 0 | A => 1 | _ => 2
        lt₁ := fun f _ hf ↦ by cases f <;> first | exact (hf ⟨_⟩).elim | decide
        lt₂ := fun _ hf hf' ↦ (hf' hf).elim
        nonempty_unique := fun {_ Y} f ↦ ⟨{
          default := { Z := Y, i := f, p := 𝟙 Y, hi := trivial, hp := ⟨Y⟩ }
          uniq := by
            rintro ⟨Z, j, q, fac, -, ⟨_⟩⟩
            simp only [Category.comp_id] at fac
            subst fac
            rfl }⟩ }⟩
      finite_nonidArrow := fun X ↦
        have : Finite CatSig := Finite.of_injective
          (fun K : CatSig ↦ Fin.ofNat 5 K.ctorIdx) fun K K' h ↦ by
            cases K <;> cases K' <;> first | rfl | exact absurd h (by decide)
        have (Y Z : CatSig) : Finite (Y ⟶ Z) := Finite.of_injective
          (fun f : Hom Y Z ↦ Fin.ofNat 15 f.ctorIdx) fun f g h ↦ by
            cases f <;> cases g <;> first | rfl | exact absurd h (by decide)
        inferInstance }
  IsRelation := IsRel
  isMaximalObject {R} hR := by intro Y f; cases R <;> cases hR <;> cases f <;> constructor

/-- The dimension `n` of `D_Cat(K) = [n]`: `O, İ ↦ [0]`, `A, Ė ↦ [1]`, `Ṫ ↦ [2]`.
Original citation: Riehl, Verity, Elements of ∞-Category Theory, Example 11.2.6.
See more: Ahrens–North–Shulman–Tsementzis, The Univalence Principle, arXiv:2102.06275, §3.1.
Catalogue: ht-con-the-cat-structure-of-a-1-category. -/
def dim : CatSig → ℕ | O => 0 | A => 1 | I => 0 | T => 2 | E => 1

/-- The map `D_Cat(f) : [dim Y] → [dim X]` of the diagram `D_Cat : ℐ_Catᵒᵖ → Cat`.
Original citation: Riehl, Verity, Elements of ∞-Category Theory, Example 11.2.6.
See more: Ahrens–North–Shulman–Tsementzis, The Univalence Principle, arXiv:2102.06275, §3.1.
Catalogue: ht-con-the-cat-structure-of-a-1-category. -/
def Hom.face : {X Y : CatSig} → Hom X Y → Fin (dim Y + 1) → Fin (dim X + 1)
  | _, _, .id _ => _root_.id
  | _, _, .s => fun _ ↦ 0 | _, _, .t => fun _ ↦ 1 | _, _, .i => fun _ ↦ 0
  | _, _, .io => fun _ ↦ 0 | _, _, .tl => ![0, 1] | _, _, .tc => ![0, 2]
  | _, _, .tr => ![1, 2] | _, _, .t0 => fun _ ↦ 0 | _, _, .t1 => fun _ ↦ 1
  | _, _, .t2 => fun _ ↦ 2 | _, _, .el => _root_.id | _, _, .er => _root_.id
  | _, _, .e0 => fun _ ↦ 0 | _, _, .e1 => fun _ ↦ 1

/-- The `ℐ_Cat`-structure `M_𝒞 = Cat(D_Cat(−), 𝒞)` of a category `𝒞`: objects, arrows,
identities (İ), commutative triangles (Ṫ) and equal parallel pairs (Ė) of `𝒞`.
Original citation: Riehl, Verity, Elements of ∞-Category Theory, Example 11.2.6.
See more: Ahrens–North–Shulman–Tsementzis, The Univalence Principle, arXiv:2102.06275, §3.1.
Catalogue: ht-con-the-cat-structure-of-a-1-category. -/
def catStructure (𝒞 : Type u) [Category.{v} 𝒞] : CatSig ⥤ Type (max u v) where
  obj K := ComposableArrows 𝒞 (dim K)
  map {X Y} f := TypeCat.ofHom fun F ↦ (Monotone.functor (f := Hom.face f) (by
    cases f <;> first | exact monotone_id | exact monotone_const | (unfold Monotone; decide))) ⋙ F
  map_id _ := rfl
  map_comp f g := by cases f <;> cases g <;> rfl

/-- The action `M_F : M_𝒞 ⟶ M_𝒟` of a functor `F : 𝒞 ⥤ 𝒟` on `ℐ_Cat`-structures: a diagram
`G : D_Cat K ⥤ 𝒞` goes to `G ⋙ F`.
Original citation: Riehl, Verity, Elements of ∞-Category Theory, Example 11.2.6.
See more: Ahrens–North–Shulman–Tsementzis, The Univalence Principle, arXiv:2102.06275, §3.1.
Catalogue: ht-con-the-cat-structure-of-a-1-category. -/
def catStructureMap {𝒞 𝒟 : Type u} [Category.{v} 𝒞] [Category.{v} 𝒟] (F : 𝒞 ⥤ 𝒟) :
    catStructure 𝒞 ⟶ catStructure 𝒟 where
  app _ := TypeCat.ofHom fun G ↦ G ⋙ F

/-- The functor `M_(−) : Cat → Set^{ℐ_Cat}`, `𝒞 ↦ M_𝒞`, `F ↦ M_F`.
Original citation: Riehl, Verity, Elements of ∞-Category Theory, Example 11.2.6.
See more: Ahrens–North–Shulman–Tsementzis, The Univalence Principle, arXiv:2102.06275, §3.1.
Catalogue: ht-con-the-cat-structure-of-a-1-category. -/
def catStructureFunctor : Cat.{v, u} ⥤ (CatSig ⥤ Type (max u v)) where
  obj 𝒞 := catStructure 𝒞
  map F := catStructureMap F.toFunctor
  map_id _ := rfl
  map_comp _ _ := rfl

end CatSig

/-- The objects of `ℐ_2Cat`: kinds `C0`, `C1`, `C2` (0-, 1-, 2-cells), `I1` (identity 1-cells),
`T` (composition of 1-cells); relation symbols `E` (Ė), `I2` (İ₂), `V` (V̇), `H` (Ḣ).
Original citation: Riehl, Verity, Elements of ∞-Category Theory, Example 11.2.4.
See more: Makkai, First Order Logic with Dependent Sorts, with Applications to Category Theory
(preprint, 1995), §7, pp. 110–113; §1, p. 26; Ahrens–North–Shulman–Tsementzis, The Univalence
Principle, arXiv:2102.06275.
Catalogue: ht-con-folds-signature-for-the-theory-of-2-categories. -/
inductive TwoCatSig | C0 | C1 | C2 | I1 | T | E | I2 | V | H
  deriving DecidableEq

namespace TwoCatSig

/-- The arrows of `ℐ_2Cat`. Generators: `s1, t1 : C1 → C0`; `s2, t2 : C2 → C1`; `i1 : I1 → C1`;
`tl, tc, tr : T → C1`; `el, er : Ė → C2`; `i2 : İ₂ → C2`; `vl, vc, vr : V̇ → C2`;
`hl, hc, hr : Ḣ → C2` and `hs, ht : Ḣ → T`. The others are the composites they determine under the
relations `s·i = t·i`, `s·c = s·ℓ`, `t·c = t·r`, `t·ℓ = s·r` (on `I1`, `T`), the globularity
relations `s·s = s·t`, `t·s = t·t`, the same relations on `İ₂`, `V̇` and `s·ℓ = s·r`, `t·ℓ = t·r`
on `Ė`, and `s·ℓ = ℓ·s`, `s·r = r·s`, `s·c = c·s`, `t·ℓ = ℓ·t`, `t·r = r·t`, `t·c = c·t` on `Ḣ`:
`s20, t20` (the 0-cell boundary of a 2-cell), `i10`, `tv0, tv1, tv2` (the vertices of `T`),
`es, et, e0, e1`, `i2c, i2s, i2t`, `v0, v1, v2, vs, vt`, and `hsl, hsc, hsr, htl, htc, htr`
(the 1-cell boundaries of `ℓ, c, r`), `h0, h1, h2` (the three 0-cells of `Ḣ`).
Original citation: Riehl, Verity, Elements of ∞-Category Theory, Example 11.2.4.
See more: Makkai, First Order Logic with Dependent Sorts, with Applications to Category Theory
(preprint, 1995), §7, pp. 110–113; §1, p. 26; Ahrens–North–Shulman–Tsementzis, The Univalence
Principle, arXiv:2102.06275.
Catalogue: ht-con-folds-signature-for-the-theory-of-2-categories. -/
inductive Hom : TwoCatSig → TwoCatSig → Type
  | id (X : TwoCatSig) : Hom X X
  | s1 : Hom C1 C0 | t1 : Hom C1 C0
  | s2 : Hom C2 C1 | t2 : Hom C2 C1 | s20 : Hom C2 C0 | t20 : Hom C2 C0
  | i1 : Hom I1 C1 | i10 : Hom I1 C0
  | tl : Hom T C1 | tc : Hom T C1 | tr : Hom T C1 | tv0 : Hom T C0 | tv1 : Hom T C0
  | tv2 : Hom T C0
  | el : Hom E C2 | er : Hom E C2 | es : Hom E C1 | et : Hom E C1 | e0 : Hom E C0
  | e1 : Hom E C0
  | i2 : Hom I2 C2 | i2c : Hom I2 C1 | i2s : Hom I2 C0 | i2t : Hom I2 C0
  | vl : Hom V C2 | vc : Hom V C2 | vr : Hom V C2 | v0 : Hom V C1 | v1 : Hom V C1
  | v2 : Hom V C1 | vs : Hom V C0 | vt : Hom V C0
  | hl : Hom H C2 | hc : Hom H C2 | hr : Hom H C2 | hs : Hom H T | ht : Hom H T
  | hsl : Hom H C1 | hsc : Hom H C1 | hsr : Hom H C1 | htl : Hom H C1 | htc : Hom H C1
  | htr : Hom H C1 | h0 : Hom H C0 | h1 : Hom H C0 | h2 : Hom H C0

/-- Composition in `ℐ_2Cat` (diagrammatic order).
Original citation: Riehl, Verity, Elements of ∞-Category Theory, Example 11.2.4.
See more: Makkai, First Order Logic with Dependent Sorts, with Applications to Category Theory
(preprint, 1995), §7, pp. 110–113; §1, p. 26; Ahrens–North–Shulman–Tsementzis, The Univalence
Principle, arXiv:2102.06275.
Catalogue: ht-con-folds-signature-for-the-theory-of-2-categories. -/
def Hom.comp : {X Y Z : TwoCatSig} → Hom X Y → Hom Y Z → Hom X Z
  | _, _, _, .id _, g => g
  | _, _, _, f, .id _ => f
  | _, _, _, .s2, .s1 => .s20 | _, _, _, .s2, .t1 => .t20
  | _, _, _, .t2, .s1 => .s20 | _, _, _, .t2, .t1 => .t20
  | _, _, _, .i1, .s1 => .i10 | _, _, _, .i1, .t1 => .i10
  | _, _, _, .tl, .s1 => .tv0 | _, _, _, .tl, .t1 => .tv1
  | _, _, _, .tc, .s1 => .tv0 | _, _, _, .tc, .t1 => .tv2
  | _, _, _, .tr, .s1 => .tv1 | _, _, _, .tr, .t1 => .tv2
  | _, _, _, .el, .s2 => .es | _, _, _, .el, .t2 => .et
  | _, _, _, .er, .s2 => .es | _, _, _, .er, .t2 => .et
  | _, _, _, .el, .s20 => .e0 | _, _, _, .el, .t20 => .e1
  | _, _, _, .er, .s20 => .e0 | _, _, _, .er, .t20 => .e1
  | _, _, _, .es, .s1 => .e0 | _, _, _, .es, .t1 => .e1
  | _, _, _, .et, .s1 => .e0 | _, _, _, .et, .t1 => .e1
  | _, _, _, .i2, .s2 => .i2c | _, _, _, .i2, .t2 => .i2c
  | _, _, _, .i2, .s20 => .i2s | _, _, _, .i2, .t20 => .i2t
  | _, _, _, .i2c, .s1 => .i2s | _, _, _, .i2c, .t1 => .i2t
  | _, _, _, .vl, .s2 => .v0 | _, _, _, .vl, .t2 => .v1
  | _, _, _, .vc, .s2 => .v0 | _, _, _, .vc, .t2 => .v2
  | _, _, _, .vr, .s2 => .v1 | _, _, _, .vr, .t2 => .v2
  | _, _, _, .vl, .s20 => .vs | _, _, _, .vl, .t20 => .vt
  | _, _, _, .vc, .s20 => .vs | _, _, _, .vc, .t20 => .vt
  | _, _, _, .vr, .s20 => .vs | _, _, _, .vr, .t20 => .vt
  | _, _, _, .v0, .s1 => .vs | _, _, _, .v0, .t1 => .vt
  | _, _, _, .v1, .s1 => .vs | _, _, _, .v1, .t1 => .vt
  | _, _, _, .v2, .s1 => .vs | _, _, _, .v2, .t1 => .vt
  | _, _, _, .hl, .s2 => .hsl | _, _, _, .hc, .s2 => .hsc | _, _, _, .hr, .s2 => .hsr
  | _, _, _, .hl, .t2 => .htl | _, _, _, .hc, .t2 => .htc | _, _, _, .hr, .t2 => .htr
  | _, _, _, .hs, .tl => .hsl | _, _, _, .hs, .tc => .hsc | _, _, _, .hs, .tr => .hsr
  | _, _, _, .ht, .tl => .htl | _, _, _, .ht, .tc => .htc | _, _, _, .ht, .tr => .htr
  | _, _, _, .hl, .s20 => .h0 | _, _, _, .hl, .t20 => .h1
  | _, _, _, .hc, .s20 => .h0 | _, _, _, .hc, .t20 => .h2
  | _, _, _, .hr, .s20 => .h1 | _, _, _, .hr, .t20 => .h2
  | _, _, _, .hs, .tv0 => .h0 | _, _, _, .hs, .tv1 => .h1 | _, _, _, .hs, .tv2 => .h2
  | _, _, _, .ht, .tv0 => .h0 | _, _, _, .ht, .tv1 => .h1 | _, _, _, .ht, .tv2 => .h2
  | _, _, _, .hsl, .s1 => .h0 | _, _, _, .hsl, .t1 => .h1
  | _, _, _, .hsc, .s1 => .h0 | _, _, _, .hsc, .t1 => .h2
  | _, _, _, .hsr, .s1 => .h1 | _, _, _, .hsr, .t1 => .h2
  | _, _, _, .htl, .s1 => .h0 | _, _, _, .htl, .t1 => .h1
  | _, _, _, .htc, .s1 => .h0 | _, _, _, .htc, .t1 => .h2
  | _, _, _, .htr, .s1 => .h1 | _, _, _, .htr, .t1 => .h2

/-- `ℐ_2Cat` as a category.
Original citation: Riehl, Verity, Elements of ∞-Category Theory, Example 11.2.4.
See more: Makkai, First Order Logic with Dependent Sorts, with Applications to Category Theory
(preprint, 1995), §7, pp. 110–113; §1, p. 26; Ahrens–North–Shulman–Tsementzis, The Univalence
Principle, arXiv:2102.06275.
Catalogue: ht-con-folds-signature-for-the-theory-of-2-categories. -/
instance : SmallCategory TwoCatSig where
  Hom := Hom
  id := Hom.id
  comp := Hom.comp
  id_comp _ := rfl
  comp_id f := by cases f <;> rfl
  assoc f g h := by cases f <;> cases g <;> cases h <;> rfl

/-- The relation symbols of `ℐ_2Cat`: Ė, İ₂, V̇, Ḣ.
Original citation: Riehl, Verity, Elements of ∞-Category Theory, Example 11.2.4.
See more: Makkai, First Order Logic with Dependent Sorts, with Applications to Category Theory
(preprint, 1995), §7, pp. 110–113; §1, p. 26; Ahrens–North–Shulman–Tsementzis, The Univalence
Principle, arXiv:2102.06275.
Catalogue: ht-con-folds-signature-for-the-theory-of-2-categories. -/
def IsRel : TwoCatSig → Prop
  | E | I2 | V | H => True
  | _ => False

/-- The FOLDS signature `ℐ_2Cat` for 2-categories (degrees `C0 ↦ 0`, `C1 ↦ 1`,
`C2, I1, T ↦ 2`, relations `↦ 3`).
Original citation: Riehl, Verity, Elements of ∞-Category Theory, Example 11.2.4.
See more: Makkai, First Order Logic with Dependent Sorts, with Applications to Category Theory
(preprint, 1995), §7, pp. 110–113; §1, p. 26; Ahrens–North–Shulman–Tsementzis, The Univalence
Principle, arXiv:2102.06275.
Catalogue: ht-con-folds-signature-for-the-theory-of-2-categories. -/
def foldsSignature : FoldsSignature TwoCatSig where
  isSimpleInverse :=
    { nonempty_inverseStructure := ⟨{
        deg := fun | C0 => 0 | C1 => 1 | C2 | I1 | T => 2 | _ => 3
        lt₁ := fun f _ hf ↦ by cases f <;> first | exact (hf ⟨_⟩).elim | decide
        lt₂ := fun _ hf hf' ↦ (hf' hf).elim
        nonempty_unique := fun {_ Y} f ↦ ⟨{
          default := { Z := Y, i := f, p := 𝟙 Y, hi := trivial, hp := ⟨Y⟩ }
          uniq := by
            rintro ⟨Z, j, q, fac, -, ⟨_⟩⟩
            simp only [Category.comp_id] at fac
            subst fac
            rfl }⟩ }⟩
      finite_nonidArrow := fun X ↦
        have : Finite TwoCatSig := Finite.of_injective
          (fun K : TwoCatSig ↦ Fin.ofNat 9 K.ctorIdx) fun K K' h ↦ by
            cases K <;> cases K' <;> first | rfl | exact absurd h (by decide)
        have (Y Z : TwoCatSig) : Finite (Y ⟶ Z) := Finite.of_injective
          (fun f : Hom Y Z ↦ Fin.ofNat 55 f.ctorIdx) fun f g h ↦ by
            cases f <;> cases g <;> first | rfl | exact absurd h (by decide)
        inferInstance }
  IsRelation := IsRel
  isMaximalObject {R} hR := by intro Y f; cases R <;> cases hR <;> cases f <;> constructor

end TwoCatSig

/-- The objects of the FOLDS signatures `ℐ_vDblCat` (`ve = false`) and `ℐ_VE` (`ve = true`):
kinds `O` (objects), `A` (vertical arrows), `M` (horizontal modules), `C n` (`n`-ary cells),
`IA` (identity vertical arrows), `T` (composition of vertical arrows); relation symbols `E n`
(Ėₙ), `IC` (İC, identity cells), `Tr ns` (Ṫ_{n₁,…,n_k} for `ns = [n₁, …, n_k]`), and, in `ℐ_VE`
only, `U` (U̇, unit modules) and `R` (Ṙ, restriction modules).
Original citation: Riehl, Verity, Elements of ∞-Category Theory, Definition 11.3.1.
See more: Arkor–McDermott, The formal theory of relative monads, arXiv:2302.14014, 2.1; Riehl–Verity,
Infinity category theory from scratch, Definition 4.3.3.
Original citation: Riehl, Verity, Elements of ∞-Category Theory, Definition 11.3.2.
See more: Riehl–Verity, Kan extensions and the calculus of modules for ∞-categories, arXiv:1507.01460;
Arkor–McDermott, The formal theory of relative monads, arXiv:2302.14014, 2.1; Riehl–Verity, Infinity
category theory from scratch, Definition 4.3.3.
Catalogue: ht-def-folds-signature-for-virtual-double-categories. -/
inductive VirtualSig (ve : Bool)
  | O | A | M
  | C (n : ℕ)
  | IA | T
  | E (n : ℕ)
  | IC
  | Tr (ns : List ℕ)
  | U (h : ve = true)
  | R (h : ve = true)

namespace VirtualSig

variable {ve : Bool}

/-- The generating arrows of `ℐ_vDblCat` and `ℐ_VE`: `s, t : A → O` (`sA, tA`), `s, t : M → O`
(`sM, tM`); `ℓ, r : C n → A`, the target `t : C n → M` and the sources `s_{k+1} : C n → M`
(`cs n k`, `k < n`); `i : IA → A`; `ℓ, c, r : T → A`; `ℓ, r : Ėₙ → C n`; `i : İC → C 1`,
`ℓ, r : İC → IA`; for Ṫ_{n₁,…,n_k}: `s_{j+1} : Ṫ → C n_{j+1}` (`trs ns j`), the composite
`c : Ṫ → C n` (`n = Σ nᵢ`), the target `t : Ṫ → C k`, and `ℓ, r : Ṫ → T`; `ι : U̇ → C 0`
(`ui`), `o : U̇ → IA` (`uo`) and `ρ : Ṙ → C 1` (`rp`).
Original citation: Riehl, Verity, Elements of ∞-Category Theory, Definition 11.3.1.
See more: Arkor–McDermott, The formal theory of relative monads, arXiv:2302.14014, 2.1; Riehl–Verity,
Infinity category theory from scratch, Definition 4.3.3.
Original citation: Riehl, Verity, Elements of ∞-Category Theory, Definition 11.3.2.
See more: Riehl–Verity, Kan extensions and the calculus of modules for ∞-categories, arXiv:1507.01460;
Arkor–McDermott, The formal theory of relative monads, arXiv:2302.14014, 2.1; Riehl–Verity, Infinity
category theory from scratch, Definition 4.3.3.
Catalogue: ht-def-folds-signature-for-virtual-double-categories. -/
inductive Gen : VirtualSig ve → VirtualSig ve → Type
  | sA : Gen A O
  | tA : Gen A O
  | sM : Gen M O
  | tM : Gen M O
  | cl (n : ℕ) : Gen (.C n) A
  | cr (n : ℕ) : Gen (.C n) A
  | ct (n : ℕ) : Gen (.C n) M
  | cs (n : ℕ) (k : Fin n) : Gen (.C n) M
  | ia : Gen IA A
  | tl : Gen T A
  | tc : Gen T A
  | tr : Gen T A
  | el (n : ℕ) : Gen (E n) (.C n)
  | er (n : ℕ) : Gen (E n) (.C n)
  | ici : Gen IC (.C 1)
  | icl : Gen IC IA
  | icr : Gen IC IA
  | trc (ns : List ℕ) : Gen (Tr ns) (.C ns.sum)
  | trt (ns : List ℕ) : Gen (Tr ns) (.C ns.length)
  | trl (ns : List ℕ) : Gen (Tr ns) T
  | trr (ns : List ℕ) : Gen (Tr ns) T
  | trs (ns : List ℕ) (j : Fin ns.length) : Gen (Tr ns) (.C ns[j])
  | ui (h : ve = true) : Gen (U h) (.C 0)
  | uo (h : ve = true) : Gen (U h) IA
  | rp (h : ve = true) : Gen (R h) (.C 1)

/-- The quiver of generating arrows.
Original citation: Riehl, Verity, Elements of ∞-Category Theory, Definition 11.3.1.
See more: Arkor–McDermott, The formal theory of relative monads, arXiv:2302.14014, 2.1; Riehl–Verity,
Infinity category theory from scratch, Definition 4.3.3.
Catalogue: ht-def-folds-signature-for-virtual-double-categories. -/
instance : Quiver (VirtualSig ve) := ⟨Gen⟩

/-- The path `e` then `e'` (also written `e'·e`).
Original citation: Riehl, Verity, Elements of ∞-Category Theory, Definition 11.3.1.
See more: Arkor–McDermott, The formal theory of relative monads, arXiv:2302.14014, 2.1; Riehl–Verity,
Infinity category theory from scratch, Definition 4.3.3.
Catalogue: ht-def-folds-signature-for-virtual-double-categories. -/
abbrev Gen.comp {X Y Z : VirtualSig ve} (e : Gen X Y) (e' : Gen Y Z) : Quiver.Path X Z :=
  (Quiver.Path.nil.cons e).cons e'

open Gen in
/-- The composition relations of `ℐ_vDblCat` and `ℐ_VE` (`e'·e` is the path `e` then `e'`).
On `C n`: `t·ℓ = s·t`, `t·r = t·t`, and `s·ℓ = s·r` if `n = 0` (footnote 7), else
`s·ℓ = s·s₁`, `s·r = t·sₙ`, `t·s_k = s·s_{k+1}`. On `IA`: `s·i = t·i`. On `T`: `s·c = s·ℓ`,
`t·c = t·r`, `t·ℓ = s·r`. On `Ėₙ`: `ℓ·ℓ = ℓ·r`, `r·ℓ = r·r`, `t·ℓ = t·r`, `s_k·ℓ = s_k·r`. On
`İC`: `s·i = t·i`, `ℓ·i = i·ℓ`, `r·i = i·r`. On Ṫ_{n₁,…,n_k}:
`s_i·s_j = s_{n₁+⋯+n_{j-1}+i}·c`, `t·s_j = s_j·t`, `t·t = t·c`, `ℓ·ℓ = ℓ·s₁`, `r·ℓ = ℓ·t`,
`c·ℓ = ℓ·c`, `ℓ·r = r·s_k`, `r·r = r·t`, `c·r = r·c`, `r·s_j = ℓ·s_{j+1}` (those naming `s₁`
or `s_k` only when `k ≥ 1`). On U̇: `ℓ·ι = i·o = r·ι`. In `s_i·s_j = s_{n₁+⋯+n_{j-1}+i}·c` the
index `n₁ + ⋯ + n_{j-1} + i` of a source module of the composite is `< n`.
Original citation: Riehl, Verity, Elements of ∞-Category Theory, Definition 11.3.1.
See more: Arkor–McDermott, The formal theory of relative monads, arXiv:2302.14014, 2.1; Riehl–Verity,
Infinity category theory from scratch, Definition 4.3.3.
Original citation: Riehl, Verity, Elements of ∞-Category Theory, Definition 11.3.2.
See more: Riehl–Verity, Kan extensions and the calculus of modules for ∞-categories, arXiv:1507.01460;
Arkor–McDermott, The formal theory of relative monads, arXiv:2302.14014, 2.1; Riehl–Verity, Infinity
category theory from scratch, Definition 4.3.3.
Catalogue: ht-def-folds-signature-for-virtual-double-categories. -/
inductive Rel : ∀ {X Y : VirtualSig ve}, Quiver.Path X Y → Quiver.Path X Y → Prop
  | c_tl (n : ℕ) : Rel ((cl n).comp tA) ((ct n).comp sM)
  | c_tr (n : ℕ) : Rel ((cr n).comp tA) ((ct n).comp tM)
  | c_sl_zero : Rel ((cl 0).comp sA) ((cr 0).comp sA)
  | c_sl (n : ℕ) : Rel ((cl (n + 1)).comp sA) ((cs (n + 1) 0).comp sM)
  | c_sr (n : ℕ) : Rel ((cr (n + 1)).comp sA) ((cs (n + 1) (Fin.last n)).comp tM)
  | c_ts (n : ℕ) (k : Fin n) :
      Rel ((cs (n + 1) k.castSucc).comp tM) ((cs (n + 1) k.succ).comp sM)
  | ia_st : Rel (ia.comp sA) (ia.comp tA)
  | t_sc : Rel (tc.comp sA) (tl.comp sA)
  | t_tc : Rel (tc.comp tA) (tr.comp tA)
  | t_tl : Rel (tl.comp tA) (tr.comp sA)
  | e_l (n : ℕ) : Rel ((el n).comp (cl n)) ((er n).comp (cl n))
  | e_r (n : ℕ) : Rel ((el n).comp (cr n)) ((er n).comp (cr n))
  | e_t (n : ℕ) : Rel ((el n).comp (ct n)) ((er n).comp (ct n))
  | e_s (n : ℕ) (k : Fin n) : Rel ((el n).comp (cs n k)) ((er n).comp (cs n k))
  | ic_st : Rel (ici.comp (cs 1 0)) (ici.comp (ct 1))
  | ic_l : Rel (ici.comp (cl 1)) (icl.comp ia)
  | ic_r : Rel (ici.comp (cr 1)) (icr.comp ia)
  | tr_ss (ns : List ℕ) (j : Fin ns.length) (i : Fin ns[j]) :
      Rel ((trs ns j).comp (cs _ i)) ((trc ns).comp (cs _ ⟨(ns.take j).sum + i, by
        have h1 := List.sum_take_add_sum_drop ns (j + 1)
        rw [List.sum_take_succ _ _ j.2] at h1
        have h2 : (i : ℕ) < ns[(j : ℕ)] := i.2
        omega⟩))
  | tr_ts (ns : List ℕ) (j : Fin ns.length) :
      Rel ((trs ns j).comp (ct _)) ((trt ns).comp (cs _ j))
  | tr_tt (ns : List ℕ) : Rel ((trt ns).comp (ct _)) ((trc ns).comp (ct _))
  | tr_ll (ns : List ℕ) (h : 0 < ns.length) :
      Rel ((trl ns).comp tl) ((trs ns ⟨0, h⟩).comp (cl _))
  | tr_rl (ns : List ℕ) : Rel ((trl ns).comp tr) ((trt ns).comp (cl _))
  | tr_cl (ns : List ℕ) : Rel ((trl ns).comp tc) ((trc ns).comp (cl _))
  | tr_lr (ns : List ℕ) (h : 0 < ns.length) :
      Rel ((trr ns).comp tl) ((trs ns ⟨ns.length - 1, by omega⟩).comp (cr _))
  | tr_rr (ns : List ℕ) : Rel ((trr ns).comp tr) ((trt ns).comp (cr _))
  | tr_cr (ns : List ℕ) : Rel ((trr ns).comp tc) ((trc ns).comp (cr _))
  | tr_rs (ns : List ℕ) (j : ℕ) (h : j + 1 < ns.length) :
      Rel ((trs ns ⟨j, by omega⟩).comp (cr _)) ((trs ns ⟨j + 1, h⟩).comp (cl _))
  | u_l (h : ve = true) : Rel ((ui h).comp (cl 0)) ((uo h).comp ia)
  | u_r (h : ve = true) : Rel ((ui h).comp (cr 0)) ((uo h).comp ia)

variable (ve) in
/-- The category `ℐ_vDblCat` (`ve = false`) or `ℐ_VE` (`ve = true`): the path category of the
generating arrows modulo the composition relations.
Original citation: Riehl, Verity, Elements of ∞-Category Theory, Definition 11.3.1.
See more: Arkor–McDermott, The formal theory of relative monads, arXiv:2302.14014, 2.1; Riehl–Verity,
Infinity category theory from scratch, Definition 4.3.3.
Original citation: Riehl, Verity, Elements of ∞-Category Theory, Definition 11.3.2.
See more: Riehl–Verity, Kan extensions and the calculus of modules for ∞-categories, arXiv:1507.01460;
Arkor–McDermott, The formal theory of relative monads, arXiv:2302.14014, 2.1; Riehl–Verity, Infinity
category theory from scratch, Definition 4.3.3.
Catalogue: ht-def-folds-signature-for-virtual-double-categories. -/
abbrev Sig : Type := CategoryTheory.Quotient (C := Paths (VirtualSig ve)) fun _ _ p q ↦ Rel p q

/-- `ℐ_vDblCat` and `ℐ_VE` as small categories.
Original citation: Riehl, Verity, Elements of ∞-Category Theory, Definition 11.3.1.
See more: Arkor–McDermott, The formal theory of relative monads, arXiv:2302.14014, 2.1; Riehl–Verity,
Infinity category theory from scratch, Definition 4.3.3.
Catalogue: ht-def-folds-signature-for-virtual-double-categories. -/
instance : SmallCategory (Sig ve) := CategoryTheory.Quotient.category _

/-- The relation symbols: Ėₙ, İC, Ṫ_{n₁,…,n_k}, and U̇, Ṙ in `ℐ_VE`.
Original citation: Riehl, Verity, Elements of ∞-Category Theory, Definition 11.3.1.
See more: Arkor–McDermott, The formal theory of relative monads, arXiv:2302.14014, 2.1; Riehl–Verity,
Infinity category theory from scratch, Definition 4.3.3.
Original citation: Riehl, Verity, Elements of ∞-Category Theory, Definition 11.3.2.
See more: Riehl–Verity, Kan extensions and the calculus of modules for ∞-categories, arXiv:1507.01460;
Arkor–McDermott, The formal theory of relative monads, arXiv:2302.14014, 2.1; Riehl–Verity, Infinity
category theory from scratch, Definition 4.3.3.
Catalogue: ht-def-folds-signature-for-virtual-double-categories. -/
def IsRel : VirtualSig ve → Prop
  | E _ | IC | Tr _ | U _ | R _ => True
  | _ => False

/-- The degree: `O ↦ 0`, `A, M ↦ 1`, `C n, IA, T ↦ 2`, relation symbols `↦ 3`.
Original citation: Riehl, Verity, Elements of ∞-Category Theory, Definition 11.3.1.
See more: Arkor–McDermott, The formal theory of relative monads, arXiv:2302.14014, 2.1; Riehl–Verity,
Infinity category theory from scratch, Definition 4.3.3.
Catalogue: ht-def-folds-signature-for-virtual-double-categories. -/
def deg : VirtualSig ve → ℕ
  | O => 0
  | A | M => 1
  | .C _ | IA | T => 2
  | _ => 3

/-- The number of generating arrows out of an object.
Original citation: Riehl, Verity, Elements of ∞-Category Theory, Definition 11.3.1.
See more: Arkor–McDermott, The formal theory of relative monads, arXiv:2302.14014, 2.1; Riehl–Verity,
Infinity category theory from scratch, Definition 4.3.3.
Catalogue: ht-def-folds-signature-for-virtual-double-categories. -/
def outDeg : VirtualSig ve → ℕ
  | O => 0
  | A | M | E _ | U _ => 2
  | .C n => n + 3
  | IA | R _ => 1
  | T | IC => 3
  | Tr ns => ns.length + 4

/-- An enumeration of the generating arrows out of an object.
Original citation: Riehl, Verity, Elements of ∞-Category Theory, Definition 11.3.1.
See more: Arkor–McDermott, The formal theory of relative monads, arXiv:2302.14014, 2.1; Riehl–Verity,
Infinity category theory from scratch, Definition 4.3.3.
Catalogue: ht-def-folds-signature-for-virtual-double-categories. -/
def Gen.idx : {X Y : VirtualSig ve} → Gen X Y → Fin (outDeg X)
  | _, _, .sA => ⟨0, by simp [outDeg]⟩ | _, _, .tA => ⟨1, by simp [outDeg]⟩
  | _, _, .sM => ⟨0, by simp [outDeg]⟩ | _, _, .tM => ⟨1, by simp [outDeg]⟩
  | _, _, .cl _ => ⟨0, by simp [outDeg]⟩ | _, _, .cr _ => ⟨1, by simp [outDeg]⟩
  | _, _, .ct _ => ⟨2, by simp [outDeg]⟩ | _, _, .cs _ k => ⟨k + 3, by simp [outDeg]⟩
  | _, _, .ia => ⟨0, by simp [outDeg]⟩
  | _, _, .tl => ⟨0, by simp [outDeg]⟩ | _, _, .tc => ⟨1, by simp [outDeg]⟩
  | _, _, .tr => ⟨2, by simp [outDeg]⟩
  | _, _, .el _ => ⟨0, by simp [outDeg]⟩ | _, _, .er _ => ⟨1, by simp [outDeg]⟩
  | _, _, .ici => ⟨0, by simp [outDeg]⟩ | _, _, .icl => ⟨1, by simp [outDeg]⟩
  | _, _, .icr => ⟨2, by simp [outDeg]⟩
  | _, _, .trc _ => ⟨0, by simp [outDeg]⟩ | _, _, .trt _ => ⟨1, by simp [outDeg]⟩
  | _, _, .trl _ => ⟨2, by simp [outDeg]⟩ | _, _, .trr _ => ⟨3, by simp [outDeg]⟩
  | _, _, .trs _ j => ⟨j + 4, Nat.add_lt_add_right j.2 4⟩
  | _, _, .ui _ => ⟨0, by simp [outDeg]⟩ | _, _, .uo _ => ⟨1, by simp [outDeg]⟩
  | _, _, .rp _ => ⟨0, by simp [outDeg]⟩

/-- Definition obligation of `VirtualSig.foldsSignature` (finite fan-out): each object has
finitely many generating arrows out of it.
Original citation: Riehl, Verity, Elements of ∞-Category Theory, Definition 11.3.1.
See more: Arkor–McDermott, The formal theory of relative monads, arXiv:2302.14014, 2.1; Riehl–Verity,
Infinity category theory from scratch, Definition 4.3.3.
Catalogue: ht-def-folds-signature-for-virtual-double-categories. -/
private theorem finite_gen (X : VirtualSig ve) : Finite (Σ Y, Gen X Y) :=
  Finite.of_injective (fun e : Σ Y, Gen X Y ↦ e.2.idx) fun ⟨_, e⟩ ⟨_, e'⟩ h ↦ by
    cases e <;> cases e' <;> simp only [Gen.idx, Fin.ext_iff] at h <;>
      first | rfl | omega | (simp only [Nat.add_right_cancel_iff, Fin.val_inj] at h; subst h; rfl)

/-- Definition obligation of `VirtualSig.foldsSignature` (inverse structure): every generating
arrow lowers the degree.
Original citation: Riehl, Verity, Elements of ∞-Category Theory, Definition 11.3.1.
See more: Arkor–McDermott, The formal theory of relative monads, arXiv:2302.14014, 2.1; Riehl–Verity,
Infinity category theory from scratch, Definition 4.3.3.
Catalogue: ht-def-folds-signature-for-virtual-double-categories. -/
private theorem Gen.deg_lt {X Y : VirtualSig ve} (e : Gen X Y) : deg Y < deg X := by
  cases e <;> simp [deg]

/-- Definition obligation of `VirtualSig.foldsSignature` (inverse structure and finite fan-out):
a path of length `ℓ` from `X` to `Y` has `ℓ + deg Y ≤ deg X`.
Original citation: Riehl, Verity, Elements of ∞-Category Theory, Definition 11.3.1.
See more: Arkor–McDermott, The formal theory of relative monads, arXiv:2302.14014, 2.1; Riehl–Verity,
Infinity category theory from scratch, Definition 4.3.3.
Catalogue: ht-def-folds-signature-for-virtual-double-categories. -/
private theorem length_add_deg_le {X : VirtualSig ve} :
    ∀ {Y : VirtualSig ve} (p : Quiver.Path X Y), p.length + deg Y ≤ deg X
  | _, .nil => by simp
  | _, .cons p e => by
    have := length_add_deg_le p
    have := Gen.deg_lt e
    rw [Quiver.Path.length_cons]
    omega

/-- Definition obligation of `VirtualSig.foldsSignature` (finite fan-out): the paths out of an
object are finitely many.
Original citation: Riehl, Verity, Elements of ∞-Category Theory, Definition 11.3.1.
See more: Arkor–McDermott, The formal theory of relative monads, arXiv:2302.14014, 2.1; Riehl–Verity,
Infinity category theory from scratch, Definition 4.3.3.
Catalogue: ht-def-folds-signature-for-virtual-double-categories. -/
private theorem finite_path (X : VirtualSig ve) : Finite (Σ Y, Quiver.Path X Y) := by
  have := finite_gen (ve := ve)
  have key (n : ℕ) : Finite {q : Σ Y, Quiver.Path X Y // q.2.length ≤ n} := by
    induction n with
    | zero =>
      refine Finite.of_surjective (fun _ : Unit ↦ ⟨⟨X, .nil⟩, le_refl _⟩) ?_
      rintro ⟨⟨Y, _ | ⟨p, e⟩⟩, h⟩
      · exact ⟨(), rfl⟩
      · simp [Quiver.Path.length_cons] at h
    | succ n ih =>
      refine Finite.of_surjective (fun o : Option (Σ q : {q : Σ Y, Quiver.Path X Y //
          q.2.length ≤ n}, Σ Z, Gen q.1.1 Z) ↦ match o with
        | none => ⟨⟨X, .nil⟩, Nat.zero_le _⟩
        | some ⟨q, Z, e⟩ => ⟨⟨Z, q.1.2.cons e⟩, by
            rw [Quiver.Path.length_cons]; exact Nat.succ_le_succ q.2⟩) ?_
      rintro ⟨⟨Y, _ | ⟨p, e⟩⟩, h⟩
      · exact ⟨none, rfl⟩
      · rw [Quiver.Path.length_cons] at h
        exact ⟨some ⟨⟨⟨_, p⟩, Nat.le_of_succ_le_succ h⟩, _, e⟩, rfl⟩
  exact Finite.of_surjective (fun q : {q : Σ Y, Quiver.Path X Y // q.2.length ≤ deg X} ↦ q.1)
    fun q ↦ ⟨⟨q, by have := length_add_deg_le q.2; omega⟩, rfl⟩

variable (ve) in
/-- The FOLDS signature `ℐ_vDblCat` (`ve = false`) or `ℐ_VE` (`ve = true`).
Original citation: Riehl, Verity, Elements of ∞-Category Theory, Definition 11.3.1.
See more: Arkor–McDermott, The formal theory of relative monads, arXiv:2302.14014, 2.1; Riehl–Verity,
Infinity category theory from scratch, Definition 4.3.3.
Original citation: Riehl, Verity, Elements of ∞-Category Theory, Definition 11.3.2.
See more: Riehl–Verity, Kan extensions and the calculus of modules for ∞-categories, arXiv:1507.01460;
Arkor–McDermott, The formal theory of relative monads, arXiv:2302.14014, 2.1; Riehl–Verity, Infinity
category theory from scratch, Definition 4.3.3.
Catalogue: ht-def-folds-signature-for-virtual-double-categories. -/
def foldsSignature : FoldsSignature (Sig ve) where
  isSimpleInverse :=
    { nonempty_inverseStructure := ⟨{
        deg := fun X ↦ deg X.as
        lt₁ := by
          rintro ⟨X⟩ ⟨Y⟩ ⟨p⟩ - hf
          have key := length_add_deg_le (ve := ve) (X := X) (Y := Y) p
          cases p with
          | nil => exact (hf ⟨_⟩).elim
          | cons p e =>
            exact Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_left (Nat.succ_pos _)) key
        lt₂ := fun _ hf hf' ↦ (hf' hf).elim
        nonempty_unique := fun {_ Y} f ↦ ⟨{
          default := { Z := Y, i := f, p := 𝟙 Y, hi := trivial, hp := ⟨Y⟩ }
          uniq := by
            rintro ⟨Z, j, q, fac, -, ⟨_⟩⟩
            simp only [Category.comp_id] at fac
            subst fac
            rfl }⟩ }⟩
      finite_nonidArrow := fun X ↦
        have := finite_path (ve := ve) X.as
        have : Finite (Σ Y : Sig ve, X ⟶ Y) := Finite.of_surjective
          (fun q : Σ Y : VirtualSig ve, @Quiver.Path (VirtualSig ve) _ X.as Y ↦
            (⟨⟨q.1⟩, Quot.mk _ q.2⟩ : Σ Y : Sig ve, X ⟶ Y))
          fun ⟨⟨Y⟩, f⟩ ↦ by
            obtain ⟨p⟩ := f
            exact ⟨⟨Y, p⟩, rfl⟩
        Subtype.finite }
  IsRelation X := IsRel X.as
  isMaximalObject {R} hR := by
    obtain ⟨R⟩ := R
    rintro ⟨Y⟩ ⟨p⟩
    cases p with
    | nil => exact ⟨_⟩
    | cons p e => cases R <;> cases hR <;> cases e

end VirtualSig

end CategoryTheory
