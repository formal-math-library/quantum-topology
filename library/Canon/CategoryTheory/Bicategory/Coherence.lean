import Mathlib.CategoryTheory.Bicategory.Coherence
import Mathlib.CategoryTheory.Monoidal.Free.Basic

universe w v u

open CategoryTheory
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace CategoryTheory.Bicategory

/-- A *bracketing*: a parenthesised word in dashes `−` and ones `1`. Both `(1)` and `(−)` are
bracketings, and so is `(u)(v)` for bracketings `u`, `v`.
See more: Schommer-Pries, The classification of two-dimensional extended TQFTs, §A.2, prose.
Catalogue: qt-def-bracketing-parenthesization. -/
inductive Bracketing : Type
  /-- The bracketing `(1)`. -/
  | one : Bracketing
  /-- The bracketing `(−)`. -/
  | dash : Bracketing
  /-- The juxtaposition `(u)(v)`. -/
  | comp (u v : Bracketing) : Bracketing
  deriving DecidableEq

namespace Bracketing

/-- The *length* of a bracketing, its number of dashes.
See more: Schommer-Pries, The classification of two-dimensional extended TQFTs, §A.2, prose.
Catalogue: qt-def-bracketing-parenthesization. -/
def length : Bracketing → ℕ
  | one => 0
  | dash => 1
  | comp u v => u.length + v.length

/-- The *standard bracketing* `bⁿ_std = ((⋯((−−)−)⋯)−)` of length `n`: `(1)` for `n = 0`,
`(−)` for `n = 1`, and otherwise left-nested dashes.
See more: Schommer-Pries, The classification of two-dimensional extended TQFTs, §A.2, prose.
Catalogue: qt-con-standard-bracketing. -/
def std : ℕ → Bracketing
  | 0 => one
  | 1 => dash
  | n + 2 => comp (std (n + 1)) dash

/-- The *elementary moves* on bracketings: identity moves `b ↔ b`, moves deleting or inserting
an identity (such as `(1)b ⇒ b` and `b ⇒ (1)b`), and rebracketing moves, each indexed by its
source and target.
See more: Schommer-Pries, The classification of two-dimensional extended TQFTs, §A.2, prose.
Catalogue: qt-def-elementary-move-on-bracketings. -/
inductive ElementaryMove : Bracketing → Bracketing → Type
  /-- The identity move `b ↔ b`. -/
  | id (b : Bracketing) : ElementaryMove b b
  /-- Deleting an identity on the left, `(1)b ⇒ b`. -/
  | leftUnitor (b : Bracketing) : ElementaryMove (comp one b) b
  /-- Inserting an identity on the left, `b ⇒ (1)b`. -/
  | leftUnitorInv (b : Bracketing) : ElementaryMove b (comp one b)
  /-- Deleting an identity on the right, `b(1) ⇒ b`. -/
  | rightUnitor (b : Bracketing) : ElementaryMove (comp b one) b
  /-- Inserting an identity on the right, `b ⇒ b(1)`. -/
  | rightUnitorInv (b : Bracketing) : ElementaryMove b (comp b one)
  /-- Rebracketing `(bb′)b″ ⇒ b(b′b″)`. -/
  | associator (b b' b'' : Bracketing) :
      ElementaryMove (comp (comp b b') b'') (comp b (comp b' b''))
  /-- Rebracketing `b(b′b″) ⇒ (bb′)b″`. -/
  | associatorInv (b b' b'' : Bracketing) :
      ElementaryMove (comp b (comp b' b'')) (comp (comp b b') b'')

/-- *Paths* between bracketings: elementary moves, the composite `p ∘ p′` (`comp p p′`, source
that of `p′`) when the source of `p` is the target of `p′`, and the juxtaposition `(p)(p′)`.
See more: Schommer-Pries, The classification of two-dimensional extended TQFTs, §A.2, prose.
Catalogue: qt-def-path-between-bracketings. -/
inductive Path : Bracketing → Bracketing → Type
  /-- An elementary move is a path. -/
  | ofMove {b b' : Bracketing} (m : ElementaryMove b b') : Path b b'
  /-- The composite `p ∘ p′`: first `p′`, then `p`. -/
  | comp {b b' b'' : Bracketing} (p : Path b' b'') (p' : Path b b') : Path b b''
  /-- The juxtaposition `(p)(p′)` of paths, from `(b)(b′)` to `(c)(c′)`. -/
  | par {b b' c c' : Bracketing} (p : Path b c) (p' : Path b' c') : Path (comp b b') (comp c c')

/-- Bracketings are the objects of Mathlib's free monoidal category on one generator: `(1)` is
`unit`, `(−)` is `of PUnit.unit`, and `(u)(v)` is `tensor`.
See more: Schommer-Pries, The classification of two-dimensional extended TQFTs, §A.2, prose.
Catalogue: qt-def-bracketing-parenthesization. -/
def toFree : Bracketing → FreeMonoidalCategory PUnit
  | one => .unit
  | dash => .of PUnit.unit
  | comp u v => .tensor (toFree u) (toFree v)

/-- The inverse of `toFree`.
See more: Schommer-Pries, The classification of two-dimensional extended TQFTs, §A.2, prose.
Catalogue: qt-def-bracketing-parenthesization. -/
def ofFree : FreeMonoidalCategory PUnit → Bracketing
  | .unit => one
  | .of _ => dash
  | .tensor u v => comp (ofFree u) (ofFree v)

/-- Bracketings are the objects of `FreeMonoidalCategory PUnit`.
See more: Schommer-Pries, The classification of two-dimensional extended TQFTs, §A.2, prose.
Catalogue: qt-def-bracketing-parenthesization. -/
def equivFreeMonoidalCategory : Bracketing ≃ FreeMonoidalCategory PUnit where
  toFun := toFree
  invFun := ofFree
  left_inv b := by
    induction b with
    | comp u v hu hv => exact congrArg₂ comp hu hv
    | _ => rfl
  right_inv X := by
    induction X with
    | tensor u v hu hv => exact congrArg₂ FreeMonoidalCategory.tensor hu hv
    | _ => rfl

/-- An elementary move as a generating morphism of Mathlib's free monoidal category.
See more: Schommer-Pries, The classification of two-dimensional extended TQFTs, §A.2, prose.
Catalogue: qt-def-path-between-bracketings. -/
def ElementaryMove.toFreeHom : {b b' : Bracketing} → ElementaryMove b b' →
    FreeMonoidalCategory.Hom (toFree b) (toFree b')
  | _, _, .id .. => .id _
  | _, _, .leftUnitor b => .l_hom (toFree b)
  | _, _, .leftUnitorInv b => .l_inv (toFree b)
  | _, _, .rightUnitor b => .ρ_hom (toFree b)
  | _, _, .rightUnitorInv b => .ρ_inv (toFree b)
  | _, _, .associator b b' b'' => .α_hom (toFree b) (toFree b') (toFree b'')
  | _, _, .associatorInv b b' b'' => .α_inv (toFree b) (toFree b') (toFree b'')

/-- A path as an unquotiented morphism of Mathlib's free monoidal category: `p ∘ p′` becomes
`(p′).comp (p)` (diagrammatic order) and `(p)(p′)` becomes `tensor`.
See more: Schommer-Pries, The classification of two-dimensional extended TQFTs, §A.2, prose.
Catalogue: qt-def-path-between-bracketings. -/
def Path.toFreeHom : {b b' : Bracketing} → Path b b' →
    FreeMonoidalCategory.Hom (toFree b) (toFree b')
  | _, _, .ofMove m => m.toFreeHom
  | _, _, .comp p p' => p'.toFreeHom.comp p.toFreeHom
  | _, _, .par p p' => p.toFreeHom.tensor p'.toFreeHom

end Bracketing

/-- A *word of `n` composable 1-morphisms* of `A`: objects `obj 0, …, obj n` and 1-morphisms
`hom i : obj i ⟶ obj (i + 1)` for `i < n`.
See more: Schommer-Pries, The classification of two-dimensional extended TQFTs, §A.2, prose.
Catalogue: qt-con-evaluation-of-a-bracketing-on-a-word-of-1-morphisms. -/
structure ComposableWord (A : Type u) [Bicategory.{w, v} A] (n : ℕ) where
  /-- The objects of the word. -/
  obj : Fin (n + 1) → A
  /-- The `i`-th letter of the word. -/
  hom (i : ℕ) (hi : i < n) : obj ⟨i, by omega⟩ ⟶ obj ⟨i + 1, by omega⟩

/-- The first `k` letters of a word, as a Mathlib `Quiver.Path` from `obj 0` to `obj k`.
See more: Schommer-Pries, The classification of two-dimensional extended TQFTs, §A.2, prose.
Catalogue: qt-con-evaluation-of-a-bracketing-on-a-word-of-1-morphisms. -/
def ComposableWord.toPathAt {A : Type u} [Bicategory.{w, v} A] {n : ℕ} (w : ComposableWord A n) :
    (k : ℕ) → (hk : k ≤ n) → Quiver.Path (w.obj ⟨0, by omega⟩) (w.obj ⟨k, by omega⟩)
  | 0, _ => .nil
  | k + 1, hk => (w.toPathAt k (by omega)).cons (w.hom k (by omega))

/-- A word of composable 1-morphisms as a Mathlib `Quiver.Path`, the carrier of st(A).
See more: Schommer-Pries, The classification of two-dimensional extended TQFTs, §A.2, prose.
Catalogue: qt-con-evaluation-of-a-bracketing-on-a-word-of-1-morphisms. -/
def ComposableWord.toPath {A : Type u} [Bicategory.{w, v} A] {n : ℕ} (w : ComposableWord A n) :
    Quiver.Path (w.obj ⟨0, by omega⟩) (w.obj (Fin.last n)) :=
  w.toPathAt n le_rfl

variable {A : Type u} [Bicategory.{w, v} A] {n : ℕ}

namespace Bracketing

/-- Evaluation of `b` on the letters `i, …, j - 1` of `w`: each `1` becomes an identity, each
`−` the next letter, and juxtaposition becomes horizontal composition.
See more: Schommer-Pries, The classification of two-dimensional extended TQFTs, §A.2, prose.
Catalogue: qt-con-evaluation-of-a-bracketing-on-a-word-of-1-morphisms. -/
def evalAt (w : ComposableWord A n) : (b : Bracketing) → (i j : ℕ) → (h : i + b.length = j) →
    (hj : j ≤ n) → (w.obj ⟨i, by omega⟩ ⟶ w.obj ⟨j, by omega⟩)
  | one, i, j, h, _ => by subst h; exact 𝟙 _
  | dash, i, j, h, hj => by subst h; exact w.hom i (by simp only [length] at hj; omega)
  | comp u v, i, j, h, hj =>
      evalAt w u i (i + u.length) rfl (by simp only [length] at h; omega) ≫
        evalAt w v (i + u.length) j (by simp only [length] at h; omega) hj

/-- The evaluation `b(w) : obj 0 ⟶ obj n` of a bracketing of length `n` on a word of length `n`.
See more: Schommer-Pries, The classification of two-dimensional extended TQFTs, §A.2, prose.
Catalogue: qt-con-evaluation-of-a-bracketing-on-a-word-of-1-morphisms. -/
def eval (b : Bracketing) (w : ComposableWord A n) (h : b.length = n) :
    w.obj ⟨0, by omega⟩ ⟶ w.obj (Fin.last n) :=
  evalAt w b 0 n (by omega) le_rfl

/-- The identity 2-morphism between `u ≫ v` evaluated with the cut at position `m` and at `m'`.
See more: Schommer-Pries, The classification of two-dimensional extended TQFTs, §A.2, prose.
Catalogue: qt-con-canonical-2-morphism-s-w-associated-to-a-path-of-bracketings. -/
def evalAtCut (w : ComposableWord A n) (u v : Bracketing) {i m m' j : ℕ} (hm : m = m')
    (hu : i + u.length = m) (hv : m + v.length = j) (hj : j ≤ n) :
    evalAt w u i m hu (by omega) ≫ evalAt w v m j hv hj ⟶
      evalAt w u i m' (by omega) (by omega) ≫ evalAt w v m' j (by omega) hj := by
  subst hm; exact 𝟙 _

/-- The canonical 2-morphism `s(w)` of a path `s`, on the letters `i, …, j - 1` of `w`: identity
moves, deleting identities and rebracketing become `𝟙`, `λ`, `ρ`, `α` (or inverses), `p ∘ p′`
becomes `s(p′) ≫ s(p)` and `(p)(p′)` the horizontal composite.
See more: Schommer-Pries, The classification of two-dimensional extended TQFTs, §A.2, prose.
Catalogue: qt-con-canonical-2-morphism-s-w-associated-to-a-path-of-bracketings. -/
def Path.evalAt (w : ComposableWord A n) : {b b' : Bracketing} → Path b b' → (i j : ℕ) →
    (h : i + b.length = j) → (h' : i + b'.length = j) → (hj : j ≤ n) →
    (Bracketing.evalAt w b i j h hj ⟶ Bracketing.evalAt w b' i j h' hj)
  | _, _, .ofMove (.id ..), _, _, _, _, _ => 𝟙 _
  | _, _, .ofMove (.leftUnitor ..), _, _, _, _, _ => (λ_ _).hom
  | _, _, .ofMove (.leftUnitorInv ..), _, _, _, _, _ => (λ_ _).inv
  | _, _, .ofMove (.rightUnitor ..), _, _, _, h', _ => by subst h'; exact (ρ_ _).hom
  | _, _, .ofMove (.rightUnitorInv ..), _, _, h, _, _ => by subst h; exact (ρ_ _).inv
  | _, _, .ofMove (.associator b b' b''), i, _, h, _, hj => (α_ _ _ _).hom ≫ _ ◁
      evalAtCut w b' b'' (Nat.add_assoc i _ _).symm (Nat.add_assoc i _ _)
        (by simp only [length] at h; omega) hj
  | _, _, .ofMove (.associatorInv b b' b''), i, _, _, h', hj => _ ◁
      evalAtCut w b' b'' (Nat.add_assoc i _ _) rfl (by simp only [length] at h'; omega) hj ≫
        (α_ _ _ _).inv
  | _, _, .comp (b := b) (b' := b') p p', i, j, h, h', hj =>
      have e : b.length = b'.length := by
        clear h h' hj p
        induction p' with
        | ofMove m => cases m <;> (try simp only [length]) <;> omega
        | comp _ _ ih₁ ih₂ => omega
        | par _ _ ih₁ ih₂ => simp only [length]; omega
      Path.evalAt w p' i j h (by omega) hj ≫ Path.evalAt w p i j (by omega) h' hj
  | _, _, .par (b := b) (c := c) p q, i, j, h, h', hj =>
      have e : b.length = c.length := by
        clear h h' hj q
        induction p with
        | ofMove m => cases m <;> (try simp only [length]) <;> omega
        | comp _ _ ih₁ ih₂ => omega
        | par _ _ ih₁ ih₂ => simp only [length]; omega
      (Path.evalAt w p i (i + b.length) rfl (by omega) (by simp only [length] at h; omega) ▷ _) ≫
        (_ ◁ Path.evalAt w q (i + b.length) j (by simp only [length] at h; omega)
          (by simp only [length] at h'; omega) hj) ≫
        evalAtCut w c _ (by omega) (by omega) (by simp only [length] at h'; omega) hj

/-- The canonical 2-morphism `s(w) : b(w) ⟶ b′(w)` of a path `s` from `b` to `b′`.
See more: Schommer-Pries, The classification of two-dimensional extended TQFTs, §A.2, prose.
Catalogue: qt-con-canonical-2-morphism-s-w-associated-to-a-path-of-bracketings. -/
def Path.eval {b b' : Bracketing} (s : Path b b') (w : ComposableWord A n) (h : b.length = n)
    (h' : b'.length = n) : b.eval w h ⟶ b'.eval w h' :=
  Path.evalAt w s 0 n (by omega) (by omega) le_rfl

end Bracketing

variable (A) in
/-- The *strictification* `st(A)`: its objects are those of `A`.
See more: Schommer-Pries, The classification of two-dimensional extended TQFTs, §A.2, prose.
Catalogue: qt-con-strictification-of-a-bicategory-2. -/
def Strictification : Type u := A

namespace Strictification

/-- The standard bracketing `bⁿ_std` of a word `p` of 1-morphisms, in the free bicategory.
See more: Schommer-Pries, The classification of two-dimensional extended TQFTs, §A.2, prose.
Catalogue: qt-con-strictification-of-a-bicategory-2. -/
def stdFree {a : A} : {b : A} → Quiver.Path a b → FreeBicategory.Hom a b
  | _, .nil => FreeBicategory.Hom.id a
  | _, .cons .nil f => FreeBicategory.Hom.of f
  | _, .cons (.cons p g) f => FreeBicategory.Hom.comp (stdFree (.cons p g)) (.of f)

/-- The hom-categories of the free bicategory on the underlying quiver of `A`.
See more: Schommer-Pries, The classification of two-dimensional extended TQFTs, §A.2, prose.
Catalogue: qt-con-strictification-of-a-bicategory-2. -/
local instance freeHomCategory (a b : A) : Category (FreeBicategory.Hom a b) :=
  FreeBicategory.homCategory (B := A) a b

/-- `bⁿ_std(w)` in `A`, for a word `w` of `n` composable 1-morphisms.
See more: Schommer-Pries, The classification of two-dimensional extended TQFTs, §A.2, prose.
Catalogue: qt-con-strictification-of-a-bicategory-2. -/
def stdEval {a b : A} (p : Quiver.Path a b) : a ⟶ b :=
  FreeBicategory.liftHom (Prefunctor.id A) (stdFree p)

/-- A 1-morphism of `st(A)` is a word of composable 1-morphisms, and composition is given by
concatenation; the identity is the empty word.
See more: Schommer-Pries, The classification of two-dimensional extended TQFTs, §A.2, prose.
Catalogue: qt-con-strictification-of-a-bicategory-2. -/
instance : CategoryStruct (Strictification A) where
  Hom a b := Quiver.Path (V := A) a b
  id _ := Quiver.Path.nil
  comp p q := Quiver.Path.comp p q

/-- The 2-morphisms `w ⟶ w′` of `st(A)` are the 2-morphisms `bⁿ_std(w) ⟶ bⁿ′_std(w′)` of `A`, with
the vertical composition of `A`.
See more: Schommer-Pries, The classification of two-dimensional extended TQFTs, §A.2, prose.
Catalogue: qt-con-strictification-of-a-bicategory-2. -/
instance homCategory (a b : Strictification A) : Category (a ⟶ b) where
  Hom p q := stdEval (A := A) p ⟶ stdEval q
  id p := 𝟙 (stdEval (A := A) p)
  comp θ φ := CategoryStruct.comp (obj := @Quiver.Hom A _ a b) θ φ
  id_comp θ := Category.id_comp (obj := @Quiver.Hom A _ a b) θ
  comp_id θ := Category.comp_id (obj := @Quiver.Hom A _ a b) θ
  assoc θ φ ψ := Category.assoc (obj := @Quiver.Hom A _ a b) θ φ ψ

/-- Mac Lane's rebracketing 2-isomorphism `bᵐ⁺ⁿ_std(pq) ≅ bᵐ_std(p) ∘ bⁿ_std(q)` in the free
bicategory, from the normalisation equivalence.
See more: Schommer-Pries, The classification of two-dimensional extended TQFTs, §A.2, prose.
Catalogue: qt-con-strictification-of-a-bicategory-2. -/
def stdFreeCompIso {a b c : A} (p : Quiver.Path a b) (q : Quiver.Path b c) :
    stdFree (p.comp q) ≅ (stdFree p).comp (stdFree q) :=
  (FreeBicategory.normalizeEquiv (B := A) a c).fullyFaithfulFunctor.preimageIso <| eqToIso <|
    Discrete.ext <| by
      have key : ∀ {x y : A} (r : Quiver.Path a x) (s : Quiver.Path x y),
          FreeBicategory.normalizeAux r (stdFree s) = r.comp s := by
        intro x y r s
        induction s with
        | nil => rfl
        | cons s f ih => cases s with
          | nil => rfl
          | cons s g => simp only [stdFree, FreeBicategory.normalizeAux, ih]; rfl
      change FreeBicategory.normalizeAux .nil _ = FreeBicategory.normalizeAux
        (FreeBicategory.normalizeAux .nil (stdFree p)) (stdFree q)
      rw [key, key, key, Quiver.Path.comp_assoc]

/-- Horizontal composition of 2-morphisms of `st(A)`: `θ ∗ φ` conjugated by Mac Lane's
rebracketing 2-isomorphisms.
See more: Schommer-Pries, The classification of two-dimensional extended TQFTs, §A.2, prose.
Catalogue: qt-con-strictification-of-a-bicategory-2. -/
def hcomp {a b c : Strictification A} {p p' : a ⟶ b} {q q' : b ⟶ c} (θ : p ⟶ p') (φ : q ⟶ q') :
    p ≫ q ⟶ p' ≫ q' :=
  show stdEval (A := A) (p.comp q) ⟶ stdEval (A := A) (p'.comp q') from
    (FreeBicategory.lift (Prefunctor.id A)).map₂ (stdFreeCompIso p q).hom ≫
      ((θ : stdEval (A := A) p ⟶ stdEval p') ▷ stdEval q ≫
        stdEval p' ◁ (φ : stdEval (A := A) q ⟶ stdEval q')) ≫
      (FreeBicategory.lift (Prefunctor.id A)).map₂ (stdFreeCompIso p' q').inv

variable {a b c d : A}

/-- Mac Lane's rebracketing 2-isomorphism `bᵐ⁺ⁿ_std(pq) ≅ bᵐ_std(p) ∘ bⁿ_std(q)` in `A`.
See more: Schommer-Pries, The classification of two-dimensional extended TQFTs, §A.2, prose.
Catalogue: qt-con-strictification-of-a-bicategory-2. -/
def stdCompIso (p : Quiver.Path a b) (q : Quiver.Path b c) :
    stdEval (p.comp q) ≅ stdEval p ≫ stdEval q :=
  (FreeBicategory.lift (Prefunctor.id A)).map₂Iso (stdFreeCompIso p q)

/-- Horizontal composition of st(A), as 2-morphisms of `A` between standard evaluations.
See more: Schommer-Pries, The classification of two-dimensional extended TQFTs, §A.2, prose.
Catalogue: qt-con-strictification-of-a-bicategory-2. -/
abbrev stdHComp {a b c : A} {p p' : Quiver.Path a b} {q q' : Quiver.Path b c}
    (θ : stdEval p ⟶ stdEval p') (φ : stdEval q ⟶ stdEval q') :
    stdEval (p.comp q) ⟶ stdEval (p'.comp q') :=
  (stdCompIso p q).hom ≫ (θ ▷ stdEval q ≫ stdEval p' ◁ φ) ≫ (stdCompIso p' q').inv

/-- The bicategory st(A): whiskerings are `hcomp` with an identity, and the associators and
unitors are `eqToIso` (concatenation of words is strictly associative and unital).
See more: Schommer-Pries, The classification of two-dimensional extended TQFTs, §A.2, prose.
Catalogue: qt-con-strictification-of-a-bicategory-2. -/
instance bicategory : Bicategory (Strictification A) :=
  have lift_eq : ∀ {a b : FreeBicategory A} {u v : a ⟶ b} (X Y : u ⟶ v),
      (FreeBicategory.lift (𝟭q A)).map₂ X = (FreeBicategory.lift (𝟭q A)).map₂ Y :=
    fun X Y => congrArg _ (Subsingleton.elim X Y)
  have compIso_assoc : ∀ {a b c d : A} (f : Quiver.Path a b) (g : Quiver.Path b c)
      (h : Quiver.Path c d),
      stdCompIso (f.comp g) h ≪≫ whiskerRightIso (stdCompIso f g) (stdEval h) ≪≫
          α_ (stdEval f) (stdEval g) (stdEval h) =
        eqToIso (congrArg stdEval (f.comp_assoc g h)) ≪≫ stdCompIso f (g.comp h) ≪≫
          whiskerLeftIso (stdEval f) (stdCompIso g h) := by
    intro a b c d f g h
    ext
    have := lift_eq
      ((stdFreeCompIso (f.comp g) h).hom ≫
        Bicategory.whiskerRight (B := FreeBicategory A) (stdFreeCompIso f g).hom (stdFree h) ≫
        (Bicategory.associator (B := FreeBicategory A) (stdFree f) (stdFree g) (stdFree h)).hom)
      (eqToHom (congrArg stdFree (f.comp_assoc g h)) ≫ (stdFreeCompIso f (g.comp h)).hom ≫
        Bicategory.whiskerLeft (B := FreeBicategory A) (stdFree f) (stdFreeCompIso g h).hom)
    unfold freeHomCategory at this
    simp only [PrelaxFunctor.map₂_comp, Pseudofunctor.map₂_whisker_right,
      Pseudofunctor.map₂_whisker_left, Pseudofunctor.map₂_associator,
      PrelaxFunctor.map₂_eqToHom] at this
    simpa only [stdEval, stdCompIso, FreeBicategory.lift, Prefunctor.id_obj,
      FreeBicategory.liftHom_id, FreeBicategory.liftHom_comp, Iso.trans_hom, Functor.mapIso_hom,
      PrelaxFunctor.mapFunctor_map, FreeBicategory.liftHom.eq_3, whiskerRightIso_hom,
      eqToIso.hom, whiskerLeftIso_hom, FreeBicategory.liftHom, Iso.refl_hom, Iso.refl_inv,
      Category.comp_id, Category.id_comp, id_whiskerRight, whiskerLeft_id] using this
  have nil_left_hom : ∀ {a b : A} (f : Quiver.Path a b),
      (stdCompIso Quiver.Path.nil f).hom =
        eqToHom (congrArg stdEval (Quiver.Path.nil_comp f)) ≫ (λ_ (stdEval f)).inv := by
    intro a b f
    have := lift_eq (stdFreeCompIso Quiver.Path.nil f).hom
      (eqToHom (congrArg stdFree (Quiver.Path.nil_comp f)) ≫
        (Bicategory.leftUnitor (B := FreeBicategory A) (stdFree f)).inv)
    unfold freeHomCategory at this
    simp only [PrelaxFunctor.map₂_comp, PrelaxFunctor.map₂_eqToHom] at this
    exact this
  have nil_left_inv : ∀ {a b : A} (f : Quiver.Path a b),
      (stdCompIso Quiver.Path.nil f).inv =
        (λ_ (stdEval f)).hom ≫ eqToHom (congrArg stdEval (Quiver.Path.nil_comp f).symm) := by
    intro a b f
    have := lift_eq (stdFreeCompIso Quiver.Path.nil f).inv
      ((Bicategory.leftUnitor (B := FreeBicategory A) (stdFree f)).hom ≫
        eqToHom (congrArg stdFree (Quiver.Path.nil_comp f).symm))
    unfold freeHomCategory at this
    simp only [PrelaxFunctor.map₂_comp, PrelaxFunctor.map₂_eqToHom] at this
    exact this
  have nil_right_hom : ∀ {a b : A} (f : Quiver.Path a b),
      (stdCompIso f Quiver.Path.nil).hom = (ρ_ (stdEval f)).inv := fun f =>
    lift_eq (stdFreeCompIso f Quiver.Path.nil).hom
      (Bicategory.rightUnitor (B := FreeBicategory A) (stdFree f)).inv
  have nil_right_inv : ∀ {a b : A} (f : Quiver.Path a b),
      (stdCompIso f Quiver.Path.nil).inv = (ρ_ (stdEval f)).hom := fun f =>
    lift_eq (stdFreeCompIso f Quiver.Path.nil).inv
      (Bicategory.rightUnitor (B := FreeBicategory A) (stdFree f)).hom
  have hcomp_id : ∀ {a b c : A} (p : Quiver.Path a b) (q : Quiver.Path b c),
      stdHComp (𝟙 (stdEval p)) (𝟙 (stdEval q)) = 𝟙 _ := by
    intro a b c p q
    simp only [stdHComp, id_whiskerRight, whiskerLeft_id, Category.comp_id, Category.id_comp,
      Iso.hom_inv_id]
  have hcomp_comp : ∀ {a b c : A} {p p' p'' : Quiver.Path a b} {q q' q'' : Quiver.Path b c}
      (θ : stdEval p ⟶ stdEval p') (θ' : stdEval p' ⟶ stdEval p'')
      (φ : stdEval q ⟶ stdEval q') (φ' : stdEval q' ⟶ stdEval q''),
      stdHComp (θ ≫ θ') (φ ≫ φ') = stdHComp θ φ ≫ stdHComp θ' φ' := by
    intro a b c p p' p'' q q' q'' θ θ' φ φ'
    simp only [stdHComp, Category.assoc, Iso.inv_hom_id_assoc, comp_whiskerRight,
      whiskerLeft_comp]
    rw [whisker_exchange_assoc]
  have hcomp_nil_left : ∀ {a b : A} {f g : Quiver.Path a b} (η : stdEval f ⟶ stdEval g),
      stdHComp (𝟙 (stdEval (Quiver.Path.nil : Quiver.Path a a))) η =
        eqToHom (congrArg stdEval (Quiver.Path.nil_comp f)) ≫ η ≫
          eqToHom (congrArg stdEval (Quiver.Path.nil_comp g).symm) := by
    intro a b f g η
    have hl : stdEval (Quiver.Path.nil : Quiver.Path a a) ◁ η =
        (λ_ (stdEval f)).hom ≫ η ≫ (λ_ (stdEval g)).inv := id_whiskerLeft η
    simp only [stdHComp, id_whiskerRight, Category.id_comp, hl, nil_left_hom, nil_left_inv,
      Category.assoc, Iso.inv_hom_id_assoc]
  have hcomp_nil_right : ∀ {a b : A} {f g : Quiver.Path a b} (η : stdEval f ⟶ stdEval g),
      stdHComp η (𝟙 (stdEval (Quiver.Path.nil : Quiver.Path b b))) = η := by
    intro a b f g η
    have hr : η ▷ stdEval (Quiver.Path.nil : Quiver.Path b b) =
        (ρ_ (stdEval f)).hom ≫ η ≫ (ρ_ (stdEval g)).inv := whiskerRight_id η
    simp only [stdHComp, whiskerLeft_id, Category.comp_id, hr, nil_right_hom, nil_right_inv,
      Category.assoc, Iso.inv_hom_id_assoc, Iso.inv_hom_id]
  have hcomp_assoc : ∀ {a b c d : A} {f f' : Quiver.Path a b} {g g' : Quiver.Path b c}
      {h h' : Quiver.Path c d} (θ : stdEval f ⟶ stdEval f') (φ : stdEval g ⟶ stdEval g')
      (ψ : stdEval h ⟶ stdEval h'),
      stdHComp (stdHComp θ φ) ψ =
        eqToHom (congrArg stdEval (f.comp_assoc g h)) ≫ stdHComp θ (stdHComp φ ψ) ≫
        eqToHom (congrArg stdEval (f'.comp_assoc g' h').symm) := by
    intro a b c d f f' g g' h h' θ φ ψ
    have left : stdHComp (stdHComp θ φ) ψ =
        (stdCompIso (f.comp g) h ≪≫ whiskerRightIso (stdCompIso f g) (stdEval h)).hom ≫
          ((θ ▷ stdEval g ≫ stdEval f' ◁ φ) ▷ stdEval h ≫ (stdEval f' ≫ stdEval g') ◁ ψ) ≫
          (stdCompIso (f'.comp g') h' ≪≫ whiskerRightIso (stdCompIso f' g') (stdEval h')).inv := by
      simp only [stdHComp, Iso.trans_hom, Iso.trans_inv, whiskerRightIso_hom,
        whiskerRightIso_inv, comp_whiskerRight, Category.assoc]
      rw [← whisker_exchange_assoc]
    have right : stdHComp θ (stdHComp φ ψ) =
        (stdCompIso f (g.comp h) ≪≫ whiskerLeftIso (stdEval f) (stdCompIso g h)).hom ≫
          (θ ▷ (stdEval g ≫ stdEval h) ≫ stdEval f' ◁ (φ ▷ stdEval h ≫ stdEval g' ◁ ψ)) ≫
          (stdCompIso f' (g'.comp h') ≪≫ whiskerLeftIso (stdEval f') (stdCompIso g' h')).inv := by
      simp only [stdHComp, Iso.trans_hom, Iso.trans_inv, whiskerLeftIso_hom, whiskerLeftIso_inv,
        whiskerLeft_comp, Category.assoc]
      rw [← whisker_exchange_assoc]
    have e : ∀ {f : Quiver.Path a b} {g : Quiver.Path b c} {h : Quiver.Path c d},
        stdCompIso f (g.comp h) ≪≫ whiskerLeftIso (stdEval f) (stdCompIso g h) =
          (eqToIso (congrArg stdEval (f.comp_assoc g h))).symm ≪≫
            (stdCompIso (f.comp g) h ≪≫ whiskerRightIso (stdCompIso f g) (stdEval h)) ≪≫
            α_ (stdEval f) (stdEval g) (stdEval h) := by
      intro f g h
      simp only [Iso.trans_assoc]; rw [compIso_assoc]
      ext; simp only [Iso.trans_hom, whiskerLeftIso_hom, Iso.symm_self_id_assoc]
    have key : (θ ▷ stdEval g ≫ stdEval f' ◁ φ) ▷ stdEval h ≫ (stdEval f' ≫ stdEval g') ◁ ψ =
        (α_ _ _ _).hom ≫
          (θ ▷ (stdEval g ≫ stdEval h) ≫ stdEval f' ◁ (φ ▷ stdEval h ≫ stdEval g' ◁ ψ)) ≫
          (α_ _ _ _).inv := by
      simp only [comp_whiskerRight, whisker_assoc, comp_whiskerLeft, Category.assoc,
        Iso.inv_hom_id_assoc, whiskerRight_comp, whiskerLeft_comp, Iso.hom_inv_id_assoc]
    rw [left, right, e, e, key]
    simp only [Iso.trans_hom, whiskerRightIso_hom, whiskerRight_comp, whiskerLeft_comp,
      Category.assoc, Iso.hom_inv_id_assoc, Iso.trans_inv, whiskerRightIso_inv, Iso.trans_assoc,
      Iso.symm_hom, eqToIso.inv, Iso.symm_inv, eqToIso.hom, eqToHom_trans, eqToHom_refl,
      Category.comp_id, eqToHom_trans_assoc, Category.id_comp]
  have eqToHom_eq : ∀ {a b : Strictification A} {p q : a ⟶ b} (e : p = q),
      (eqToHom e : p ⟶ q) =
        (eqToHom (congrArg stdEval e) : stdEval (A := A) p ⟶ stdEval q) := by
    intro a b p q e; cases e; rfl
  have hcomp_eqToHom_id : ∀ {a b c : Strictification A} {p q : a ⟶ b} (e : p = q)
      (r : b ⟶ c), hcomp (eqToHom e) (𝟙 r) = eqToHom (congrArg (· ≫ r) e) := by
    intro a b c p q e r; cases e; exact hcomp_id p r
  have hcomp_id_eqToHom : ∀ {a b c : Strictification A} (p : a ⟶ b) {q r : b ⟶ c}
      (e : q = r), hcomp (𝟙 p) (eqToHom e) = eqToHom (congrArg (p ≫ ·) e) := by
    intro a b c p q r e; cases e; exact hcomp_id p q
  { homCategory := homCategory
    whiskerLeft := fun f _ _ η => hcomp (𝟙 f) η
    whiskerRight := fun η g => hcomp η (𝟙 g)
    associator := fun f g h => eqToIso (Quiver.Path.comp_assoc f g h)
    leftUnitor := fun f => eqToIso (Quiver.Path.nil_comp f)
    rightUnitor := fun f => eqToIso (Quiver.Path.comp_nil f)
    whiskerLeft_id := fun f g => hcomp_id f g
    whiskerLeft_comp := fun f _ _ _ η θ => by
      have := hcomp_comp (𝟙 (stdEval f)) (𝟙 (stdEval f)) η θ
      rw [Category.id_comp] at this
      exact this
    id_whiskerLeft := fun η => by
      simp only [eqToIso.hom, eqToIso.inv, eqToHom_eq]
      exact hcomp_nil_left η
    comp_whiskerLeft := fun f g _ _ η => by
      simp only [eqToIso.hom, eqToIso.inv, eqToHom_eq]
      have := hcomp_assoc (𝟙 (stdEval f)) (𝟙 (stdEval g)) η
      rw [hcomp_id] at this
      exact this
    id_whiskerRight := fun f g => hcomp_id f g
    comp_whiskerRight := fun η θ i => by
      have := hcomp_comp η θ (𝟙 (stdEval i)) (𝟙 (stdEval i))
      rw [Category.id_comp] at this
      exact this
    whiskerRight_id := fun η => by
      simp only [eqToIso.hom, eqToIso.inv, eqToHom_eq]
      exact (hcomp_nil_right η).trans (((Category.id_comp (obj := @Quiver.Hom A _ _ _) _).trans
        (Category.comp_id (obj := @Quiver.Hom A _ _ _) _)).symm)
    whiskerRight_comp := fun {_ _ _ _ f f'} η g h => by
      simp only [eqToIso.hom, eqToIso.inv, eqToHom_eq]
      have := hcomp_assoc η (𝟙 (stdEval g)) (𝟙 (stdEval h))
      rw [hcomp_id] at this
      have h2 : stdHComp η (𝟙 (stdEval (g.comp h))) =
          eqToHom (congrArg stdEval (f.comp_assoc g h)).symm ≫
            stdHComp (stdHComp η (𝟙 (stdEval g))) (𝟙 (stdEval h)) ≫
            eqToHom (congrArg stdEval (f'.comp_assoc g h)) := by
        rw [this]
        simp only [Category.assoc, whiskerLeft_id, Category.comp_id, eqToHom_trans, eqToHom_refl,
          eqToHom_trans_assoc, Category.id_comp, Iso.cancel_iso_inv_right_assoc]
      exact h2
    whisker_assoc := fun f _ _ η h => by
      simp only [eqToIso.hom, eqToIso.inv, eqToHom_eq]
      exact hcomp_assoc (𝟙 (stdEval f)) η (𝟙 (stdEval h))
    whisker_exchange := fun {_ _ _ f g h i} η θ => by
      have h1 := hcomp_comp (𝟙 (stdEval f)) η θ (𝟙 (stdEval i))
      have h2 := hcomp_comp η (𝟙 (stdEval g)) (𝟙 (stdEval h)) θ
      simp only [Category.id_comp, Category.comp_id] at h1 h2
      exact h1.symm.trans h2
    pentagon := fun f g h i => by
      simp only [eqToIso.hom, hcomp_eqToHom_id, hcomp_id_eqToHom, eqToHom_trans]
    triangle := fun f g => by
      simp only [eqToIso.hom, hcomp_eqToHom_id, hcomp_id_eqToHom, eqToHom_trans] }

/-- st(A) is a 2-category (a strict bicategory).
See more: Schommer-Pries, The classification of two-dimensional extended TQFTs, §A.2, prose.
Catalogue: qt-con-strictification-of-a-bicategory-2. -/
instance : Bicategory.Strict (Strictification A) where
  id_comp f := Quiver.Path.nil_comp f
  comp_id f := Quiver.Path.comp_nil f
  assoc f g h := Quiver.Path.comp_assoc f g h
  leftUnitor_eqToIso _ := rfl
  rightUnitor_eqToIso _ := rfl
  associator_eqToIso _ _ _ := rfl

variable (A) in
/-- The homomorphism `A ⥤ᵖ st(A)` sending a 1-morphism `f` to the one-letter word `(f)`.
See more: Schommer-Pries, The classification of two-dimensional extended TQFTs, §A.2, prose.
Catalogue: qt-con-strictification-of-a-bicategory-2. -/
def inclusion : A ⥤ᵖ Strictification A where
  obj a := a
  map f := f.toPath
  map₂ η := η
  map₂_id _ := rfl
  map₂_comp _ _ := rfl
  mapId a := ⟨𝟙 (𝟙 a), 𝟙 (𝟙 a), Category.id_comp _, Category.id_comp _⟩
  mapComp f g := ⟨𝟙 (f ≫ g), 𝟙 (f ≫ g), Category.id_comp _, Category.id_comp _⟩
  map₂_whisker_left {_ _ _} f g h η := by
    have e₁ : ((FreeBicategory.lift (𝟭q A)).map₂ (stdFreeCompIso f.toPath g.toPath).hom :
        f ≫ g ⟶ f ≫ g) = 𝟙 (f ≫ g) := by
      have := congrArg (FreeBicategory.lift (𝟭q A)).map₂
        (@Subsingleton.elim _ (FreeBicategory.locally_thin _ _)
          (stdFreeCompIso f.toPath g.toPath).hom (𝟙 _))
      exact this
    have e₂ : ((FreeBicategory.lift (𝟭q A)).map₂ (stdFreeCompIso f.toPath h.toPath).inv :
        f ≫ h ⟶ f ≫ h) = 𝟙 (f ≫ h) := by
      have := congrArg (FreeBicategory.lift (𝟭q A)).map₂
        (@Subsingleton.elim _ (FreeBicategory.locally_thin _ _)
          (stdFreeCompIso f.toPath h.toPath).inv (𝟙 _))
      exact this
    change f ◁ η = 𝟙 (f ≫ g) ≫
      (((FreeBicategory.lift (𝟭q A)).map₂ (stdFreeCompIso f.toPath g.toPath).hom :
          f ≫ g ⟶ f ≫ g) ≫ (𝟙 f ▷ g ≫ f ◁ η) ≫
        ((FreeBicategory.lift (𝟭q A)).map₂ (stdFreeCompIso f.toPath h.toPath).inv :
          f ≫ h ⟶ f ≫ h)) ≫ 𝟙 (f ≫ h)
    rw [e₁, e₂, id_whiskerRight]
    have key : f ◁ η =
        𝟙 (f ≫ g) ≫ (𝟙 (f ≫ g) ≫ (𝟙 (f ≫ g) ≫ f ◁ η) ≫ 𝟙 (f ≫ h)) ≫ 𝟙 (f ≫ h) := by
      simp only [Category.id_comp, Category.comp_id]
    exact key
  map₂_whisker_right {_ _ _} f g η h := by
    have e₁ : ((FreeBicategory.lift (𝟭q A)).map₂ (stdFreeCompIso f.toPath h.toPath).hom :
        f ≫ h ⟶ f ≫ h) = 𝟙 (f ≫ h) := by
      have := congrArg (FreeBicategory.lift (𝟭q A)).map₂
        (@Subsingleton.elim _ (FreeBicategory.locally_thin _ _)
          (stdFreeCompIso f.toPath h.toPath).hom (𝟙 _))
      exact this
    have e₂ : ((FreeBicategory.lift (𝟭q A)).map₂ (stdFreeCompIso g.toPath h.toPath).inv :
        g ≫ h ⟶ g ≫ h) = 𝟙 (g ≫ h) := by
      have := congrArg (FreeBicategory.lift (𝟭q A)).map₂
        (@Subsingleton.elim _ (FreeBicategory.locally_thin _ _)
          (stdFreeCompIso g.toPath h.toPath).inv (𝟙 _))
      exact this
    change η ▷ h = 𝟙 (f ≫ h) ≫
      (((FreeBicategory.lift (𝟭q A)).map₂ (stdFreeCompIso f.toPath h.toPath).hom :
          f ≫ h ⟶ f ≫ h) ≫ (η ▷ h ≫ g ◁ 𝟙 h) ≫
        ((FreeBicategory.lift (𝟭q A)).map₂ (stdFreeCompIso g.toPath h.toPath).inv :
          g ≫ h ⟶ g ≫ h)) ≫ 𝟙 (g ≫ h)
    rw [e₁, e₂, whiskerLeft_id]
    have key : η ▷ h =
        𝟙 (f ≫ h) ≫ (𝟙 (f ≫ h) ≫ (η ▷ h ≫ 𝟙 (g ≫ h)) ≫ 𝟙 (g ≫ h)) ≫ 𝟙 (g ≫ h) := by
      simp only [Category.id_comp, Category.comp_id]
    exact key
  map₂_associator f g h := by
    have e₁ : ((FreeBicategory.lift (𝟭q A)).map₂
        (stdFreeCompIso (f ≫ g).toPath h.toPath).hom : (f ≫ g) ≫ h ⟶ (f ≫ g) ≫ h) =
          𝟙 ((f ≫ g) ≫ h) := by
      have := congrArg (FreeBicategory.lift (𝟭q A)).map₂
        (@Subsingleton.elim _ (FreeBicategory.locally_thin _ _)
          (stdFreeCompIso (f ≫ g).toPath h.toPath).hom (𝟙 _))
      exact this
    have e₂ : ((FreeBicategory.lift (𝟭q A)).map₂
        (stdFreeCompIso (f.toPath.comp g.toPath) h.toPath).inv :
          (f ≫ g) ≫ h ⟶ (f ≫ g) ≫ h) = 𝟙 ((f ≫ g) ≫ h) := by
      have := congrArg (FreeBicategory.lift (𝟭q A)).map₂
        (@Subsingleton.elim _ (FreeBicategory.locally_thin _ _)
          (stdFreeCompIso (f.toPath.comp g.toPath) h.toPath).inv (𝟙 _))
      exact this
    have e₃ : ((FreeBicategory.lift (𝟭q A)).map₂
        (stdFreeCompIso f.toPath (g.toPath.comp h.toPath)).hom :
          (f ≫ g) ≫ h ⟶ f ≫ g ≫ h) = (α_ f g h).hom := by
      have := congrArg (FreeBicategory.lift (𝟭q A)).map₂
        (@Subsingleton.elim _ (FreeBicategory.locally_thin _ _)
          (stdFreeCompIso f.toPath (g.toPath.comp h.toPath)).hom
          (Bicategory.associator (B := FreeBicategory A) (FreeBicategory.Hom.of f)
            (FreeBicategory.Hom.of g) (FreeBicategory.Hom.of h)).hom)
      exact this
    have e₄ : ((FreeBicategory.lift (𝟭q A)).map₂
        (stdFreeCompIso f.toPath (g ≫ h).toPath).inv : f ≫ g ≫ h ⟶ f ≫ g ≫ h) =
          𝟙 (f ≫ g ≫ h) := by
      have := congrArg (FreeBicategory.lift (𝟭q A)).map₂
        (@Subsingleton.elim _ (FreeBicategory.locally_thin _ _)
          (stdFreeCompIso f.toPath (g ≫ h).toPath).inv (𝟙 _))
      exact this
    change (α_ f g h).hom = 𝟙 ((f ≫ g) ≫ h) ≫
      (((FreeBicategory.lift (𝟭q A)).map₂ (stdFreeCompIso (f ≫ g).toPath h.toPath).hom :
          (f ≫ g) ≫ h ⟶ (f ≫ g) ≫ h) ≫ (𝟙 (f ≫ g) ▷ h ≫ (f ≫ g) ◁ 𝟙 h) ≫
        ((FreeBicategory.lift (𝟭q A)).map₂
          (stdFreeCompIso (f.toPath.comp g.toPath) h.toPath).inv :
          (f ≫ g) ≫ h ⟶ (f ≫ g) ≫ h)) ≫ 𝟙 ((f ≫ g) ≫ h) ≫
      (((FreeBicategory.lift (𝟭q A)).map₂
          (stdFreeCompIso f.toPath (g.toPath.comp h.toPath)).hom :
          (f ≫ g) ≫ h ⟶ f ≫ g ≫ h) ≫ (𝟙 f ▷ (g ≫ h) ≫ f ◁ 𝟙 (g ≫ h)) ≫
        ((FreeBicategory.lift (𝟭q A)).map₂ (stdFreeCompIso f.toPath (g ≫ h).toPath).inv :
          f ≫ g ≫ h ⟶ f ≫ g ≫ h)) ≫ 𝟙 (f ≫ g ≫ h)
    rw [e₁, e₂, e₃, e₄, id_whiskerRight, whiskerLeft_id, id_whiskerRight, whiskerLeft_id]
    have key : (α_ f g h).hom = 𝟙 ((f ≫ g) ≫ h) ≫
        (𝟙 ((f ≫ g) ≫ h) ≫ (𝟙 ((f ≫ g) ≫ h) ≫ 𝟙 ((f ≫ g) ≫ h)) ≫ 𝟙 ((f ≫ g) ≫ h)) ≫
        𝟙 ((f ≫ g) ≫ h) ≫ ((α_ f g h).hom ≫ (𝟙 (f ≫ g ≫ h) ≫ 𝟙 (f ≫ g ≫ h)) ≫
          𝟙 (f ≫ g ≫ h)) ≫ 𝟙 (f ≫ g ≫ h) := by
      simp only [Category.id_comp, Category.comp_id]
    exact key
  map₂_left_unitor {a _} f := by
    have e₁ : ((FreeBicategory.lift (𝟭q A)).map₂
        (stdFreeCompIso (𝟙 a).toPath f.toPath).hom : 𝟙 a ≫ f ⟶ 𝟙 a ≫ f) = 𝟙 (𝟙 a ≫ f) := by
      have := congrArg (FreeBicategory.lift (𝟭q A)).map₂
        (@Subsingleton.elim _ (FreeBicategory.locally_thin _ _)
          (stdFreeCompIso (𝟙 a).toPath f.toPath).hom (𝟙 _))
      exact this
    have e₂ : ((FreeBicategory.lift (𝟭q A)).map₂
        (stdFreeCompIso Quiver.Path.nil f.toPath).inv : 𝟙 a ≫ f ⟶ f) = (λ_ f).hom := by
      have := congrArg (FreeBicategory.lift (𝟭q A)).map₂
        (@Subsingleton.elim _ (FreeBicategory.locally_thin _ _)
          (stdFreeCompIso Quiver.Path.nil f.toPath).inv
          (Bicategory.leftUnitor (B := FreeBicategory A) (FreeBicategory.Hom.of f)).hom)
      exact this
    change (λ_ f).hom = 𝟙 (𝟙 a ≫ f) ≫
      (((FreeBicategory.lift (𝟭q A)).map₂ (stdFreeCompIso (𝟙 a).toPath f.toPath).hom :
          𝟙 a ≫ f ⟶ 𝟙 a ≫ f) ≫ (𝟙 (𝟙 a) ▷ f ≫ 𝟙 a ◁ 𝟙 f) ≫
        ((FreeBicategory.lift (𝟭q A)).map₂ (stdFreeCompIso Quiver.Path.nil f.toPath).inv :
          𝟙 a ≫ f ⟶ f)) ≫ 𝟙 f
    rw [e₁, e₂, id_whiskerRight, whiskerLeft_id]
    have key : (λ_ f).hom =
        𝟙 (𝟙 a ≫ f) ≫ (𝟙 (𝟙 a ≫ f) ≫ (𝟙 (𝟙 a ≫ f) ≫ 𝟙 (𝟙 a ≫ f)) ≫ (λ_ f).hom) ≫ 𝟙 f := by
      simp only [Category.id_comp, Category.comp_id]
    exact key
  map₂_right_unitor {_ b} f := by
    have e₁ : ((FreeBicategory.lift (𝟭q A)).map₂
        (stdFreeCompIso f.toPath (𝟙 b).toPath).hom : f ≫ 𝟙 b ⟶ f ≫ 𝟙 b) = 𝟙 (f ≫ 𝟙 b) := by
      have := congrArg (FreeBicategory.lift (𝟭q A)).map₂
        (@Subsingleton.elim _ (FreeBicategory.locally_thin _ _)
          (stdFreeCompIso f.toPath (𝟙 b).toPath).hom (𝟙 _))
      exact this
    have e₂ : ((FreeBicategory.lift (𝟭q A)).map₂
        (stdFreeCompIso f.toPath Quiver.Path.nil).inv : f ≫ 𝟙 b ⟶ f) = (ρ_ f).hom := by
      have := congrArg (FreeBicategory.lift (𝟭q A)).map₂
        (@Subsingleton.elim _ (FreeBicategory.locally_thin _ _)
          (stdFreeCompIso f.toPath Quiver.Path.nil).inv
          (Bicategory.rightUnitor (B := FreeBicategory A) (FreeBicategory.Hom.of f)).hom)
      exact this
    change (ρ_ f).hom = 𝟙 (f ≫ 𝟙 b) ≫
      (((FreeBicategory.lift (𝟭q A)).map₂ (stdFreeCompIso f.toPath (𝟙 b).toPath).hom :
          f ≫ 𝟙 b ⟶ f ≫ 𝟙 b) ≫ (𝟙 f ▷ 𝟙 b ≫ f ◁ 𝟙 (𝟙 b)) ≫
        ((FreeBicategory.lift (𝟭q A)).map₂ (stdFreeCompIso f.toPath Quiver.Path.nil).inv :
          f ≫ 𝟙 b ⟶ f)) ≫ 𝟙 f
    rw [e₁, e₂, id_whiskerRight, whiskerLeft_id]
    have key : (ρ_ f).hom =
        𝟙 (f ≫ 𝟙 b) ≫ (𝟙 (f ≫ 𝟙 b) ≫ (𝟙 (f ≫ 𝟙 b) ≫ 𝟙 (f ≫ 𝟙 b)) ≫ (ρ_ f).hom) ≫ 𝟙 f := by
      simp only [Category.id_comp, Category.comp_id]
    exact key

end Strictification

end CategoryTheory.Bicategory
