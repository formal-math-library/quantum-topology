import Canon.CategoryTheory.Bicategory.Monoidal.GeneratingDatum

universe u

open CategoryTheory Bicategory

namespace CategoryTheory.Bicategory

/-- The datum of the source's unoriented bordism example: one generating object `a` and one
generating 1-cell, the right elbow `e : a ⊗ a → I`. -/
def MonoidalGeneratingDatum₁.elbow : MonoidalGeneratingDatum₁.{0} where
  gen₀ := Unit
  gen₁ := Unit
  src _ := .tensor (.of ()) (.of ())
  tgt _ := .unit

/-- The identity word `id_a` in the elbow datum. -/
def MonoidalGeneratingDatum₁.elbowId : elbow.BinarySentence (.of ()) (.of ()) :=
  .word (.id _)

/-- One generating object `a` and two generating loops `a → a`. -/
def MonoidalGeneratingDatum₁.twoLoops : MonoidalGeneratingDatum₁.{0} where
  gen₀ := Unit
  gen₁ := Bool
  src _ := .of ()
  tgt _ := .of ()

/-- Generating objects `Bool`, no generating 1-cells. -/
def MonoidalGeneratingDatum₁.bool₀ : MonoidalGeneratingDatum₁.{0} where
  gen₀ := Bool
  gen₁ := PEmpty
  src := PEmpty.elim
  tgt := PEmpty.elim

/-- The number of generator letters in a binary word. -/
def FreeMonoidalCategory.letters {G₀ : Type u} : FreeMonoidalCategory G₀ → ℕ
  | .of _ => 1
  | .unit => 0
  | .tensor X Y => letters X + letters Y

/-- The binary word `(⋯(I ⊗ I) ⊗ ⋯) ⊗ I` with `n` tensor signs. -/
def FreeMonoidalCategory.unitPow {G₀ : Type u} : ℕ → FreeMonoidalCategory G₀
  | 0 => .unit
  | n + 1 => .tensor (unitPow n) .unit

/-- The left depth of a binary word. -/
def FreeMonoidalCategory.leftDepth {G₀ : Type u} : FreeMonoidalCategory G₀ → ℕ
  | .tensor X _ => leftDepth X + 1
  | _ => 0

/-- The shape of a binary sentence in `G₁`: its syntax tree with sources, targets and labels
forgotten. -/
inductive MonoidalGeneratingDatum₁.SentenceShape
  | id | sym | symInv | gen
  | comp (g f : MonoidalGeneratingDatum₁.SentenceShape)
  | tensor (f g : MonoidalGeneratingDatum₁.SentenceShape)

/-- The shape of a binary sentence in `G₁`. -/
def MonoidalGeneratingDatum₁.BinarySentence.shape {G : MonoidalGeneratingDatum₁.{u}} :
    {X Y : FreeMonoidalCategory G.gen₀} → G.BinarySentence X Y → SentenceShape
  | _, _, .word (.id _) => .id
  | _, _, .word (.sym _) => .sym
  | _, _, .word (.symInv _) => .symInv
  | _, _, .word (.gen _) => .gen
  | _, _, .comp g f => .comp (shape g) (shape f)
  | _, _, .tensor f g => .tensor (shape f) (shape g)

/-- The number of non-composite sentences in a binary sentence in `G₂`. -/
def MonoidalGeneratingDatum.BinarySentence.length {G : MonoidalGeneratingDatum.{u}}
    {s t : Σ X Y : FreeMonoidalCategory G.trunc₁.gen₀, G.trunc₁.BinarySentence X Y} :
    G.BinarySentence s t → ℕ
  | .single _ => 1
  | .cons _ q => q.length + 1

/-- A 0-truncated generating datum is exactly a set: `gen₀` is a bijection onto `Type u`. -/
theorem MonoidalGeneratingDatum₀.gen₀_bijective :
    Function.Bijective MonoidalGeneratingDatum₀.gen₀.{u} :=
  ⟨fun ⟨_⟩ ⟨_⟩ h => congrArg MonoidalGeneratingDatum₀.mk h, fun T => ⟨⟨T⟩, rfl⟩⟩

/-- The empty 0-truncated datum has infinitely many binary words: `n ↦ (⋯(I ⊗ I) ⋯) ⊗ I` is
injective. -/
theorem MonoidalGeneratingDatum₀.injective_unitPow_empty :
    Function.Injective (FreeMonoidalCategory.unitPow :
      ℕ → FreeMonoidalCategory (⟨PEmpty⟩ : MonoidalGeneratingDatum₀.{u}).gen₀) := by
  have h : ∀ {G₀ : Type u} (n : ℕ),
      FreeMonoidalCategory.leftDepth (FreeMonoidalCategory.unitPow n : FreeMonoidalCategory G₀)
        = n := by
    intro G₀ n; induction n with
    | zero => rfl
    | succ n ih => simp only [FreeMonoidalCategory.unitPow, FreeMonoidalCategory.leftDepth, ih]
  exact fun m n hmn => by simpa only [h] using congrArg FreeMonoidalCategory.leftDepth hmn

/-- The right elbow of the source's example is a generating 1-cell `a ⊗ a → I`: sources and
targets of generating 1-cells are binary words, not generating objects. -/
theorem MonoidalGeneratingDatum₁.nonempty_binaryWord_elbow :
    Nonempty (elbow.BinaryWord (.tensor (.of ()) (.of ())) .unit) :=
  ⟨.gen ()⟩

/-- Two generating 1-cells with the same source and target are different binary words. -/
theorem MonoidalGeneratingDatum₁.binaryWord_gen_ne :
    (BinaryWord.gen (G := twoLoops) true) ≠ BinaryWord.gen false := by
  intro h; cases h

/-- Without generating 1-cells there is no binary word `a ⊗ b → b ⊗ a` for distinct generating
objects: `BW(G₁)` has no braiding symbol. -/
theorem MonoidalGeneratingDatum₁.isEmpty_binaryWord_braid :
    IsEmpty (bool₀.BinaryWord (.tensor (.of true) (.of false))
      (.tensor (.of false) (.of true))) := by
  suffices H : ∀ {X Y} (w : bool₀.BinaryWord X Y), X = .tensor (.of true) (.of false) →
      Y = .tensor (.of false) (.of true) → False from ⟨fun w => H w rfl rfl⟩
  intro X Y w hX hY
  cases w with
  | id => subst hX; cases hY
  | sym x => cases x <;> cases hX
  | symInv x => cases x <;> cases hY
  | gen f => exact PEmpty.elim f

/-- The formal inverse `l_X• : X → I ⊗ X` is a binary word, running opposite to `l_X`. -/
theorem MonoidalGeneratingDatum₁.nonempty_binaryWord_leftUnitor_inv
    (G : MonoidalGeneratingDatum₁.{u}) (X : FreeMonoidalCategory G.gen₀) :
    Nonempty (G.BinaryWord X (.tensor .unit X)) :=
  ⟨.symInv (.leftUnitor X)⟩

/-- Without generating 1-cells every binary sentence `X → Y` has as many generator letters in
`X` as in `Y`. -/
theorem MonoidalGeneratingDatum₁.letters_eq_of_binarySentence
    {X Y : FreeMonoidalCategory bool₀.gen₀} (s : bool₀.BinarySentence X Y) :
    FreeMonoidalCategory.letters X = FreeMonoidalCategory.letters Y := by
  induction s with
  | word w =>
    cases w with
    | id => rfl
    | sym x => cases x <;>
      simp only [FreeMonoidalCategory.letters, Nat.zero_add, Nat.add_zero, Nat.add_assoc]
    | symInv x => cases x <;>
      simp only [FreeMonoidalCategory.letters, Nat.zero_add, Nat.add_zero, Nat.add_assoc]
    | gen f => exact PEmpty.elim f
  | comp g f ihg ihf => omega
  | tensor f g ihf ihg => simp only [FreeMonoidalCategory.letters]; omega

/-- Without generating 1-cells there is no binary sentence `I → a`. -/
theorem MonoidalGeneratingDatum₁.isEmpty_binarySentence_unit_of :
    IsEmpty (bool₀.BinarySentence .unit (.of true)) :=
  ⟨fun s => by simpa [FreeMonoidalCategory.letters] using letters_eq_of_binarySentence s⟩

/-- Composition of binary sentences is formal, not strictly associative. -/
theorem MonoidalGeneratingDatum₁.comp_comp_ne (G : MonoidalGeneratingDatum₁.{u})
    (X : FreeMonoidalCategory G.gen₀) :
    ((BinarySentence.word (.id X)).comp (.word (.id X))).comp (.word (.id X)) ≠
      (BinarySentence.word (G := G) (.id X)).comp ((BinarySentence.word (.id X)).comp
        (.word (.id X))) := by
  intro h; cases h

/-- In the elbow datum, `(e) ∘ ((id_a ∘ id_a) ⊗ id_a)` is a binary sentence `a ⊗ a → I`
(applicative composition; tensor products of sentences), distinct from `e`. -/
theorem MonoidalGeneratingDatum₁.elbow_comp_tensor_ne :
    (BinarySentence.comp (.word (.gen ())) (.tensor (elbowId.comp elbowId) elbowId) :
      elbow.BinarySentence (.tensor (.of ()) (.of ())) .unit) ≠ .word (.gen ()) := by
  intro h; cases h

/-- Globularity: no generating 2-cell goes from `id_I : I → I` to `l_I : I ⊗ I → I`. -/
theorem MonoidalGeneratingDatum.not_exists_gen₂_src_ne :
    ¬ ∃ (G : MonoidalGeneratingDatum.{u}) (ζ : G.gen₂),
      G.src₂ ζ = ⟨.unit, .unit, .word (.id .unit)⟩ ∧
      G.tgt₂ ζ = ⟨.tensor .unit .unit, .unit, .word (.sym (.leftUnitor .unit))⟩ := by
  rintro ⟨G, ζ, h₁, h₂⟩
  have := G.src_src₂ ζ
  simp [h₁, h₂] at this

/-- Globularity: no generating 2-cell goes from `id_{I ⊗ I}` to `l_I : I ⊗ I → I`. -/
theorem MonoidalGeneratingDatum.not_exists_gen₂_tgt_ne :
    ¬ ∃ (G : MonoidalGeneratingDatum.{u}) (ζ : G.gen₂),
      G.src₂ ζ = ⟨.tensor .unit .unit, .tensor .unit .unit, .word (.id (.tensor .unit .unit))⟩ ∧
      G.tgt₂ ζ = ⟨.tensor .unit .unit, .unit, .word (.sym (.leftUnitor .unit))⟩ := by
  rintro ⟨G, ζ, h₁, h₂⟩
  have := G.tgt_src₂ ζ
  rw [h₁, h₂] at this
  cases this

/-- Every binary word in `G₂` goes between parallel binary sentences. -/
theorem MonoidalGeneratingDatum.BinaryWord.parallel {G : MonoidalGeneratingDatum.{u}}
    {s t : Σ X Y : FreeMonoidalCategory G.trunc₁.gen₀, G.trunc₁.BinarySentence X Y}
    (w : G.BinaryWord s t) : s.1 = t.1 ∧ s.2.1 = t.2.1 := by
  cases w with
  | gen ζ => exact ⟨G.src_src₂ ζ, G.tgt_src₂ ζ⟩
  | sym x => cases x <;> exact ⟨rfl, rfl⟩
  | symInv x => cases x <;> exact ⟨rfl, rfl⟩
  | unit x => exact ⟨rfl, rfl⟩
  | unitInv x => exact ⟨rfl, rfl⟩
  | counit x => exact ⟨rfl, rfl⟩
  | counitInv x => exact ⟨rfl, rfl⟩

/-- The interchange constraint `φ⊗ : (f ⊗ g) ∘ (f' ⊗ g') ⇒ (f ∘ f') ⊗ (g ∘ g')` of Table 5 is a
binary word in `G₂`. -/
theorem MonoidalGeneratingDatum.nonempty_binaryWord_tensorator (G : MonoidalGeneratingDatum.{u})
    {A B C X Y Z : FreeMonoidalCategory G.trunc₁.gen₀} (f : G.trunc₁.BinarySentence B C)
    (f' : G.trunc₁.BinarySentence A B) (g : G.trunc₁.BinarySentence Y Z)
    (g' : G.trunc₁.BinarySentence X Y) :
    Nonempty (G.BinaryWord ⟨_, _, (f.tensor g).comp (f'.tensor g')⟩
      ⟨_, _, (f.comp f').tensor (g.comp g')⟩) :=
  ⟨.sym (.tensorator f f' g g')⟩

/-- The formal inverse `(rᶜ_f)⁻¹ : f ⇒ f ∘ id_A` is a binary word in `G₂`. -/
theorem MonoidalGeneratingDatum.nonempty_binaryWord_rightUnit_inv (G : MonoidalGeneratingDatum.{u})
    {A B : FreeMonoidalCategory G.trunc₁.gen₀} (f : G.trunc₁.BinarySentence A B) :
    Nonempty (G.BinaryWord ⟨_, _, f⟩ ⟨_, _, f.comp (.word (.id A))⟩) :=
  ⟨.symInv (.rightUnit f)⟩

/-- A non-composite binary sentence in `G₂` goes between parallel binary sentences. -/
theorem MonoidalGeneratingDatum.BinarySentence.Atom.parallel {G : MonoidalGeneratingDatum.{u}}
    {s t : Σ X Y : FreeMonoidalCategory G.trunc₁.gen₀, G.trunc₁.BinarySentence X Y} :
    BinarySentence.Atom G s t → s.1 = t.1 ∧ s.2.1 = t.2.1
  | .word w => w.parallel
  | .hcomp _ _ => ⟨rfl, rfl⟩
  | .tensor _ _ => ⟨rfl, rfl⟩

/-- Globularity propagates: every binary sentence in `G₂` goes between parallel sentences. -/
theorem MonoidalGeneratingDatum.BinarySentence.parallel {G : MonoidalGeneratingDatum.{u}}
    {s t : Σ X Y : FreeMonoidalCategory G.trunc₁.gen₀, G.trunc₁.BinarySentence X Y} :
    G.BinarySentence s t → s.1 = t.1 ∧ s.2.1 = t.2.1
  | .single p => p.parallel
  | .cons p q => ⟨q.parallel.1.trans p.parallel.1, q.parallel.2.trans p.parallel.2⟩

/-- The composite of binary sentences in `G₂` is strictly associative (unbracketed strings). -/
theorem MonoidalGeneratingDatum.BinarySentence.vcomp_assoc {G : MonoidalGeneratingDatum.{u}}
    {q r s t : Σ X Y : FreeMonoidalCategory G.trunc₁.gen₀, G.trunc₁.BinarySentence X Y} :
    ∀ (p : G.BinarySentence s t) (p' : G.BinarySentence r s) (p'' : G.BinarySentence q r),
      (p.vcomp p').vcomp p'' = p.vcomp (p'.vcomp p'')
  | .single _, _, _ => by simp [vcomp]
  | .cons _ p, p', p'' => by simp [vcomp, vcomp_assoc p p' p'']

/-- The composite of a sequence of `m` and one of `n` non-composite sentences has `m + n`. -/
theorem MonoidalGeneratingDatum.BinarySentence.length_vcomp {G : MonoidalGeneratingDatum.{u}}
    {r s t : Σ X Y : FreeMonoidalCategory G.trunc₁.gen₀, G.trunc₁.BinarySentence X Y} :
    ∀ (p : G.BinarySentence s t) (q : G.BinarySentence r s),
      (p.vcomp q).length = p.length + q.length
  | .single _, q => by simp only [vcomp, length]; omega
  | .cons _ p, q => by simp only [vcomp, length, length_vcomp p q]; omega

/-- The tensor product of composites `(p ∘ q) ⊗ (r' ∘ r)` is a binary sentence in `G₂`, distinct
from the composite of tensor products `(p ⊗ r') ∘ (q ⊗ r)` (interchange is not strict). -/
theorem MonoidalGeneratingDatum.BinarySentence.tensor_vcomp_ne {G : MonoidalGeneratingDatum.{u}}
    {X Y X' Y' : FreeMonoidalCategory G.trunc₁.gen₀} {f f' f'' : G.trunc₁.BinarySentence X Y}
    {g g' g'' : G.trunc₁.BinarySentence X' Y'} (p : G.BinarySentence ⟨_, _, f'⟩ ⟨_, _, f''⟩)
    (q : G.BinarySentence ⟨_, _, f⟩ ⟨_, _, f'⟩) (r' : G.BinarySentence ⟨_, _, g'⟩ ⟨_, _, g''⟩)
    (r : G.BinarySentence ⟨_, _, g⟩ ⟨_, _, g'⟩) :
    single (.tensor (p.vcomp q) (r'.vcomp r)) ≠
      (single (.tensor p r')).vcomp (single (.tensor q r)) := by
  simp [vcomp]

/-- The generating objects `L, R` of `G_d`. -/
inductive DualPairGen₀
  | L | R
  deriving DecidableEq

/-- The generating 1-cells `e, c` of `G_d`. -/
inductive DualPairGen₁
  | e | c
  deriving DecidableEq

/-- The generating 2-cells `α, β, α⁻¹, β⁻¹` of `G_d`. -/
inductive DualPairGen₂
  | α | β | αInv | βInv
  deriving DecidableEq

/-- The 0-truncated generating datum of `G_d`: the two generating objects `L, R`.
See more: Pstrągowski, On dualizable objects in monoidal bicategories, Definition 2.9 (an instance of
Definition A.1). -/
def MonoidalGeneratingDatum₀.dualPair : MonoidalGeneratingDatum₀.{0} where
  gen₀ := DualPairGen₀

/-- The 1-truncated generating datum of `G_d`: objects `L, R`; 1-cells `e : L ⊗ R → I`,
`c : I → R ⊗ L`.
See more: Pstrągowski, On dualizable objects in monoidal bicategories, Definition 2.9 (an instance of
Definition A.2). -/
def MonoidalGeneratingDatum₁.dualPair : MonoidalGeneratingDatum₁.{0} where
  toMonoidalGeneratingDatum₀ := MonoidalGeneratingDatum₀.dualPair
  gen₁ := DualPairGen₁
  src
    | .e => .tensor (.of .L) (.of .R)
    | .c => .unit
  tgt
    | .e => .unit
    | .c => .tensor (.of .R) (.of .L)

namespace MonoidalGeneratingDatum₁

/-- The word `L` of `G_d`. -/
abbrev dualPairL : FreeMonoidalCategory dualPair.gen₀ := .of .L

/-- The word `R` of `G_d`. -/
abbrev dualPairR : FreeMonoidalCategory dualPair.gen₀ := .of .R

/-- The source of the cusp isomorphism `α`, a binary sentence `L → L` in `G₁`:
`l_L ∘ ((e ⊗ id_L) ∘ (a•_{L,R,L} ∘ ((id_L ⊗ c) ∘ r•_L)))`. -/
def dualPairCuspSrcL : dualPair.BinarySentence dualPairL dualPairL :=
  .comp (.word (.sym (.leftUnitor dualPairL)))
    (.comp (.tensor (.word (@BinaryWord.gen dualPair DualPairGen₁.e)) (.word (.id dualPairL)))
      (.comp (.word (.symInv (.associator dualPairL dualPairR dualPairL)))
        (.comp (.tensor (.word (.id dualPairL)) (.word (@BinaryWord.gen dualPair DualPairGen₁.c)))
          (.word (.symInv (.rightUnitor dualPairL))))))

/-- The source of the cusp isomorphism `β`, a binary sentence `R → R` in `G₁`:
`r_R ∘ ((id_R ⊗ e) ∘ (a_{R,L,R} ∘ ((c ⊗ id_R) ∘ l•_R)))`. -/
def dualPairCuspSrcR : dualPair.BinarySentence dualPairR dualPairR :=
  .comp (.word (.sym (.rightUnitor dualPairR)))
    (.comp (.tensor (.word (.id dualPairR)) (.word (@BinaryWord.gen dualPair DualPairGen₁.e)))
      (.comp (.word (.sym (.associator dualPairR dualPairL dualPairR)))
        (.comp (.tensor (.word (@BinaryWord.gen dualPair DualPairGen₁.c)) (.word (.id dualPairR)))
          (.word (.symInv (.leftUnitor dualPairR))))))

end MonoidalGeneratingDatum₁

/-- The free generating datum `G_d` of a dual pair: objects `L, R`; 1-cells `e, c`; 2-cells
`α : cuspSrcL ⇒ id_L`, `β : cuspSrcR ⇒ id_R` and `α⁻¹, β⁻¹` running opposite. Globularity holds
by computation in each of the four cases.
See more: Pstrągowski, On dualizable objects in monoidal bicategories, Definition 2.9 (an instance of
Definition A.3). -/
def MonoidalGeneratingDatum.dualPair : MonoidalGeneratingDatum.{0} where
  trunc₁ := MonoidalGeneratingDatum₁.dualPair
  gen₂ := DualPairGen₂
  src₂
    | .α => ⟨_, _, MonoidalGeneratingDatum₁.dualPairCuspSrcL⟩
    | .β => ⟨_, _, MonoidalGeneratingDatum₁.dualPairCuspSrcR⟩
    | .αInv => ⟨_, _, .word (.id MonoidalGeneratingDatum₁.dualPairL)⟩
    | .βInv => ⟨_, _, .word (.id MonoidalGeneratingDatum₁.dualPairR)⟩
  tgt₂
    | .α => ⟨_, _, .word (.id MonoidalGeneratingDatum₁.dualPairL)⟩
    | .β => ⟨_, _, .word (.id MonoidalGeneratingDatum₁.dualPairR)⟩
    | .αInv => ⟨_, _, MonoidalGeneratingDatum₁.dualPairCuspSrcL⟩
    | .βInv => ⟨_, _, MonoidalGeneratingDatum₁.dualPairCuspSrcR⟩
  src_src₂ ζ := by cases ζ <;> rfl
  tgt_src₂ ζ := by cases ζ <;> rfl

/-- The two generating objects of `G_d` are distinct binary words: the carrier is not a point. -/
theorem MonoidalGeneratingDatum₁.dualPairL_ne_dualPairR : dualPairL ≠ dualPairR := by
  intro h; cases h

/-- In `G_d` the evaluation `e : L ⊗ R → I` is a generating 1-cell whose source is a tensor
product of generating objects, as in the source's motivating example (App. A.1, p. 129). -/
theorem MonoidalGeneratingDatum₁.nonempty_binaryWord_dualPair_e :
    Nonempty (dualPair.BinaryWord (.tensor dualPairL dualPairR) .unit) :=
  ⟨@MonoidalGeneratingDatum₁.BinaryWord.gen MonoidalGeneratingDatum₁.dualPair DualPairGen₁.e⟩

/-- The cusp generator `α` of `G_d` is a binary word in `G₂` from the cusp composite to `id_L`. -/
theorem MonoidalGeneratingDatum.nonempty_binaryWord_dualPair_cusp :
    Nonempty (dualPair.BinaryWord ⟨_, _, MonoidalGeneratingDatum₁.dualPairCuspSrcL⟩
      ⟨_, _, .word (.id MonoidalGeneratingDatum₁.dualPairL)⟩) :=
  ⟨@MonoidalGeneratingDatum.BinaryWord.gen MonoidalGeneratingDatum.dualPair DualPairGen₂.α⟩

/-- The source of the cusp generator `α` in `G_d` is the cusp composite, by computation. -/
theorem MonoidalGeneratingDatum.dualPair_src₂_α :
    (MonoidalGeneratingDatum.dualPair.src₂ DualPairGen₂.α).2.2 =
      MonoidalGeneratingDatum₁.dualPairCuspSrcL :=
  rfl

/-- The cusp composite is not the identity sentence `id_L`: the cusp generator `α` of `G_d` is
not an identity 2-cell. -/
theorem MonoidalGeneratingDatum₁.dualPairCuspSrcL_ne_id :
    dualPairCuspSrcL ≠ .word (.id dualPairL) := by
  unfold dualPairCuspSrcL
  intro h; cases h

/-- Agreement of `BW(G₀)` with `FreeMonoidalCategory G₀`: the binary words in a 0-truncated datum
are generated freely by the three rules of the source (`I`; each `X ∈ G₀`; `X ⊗ Y` for words `X`,
`Y`). Every word arises from exactly one rule with exactly one set of arguments, and every
property closed under the three rules holds of every word (the inductive definition).
Catalogue: qt-def-binary-word-in-a-set-of-generating-objects. -/
theorem freeMonoidalCategory_agreement (G : MonoidalGeneratingDatum₀.{u}) :
    Function.Bijective (fun s : Unit ⊕ G.gen₀ ⊕
        (FreeMonoidalCategory G.gen₀ × FreeMonoidalCategory G.gen₀) =>
      Sum.elim (fun _ => (FreeMonoidalCategory.unit : FreeMonoidalCategory G.gen₀))
        (Sum.elim FreeMonoidalCategory.of (fun p => .tensor p.1 p.2)) s) ∧
    ∀ P : FreeMonoidalCategory G.gen₀ → Prop, P .unit → (∀ x, P (.of x)) →
      (∀ X Y, P X → P Y → P (.tensor X Y)) → ∀ X, P X := by
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · rintro (_ | x | ⟨X, Y⟩) (_ | x' | ⟨X', Y'⟩) h <;>
      simp only [Sum.elim_inl, Sum.elim_inr] at h <;> cases h <;> rfl
  · intro X
    cases X with
    | of x => exact ⟨.inr (.inl x), rfl⟩
    | unit => exact ⟨.inl (), rfl⟩
    | tensor X Y => exact ⟨.inr (.inr (X, Y)), rfl⟩
  · intro P h₀ h₁ h₂ X
    induction X with
    | of x => exact h₁ x
    | unit => exact h₀
    | tensor X Y hX hY => exact h₂ X Y hX hY

end CategoryTheory.Bicategory

namespace ComplementaryLemmas

open MonoidalGeneratingDatum

/-- Every constraint symbol of Tables 4–6 goes between parallel binary sentences. -/
theorem constraintSymbol_parallel {G : MonoidalGeneratingDatum₁.{u}}
    {s t : Σ X Y : FreeMonoidalCategory G.gen₀, G.BinarySentence X Y}
    (x : G.ConstraintSymbol s t) : s.1 = t.1 ∧ s.2.1 = t.2.1 := by
  cases x <;> exact ⟨rfl, rfl⟩

variable {G : MonoidalGeneratingDatum.{u}}

/-- `μ_x` and `ε_x` run back: for every symbol `x : X → Y` of Table 3 there are binary words
`x• ∘ x ⇒ id_X` and `id_Y ⇒ x ∘ x•`. -/
theorem nonempty_binaryWord_unit_counit_inv {X Y : FreeMonoidalCategory G.trunc₁.gen₀}
    (x : G.trunc₁.Symbol X Y) :
    Nonempty (G.BinaryWord
      ⟨_, _, (MonoidalGeneratingDatum₁.BinarySentence.word (.symInv x)).comp (.word (.sym x))⟩
      ⟨_, _, .word (.id X)⟩) ∧
    Nonempty (G.BinaryWord ⟨_, _, .word (.id Y)⟩
      ⟨_, _, (MonoidalGeneratingDatum₁.BinarySentence.word (.sym x)).comp (.word (.symInv x))⟩) :=
  ⟨⟨.unitInv x⟩, ⟨.counitInv x⟩⟩

/-- Without generating 2-cells every binary word `s ⇒ t` in `G₂` has a partner `t ⇒ s`. -/
theorem nonempty_binaryWord_symm [IsEmpty G.gen₂]
    {s t : Σ X Y : FreeMonoidalCategory G.trunc₁.gen₀, G.trunc₁.BinarySentence X Y}
    (w : G.BinaryWord s t) : Nonempty (G.BinaryWord t s) := by
  cases w with
  | unit x => exact ⟨.unitInv x⟩
  | unitInv x => exact ⟨.unit x⟩
  | counit x => exact ⟨.counitInv x⟩
  | counitInv x => exact ⟨.counit x⟩
  | sym x => exact ⟨.symInv x⟩
  | symInv x => exact ⟨.sym x⟩
  | gen ζ => exact isEmptyElim ζ

mutual
/-- Without generating 2-cells every non-composite binary sentence `s ⇒ t` in `G₂` has a partner
`t ⇒ s`. -/
theorem nonempty_atom_symm [IsEmpty G.gen₂]
    {s t : Σ X Y : FreeMonoidalCategory G.trunc₁.gen₀, G.trunc₁.BinarySentence X Y} :
    BinarySentence.Atom G s t → Nonempty (BinarySentence.Atom G t s)
  | .word w => (nonempty_binaryWord_symm w).map .word
  | .hcomp β α => (nonempty_binarySentence_symm β).elim fun β' =>
      (nonempty_binarySentence_symm α).map fun α' => .hcomp β' α'
  | .tensor u v => (nonempty_binarySentence_symm u).elim fun u' =>
      (nonempty_binarySentence_symm v).map fun v' => .tensor u' v'

/-- Without generating 2-cells every 2-cell of the free monoidal bicategory runs back: a binary
sentence `s ⇒ t` in `G₂` has a partner `t ⇒ s`. -/
theorem nonempty_binarySentence_symm [IsEmpty G.gen₂]
    {s t : Σ X Y : FreeMonoidalCategory G.trunc₁.gen₀, G.trunc₁.BinarySentence X Y} :
    G.BinarySentence s t → Nonempty (G.BinarySentence t s)
  | .single p => (nonempty_atom_symm p).map .single
  | .cons p q => (nonempty_atom_symm p).elim fun p' =>
      (nonempty_binarySentence_symm q).map fun q' => q'.vcomp (.single p')
end

end ComplementaryLemmas
