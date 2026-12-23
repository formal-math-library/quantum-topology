import Canon.CategoryTheory.Bicategory.Monoidal.Quasistrict

namespace CategoryTheory.Bicategory

open QuasistrictComputad₁

/-- The 1-computad `(∅, X)`: no generating 1-morphisms. -/
def emptyComputad (X : Type) : QuasistrictComputad₁.{0} := ⟨X, fun _ _ => PEmpty⟩

/-- The 1-computad on `G₀ = {x}` with one generator, a birth `f : ∅ → x`. -/
def birthComputad : QuasistrictComputad₁.{0} := ⟨Unit, fun a b => PLift (a = [] ∧ b = [()])⟩

/-- The 1-computad on `G₀ = {x}` with two generators `∅ → ∅`, told apart by a `Bool`. -/
def scalarComputad : QuasistrictComputad₁.{0} :=
  ⟨Unit, fun a b => PLift (a = [] ∧ b = []) × Bool⟩

/-- The `Bool` labels of the generators of a decomposition in `scalarComputad`, in order. -/
def scalarGens {a b : List scalarComputad.gen₀} : scalarComputad.Path a b → List Bool
  | .nil _ => []
  | .cons _ f p => Prod.snd f :: scalarGens p

/-- Sources may be the empty word: there is a 1-computad with a generator `∅ → x x`.
Catalogue: qt-def-quasistrict-symmetric-monoidal-1-computad. -/
theorem QuasistrictComputad₁.exists_gen_from_nil :
    ∃ (G : QuasistrictComputad₁.{0}) (x : G.gen₀), Nonempty (G.gen₁ [] [x, x]) :=
  ⟨⟨Unit, fun a b => PLift (a = [] ∧ b = [(), ()])⟩, (), ⟨⟨rfl, rfl⟩⟩⟩

/-- Sources are ordered words, not multisets: a generator `x y → ∅` need not be one `y x → ∅`.
Catalogue: qt-def-quasistrict-symmetric-monoidal-1-computad. -/
theorem QuasistrictComputad₁.exists_gen_not_swapped :
    ∃ (G : QuasistrictComputad₁.{0}) (x y : G.gen₀),
      Nonempty (G.gen₁ [x, y] []) ∧ IsEmpty (G.gen₁ [y, x] []) :=
  ⟨⟨Bool, fun a b => PLift (a = [true, false] ∧ b = [])⟩, true, false, ⟨⟨rfl, rfl⟩⟩,
    ⟨fun h => absurd h.down.1 (by decide)⟩⟩

/-- Generators are data and not a relation between words: a 1-computad may have two different
generators with the same source and the same target (here two scalars `∅ → ∅`). -/
theorem QuasistrictComputad₁.exists_gen_ne :
    ∃ (G : QuasistrictComputad₁.{0}) (a b : List G.gen₀) (f g : G.gen₁ a b), f ≠ g :=
  ⟨scalarComputad, [], [], (⟨⟨rfl, rfl⟩⟩, true), (⟨⟨rfl, rfl⟩⟩, false),
    fun h => Bool.noConfusion (congrArg Prod.snd h)⟩

/-- Source and target are independent words: a generator may change the length (`x → x x`) and
may have the empty word as its target (`x → ∅`). -/
theorem QuasistrictComputad₁.exists_gen_length_ne :
    ∃ (G : QuasistrictComputad₁.{0}) (x : G.gen₀),
      Nonempty (G.gen₁ [x] [x, x]) ∧ Nonempty (G.gen₁ [x] []) :=
  ⟨⟨Unit, fun a _ => PLift (a = [()])⟩, (), ⟨⟨rfl⟩⟩, ⟨⟨rfl⟩⟩⟩

/-- The 1-computad in the form of the source: a set `G₀`, a set `G₁`, and the two functions
`s`, `t` giving every `g` in `G₁` its source and target words. The generators from `a` to `b`
are the `g` with `s g = a` and `t g = b`. -/
def QuasistrictComputad₁.ofSourceTarget {G₀ G₁ : Type} (s t : G₁ → List G₀) :
    QuasistrictComputad₁.{0} :=
  ⟨G₀, fun a b => {g : G₁ // s g = a ∧ t g = b}⟩

/-- The generators of `ofSourceTarget s t`, taken over all pairs of words, are the set `G₁`. -/
def QuasistrictComputad₁.sigmaGenEquiv {G₀ G₁ : Type} (s t : G₁ → List G₀) :
    (Σ a b, (QuasistrictComputad₁.ofSourceTarget s t).gen₁ a b) ≃ G₁ where
  toFun x := x.2.2.1
  invFun g := ⟨s g, t g, g, rfl, rfl⟩
  left_inv := by rintro ⟨a, b, g, rfl, rfl⟩; rfl
  right_inv _ := rfl

/-- Under `sigmaGenEquiv` the two indices of a generator are its source `s g` and its target
`t g`: the triple `(G₀, G₁, (s, t))` of the source is given back. -/
theorem QuasistrictComputad₁.source_target_sigmaGenEquiv {G₀ G₁ : Type} (s t : G₁ → List G₀)
    (x : Σ a b, (QuasistrictComputad₁.ofSourceTarget s t).gen₁ a b) :
    s (QuasistrictComputad₁.sigmaGenEquiv s t x) = x.1 ∧
      t (QuasistrictComputad₁.sigmaGenEquiv s t x) = x.2.1 :=
  x.2.2.2

/-- Every 1-computad has the form of the source: with `G₁` the set of all its generators and
`s`, `t` the two indices, the generators from `a` to `b` are those with source `a` and target
`b`. -/
theorem QuasistrictComputad₁.bijective_gen_sigma (G : QuasistrictComputad₁.{0})
    (a b : List G.gen₀) :
    Function.Bijective (fun g : G.gen₁ a b =>
      (⟨⟨a, b, g⟩, rfl, rfl⟩ : {x : Σ a b, G.gen₁ a b // x.1 = a ∧ x.2.1 = b})) := by
  refine ⟨fun g g' h => ?_, ?_⟩
  · have h' := congrArg Subtype.val h
    exact eq_of_heq (Sigma.mk.inj (eq_of_heq (Sigma.mk.inj h').2)).2
  · rintro ⟨⟨a', b', g⟩, rfl, rfl⟩
    exact ⟨g, rfl⟩

/-- Lemma 2.83 on 1-morphisms: in Fqs(∅, {x}) the identity and the symmetry of `x x` differ.
Catalogue: qt-con-free-symmetric-monoidal-bicategory-on-a-presentation. -/
theorem QuasistrictComputad₁.hom₁_id_ne_braid :
    (Quot.mk _ (.nil (WordPerm.id [(), ()])) : (emptyComputad Unit).Hom₁ [(), ()] [(), ()]) ≠
      Quot.mk _ (.nil (WordPerm.braid [()] [()])) := by
  intro h
  have := congrArg (Quot.lift (fun p : (emptyComputad Unit).Path [(), ()] [(), ()] =>
      (Path.rec (motive := fun a b _ => Fin b.length → Fin a.length) (fun α => α.toEquiv)
        (fun _ f _ _ => PEmpty.elim f) p) ⟨0, by decide⟩)
    (fun p q h => by
      cases h with
      | slide _ f _ _ => exact PEmpty.elim f
      | cons _ f _ => exact PEmpty.elim f)) h
  revert this
  decide

/-- Morphisms of ΣG₀ preserve letters: with no generators there is no 1-morphism `x ⟶ y`, `x ≠ y`.
Catalogue: qt-con-free-symmetric-monoidal-bicategory-on-a-presentation. -/
theorem QuasistrictComputad₁.isEmpty_hom₁_of_ne :
    IsEmpty ((emptyComputad Bool).Hom₁ [true] [false]) := by
  refine ⟨fun q => ?_⟩
  induction q using Quot.ind with
  | mk p =>
    cases p with
    | nil α =>
      have h := α.get_eq ⟨0, by decide⟩
      have h1 : α.toEquiv ⟨0, by decide⟩ = ⟨0, by decide⟩ :=
        Fin.ext (Nat.lt_one_iff.mp (α.toEquiv ⟨0, by decide⟩).isLt)
      rw [h1] at h
      exact Bool.false_ne_true h
    | cons _ f _ => exact PEmpty.elim f

/-- Cor. 2.85, 'if': `(β_{x,x} ⊗ id_x) ∘ (id_{xx} ⊗ f) = (id_{xx} ⊗ f) ∘ β_{x,x}`
for a birth `f : ∅ → x`.
Catalogue: qt-con-free-symmetric-monoidal-bicategory-on-a-presentation. -/
theorem QuasistrictComputad₁.hom₁_slide_birth :
    (Quot.mk _ (.cons (u := [(), ()]) (s := []) (t := [()]) (WordPerm.id [(), ()])
        (⟨⟨rfl, rfl⟩⟩ : birthComputad.gen₁ [] [()])
        (.nil ((WordPerm.braid [()] [()]).tensor (WordPerm.id [()])))) :
        birthComputad.Hom₁ [(), ()] [(), (), ()]) =
      Quot.mk _ (.cons (u := [(), ()]) (s := []) (t := [()])
        ((WordPerm.braid [()] [()]).tensor (WordPerm.id []))
        (⟨⟨rfl, rfl⟩⟩ : birthComputad.gen₁ [] [()]) (.nil (WordPerm.id _))) :=
  Quot.sound (Slide.slide (G := birthComputad) (u := [(), ()]) (v := [(), ()]) (s := []) (t := [()])
    (WordPerm.id [(), ()])
    (⟨⟨rfl, rfl⟩⟩ : birthComputad.gen₁ [] [()]) (WordPerm.braid [()] [()]) (.nil (WordPerm.id _)))

/-- Cor. 2.85, 'only if', for `φ⊗_{(f,id),(id,g)}`: its source (`g` first) and target (`f` first)
are different 1-morphisms when `f ≠ g`.
Catalogue: qt-con-free-symmetric-monoidal-bicategory-on-a-presentation. -/
theorem QuasistrictComputad₁.interchangerSrc_ne_tgt :
    (Quot.mk _ (interchangerSrc [] ((⟨⟨rfl, rfl⟩⟩, true) : scalarComputad.gen₁ [] [])
        ((⟨⟨rfl, rfl⟩⟩, false) : scalarComputad.gen₁ [] [])) : scalarComputad.Hom₁ _ _) ≠
      Quot.mk _ (interchangerTgt [] ((⟨⟨rfl, rfl⟩⟩, true) : scalarComputad.gen₁ [] [])
        ((⟨⟨rfl, rfl⟩⟩, false) : scalarComputad.gen₁ [] [])) := by
  intro h
  have key : ∀ {a b} (p q : scalarComputad.Path a b), Slide p q → scalarGens p = scalarGens q := by
    intro a b p q h
    induction h with
    | slide α f φ r => cases r <;> rfl
    | cons α f _ ih => exact congrArg (Prod.snd f :: ·) ih
  have := congrArg (Quot.lift scalarGens key) h
  exact absurd (List.cons.inj this).1 (by decide)

/-- The generating 1-morphisms of a dual pair: evaluation `x y → ∅`, coevaluation `∅ → y x`. -/
inductive DualGen₁ : List Bool → List Bool → Type
  | ev : DualGen₁ [true, false] []
  | coev : DualGen₁ [] [false, true]

/-- The 1-computad `({ev, coev}, {x, y})` of a dual pair. -/
def dualComputad : QuasistrictComputad₁.{0} := ⟨Bool, DualGen₁⟩

/-- The dual pair has a generator from `a` to `b` exactly for `(a, b) = (x y, ∅)`, the
evaluation, and `(a, b) = (∅, y x)`, the coevaluation. -/
theorem dualComputad_nonempty_gen₁_iff (a b : List Bool) :
    Nonempty (dualComputad.gen₁ a b) ↔
      (a = [true, false] ∧ b = []) ∨ (a = [] ∧ b = [false, true]) := by
  constructor
  · rintro ⟨g⟩
    cases g with
    | ev => exact Or.inl ⟨rfl, rfl⟩
    | coev => exact Or.inr ⟨rfl, rfl⟩
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · exact ⟨DualGen₁.ev⟩
    · exact ⟨DualGen₁.coev⟩

/-- The dual pair has at most one generator between two given words: `G₁ = {ev, coev}`. -/
theorem dualComputad_subsingleton_gen₁ (a b : List Bool) :
    Subsingleton (dualComputad.gen₁ a b) :=
  ⟨fun f g => by cases f <;> cases g <;> rfl⟩

/-- The dual pair in the form of the source: `G₀ = {x, y}`, `G₁ = {ev, coev}` with
`s(ev) = x y`, `t(ev) = ∅`, `s(coev) = ∅`, `t(coev) = y x` (`ev` is `true`, `x` is `true`)
has generators between the same pairs of words as `dualComputad`. -/
theorem dualComputad_nonempty_gen₁_iff_ofSourceTarget (a b : List Bool) :
    Nonempty (dualComputad.gen₁ a b) ↔
      Nonempty ((QuasistrictComputad₁.ofSourceTarget (G₀ := Bool) (G₁ := Bool)
        (fun g => if g then [true, false] else [])
        (fun g => if g then [] else [false, true])).gen₁ a b) := by
  rw [dualComputad_nonempty_gen₁_iff]
  constructor
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · exact ⟨⟨true, rfl, rfl⟩⟩
    · exact ⟨⟨false, rfl, rfl⟩⟩
  · rintro ⟨⟨g, rfl, rfl⟩⟩
    cases g
    · exact Or.inr ⟨rfl, rfl⟩
    · exact Or.inl ⟨rfl, rfl⟩

/-- The zigzag `x → x y x → x`: `id_x ⊗ coev`, then `ev ⊗ id_x` (brought to the right by a
permutation of ΣG₀). -/
def dualZig : dualComputad.Path [true] [true] :=
  .cons (u := [true]) (s := []) (t := [false, true]) (WordPerm.id [true]) DualGen₁.coev
    (.cons (u := [true]) (s := [true, false]) (t := []) (WordPerm.braid [true, false] [true])
      DualGen₁.ev (.nil (WordPerm.id [true])))

/-- The zigzag `y → y y x → y`: `id_y ⊗ coev`, then, after moving the first `y` behind the new
`y x`, `id_y ⊗ ev`, which thus pairs that `y` with the `x` of `coev`. -/
def dualZag : dualComputad.Path [false] [false] :=
  .cons (u := [false]) (s := []) (t := [false, true]) (WordPerm.id [false]) DualGen₁.coev
    (.cons (u := [false]) (s := [true, false]) (t := [])
      (WordPerm.braid [false] [false, true]) DualGen₁.ev
      (.nil (WordPerm.id [false])))

/-- The generating 2-morphisms of a coherent dual pair: the cusps `zig ⇒ id_x`, `zag ⇒ id_y` and
their inverses. -/
inductive DualGen₂ : {a b : List Bool} → dualComputad.Path a b → dualComputad.Path a b → Type
  | cuspX : DualGen₂ dualZig (.nil (WordPerm.id [true]))
  | cuspXInv : DualGen₂ (.nil (WordPerm.id [true])) dualZig
  | cuspY : DualGen₂ dualZag (.nil (WordPerm.id [false]))
  | cuspYInv : DualGen₂ (.nil (WordPerm.id [false])) dualZag

/-- The quasistrict symmetric monoidal 2-computad of a coherent dual pair. -/
def dualPairComputad : QuasistrictComputad₂ where
  toQuasistrictComputad₁ := dualComputad
  gen₂ := DualGen₂

/-- The number of generating 1-morphisms in a decomposition; sliding does not change it. -/
def genCount {G : QuasistrictComputad₁.{0}} {a b : List G.gen₀} : G.Path a b → ℕ
  | .nil _ => 0
  | .cons _ _ p => genCount p + 1

/-- Precomposing with a morphism of ΣG₀ adds no generator. -/
theorem genCount_precomp {G : QuasistrictComputad₁.{0}} {a a' b : List G.gen₀}
    (σ : WordPerm a' a) (p : G.Path a b) : genCount (p.precomp σ) = genCount p := by
  cases p <;> rfl

/-- The cusp 2-cells of `dualPairComputad` are not endomorphisms: the zigzag `x → x` is a
1-morphism of Fqs different from the identity of `x`, and a cusp goes between the two.
Catalogue: qt-con-free-symmetric-monoidal-bicategory-on-a-presentation. -/
theorem QuasistrictComputad₂.dualPair_cusp_ne :
    Nonempty (dualPairComputad.gen₂ dualZig (.nil (WordPerm.id [true]))) ∧
      (Quot.mk _ dualZig : dualPairComputad.Hom₁ [true] [true]) ≠
        Quot.mk _ (.nil (WordPerm.id [true])) := by
  refine ⟨⟨DualGen₂.cuspX⟩, fun h => ?_⟩
  have key : ∀ {a b} (p q : dualComputad.Path a b), Slide p q → genCount p = genCount q := by
    intro a b p q h
    induction h with
    | slide α f φ r => simp [genCount, genCount_precomp]
    | cons α f _ ih => simp [genCount, ih]
  have := congrArg (Quot.lift genCount key) h
  exact Nat.succ_ne_zero _ this

/-- The cusp `zag ⇒ id_y`, tensored with `id_x` on the left, is a generated 2-morphism of Fqs. -/
example : Nonempty (dualPairComputad.Cell₂
    (Quot.mk _ ((dualZag : dualPairComputad.Path [false] [false]).tensorLeft [true]))
    (Quot.mk _ ((.nil (WordPerm.id [false]) : dualPairComputad.Path _ _).tensorLeft [true]))) :=
  ⟨QuasistrictComputad₂.Cell₂.gen (P := dualPairComputad) [true] DualGen₂.cuspY⟩

/-- The symmetry `β_{x,y} : x y → y x` of ΣG₀ on `G₀ = {x, y}`: the pair `(x y, (1 2))`. -/
def dualSwap : WordPerm [true, false] [false, true] := WordPerm.braid [true] [false]

/-- `β_{x,y}` is not an identity of ΣG₀: position `0` of `y x` carries position `1` of `x y`. -/
theorem dualSwap_toEquiv_zero : dualSwap.toEquiv ⟨0, by decide⟩ = ⟨1, by decide⟩ := by decide

/-- `β_{y,x} ∘ β_{x,y} = id_{x y}` on positions: the symmetry of ΣG₀ is an involution. -/
theorem dualSwap_comp_braid_toEquiv :
    ∀ i, (dualSwap.comp (WordPerm.braid [false] [true])).toEquiv i = i := by decide

/-- `id_u ⊗ α` for a generating 2-morphism `α ∈ G₂` of the dual pair, as a generated 2-morphism
of Fqs(G_d). -/
def dualCell (u : List Bool) {a b : List Bool} {p q : dualPairComputad.Path a b}
    (α : dualPairComputad.gen₂ p q) :
    dualPairComputad.Cell₂ (Quot.mk _ (p.tensorLeft u)) (Quot.mk _ (q.tensorLeft u)) :=
  QuasistrictComputad₂.Cell₂.gen (P := dualPairComputad) u α

/-- The relations `R_d` of a dual pair (Pstrągowski, Def. 2.9): `α, α⁻¹` and `β, β⁻¹` are inverse
to each other, in every left whiskering `id_u ⊗ -`. -/
inductive DualRel : {a b : List Bool} → {f g : dualPairComputad.Hom₁ a b} →
    dualPairComputad.Cell₂ f g → dualPairComputad.Cell₂ f g → Prop
  | cuspX_inv (u : List Bool) :
      DualRel (.vcomp (dualCell u DualGen₂.cuspX) (dualCell u DualGen₂.cuspXInv)) (.id _)
  | cuspXInv_inv (u : List Bool) :
      DualRel (.vcomp (dualCell u DualGen₂.cuspXInv) (dualCell u DualGen₂.cuspX)) (.id _)
  | cuspY_inv (u : List Bool) :
      DualRel (.vcomp (dualCell u DualGen₂.cuspY) (dualCell u DualGen₂.cuspYInv)) (.id _)
  | cuspYInv_inv (u : List Bool) :
      DualRel (.vcomp (dualCell u DualGen₂.cuspYInv) (dualCell u DualGen₂.cuspY)) (.id _)

/-- The quasistrict symmetric monoidal 3-computad `(R_d, G_d)` of a dual pair: `dualPairComputad`
with the relations `DualRel` (Pstrągowski, Def. 2.9, the datum of `F_d`). -/
def dualPairComputad₃ : QuasistrictComputad₃ where
  toComputad₂ := dualPairComputad
  rel := DualRel

/-- `R_d` is not vacuous: it relates `cuspX⁻¹ ∘ cuspX` (whiskered by `id_y`) to an identity, and
these are two different generated 2-morphisms of Fqs(G_d).
Catalogue: qt-con-free-symmetric-monoidal-bicategory-on-a-presentation. -/
theorem QuasistrictComputad₃.dualPair_rel_cuspX_inv :
    dualPairComputad₃.rel
        (.vcomp (dualCell [false] DualGen₂.cuspX) (dualCell [false] DualGen₂.cuspXInv)) (.id _) ∧
      QuasistrictComputad₂.Cell₂.vcomp
          (dualCell [false] DualGen₂.cuspX) (dualCell [false] DualGen₂.cuspXInv) ≠ .id _ :=
  ⟨DualRel.cuspX_inv [false], fun h => by cases h⟩

/-- The positions `σ(0), …, σ(n - 1)` of a morphism `σ : a ⟶ b` of ΣG₀ (position `i` of `b`
carries the letter at position `σ i` of `a`). -/
def permPositions {α : Type} {a b : List α} (σ : WordPerm a b) : List ℕ :=
  List.ofFn fun i => (σ.toEquiv i).val

/-- The positions of the first morphism of ΣG₀ in a decomposition (`α` in `nil α` and in
`cons α f p`). -/
def headPositions {G : QuasistrictComputad₁.{0}} {a b : List G.gen₀} : G.Path a b → List ℕ
  | .nil α => permPositions α
  | .cons α _ _ => permPositions α

/-- The evaluation `ev : x y → ∅` as a decomposition with one generator. -/
def dualEvPath : dualComputad.Path [true, false] [] :=
  .cons (u := []) (s := [true, false]) (t := []) (WordPerm.id [true, false]) DualGen₁.ev
    (.nil (WordPerm.id []))

/-- The coevaluation `coev : ∅ → y x` as a decomposition with one generator. -/
def dualCoevPath : dualComputad.Path [] [false, true] :=
  .cons (u := []) (s := []) (t := [false, true]) (WordPerm.id []) DualGen₁.coev
    (.nil (WordPerm.id [false, true]))

/-- `ofEq` along `(x x) y = x (x y)` is the identity relabelling `[0, 1, 2]` (not the
letter-preserving swap of the two `x`); the true value of `ofEq` is always the identity of ΣG₀,
so this value coincides with the identity fallback.
Catalogue: qt-con-free-symmetric-monoidal-bicategory-on-a-presentation. -/
theorem ofEq_append_assoc_positions :
    permPositions (WordPerm.ofEq (List.append_assoc [true] [true] [false])) = [0, 1, 2] := by
  decide

/-- Catalogue: qt-con-free-symmetric-monoidal-bicategory-on-a-presentation. -/
theorem tensor_braid_braid_positions :
    permPositions
        (WordPerm.tensor (WordPerm.braid [true] [false]) (WordPerm.braid [true] [false])) =
      [1, 0, 3, 2] := by
  decide

/-- Catalogue: qt-con-free-symmetric-monoidal-bicategory-on-a-presentation. -/
theorem reassocBraid_positions :
    permPositions (WordPerm.reassocBraid [true] [false] [true]) = [0, 2, 1] := by
  decide

/-- Catalogue: qt-con-free-symmetric-monoidal-bicategory-on-a-presentation. -/
theorem precomp_braid_ev :
    headPositions (Path.precomp (WordPerm.braid [false] [true]) dualEvPath) = [1, 0] ∧
      genCount (Path.precomp (WordPerm.braid [false] [true]) dualEvPath) = 1 := by
  decide

/-- Concatenating `ev` and `coev` gives a decomposition with two generators, and concatenating
the bare swap `β_{y,x}` with `ev` absorbs the swap as the first step `[1, 0]`.
Catalogue: qt-con-free-symmetric-monoidal-bicategory-on-a-presentation. -/
theorem append_ev_coev :
    genCount (Path.append dualEvPath dualCoevPath) = 2 ∧
      headPositions (Path.append
        (.nil (WordPerm.braid [false] [true]) : dualComputad.Path [false, true] [true, false])
        dualEvPath) = [1, 0] := by
  decide

/-- `id_y ⊗ β_{x,y}` as a decomposition `y x y → y y x` starts with positions `[0, 2, 1]`, and
`id_y ⊗ ev` keeps its one generator: the identity fallback and a dropped generator are ruled out.
Catalogue: qt-con-free-symmetric-monoidal-bicategory-on-a-presentation. -/
theorem tensorLeft_braid_positions :
    headPositions (Path.tensorLeft [false]
        (.nil (WordPerm.braid [true] [false]) : dualComputad.Path [true, false] [false, true])) =
      [0, 2, 1] ∧ genCount (Path.tensorLeft [false] dualEvPath) = 1 := by
  decide

/-- Sliding is a congruence for concatenation on the right factor. -/
theorem slide_append_left {G : QuasistrictComputad₁} {a b c : List G.gen₀} (p : G.Path a b)
    (q q' : G.Path b c) (h : Slide q q') : Slide (p.append q) (p.append q') := by
  induction p with
  | nil α => cases h with
    | slide β f φ r => exact .slide (α.comp β) f φ r
    | cons β f h => exact .cons (α.comp β) f h
  | cons α f p ih => exact .cons α f (ih q q' h)

/-- Sliding is a congruence for concatenation on the left factor. -/
theorem slide_append_right {G : QuasistrictComputad₁} {a b c : List G.gen₀} (p p' : G.Path a b)
    (q : G.Path b c) (h : Slide p p') : Slide (p.append q) (p'.append q) := by
  induction h with
  | slide α f φ r =>
    have e : ∀ {x y z w} (σ : WordPerm x y) (r : G.Path y z) (q : G.Path z w),
        (r.precomp σ).append q = (r.append q).precomp σ := by
      intro _ _ _ _ σ r q; cases r with
      | nil β => cases q <;> rfl
      | cons β g r => rfl
    simp only [Path.append]; rw [e]; exact .slide α f φ (r.append q)
  | cons α f _ ih => exact .cons α f (ih q)

/-- Horizontal composition of 1-morphisms of Fqs(G₁, G₀) is, in each variable, Mathlib's
`Quot.map` of concatenation of decompositions: `[p] ∘ -` is `Quot.map (p.append ·)` and
`- ∘ [q]` is `Quot.map (·.append q)`.
Catalogue: qt-con-free-symmetric-monoidal-bicategory-on-a-presentation. -/
theorem hom₁_comp_eq_quot_map {G : QuasistrictComputad₁} {a b c : List G.gen₀}
    (p : G.Path a b) (q : G.Path b c) :
    (Hom₁.comp (Quot.mk _ p : G.Hom₁ a b) : G.Hom₁ b c → G.Hom₁ a c) =
        Quot.map (Path.append p) (fun ⦃_ _⦄ h => slide_append_left p _ _ h) ∧
      (fun x : G.Hom₁ a b => Hom₁.comp x (Quot.mk _ q : G.Hom₁ b c)) =
        Quot.map (fun p' => Path.append p' q) (fun ⦃_ _⦄ h => slide_append_right _ _ q h) := by
  refine ⟨funext fun x => ?_, funext fun x => ?_⟩ <;>
    induction x using Quot.ind <;> rfl

/-- In `a ++ b` the left positions come first and are not shifted, and the right positions are
shifted by the length of `a`. -/
theorem splitEquiv_symm_val {α : Type} (a b : List α) :
    (∀ i : Fin a.length, ((WordPerm.splitEquiv a b).symm (.inl i)).val = i) ∧
      ∀ j : Fin b.length, ((WordPerm.splitEquiv a b).symm (.inr j)).val = a.length + j :=
  ⟨fun _ => rfl, fun _ => rfl⟩

/-- Reading positions back: position `2` of `[x, y] ++ [z]` is position `0` of the right word and
position `1` is position `1` of the left word. -/
theorem splitEquiv_values :
    WordPerm.splitEquiv [0, 1] [2] ⟨2, by decide⟩ = .inr ⟨0, by decide⟩ ∧
      WordPerm.splitEquiv [0, 1] [2] ⟨1, by decide⟩ = .inl ⟨1, by decide⟩ := by
  decide

/-- The bijection given to `ofSplit` runs from the target to the source: exchanging the two summands
of `[x, x] ++ [y] ⟶ [y] ++ [x, x]` gives the positions `[2, 0, 1]`, not `[1, 2, 0]`. -/
theorem ofSplit_positions :
    permPositions (WordPerm.ofSplit (a := [true, true]) (b := [false]) (c := [false])
      (d := [true, true]) (Equiv.sumComm _ _) (by rintro (i | i) <;> rfl)) = [2, 0, 1] := by
  decide

/-- A bijection that does not exchange the summands gives the identity of the concatenation. -/
theorem ofSplit_refl {α : Type} (a b : List α) :
    WordPerm.ofSplit (Equiv.refl (Fin a.length ⊕ Fin b.length)) (fun _ => rfl) =
      WordPerm.id (a ++ b) := by
  unfold WordPerm.ofSplit WordPerm.id
  congr 1
  exact Equiv.ext fun i => (WordPerm.splitEquiv a b).symm_apply_apply i

section Laws

open QuasistrictComputad₁

variable {α : Type}

/-- A morphism of ΣG₀ is determined by its permutation. -/
theorem wordPerm_eq_of_toEquiv_eq {a b : List α} {σ τ : WordPerm a b}
    (h : σ.toEquiv = τ.toEquiv) : σ = τ := by
  cases σ; cases τ; cases h; rfl

/-- Composition in ΣG₀ has the identities as units on both sides and is associative. -/
theorem wordPerm_category {a b c d : List α} (σ : WordPerm a b) (τ : WordPerm b c)
    (ρ : WordPerm c d) :
    (WordPerm.id a).comp σ = σ ∧ σ.comp (WordPerm.id b) = σ ∧
      (σ.comp τ).comp ρ = σ.comp (τ.comp ρ) :=
  ⟨wordPerm_eq_of_toEquiv_eq rfl, wordPerm_eq_of_toEquiv_eq rfl, wordPerm_eq_of_toEquiv_eq rfl⟩

/-- ΣG₀ is a groupoid: the inverse permutation gives the inverse morphism. -/
theorem wordPerm_exists_inverse {a b : List α} (σ : WordPerm a b) :
    ∃ τ : WordPerm b a, σ.comp τ = WordPerm.id a ∧ τ.comp σ = WordPerm.id b :=
  ⟨⟨σ.toEquiv.symm, fun i => by simpa using (σ.get_eq (σ.toEquiv.symm i)).symm⟩,
    wordPerm_eq_of_toEquiv_eq (Equiv.symm_trans_self _),
    wordPerm_eq_of_toEquiv_eq (Equiv.self_trans_symm _)⟩

/-- The morphisms out of a word `a` of length `n` are the pairs `(a, σ)` of the source: for every
permutation `σ` of its positions there is exactly one word `b` with a morphism `a ⟶ b` by `σ`,
the word `a_{σ(1)} ⋯ a_{σ(n)}`, and only one morphism to it by `σ`. -/
theorem wordPerm_existsUnique_of_perm (a : List α) (σ : Equiv.Perm (Fin a.length)) :
    ∃! x : Σ b, WordPerm a b, x.1 = List.ofFn (fun i => a.get (σ i)) ∧
      ∀ i : Fin x.1.length, ∀ j : Fin a.length, i.val = j.val →
        x.2.toEquiv i = σ j := by
  refine ⟨⟨List.ofFn fun i => a.get (σ i), ⟨(finCongr (by simp)).trans σ, fun i => ?_⟩⟩,
    ⟨rfl, fun i j h => ?_⟩, ?_⟩
  · simp [finCongr, Fin.cast]
  · exact congrArg σ (Fin.ext h)
  · rintro ⟨b, τ⟩ ⟨rfl, hτ⟩
    refine Sigma.ext rfl (heq_of_eq (wordPerm_eq_of_toEquiv_eq (Equiv.ext fun i => ?_)))
    exact hτ i ⟨i.val, by simpa using i.isLt⟩ rfl

/-- Every morphism out of `a` is one of the pairs: its target is `a` read along its positions. -/
theorem wordPerm_target_eq {a b : List α} (σ : WordPerm a b) :
    b = List.ofFn (fun i => a.get (σ.toEquiv i)) := by
  refine List.ext_getElem (by simp) fun n h₁ h₂ => ?_
  simpa using σ.get_eq ⟨n, h₁⟩

/-- Composition composes permutations, in diagrammatic order: on positions `σ.comp τ` is
`σ ∘ τ`. -/
theorem comp_positions {a b c : List α} (σ : WordPerm a b) (τ : WordPerm b c)
    (i : Fin c.length) : (σ.comp τ).toEquiv i = σ.toEquiv (τ.toEquiv i) := rfl

/-- Two symmetries of three equal letters that do not commute: their composites in the two orders
have the positions `[1, 2, 0]` and `[2, 0, 1]`. -/
theorem comp_braid_noncomm_positions :
    permPositions (((WordPerm.braid [true] [true]).tensor (WordPerm.id [true])).comp
        ((WordPerm.id [true]).tensor (WordPerm.braid [true] [true]))) = [1, 2, 0] ∧
      permPositions (((WordPerm.id [true]).tensor (WordPerm.braid [true] [true])).comp
        ((WordPerm.braid [true] [true]).tensor (WordPerm.id [true]))) = [2, 0, 1] := by
  decide

/-- The identity of a word with repeated letters fixes every position. -/
theorem id_positions : permPositions (WordPerm.id [true, true, false]) = [0, 1, 2] := by
  decide

/-- The identity along an equality of words keeps every position. -/
theorem ofEq_toEquiv_val {a b : List α} (h : a = b) (i : Fin b.length) :
    ((WordPerm.ofEq h).toEquiv i).val = i.val := by
  subst h; rfl

/-- `ofEq` is functorial: it sends reflexivity to the identity and transitivity to composition. -/
theorem ofEq_rfl_trans {a b c : List α} (h : a = b) (h' : b = c) :
    WordPerm.ofEq (rfl : a = a) = WordPerm.id a ∧
      (WordPerm.ofEq h).comp (WordPerm.ofEq h') = WordPerm.ofEq (h.trans h') := by
  subst h; subst h'; exact ⟨rfl, wordPerm_eq_of_toEquiv_eq rfl⟩

/-- Positions of a morphism given on split positions. -/
theorem ofSplit_apply {a b c d : List α}
    (e : Fin c.length ⊕ Fin d.length ≃ Fin a.length ⊕ Fin b.length)
    (h : ∀ x, Sum.elim c.get d.get x = Sum.elim a.get b.get (e x))
    (x : Fin c.length ⊕ Fin d.length) :
    (WordPerm.ofSplit e h).toEquiv ((WordPerm.splitEquiv c d).symm x) =
      (WordPerm.splitEquiv a b).symm (e x) := by
  simp [WordPerm.ofSplit]

/-- Composing two morphisms given on split positions composes the bijections. -/
theorem ofSplit_comp {a b c d p q : List α}
    (e : Fin c.length ⊕ Fin d.length ≃ Fin a.length ⊕ Fin b.length)
    (h : ∀ x, Sum.elim c.get d.get x = Sum.elim a.get b.get (e x))
    (e' : Fin p.length ⊕ Fin q.length ≃ Fin c.length ⊕ Fin d.length)
    (h' : ∀ x, Sum.elim p.get q.get x = Sum.elim c.get d.get (e' x)) :
    (WordPerm.ofSplit e h).comp (WordPerm.ofSplit e' h') =
      WordPerm.ofSplit (e'.trans e) (fun x => (h' x).trans (h _)) := by
  refine wordPerm_eq_of_toEquiv_eq (Equiv.ext fun i => ?_)
  simp [WordPerm.comp, WordPerm.ofSplit]

/-- The tensor product is a functor of two variables: it preserves identities and satisfies the
interchange law. -/
theorem tensor_functor {a b c d p q : List α} (σ : WordPerm a c) (τ : WordPerm b d)
    (σ' : WordPerm c p) (τ' : WordPerm d q) :
    (WordPerm.id a).tensor (WordPerm.id b) = WordPerm.id (a ++ b) ∧
      (σ.tensor τ).comp (σ'.tensor τ') = (σ.comp σ').tensor (τ.comp τ') := by
  refine ⟨wordPerm_eq_of_toEquiv_eq (Equiv.ext fun i => ?_), ?_⟩
  · obtain ⟨x, rfl⟩ := (WordPerm.splitEquiv a b).symm.surjective i
    rcases x with x | x <;> simp [WordPerm.tensor, WordPerm.ofSplit, WordPerm.id]
  · rw [WordPerm.tensor, WordPerm.tensor, ofSplit_comp]
    refine wordPerm_eq_of_toEquiv_eq (Equiv.ext fun i => ?_)
    obtain ⟨x, rfl⟩ := (WordPerm.splitEquiv p q).symm.surjective i
    rcases x with x | x <;> simp [WordPerm.tensor, WordPerm.ofSplit, WordPerm.comp]

/-- The block sum acts on the left block by the first permutation and on the right block by the
second, shifted by the length of the left source. -/
theorem tensor_positions {a b c d : List α} (σ : WordPerm a c) (τ : WordPerm b d) :
    (∀ i : Fin c.length, ((σ.tensor τ).toEquiv ((WordPerm.splitEquiv c d).symm (.inl i))).val =
        (σ.toEquiv i).val) ∧
      ∀ j : Fin d.length, ((σ.tensor τ).toEquiv ((WordPerm.splitEquiv c d).symm (.inr j))).val =
        a.length + (τ.toEquiv j).val := by
  constructor <;> intro i <;>
    simp [WordPerm.tensor, ofSplit_apply, (splitEquiv_symm_val a b).1,
      (splitEquiv_symm_val a b).2]

/-- The tensor product is strictly associative. -/
theorem tensor_assoc {a b c a' b' c' : List α} (σ : WordPerm a a') (τ : WordPerm b b')
    (ρ : WordPerm c c') :
    (σ.tensor τ).tensor ρ =
      (WordPerm.ofEq (List.append_assoc a b c)).comp
        ((σ.tensor (τ.tensor ρ)).comp (WordPerm.ofEq (List.append_assoc a' b' c').symm)) := by
  refine wordPerm_eq_of_toEquiv_eq (Equiv.ext fun i => ?_)
  apply Fin.ext
  rw [comp_positions, comp_positions, ofEq_toEquiv_val]
  obtain ⟨x | r, rfl⟩ := (WordPerm.splitEquiv (a' ++ b') c').symm.surjective i
  · obtain ⟨p | q, rfl⟩ := (WordPerm.splitEquiv a' b').symm.surjective x
    · have e : (WordPerm.ofEq (List.append_assoc a' b' c').symm).toEquiv
          ((WordPerm.splitEquiv (a' ++ b') c').symm
            (.inl ((WordPerm.splitEquiv a' b').symm (.inl p)))) =
          (WordPerm.splitEquiv a' (b' ++ c')).symm (.inl p) := by
        apply Fin.ext
        simp [ofEq_toEquiv_val, splitEquiv_symm_val]
      rw [e, (tensor_positions _ _).1, (tensor_positions _ _).1, (tensor_positions _ _).1]
    · have e : (WordPerm.ofEq (List.append_assoc a' b' c').symm).toEquiv
          ((WordPerm.splitEquiv (a' ++ b') c').symm
            (.inl ((WordPerm.splitEquiv a' b').symm (.inr q)))) =
          (WordPerm.splitEquiv a' (b' ++ c')).symm
            (.inr ((WordPerm.splitEquiv b' c').symm (.inl q))) := by
        apply Fin.ext
        simp [ofEq_toEquiv_val, splitEquiv_symm_val]
      rw [e, (tensor_positions _ _).1, (tensor_positions _ _).2, (tensor_positions _ _).2,
        (tensor_positions _ _).1]
  · have e : (WordPerm.ofEq (List.append_assoc a' b' c').symm).toEquiv
        ((WordPerm.splitEquiv (a' ++ b') c').symm (.inr r)) =
        (WordPerm.splitEquiv a' (b' ++ c')).symm
          (.inr ((WordPerm.splitEquiv b' c').symm (.inr r))) := by
      apply Fin.ext
      simp [ofEq_toEquiv_val, splitEquiv_symm_val, Nat.add_assoc]
    rw [e, (tensor_positions _ _).2, (tensor_positions _ _).2, (tensor_positions _ _).2]
    simp [Nat.add_assoc]

/-- The empty word is a strict unit for the tensor product. -/
theorem tensor_unit {a b : List α} (σ : WordPerm a b) :
    (WordPerm.id []).tensor σ = σ ∧
      σ.tensor (WordPerm.id []) =
        (WordPerm.ofEq (List.append_nil a)).comp
          (σ.comp (WordPerm.ofEq (List.append_nil b).symm)) := by
  constructor <;> refine wordPerm_eq_of_toEquiv_eq (Equiv.ext fun i => Fin.ext ?_)
  · obtain ⟨x | r, rfl⟩ := (WordPerm.splitEquiv [] b).symm.surjective i
    · exact x.elim0
    · rw [(tensor_positions _ _).2]
      have e : (WordPerm.splitEquiv ([] : List α) b).symm (.inr r) = r :=
        Fin.ext (by simp [(splitEquiv_symm_val ([] : List α) b).2])
      simp [e]
  · obtain ⟨x | r, rfl⟩ := (WordPerm.splitEquiv b []).symm.surjective i
    · rw [(tensor_positions _ _).1, comp_positions, comp_positions, ofEq_toEquiv_val]
      exact congrArg (fun j => (σ.toEquiv j).val)
        (Fin.ext (by simp [ofEq_toEquiv_val, (splitEquiv_symm_val b ([] : List α)).1]))
    · exact r.elim0

/-- The braiding sends the positions of `b`, which come first in the target, behind those of
`a`, and keeps the order inside each block. -/
theorem braid_positions (a b : List α) :
    (∀ j : Fin b.length,
        ((WordPerm.braid a b).toEquiv ((WordPerm.splitEquiv b a).symm (.inl j))).val =
          a.length + j.val) ∧
      ∀ i : Fin a.length,
        ((WordPerm.braid a b).toEquiv ((WordPerm.splitEquiv b a).symm (.inr i))).val = i.val := by
  constructor <;> intro i <;>
    simp [WordPerm.braid, ofSplit_apply, (splitEquiv_symm_val a b).1,
      (splitEquiv_symm_val a b).2]

/-- The braiding is natural, and its inverse is the braiding of the two words exchanged. -/
theorem braid_natural_symmetric {a b c d : List α} (σ : WordPerm a c) (τ : WordPerm b d) :
    (σ.tensor τ).comp (WordPerm.braid c d) = (WordPerm.braid a b).comp (τ.tensor σ) ∧
      (WordPerm.braid a b).comp (WordPerm.braid b a) = WordPerm.id (a ++ b) := by
  constructor <;> refine wordPerm_eq_of_toEquiv_eq (Equiv.ext fun i => ?_)
  · obtain ⟨x, rfl⟩ := (WordPerm.splitEquiv d c).symm.surjective i
    rcases x with x | x <;>
      simp [WordPerm.braid, WordPerm.tensor, WordPerm.ofSplit, WordPerm.comp]
  · obtain ⟨x, rfl⟩ := (WordPerm.splitEquiv a b).symm.surjective i
    rcases x with x | x <;> simp [WordPerm.braid, WordPerm.ofSplit, WordPerm.comp, WordPerm.id]

/-- The hexagon on three different letters: `β_{x,yz}` is `β_{x,y} ⊗ id` followed by
`id ⊗ β_{x,z}`. -/
theorem braid_hexagon_positions :
    permPositions (WordPerm.braid [0] [1, 2]) =
      permPositions (((WordPerm.braid [0] [1]).tensor (WordPerm.id [2])).comp
        ((WordPerm.id [1]).tensor (WordPerm.braid [0] [2]))) ∧
      permPositions (WordPerm.braid [0] [1, 2]) = [1, 2, 0] := by
  decide

end Laws

section NormalForms

open QuasistrictComputad₁

variable {G : QuasistrictComputad₁.{0}}

/-- The generators of a decomposition with their source and target words, in their order. -/
def pathGens {a b : List G.gen₀} : G.Path a b → List (Σ s t, G.gen₁ s t)
  | .nil _ => []
  | .cons (s := s) (t := t) _ f p => ⟨s, t, f⟩ :: pathGens p

/-- Precomposing leaves the generators alone. -/
theorem pathGens_precomp {a a' b : List G.gen₀} (σ : WordPerm a' a) (p : G.Path a b) :
    pathGens (p.precomp σ) = pathGens p := by
  cases p <;> rfl

/-- Precomposition is an action of ΣG₀ on decompositions. -/
theorem precomp_id_comp {a a' a'' b : List G.gen₀} (σ : WordPerm a'' a') (τ : WordPerm a' a)
    (p : G.Path a b) :
    p.precomp (WordPerm.id a) = p ∧ (p.precomp τ).precomp σ = p.precomp (σ.comp τ) := by
  cases p <;> refine ⟨?_, ?_⟩ <;> simp only [Path.precomp] <;> congr 1

/-- Precomposing a decomposition with no generator composes the two morphisms of ΣG₀. -/
theorem precomp_nil {a a' b : List G.gen₀} (σ : WordPerm a' a) (τ : WordPerm a b) :
    (Path.nil τ : G.Path a b).precomp σ = .nil (σ.comp τ) := rfl

/-- Precomposition commutes with concatenation. -/
theorem precomp_append {x y z w : List G.gen₀} (σ : WordPerm x y) (r : G.Path y z)
    (q : G.Path z w) : (r.precomp σ).append q = (r.append q).precomp σ := by
  cases r with
  | nil β => exact ((precomp_id_comp σ β q).2).symm
  | cons β g r => rfl

/-- Concatenation of decompositions has the identity permutations as units and is associative,
and the generators of a concatenation are those of the first factor, then those of the second. -/
theorem append_category {a b c d : List G.gen₀} (p : G.Path a b) (q : G.Path b c)
    (r : G.Path c d) :
    (Path.nil (WordPerm.id a)).append p = p ∧ p.append (Path.nil (WordPerm.id b)) = p ∧
      (p.append q).append r = p.append (q.append r) ∧
      pathGens (p.append q) = pathGens p ++ pathGens q := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact (precomp_id_comp (WordPerm.id a) (WordPerm.id a) p).1
  · induction p with
    | nil α => exact congrArg Path.nil (wordPerm_eq_of_toEquiv_eq rfl)
    | cons α f p ih => exact congrArg (Path.cons α f) (ih q)
  · induction p with
    | nil α => exact precomp_append α q r
    | cons α f p ih => exact congrArg (Path.cons α f) (ih q)
  · induction p with
    | nil α => exact pathGens_precomp α q
    | cons α f p ih => simp [Path.append, pathGens, ih q]

/-- A slide keeps the generators and their order: the decompositions of one 1-morphism have the
same generators in the same order, as Corollary 2.85 asserts. -/
theorem slide_pathGens {a b : List G.gen₀} {p q : G.Path a b} (h : Slide p q) :
    pathGens p = pathGens q := by
  induction h with
  | slide α f φ p => simp [pathGens, pathGens_precomp]
  | cons α f _ ih => simp [pathGens, ih]

/-- Horizontal composition of 1-morphisms is associative, with the identity permutations as
units. -/
theorem hom₁_comp_category {a b c d : List G.gen₀} (f : G.Hom₁ a b) (g : G.Hom₁ b c)
    (h : G.Hom₁ c d) :
    (f.comp g).comp h = f.comp (g.comp h) ∧
      Hom₁.comp (Quot.mk _ (Path.nil (WordPerm.id a)) : G.Hom₁ a a) f = f ∧
      f.comp (Quot.mk _ (Path.nil (WordPerm.id b)) : G.Hom₁ b b) = f := by
  induction f using Quot.ind with | mk p => ?_
  induction g using Quot.ind with | mk q => ?_
  induction h using Quot.ind with | mk r => ?_
  exact ⟨congrArg (Quot.mk _) (append_category p q r).2.2.1,
    congrArg (Quot.mk _) (append_category p q r).1,
    congrArg (Quot.mk _) (append_category p q r).2.1⟩

/-- Lemma 2.83 on 1-morphisms: without generating 1-morphisms the 1-morphisms of Fqs are exactly
the morphisms of ΣG₀. -/
theorem hom₁_bijective_of_isEmpty (hG : ∀ s t, IsEmpty (G.gen₁ s t)) (a b : List G.gen₀) :
    Function.Bijective (fun σ : WordPerm a b => (Quot.mk _ (Path.nil σ) : G.Hom₁ a b)) := by
  let val : G.Path a b → WordPerm a b := fun p =>
    match p with
    | .nil σ => σ
    | .cons _ f _ => (hG _ _).elim f
  have key : ∀ p q : G.Path a b, Slide p q → val p = val q := fun p q h => by
    cases h with
    | slide _ f _ _ => exact (hG _ _).elim f
    | cons _ f _ => exact (hG _ _).elim f
  refine ⟨fun σ τ h => congrArg (Quot.lift val key) h, fun x => ?_⟩
  induction x using Quot.ind with
  | mk p =>
    cases p with
    | nil σ => exact ⟨σ, rfl⟩
    | cons _ f _ => exact (hG _ _).elim f

/-- In particular the 1-morphisms of Fqs(G₀) are the morphisms of ΣG₀. -/
theorem hom₁_emptyComputad_bijective (X : Type) (a b : List X) :
    Function.Bijective (fun σ : WordPerm a b =>
      (Quot.mk _ (Path.nil σ) : (emptyComputad X).Hom₁ a b)) :=
  hom₁_bijective_of_isEmpty (G := emptyComputad X) (fun _ _ => inferInstanceAs (IsEmpty PEmpty))
    a b

/-- A generator with an identity on its right, `f ⊗ id_x`, has the decomposition of Lemma 2.84:
`id_x ⊗ f` between two braidings. Tensoring it with `id_w` keeps its single generator. -/
theorem right_whiskered_generator (w x : List G.gen₀) {s t : List G.gen₀} (f : G.gen₁ s t) :
    ∃ p : G.Path (s ++ x) (t ++ x), pathGens p = [⟨s, t, f⟩] ∧
      pathGens (p.tensorLeft w) = [⟨s, t, f⟩] :=
  ⟨.cons (WordPerm.braid s x) f (.nil (WordPerm.braid x t)), rfl, rfl⟩

/-- Tensoring on the left by `id_w` commutes with the identification of decompositions without
generators: `id_w ⊗ α` is the tensor product of ΣG₀. -/
theorem tensorLeft_nil (w : List G.gen₀) {a b : List G.gen₀} (σ : WordPerm a b) :
    (Path.nil σ : G.Path a b).tensorLeft w = .nil ((WordPerm.id w).tensor σ) := rfl

/-- Tensoring a decomposition on the left keeps its generators and their order. -/
theorem pathGens_tensorLeft (w : List G.gen₀) : ∀ {a b : List G.gen₀} (p : G.Path a b),
    pathGens (p.tensorLeft w) = pathGens p
  | _, _, .nil _ => rfl
  | _, _, .cons α f p => by simp [Path.tensorLeft, pathGens, pathGens_precomp,
      pathGens_tensorLeft w p]

/-- Tensoring on the left with `id_w` commutes with precomposition. -/
theorem tensorLeft_precomp (w : List G.gen₀) {a a' b : List G.gen₀} (σ : WordPerm a' a)
    (p : G.Path a b) :
    (p.precomp σ).tensorLeft w = (p.tensorLeft w).precomp ((WordPerm.id w).tensor σ) := by
  have key : ∀ {c : List G.gen₀} (α : WordPerm a c),
      (WordPerm.id w).tensor (σ.comp α) =
        ((WordPerm.id w).tensor σ).comp ((WordPerm.id w).tensor α) := fun α => by
    have idid : (WordPerm.id w).comp (WordPerm.id w) = WordPerm.id w :=
      wordPerm_eq_of_toEquiv_eq (Equiv.ext fun _ => rfl)
    rw [(tensor_functor (WordPerm.id w) σ (WordPerm.id w) α).2, idid]
  cases p with
  | nil α => simp only [Path.precomp, Path.tensorLeft, key]
  | cons α f p =>
    simp only [Path.precomp, Path.tensorLeft, key]
    congr 1

/-- Tensoring with the identity of the empty word changes nothing. -/
theorem tensorLeft_empty : ∀ {a b : List G.gen₀} (p : G.Path a b), p.tensorLeft [] = p
  | _, _, .nil α => congrArg Path.nil (tensor_unit α).1
  | _, _, .cons α f p => by
    simp only [Path.tensorLeft, tensorLeft_empty p, (tensor_unit α).1]
    congr 1
    exact (precomp_id_comp (WordPerm.id _) (WordPerm.id _) p).1

/-- Tensoring on the left with `id_w` preserves horizontal composition. -/
theorem tensorLeft_append (w : List G.gen₀) : ∀ {a b c : List G.gen₀} (p : G.Path a b)
    (q : G.Path b c), (p.append q).tensorLeft w = (p.tensorLeft w).append (q.tensorLeft w)
  | _, _, _, .nil α, q => tensorLeft_precomp w α q
  | _, _, _, .cons α f p, q => by
    simp only [Path.append, Path.tensorLeft, tensorLeft_append w p q, precomp_append]

/-- Tensoring on the left with `id_w` respects slides, so it is defined on 1-morphisms. -/
theorem tensorLeft_slide (w : List G.gen₀) {a b : List G.gen₀} {p q : G.Path a b}
    (h : Slide p q) : Slide (p.tensorLeft w) (q.tensorLeft w) := by
  induction h with
  | @slide a b u v s t α f φ p =>
    have cancel : ∀ {x y : List G.gen₀} (h : x = y) (h' : y = x) (i : Fin x.length),
        (WordPerm.ofEq h).toEquiv ((WordPerm.ofEq h').toEquiv i) = i := by
      intro x y h h' i; subst h; rfl
    have pre : (WordPerm.ofEq (List.append_assoc w u t)).comp
        ((WordPerm.id w).tensor (φ.tensor (WordPerm.id t))) =
        (((WordPerm.id w).tensor φ).tensor (WordPerm.id t)).comp
          (WordPerm.ofEq (List.append_assoc w v t)) := by
      rw [tensor_assoc]
      refine wordPerm_eq_of_toEquiv_eq (Equiv.ext fun i => Fin.ext ?_)
      simp [WordPerm.comp, cancel]
    have first : ((WordPerm.id w).tensor (α.comp (φ.tensor (WordPerm.id s)))).comp
          (WordPerm.ofEq (List.append_assoc w v s).symm) =
        (((WordPerm.id w).tensor α).comp (WordPerm.ofEq (List.append_assoc w u s).symm)).comp
          (((WordPerm.id w).tensor φ).tensor (WordPerm.id s)) := by
      have idid : (WordPerm.id w).comp (WordPerm.id w) = WordPerm.id w :=
        wordPerm_eq_of_toEquiv_eq (Equiv.ext fun _ => rfl)
      have two : (WordPerm.id w).tensor (α.comp (φ.tensor (WordPerm.id s))) =
          ((WordPerm.id w).tensor α).comp ((WordPerm.id w).tensor (φ.tensor (WordPerm.id s))) := by
        rw [(tensor_functor (WordPerm.id w) α (WordPerm.id w) (φ.tensor (WordPerm.id s))).2, idid]
      rw [tensor_assoc, two]
      refine wordPerm_eq_of_toEquiv_eq (Equiv.ext fun i => Fin.ext ?_)
      simp [WordPerm.comp, cancel]
    rw [Path.tensorLeft, Path.tensorLeft, tensorLeft_precomp, (precomp_id_comp _ _ _).2, pre,
      ← (precomp_id_comp _ _ _).2, first]
    exact .slide _ f _ _
  | cons α f _ ih =>
    exact .cons _ f (by
      have e : ∀ {x y z : List G.gen₀} (σ : WordPerm x y) {r r' : G.Path y z},
          Slide r r' → Slide (r.precomp σ) (r'.precomp σ) := by
        intro _ _ _ σ r r' hr
        cases hr with
        | slide β g ψ r => exact .slide (σ.comp β) g ψ r
        | cons β g hr => exact .cons (σ.comp β) g hr
      exact e _ ih)

/-- The interchanger has `g`, then `f` in its source and `f`, then `g` in its target. -/
theorem interchanger_pathGens (u : List G.gen₀) {a a' b b' : List G.gen₀} (f : G.gen₁ a a')
    (g : G.gen₁ b b') :
    pathGens (interchangerSrc u f g) = [⟨b, b', g⟩, ⟨a, a', f⟩] ∧
      pathGens (interchangerTgt u f g) = [⟨a, a', f⟩, ⟨b, b', g⟩] :=
  ⟨rfl, rfl⟩

/-- The positions of all the permutations in a decomposition, in their order. -/
def allPositions {a b : List G.gen₀} : G.Path a b → List (List ℕ)
  | .nil α => [permPositions α]
  | .cons α _ p => permPositions α :: allPositions p

/-- The strands at the interchanger of two scalars with one strand `u` beside them, and of the
evaluation with the coevaluation: in the target `ev` first meets its two strands as they are,
and the strands of the result are sorted back at the end. -/
theorem interchangerTgt_positions :
    allPositions (interchangerTgt (G := dualComputad) [true] DualGen₁.ev DualGen₁.coev) =
      [[0, 1, 2], [0], [0, 1, 2]] ∧
    allPositions (interchangerTgt (G := dualComputad) [] DualGen₁.ev DualGen₁.ev) =
      [[0, 1, 2, 3], [0, 1], []] := by
  decide

end NormalForms

/-- A 2-computad in the form of the source: a set `G₂` with a source and a target 1-morphism of
Fqs(G₁, G₀) for each of its elements, each named by a decomposition. -/
def QuasistrictComputad₂.ofBoundary (G : QuasistrictComputad₁.{0}) {G₂ : Type}
    (dom cod : G₂ → List G.gen₀) (s t : ∀ g, G.Path (dom g) (cod g)) :
    QuasistrictComputad₂.{0} where
  toQuasistrictComputad₁ := G
  gen₂ {a b} p q := {g : G₂ // dom g = a ∧ cod g = b ∧ HEq (s g) p ∧ HEq (t g) q}

/-- The generators of `ofBoundary` over all sources and targets are exactly the set `G₂`. -/
theorem QuasistrictComputad₂.ofBoundary_gen_bijective (G : QuasistrictComputad₁.{0}) {G₂ : Type}
    (dom cod : G₂ → List G.gen₀) (s t : ∀ g, G.Path (dom g) (cod g)) :
    Function.Bijective (fun x : Σ a b, Σ p q : G.Path a b,
      (QuasistrictComputad₂.ofBoundary G dom cod s t).gen₂ p q => x.2.2.2.2.1) := by
  constructor
  · rintro ⟨a, b, p, q, g, rfl, rfl, hp, hq⟩ ⟨a', b', p', q', g', rfl, rfl, hp', hq'⟩ h
    cases h; cases hp; cases hq; cases hp'; cases hq'; rfl
  · exact fun g => ⟨⟨dom g, cod g, s g, t g, g, rfl, rfl, HEq.rfl, HEq.rfl⟩, rfl⟩

/-- The formal composites of a 2-computad without generating 1- or 2-morphisms connect each
1-morphism only to itself, as Fqs(G₀) has only identity 2-cells. -/
theorem QuasistrictComputad₂.cell₂_eq_of_isEmpty (P : QuasistrictComputad₂.{0})
    (h₁ : ∀ a b, IsEmpty (P.gen₁ a b))
    (h₂ : ∀ {a b} (p q : P.Path a b), IsEmpty (P.gen₂ p q))
    {a b : List P.gen₀} {f g : P.Hom₁ a b} (η : P.Cell₂ f g) : f = g := by
  induction η with
  | id f => rfl
  | vcomp _ _ h h' => exact h.trans h'
  | whiskerLeft f _ h => rw [h]
  | whiskerRight _ k h => rw [h]
  | interchanger u f g => exact (h₁ _ _).elim f
  | gen u α => exact (h₂ _ _).elim α

/-- The 2-computad of a dual pair without generating 2-morphisms. -/
def dualNoCells : QuasistrictComputad₂.{0} where
  toQuasistrictComputad₁ := dualComputad
  gen₂ _ _ := PEmpty

/-- Even without generating 2-morphisms the interchanger joins the two composites of `ev` and
`coev` in their two orders. -/
theorem QuasistrictComputad₂.nonempty_interchanger :
    Nonempty (dualNoCells.Cell₂
      (Quot.mk _ (dualNoCells.interchangerSrc [] DualGen₁.ev DualGen₁.coev))
      (Quot.mk _ (dualNoCells.interchangerTgt [] DualGen₁.ev DualGen₁.coev))) :=
  ⟨Cell₂.interchanger (P := dualNoCells) [] DualGen₁.ev DualGen₁.coev⟩

/-- The births `∅ → x` on `x x`, first with the swap of the old strands after the second birth,
then with the swap between the two: sliding inside the tail identifies them. -/
theorem QuasistrictComputad₁.hom₁_slide_inside :
    (Quot.mk _ (.cons (u := [()]) (s := []) (t := [()]) (WordPerm.id [()])
        (⟨⟨rfl, rfl⟩⟩ : birthComputad.gen₁ [] [()])
        (.cons (u := [(), ()]) (s := []) (t := [()]) (WordPerm.id [(), ()])
          (⟨⟨rfl, rfl⟩⟩ : birthComputad.gen₁ [] [()])
          (.nil ((WordPerm.braid [()] [()]).tensor (WordPerm.id [()]))))) :
        birthComputad.Hom₁ [()] [(), (), ()]) =
      Quot.mk _ (.cons (u := [()]) (s := []) (t := [()]) (WordPerm.id [()])
        (⟨⟨rfl, rfl⟩⟩ : birthComputad.gen₁ [] [()])
        (.cons (u := [(), ()]) (s := []) (t := [()])
          ((WordPerm.braid [()] [()]).tensor (WordPerm.id []))
          (⟨⟨rfl, rfl⟩⟩ : birthComputad.gen₁ [] [()]) (.nil (WordPerm.id _)))) :=
  Quot.sound (Slide.cons (G := birthComputad) (u := [()]) (s := []) (t := [()]) (WordPerm.id [()])
    (⟨⟨rfl, rfl⟩⟩ : birthComputad.gen₁ [] [()])
    (Slide.slide (G := birthComputad) (u := [(), ()]) (v := [(), ()]) (s := []) (t := [()])
      (WordPerm.id [(), ()])
      (⟨⟨rfl, rfl⟩⟩ : birthComputad.gen₁ [] [()]) (WordPerm.braid [()] [()])
      (.nil (WordPerm.id _))))

/-- A generating 2-morphism need not be an endomorphism: it may join two different 1-morphisms,
as the cusps do. -/
theorem QuasistrictComputad₂.exists_gen₂_between_ne :
    ∃ (P : QuasistrictComputad₂.{0}) (a b : List P.gen₀) (p q : P.Path a b),
      Nonempty (P.gen₂ p q) ∧ (Quot.mk _ p : P.Hom₁ a b) ≠ Quot.mk _ q :=
  ⟨dualPairComputad, [true], [true], dualZig, .nil (WordPerm.id [true]),
    QuasistrictComputad₂.dualPair_cusp_ne⟩

/-- A relation of a 3-computad may equate two different formal composites. -/
theorem QuasistrictComputad₃.exists_rel_ne :
    ∃ (P : QuasistrictComputad₃.{0}) (a b : List P.toComputad₂.gen₀)
      (f g : P.toComputad₂.Hom₁ a b) (η θ : P.toComputad₂.Cell₂ f g), P.rel η θ ∧ η ≠ θ :=
  ⟨dualPairComputad₃, _, _, _, _, _, _, QuasistrictComputad₃.dualPair_rel_cuspX_inv⟩

/-- The one generator `α : id_∅ ⇒ f` for a scalar `f : ∅ → ∅`. -/
inductive ScalarGen₂ : {a b : List Unit} → scalarComputad.Path a b → scalarComputad.Path a b → Type
  | up : ScalarGen₂ (.nil (WordPerm.id []))
      (.cons (u := []) (s := []) (t := []) (WordPerm.id []) (⟨⟨rfl, rfl⟩⟩, true)
        (.nil (WordPerm.id [])))

/-- The 2-computad of a scalar with a 2-morphism to it from the identity of `∅`. -/
def scalarComputad₂ : QuasistrictComputad₂.{0} where
  toQuasistrictComputad₁ := scalarComputad
  gen₂ := ScalarGen₂

/-- A generating 2-morphism acts beside a strand: `id_x ⊗ α` goes from `id_x` to
`id_x ⊗ f`. -/
theorem QuasistrictComputad₂.nonempty_whiskered_gen :
    Nonempty (scalarComputad₂.Cell₂
      (Quot.mk _ ((.nil (WordPerm.id []) : scalarComputad₂.Path [] []).tensorLeft [()]))
      (Quot.mk _ ((.cons (u := []) (s := []) (t := []) (WordPerm.id [])
        ((⟨⟨rfl, rfl⟩⟩, true) : scalarComputad.gen₁ [] [])
        (.nil (WordPerm.id [])) : scalarComputad₂.Path [] []).tensorLeft [()]))) :=
  ⟨Cell₂.gen (P := scalarComputad₂) [()] ScalarGen₂.up⟩

/-- Concatenation adds the numbers of generators. -/
theorem genCount_append {G : QuasistrictComputad₁.{0}} {a b c : List G.gen₀} (p : G.Path a b)
    (q : G.Path b c) : genCount (p.append q) = genCount p + genCount q := by
  induction p with
  | nil α => exact (genCount_precomp α q).trans (Nat.zero_add _).symm
  | cons α f p ih => simp only [Path.append, genCount, ih q]; omega

/-- Tensoring on the left keeps the number of generators. -/
theorem genCount_tensorLeft {G : QuasistrictComputad₁.{0}} (w : List G.gen₀) :
    ∀ {a b : List G.gen₀} (p : G.Path a b), genCount (p.tensorLeft w) = genCount p
  | _, _, .nil _ => rfl
  | _, _, .cons α f p => by
    simp only [Path.tensorLeft, genCount, genCount_precomp, genCount_tensorLeft w p]

/-- A slide keeps the number of generators. -/
theorem genCount_slide {G : QuasistrictComputad₁.{0}} {a b : List G.gen₀} {p q : G.Path a b}
    (h : Slide p q) : genCount p = genCount q := by
  induction h with
  | slide α f φ p => simp only [genCount, genCount_precomp]
  | cons α f _ ih => simp only [genCount, ih]

/-- The number of generators of a 1-morphism, which all its decompositions share. -/
def homCount {G : QuasistrictComputad₁.{0}} {a b : List G.gen₀} (f : G.Hom₁ a b) : ℕ :=
  Quot.lift genCount (fun _ _ h => genCount_slide h) f

/-- The number of generators of a composite is the sum of those of its factors. -/
theorem homCount_comp {G : QuasistrictComputad₁.{0}} {a b c : List G.gen₀} (f : G.Hom₁ a b)
    (g : G.Hom₁ b c) : homCount (f.comp g) = homCount f + homCount g := by
  induction f using Quot.ind with | mk p => ?_
  induction g using Quot.ind with | mk q => ?_
  exact genCount_append p q

/-- If no generating 2-morphism lowers the number of generators, then no formal composite does:
interchangers keep it and whiskering adds the same number at both ends. -/
theorem QuasistrictComputad₂.homCount_le_of_cell₂ (P : QuasistrictComputad₂.{0})
    (h₂ : ∀ {a b : List P.gen₀} {p q : P.Path a b}, P.gen₂ p q → genCount p ≤ genCount q)
    {a b : List P.gen₀} {f g : P.Hom₁ a b} (η : P.Cell₂ f g) : homCount f ≤ homCount g := by
  induction η with
  | id f => exact le_rfl
  | vcomp _ _ h h' => exact h.trans h'
  | whiskerLeft f _ h => rw [homCount_comp, homCount_comp]; omega
  | whiskerRight _ k h => rw [homCount_comp, homCount_comp]; omega
  | interchanger u f g => exact le_rfl
  | gen u α =>
    show genCount _ ≤ genCount _
    rw [genCount_tensorLeft, genCount_tensorLeft]
    exact h₂ α

/-- Without the cusps there is no 2-morphism from the zigzag to the identity of `x`. -/
theorem QuasistrictComputad₂.isEmpty_cell₂_dualNoCells_zig :
    IsEmpty (dualNoCells.Cell₂ (Quot.mk _ dualZig) (Quot.mk _ (.nil (WordPerm.id [true])))) :=
  ⟨fun η => absurd (dualNoCells.homCount_le_of_cell₂ (fun α => PEmpty.elim α) η)
    (show ¬ 2 ≤ 0 by omega)⟩

/-- The scalar `f : ∅ → ∅` as a 1-morphism. -/
def scalarHom : scalarComputad₂.Hom₁ [] [] :=
  Quot.mk _ (.cons (u := []) (s := []) (t := []) (WordPerm.id [])
    ((⟨⟨rfl, rfl⟩⟩, true) : scalarComputad.gen₁ [] []) (.nil (WordPerm.id [])))

/-- The identity of `∅` as a 1-morphism. -/
def scalarUnit : scalarComputad₂.Hom₁ [] [] := Quot.mk _ (.nil (WordPerm.id []))

/-- A generating 2-morphism has one direction: nothing goes back from `f` to `id_∅`. -/
theorem QuasistrictComputad₂.isEmpty_cell₂_scalar_back :
    IsEmpty (scalarComputad₂.Cell₂ scalarHom scalarUnit) :=
  ⟨fun η => absurd
    (scalarComputad₂.homCount_le_of_cell₂ (fun {a b p q} α => by cases α; exact Nat.zero_le _) η)
    (show ¬ 1 ≤ 0 by omega)⟩

/-- The 2-morphisms are closed under whiskering by a 1-morphism on either side: `α : id_∅ ⇒ f`
gives cells from `f` to `f` followed by `f`. -/
theorem QuasistrictComputad₂.nonempty_cell₂_whisker :
    Nonempty (scalarComputad₂.Cell₂ (scalarHom.comp scalarUnit) (scalarHom.comp scalarHom)) ∧
      Nonempty (scalarComputad₂.Cell₂ (scalarUnit.comp scalarHom) (scalarHom.comp scalarHom)) :=
  have α : scalarComputad₂.Cell₂ scalarUnit scalarHom := by
    have h := Cell₂.gen (P := scalarComputad₂) [] ScalarGen₂.up
    exact cast (congrArg₂ scalarComputad₂.Cell₂ (congrArg (Quot.mk _) (tensorLeft_empty _))
      (congrArg (Quot.mk _) (tensorLeft_empty _))) h
  ⟨⟨.whiskerLeft _ α⟩, ⟨.whiskerRight α _⟩⟩

/-- The 1-computad on `G₀ = {x}` with one generator `f : x x → ∅`. -/
def pairingComputad : QuasistrictComputad₁.{0} :=
  ⟨Unit, fun a b => PLift (a = [(), ()] ∧ b = [])⟩

/-- The positions of the input strands of the first generator of a decomposition. -/
def firstInputs {G : QuasistrictComputad₁.{0}} {a b : List G.gen₀} : G.Path a b → List ℕ
  | .nil _ => []
  | .cons (u := u) α _ _ => (permPositions α).drop u.length

/-- A slide does not move the input strands of the first generator. -/
theorem firstInputs_slide {G : QuasistrictComputad₁.{0}} {a b : List G.gen₀} {p q : G.Path a b}
    (h : Slide p q) : firstInputs p = firstInputs q := by
  cases h with
  | @slide a b u v s t α f φ r =>
    have hl : v.length = u.length := by
      exact Fin.equiv_iff_eq.1 ⟨φ.toEquiv⟩
    refine List.ext_getElem ?_ fun n h₁ h₂ => ?_
    · simp [firstInputs, permPositions, hl]
    · simp only [firstInputs, permPositions, List.getElem_drop, List.getElem_ofFn, comp_positions]
      have hn : n < s.length := by
        simp [firstInputs, permPositions] at h₁; omega
      have e : ((φ.tensor (.id s)).toEquiv ⟨v.length + n, by simp; omega⟩).val =
          u.length + n := by
        have := (tensor_positions φ (WordPerm.id s)).2 ⟨n, hn⟩
        rw [show (⟨v.length + n, by simp; omega⟩ : Fin (v ++ s).length) =
          (WordPerm.splitEquiv v s).symm (.inr ⟨n, hn⟩) from
            Fin.ext ((splitEquiv_symm_val v s).2 ⟨n, hn⟩).symm]
        simpa [WordPerm.id] using this
      exact congrArg (fun i => (α.toEquiv i).val) (Fin.ext e.symm)
  | cons => rfl

/-- Cor. 2.85, 'only if', for one generator with two equal inputs: `f` and `f ∘ β_{x,x}` have the
same generators but are different 1-morphisms, as no permutation passes through a generator. -/
theorem QuasistrictComputad₁.hom₁_ne_of_same_gens :
    (Quot.mk _ (.cons (u := []) (s := [(), ()]) (t := []) (WordPerm.id [(), ()])
        (⟨⟨rfl, rfl⟩⟩ : pairingComputad.gen₁ [(), ()] []) (.nil (WordPerm.id _))) :
        pairingComputad.Hom₁ [(), ()] []) ≠
      Quot.mk _ (.cons (u := []) (s := [(), ()]) (t := []) (WordPerm.braid [()] [()])
        (⟨⟨rfl, rfl⟩⟩ : pairingComputad.gen₁ [(), ()] []) (.nil (WordPerm.id _))) := by
  intro h
  have h' := congrArg (Quot.lift firstInputs fun _ _ => firstInputs_slide) h
  revert h'
  decide

/-- In both zigzags `ev` pairs the incoming strand with a strand of `coev` and the other strand of
`coev` goes on: positions `[2, 0, 1]` for `x` and `[1, 2, 0]` for `y`, no closed loop beside a
through strand. -/
theorem dual_zigzag_positions :
    allPositions dualZig = [[0], [2, 0, 1], [0]] ∧
      allPositions dualZag = [[0], [1, 2, 0], [0]] := by
  decide

section RepeatedLetters

open QuasistrictComputad₁

/-- Two non-commuting loops of `x x x`: the composite is the first, then the second. -/
theorem comp_loop_order :
    ((((WordPerm.braid [()] [()]).tensor (WordPerm.id [()])).comp
        ((WordPerm.id [()]).tensor (WordPerm.braid [()] [()]))).toEquiv ⟨0, by decide⟩).val = 1 := by
  decide

/-- Precomposing puts the new permutation first: `σ`, then `α`, and not the other way round. -/
theorem precomp_loop_order :
    ∃ σ : WordPerm [(), (), ()] [(), (), ()],
      ((Path.nil ((WordPerm.id [()]).tensor (WordPerm.braid [()] [()])) :
          Path (⟨Unit, fun _ _ => PEmpty⟩ : QuasistrictComputad₁.{0}) [(), (), ()] [(), (), ()]).precomp
        ((WordPerm.braid [()] [()]).tensor (WordPerm.id [()]))) = .nil σ ∧
      (σ.toEquiv ⟨0, by decide⟩).val = 1 :=
  ⟨_, rfl, by decide⟩

/-- Concatenation keeps a permutation of the first factor, also when it is a loop. -/
theorem append_loop_swap :
    ∃ σ : WordPerm [(), ()] [(), ()],
      ((Path.nil (WordPerm.braid [()] [()]) :
          Path (⟨Unit, fun _ _ => PEmpty⟩ : QuasistrictComputad₁.{0}) [(), ()] [(), ()]).append
        (.nil (WordPerm.id [(), ()]))) = .nil σ ∧
      (σ.toEquiv ⟨0, by decide⟩).val = 1 :=
  ⟨_, rfl, by decide⟩

/-- The first factor of a tensor product acts on the first block, also when the two blocks are
the same word. -/
theorem tensor_block_order :
    (((WordPerm.braid [()] [()]).tensor (WordPerm.id [(), ()])).toEquiv ⟨0, by decide⟩).val = 1 ∧
      (((WordPerm.braid [()] [()]).tensor (WordPerm.id [(), ()])).toEquiv ⟨2, by decide⟩).val = 2 := by
  decide

/-- A strand put on the left stays in place and shifts a swap of two equal letters by one. -/
theorem tensorLeft_loop_swap :
    ∃ σ : WordPerm [(), (), ()] [(), (), ()],
      ((Path.nil (WordPerm.braid [()] [()]) :
          Path (⟨Unit, fun _ _ => PEmpty⟩ : QuasistrictComputad₁.{0}) [(), ()] [(), ()]).tensorLeft
        [()]) = .nil σ ∧
      (σ.toEquiv ⟨0, by decide⟩).val = 0 ∧ (σ.toEquiv ⟨1, by decide⟩).val = 2 :=
  ⟨_, rfl, by decide, by decide⟩

/-- A strand put on the left of `β_{x,x}`, then `f : x x → ∅`: the first permutation is
`id_x ⊗ β_{x,x}`. -/
theorem tensorLeft_cons_loop_swap :
    headPositions (Path.tensorLeft [()]
      (.cons (u := []) (s := [(), ()]) (t := []) (WordPerm.braid [()] [()])
        (⟨⟨rfl, rfl⟩⟩ : pairingComputad.gen₁ [(), ()] []) (.nil (WordPerm.id _)) :
          Path pairingComputad [(), ()] [])) = [0, 2, 1] := by
  decide

end RepeatedLetters

section Inverse

variable {α : Type}

/-- `id_u ⊗ β_{x,y}`, then `id_u ⊗ β_{y,x}`, is the identity. -/
theorem id_tensor_braid_comp (u x y : List α) :
    ((WordPerm.id u).tensor (WordPerm.braid x y)).comp
      ((WordPerm.id u).tensor (WordPerm.braid y x)) = WordPerm.id (u ++ (x ++ y)) := by
  rw [(tensor_functor (WordPerm.id u) (WordPerm.braid x y) (WordPerm.id u)
    (WordPerm.braid y x)).2, (braid_natural_symmetric (WordPerm.id x) (WordPerm.id y)).2,
    (wordPerm_category (WordPerm.id u) (WordPerm.id u) (WordPerm.id u)).1,
    (tensor_functor (WordPerm.id u) (WordPerm.id (x ++ y)) (WordPerm.id u)
      (WordPerm.id (x ++ y))).1]

/-- Up to the strict associativity of words, `(u ⊗ x) ⊗ y → (u ⊗ y) ⊗ x` is `id_u ⊗ β_{x,y}`. -/
theorem reassocBraid_comp_ofEq (u x y : List α) :
    (WordPerm.reassocBraid u x y).comp (WordPerm.ofEq (List.append_assoc u y x)) =
        (WordPerm.ofEq (List.append_assoc u x y)).comp
          ((WordPerm.id u).tensor (WordPerm.braid x y)) ∧
      (WordPerm.ofEq (List.append_assoc u x y).symm).comp (WordPerm.reassocBraid u x y) =
        ((WordPerm.id u).tensor (WordPerm.braid x y)).comp
          (WordPerm.ofEq (List.append_assoc u y x).symm) := by
  constructor <;> refine wordPerm_eq_of_toEquiv_eq (Equiv.ext fun i => ?_)
  · have e : ∀ {a b : List α} (h : a = b) (i : Fin b.length),
        (WordPerm.ofEq h.symm).toEquiv ((WordPerm.ofEq h).toEquiv i) = i := by
      intro a b h i; subst h; rfl
    simp [WordPerm.reassocBraid, comp_positions, e]
  · have e : ∀ {a b : List α} (h : a = b) (i : Fin a.length),
        (WordPerm.ofEq h).toEquiv ((WordPerm.ofEq h.symm).toEquiv i) = i := by
      intro a b h i; subst h; rfl
    simp [WordPerm.reassocBraid, comp_positions, e]

variable {G : QuasistrictComputad₁.{0}}

/-- Put between braidings, the ends of the interchanger of `g` and `f` are those of the
interchanger of `f` and `g` in the other order. -/
theorem interchanger_between_braids (u : List G.gen₀) {a a' b b' : List G.gen₀}
    (f : G.gen₁ a a') (g : G.gen₁ b b') :
    ((interchangerSrc u g f).precomp ((WordPerm.id u).tensor (WordPerm.braid b a))).append
        (.nil ((WordPerm.id u).tensor (WordPerm.braid a' b'))) = interchangerTgt u f g ∧
      ((interchangerTgt u g f).precomp ((WordPerm.id u).tensor (WordPerm.braid b a))).append
        (.nil ((WordPerm.id u).tensor (WordPerm.braid a' b'))) = interchangerSrc u f g := by
  have c : ∀ {a b c d : List G.gen₀} (σ : WordPerm a b) (τ : WordPerm b c) (ρ : WordPerm c d),
      (σ.comp τ).comp ρ = σ.comp (τ.comp ρ) := fun σ τ ρ => (wordPerm_category σ τ ρ).2.2
  have i : ∀ {a b : List G.gen₀} (σ : WordPerm a b), (WordPerm.id a).comp σ = σ :=
    fun σ => wordPerm_eq_of_toEquiv_eq rfl
  have i' : ∀ {a b : List G.gen₀} (σ : WordPerm a b), σ.comp (WordPerm.id b) = σ :=
    fun σ => wordPerm_eq_of_toEquiv_eq rfl
  simp only [interchangerSrc, interchangerTgt, Path.precomp, Path.append]
  constructor
  · rw [(reassocBraid_comp_ofEq u a b).2, ← c, id_tensor_braid_comp, i,
      (reassocBraid_comp_ofEq u a' b').1]
  · rw [(reassocBraid_comp_ofEq u b a).2, (reassocBraid_comp_ofEq u b' a').1, c,
      id_tensor_braid_comp, i']

/-- The interchanger also goes back: the inverse coherence cell is the interchanger of `g` and `f`
between braidings, so it is among the formal composites. -/
theorem QuasistrictComputad₂.nonempty_interchanger_back (P : QuasistrictComputad₂.{0})
    (u : List P.gen₀) {a a' b b' : List P.gen₀} (f : P.gen₁ a a') (g : P.gen₁ b b') :
    Nonempty (P.Cell₂ (Quot.mk _ (P.interchangerTgt u f g))
      (Quot.mk _ (P.interchangerSrc u f g))) := by
  have h := interchanger_between_braids (G := P.toQuasistrictComputad₁) u f g
  have η := QuasistrictComputad₂.Cell₂.whiskerRight
    (.whiskerLeft (Quot.mk _ (.nil ((WordPerm.id u).tensor (WordPerm.braid b a))))
      (.interchanger (P := P) u g f))
    (Quot.mk _ (.nil ((WordPerm.id u).tensor (WordPerm.braid a' b'))))
  rw [← h.1, ← h.2]
  exact ⟨η⟩

end Inverse

section Tensor

variable {α : Type}

/-- Tensoring the identity along an equality of words with `id_w` gives such an identity. -/
theorem id_tensor_ofEq (w : List α) {a b : List α} (h : a = b) :
    (WordPerm.id w).tensor (WordPerm.ofEq h) = WordPerm.ofEq (congrArg (w ++ ·) h) := by
  subst h
  exact (tensor_functor (WordPerm.id w) (WordPerm.id a) (WordPerm.id w) (WordPerm.id a)).1

/-- `id_w ⊗ (id_u ⊗ σ)` is the tensor product of `σ` with the identity of `w ++ u`. -/
theorem id_tensor_id_tensor (w u : List α) {a b : List α} (σ : WordPerm a b) :
    (WordPerm.id w).tensor ((WordPerm.id u).tensor σ) =
      (WordPerm.ofEq (List.append_assoc w u a).symm).comp
        (((WordPerm.id (w ++ u)).tensor σ).comp (WordPerm.ofEq (List.append_assoc w u b))) := by
  have h := tensor_assoc (WordPerm.id w) (WordPerm.id u) σ
  rw [(tensor_functor (WordPerm.id w) (WordPerm.id u) (WordPerm.id w) (WordPerm.id u)).1] at h
  rw [h]
  refine wordPerm_eq_of_toEquiv_eq (Equiv.ext fun i => ?_)
  have e : ∀ {a b : List α} (h : a = b) (i : Fin a.length),
      (WordPerm.ofEq h).toEquiv ((WordPerm.ofEq h.symm).toEquiv i) = i := by
    intro a b h i; subst h; rfl
  simp [comp_positions, e]

variable {G : QuasistrictComputad₁.{0}}

/-- Two equal words beside a generator give the same decomposition. -/
theorem cons_ofEq {a b u v s t : List G.gen₀} (h : u = v) (α : WordPerm a (u ++ s))
    (f : G.gen₁ s t) (p : G.Path (u ++ t) b) :
    Path.cons α f p = .cons (α.comp (.ofEq (congrArg (· ++ s) h))) f
      (p.precomp (.ofEq (congrArg (· ++ t) h.symm))) := by
  subst h
  exact congrArg (Path.cons α f) (precomp_id_comp (WordPerm.id _) (WordPerm.id _) p).1.symm

/-- Tensoring with `id_u`, then with `id_w`, is tensoring with the identity of `w ++ u`. -/
theorem path_tensorLeft_tensorLeft (w u : List G.gen₀) : ∀ {a b : List G.gen₀} (p : G.Path a b),
    (p.tensorLeft u).tensorLeft w =
      ((p.tensorLeft (w ++ u)).precomp (.ofEq (List.append_assoc w u a).symm)).append
        (.nil (.ofEq (List.append_assoc w u b)))
  | a, b, .nil α => by
    simp only [Path.tensorLeft, Path.precomp, Path.append, id_tensor_id_tensor]
    exact congrArg Path.nil (wordPerm_category _ _ _).2.2.symm
  | a, b, .cons (u := v) (s := s) (t := t) α f p => by
    have c : ∀ {a b c d : List G.gen₀} (σ : WordPerm a b) (τ : WordPerm b c) (ρ : WordPerm c d),
        (σ.comp τ).comp ρ = σ.comp (τ.comp ρ) := fun σ τ ρ => (wordPerm_category σ τ ρ).2.2
    have pp : ∀ {a a' a'' b : List G.gen₀} (σ : WordPerm a'' a') (τ : WordPerm a' a)
        (p : G.Path a b), (p.precomp τ).precomp σ = p.precomp (σ.comp τ) :=
      fun σ τ p => (precomp_id_comp σ τ p).2
    have two : ∀ {a b c : List G.gen₀} (σ : WordPerm a b) (τ : WordPerm b c),
        (WordPerm.id w).tensor (σ.comp τ) =
          ((WordPerm.id w).tensor σ).comp ((WordPerm.id w).tensor τ) := fun σ τ => by
      rw [(tensor_functor (WordPerm.id w) σ (WordPerm.id w) τ).2,
        (wordPerm_category (WordPerm.id w) (WordPerm.id w) (WordPerm.id w)).1]
    have pc : ∀ {a a' b u s t : List G.gen₀} (σ : WordPerm a' a) (α : WordPerm a (u ++ s))
        (f : G.gen₁ s t) (p : G.Path (u ++ t) b),
        (Path.cons α f p).precomp σ = .cons (σ.comp α) f p := fun _ _ _ _ => rfl
    simp only [Path.tensorLeft, pc, Path.append]
    rw [cons_ofEq (List.append_assoc w u v).symm]
    congr 1
    · simp only [two, id_tensor_id_tensor, id_tensor_ofEq, c, (ofEq_rfl_trans _ _).2]
    · rw [tensorLeft_precomp, path_tensorLeft_tensorLeft w u p, ← precomp_append, pp, pp,
        ← precomp_append, pp, id_tensor_ofEq]
      simp only [(ofEq_rfl_trans _ _).2]

/-- The ends of the interchanger beside the word `u` are those of the interchanger of `f` and `g`
alone, tensored with `id_u`. -/
theorem interchanger_tensorLeft (u : List G.gen₀) {a a' b b' : List G.gen₀} (f : G.gen₁ a a')
    (g : G.gen₁ b b') :
    (interchangerSrc [] f g).tensorLeft u = interchangerSrc u f g ∧
      (interchangerTgt [] f g).tensorLeft u = interchangerTgt u f g := by
  have pc : ∀ {a a' b u s t : List G.gen₀} (σ : WordPerm a' a) (α : WordPerm a (u ++ s))
      (f : G.gen₁ s t) (p : G.Path (u ++ t) b),
      (Path.cons α f p).precomp σ = .cons (σ.comp α) f p := fun _ _ _ _ => rfl
  have r : ∀ x y : List G.gen₀, WordPerm.reassocBraid [] x y = WordPerm.braid x y := fun x y => by
    rw [WordPerm.reassocBraid, (tensor_unit (WordPerm.braid x y)).1]
    exact wordPerm_eq_of_toEquiv_eq rfl
  have two : ∀ {a b c : List G.gen₀} (σ : WordPerm a b) (τ : WordPerm b c),
      (WordPerm.id u).tensor (σ.comp τ) =
        ((WordPerm.id u).tensor σ).comp ((WordPerm.id u).tensor τ) := fun σ τ => by
    rw [(tensor_functor (WordPerm.id u) σ (WordPerm.id u) τ).2,
      (wordPerm_category (WordPerm.id u) (WordPerm.id u) (WordPerm.id u)).1]
  simp only [interchangerSrc, interchangerTgt, Path.tensorLeft, pc, precomp_nil, r, two,
    id_tensor_ofEq, (reassocBraid_comp_ofEq _ _ _).1, (reassocBraid_comp_ofEq _ _ _).2]
  exact ⟨rfl, rfl⟩

/-- `id_w ⊗ f` for a 1-morphism `f` of Fqs(G₁, G₀). -/
def hom₁TensorLeft (w : List G.gen₀) {a b : List G.gen₀} (f : G.Hom₁ a b) :
    G.Hom₁ (w ++ a) (w ++ b) :=
  Quot.map (Path.tensorLeft w) (fun _ _ h => tensorLeft_slide w h) f

/-- `f ⊗ id_w` for a 1-morphism `f`: by Lemma 2.84 it is `id_w ⊗ f` between two braidings. -/
def hom₁TensorRight {a b : List G.gen₀} (f : G.Hom₁ a b) (w : List G.gen₀) :
    G.Hom₁ (a ++ w) (b ++ w) :=
  (Hom₁.comp (Quot.mk _ (.nil (WordPerm.braid a w))) (hom₁TensorLeft w f)).comp
    (Quot.mk _ (.nil (WordPerm.braid w b)))

/-- The tensor product `f ⊗ g` of 1-morphisms: by Lemma 2.81 it is `f ⊗ id`, then `id ⊗ g`. -/
def hom₁Tensor {a b c d : List G.gen₀} (f : G.Hom₁ a b) (g : G.Hom₁ c d) :
    G.Hom₁ (a ++ c) (b ++ d) :=
  (hom₁TensorRight f c).comp (hom₁TensorLeft b g)

/-- The formal composites are closed under tensoring with an identity on the left. -/
theorem QuasistrictComputad₂.nonempty_cell₂_tensorLeft (P : QuasistrictComputad₂.{0})
    (w : List P.gen₀) {a b : List P.gen₀} {f g : P.Hom₁ a b} (η : P.Cell₂ f g) :
    Nonempty (P.Cell₂ (hom₁TensorLeft w f) (hom₁TensorLeft w g)) := by
  have between : ∀ {a a' b b' : List P.gen₀} {p q : P.Path a b} (σ : WordPerm a' a)
      (τ : WordPerm b b'), P.Cell₂ (Quot.mk _ p) (Quot.mk _ q) →
        Nonempty (P.Cell₂ (Quot.mk _ ((p.precomp σ).append (.nil τ)))
          (Quot.mk _ ((q.precomp σ).append (.nil τ)))) := fun σ τ η =>
    ⟨.whiskerRight (.whiskerLeft (Quot.mk _ (.nil σ)) η) (Quot.mk _ (.nil τ))⟩
  have comp : ∀ {a b c : List P.gen₀} (f : P.Hom₁ a b) (g : P.Hom₁ b c),
      hom₁TensorLeft w (f.comp g) = (hom₁TensorLeft w f).comp (hom₁TensorLeft w g) := by
    intro a b c f g
    induction f using Quot.ind with | mk p => ?_
    induction g using Quot.ind with | mk q => ?_
    exact congrArg (Quot.mk _) (tensorLeft_append w p q)
  induction η with
  | id f => exact ⟨.id _⟩
  | vcomp _ _ h h' => exact ⟨.vcomp h.some h'.some⟩
  | whiskerLeft f _ h => rw [comp, comp]; exact ⟨.whiskerLeft _ h.some⟩
  | whiskerRight _ k h => rw [comp, comp]; exact ⟨.whiskerRight h.some _⟩
  | interchanger u f g =>
    have h := between (.ofEq (List.append_assoc w u _).symm) (.ofEq (List.append_assoc w u _))
      (.interchanger (P := P) (w ++ u) f g)
    rw [← (interchanger_tensorLeft (w ++ u) f g).1, ← (interchanger_tensorLeft (w ++ u) f g).2,
      ← path_tensorLeft_tensorLeft, ← path_tensorLeft_tensorLeft, (interchanger_tensorLeft u f g).1,
      (interchanger_tensorLeft u f g).2] at h
    exact h
  | gen u α =>
    have h := between (.ofEq (List.append_assoc w u _).symm) (.ofEq (List.append_assoc w u _))
      (.gen (P := P) (w ++ u) α)
    rw [← path_tensorLeft_tensorLeft, ← path_tensorLeft_tensorLeft] at h
    exact h

/-- The formal composites are closed under tensor products: for `η : f ⇒ g` and `θ : h ⇒ k` there
is a composite `f ⊗ h ⇒ g ⊗ k`. -/
theorem QuasistrictComputad₂.nonempty_cell₂_tensor (P : QuasistrictComputad₂.{0})
    {a b c d : List P.gen₀} {f g : P.Hom₁ a b} {h k : P.Hom₁ c d} (η : P.Cell₂ f g)
    (θ : P.Cell₂ h k) : Nonempty (P.Cell₂ (hom₁Tensor f h) (hom₁Tensor g k)) :=
  have ⟨η'⟩ := P.nonempty_cell₂_tensorLeft c η
  have ⟨θ'⟩ := P.nonempty_cell₂_tensorLeft b θ
  ⟨.vcomp (.whiskerRight (.whiskerRight (.whiskerLeft _ η') _) _) (.whiskerLeft _ θ')⟩

/-- A generator as a 1-morphism. -/
def hom₁Gen {s t : List G.gen₀} (f : G.gen₁ s t) : G.Hom₁ s t :=
  Quot.mk _ (.cons (u := []) (WordPerm.id s) f (.nil (WordPerm.id t)))

/-- `id_w ⊗ f` for a generator `f`. -/
theorem hom₁TensorLeft_gen (w : List G.gen₀) {s t : List G.gen₀} (f : G.gen₁ s t) :
    hom₁TensorLeft w (hom₁Gen f) =
      Quot.mk _ (.cons (u := w) (WordPerm.id (w ++ s)) f (.nil (WordPerm.id (w ++ t)))) := by
  refine congrArg (Quot.mk _) ?_
  have i : ∀ x y : List G.gen₀, (WordPerm.id x).tensor (WordPerm.id y) = WordPerm.id (x ++ y) :=
    fun x y => (tensor_functor (WordPerm.id x) (WordPerm.id y) (WordPerm.id x) (WordPerm.id y)).1
  have i' : ∀ {x y : List G.gen₀} (h : x = y),
      (WordPerm.id x).comp (WordPerm.ofEq h) = WordPerm.ofEq h := by
    intro x y h; subst h; exact wordPerm_eq_of_toEquiv_eq rfl
  have i'' : ∀ {x y : List G.gen₀} (h : y = x) (σ : WordPerm x x), σ = WordPerm.id x →
      (WordPerm.ofEq h).comp σ = WordPerm.ofEq h := by
    rintro x y h _ rfl; subst h; exact wordPerm_eq_of_toEquiv_eq rfl
  simp only [Path.tensorLeft, i, i', precomp_nil, i'' _ _ (i w t)]
  rw [cons_ofEq (List.append_nil w)]
  simp only [precomp_nil, (ofEq_rfl_trans _ _).2]
  rfl

/-- The interchanger goes from `g ⊗ f` (first `g`, then `f`) to the composite in the other order. -/
theorem interchanger_ends {a a' b b' : List G.gen₀} (f : G.gen₁ a a') (g : G.gen₁ b b') :
    (Quot.mk _ (interchangerSrc [] f g) : G.Hom₁ (b ++ a) (b' ++ a')) =
        hom₁Tensor (hom₁Gen g) (hom₁Gen f) ∧
      (Quot.mk _ (interchangerTgt [] f g) : G.Hom₁ (b ++ a) (b' ++ a')) =
        (hom₁TensorLeft b (hom₁Gen f)).comp (hom₁TensorRight (hom₁Gen g) a') := by
  have r : ∀ x y : List G.gen₀, WordPerm.reassocBraid [] x y = WordPerm.braid x y := fun x y => by
    rw [WordPerm.reassocBraid, (tensor_unit (WordPerm.braid x y)).1]
    exact wordPerm_eq_of_toEquiv_eq rfl
  simp only [hom₁Tensor, hom₁TensorRight, hom₁TensorLeft_gen, interchangerSrc, interchangerTgt, r]
  exact ⟨rfl, rfl⟩

end Tensor

/-- A slide keeps the labels and their order. -/
theorem scalarGens_slide {a b : List scalarComputad.gen₀} (p q : scalarComputad.Path a b)
    (h : Slide p q) : scalarGens p = scalarGens q := by
  induction h with
  | slide α f φ r => cases r <;> rfl
  | cons α f _ ih => exact congrArg (Prod.snd f :: ·) ih

/-- The scalar with the label `i` as a decomposition. -/
def scalarStep (i : Bool) : scalarComputad.Path [] [] :=
  .cons (u := []) (s := []) (t := []) (WordPerm.id []) (⟨⟨rfl, rfl⟩⟩, i) (.nil (WordPerm.id []))

/-- Concatenation is in diagrammatic order, also for loops: `p.append q` is `p`, then `q`. -/
theorem append_scalar_order :
    scalarGens ((scalarStep true).append (scalarStep false)) = [true, false] :=
  rfl

/-- Horizontal composition of 1-morphisms is in diagrammatic order, also for loops. -/
theorem hom₁_comp_scalar_order :
    Quot.lift scalarGens scalarGens_slide
      (Hom₁.comp (Quot.mk _ (scalarStep true)) (Quot.mk _ (scalarStep false))) = [true, false] :=
  rfl

/-- `β_{x,xx}` brings the second block to the front, also when all letters are equal: position `0`
of the target carries the letter at position `1` of the source. -/
theorem braid_loop_positions : permPositions (WordPerm.braid [()] [(), ()]) = [1, 2, 0] := by
  decide

/-- The positions of the first word are the left summand, also when the two words are equal. -/
theorem splitEquiv_left_right :
    WordPerm.splitEquiv [()] [()] ⟨0, by decide⟩ = .inl ⟨0, by decide⟩ ∧
      WordPerm.splitEquiv [()] [()] ⟨1, by decide⟩ = .inr ⟨0, by decide⟩ := by
  decide

/-- The bijection given to `ofSplit` is the permutation itself and not its inverse, also when all
letters are equal: from the positions of the cycle `β_{x,xx}` it gives this cycle back. -/
theorem ofSplit_cycle_positions :
    permPositions (WordPerm.ofSplit (a := [()]) (b := [(), ()]) (c := [()]) (d := [(), ()])
      ((WordPerm.splitEquiv [()] [(), ()]).symm.trans
        ((WordPerm.braid [()] [(), ()]).toEquiv.trans (WordPerm.splitEquiv [()] [(), ()])))
      fun _ => rfl) = [1, 2, 0] := by
  decide

/-- Precomposing an identity with the cycle `β_{x,xx}` gives this cycle, not its inverse. -/
theorem precomp_cycle_positions :
    headPositions ((Path.nil (WordPerm.id [(), (), ()]) : (emptyComputad Unit).Path _ _).precomp
      (WordPerm.braid [()] [(), ()])) = [1, 2, 0] := by
  decide

end CategoryTheory.Bicategory
