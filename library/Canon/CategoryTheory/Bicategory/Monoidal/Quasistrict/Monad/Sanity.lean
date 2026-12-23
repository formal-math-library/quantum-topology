import Canon.CategoryTheory.Bicategory.Monoidal.Quasistrict.Monad
import Canon.Models.SkeletalZTwo

universe w v u

open CategoryTheory Bicategory Opposite
open scoped Pseudofunctor.StrongTrans CategoryTheory.Prod

namespace CategoryTheory.Bicategory.QuasistrictMonadSanity

section Quasistrict

variable {M : Type u} [Bicategory.{w, v} M] [Bicategory.Strict M] {S : TensorAssociator M}
  {π : Pentagonator S} {hπ : π.Associahedron} {U : TensorUnit S} {ν : TwoUnitors U}
  {Sm : SymmetricMonoidalBicategory S π hπ U ν}

/-- In a quasistrict symmetric monoidal 2-category the braiding is a 1-isomorphism on the nose,
`β_{B,A} ∘ β_{A,B} = 1` (SP's syllepsis `σ : 1 ⇒ β ∘ β` is an identity). -/
theorem bApp_comp_bApp (h : IsQuasistrict Sm) (A B : M) :
    Sm.braiding.bApp A B ≫ Sm.braiding.bApp B A = 𝟙 _ := by
  obtain ⟨e, -⟩ := h.fullTwist_eq A B
  exact e

/-- The hexagon holds on the nose: `γ_{A⊗B,C} = (γ_{A,C} ⊗ 1_B) ∘ (1_A ⊗ γ_{B,C})` up to the
(identity) associativity of the Gray monoid. -/
theorem bApp_tensor_left (h : IsQuasistrict Sm) (A B C : M) :
    eqToHom (h.isGrayMonoid.tensorObj_assoc A B C).symm ≫ Sm.braiding.bApp (S.tensorObj A B) C ≫
        eqToHom (h.isGrayMonoid.tensorObj_assoc C A B).symm =
      S.tensorHom (𝟙 A) (Sm.braiding.bApp B C) ≫
        eqToHom (h.isGrayMonoid.tensorObj_assoc A C B).symm ≫
          S.tensorHom (Sm.braiding.bApp A C) (𝟙 B) := by
  obtain ⟨e, -⟩ := h.hexS_eq A B C
  simpa only [h.isGrayMonoid.assocInvApp] using e

/-- The braiding is strictly natural for whiskered 1-morphisms:
`(f ⊗ 1_B) ≫ γ_{A',B} = γ_{A,B} ≫ (1_B ⊗ f)`. -/
theorem tensorHom_id_bApp (h : IsQuasistrict Sm) {A A' : M} (f : A ⟶ A') (B : M) :
    S.tensorHom f (𝟙 B) ≫ Sm.braiding.bApp A' B =
      Sm.braiding.bApp A B ≫ S.tensorHom (𝟙 B) f := by
  obtain ⟨e, -⟩ := h.bNat_id_right f B
  exact e

/-- A braiding component slides past any `g'` on the nose, also against the nudging order:
`(g ⊗ g') ≫ (γ_{a,b} ⊗ f') = (g ≫ γ_{a,b}) ⊗ (g' ≫ f')`. -/
theorem tensorHom_comp_bApp (h : IsQuasistrict Sm) {a b X X' Y' Z' : M}
    (g : X ⟶ S.tensorObj a b) (g' : X' ⟶ Y') (f' : Y' ⟶ Z') :
    S.tensorHom g g' ≫ S.tensorHom (Sm.braiding.bApp a b) f' =
      S.tensorHom (g ≫ Sm.braiding.bApp a b) (g' ≫ f') := by
  obtain ⟨e, -⟩ := h.mapComp_bApp_fst g g' f'
  exact e.symm

/-- In a Gray monoid the interchangor `ϕ_{f,g}` starts at `(f ⊗ id) ∘ (id ⊗ g)` and ends at the
nudged composite `f ⊗ g` (the cubical, not the opcubical, reading). -/
theorem interchangor_target (hc : S.tensor.IsCubical) {A A' B B' : M} (f : A ⟶ A')
    (g : B ⟶ B') :
    ∃ (X : S.tensorObj A B ⟶ S.tensorObj A' B')
      (ψ : S.tensorHom (𝟙 A) g ≫ S.tensorHom f (𝟙 B') ⟶ X),
      HEq ψ (interchangor S f g) ∧ X = S.tensorHom f g := by
  obtain ⟨e, -⟩ := hc.2.2 f (𝟙 A') g
  exact ⟨_, interchangor S f g, HEq.rfl,
    e.symm.trans (congrArg S.tensor.map (Prod.hom_ext (Strict.comp_id f) (Strict.id_comp g)))⟩

/-- In a Gray monoid an interchangor with an identity strand is an identity 2-morphism. -/
theorem interchangor_id_right (hc : S.tensor.IsCubical) {A A' : M} (f : A ⟶ A') (B : M) :
    ∃ e, interchangor S f (𝟙 B) = eqToHom e := by
  obtain ⟨e₁, h₁⟩ := hc.2.2 (𝟙 A) f (𝟙 B)
  obtain ⟨e₂, h₂⟩ := hc.2.2 f (𝟙 A') (𝟙 B)
  rw [interchangor, h₁, h₂, eqToIso.inv, eqToIso.hom, eqToHom_trans, eqToHom_trans]
  exact ⟨_, rfl⟩

end Quasistrict

section Trivial

/-- The one-object bicategory with only identity 1- and 2-cells (a strict 2-category). -/
abbrev Triv : Type := LocallyDiscrete (Discrete PUnit.{1})

/-- `Triv` has one object. -/
scoped instance : Subsingleton Triv :=
  ⟨fun a b => by rcases a with ⟨⟨⟨⟩⟩⟩; rcases b with ⟨⟨⟨⟩⟩⟩; rfl⟩

/-- `Triv` has one 1-morphism between any two objects. -/
scoped instance (a b : Triv) : Subsingleton (a ⟶ b) :=
  ⟨fun f g => by rcases f with ⟨⟨⟨⟨⟩⟩⟩⟩; rcases g with ⟨⟨⟨⟨⟩⟩⟩⟩; rfl⟩

/-- The unique 1-cell. -/
def triv1 (a b : Triv) : a ⟶ b := ⟨⟨⟨Subsingleton.elim _ _⟩⟩⟩

/-- The unique 2-isomorphism. -/
def trivIso {a b : Triv} (f g : a ⟶ b) : f ≅ g := eqToIso (Subsingleton.elim f g)

/-- Any two pseudofunctors into `Triv` are related by a strong transformation. -/
def trivTrans {B : Type*} [Bicategory B] (F G : B ⥤ᵖ Triv) : F ⟶ G where
  app _ := triv1 _ _
  naturality _ := trivIso _ _
  naturality_naturality _ := Subsingleton.elim _ _
  naturality_id _ := Subsingleton.elim _ _
  naturality_comp _ _ := Subsingleton.elim _ _

/-- Any two strong transformations into `Triv` are isomorphic. -/
def trivModIso {B : Type*} [Bicategory B] {F G : B ⥤ᵖ Triv} (η θ : F ⟶ G) : η ≅ θ :=
  Pseudofunctor.StrongTrans.isoMk (fun _ => trivIso _ _) (fun _ => Subsingleton.elim _ _)

/-- Any two pseudofunctors into `Triv` are equivalent. -/
def trivEquiv {B : Type*} [Bicategory B] (F G : B ⥤ᵖ Triv) : F ≌ G :=
  Equivalence.mkOfAdjointifyCounit (f := trivTrans F G) (g := trivTrans G F)
    (trivModIso _ _) (trivModIso _ _)

/-- The tensor with associator on `Triv`. -/
def trivS : TensorAssociator Triv :=
  ⟨(Bicategory.Prod.fst Triv Triv).toPseudofunctor, trivEquiv _ _⟩

/-- The pentagonator on `Triv`. -/
def trivπ : Pentagonator trivS :=
  ⟨fun _ _ _ _ => trivIso _ _, fun _ _ _ _ => Subsingleton.elim _ _⟩

theorem trivπ_associahedron : trivπ.Associahedron := fun _ _ _ _ _ => Subsingleton.elim _ _

/-- The unit and unitors on `Triv`. -/
def trivU : TensorUnit trivS := ⟨⟨⟨PUnit.unit⟩⟩, trivEquiv _ _, trivEquiv _ _⟩

/-- The 2-unitors on `Triv`. -/
def trivν : TwoUnitors trivU :=
  ⟨fun _ _ => trivIso _ _, fun _ _ => Subsingleton.elim _ _, fun _ _ => trivIso _ _,
    fun _ _ => Subsingleton.elim _ _, fun _ _ => trivIso _ _, fun _ _ => Subsingleton.elim _ _⟩

/-- The symmetric monoidal structure on `Triv`. -/
def trivSm : SymmetricMonoidalBicategory trivS trivπ trivπ_associahedron trivU trivν :=
  ⟨⟨⟨trivEquiv _ _, ⟨fun _ _ _ => trivIso _ _, fun _ _ _ => Subsingleton.elim _ _,
    fun _ _ _ => trivIso _ _, fun _ _ _ => Subsingleton.elim _ _⟩,
    fun _ _ _ _ => Subsingleton.elim _ _, fun _ _ _ _ => Subsingleton.elim _ _,
    fun _ _ _ _ => Subsingleton.elim _ _, fun _ _ _ => Subsingleton.elim _ _⟩,
    ⟨fun _ _ => trivIso _ _, fun _ _ => Subsingleton.elim _ _⟩,
    fun _ _ _ => Subsingleton.elim _ _, fun _ _ _ => Subsingleton.elim _ _⟩,
    fun _ _ => Subsingleton.elim _ _⟩

theorem triv_isCubical : trivS.tensor.IsCubical := by
  unfold Pseudofunctor.IsCubical
  exact ⟨fun _ => ⟨Subsingleton.elim _ _, Iso.ext (Subsingleton.elim _ _)⟩,
    fun _ _ _ => ⟨Subsingleton.elim _ _, Iso.ext (Subsingleton.elim _ _)⟩,
    fun _ _ _ => ⟨Subsingleton.elim _ _, Iso.ext (Subsingleton.elim _ _)⟩⟩

theorem triv_isGrayMonoid : IsGrayMonoid trivS trivπ trivν := by
  constructor <;> intros <;> first
    | exact triv_isCubical
    | exact Subsingleton.elim _ _
    | exact ⟨Subsingleton.elim _ _, Iso.ext (Subsingleton.elim _ _)⟩
    | exact ⟨Subsingleton.elim _ _, Subsingleton.elim _ _⟩

theorem triv_isCransSemistrict : IsCransSemistrict trivSm := by
  constructor <;> intros <;> first
    | exact triv_isGrayMonoid
    | exact ⟨Subsingleton.elim _ _, Iso.ext (Subsingleton.elim _ _)⟩
    | exact ⟨Subsingleton.elim _ _, Subsingleton.elim _ _⟩

/-- Degenerate case: the one-object locally discrete 2-category, with its unique symmetric
monoidal structure, is quasistrict (every clause, including `β_{B,A} ∘ β_{A,B} = 1`). -/
theorem triv_isQuasistrict : IsQuasistrict trivSm := by
  constructor <;> intros <;> first
    | exact triv_isCransSemistrict
    | exact ⟨Subsingleton.elim _ _, Iso.ext (Subsingleton.elim _ _)⟩

/-- Degenerate case: the one-object locally discrete 2-category as a bundled quasistrict symmetric
monoidal 2-category. -/
def trivQuasistrict : QuasistrictSymmetricMonoidalBicat where
  carrier := Triv
  tensor := trivS
  pentagonator := trivπ
  associahedron := trivπ_associahedron
  unit := trivU
  coherentUnitors := ⟨trivν, fun _ _ _ => Subsingleton.elim _ _, fun _ _ _ => Subsingleton.elim _ _⟩
  str := trivSm
  isQuasistrict := triv_isQuasistrict

/-- Non-emptiness, at the degenerate model `Triv` only (the nondegenerate term is
`skeletalZTwoQuasistrict`): there is a small quasistrict symmetric monoidal 2-category (the
domain of `QuasistrictMonad.algebra` is nonempty). -/
theorem quasistrictSymmetricMonoidalBicat_nonempty :
    Nonempty QuasistrictSymmetricMonoidalBicat.{0, 0, 0} :=
  ⟨trivQuasistrict⟩

end Trivial

/-- In a bundled quasistrict symmetric monoidal 2-category the braiding is a 1-isomorphism on the
nose: the bundle carries quasistrictness, not only strictness. -/
theorem bundled_bApp_comp_bApp (X : QuasistrictSymmetricMonoidalBicat) (A B : X.carrier) :
    X.str.braiding.bApp A B ≫ X.str.braiding.bApp B A = 𝟙 _ :=
  bApp_comp_bApp X.isQuasistrict A B

/-- In a bundled quasistrict symmetric monoidal 2-category the hexagonator `R` is an identity:
the bundle carries (QS.1), which a bundled strict symmetric monoidal 2-category need not
satisfy (on the 2-category of Example 2.30 there is a symmetric monoidal structure whose
hexagonators are not identities). -/
theorem bundled_hexR_eq (X : QuasistrictSymmetricMonoidalBicat) (A B C : X.carrier) :
    ∃ e, X.str.hexagonators.hexR A B C = eqToIso e :=
  X.isQuasistrict.hexR_eq A B C

section Associator

/-- One generating object; the generating 1-morphisms `s → t` are the maps `ℕ^s → ℕ^t`. -/
def natOps : QuasistrictComputad₁.{0} :=
  ⟨Unit, fun s t => (Fin s.length → ℕ) → (Fin t.length → ℕ)⟩

/-- Evaluation of a decomposition of `natOps` (permutations permute, generators act). -/
def evalPath : {a b : List natOps.gen₀} → natOps.Path a b →
    (Fin a.length → ℕ) → (Fin b.length → ℕ)
  | _, _, .nil α, v => v ∘ α.toEquiv
  | _, _, .cons (u := u) (s := s) (t := t) α f p, v =>
    let w := v ∘ α.toEquiv
    evalPath p fun i => Sum.elim (fun j => w ((WordPerm.splitEquiv u s).symm (.inl j)))
      (f fun j => w ((WordPerm.splitEquiv u s).symm (.inr j))) (WordPerm.splitEquiv u t i)

/-- Truncated subtraction `(x, y) ↦ x - y` as a generator `X ⊗ X → X` of `natOps`. -/
def natSub : natOps.gen₁ [(), ()] [()] :=
  fun v _ => v ⟨0, by decide⟩ - v ⟨1, by decide⟩

/-- The source `M ∘ (M ⊗ id)` of the associator evaluates, for `M = -`, to `(x - y) - z`:
`(10 - 3) - 2 = 5`. -/
theorem associatorSource_natSub :
    evalPath (QuasistrictComputad₁.associatorSource (G := natOps) () natSub)
      (![10, 3, 2] : Fin 3 → ℕ) ⟨0, by decide⟩ = 5 := by
  rfl

/-- The target `M ∘ (id ⊗ M)` of the associator evaluates, for `M = -`, to `x - (y - z)`:
`10 - (3 - 2) = 9`. -/
theorem associatorTarget_natSub :
    evalPath (QuasistrictComputad₁.associatorTarget (G := natOps) () natSub)
      (![10, 3, 2] : Fin 3 → ℕ) ⟨0, by decide⟩ = 9 := by
  rfl

end Associator

section Interchangor

variable {P : QuasistrictComputad₂.{u}}

/-- An interchangor generator `ϕ_{f,g}` is a composite of interchangors. -/
theorem isInterchangorComposite_interchangorGenerator {a a' b b' : List P.gen₀}
    (f : P.gen₁ a a') (g : P.gen₁ b b') :
    (QuasistrictComputad₂.interchangorGenerator P f g).IsInterchangorComposite :=
  trivial

/-- A whiskered interchangor generator is a composite of interchangors. -/
theorem isInterchangorComposite_whiskerLeft {c a a' b b' : List P.gen₀}
    (k : P.Hom₁ c ([] ++ (b ++ a))) (f : P.gen₁ a a') (g : P.gen₁ b b') :
    (QuasistrictComputad₂.Cell₂.whiskerLeft k
      (QuasistrictComputad₂.interchangorGenerator P f g)).IsInterchangorComposite :=
  trivial

/-- A generating 2-morphism `id_u ⊗ α` (`α ∈ G₂`) is not a composite of interchangors. -/
theorem not_isInterchangorComposite_gen (u : List P.gen₀) {a b : List P.gen₀}
    {p q : P.Path a b} (α : P.gen₂ p q) :
    ¬ (QuasistrictComputad₂.Cell₂.gen u α).IsInterchangorComposite :=
  fun h => h

/-- A vertical composite with a generating 2-morphism `id_u ⊗ α` (`α ∈ G₂`) is not a composite
of interchangors, even after an identity. -/
theorem not_isInterchangorComposite_vcomp_gen (u : List P.gen₀) {a b : List P.gen₀}
    {p q : P.Path a b} (α : P.gen₂ p q) :
    ¬ (QuasistrictComputad₂.Cell₂.vcomp (QuasistrictComputad₂.Cell₂.id _)
      (QuasistrictComputad₂.Cell₂.gen u α)).IsInterchangorComposite :=
  fun h => h.2

/-- The generating 1-morphisms of a decomposition, in order of application. -/
def pathGens {G : QuasistrictComputad₁.{u}} :
    {a b : List G.gen₀} → G.Path a b → List (Σ s t : List G.gen₀, G.gen₁ s t)
  | _, _, .nil _ => []
  | _, _, .cons (s := s) (t := t) _ f p => ⟨s, t, f⟩ :: pathGens p

theorem pathGens_precomp {G : QuasistrictComputad₁.{u}} {a a' b : List G.gen₀}
    (σ : WordPerm a' a) (p : G.Path a b) : pathGens (p.precomp σ) = pathGens p := by
  cases p <;> rfl

/-- The generating 1-morphisms of a 1-morphism of Fqs (sliding does not change them). -/
def hom₁Gens {G : QuasistrictComputad₁.{u}} {a b : List G.gen₀} :
    G.Hom₁ a b → List (Σ s t : List G.gen₀, G.gen₁ s t) :=
  Quot.lift pathGens fun _ _ h => by
    induction h with
    | slide α f φ p => exact congrArg (_ :: ·) (pathGens_precomp _ p)
    | cons α f _ ih => exact congrArg (_ :: ·) ih

/-- The generator sequences of the source and target of a generated 2-morphism. -/
def cellGens {a b : List P.gen₀} {f g : P.Hom₁ a b} (_ : QuasistrictComputad₂.Cell₂ P f g) :
    List (Σ s t : List P.gen₀, P.gen₁ s t) × List (Σ s t : List P.gen₀, P.gen₁ s t) :=
  (hom₁Gens f, hom₁Gens g)

/-- Orientation: the interchangor generator on `b ++ a` goes from applying `g` (on `b`) then
`f` (on `a`) to applying `f` then `g`. -/
theorem cellGens_interchangorGenerator {a a' b b' : List P.gen₀} (f : P.gen₁ a a')
    (g : P.gen₁ b b') :
    cellGens (QuasistrictComputad₂.interchangorGenerator P f g) =
      ([⟨b, b', g⟩, ⟨a, a', f⟩], [⟨a, a', f⟩, ⟨b, b', g⟩]) :=
  rfl

end Interchangor

end CategoryTheory.Bicategory.QuasistrictMonadSanity

namespace CategoryTheory.Bicategory.QuasistrictMonadSanity

section SkeletalZTwo

open scoped CategoryTheory.Bicategory.SkeletalZTwo

/-- Schommer-Pries' Example 2.30 is quasistrict. The term is the skeletal 2-category `S` with one
object, 1-morphisms `id` and `f` (the elements `0`, `1` of `ℤ/2`, composition and `⊗` both
addition, `f ≫ f = id`), and on each 1-morphism two endo-2-morphisms (labels in `ℤ/2`); the
composition cell of `⊗` at `(f₁, g₁)` then `(f₂, g₂)` is labelled `g₁ f₂`, the braiding cell
`β_{f,g}` is labelled `f g`, every other structure cell is an identity. QS.2 is in earnest: the
label `f g` vanishes when a factor is `id`, and `β_{f,f}` is not an identity. The only braiding
component `β_{1,1}` is `id`, so at this term QS.3 is the inherited cubicality, `hexR_eq` and
`hexS_eq` are the inherited unit clauses of CSS.2, and `β ∘ β = 1` reads `id = id`;
`fullTwist_eq` says that a 2-cell which could carry the label `1` carries `0`.
On this tensor and braiding the symmetric monoidal axioms force the label of the stored
syllepsis cell to be the label of the counit of the braiding
(`SkeletalZTwo.syllepsisTwist_forced`), here `0`; the structure with the other counit is
`skeletalZTwoTwist_isQuasistrict`.
The type of objects is one-point, as the source prints; the model lives in its 1-cells and
2-cells.
See more: Schommer-Pries, The classification of two-dimensional extended TQFTs, Example 2.30,
printed p. 120. -/
theorem skeletalZTwo_isQuasistrict : IsQuasistrict SkeletalZTwo.symmetricMonoidal where
  toIsCransSemistrict := SkeletalZTwo.isCransSemistrict
  hexR_eq := SkeletalZTwo.hexR_eq
  hexS_eq := SkeletalZTwo.hexS_eq
  fullTwist_eq := SkeletalZTwo.fullTwist_eq
  bNat_id_left := SkeletalZTwo.bNat_id_left
  bNat_id_right := SkeletalZTwo.bNat_id_right
  mapComp_bApp_fst := SkeletalZTwo.mapComp_bApp_fst
  mapComp_bApp_snd := SkeletalZTwo.mapComp_bApp_snd

/-- Schommer-Pries' Example 2.30, the skeletal quasistrict symmetric monoidal 2-category `S` with
one object, 1-morphisms `id` and `f` with `f ≫ f = id`, and `β_{f,f}` not an identity, bundled.
The type of objects has one point, as the source prints; the 2-category has two 1-cells and four
2-cells and is not the terminal one.
See more: Schommer-Pries, The classification of two-dimensional extended TQFTs, Example 2.30,
printed p. 120. -/
def skeletalZTwoQuasistrict : QuasistrictSymmetricMonoidalBicat where
  carrier := SkeletalZTwo.Pt
  tensor := SkeletalZTwo.tensorAssociator
  pentagonator := SkeletalZTwo.pentagonator
  associahedron := SkeletalZTwo.pentagonator_associahedron
  unit := SkeletalZTwo.tensorUnit
  coherentUnitors := ⟨SkeletalZTwo.twoUnitors, fun _ _ _ => rfl, fun _ _ _ => rfl⟩
  str := SkeletalZTwo.symmetricMonoidal
  isQuasistrict := skeletalZTwo_isQuasistrict

/-- Example 2.30 as an existence statement: there is a quasistrict symmetric monoidal 2-category
with one object, 1-morphisms exactly `id` and `f`, `f ≫ f = id`, and `β_{f,f}` not an identity.
See more: Schommer-Pries, The classification of two-dimensional extended TQFTs, Example 2.30,
printed p. 120. -/
theorem exists_quasistrict_bNat_ne :
    ∃ X : QuasistrictSymmetricMonoidalBicat.{0, 0, 0}, (∀ A : X.carrier, A = X.unit.unit) ∧
      ∃ f : X.unit.unit ⟶ X.unit.unit, f ≠ 𝟙 _ ∧ f ≫ f = 𝟙 _ ∧
        (∀ g : X.unit.unit ⟶ X.unit.unit, g = 𝟙 _ ∨ g = f) ∧
        ¬ ∃ e, X.str.braiding.bNat f f = eqToIso e :=
  ⟨skeletalZTwoQuasistrict, fun A => by cases A; rfl, SkeletalZTwo.oneCell,
    SkeletalZTwo.oneCell_ne_id_and_sq.1, SkeletalZTwo.oneCell_ne_id_and_sq.2,
    SkeletalZTwo.eq_id_or_oneCell, SkeletalZTwo.bNat_oneCell_ne⟩

/-- Lemma 2.29, left half of its final statement, at Example 2.30. Here `β_{a,b} = id`, so this is
`bNat_id_left` (QS.2) again.
See more: Schommer-Pries, The classification of two-dimensional extended TQFTs, Lemma 2.29,
printed p. 119. -/
theorem skeletalZTwo_bNat_bApp_left {a b Y : SkeletalZTwo.Pt}
    (f' : SkeletalZTwo.tensorAssociator.tensorObj b a ⟶ Y) :
    ∃ e, SkeletalZTwo.symmetricMonoidal.braiding.bNat
      (SkeletalZTwo.symmetricMonoidal.braiding.bApp a b) f' = eqToIso e :=
  SkeletalZTwo.bNat_bApp_left f'

/-- Separation from the degenerate term `triv_isQuasistrict`: at Example 2.30 the braiding cell
`β_{f,f}` and the interchanger `φ⊗_{(f,id),(id,f)}` are not identities, so the conclusions of
QS.2 and of cubicality (which QS.3 is here, as `β_{1,1} = id`) fail without their hypotheses;
this separates the model from `Triv` and is not a non-example of `IsQuasistrict`. On `Triv`
every braiding cell is an identity. -/
theorem skeletalZTwo_separates_triv :
    (¬ ∃ e, SkeletalZTwo.symmetricMonoidal.braiding.bNat SkeletalZTwo.oneCell
      SkeletalZTwo.oneCell = eqToIso e) ∧
    (¬ ∃ e, SkeletalZTwo.tensorAssociator.tensor.mapComp
      (𝟙 SkeletalZTwo.Pt.pt ×ₘ SkeletalZTwo.oneCell)
      (SkeletalZTwo.oneCell ×ₘ 𝟙 SkeletalZTwo.Pt.pt) = eqToIso e) ∧
    ∀ {A B A' B' : Triv} (f : A ⟶ A') (g : B ⟶ B'), ∃ e, trivSm.braiding.bNat f g = eqToIso e :=
  ⟨SkeletalZTwo.bNat_oneCell_ne, SkeletalZTwo.mapComp_oneCell_ne,
    fun _ _ => ⟨Subsingleton.elim _ _, Iso.ext (Subsingleton.elim _ _)⟩⟩

/-- Lemma 2.29 at Example 2.30, against the interchangor: the braiding cell `β_{f,g}` carries the
label of the interchangor `ϕ_{f,g}`, the composite of the coherence cells of `⊗` at `(1, g)`,
`(f, 1)` and at `(f, 1)`, `(1, g)`; so the braiding cells are determined by the cells
`φ⊗_{(f,id),(id,g)}` (the braiding components here are identities).
See more: Schommer-Pries, The classification of two-dimensional extended TQFTs, Lemma 2.29,
printed p. 119, and Example 2.30, printed p. 120. -/
theorem skeletalZTwo_bNat_lbl_eq_interchangor (f g : SkeletalZTwo.Pt.pt ⟶ SkeletalZTwo.Pt.pt) :
    (SkeletalZTwo.symmetricMonoidal.braiding.bNat f g).hom.lbl =
      (interchangor SkeletalZTwo.tensorAssociator f g).lbl := by
  rw [interchangor, SkeletalZTwo.lbl_comp', SkeletalZTwo.lbl_comp', SkeletalZTwo.lbl_eqToHom']
  revert f g
  show ∀ f g : ZMod 2, f * g = g * f + (0 + 0 * 0)
  decide

/-- Lemma 2.29 at Example 2.30, its determination statement: the braiding cell `β_{f,g}` has the
label of the coherence cell `φ⊗_{(f,id),(id,g)}`, and every coherence cell
`φ⊗_{(f₂,g₂),(f₁,g₁)}` of `⊗` has the label of `φ⊗_{(f₂,id),(id,g₁)}`.
See more: Schommer-Pries, The classification of two-dimensional extended TQFTs, Lemma 2.29,
printed p. 119, and Example 2.30, printed p. 120. -/
theorem skeletalZTwo_coherence_determined
    (f g f₁ g₁ f₂ g₂ : SkeletalZTwo.Pt.pt ⟶ SkeletalZTwo.Pt.pt) :
    (SkeletalZTwo.symmetricMonoidal.braiding.bNat f g).hom.lbl =
        (SkeletalZTwo.tensorAssociator.tensor.mapComp (𝟙 SkeletalZTwo.Pt.pt ×ₘ g)
          (f ×ₘ 𝟙 SkeletalZTwo.Pt.pt)).hom.lbl ∧
      (SkeletalZTwo.tensorAssociator.tensor.mapComp (f₁ ×ₘ g₁) (f₂ ×ₘ g₂)).hom.lbl =
        (SkeletalZTwo.tensorAssociator.tensor.mapComp (𝟙 SkeletalZTwo.Pt.pt ×ₘ g₁)
          (f₂ ×ₘ 𝟙 SkeletalZTwo.Pt.pt)).hom.lbl :=
  ⟨mul_comm (SkeletalZTwo.val f) (SkeletalZTwo.val g), rfl⟩

/-- At Example 2.30 every endomorphism of the identity 1-morphism is the identity 2-morphism or
has the label of the braiding cell `β_{f,f}`: so at most two, the identity and `β_{f,f}`
(which is not an identity, `skeletalZTwo_separates_triv`).
See more: Schommer-Pries, The classification of two-dimensional extended TQFTs, Example 2.30,
printed p. 120. -/
theorem skeletalZTwo_end_id (x : 𝟙 SkeletalZTwo.Pt.pt ⟶ 𝟙 SkeletalZTwo.Pt.pt) :
    x = 𝟙 _ ∨ x.lbl = (SkeletalZTwo.symmetricMonoidal.braiding.bNat SkeletalZTwo.oneCell
      SkeletalZTwo.oneCell).hom.lbl := by
  have h : x.lbl = 0 ∨ x.lbl = 1 := by
    generalize x.lbl = l
    revert l
    decide
  rcases h with h | h
  · exact Or.inl (SkeletalZTwo.cell_ext h)
  · exact Or.inr (h.trans (by decide))

/-- A non-example on the carrier of Example 2.30: the symmetric monoidal structure with the same
tensor, braiding and syllepsis but hexagonators `R` and `S` labelled `1` is not quasistrict, as
QS.1 fails for `R`. (The one object is the unit, so this also breaks the unit clauses of CSS.2;
a syllepsis labelled `1` over this braiding is excluded by (SM4) and (SM6.i),
`SkeletalZTwo.syllepsisLbl_forced`.) -/
theorem skeletalZTwoOne_not_isQuasistrict :
    ¬ IsQuasistrict SkeletalZTwo.symmetricMonoidalOne :=
  fun h => SkeletalZTwo.hexROne_ne (h.hexR_eq _ _ _)

/-- The carrier of Example 2.30 with the symmetric monoidal structure whose hexagonators `R` and
`S` are labelled `1`, bundled as a symmetric monoidal bicategory. -/
def skeletalZTwoOne : SymmetricMonoidalBicat.{0, 0, 0} where
  carrier := SkeletalZTwo.Pt
  tensor := SkeletalZTwo.tensorAssociator
  pentagonator := SkeletalZTwo.pentagonator
  associahedron := SkeletalZTwo.pentagonator_associahedron
  unit := SkeletalZTwo.tensorUnit
  coherentUnitors := ⟨SkeletalZTwo.twoUnitors, fun _ _ _ => rfl, fun _ _ _ => rfl⟩
  str := SkeletalZTwo.symmetricMonoidalOne

/-- A non-example of the bundle: no bundled quasistrict symmetric monoidal 2-category has
`skeletalZTwoOne` as its underlying symmetric monoidal bicategory, although that bicategory is
a strict 2-category, since its hexagonator `R` is not an identity. The bundle carries the
property (QS.1), not only the data and strictness. -/
theorem skeletalZTwoOne_not_bundled :
    ¬ ∃ X : QuasistrictSymmetricMonoidalBicat, X.toSymmetricMonoidalBicat = skeletalZTwoOne := by
  rintro ⟨X, hX⟩
  obtain ⟨B, hq⟩ := X
  subst hX
  exact SkeletalZTwo.hexROne_ne (hq.hexR_eq _ _ _)

/-- The clause on the syllepsis does not see the adjoint inverse chosen for the braiding.  On
the carrier of Example 2.30, with the same tensor product, braiding cells and hexagonators, let
the unit and the counit of the adjoint equivalence of the braiding, and with them the stored
syllepsis cell `β ⇒ β•`, be the non-identity 2-cells (`SkeletalZTwo.symmetricMonoidalTwist`).
The full twist `β ∘ β ⇒ 1` of this structure is again an identity, and the structure is
quasistrict. -/
theorem skeletalZTwoTwist_isQuasistrict : IsQuasistrict SkeletalZTwo.symmetricMonoidalTwist where
  toIsCransSemistrict := SkeletalZTwo.isCransSemistrict_twist
  hexR_eq := SkeletalZTwo.hexR_eq_twist
  hexS_eq := SkeletalZTwo.hexS_eq_twist
  fullTwist_eq := SkeletalZTwo.fullTwist_eq_twist
  bNat_id_left := SkeletalZTwo.bNat_id_left_twist
  bNat_id_right := SkeletalZTwo.bNat_id_right_twist
  mapComp_bApp_fst := SkeletalZTwo.mapComp_bApp_fst_twist
  mapComp_bApp_snd := SkeletalZTwo.mapComp_bApp_snd_twist

/-- The stored syllepsis cell `β ⇒ β•` is not part of the condition.  In the quasistrict
structure of Example 2.30 the stored cell is an identity. -/
theorem skeletalZTwo_syllepsis_app :
    IsQuasistrict SkeletalZTwo.symmetricMonoidal ∧
      ∀ A B, ∃ e, SkeletalZTwo.symmetricMonoidal.syllepsis.app A B = eqToIso e :=
  ⟨skeletalZTwo_isQuasistrict, SkeletalZTwo.syllepsis_eq⟩

/-- In the quasistrict structure `skeletalZTwoTwist_isQuasistrict` on the same carrier the
stored syllepsis cell `β ⇒ β•` is not an identity. -/
theorem skeletalZTwoTwist_syllepsis_app :
    IsQuasistrict SkeletalZTwo.symmetricMonoidalTwist ∧
      ¬ ∃ e, SkeletalZTwo.symmetricMonoidalTwist.syllepsis.app SkeletalZTwo.Pt.pt
        SkeletalZTwo.Pt.pt = eqToIso e :=
  ⟨skeletalZTwoTwist_isQuasistrict, SkeletalZTwo.syllepsis_ne_twist⟩

end SkeletalZTwo

end CategoryTheory.Bicategory.QuasistrictMonadSanity

