/-
The tautological model of a presentation in a bicategory of classes of paragraphs.
-/
import Canon.Lemmas.Bicategory.FreeSymmetric.RoundTrip
import Canon.Lemmas.Bicategory.FreeSymmetric.Transfer
import Canon.Lemmas.Bicategory.FreeSymmetric.IdInverse

/-!
# The tautological values and model

Let `r` be an admissible congruence on the paragraphs of a symmetric monoidal 2-computad, and
`quotient r h` the symmetric monoidal bicategory of binary words, binary sentences and classes
of paragraphs under `r`. Reading every generator, and every formal inverse `I_u*` of an identity
symbol, as itself gives values in `quotient r h`, and under these values every binary word has
itself as value, every binary sentence itself, and every paragraph its class.

In a model the formal inverse `I_u*` is read as the identity. If `r` contains the relations of
a presentation `P`, conjugating by the isomorphisms `θ : 𝟙 ≅ I_u*` turns these values into a
model of `P`, the *tautological model*, in which two paragraphs have the same value exactly when
`r` relates them.

* `SymmetricMonoidalComputad.evalWord_taut`, `evalSentence_taut`, `evalParagraph_taut`: the
  values of words, sentences and paragraphs.
* `SymmetricMonoidalComputad.evalWord_taut_bijective`, `evalSentence_taut_bijective`,
  `evalParagraph_taut_surjective`, `evalParagraph_taut_eq_iff`: the evaluation is bijective on
  words and on sentences, and on classes of paragraphs.
* `SymmetricMonoidalPresentation.tautModel`: the tautological model, with
  `tautModel_paragraph_eq_iff`.
-/

universe v u

open CategoryTheory Bicategory
open scoped Pseudofunctor.StrongTrans CategoryTheory.Prod

namespace CategoryTheory.Bicategory

/-- The counit of an adjoint inverse `g` of an identity 1-cell is determined by the unit. -/
theorem counit_eq_of_leftZigzagIso_id {B : Type*} [Bicategory B] {a : B} {g : a ⟶ a}
    (η : 𝟙 a ≅ 𝟙 a ≫ g) (ε : g ≫ 𝟙 a ≅ 𝟙 a)
    (tri : leftZigzagIso η ε = λ_ (𝟙 a) ≪≫ (ρ_ (𝟙 a)).symm) :
    ρ_ g ≪≫ (η ≪≫ λ_ g).symm = ε := by
  apply Iso.ext
  have tri' : η.hom ▷ 𝟙 a ≫ (α_ (𝟙 a) g (𝟙 a)).hom ≫ 𝟙 a ◁ ε.hom =
      (λ_ (𝟙 a)).hom ≫ (ρ_ (𝟙 a)).inv := by
    have := congrArg Iso.hom tri
    simpa [leftZigzagIso, leftZigzag, bicategoricalComp, bicategoricalIsoComp] using this
  have key : 𝟙 a ◁ ε.hom = (α_ (𝟙 a) g (𝟙 a)).inv ≫ η.inv ▷ 𝟙 a ≫ (λ_ (𝟙 a)).hom ≫
      (ρ_ (𝟙 a)).inv := by
    rw [← tri']
    simp
  symm
  calc ε.hom = 𝟙 _ ⊗≫ (𝟙 a ◁ ε.hom) ⊗≫ 𝟙 _ := by bicategory
    _ = 𝟙 _ ⊗≫ η.inv ▷ 𝟙 a ⊗≫ 𝟙 _ := by rw [key]; bicategory
    _ = (ρ_ g ≪≫ (η ≪≫ λ_ g).symm).hom := by
      simp only [Iso.trans_hom, Iso.symm_hom, Iso.trans_inv]
      bicategory

section Relabel

variable {G₀ : Type u} {G₁ : FreeMonoidalCategory G₀ → FreeMonoidalCategory G₀ → Type u}

/-- An expression in a function `e` on binary words that fixes every word is the expression in
the identity function. -/
theorem heq_relabel₁ {T : (FreeMonoidalCategory G₀ → FreeMonoidalCategory G₀) → Sort v}
    (Φ : ∀ e, T e) (e : FreeMonoidalCategory G₀ → FreeMonoidalCategory G₀) (he : ∀ a, e a = a) :
    HEq (Φ e) (Φ id) := by
  obtain rfl : e = id := funext he
  rfl

/-- An expression in a function `e` on binary words and a function `es` on binary sentences
that fix every word and every sentence is the expression in the identity functions. -/
theorem heq_relabel₂
    {T : ∀ e : FreeMonoidalCategory G₀ → FreeMonoidalCategory G₀,
      (∀ a b : FreeMonoidalCategory G₀, BinarySentence G₁ a b → BinarySentence G₁ (e a) (e b)) →
        Sort v}
    (Φ : ∀ e es, T e es) (e : FreeMonoidalCategory G₀ → FreeMonoidalCategory G₀)
    (es : ∀ a b : FreeMonoidalCategory G₀, BinarySentence G₁ a b → BinarySentence G₁ (e a) (e b))
    (he : ∀ a, e a = a) (hes : ∀ (a b : FreeMonoidalCategory G₀) (s : BinarySentence G₁ a b),
      HEq (es a b s) s) :
    HEq (Φ e es) (Φ id fun _ _ s => s) := by
  obtain rfl : e = id := funext he
  obtain rfl : es = fun _ _ s => s := by
    funext a b s
    exact eq_of_heq (hes a b s)
  rfl

/-- A composite of binary sentences over relabelled words that agree with given sentences is
their composite. -/
theorem comp_heq_of_relabel (e : FreeMonoidalCategory G₀ → FreeMonoidalCategory G₀)
    (he : ∀ a, e a = a) {a b c : FreeMonoidalCategory G₀} {f : BinarySentence G₁ b c}
    {g : BinarySentence G₁ a b} {f' : BinarySentence G₁ (e b) (e c)}
    {g' : BinarySentence G₁ (e a) (e b)} (hf : HEq f' f) (hg : HEq g' g) :
    HEq (f'.comp g') (f.comp g) := by
  obtain rfl : e = id := funext he
  cases hf
  cases hg
  rfl

/-- A tensor product of binary sentences over relabelled words that agree with given sentences
is their tensor product. -/
theorem tensor_heq_of_relabel (e : FreeMonoidalCategory G₀ → FreeMonoidalCategory G₀)
    (he : ∀ a, e a = a) {a b a' b' : FreeMonoidalCategory G₀} {f : BinarySentence G₁ a b}
    {g : BinarySentence G₁ a' b'} {f' : BinarySentence G₁ (e a) (e b)}
    {g' : BinarySentence G₁ (e a') (e b')} (hf : HEq f' f) (hg : HEq g' g) :
    HEq (f'.tensor g') (f.tensor g) := by
  obtain rfl : e = id := funext he
  cases hf
  cases hg
  rfl

/-- A function that is the identity up to an equality of its source and target is bijective. -/
theorem bijective_of_heq {α β : Sort v} (F : α → β) (hαβ : α = β) (hF : ∀ x, HEq (F x) x) :
    Function.Bijective F := by
  subst hαβ
  obtain rfl : F = id := funext fun x => eq_of_heq (hF x)
  exact Function.bijective_id

/-- A function that is a surjection up to an equality of the targets is surjective. -/
theorem surjective_of_heq {α β γ : Sort v} (F : α → γ) (q : α → β) (hq : Function.Surjective q)
    (hβγ : β = γ) (hF : ∀ x, HEq (F x) (q x)) : Function.Surjective F := by
  subst hβγ
  obtain rfl : F = q := funext fun x => eq_of_heq (hF x)
  exact hq

end Relabel

namespace SymmetricMonoidalComputad

variable {G : SymmetricMonoidalComputad.{u}} {r : ParRel G}

section RelabelHom₂

variable (hc : IsCongruence r) (e : FreeMonoidalCategory G.gen₀ → FreeMonoidalCategory G.gen₀)
  (es : ∀ a b : FreeMonoidalCategory G.gen₀, BinarySentence G.gen₁ a b →
    BinarySentence G.gen₁ (e a) (e b))
  (he : ∀ a, e a = a)
  (hes : ∀ (a b : FreeMonoidalCategory G.gen₀) (s : BinarySentence G.gen₁ a b),
    HEq (es a b s) s)
include he hes

/-- A vertical composite of classes over relabelled sentences that agree with given classes is
their vertical composite. -/
theorem Hom₂.vcomp_heq_of_relabel {a b : FreeMonoidalCategory G.gen₀}
    {f g k : BinarySentence G.gen₁ a b} {η : Hom₂ r f g} {θ : Hom₂ r g k}
    {η' : Hom₂ r (es _ _ f) (es _ _ g)} {θ' : Hom₂ r (es _ _ g) (es _ _ k)} (hη : HEq η' η) (hθ : HEq θ' θ) :
    HEq (Hom₂.vcomp hc η' θ') (Hom₂.vcomp hc η θ) := by
  obtain rfl : e = id := funext he
  obtain rfl : es = fun _ _ s => s := by
    funext a b s
    exact eq_of_heq (hes a b s)
  cases hη
  cases hθ
  rfl

/-- A horizontal composite of classes over relabelled sentences that agree with given classes
is their horizontal composite. -/
theorem Hom₂.hcomp_heq_of_relabel {a b c : FreeMonoidalCategory G.gen₀}
    {f g : BinarySentence G.gen₁ b c} {f' g' : BinarySentence G.gen₁ a b} {η : Hom₂ r f g}
    {θ : Hom₂ r f' g'} {η' : Hom₂ r (es _ _ f) (es _ _ g)} {θ' : Hom₂ r (es _ _ f') (es _ _ g')}
    (hη : HEq η' η) (hθ : HEq θ' θ) :
    HEq (Hom₂.hcomp hc η' θ') (Hom₂.hcomp hc η θ) := by
  obtain rfl : e = id := funext he
  obtain rfl : es = fun _ _ s => s := by
    funext a b s
    exact eq_of_heq (hes a b s)
  cases hη
  cases hθ
  rfl

/-- A tensor product of classes over relabelled sentences that agree with given classes is
their tensor product. -/
theorem Hom₂.tensor_heq_of_relabel {a b a' b' : FreeMonoidalCategory G.gen₀}
    {f g : BinarySentence G.gen₁ a b} {f' g' : BinarySentence G.gen₁ a' b'} {η : Hom₂ r f g}
    {θ : Hom₂ r f' g'} {η' : Hom₂ r (es _ _ f) (es _ _ g)} {θ' : Hom₂ r (es _ _ f') (es _ _ g')}
    (hη : HEq η' η) (hθ : HEq θ' θ) :
    HEq (Hom₂.tensor hc η' θ') (Hom₂.tensor hc η θ) := by
  obtain rfl : e = id := funext he
  obtain rfl : es = fun _ _ s => s := by
    funext a b s
    exact eq_of_heq (hes a b s)
  cases hη
  cases hθ
  rfl

end RelabelHom₂

variable (h : IsAdmissible r)

/-- In the bicategory of classes, the 2-unitor `μ` in the form of Table 2.5 is the class of the
symbol `μ`. -/
theorem quotient_middleUnitorIso (a b : FreeMonoidalCategory G.gen₀) :
    (quotient r h).middleUnitorIso a b = symIso h.fst (.middleUnitor a b) :=
  whiskerLeftIso_isoOfLeftInverse _ _ _
    ((quotient r h).monoidal.whiskerTensorRight_rightZigzag _ _
      ((quotient r h).monoidal.tensorUnit.rightUnitor.appAdjunction a).left_triangle
      ((quotient r h).monoidal.tensorUnit.rightUnitor.appAdjunction a).right_triangle b)

/-- In the bicategory of classes, the 2-unitor `ρ` in the form of Table 2.5 is the class of the
symbol `ρ`. -/
theorem quotient_rightUnitorIso₂ (a b : FreeMonoidalCategory G.gen₀) :
    (quotient r h).rightUnitorIso₂ a b = symIso h.fst (.rightUnitor₂ a b) :=
  doubleMate_isoOfLeftInverse (symIso h.fst (.rightUnitor₂ a b)) _ _ _ _
    ((quotient r h).monoidal.tensorUnit.rightUnitor.appAdjunction
      ((quotient r h).monoidal.tensorObj a b)).right_triangle
    (rightZigzag_inv_of_leftZigzag _ _
      ((quotient r h).monoidal.whiskerTensorLeft_leftZigzag a
        ((quotient r h).monoidal.tensorUnit.rightUnitor.counitAppIso b).symm
        ((quotient r h).monoidal.tensorUnit.rightUnitor.unitAppIso b).symm
        (leftZigzag_inv_of_rightZigzag _ _
          ((quotient r h).monoidal.tensorUnit.rightUnitor.appAdjunction b).right_triangle)
        (rightZigzag_inv_of_leftZigzag _ _
          ((quotient r h).monoidal.tensorUnit.rightUnitor.appAdjunction b).left_triangle)))

/-- In the bicategory of classes, the full twist is the inverse of the class of the symbol
`σ`. -/
theorem quotient_fullTwistIso (a b : FreeMonoidalCategory G.gen₀) :
    (quotient r h).symmetric.syllepsis.fullTwistIso a b =
      (symIso h.fst (.syllepsis a b)).symm :=
  whiskerRightIso_isoOfRightInverse _ _ _
    ((quotient r h).symmetric.braiding.bAdjunction b a).left_triangle

/-- The tautological values of the generating objects in the bicategory of classes. -/
def tautObj (h : IsAdmissible r) : G.gen₀ → (quotient r h).carrier :=
  fun x => FreeMonoidalCategory.of x

/-- Under the tautological values, the value of a binary word is the word. -/
theorem evalWord_taut : ∀ a : FreeMonoidalCategory G.gen₀,
    (quotient r h).evalWord (tautObj h) a = a
  | .of _ => rfl
  | .unit => rfl
  | .tensor a b => congrArg₂ FreeMonoidalCategory.tensor (evalWord_taut a) (evalWord_taut b)

/-- The tautological value of the formal inverse `I_a*` of an identity symbol. -/
def tautIdInv (a : FreeMonoidalCategory G.gen₀) :
    (quotient r h).evalWord (tautObj h) a ⟶ (quotient r h).evalWord (tautObj h) a :=
  (BinarySentence.word (.symInv (.id ((quotient r h).evalWord (tautObj h) a))) :
    BinarySentence G.gen₁ _ _)

/-- The isomorphism from the identity to the tautological value of `I_a*`, given by `η`. -/
def tautIdInvIso (a : FreeMonoidalCategory G.gen₀) :
    𝟙 ((quotient r h).evalWord (tautObj h) a) ≅ tautIdInv h a :=
  (symIso h.fst (.unit (.id ((quotient r h).evalWord (tautObj h) a))) :
    𝟙 ((quotient r h).evalWord (tautObj h) a) ≅
      𝟙 ((quotient r h).evalWord (tautObj h) a) ≫ tautIdInv h a) ≪≫ λ_ (tautIdInv h a)

/-- The tautological values of the generating 1-morphisms. -/
def tautHom {a b : FreeMonoidalCategory G.gen₀} (f : G.gen₁ a b) :
    (quotient r h).evalWord (tautObj h) a ⟶ (quotient r h).evalWord (tautObj h) b :=
  cast (congrArg₂ (BinarySentence G.gen₁) (evalWord_taut h a).symm (evalWord_taut h b).symm)
    (BinarySentence.word (.gen f))

/-- Under the tautological values, the value of a binary sentence is the sentence. -/
theorem evalSentence_taut : ∀ {a b : FreeMonoidalCategory G.gen₀} (s : BinarySentence G.gen₁ a b),
    HEq ((quotient r h).evalSentenceWith (tautObj h) (tautIdInv h) (tautHom h) s) s
  | _, _, .word (.gen _) => cast_heq _ _
  | _, _, .word (.sym (.id a)) =>
    heq_relabel₁ (fun e => (BinarySentence.word (.sym (.id (e a))) : BinarySentence G.gen₁ _ _))
      _ (evalWord_taut h)
  | _, _, .word (.sym (.assoc a b c)) =>
    heq_relabel₁ (fun e => (BinarySentence.word (.sym (.assoc (e a) (e b) (e c))) :
      BinarySentence G.gen₁ _ _)) _ (evalWord_taut h)
  | _, _, .word (.sym (.leftUnitor a)) =>
    heq_relabel₁ (fun e => (BinarySentence.word (.sym (.leftUnitor (e a))) :
      BinarySentence G.gen₁ _ _)) _ (evalWord_taut h)
  | _, _, .word (.sym (.rightUnitor a)) =>
    heq_relabel₁ (fun e => (BinarySentence.word (.sym (.rightUnitor (e a))) :
      BinarySentence G.gen₁ _ _)) _ (evalWord_taut h)
  | _, _, .word (.sym (.braid a b)) =>
    heq_relabel₁ (fun e => (BinarySentence.word (.sym (.braid (e a) (e b))) :
      BinarySentence G.gen₁ _ _)) _ (evalWord_taut h)
  | _, _, .word (.symInv (.id a)) =>
    heq_relabel₁ (fun e => (BinarySentence.word (.symInv (.id (e a))) :
      BinarySentence G.gen₁ _ _)) _ (evalWord_taut h)
  | _, _, .word (.symInv (.assoc a b c)) =>
    heq_relabel₁ (fun e => (BinarySentence.word (.symInv (.assoc (e a) (e b) (e c))) :
      BinarySentence G.gen₁ _ _)) _ (evalWord_taut h)
  | _, _, .word (.symInv (.leftUnitor a)) =>
    heq_relabel₁ (fun e => (BinarySentence.word (.symInv (.leftUnitor (e a))) :
      BinarySentence G.gen₁ _ _)) _ (evalWord_taut h)
  | _, _, .word (.symInv (.rightUnitor a)) =>
    heq_relabel₁ (fun e => (BinarySentence.word (.symInv (.rightUnitor (e a))) :
      BinarySentence G.gen₁ _ _)) _ (evalWord_taut h)
  | _, _, .word (.symInv (.braid a b)) =>
    heq_relabel₁ (fun e => (BinarySentence.word (.symInv (.braid (e a) (e b))) :
      BinarySentence G.gen₁ _ _)) _ (evalWord_taut h)
  | _, _, .comp f g =>
    comp_heq_of_relabel _ (evalWord_taut h) (evalSentence_taut f) (evalSentence_taut g)
  | _, _, .tensor f g =>
    tensor_heq_of_relabel _ (evalWord_taut h) (evalSentence_taut f) (evalSentence_taut g)

/-- The value of a binary word under the tautological values, as a binary word. -/
def tautWord (a : FreeMonoidalCategory G.gen₀) : FreeMonoidalCategory G.gen₀ :=
  (quotient r h).evalWord (tautObj h) a

/-- The value of a binary sentence under the tautological values, as a binary sentence. -/
def tautSentence (a b : FreeMonoidalCategory G.gen₀) (s : BinarySentence G.gen₁ a b) :
    BinarySentence G.gen₁ (tautWord h a) (tautWord h b) :=
  (quotient r h).evalSentenceWith (tautObj h) (tautIdInv h) (tautHom h) s

/-- The value of a binary word is the word. -/
theorem tautWord_eq (a : FreeMonoidalCategory G.gen₀) : tautWord h a = a :=
  evalWord_taut h a

/-- The value of a binary sentence is the sentence. -/
theorem tautSentence_heq (a b : FreeMonoidalCategory G.gen₀) (s : BinarySentence G.gen₁ a b) :
    HEq (tautSentence h a b s) s :=
  evalSentence_taut h s

/-- The classes of paragraphs between two sentences are the 2-cells between their values. -/
theorem hom₂_eq_taut {a b : FreeMonoidalCategory G.gen₀} (f g : BinarySentence G.gen₁ a b) :
    Hom₂ r f g = Hom₂ r (tautSentence h a b f) (tautSentence h a b g) :=
  (eq_of_heq (heq_relabel₂ (fun _ es => Hom₂ r (es a b f) (es a b g)) (tautWord h)
    (tautSentence h) (tautWord_eq h) (tautSentence_heq h))).symm

/-- The tautological values of the generating 2-morphisms. -/
def tautHom₂ {a b : FreeMonoidalCategory G.gen₀} {f g : BinarySentence G.gen₁ a b}
    (x : G.gen₂ f g) :
    (quotient r h).evalSentenceWith (tautObj h) (tautIdInv h) (tautHom h) f ⟶
      (quotient r h).evalSentenceWith (tautObj h) (tautIdInv h) (tautHom h) g :=
  cast (hom₂_eq_taut h f g) (Quot.mk _ (.single (.word (.gen x))) : Hom₂ r f g)

/-- The class of the symbol `id_f` is the identity 2-cell. -/
theorem symIso_id {h₁ : Laws₁ r} {a b : Carrier r h₁} (f : a ⟶ b) :
    symIso h₁ (.id f) = Iso.refl f :=
  Iso.ext rfl

/-- An invertible 2-cell over relabelled sentences that agrees with a given one has the same
two 2-cells. -/
theorem iso_heq_of_relabel {h₁ : Laws₁ r}
    (e : FreeMonoidalCategory G.gen₀ → FreeMonoidalCategory G.gen₀)
    (es : ∀ a b : FreeMonoidalCategory G.gen₀, BinarySentence G.gen₁ a b →
      BinarySentence G.gen₁ (e a) (e b))
    (he : ∀ a, e a = a)
    (hes : ∀ (a b : FreeMonoidalCategory G.gen₀) (s : BinarySentence G.gen₁ a b),
      HEq (es a b s) s)
    {a b : FreeMonoidalCategory G.gen₀} {f g : BinarySentence G.gen₁ a b}
    {i' : @Iso (@Quiver.Hom (Carrier r h₁) _ (e a) (e b)) _ (es a b f) (es a b g)}
    {i : @Iso (@Quiver.Hom (Carrier r h₁) _ a b) _ f g} (hi : HEq i' i) :
    HEq i'.hom i.hom ∧ HEq i'.inv i.inv := by
  obtain rfl : e = id := funext he
  obtain rfl : es = fun _ _ s => s := by
    funext a b s
    exact eq_of_heq (hes a b s)
  cases hi
  exact ⟨HEq.rfl, HEq.rfl⟩

/-- Under the tautological values, the value of `η` for an identity symbol is its class. -/
theorem evalSymbolUnit_taut_id (a : FreeMonoidalCategory G.gen₀) :
    (quotient r h).evalSymbolUnit (tautObj h) (tautIdInv h) (tautIdInvIso h) (.id a) =
      symIso h.fst (.unit (.id ((quotient r h).evalWord (tautObj h) a))) :=
  (Iso.trans_assoc _ _ _).trans
    ((congrArg (fun i => _ ≪≫ i) (Iso.self_symm_id _)).trans (Iso.trans_refl _))

/-- Under the tautological values, the value of `ε` for an identity symbol is its class. -/
theorem evalSymbolCounit_taut_id (a : FreeMonoidalCategory G.gen₀) :
    (quotient r h).evalSymbolCounit (tautObj h) (tautIdInv h) (tautIdInvIso h) (.id a) =
      symIso h.fst (.counit (.id ((quotient r h).evalWord (tautObj h) a))) :=
  counit_eq_of_leftZigzagIso_id _ _ (h.snd.snd.fst.2.2.2.2 _)

/-- Under the tautological values, the value of a symbol of Table 2.5 is the invertible 2-cell
that it names in the bicategory of classes. -/
theorem evalSymbol₂_taut : ∀ {a b : FreeMonoidalCategory G.gen₀}
    {f g : BinarySentence G.gen₁ a b} (x : BinaryWord₂.Symbol G.gen₁ f g),
    HEq ((quotient r h).evalSymbol₂With (tautObj h) (tautIdInv h) (tautIdInvIso h) (tautHom h) x)
      (symIso h.fst x)
  | a, b, _, _, .id f =>
    (heq_of_eq ((symIso_id _).symm)).trans (heq_relabel₂ (fun _ es => symIso h.fst (.id (es a b f))) (tautWord h)
      (tautSentence h) (tautWord_eq h) (tautSentence_heq h))
  | _, _, _, _, .assocComp f f' f'' =>
    heq_relabel₂ (fun _ es => symIso h.fst (.assocComp (es _ _ f) (es _ _ f') (es _ _ f''))) (tautWord h)
      (tautSentence h) (tautWord_eq h) (tautSentence_heq h)
  | _, _, _, _, .rightUnitComp f =>
    heq_relabel₂ (fun _ es => symIso h.fst (.rightUnitComp (es _ _ f))) (tautWord h)
      (tautSentence h) (tautWord_eq h) (tautSentence_heq h)
  | _, _, _, _, .leftUnitComp f =>
    heq_relabel₂ (fun _ es => symIso h.fst (.leftUnitComp (es _ _ f))) (tautWord h)
      (tautSentence h) (tautWord_eq h) (tautSentence_heq h)
  | _, _, _, _, .unit (.id a) =>
    (heq_of_eq (evalSymbolUnit_taut_id h a)).trans (heq_relabel₂ (fun e _ => symIso h.fst (.unit (.id (e a)))) (tautWord h)
      (tautSentence h) (tautWord_eq h) (tautSentence_heq h))
  | _, _, _, _, .unit (.assoc a b c) =>
    heq_relabel₂ (fun e _ => symIso h.fst (.unit (.assoc (e a) (e b) (e c)))) (tautWord h)
      (tautSentence h) (tautWord_eq h) (tautSentence_heq h)
  | _, _, _, _, .unit (.leftUnitor a) =>
    heq_relabel₂ (fun e _ => symIso h.fst (.unit (.leftUnitor (e a)))) (tautWord h)
      (tautSentence h) (tautWord_eq h) (tautSentence_heq h)
  | _, _, _, _, .unit (.rightUnitor a) =>
    heq_relabel₂ (fun e _ => symIso h.fst (.unit (.rightUnitor (e a)))) (tautWord h)
      (tautSentence h) (tautWord_eq h) (tautSentence_heq h)
  | _, _, _, _, .unit (.braid a b) =>
    heq_relabel₂ (fun e _ => symIso h.fst (.unit (.braid (e a) (e b)))) (tautWord h)
      (tautSentence h) (tautWord_eq h) (tautSentence_heq h)
  | _, _, _, _, .counit (.id a) =>
    (heq_of_eq (evalSymbolCounit_taut_id h a)).trans (heq_relabel₂ (fun e _ => symIso h.fst (.counit (.id (e a)))) (tautWord h)
      (tautSentence h) (tautWord_eq h) (tautSentence_heq h))
  | _, _, _, _, .counit (.assoc a b c) =>
    heq_relabel₂ (fun e _ => symIso h.fst (.counit (.assoc (e a) (e b) (e c)))) (tautWord h)
      (tautSentence h) (tautWord_eq h) (tautSentence_heq h)
  | _, _, _, _, .counit (.leftUnitor a) =>
    heq_relabel₂ (fun e _ => symIso h.fst (.counit (.leftUnitor (e a)))) (tautWord h)
      (tautSentence h) (tautWord_eq h) (tautSentence_heq h)
  | _, _, _, _, .counit (.rightUnitor a) =>
    heq_relabel₂ (fun e _ => symIso h.fst (.counit (.rightUnitor (e a)))) (tautWord h)
      (tautSentence h) (tautWord_eq h) (tautSentence_heq h)
  | _, _, _, _, .counit (.braid a b) =>
    heq_relabel₂ (fun e _ => symIso h.fst (.counit (.braid (e a) (e b)))) (tautWord h)
      (tautSentence h) (tautWord_eq h) (tautSentence_heq h)
  | _, _, _, _, .tensorator f g f' g' =>
    heq_relabel₂ (fun _ es => symIso h.fst (.tensorator (es _ _ f) (es _ _ g) (es _ _ f') (es _ _ g'))) (tautWord h)
      (tautSentence h) (tautWord_eq h) (tautSentence_heq h)
  | _, _, _, _, .tensorUnit a a' =>
    heq_relabel₂ (fun e _ => symIso h.fst (.tensorUnit (e a) (e a'))) (tautWord h)
      (tautSentence h) (tautWord_eq h) (tautSentence_heq h)
  | _, _, _, _, .assocNat f g k =>
    heq_relabel₂ (fun _ es => symIso h.fst (.assocNat (es _ _ f) (es _ _ g) (es _ _ k))) (tautWord h)
      (tautSentence h) (tautWord_eq h) (tautSentence_heq h)
  | _, _, _, _, .leftUnitNat f =>
    heq_relabel₂ (fun _ es => symIso h.fst (.leftUnitNat (es _ _ f))) (tautWord h)
      (tautSentence h) (tautWord_eq h) (tautSentence_heq h)
  | _, _, _, _, .rightUnitNat f =>
    heq_relabel₂ (fun _ es => symIso h.fst (.rightUnitNat (es _ _ f))) (tautWord h)
      (tautSentence h) (tautWord_eq h) (tautSentence_heq h)
  | _, _, _, _, .braidNat f g =>
    heq_relabel₂ (fun _ es => symIso h.fst (.braidNat (es _ _ f) (es _ _ g))) (tautWord h)
      (tautSentence h) (tautWord_eq h) (tautSentence_heq h)
  | _, _, _, _, .pentagonator a b c d =>
    heq_relabel₂ (fun e _ => symIso h.fst (.pentagonator (e a) (e b) (e c) (e d))) (tautWord h)
      (tautSentence h) (tautWord_eq h) (tautSentence_heq h)
  | _, _, _, _, .middleUnitor a b =>
    (heq_of_eq (quotient_middleUnitorIso h _ _)).trans (heq_relabel₂ (fun e _ => symIso h.fst (.middleUnitor (e a) (e b))) (tautWord h)
      (tautSentence h) (tautWord_eq h) (tautSentence_heq h))
  | _, _, _, _, .leftUnitor₂ a b =>
    heq_relabel₂ (fun e _ => symIso h.fst (.leftUnitor₂ (e a) (e b))) (tautWord h)
      (tautSentence h) (tautWord_eq h) (tautSentence_heq h)
  | _, _, _, _, .rightUnitor₂ a b =>
    (heq_of_eq (quotient_rightUnitorIso₂ h _ _)).trans (heq_relabel₂ (fun e _ => symIso h.fst (.rightUnitor₂ (e a) (e b))) (tautWord h)
      (tautSentence h) (tautWord_eq h) (tautSentence_heq h))
  | _, _, _, _, .hexR a b c =>
    heq_relabel₂ (fun e _ => symIso h.fst (.hexR (e a) (e b) (e c))) (tautWord h)
      (tautSentence h) (tautWord_eq h) (tautSentence_heq h)
  | _, _, _, _, .hexS a b c =>
    heq_relabel₂ (fun e _ => symIso h.fst (.hexS (e a) (e b) (e c))) (tautWord h)
      (tautSentence h) (tautWord_eq h) (tautSentence_heq h)
  | _, _, _, _, .syllepsis a b =>
    (heq_of_eq (congrArg Iso.symm (quotient_fullTwistIso h _ _))).trans (heq_relabel₂ (fun e _ => symIso h.fst (.syllepsis (e a) (e b))) (tautWord h)
      (tautSentence h) (tautWord_eq h) (tautSentence_heq h))

mutual

/-- Under the tautological values, the value of a paragraph is its class. -/
theorem evalParagraph_taut : ∀ {a b : FreeMonoidalCategory G.gen₀}
    {f g : BinarySentence G.gen₁ a b} (p : Paragraph G.gen₂ f g),
    HEq ((quotient r h).evalParagraphWith (tautObj h) (tautIdInv h) (tautIdInvIso h) (tautHom h)
      (tautHom₂ h) p) (Quot.mk _ p : Hom₂ r f g)
  | _, _, _, _, .single x => evalAtom_taut x
  | _, _, _, _, .cons x p =>
    Hom₂.vcomp_heq_of_relabel h.fst.fst (tautWord h) (tautSentence h) (tautWord_eq h)
      (tautSentence_heq h) (evalParagraph_taut p) (evalAtom_taut x)

/-- Under the tautological values, the value of a paragraph that is not a concatenation is its
class. -/
theorem evalAtom_taut : ∀ {a b : FreeMonoidalCategory G.gen₀}
    {f g : BinarySentence G.gen₁ a b} (x : Paragraph.Atom G.gen₂ f g),
    HEq ((quotient r h).evalAtomWith (tautObj h) (tautIdInv h) (tautIdInvIso h) (tautHom h)
      (tautHom₂ h) x) (Quot.mk _ (.single x) : Hom₂ r f g)
  | _, _, _, _, .word (.gen _) => cast_heq _ _
  | _, _, _, _, .word (.sym x) =>
    (iso_heq_of_relabel (tautWord h) (tautSentence h) (tautWord_eq h) (tautSentence_heq h)
      (evalSymbol₂_taut h x)).1
  | _, _, _, _, .word (.symInv x) =>
    (iso_heq_of_relabel (tautWord h) (tautSentence h) (tautWord_eq h) (tautSentence_heq h)
      (evalSymbol₂_taut h x)).2
  | _, _, _, _, .hcomp p p' =>
    (heq_of_eq (h.fst.snd.2.2 _ _)).trans
      (Hom₂.hcomp_heq_of_relabel h.fst.fst (tautWord h) (tautSentence h) (tautWord_eq h)
        (tautSentence_heq h) (evalParagraph_taut p) (evalParagraph_taut p'))
  | _, _, _, _, .tensor p p' =>
    Hom₂.tensor_heq_of_relabel h.fst.fst (tautWord h) (tautSentence h) (tautWord_eq h)
      (tautSentence_heq h) (evalParagraph_taut p) (evalParagraph_taut p')

end

/-- Every object of the bicategory of classes is the value of exactly one binary word. -/
theorem evalWord_taut_bijective : Function.Bijective ((quotient r h).evalWord (tautObj h)) :=
  bijective_of_heq _ rfl fun a => heq_of_eq (evalWord_taut h a)

/-- Every 1-morphism between the values of two binary words is the value of exactly one binary
sentence. -/
theorem evalSentence_taut_bijective (a b : FreeMonoidalCategory G.gen₀) :
    Function.Bijective fun f : BinarySentence G.gen₁ a b =>
      (quotient r h).evalSentenceWith (tautObj h) (tautIdInv h) (tautHom h) f :=
  bijective_of_heq _
    (eq_of_heq (heq_relabel₁ (fun e => BinarySentence G.gen₁ (e a) (e b)) (tautWord h)
      (tautWord_eq h))).symm
    fun s => evalSentence_taut h s

/-- Every 2-morphism between the values of two binary sentences is the value of a paragraph. -/
theorem evalParagraph_taut_surjective {a b : FreeMonoidalCategory G.gen₀}
    (f g : BinarySentence G.gen₁ a b) :
    Function.Surjective fun p : Paragraph G.gen₂ f g =>
      (quotient r h).evalParagraphWith (tautObj h) (tautIdInv h) (tautIdInvIso h) (tautHom h)
        (tautHom₂ h) p :=
  surjective_of_heq _ (fun p => (Quot.mk _ p : Hom₂ r f g)) Quot.mk_surjective
    (hom₂_eq_taut h f g) fun p => evalParagraph_taut h p

/-- Two paragraphs have the same tautological value exactly when they are related by the
congruence. -/
theorem evalParagraph_taut_eq_iff {a b : FreeMonoidalCategory G.gen₀}
    {f g : BinarySentence G.gen₁ a b} (p q : Paragraph G.gen₂ f g) :
    (quotient r h).evalParagraphWith (tautObj h) (tautIdInv h) (tautIdInvIso h) (tautHom h)
          (tautHom₂ h) p =
        (quotient r h).evalParagraphWith (tautObj h) (tautIdInv h) (tautIdInvIso h) (tautHom h)
          (tautHom₂ h) q ↔
      r p q :=
  ⟨fun e => Hom₂.exact h.fst.fst (eq_of_heq ((evalParagraph_taut h p).symm.trans
      ((heq_of_eq e).trans (evalParagraph_taut h q)))),
    fun hpq => eq_of_heq ((evalParagraph_taut h p).trans
      ((heq_of_eq (Quot.sound hpq)).trans (evalParagraph_taut h q).symm))⟩

end SymmetricMonoidalComputad

namespace SymmetricMonoidalPresentation

open SymmetricMonoidalComputad

variable (P : SymmetricMonoidalPresentation.{u}) {r : ParRel P.toSymmetricMonoidalComputad}
  (h : IsAdmissible r)
  (hrel : ∀ ⦃a b : FreeMonoidalCategory P.gen₀⦄ ⦃f g : BinarySentence P.gen₁ a b⦄
    (p q : Paragraph P.gen₂ f g), P.rel p q → r p q)

/-- The *tautological model* of a presentation `P` in the bicategory of classes of paragraphs
under an admissible congruence `r` containing the relations of `P`: generating objects and
1-morphisms are read as themselves and a generating 2-morphism as its class, conjugated by the
isomorphisms from `I_u*` to the identity. -/
def tautModel : P.Model (quotient r h) where
  obj := tautObj h
  hom := tautHom h
  hom₂ := (quotient r h).canonicalValue (tautObj h) (tautIdInv h) (tautIdInvIso h) (tautHom h)
    (tautHom₂ h)
  rel_eq p q hpq :=
    ((quotient r h).evalParagraphWith_eq_iff (tautObj h) (tautIdInv h) (tautIdInvIso h)
      (tautHom h) (tautHom₂ h) p q).1 ((evalParagraph_taut_eq_iff h p q).2 (hrel p q hpq))

/-- Two paragraphs have the same value under the tautological model exactly when they are
related by the congruence. -/
theorem tautModel_paragraph_eq_iff {a b : FreeMonoidalCategory P.gen₀}
    {f g : BinarySentence P.gen₁ a b} (p q : Paragraph P.gen₂ f g) :
    (P.tautModel h hrel).paragraph p = (P.tautModel h hrel).paragraph q ↔ r p q :=
  ((quotient r h).evalParagraphWith_eq_iff (tautObj h) (tautIdInv h) (tautIdInvIso h)
    (tautHom h) (tautHom₂ h) p q).symm.trans (evalParagraph_taut_eq_iff h p q)

end SymmetricMonoidalPresentation

end CategoryTheory.Bicategory
