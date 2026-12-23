/-
Comparison of the values of paragraphs under different values of the formal inverses of the
identity symbols.
-/
import Canon.CategoryTheory.Bicategory.Monoidal.FreeSymmetric.Comparison
import Canon.Lemmas.Bicategory.FreeSymmetric.TensorComponents

/-!
# Changing the value of the formal inverse of an identity

Let `j u` be 1-cells of a symmetric monoidal bicategory `N` with isomorphisms `θ u : 𝟙 ≅ j u`.
The values of binary sentences and paragraphs in which the formal inverse `I_u*` is read as `j u`
are conjugate to the canonical values, in which it is read as the identity: the invertible
2-cell `idInvComparison f` from the first value of each sentence `f` to the second commutes with
the values of all paragraphs.

* `SymMonBicat.evalSymbol₂With_comp_idInvComparison`,
  `SymMonBicat.evalParagraphWith_comp_idInvComparison`: it commutes with the values.
-/

universe w v u₁ u

open CategoryTheory Bicategory
open scoped Pseudofunctor.StrongTrans CategoryTheory.Prod

namespace CategoryTheory.Bicategory

/-- The tensorator commutes with invertible 2-cells in its four arguments. -/
theorem tensorator_naturality {M : Type*} [Bicategory M] (T : M × M ⥤ᵖ M)
    {a b c a' b' c' : M} {f g : a ⟶ b} {h k : b ⟶ c} {f' g' : a' ⟶ b'} {h' k' : b' ⟶ c'}
    (η : f ⟶ g) (θ : h ⟶ k) (η' : f' ⟶ g') (θ' : h' ⟶ k') :
    (tensorator T f h f' h').hom ≫ tensorMap₂ T (η ▷ h ≫ g ◁ θ) (η' ▷ h' ≫ g' ◁ θ') =
      (tensorMap₂ T η η' ▷ T.map (h ×ₘ h') ≫ T.map (g ×ₘ g') ◁ tensorMap₂ T θ θ') ≫
        (tensorator T g k g' k').hom := by
  rw [tensorMap₂_comp, tensorMap₂_whiskerRight, tensorMap₂_whiskerLeft]
  simp

section Squares

variable {M : Type*} [Bicategory M] {a b c d : M}

/-- A 2-cell commutes with endomorphisms of its source and target that are identities. -/
theorem square_of_eq_id {f g : a ⟶ b} (x : f ⟶ g) {u : f ⟶ f} {v : g ⟶ g} (hu : u = 𝟙 f)
    (hv : v = 𝟙 g) : x ≫ v = u ≫ x := by
  simp [hu, hv]

/-- Identities whisker and compose to an identity. -/
theorem whisker_eq_id {f : a ⟶ b} {g : b ⟶ c} {u : f ⟶ f} {v : g ⟶ g} (hu : u = 𝟙 f)
    (hv : v = 𝟙 g) : u ▷ g ≫ f ◁ v = 𝟙 (f ≫ g) := by
  simp [hu, hv]

/-- The tensor product of endomorphisms that are identities is an identity. -/
theorem tensorMap₂_eq_id (T : M × M ⥤ᵖ M) {f : a ⟶ b} {g : c ⟶ d} {u : f ⟶ f} {v : g ⟶ g}
    (hu : u = 𝟙 f) (hv : v = 𝟙 g) : tensorMap₂ T u v = 𝟙 (T.map (f ×ₘ g)) := by
  rw [hu, hv, tensorMap₂_id]

/-- The inverse of a natural family of cells `T ≫ l' ≅ l ≫ f` is natural. -/
theorem natSquare_inv {T T' : a ⟶ b} {l' : b ⟶ c} {l : a ⟶ d} {f f' : d ⟶ c} (τ : T ⟶ T')
    (X : f ⟶ f') (n : T ≫ l' ≅ l ≫ f) (n' : T' ≫ l' ≅ l ≫ f')
    (h : τ ▷ l' ≫ n'.hom = n.hom ≫ l ◁ X) :
    n.inv ≫ τ ▷ l' ≫ T' ◁ 𝟙 l' = (𝟙 l ▷ f ≫ l ◁ X) ≫ n'.inv := by
  simp only [whiskerLeft_id, Category.comp_id, id_whiskerRight, Category.id_comp]
  rw [← cancel_mono n'.hom, Category.assoc, h, Category.assoc, n'.inv_hom_id]
  simp

/-- The associator commutes with a change of three 1-cells. -/
theorem associator_inv_square {f f₁ : a ⟶ b} {g g₁ : b ⟶ c} {h h₁ : c ⟶ d} (X : f ⟶ f₁)
    (Y : g ⟶ g₁) (Z : h ⟶ h₁) :
    (α_ f g h).inv ≫ (X ▷ g ≫ f₁ ◁ Y) ▷ h ≫ (f₁ ≫ g₁) ◁ Z =
      (X ▷ (g ≫ h) ≫ f₁ ◁ (Y ▷ h ≫ g₁ ◁ Z)) ≫ (α_ f₁ g₁ h₁).inv := by
  simp

/-- The left unitor commutes with a change of the 1-cell. -/
theorem leftUnitor_square {f f₁ : a ⟶ b} (X : f ⟶ f₁) :
    (λ_ f).hom ≫ X = (𝟙 (𝟙 a) ▷ f ≫ 𝟙 a ◁ X) ≫ (λ_ f₁).hom := by
  simp

/-- The right unitor commutes with a change of the 1-cell. -/
theorem rightUnitor_square {f f₁ : a ⟶ b} (X : f ⟶ f₁) :
    (ρ_ f).hom ≫ X = (X ▷ 𝟙 b ≫ f₁ ◁ 𝟙 (𝟙 b)) ≫ (ρ_ f₁).hom := by
  simp

/-- The unit of an identity with inverse `j`, compared with the unit with inverse `𝟙`. -/
theorem unit_square {j : a ⟶ a} (θ : 𝟙 a ≅ j) :
    (θ.hom ≫ (λ_ j).inv) ≫ 𝟙 (𝟙 a) ▷ j ≫ 𝟙 a ◁ θ.inv =
      𝟙 (𝟙 a) ≫ 𝟙 (𝟙 a) ≫ (λ_ (𝟙 a)).inv := by
  simp

/-- The counit of an identity with inverse `j`, compared with the counit with inverse `𝟙`. -/
theorem counit_square {j : a ⟶ a} (θ : 𝟙 a ≅ j) :
    ((ρ_ j).hom ≫ θ.inv) ≫ 𝟙 (𝟙 a) =
      (θ.inv ▷ 𝟙 a ≫ 𝟙 a ◁ 𝟙 (𝟙 a)) ≫ (ρ_ (𝟙 a)).hom ≫ 𝟙 (𝟙 a) := by
  simp

/-- Horizontal composition of two commutative squares. -/
theorem hcomp_square {f g f₁ g₁ : b ⟶ c} {f' g' f₁' g₁' : a ⟶ b} {u : f ⟶ g} {u₁ : f₁ ⟶ g₁}
    {u' : f' ⟶ g'} {u₁' : f₁' ⟶ g₁'} {X : f ⟶ f₁} {Y : g ⟶ g₁} {X' : f' ⟶ f₁'} {Y' : g' ⟶ g₁'}
    (h : u ≫ Y = X ≫ u₁) (h' : u' ≫ Y' = X' ≫ u₁') :
    (u' ▷ f ≫ g' ◁ u) ≫ Y' ▷ g ≫ g₁' ◁ Y = (X' ▷ f ≫ f₁' ◁ X) ≫ u₁' ▷ f₁ ≫ g₁' ◁ u₁ :=
  calc (u' ▷ f ≫ g' ◁ u) ≫ Y' ▷ g ≫ g₁' ◁ Y
      = (u' ≫ Y') ▷ f ≫ g₁' ◁ (u ≫ Y) := by
        rw [comp_whiskerRight, whiskerLeft_comp, Category.assoc, Category.assoc,
          whisker_exchange_assoc]
    _ = (X' ▷ f ≫ f₁' ◁ X) ≫ u₁' ▷ f₁ ≫ g₁' ◁ u₁ := by
        rw [h, h', comp_whiskerRight, whiskerLeft_comp, Category.assoc, Category.assoc,
          whisker_exchange_assoc]

/-- The tensor product of two commutative squares. -/
theorem tensorMap₂_square (T : M × M ⥤ᵖ M) {f g f₁ g₁ : a ⟶ b} {f' g' f₁' g₁' : c ⟶ d}
    {u : f ⟶ g} {u₁ : f₁ ⟶ g₁} {u' : f' ⟶ g'} {u₁' : f₁' ⟶ g₁'} {X : f ⟶ f₁} {Y : g ⟶ g₁}
    {X' : f' ⟶ f₁'} {Y' : g' ⟶ g₁'} (h : u ≫ Y = X ≫ u₁) (h' : u' ≫ Y' = X' ≫ u₁') :
    tensorMap₂ T u u' ≫ tensorMap₂ T Y Y' = tensorMap₂ T X X' ≫ tensorMap₂ T u₁ u₁' := by
  rw [← tensorMap₂_comp, ← tensorMap₂_comp, h, h']

end Squares

namespace SymMonBicat

variable (N : SymMonBicat.{w, v, u₁}) {G₀ : Type u} (o : G₀ → N.carrier)
  (j : ∀ a : FreeMonoidalCategory G₀, N.evalWord o a ⟶ N.evalWord o a)
  (θ : ∀ a : FreeMonoidalCategory G₀, 𝟙 (N.evalWord o a) ≅ j a)
  {G₁ : FreeMonoidalCategory G₀ → FreeMonoidalCategory G₀ → Type u}
  (m : ∀ {a b : FreeMonoidalCategory G₀}, G₁ a b → (N.evalWord o a ⟶ N.evalWord o b))

/-- The value of a symbol of Table 2.5 commutes with the change of the value of the formal
inverses of the identity symbols. -/
theorem evalSymbol₂With_comp_idInvComparison {a b : FreeMonoidalCategory G₀}
    {f g : BinarySentence G₁ a b} (x : BinaryWord₂.Symbol G₁ f g) :
    (N.evalSymbol₂With o j θ m x).hom ≫ (N.idInvComparison o j θ m g).hom =
      (N.idInvComparison o j θ m f).hom ≫ (N.evalSymbol₂ o m x).hom := by
  cases x with
  | id f => exact (Category.id_comp _).trans (Category.comp_id _).symm
  | assocComp f f' f'' => exact associator_inv_square _ _ _
  | rightUnitComp f => exact leftUnitor_square _
  | leftUnitComp f => exact rightUnitor_square _
  | unit x =>
    cases x with
    | id a => exact unit_square (θ a)
    | _ => exact square_of_eq_id _ rfl (whisker_eq_id rfl rfl)
  | counit x =>
    cases x with
    | id a => exact counit_square (θ a)
    | _ => exact square_of_eq_id _ (whisker_eq_id rfl rfl) rfl
  | tensorator f g f' g' => exact tensorator_naturality N.monoidal.tensor _ _ _ _
  | tensorUnit a a' => exact square_of_eq_id _ rfl (tensorMap₂_eq_id _ rfl rfl)
  | assocNat f g h =>
    exact natSquare_inv _ _ _ _ (N.monoidal.associator.hom.naturality_naturality
      (show ((N.evalSentenceWith o j m f ×ₘ N.evalSentenceWith o j m g) ×ₘ
            N.evalSentenceWith o j m h) ⟶
          ((N.evalSentence o m f ×ₘ N.evalSentence o m g) ×ₘ N.evalSentence o m h) from
        ((N.idInvComparison o j θ m f).hom ×ₘ (N.idInvComparison o j θ m g).hom) ×ₘ
          (N.idInvComparison o j θ m h).hom))
  | leftUnitNat f =>
    exact natSquare_inv _ _ _ _
      (N.monoidal.tensorUnit.leftUnitor.hom.naturality_naturality
        (N.idInvComparison o j θ m f).hom)
  | rightUnitNat f =>
    exact natSquare_inv _ _ _ _
      (N.monoidal.tensorUnit.rightUnitor.inv.naturality_naturality
        (N.idInvComparison o j θ m f).hom)
  | braidNat f g =>
    exact natSquare_inv _ _ _ _ (N.symmetric.braiding.hom.naturality_naturality
      (show (N.evalSentenceWith o j m f ×ₘ N.evalSentenceWith o j m g) ⟶
          (N.evalSentence o m f ×ₘ N.evalSentence o m g) from
        (N.idInvComparison o j θ m f).hom ×ₘ (N.idInvComparison o j θ m g).hom))
  | pentagonator a b c d =>
    exact square_of_eq_id _
      (whisker_eq_id (tensorMap₂_eq_id _ rfl rfl)
        (whisker_eq_id rfl (tensorMap₂_eq_id _ rfl rfl)))
      (whisker_eq_id rfl rfl)
  | middleUnitor a b =>
    exact square_of_eq_id _
      (whisker_eq_id (tensorMap₂_eq_id _ rfl rfl)
        (whisker_eq_id rfl (tensorMap₂_eq_id _ rfl rfl))) rfl
  | leftUnitor₂ a b =>
    exact square_of_eq_id _ (tensorMap₂_eq_id _ rfl rfl) (whisker_eq_id rfl rfl)
  | rightUnitor₂ a b =>
    exact square_of_eq_id _ (tensorMap₂_eq_id _ rfl rfl) (whisker_eq_id rfl rfl)
  | hexR a b c =>
    exact square_of_eq_id _ (whisker_eq_id rfl (whisker_eq_id rfl rfl))
      (whisker_eq_id (tensorMap₂_eq_id _ rfl rfl)
        (whisker_eq_id rfl (tensorMap₂_eq_id _ rfl rfl)))
  | hexS a b c =>
    exact square_of_eq_id _ (whisker_eq_id rfl (whisker_eq_id rfl rfl))
      (whisker_eq_id (tensorMap₂_eq_id _ rfl rfl)
        (whisker_eq_id rfl (tensorMap₂_eq_id _ rfl rfl)))
  | syllepsis a b => exact square_of_eq_id _ rfl (whisker_eq_id rfl rfl)

variable {G₂ : ∀ {a b : FreeMonoidalCategory G₀}, BinarySentence G₁ a b →
    BinarySentence G₁ a b → Type u}
  (t : ∀ {a b : FreeMonoidalCategory G₀} {f g : BinarySentence G₁ a b}, G₂ f g →
    (N.evalSentenceWith o j m f ⟶ N.evalSentenceWith o j m g))

/-- Values of the generating 2-morphisms between sentence values in which `I_u*` is read as
`j u`, carried over to values between the canonical values by `idInvComparison`. -/
def canonicalValue {a b : FreeMonoidalCategory G₀} {f g : BinarySentence G₁ a b} (e : G₂ f g) :
    N.evalSentence o m f ⟶ N.evalSentence o m g :=
  (N.idInvComparison o j θ m f).inv ≫ t e ≫ (N.idInvComparison o j θ m g).hom

mutual

/-- The value of a paragraph with given values of the formal inverses of identity symbols is
conjugate to its canonical value, for the carried over values of the generators. -/
theorem evalParagraphWith_comp_idInvComparison : ∀ {a b : FreeMonoidalCategory G₀}
    {f g : BinarySentence G₁ a b} (p : Paragraph G₂ f g),
    N.evalParagraphWith o j θ m t p ≫ (N.idInvComparison o j θ m g).hom =
      (N.idInvComparison o j θ m f).hom ≫ N.evalParagraph o m (N.canonicalValue o j θ m t) p
  | _, _, _, _, .single x => evalAtomWith_comp_idInvComparison x
  | _, _, _, _, .cons x p => by
    simp only [evalParagraphOf, Category.assoc, evalAtomWith_comp_idInvComparison x]
    rw [← Category.assoc, evalParagraphWith_comp_idInvComparison p, Category.assoc]

/-- The value of a paragraph that is not a concatenation, with given values of the formal
inverses of identity symbols, is conjugate to its canonical value. -/
theorem evalAtomWith_comp_idInvComparison : ∀ {a b : FreeMonoidalCategory G₀}
    {f g : BinarySentence G₁ a b} (x : Paragraph.Atom G₂ f g),
    N.evalAtomWith o j θ m t x ≫ (N.idInvComparison o j θ m g).hom =
      (N.idInvComparison o j θ m f).hom ≫
        N.evalAtomWith o (fun _ => 𝟙 _) (fun _ => Iso.refl _) m (N.canonicalValue o j θ m t) x
  | _, _, _, _, .word (.gen e) => ((N.idInvComparison o j θ m _).hom_inv_id_assoc _).symm
  | _, _, _, _, .word (.sym x) => N.evalSymbol₂With_comp_idInvComparison o j θ m x
  | _, _, _, _, .word (.symInv x) => by
    simp only [evalAtomOf]
    rw [Iso.inv_comp_eq, ← Category.assoc, evalSymbol₂With_comp_idInvComparison]
    exact ((Category.assoc _ _ _).trans
      ((congrArg (_ ≫ ·) (N.evalSymbol₂ o m x).hom_inv_id).trans (Category.comp_id _))).symm
  | _, _, _, _, .hcomp p p' =>
    hcomp_square (evalParagraphWith_comp_idInvComparison p)
      (evalParagraphWith_comp_idInvComparison p')
  | _, _, _, _, .tensor p p' =>
    tensorMap₂_square N.monoidal.tensor (evalParagraphWith_comp_idInvComparison p)
      (evalParagraphWith_comp_idInvComparison p')

end

/-- The value of a paragraph with given values of the formal inverses of identity symbols is the
conjugate of its canonical value, for the carried over values of the generators. -/
theorem evalParagraphWith_eq_conj {a b : FreeMonoidalCategory G₀} {f g : BinarySentence G₁ a b}
    (p : Paragraph G₂ f g) :
    N.evalParagraphWith o j θ m t p = (N.idInvComparison o j θ m f).hom ≫
      N.evalParagraph o m (N.canonicalValue o j θ m t) p ≫ (N.idInvComparison o j θ m g).inv := by
  rw [← Category.assoc, ← evalParagraphWith_comp_idInvComparison, Category.assoc,
    Iso.hom_inv_id, Category.comp_id]

/-- Two paragraphs have the same value with given values of the formal inverses of identity
symbols exactly when their canonical values, for the carried over values of the generators, are
equal. -/
theorem evalParagraphWith_eq_iff {a b : FreeMonoidalCategory G₀} {f g : BinarySentence G₁ a b}
    (p q : Paragraph G₂ f g) :
    N.evalParagraphWith o j θ m t p = N.evalParagraphWith o j θ m t q ↔
      N.evalParagraph o m (N.canonicalValue o j θ m t) p =
        N.evalParagraph o m (N.canonicalValue o j θ m t) q := by
  rw [← cancel_mono (N.idInvComparison o j θ m g).hom,
    evalParagraphWith_comp_idInvComparison, evalParagraphWith_comp_idInvComparison,
    cancel_epi]

end SymMonBicat

end CategoryTheory.Bicategory
