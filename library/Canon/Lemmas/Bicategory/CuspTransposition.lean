/-
Transposition along an evaluation and a coevaluation with cusp isomorphisms is an adjoint
equivalence of hom-categories.
-/
import Canon.Lemmas.Bicategory.WhiskerCancel
import Canon.Lemmas.Bicategory.CoherenceQuotient
import Mathlib.CategoryTheory.Functor.FullyFaithful
import Mathlib.Tactic.CategoryTheory.Monoidal.Basic

/-!
# Transposition along a pair with cusps

Let `c : 𝟙 ⟶ A ⊗ B` and `e : B ⊗ A ⟶ 𝟙` be 1-cells of a symmetric monoidal bicategory.  A 1-cell
`g : X ⟶ A` transposes to `(𝟙 ⊗ g) ≫ e : B ⊗ X ⟶ 𝟙`, and a 1-cell `h : B ⊗ X ⟶ 𝟙` transposes
back by putting the cup `c` before it (`transposeDown`, `transposeUp`).  Up and down again is
composition with the zig-zag on `A`, naturally (`transposeSlide`).  So if both zig-zags are
isomorphic to identities, transposition is an adjoint equivalence of hom-categories
(`transposeEquivalence`), with unit given by the inverse of the cusp on `A`; its counit is then
determined by the triangle identity (`transposeEquivalence_counit`).

`nonempty_iso_of_homMk_eq` reads a coherence between sentences in the 1-cells of `N` themselves
as an isomorphism of their values.
-/

universe w v u

open CategoryTheory Bicategory
open scoped Pseudofunctor.StrongTrans CategoryTheory.Prod

namespace CategoryTheory.MonoidalCategory

variable {C : Type*} [Category C] [MonoidalCategory C] {a b x : C}

/-- A morphism `h : b ⊗ x ⟶ 𝟙` transposed up and down again is `h` after the zig-zag on `b`
beside `x`. -/
theorem transpose_up_down (ε : b ⊗ a ⟶ 𝟙_ C) (η : 𝟙_ C ⟶ a ⊗ b) (h : b ⊗ x ⟶ 𝟙_ C) :
    b ◁ ((λ_ x).inv ≫ η ▷ x ≫ (α_ a b x).hom ≫ a ◁ h ≫ (ρ_ a).hom) ≫ ε =
      zigzagOne ε η ▷ x ≫ h := by
  have h₁ : b ◁ (a ◁ h ≫ (ρ_ a).hom) ≫ ε =
      (α_ b a (b ⊗ x)).inv ≫ ε ▷ (b ⊗ x) ≫ (λ_ (b ⊗ x)).hom ≫ h := by
    rw [← MonoidalCategory.leftUnitor_naturality, ← MonoidalCategory.whisker_exchange_assoc,
      unitors_equal, MonoidalCategory.rightUnitor_naturality]
    monoidal
  have h₂ : b ◁ ((λ_ x).inv ≫ η ▷ x ≫ (α_ a b x).hom) ≫ (α_ b a (b ⊗ x)).inv ≫
      ε ▷ (b ⊗ x) ≫ (λ_ (b ⊗ x)).hom = zigzagOne ε η ▷ x := by
    rw [zigzagOne]
    monoidal
  calc b ◁ ((λ_ x).inv ≫ η ▷ x ≫ (α_ a b x).hom ≫ a ◁ h ≫ (ρ_ a).hom) ≫ ε
      = b ◁ ((λ_ x).inv ≫ η ▷ x ≫ (α_ a b x).hom) ≫ b ◁ (a ◁ h ≫ (ρ_ a).hom) ≫ ε := by
        simp only [MonoidalCategory.whiskerLeft_comp, Category.assoc]
    _ = _ := by rw [h₁, ← h₂]; simp only [Category.assoc]

/-- The cup before `b ⊗ x` under the cap on the first two factors is the zig-zag on `b`
beside `x`. -/
theorem cap_over_cup_beside (ε : b ⊗ a ⟶ 𝟙_ C) (η : 𝟙_ C ⟶ a ⊗ b) :
    b ◁ ((λ_ x).inv ≫ η ▷ x ≫ (α_ a b x).hom) ≫ (α_ b a (b ⊗ x)).inv ≫
      ε ▷ (b ⊗ x) ≫ (λ_ (b ⊗ x)).hom = zigzagOne ε η ▷ x := by
  rw [zigzagOne]
  monoidal

end CategoryTheory.MonoidalCategory

namespace CategoryTheory.Bicategory

variable {B₀ : Type u} [Bicategory.{w, v} B₀]

/-- Two commutation squares `f ≫ p ≅ p' ≫ k`, `k ≫ q ≅ q' ≫ m` pasted to
`f ≫ (p ≫ q) ≅ (p' ≫ q') ≫ m`. -/
def slidePaste {a b c a' b' c' : B₀} {f : a ⟶ a'} {k : b ⟶ b'} {m : c ⟶ c'} {p : a' ⟶ b'}
    {p' : a ⟶ b} {q : b' ⟶ c'} {q' : b ⟶ c} (i : f ≫ p ≅ p' ≫ k) (j : k ≫ q ≅ q' ≫ m) :
    f ≫ p ≫ q ≅ (p' ≫ q') ≫ m :=
  (α_ f p q).symm ≪≫ whiskerRightIso i q ≪≫ α_ p' k q ≪≫ whiskerLeftIso p' j ≪≫
    (α_ p' q' m).symm

/-- Pasting keeps commutation squares natural. -/
theorem slidePaste_naturality {a b c a' b' c' : B₀} {f f₁ : a ⟶ a'} {k k₁ : b ⟶ b'}
    {m m₁ : c ⟶ c'} {p : a' ⟶ b'} {p' : a ⟶ b} {q : b' ⟶ c'} {q' : b ⟶ c}
    {i : f ≫ p ≅ p' ≫ k} {i₁ : f₁ ≫ p ≅ p' ≫ k₁} {j : k ≫ q ≅ q' ≫ m}
    {j₁ : k₁ ≫ q ≅ q' ≫ m₁} {x : f ⟶ f₁} {y : k ⟶ k₁} {z : m ⟶ m₁}
    (hi : x ▷ p ≫ i₁.hom = i.hom ≫ p' ◁ y) (hj : y ▷ q ≫ j₁.hom = j.hom ≫ q' ◁ z) :
    x ▷ (p ≫ q) ≫ (slidePaste i₁ j₁).hom = (slidePaste i j).hom ≫ (p' ≫ q') ◁ z := by
  simp only [slidePaste, Iso.trans_hom, Iso.symm_hom, whiskerRightIso_hom, whiskerLeftIso_hom,
    whiskerRight_comp, comp_whiskerLeft, Category.assoc, Iso.hom_inv_id_assoc,
    Iso.inv_hom_id_assoc]
  rw [← comp_whiskerRight_assoc, hi, comp_whiskerRight_assoc, associator_naturality_middle_assoc,
    ← whiskerLeft_comp_assoc, hj, whiskerLeft_comp_assoc]

/-- A square `f ≫ p ≅ p' ≫ k` followed by `k ≫ q ≅ m` and by a 1-cell `r`. -/
def slideClose {a b a' b' c' d : B₀} {f : a ⟶ a'} {k : b ⟶ b'} {p : a' ⟶ b'} {p' : a ⟶ b}
    {q : b' ⟶ c'} {m : b ⟶ c'} (i : f ≫ p ≅ p' ≫ k) (j : k ≫ q ≅ m) (r : c' ⟶ d) :
    f ≫ (p ≫ q) ≫ r ≅ (p' ≫ m) ≫ r :=
  (α_ f (p ≫ q) r).symm ≪≫
    whiskerRightIso ((α_ f p q).symm ≪≫ whiskerRightIso i q ≪≫ α_ p' k q ≪≫ whiskerLeftIso p' j) r

/-- Closing a natural square keeps it natural. -/
theorem slideClose_naturality {a b a' b' c' d : B₀} {f f₁ : a ⟶ a'} {k k₁ : b ⟶ b'}
    {p : a' ⟶ b'} {p' : a ⟶ b} {q : b' ⟶ c'} {m m₁ : b ⟶ c'} {i : f ≫ p ≅ p' ≫ k}
    {i₁ : f₁ ≫ p ≅ p' ≫ k₁} {j : k ≫ q ≅ m} {j₁ : k₁ ≫ q ≅ m₁} (r : c' ⟶ d) {x : f ⟶ f₁}
    {y : k ⟶ k₁} {z : m ⟶ m₁} (hi : x ▷ p ≫ i₁.hom = i.hom ≫ p' ◁ y)
    (hj : y ▷ q ≫ j₁.hom = j.hom ≫ z) :
    x ▷ ((p ≫ q) ≫ r) ≫ (slideClose i₁ j₁ r).hom =
      (slideClose i j r).hom ≫ (p' ◁ z) ▷ r := by
  have h : x ▷ (p ≫ q) ≫ ((α_ f₁ p q).inv ≫ i₁.hom ▷ q ≫ (α_ p' k₁ q).hom ≫ p' ◁ j₁.hom) =
      ((α_ f p q).inv ≫ i.hom ▷ q ≫ (α_ p' k q).hom ≫ p' ◁ j.hom) ≫ p' ◁ z := by
    simp only [whiskerRight_comp, Category.assoc, Iso.hom_inv_id_assoc]
    rw [← comp_whiskerRight_assoc, hi, comp_whiskerRight_assoc,
      associator_naturality_middle_assoc, ← whiskerLeft_comp, hj, whiskerLeft_comp]
  simp only [slideClose, Iso.trans_hom, Iso.symm_hom, whiskerRightIso_hom, whiskerLeftIso_hom]
  rw [associator_inv_naturality_left_assoc, ← comp_whiskerRight, h, comp_whiskerRight,
    Category.assoc]

/-- An invertible 2-cell followed by its inverse drops out beside an identity 1-cell. -/
theorem whiskerLeft_id_slide_cancel {a : B₀} {z w : a ⟶ a} (η : 𝟙 a ⟶ z) (s : 𝟙 a ≫ z ≅ w) :
    ((ρ_ (𝟙 a)).inv ≫ 𝟙 a ◁ η ≫ s.hom) ≫ s.inv ≫ (λ_ z).hom = η := by
  simp

/-- A triangle whose sides carry whiskered identity 2-cells, without them. -/
theorem comp_eq_id_of_whiskered_id {a b c : B₀} {f g h : a ⟶ b} {r : b ⟶ c}
    (x : f ≫ r ⟶ g ≫ r) (φ : g ≫ r ⟶ h ≫ r) (y : h ≫ r ⟶ f ≫ r)
    (H : ((x ≫ g ◁ 𝟙 r) ≫ φ) ≫ y ≫ f ◁ 𝟙 r = 𝟙 _) : x ≫ φ ≫ y = 𝟙 _ := by
  simpa using H

namespace SymMonBicat

variable (N : SymMonBicat.{w, u, u})

section Tautological

/-- The 1-cells of `N` as generators over its objects. -/
abbrev TautologicalGen (a b : FreeMonoidalCategory N.carrier) : Type u :=
  N.evalWord (fun x => x) a ⟶ N.evalWord (fun x => x) b

/-- No generating 2-morphisms over the 1-cells of `N`. -/
abbrev TautologicalGen₂ {a b : FreeMonoidalCategory N.carrier}
    (_ _ : BinarySentence N.TautologicalGen a b) : Type u :=
  PEmpty.{u + 1}

/-- Two sentences in the 1-cells of `N` with the same class up to coherence have isomorphic
values in `N`. -/
theorem nonempty_iso_of_homMk_eq {a b : FreeMonoidalCategory N.carrier}
    {f g : BinarySentence N.TautologicalGen a b}
    (h : (CoherenceQuotient.homMk f : (⟨a⟩ : CoherenceQuotient N.TautologicalGen₂) ⟶ ⟨b⟩) =
      CoherenceQuotient.homMk g) :
    Nonempty (N.evalSentence (fun x => x) (fun k => k) f ≅
      N.evalSentence (fun x => x) (fun k => k) g) := by
  obtain ⟨p, hp⟩ := CoherenceQuotient.exists_isCoherence h
  have := N.isIso_evalParagraph_of_isCoherence (fun x => x) (fun k => k)
    (G₂ := N.TautologicalGen₂) (fun e => e.elim) p hp
  exact ⟨@asIso _ _ _ _ _ this⟩

end Tautological

variable {A B : N.carrier} (c : N.monoidal.tensorUnit.unit ⟶ N.monoidal.tensorObj A B)
  (e : N.monoidal.tensorObj B A ⟶ N.monoidal.tensorUnit.unit) (X : N.carrier)

/-- The cup `c` put before `X`: `X ⟶ 𝟙 ⊗ X ⟶ (A ⊗ B) ⊗ X ⟶ A ⊗ (B ⊗ X)`. -/
abbrev cupBefore : X ⟶ N.monoidal.tensorObj A (N.monoidal.tensorObj B X) :=
  (N.monoidal.tensorUnit.leftUnitor.inv.app X ≫ N.monoidal.tensorHom c (𝟙 X)) ≫
    N.monoidal.assocApp A B X

/-- Transposition down: `g ↦ (𝟙 ⊗ g) ≫ e`. -/
def transposeDown : (X ⟶ A) ⥤ (N.monoidal.tensorObj B X ⟶ N.monoidal.tensorUnit.unit) where
  obj g := N.monoidal.tensorHom (𝟙 B) g ≫ e
  map x := tensorMap₂ N.monoidal.tensor (𝟙 (𝟙 B)) x ▷ e
  map_id g := by
    rw [show tensorMap₂ N.monoidal.tensor (𝟙 (𝟙 B)) (𝟙 g) = 𝟙 (N.monoidal.tensorHom (𝟙 B) g)
      from N.monoidal.tensor.map₂_id _, id_whiskerRight]
  map_comp {g g' g''} x y := by
    rw [← comp_whiskerRight]
    refine congrArg (· ▷ e) ?_
    refine Eq.trans (congrArg N.monoidal.tensor.map₂ ?_) (N.monoidal.tensor.map₂_comp
      (show (𝟙 B ×ₘ g) ⟶ (𝟙 B ×ₘ g') from 𝟙 (𝟙 B) ×ₘ x)
      (show (𝟙 B ×ₘ g') ⟶ (𝟙 B ×ₘ g'') from 𝟙 (𝟙 B) ×ₘ y))
    exact Prod.ext (Category.comp_id _).symm rfl

/-- Transposition up: a 1-cell `h` is placed after the cup `c` and followed by the unitor. -/
def transposeUp : (N.monoidal.tensorObj B X ⟶ N.monoidal.tensorUnit.unit) ⥤ (X ⟶ A) where
  obj h := (N.cupBefore c X ≫ N.monoidal.tensorHom (𝟙 A) h) ≫ N.monoidal.tensorUnit.rApp A
  map y := (N.cupBefore c X ◁ tensorMap₂ N.monoidal.tensor (𝟙 (𝟙 A)) y) ▷
    N.monoidal.tensorUnit.rApp A
  map_id h := by
    rw [show tensorMap₂ N.monoidal.tensor (𝟙 (𝟙 A)) (𝟙 h) = 𝟙 (N.monoidal.tensorHom (𝟙 A) h)
      from N.monoidal.tensor.map₂_id _, whiskerLeft_id, id_whiskerRight]
  map_comp {h h' h''} x y := by
    rw [← comp_whiskerRight, ← whiskerLeft_comp]
    refine congrArg (fun t => (N.cupBefore c X ◁ t) ▷ N.monoidal.tensorUnit.rApp A) ?_
    refine Eq.trans (congrArg N.monoidal.tensor.map₂ ?_) (N.monoidal.tensor.map₂_comp
      (show (𝟙 A ×ₘ h) ⟶ (𝟙 A ×ₘ h') from 𝟙 (𝟙 A) ×ₘ x)
      (show (𝟙 A ×ₘ h') ⟶ (𝟙 A ×ₘ h'') from 𝟙 (𝟙 A) ×ₘ y))
    exact Prod.ext (Category.comp_id _).symm rfl

/-- The tensor product with `𝟙 A` of a composite, split. -/
def tensorLeftSplit {Y Z W : N.carrier} (g : Y ⟶ Z) (k : Z ⟶ W) :
    N.monoidal.tensorHom (𝟙 A) g ≫ N.monoidal.tensorHom (𝟙 A) k ≅
      N.monoidal.tensorHom (𝟙 A) (g ≫ k) :=
  tensorator N.monoidal.tensor (𝟙 A) (𝟙 A) g k ≪≫
    N.monoidal.tensorHomIso (λ_ (𝟙 A)) (Iso.refl _)

/-- The split is natural in the first 1-cell. -/
theorem tensorLeftSplit_naturality {Y Z W : N.carrier} {g g' : Y ⟶ Z} (v : g ⟶ g') (k : Z ⟶ W) :
    tensorMap₂ N.monoidal.tensor (𝟙 (𝟙 A)) v ▷ N.monoidal.tensorHom (𝟙 A) k ≫
        (N.tensorLeftSplit g' k).hom =
      (N.tensorLeftSplit g k).hom ≫ tensorMap₂ N.monoidal.tensor (𝟙 (𝟙 A)) (v ▷ k) := by
  let qg : ((A, Y) : N.carrier × N.carrier) ⟶ (A, Z) := 𝟙 A ×ₘ g
  let qg' : ((A, Y) : N.carrier × N.carrier) ⟶ (A, Z) := 𝟙 A ×ₘ g'
  let qk : ((A, Z) : N.carrier × N.carrier) ⟶ (A, W) := 𝟙 A ×ₘ k
  let V : qg ⟶ qg' := 𝟙 (𝟙 A) ×ₘ v
  let P : ((A, Y) : N.carrier × N.carrier) ⟶ (A, W) := 𝟙 A ×ₘ (g ≫ k)
  let P' : ((A, Y) : N.carrier × N.carrier) ⟶ (A, W) := 𝟙 A ×ₘ (g' ≫ k)
  let l : qg ≫ qk ⟶ P := (λ_ (𝟙 A)).hom ×ₘ 𝟙 (g ≫ k)
  let l' : qg' ≫ qk ⟶ P' := (λ_ (𝟙 A)).hom ×ₘ 𝟙 (g' ≫ k)
  let V' : P ⟶ P' := 𝟙 (𝟙 A) ×ₘ (v ▷ k)
  have key : V ▷ qk ≫ l' = l ≫ V' := by
    refine Prod.ext ?_ ?_
    · show 𝟙 (𝟙 A) ▷ 𝟙 A ≫ (λ_ (𝟙 A)).hom = (λ_ (𝟙 A)).hom ≫ 𝟙 (𝟙 A)
      simp
    · show v ▷ k ≫ 𝟙 (g' ≫ k) = 𝟙 (g ≫ k) ≫ v ▷ k
      simp
  have hr := N.monoidal.tensor.map₂_whisker_right V qk
  have key' := congrArg (fun t => N.monoidal.tensor.map₂ t) key
  simp only [PrelaxFunctor.map₂_comp] at key'
  show N.monoidal.tensor.map₂ V ▷ N.monoidal.tensor.map qk ≫ _ =
    _ ≫ N.monoidal.tensor.map₂ V'
  show _ ≫ (N.monoidal.tensor.mapComp qg' qk).inv ≫ N.monoidal.tensor.map₂ l' =
    ((N.monoidal.tensor.mapComp qg qk).inv ≫ N.monoidal.tensor.map₂ l) ≫ _
  rw [Category.assoc, ← key', hr]
  simp

/-- A 1-cell `g : X ⟶ A` slides through the cup: `g` followed by the zig-zag on `A` is `g`
transposed down and up again. -/
def transposeSlide (g : X ⟶ A) :
    g ≫ (N.cupBefore c A ≫ N.monoidal.tensorHom (𝟙 A) e) ≫ N.monoidal.tensorUnit.rApp A ≅
      (N.transposeUp c X).obj ((N.transposeDown e X).obj g) :=
  slideClose
    (slidePaste (slidePaste (N.monoidal.tensorUnit.leftUnitor.inv.naturality g)
        (N.monoidal.tensorNat (N.idTensorSquare c) (idNat g)))
      (N.monoidal.assocNat (𝟙 A) (𝟙 B) g))
    (N.tensorLeftSplit (N.monoidal.tensorHom (𝟙 B) g) e) (N.monoidal.tensorUnit.rApp A)

/-- The slide is natural. -/
theorem transposeSlide_naturality {g g' : X ⟶ A} (x : g ⟶ g') :
    x ▷ ((N.cupBefore c A ≫ N.monoidal.tensorHom (𝟙 A) e) ≫ N.monoidal.tensorUnit.rApp A) ≫
        (N.transposeSlide c e X g').hom =
      (N.transposeSlide c e X g).hom ≫
        (N.transposeUp c X).map ((N.transposeDown e X).map x) :=
  slideClose_naturality _ (slidePaste_naturality
      (slidePaste_naturality (N.lInvNat_naturality x)
        (N.tensorNat_idTensorSquare_naturality c x))
      (N.assocNat_naturality x))
    (N.tensorLeftSplit_naturality (tensorMap₂ N.monoidal.tensor (𝟙 (𝟙 B)) x) e)

variable {c e}
variable (ε₂ : (N.cupBefore c A ≫ N.monoidal.tensorHom (𝟙 A) e) ≫
    N.monoidal.tensorUnit.rApp A ≅ 𝟙 A)

/-- The unit: `g` is `g` followed by the straightened zig-zag on `A`, slid through the cup. -/
def transposeUnit : 𝟭 (X ⟶ A) ≅ N.transposeDown e X ⋙ N.transposeUp c X :=
  NatIso.ofComponents
    (fun g => (ρ_ g).symm ≪≫ whiskerLeftIso g ε₂.symm ≪≫ N.transposeSlide c e X g) fun {g g'} x => by
    show x ≫ (ρ_ g').inv ≫ g' ◁ ε₂.inv ≫ (N.transposeSlide c e X g').hom =
      ((ρ_ g).inv ≫ g ◁ ε₂.inv ≫ (N.transposeSlide c e X g).hom) ≫
        (N.transposeUp c X).map ((N.transposeDown e X).map x)
    simp only [Category.assoc]
    rw [rightUnitor_inv_naturality_assoc, ← whisker_exchange_assoc,
      N.transposeSlide_naturality c e X x]

variable (ε₁ : (((N.rightUnitorInvApp B ≫ N.monoidal.tensorHom (𝟙 B) c) ≫
    N.monoidal.assocInvApp B A B) ≫ N.monoidal.tensorHom e (𝟙 B)) ≫
    N.monoidal.tensorUnit.lApp B ≅ 𝟙 B)

include ε₁ in
/-- With a straight zig-zag on `B`, the cup before `X` under the cap is an identity. -/
theorem nonempty_capOverCupBefore_iso :
    Nonempty ((((N.monoidal.tensorHom (𝟙 B) (N.cupBefore c X) ≫
        N.monoidal.assocInvApp B A (N.monoidal.tensorObj B X)) ≫
        N.monoidal.tensorHom e (𝟙 (N.monoidal.tensorObj B X))) ≫
        N.monoidal.tensorUnit.lApp (N.monoidal.tensorObj B X)) ≅
      𝟙 (N.monoidal.tensorObj B X)) := by
  let a : FreeMonoidalCategory N.carrier := .of A
  let b : FreeMonoidalCategory N.carrier := .of B
  let x : FreeMonoidalCategory N.carrier := .of X
  let E : BinarySentence N.TautologicalGen (b.tensor a) .unit := .word (.gen e)
  let K : BinarySentence N.TautologicalGen .unit (a.tensor b) := .word (.gen c)
  obtain ⟨i⟩ := N.nonempty_iso_of_homMk_eq
    (f := (BinarySentence.word (.sym (.leftUnitor (b.tensor x)))).comp <|
      (E.tensor (.id (b.tensor x))).comp <|
      (BinarySentence.word (.symInv (.assoc b a (b.tensor x)))).comp <|
      (BinarySentence.id b).tensor <|
        (BinarySentence.word (.sym (.assoc a b x))).comp <|
        (K.tensor (.id x)).comp (.word (.symInv (.leftUnitor x))))
    (g := (BinarySentence.zigzagOne E K).tensor (.id x))
    (by
      rw [CoherenceQuotient.homMk_tensor (BinarySentence.zigzagOne E K),
        CoherenceQuotient.homMk_zigzagOne, CoherenceQuotient.homMk_id,
        MonoidalCategory.tensorHom_id]
      simp only [CoherenceQuotient.homMk_comp, CoherenceQuotient.homMk_tensor,
        CoherenceQuotient.homMk_id, CoherenceQuotient.homMk_assoc,
        CoherenceQuotient.homMk_assoc_inv, CoherenceQuotient.homMk_leftUnitor,
        CoherenceQuotient.homMk_leftUnitor_inv, MonoidalCategory.id_tensorHom,
        MonoidalCategory.tensorHom_id, Category.assoc]
      exact MonoidalCategory.cap_over_cup_beside _ _)
  exact ⟨i ≪≫ N.monoidal.tensorHomIso ε₁ (Iso.refl (𝟙 X)) ≪≫ N.monoidal.tensorIdIso B X⟩

include ε₁ in
/-- With a straight zig-zag on `B`, every `h` is isomorphic to `h` transposed up and down. -/
theorem nonempty_transpose_up_down_iso
    (h : N.monoidal.tensorObj B X ⟶ N.monoidal.tensorUnit.unit) :
    Nonempty ((N.transposeDown e X).obj ((N.transposeUp c X).obj h) ≅ h) := by
  let a : FreeMonoidalCategory N.carrier := .of A
  let b : FreeMonoidalCategory N.carrier := .of B
  let x : FreeMonoidalCategory N.carrier := .of X
  let E : BinarySentence N.TautologicalGen (b.tensor a) .unit := .word (.gen e)
  let K : BinarySentence N.TautologicalGen .unit (a.tensor b) := .word (.gen c)
  let H : BinarySentence N.TautologicalGen (b.tensor x) .unit := .word (.gen h)
  obtain ⟨i⟩ := N.nonempty_iso_of_homMk_eq
    (f := E.comp <| (BinarySentence.id b).tensor <|
      (BinarySentence.word (.symInv (.rightUnitor a))).comp <|
      ((BinarySentence.id a).tensor H).comp <|
      (BinarySentence.word (.sym (.assoc a b x))).comp <|
      (K.tensor (.id x)).comp (.word (.symInv (.leftUnitor x))))
    (g := H.comp ((BinarySentence.zigzagOne E K).tensor (.id x)))
    (by
      rw [CoherenceQuotient.homMk_comp H, CoherenceQuotient.homMk_tensor
          (BinarySentence.zigzagOne E K), CoherenceQuotient.homMk_zigzagOne,
        CoherenceQuotient.homMk_id, MonoidalCategory.tensorHom_id]
      simp only [CoherenceQuotient.homMk_comp, CoherenceQuotient.homMk_tensor,
        CoherenceQuotient.homMk_id, CoherenceQuotient.homMk_assoc,
        CoherenceQuotient.homMk_rightUnitor_inv, CoherenceQuotient.homMk_leftUnitor_inv,
        MonoidalCategory.id_tensorHom, MonoidalCategory.tensorHom_id, Category.assoc]
      exact MonoidalCategory.transpose_up_down _ _ _)
  exact ⟨i ≪≫ whiskerRightIso
    (N.monoidal.tensorHomIso ε₁ (Iso.refl (𝟙 X)) ≪≫ N.monoidal.tensorIdIso B X) h ≪≫ λ_ h⟩

include ε₁ in
/-- With a straight zig-zag on `B`, transposition up is faithful. -/
theorem transposeUp_faithful : (N.transposeUp c X).Faithful := by
  refine ⟨fun {h h'} {y y'} H => ?_⟩
  have H' := eq_of_whiskerRight_eq_of_iso (r := N.monoidal.tensorUnit.rApp A)
    (r' := N.rightUnitorInvApp A) (N.monoidal.tensorUnit.rightUnitor.unitAppIso A) H
  obtain ⟨ε⟩ := N.nonempty_capOverCupBefore_iso X ε₁ (e := e) (c := c)
  exact eq_of_whiskerLeft_eq_of_iso ε
    (N.whiskerLeft_eq_of_whiskerLeft_tensor_eq (N.cupBefore c X) e H')

include ε₁ ε₂ in
/-- With both zig-zags straight, transposition down is an equivalence. -/
theorem transposeDown_isEquivalence : (N.transposeDown e X).IsEquivalence := by
  have hG := N.transposeUp_faithful X ε₁
  let η := N.transposeUnit X ε₂
  have hFG : (N.transposeDown e X ⋙ N.transposeUp c X).Faithful := Functor.Faithful.of_iso η
  have hF : (N.transposeDown e X).Faithful :=
    Functor.Faithful.of_comp _ (N.transposeUp c X)
  have hF' : (N.transposeDown e X).Full := ⟨fun {g g'} y =>
    ⟨η.hom.app g ≫ (N.transposeUp c X).map y ≫ η.inv.app g', by
      apply hG.map_injective
      have := η.hom.naturality (η.hom.app g ≫ (N.transposeUp c X).map y ≫ η.inv.app g')
      dsimp at this
      simp only [Category.assoc, η.inv_hom_id_app] at this
      exact ((cancel_epi (η.hom.app g)).1 this).symm.trans (Category.comp_id _)⟩⟩
  have hF'' : (N.transposeDown e X).EssSurj :=
    ⟨fun h => ⟨_, N.nonempty_transpose_up_down_iso X ε₁ h⟩⟩
  exact { }

include ε₁ ε₂ in
/-- With both zig-zags straight, transposition up is an equivalence. -/
theorem transposeUp_isEquivalence : (N.transposeUp c X).IsEquivalence := by
  have := N.transposeDown_isEquivalence X ε₂ ε₁
  have : (N.transposeDown e X ⋙ N.transposeUp c X).IsEquivalence :=
    Functor.isEquivalence_of_iso (N.transposeUnit X ε₂)
  exact Functor.isEquivalence_of_comp_left (N.transposeDown e X) (N.transposeUp c X)

/-- With both zig-zags straight, transposition is an adjoint equivalence whose unit is given by
the inverse of the cusp on `A`. -/
noncomputable def transposeEquivalence :
    (X ⟶ A) ≌ (N.monoidal.tensorObj B X ⟶ N.monoidal.tensorUnit.unit) :=
  haveI := N.transposeUp_isEquivalence X ε₂ ε₁
  { functor := N.transposeDown e X
    inverse := N.transposeUp c X
    unitIso := N.transposeUnit X ε₂
    counitIso := NatIso.ofComponents
      (fun h => (Functor.FullyFaithful.ofFullyFaithful (N.transposeUp c X)).preimageIso
        ((N.transposeUnit X ε₂).app ((N.transposeUp c X).obj h)).symm)
      (fun {h h'} y => (N.transposeUp c X).map_injective (by
        simp only [Functor.map_comp, Functor.FullyFaithful.preimageIso_hom,
          Functor.FullyFaithful.map_preimage, Functor.comp_map, Functor.id_map, Iso.symm_hom,
          Iso.app_inv]
        exact (N.transposeUnit X ε₂).inv.naturality ((N.transposeUp c X).map y)))
    functor_unitIso_comp := fun g => (N.transposeUp c X).map_injective (by
      simp only [Functor.map_comp, Functor.map_id, NatIso.ofComponents_hom_app,
        Functor.FullyFaithful.preimageIso_hom, Functor.FullyFaithful.map_preimage, Iso.symm_hom,
        Iso.app_inv]
      have h : (N.transposeUnit X ε₂).hom.app
            ((N.transposeUp c X).obj ((N.transposeDown e X).obj g)) =
          (N.transposeUp c X).map ((N.transposeDown e X).map ((N.transposeUnit X ε₂).hom.app g)) :=
        (cancel_epi ((N.transposeUnit X ε₂).hom.app g)).1
          ((N.transposeUnit X ε₂).hom.naturality ((N.transposeUnit X ε₂).hom.app g))
      rw [← h]
      exact (N.transposeUnit X ε₂).hom_inv_id_app _) }

/-- The counit at a transposed 1-cell is determined by the triangle identity. -/
theorem transposeEquivalence_counit (g : X ⟶ A) (k : (N.transposeDown e X).obj
      ((N.transposeUp c X).obj ((N.transposeDown e X).obj g)) ⟶ (N.transposeDown e X).obj g)
    (hk : (N.transposeDown e X).map ((N.transposeUnit X ε₂).hom.app g) ≫ k = 𝟙 _) :
    (N.transposeEquivalence X ε₂ ε₁).counitIso.hom.app ((N.transposeDown e X).obj g) = k := by
  have h := (N.transposeEquivalence X ε₂ ε₁).functor_unitIso_comp g
  exact (cancel_epi ((N.transposeDown e X).map ((N.transposeUnit X ε₂).hom.app g))).1
    (h.trans hk.symm)

end SymMonBicat

end CategoryTheory.Bicategory
