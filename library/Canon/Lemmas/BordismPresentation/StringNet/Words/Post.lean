import Canon.Lemmas.Autonomous.ListTensor
import Mathlib.CategoryTheory.Monoidal.Linear
import Mathlib.CategoryTheory.Monoidal.Preadditive

/-!
# Morphisms applied inside a word

For objects `o l` of a monoidal category indexed by letters, a morphism between the products of
two words `X` and `Y` acts between the products of `U X W` and `U Y W`.  The equalities of words
are arguments of this operation, so that no transport along the associativity of concatenation
occurs in the computations with it.

## Main definitions and results

* `BordismPresentation.StringNets.inWord`: the operation.
* `BordismPresentation.StringNets.inWord_inWord`: it is associative.
* `BordismPresentation.StringNets.inWord_exchange`: morphisms on disjoint subwords commute.
-/

namespace BordismPresentation.StringNets

open CategoryTheory MonoidalCategory Autonomous

universe w v u

variable {ι : Type w} {C : Type u} [Category.{v} C] [MonoidalCategory C] {o : ι → C}

/-- A morphism of products of words with a word on its left. -/
def onRight (U : List ι) {X Y : List ι} (f : listObj o X ⟶ listObj o Y) :
    listObj o (U ++ X) ⟶ listObj o (U ++ Y) :=
  (appIso o U X).hom ≫ listObj o U ◁ f ≫ (appIso o U Y).inv

/-- A morphism of products of words with a word on its right. -/
def onLeft {X Y : List ι} (f : listObj o X ⟶ listObj o Y) (W : List ι) :
    listObj o (X ++ W) ⟶ listObj o (Y ++ W) :=
  (appIso o X W).hom ≫ f ▷ listObj o W ≫ (appIso o Y W).inv

/-- A word on the left keeps identities. -/
theorem onRight_id (U X : List ι) : onRight U (𝟙 (listObj o X)) = 𝟙 _ := by
  simp [onRight]

/-- A word on the right keeps identities. -/
theorem onLeft_id (X W : List ι) : onLeft (𝟙 (listObj o X)) W = 𝟙 _ := by
  simp [onLeft]

/-- A word on the left keeps composites. -/
theorem onRight_comp (U : List ι) {X Y Z : List ι} (f : listObj o X ⟶ listObj o Y)
    (g : listObj o Y ⟶ listObj o Z) : onRight U (f ≫ g) = onRight U f ≫ onRight U g := by
  simp [onRight]

/-- A word on the right keeps composites. -/
theorem onLeft_comp {X Y Z : List ι} (f : listObj o X ⟶ listObj o Y)
    (g : listObj o Y ⟶ listObj o Z) (W : List ι) :
    onLeft (f ≫ g) W = onLeft f W ≫ onLeft g W := by
  simp [onLeft]

/-- A word on the left of a transport is a transport. -/
theorem onRight_castIso (U : List ι) {X Y : List ι} (h : X = Y) :
    onRight U (castIso o h).hom = (castIso o (congrArg (U ++ ·) h)).hom := by
  subst h
  simp [onRight]

/-- A word on the right of a transport is a transport. -/
theorem onLeft_castIso {X Y : List ι} (h : X = Y) (W : List ι) :
    onLeft (castIso o h).hom W = (castIso o (congrArg (· ++ W) h)).hom := by
  subst h
  simp [onLeft]

/-- The empty word on the left changes nothing. -/
theorem onRight_nil {X Y : List ι} (f : listObj o X ⟶ listObj o Y) : onRight [] f = f := by
  simp [onRight]

/-- The empty word on the right changes nothing. -/
theorem onLeft_nil {X Y : List ι} (f : listObj o X ⟶ listObj o Y) :
    onLeft f [] = (castIso o (List.append_nil X)).hom ≫ f ≫
      (castIso o (List.append_nil Y).symm).hom := by
  have hY : (appIso o Y []).inv = (ρ_ _).hom ≫ (castIso o (List.append_nil Y).symm).hom := by
    rw [← appIso_nil_right_inv o Y, Category.assoc, castIso_hom_trans, castIso_refl, Iso.refl_hom,
      Category.comp_id]
  rw [onLeft, appIso_nil_right, hY]
  simp

/-- Two words on the left are their concatenation on the left. -/
theorem onRight_onRight (U U' : List ι) {X Y : List ι} (f : listObj o X ⟶ listObj o Y) :
    onRight U (onRight U' f) = (castIso o (List.append_assoc U U' X).symm).hom ≫
      onRight (U ++ U') f ≫ (castIso o (List.append_assoc U U' Y)).hom := by
  rw [← cancel_mono ((appIso o U (U' ++ Y)).hom ≫ listObj o U ◁ (appIso o U' Y).hom),
    ← cancel_epi (castIso o (List.append_assoc U U' X)).hom]
  simp only [onRight, Category.assoc, castIso_hom_trans_assoc, castIso_refl, Iso.refl_hom,
    Category.id_comp]
  rw [← appIso_assoc, Iso.inv_hom_id_assoc, Iso.inv_hom_id_assoc,
    ← MonoidalCategory.whiskerLeft_comp]
  simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id, MonoidalCategory.whiskerLeft_comp]
  rw [← reassoc_of% (appIso_assoc o U U' X), whisker_exchange_assoc]
  simp

/-- Two words on the right are their concatenation on the right. -/
theorem onLeft_onLeft {X Y : List ι} (f : listObj o X ⟶ listObj o Y) (W W' : List ι) :
    onLeft (onLeft f W) W' = (castIso o (List.append_assoc X W W')).hom ≫
      onLeft f (W ++ W') ≫ (castIso o (List.append_assoc Y W W').symm).hom := by
  rw [← cancel_mono ((appIso o (Y ++ W) W').hom ≫ (appIso o Y W).hom ▷ listObj o W' ≫
    (α_ _ _ _).hom)]
  simp only [onLeft, Category.assoc]
  rw [Iso.inv_hom_id_assoc, appIso_assoc, castIso_hom_trans_assoc, castIso_refl, Iso.refl_hom,
    Category.id_comp, Iso.inv_hom_id_assoc, ← whisker_exchange]
  rw [← reassoc_of% (appIso_assoc o X W W')]
  simp

/-- A word on the left commutes with a word on the right. -/
theorem onLeft_onRight (U : List ι) {X Y : List ι} (f : listObj o X ⟶ listObj o Y) (W : List ι) :
    onLeft (onRight U f) W = (castIso o (List.append_assoc U X W)).hom ≫
      onRight U (onLeft f W) ≫ (castIso o (List.append_assoc U Y W).symm).hom := by
  rw [← cancel_mono ((appIso o (U ++ Y) W).hom ≫ (appIso o U Y).hom ▷ listObj o W ≫
    (α_ _ _ _).hom)]
  simp only [onLeft, onRight, Category.assoc]
  rw [Iso.inv_hom_id_assoc, appIso_assoc, castIso_hom_trans_assoc, castIso_refl, Iso.refl_hom,
    Category.id_comp, Iso.inv_hom_id_assoc, ← MonoidalCategory.whiskerLeft_comp]
  simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id, MonoidalCategory.whiskerLeft_comp]
  rw [← reassoc_of% (appIso_assoc o U X W)]
  simp

/-- Morphisms on the two halves of a word commute. -/
theorem onLeft_comp_onRight {X Y X' Y' : List ι} (f : listObj o X ⟶ listObj o Y)
    (g : listObj o X' ⟶ listObj o Y') :
    onLeft f X' ≫ onRight Y g = onRight X g ≫ onLeft f Y' := by
  simp [onLeft, onRight, ← whisker_exchange_assoc]

/-- A morphism applied to the middle part of a word. -/
def inWord {L L' X Y : List ι} (U W : List ι) (h : L = U ++ (X ++ W)) (h' : L' = U ++ (Y ++ W))
    (f : listObj o X ⟶ listObj o Y) : listObj o L ⟶ listObj o L' :=
  (castIso o h).hom ≫ onRight U (onLeft f W) ≫ (castIso o h'.symm).hom

variable {L L' L'' X Y Z : List ι} (U W : List ι)

/-- Applying the identity inside a word is a transport. -/
theorem inWord_id (h : L = U ++ (X ++ W)) (h' : L' = U ++ (X ++ W)) :
    inWord U W h h' (𝟙 (listObj o X)) = (castIso o (h.trans h'.symm)).hom := by
  simp [inWord, onLeft_id, onRight_id]

/-- Applying the identity inside a word gives the identity. -/
theorem inWord_id_self (h h' : L = U ++ (X ++ W)) :
    inWord U W h h' (𝟙 (listObj o X)) = 𝟙 _ := by
  simp [inWord, onLeft_id, onRight_id]

/-- A transport inside a word is a transport. -/
theorem inWord_castIso (h : L = U ++ (X ++ W)) (h' : L' = U ++ (Y ++ W)) (e : X = Y) :
    inWord (o := o) U W h h' (castIso o e).hom =
      (castIso o (show L = L' by subst e; exact h.trans h'.symm)).hom := by
  subst e
  rw [castIso_refl, Iso.refl_hom, inWord_id]

/-- Applying morphisms one after the other inside a word. -/
@[reassoc]
theorem inWord_comp (h : L = U ++ (X ++ W)) (h' : L' = U ++ (Y ++ W))
    (h'' : L'' = U ++ (Z ++ W)) (f : listObj o X ⟶ listObj o Y) (g : listObj o Y ⟶ listObj o Z) :
    inWord U W h h' f ≫ inWord U W h' h'' g = inWord U W h h'' (f ≫ g) := by
  simp [inWord, onLeft_comp, onRight_comp]

/-- A transport before a morphism inside a word. -/
@[reassoc]
theorem castIso_comp_inWord (e : L'' = L) (h : L = U ++ (X ++ W)) (h' : L' = U ++ (Y ++ W))
    (f : listObj o X ⟶ listObj o Y) :
    (castIso o e).hom ≫ inWord U W h h' f = inWord U W (e.trans h) h' f := by
  simp [inWord]

/-- A transport after a morphism inside a word. -/
@[reassoc]
theorem inWord_comp_castIso (e : L' = L'') (h : L = U ++ (X ++ W)) (h' : L' = U ++ (Y ++ W))
    (f : listObj o X ⟶ listObj o Y) :
    inWord U W h h' f ≫ (castIso o e).hom = inWord U W h (e.symm.trans h') f := by
  simp [inWord]

/-- A morphism applied to a whole word. -/
theorem inWord_whole (h : L = [] ++ (X ++ [])) (h' : L' = [] ++ (Y ++ []))
    (f : listObj o X ⟶ listObj o Y) :
    inWord [] [] h h' f = (castIso o (h.trans (List.append_nil X))).hom ≫ f ≫
      (castIso o (h'.trans (List.append_nil Y)).symm).hom := by
  simp [inWord, onLeft_nil, onRight_nil]

/-- Applying a morphism inside a word that is inside a word. -/
theorem inWord_inWord {A B : List ι} (U' W' : List ι) (h : L = U ++ (A ++ W))
    (h' : L' = U ++ (B ++ W)) (k : A = U' ++ (X ++ W')) (k' : B = U' ++ (Y ++ W'))
    (e : L = (U ++ U') ++ (X ++ (W' ++ W))) (e' : L' = (U ++ U') ++ (Y ++ (W' ++ W)))
    (f : listObj o X ⟶ listObj o Y) :
    inWord U W h h' (inWord U' W' k k' f) = inWord (U ++ U') (W' ++ W) e e' f := by
  subst k k'
  simp only [inWord, castIso_refl, Iso.refl_hom, Category.id_comp, Category.comp_id,
    onLeft_onRight, onLeft_onLeft, onRight_comp, onRight_castIso,
    onRight_onRight, Category.assoc, castIso_hom_trans_assoc, castIso_hom_trans]

/-- Morphisms on disjoint parts of a word commute. -/
theorem inWord_exchange {X' Y' : List ι} (M : List ι) {L₁ L₂ : List ι}
    (h : L = U ++ (X ++ (M ++ (X' ++ W)))) (h₁ : L₁ = U ++ (Y ++ (M ++ (X' ++ W))))
    (k : L₁ = (U ++ (Y ++ M)) ++ (X' ++ W)) (k' : L' = (U ++ (Y ++ M)) ++ (Y' ++ W))
    (l : L = (U ++ (X ++ M)) ++ (X' ++ W)) (l₂ : L₂ = (U ++ (X ++ M)) ++ (Y' ++ W))
    (m : L₂ = U ++ (X ++ (M ++ (Y' ++ W)))) (m' : L' = U ++ (Y ++ (M ++ (Y' ++ W))))
    (f : listObj o X ⟶ listObj o Y) (g : listObj o X' ⟶ listObj o Y') :
    inWord U _ h h₁ f ≫ inWord _ W k k' g = inWord _ W l l₂ g ≫ inWord U _ m m' f := by
  subst h h₁
  obtain rfl := m
  obtain rfl := m'
  simp only [inWord, castIso_refl, Iso.refl_hom, Category.id_comp, Category.comp_id,
    Category.assoc]
  have hg : ∀ A : List ι, onRight (U ++ (A ++ M)) (onLeft g W) =
      (castIso o (show (U ++ (A ++ M)) ++ (X' ++ W) = U ++ (A ++ (M ++ (X' ++ W))) by simp)).hom ≫
        onRight U (onRight A (onRight M (onLeft g W))) ≫
        (castIso o (show U ++ (A ++ (M ++ (Y' ++ W))) = (U ++ (A ++ M)) ++ (Y' ++ W) by
          simp)).hom := by
    intro A
    simp only [onRight_onRight, onRight_comp, onRight_castIso, Category.assoc,
      castIso_hom_trans_assoc, castIso_hom_trans, castIso_refl, Iso.refl_hom, Category.id_comp,
      Category.comp_id]
  simp only [hg, Category.assoc, castIso_hom_trans_assoc, castIso_hom_trans, castIso_refl,
    Iso.refl_hom, Category.id_comp, Category.comp_id]
  rw [← onRight_comp, ← onRight_comp, onLeft_comp_onRight]

/-- A composite inside a word is the composite of the morphisms inside the word. -/
theorem inWord_of_comp (h : L = U ++ (X ++ W)) (h'' : L'' = U ++ (Z ++ W))
    (f : listObj o X ⟶ listObj o Y) (g : listObj o Y ⟶ listObj o Z) :
    inWord U W h h'' (f ≫ g) = inWord U W h rfl f ≫ inWord U W rfl h'' g :=
  (inWord_comp U W h rfl h'' f g).symm

/-- A morphism inside a word inside a word, at the concatenated position. -/
theorem inWord_nest {A B : List ι} (U' W' : List ι) (h : L = U ++ (A ++ W))
    (h' : L' = U ++ (B ++ W)) (k : A = U' ++ (X ++ W')) (k' : B = U' ++ (Y ++ W'))
    (f : listObj o X ⟶ listObj o Y) :
    inWord U W h h' (inWord U' W' k k' f) =
      inWord (U ++ U') (W' ++ W) (by rw [h, k]; simp) (by rw [h', k']; simp) f :=
  inWord_inWord U W U' W' h h' k k' _ _ f

/-- Two composites inside words that differ by the spelling of the words. -/
theorem inWord_comp_congr {Y' Z' M M' U' W' A B A' B' : List ι} (e : M = M') (hU : U = U')
    (hW : W = W') (hA : A = A') (hB : B = B') (h : L = U ++ (X ++ W)) (h' : M = U ++ (Y ++ W))
    (k : M = A ++ (Y' ++ B)) (k' : L'' = A ++ (Z' ++ B)) (a : L = U' ++ (X ++ W'))
    (a' : M' = U' ++ (Y ++ W')) (b : M' = A' ++ (Y' ++ B')) (b' : L'' = A' ++ (Z' ++ B'))
    (f : listObj o X ⟶ listObj o Y) (g : listObj o Y' ⟶ listObj o Z') :
    inWord U W h h' f ≫ inWord A B k k' g = inWord U' W' a a' f ≫ inWord A' B' b b' g := by
  subst e hU hW hA hB
  rfl

/-- The same morphism inside two spellings of one word. -/
theorem inWord_heq {U' W' M M' : List ι} (eL : L = L') (eM : M = M') (hU : U = U') (hW : W = W')
    (h : L = U ++ (X ++ W)) (h' : M = U ++ (Y ++ W)) (a : L' = U' ++ (X ++ W'))
    (a' : M' = U' ++ (Y ++ W')) (f : listObj o X ⟶ listObj o Y) :
    HEq (inWord U W h h' f) (inWord U' W' a a' f) := by
  subst eL eM hU hW
  rfl

/-- Composites with the same morphism inside two spellings of one word. -/
theorem inWord_comp_heq {U' W' M M' N N' : List ι} (eL : L = L') (eM : M = M') (eN : N = N')
    (hU : U = U') (hW : W = W') (h : L = U ++ (X ++ W)) (h' : M = U ++ (Y ++ W))
    (a : L' = U' ++ (X ++ W')) (a' : M' = U' ++ (Y ++ W')) (f : listObj o X ⟶ listObj o Y)
    {g : listObj o M ⟶ listObj o N} {g' : listObj o M' ⟶ listObj o N'} (hg : HEq g g') :
    HEq (inWord U W h h' f ≫ g) (inWord U' W' a a' f ≫ g') := by
  subst eL eM eN hU hW
  cases hg
  rfl

/-- A morphism on the left and then one on the right of it, in the other order. -/
@[reassoc]
theorem inWord_swap {X' Y' U₂ W₁ : List ι} (M : List ι) {L₁ : List ι}
    (eU : U₂ = U ++ (Y ++ M)) (eW : W₁ = M ++ (X' ++ W)) (h : L = U ++ (X ++ W₁))
    (h₁ : L₁ = U ++ (Y ++ W₁)) (k : L₁ = U₂ ++ (X' ++ W)) (k' : L' = U₂ ++ (Y' ++ W))
    (f : listObj o X ⟶ listObj o Y) (g : listObj o X' ⟶ listObj o Y') :
    inWord U W₁ h h₁ f ≫ inWord U₂ W k k' g =
      inWord (L' := (U ++ (X ++ M)) ++ (Y' ++ W)) (U ++ (X ++ M)) W
          (by rw [h, eW]; simp) rfl g ≫
        inWord U (M ++ (Y' ++ W)) (by simp) (by rw [k', eU]; simp) f := by
  subst eU eW
  exact inWord_exchange U W M h h₁ k k' _ rfl _ _ f g

/-- A morphism on the right and then one on the left of it, in the other order. -/
@[reassoc]
theorem inWord_swap' {X' Y' U₁ W₂ : List ι} (M : List ι) {L₁ : List ι}
    (eU : U₁ = U ++ (X ++ M)) (eW : W₂ = M ++ (Y' ++ W)) (h : L = U₁ ++ (X' ++ W))
    (h₁ : L₁ = U₁ ++ (Y' ++ W)) (k : L₁ = U ++ (X ++ W₂)) (k' : L' = U ++ (Y ++ W₂))
    (g : listObj o X' ⟶ listObj o Y') (f : listObj o X ⟶ listObj o Y) :
    inWord U₁ W h h₁ g ≫ inWord U W₂ k k' f =
      inWord (L' := U ++ (Y ++ (M ++ (X' ++ W)))) U (M ++ (X' ++ W))
          (by rw [h, eU]; simp) rfl f ≫
        inWord (U ++ (Y ++ M)) W (by simp) (by rw [k', eW]; simp) g := by
  subst eU eW
  exact (inWord_exchange U W M (L₂ := L₁) _ rfl _ _ h h₁ k k' f g).symm

/-- An identity between two morphisms inside a word holds inside every longer word. -/
@[reassoc]
theorem inWord_lift {X' Y' K U' W' U'' W'' P Q P' Q' A L₁ : List ι}
    {f : listObj o X ⟶ listObj o Y} {g : listObj o X' ⟶ listObj o Y'}
    {a : A = U' ++ (X ++ W')} {a' : K = U' ++ (Y ++ W')} {b : K = U'' ++ (X' ++ W'')}
    {b' : A = U'' ++ (Y' ++ W'')} (hfg : inWord U' W' a a' f ≫ inWord U'' W'' b b' g = 𝟙 _)
    (eP : P = U ++ U') (eQ : Q = W' ++ W) (eP' : P' = U ++ U'') (eQ' : Q' = W'' ++ W)
    (h : L = P ++ (X ++ Q)) (h₁ : L₁ = P ++ (Y ++ Q)) (k : L₁ = P' ++ (X' ++ Q'))
    (k' : L' = P' ++ (Y' ++ Q')) :
    inWord P Q h h₁ f ≫ inWord P' Q' k k' g =
      (castIso o (show L = L' by
        have e : ∀ {R S T : List ι}, A = R ++ (T ++ S) →
            (U ++ R) ++ (T ++ (S ++ W)) = U ++ (A ++ W) := fun e => by simp [e]
        rw [h, k', eP, eQ, eP', eQ', e a, e b'])).hom := by
  subst eP eQ eP' eQ'
  rw [← inWord_inWord U W U' W' (A := A) (B := K) (by rw [h, a]; simp) (by rw [h₁, a']; simp)
      a a' h h₁ f,
    ← inWord_inWord U W U'' W'' (A := K) (B := A) (by rw [h₁, a']; simp) (by rw [k', b']; simp)
      b b' k k' g, inWord_comp, hfg, inWord_id]

section Linear

variable [Preadditive C] [MonoidalPreadditive C]

/-- Applying morphisms inside a word is additive. -/
theorem inWord_add (h : L = U ++ (X ++ W)) (h' : L' = U ++ (Y ++ W))
    (f g : listObj o X ⟶ listObj o Y) :
    inWord U W h h' (f + g) = inWord U W h h' f + inWord U W h h' g := by
  simp [inWord, onLeft, onRight]

variable {k : Type*} [Semiring k] [Linear k C] [MonoidalLinear k C]

/-- Applying morphisms inside a word is homogeneous. -/
theorem inWord_smul (h : L = U ++ (X ++ W)) (h' : L' = U ++ (Y ++ W)) (c : k)
    (f : listObj o X ⟶ listObj o Y) :
    inWord U W h h' (c • f) = c • inWord U W h h' f := by
  simp [inWord, onLeft, onRight]

end Linear

end BordismPresentation.StringNets
