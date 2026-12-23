import Canon.AlgebraicTopology.Quasicategory.Operad.Algebra
import Mathlib.CategoryTheory.FiberedCategory.Cocartesian
import Mathlib.CategoryTheory.Monoidal.Category
import Mathlib.AlgebraicTopology.SimplexCategory.Basic

universe w w' u u' v v'

open CategoryTheory MonoidalCategory Simplicial Opposite

namespace CategoryTheory

/-- A list `(g₁, …, gₘ)` of arrows `gᵢ : R aᵢ bᵢ`, the input of multicategorical composition.
See more: Gepner–Haugseng, Enriched ∞-categories via non-symmetric ∞-operads, §2.1, unnumbered.
Catalogue: ht-def-multicategory. -/
inductive Multicategory.HomList {α : Type u} {β : Type v} (R : α → β → Sort w) :
    List α → List β → Sort (max (u + 1) (v + 1) w)
  /-- The empty list. -/
  | nil : Multicategory.HomList R [] []
  /-- `g :: gs`. -/
  | cons {a : α} {b : β} {as : List α} {bs : List β} :
      R a b → Multicategory.HomList R as bs → Multicategory.HomList R (a :: as) (b :: bs)

namespace Multicategory.HomList

variable {α : Type u} {β : Type v} {R : α → β → Sort w}

/-- Concatenation of lists of arrows.
See more: Gepner–Haugseng, Enriched ∞-categories via non-symmetric ∞-operads, §2.1, unnumbered.
Catalogue: ht-def-multicategory. -/
def append : {as : List α} → {bs : List β} → {as' : List α} → {bs' : List β} →
    HomList R as bs → HomList R as' bs' → HomList R (as ++ as') (bs ++ bs') :=
  fun x0 x1 => match x0, x1 with
  | .nil, h => h
  | .cons r t, h => .cons r (append t h)

/-- Flattening a list of lists of arrows.
See more: Gepner–Haugseng, Enriched ∞-categories via non-symmetric ∞-operads, §2.1, unnumbered.
Catalogue: ht-def-multicategory. -/
def flatten : {ass : List (List α)} → {bss : List (List β)} →
    HomList (HomList R) ass bss → HomList R ass.flatten bss.flatten :=
  fun x0 => match x0 with
  | .nil => .nil
  | .cons h t => h.append (flatten t)

/-- The list of identities `(id_{Y₁}, …, id_{Yₘ})`.
See more: Gepner–Haugseng, Enriched ∞-categories via non-symmetric ∞-operads, §2.1, unnumbered.
Catalogue: ht-def-multicategory. -/
def ids {C : Type u} {Hom : List C → C → Sort w} (id : ∀ X : C, Hom [X] X) :
    (Ys : List C) → HomList Hom (Ys.map fun Y => [Y]) Ys :=
  fun x0 => match x0 with
  | [] => .nil
  | Y :: Ys => .cons (id Y) (ids id Ys)

/-- The image `(F g₁, …, F gₘ)` of a list of arrows under a map of arrows.
See more: Gepner–Haugseng, Enriched ∞-categories via non-symmetric ∞-operads, §2.1, unnumbered.
Catalogue: ht-def-multifunctor. -/
def map {α' : Type u'} {β' : Type v'} {R' : α' → β' → Sort w'} (f : α → α') (g : β → β')
    (F : ∀ {a b}, R a b → R' (f a) (g b)) : {as : List α} → {bs : List β} →
    HomList R as bs → HomList R' (as.map f) (bs.map g) :=
  fun x0 => match x0 with
  | .nil => .nil
  | .cons r t => .cons (F r) (map f g F t)

/-- Componentwise composition `(g₁ ∘ (h₁ⱼ)ⱼ, …, gₘ ∘ (hₘⱼ)ⱼ)`.
See more: Gepner–Haugseng, Enriched ∞-categories via non-symmetric ∞-operads, §2.1, unnumbered.
Catalogue: ht-def-multicategory. -/
def zipComp {C : Type u} {Hom : List C → C → Sort w}
    (comp : ∀ {Ys : List C} {Z : C} {Xss : List (List C)},
      Hom Ys Z → HomList Hom Xss Ys → Hom Xss.flatten Z) :
    {Xss : List (List C)} → {Ys : List C} → {Wsss : List (List (List C))} →
    HomList Hom Xss Ys → HomList (HomList Hom) Wsss Xss → HomList Hom (Wsss.map List.flatten) Ys :=
  fun x0 x1 => match x0, x1 with
  | .nil, .nil => .nil
  | .cons g gs, .cons hs hss => .cons (comp g hs) (zipComp comp gs hss)

/-- The first `i` arrows `(g₁, …, gᵢ)` of a list of arrows.
See more: Gepner–Haugseng, Enriched ∞-categories via non-symmetric ∞-operads, Definition 2.2.1.
Catalogue: ht-def-category-of-operators-of-a-multicategory. -/
def take : (i : ℕ) → {as : List α} → {bs : List β} → HomList R as bs →
    HomList R (as.take i) (bs.take i) :=
  fun i {_ _} x0 => match i, x0 with
  | 0, _ => .nil
  | _ + 1, .nil => .nil
  | i + 1, .cons r t => .cons r (take i t)

/-- A list of arrows without its first `i` arrows.
See more: Gepner–Haugseng, Enriched ∞-categories via non-symmetric ∞-operads, Definition 2.2.1.
Catalogue: ht-def-category-of-operators-of-a-multicategory. -/
def drop : (i : ℕ) → {as : List α} → {bs : List β} → HomList R as bs →
    HomList R (as.drop i) (bs.drop i) :=
  fun i {_ _} x0 => match i, x0 with
  | 0, x => x
  | _ + 1, .nil => .nil
  | i + 1, .cons _ t => drop i t

/-- The list of arrows `(h 0, …, h (k-1))` indexed by `Fin k`.
See more: Gepner–Haugseng, Enriched ∞-categories via non-symmetric ∞-operads, Definition 2.2.1.
Catalogue: ht-def-category-of-operators-of-a-multicategory. -/
def ofFn : {k : ℕ} → {A : Fin k → α} → {B : Fin k → β} → (∀ j, R (A j) (B j)) →
    HomList R (List.ofFn A) (List.ofFn B) :=
  fun {k} => match k with
  | 0 => fun _ => .nil
  | _ + 1 => fun h => cast (by rw [List.ofFn_succ, List.ofFn_succ])
      (HomList.cons (h 0) (ofFn fun j => h j.succ))

end Multicategory.HomList

/-- The data of a multicategory on the objects `C`: multimorphism sets `M(X₁, …, Xₙ; Y)` (`n ≥ 0`),
identities `id_X : (X) → X` and composition `f ∘ (g₁, …, gₘ)`.
See more: Gepner–Haugseng, Enriched ∞-categories via non-symmetric ∞-operads, §2.1, unnumbered.
Catalogue: ht-def-multicategory. -/
structure MulticategoryStruct (C : Type u) where
  /-- The multimorphisms `(X₁, …, Xₙ) → Y`. -/
  Hom : List C → C → Sort w
  /-- The identity `id_X : (X) → X`. -/
  id (X : C) : Hom [X] X
  /-- `f ∘ (g₁, …, gₘ) : (Xs₁ ⋯ Xsₘ) → Z` for `f : (Y₁, …, Yₘ) → Z`, `gᵢ : Xsᵢ → Yᵢ`. -/
  comp {Ys : List C} {Z : C} {Xss : List (List C)} :
    Hom Ys Z → Multicategory.HomList Hom Xss Ys → Hom Xss.flatten Z

/-- A *multicategory* (non-symmetric coloured operad): a `MulticategoryStruct` whose composition is
unital and associative.
See more: Gepner–Haugseng, Enriched ∞-categories via non-symmetric ∞-operads, §2.1, unnumbered.
Catalogue: ht-def-multicategory. -/
structure Multicategory (C : Type u) extends MulticategoryStruct.{w} C where
  id_comp {Xs : List C} {Y : C} (g : Hom Xs Y) : HEq (comp (id Y) (.cons g .nil)) g
  comp_id {Ys : List C} {Z : C} (f : Hom Ys Z) : HEq (comp f (Multicategory.HomList.ids id Ys)) f
  assoc {Ys : List C} {Z : C} {Xss : List (List C)} {Wsss : List (List (List C))}
    (f : Hom Ys Z) (gs : Multicategory.HomList Hom Xss Ys)
    (hss : Multicategory.HomList (Multicategory.HomList Hom) Wsss Xss) :
    HEq (comp (comp f gs) hss.flatten) (comp f (Multicategory.HomList.zipComp comp gs hss))

/-- A *multifunctor* `F : M → N`: objects to objects, multimorphisms `(X₁, …, Xₙ) → Y` to
`(F X₁, …, F Xₙ) → F Y`, compatibly with identities and composition.
See more: Gepner–Haugseng, Enriched ∞-categories via non-symmetric ∞-operads, §2.1, unnumbered.
Catalogue: ht-def-multifunctor. -/
structure Multifunctor {C : Type u} {D : Type u'} (M : Multicategory.{w} C)
    (N : Multicategory.{w'} D) where
  /-- The map on objects. -/
  obj : C → D
  /-- The map on multimorphisms. -/
  map {Xs : List C} {Y : C} : M.Hom Xs Y → N.Hom (Xs.map obj) (obj Y)
  map_id (X : C) : map (M.id X) = N.id (obj X)
  map_comp {Ys : List C} {Z : C} {Xss : List (List C)} (f : M.Hom Ys Z)
    (gs : Multicategory.HomList M.Hom Xss Ys) :
    HEq (map (M.comp f gs)) (N.comp (map f) (gs.map (List.map obj) obj map))

namespace Multicategory

/-- `IsPairChain a ((x₀, x₁), (x₁, x₂), …, (xₙ₋₁, xₙ)) b`: consecutive pairs match, `x₀ = a`,
`xₙ = b` (for `n = 0`: `a = b`).
See more: Gepner–Haugseng, Enriched ∞-categories via non-symmetric ∞-operads, §2.1, unnumbered.
Catalogue: ht-con-the-multicategory-o-s-associated-to-a-set-s. -/
def IsPairChain {S : Type u} : S → List (S × S) → S → Prop :=
  fun x0 x1 x2 => match x0, x1, x2 with
  | a, [], b => a = b
  | a, p :: L, b => p.1 = a ∧ IsPairChain p.2 L b

/-- `O_S`: objects `S × S`; `O_S((x₀, y₁), …, (xₙ₋₁, yₙ); (y₀, xₙ))` is a point iff `yᵢ = xᵢ` for
`i = 0, …, n`, and empty otherwise (`O_S(; (x, x))` is a point).
See more: Gepner–Haugseng, Enriched ∞-categories via non-symmetric ∞-operads, §2.1, unnumbered.
Catalogue: ht-con-the-multicategory-o-s-associated-to-a-set-s. -/
def pairChains (S : Type u) : Multicategory.{0} (S × S) where
  Hom Xs Y := IsPairChain Y.1 Xs Y.2
  id _ := ⟨rfl, rfl⟩
  comp {Ys Z Xss} f gs := by
    have app : ∀ (L₁ L₂ : List (S × S)) (a c b : S), IsPairChain a L₁ c → IsPairChain c L₂ b →
        IsPairChain a (L₁ ++ L₂) b := by
      intro L₁ L₂ a c b h₁ h₂
      induction L₁ generalizing a with
      | nil => obtain rfl : a = c := h₁; exact h₂
      | cons p L ih => obtain ⟨h, h'⟩ := h₁; exact ⟨h, ih p.2 h'⟩
    induction gs generalizing Z with
    | nil => exact f
    | @cons Xs Y Xss' Ys' g _ ih =>
      obtain ⟨hf, hf'⟩ := f
      exact app Xs _ Z.1 Y.2 Z.2 (hf ▸ g) (ih (Z := (Y.2, Z.2)) hf')
  id_comp _ := proof_irrel_heq _ _
  comp_id _ := proof_irrel_heq _ _
  assoc _ _ _ := proof_irrel_heq _ _

end Multicategory

namespace MonoidalCategory

variable (V : Type u) [Category.{v} V] [MonoidalCategory V]

/-- `X₁ ⊗ (X₂ ⊗ (⋯ ⊗ Xₙ))`, with `𝟙_ V` for `n = 0` and `X₁` for `n = 1`.
See more: Gepner–Haugseng, Enriched ∞-categories via non-symmetric ∞-operads, §2.1, unnumbered.
Catalogue: ht-con-a-monoidal-category-viewed-as-a-multicategory. -/
def tensorObjList : List V → V :=
  fun x0 => match x0 with
  | [] => 𝟙_ V
  | [X] => X
  | X :: Y :: L => X ⊗ tensorObjList (Y :: L)

/-- The canonical isomorphism `⊗(L₁ ++ L₂) ≅ ⊗L₁ ⊗ ⊗L₂`.
See more: Gepner–Haugseng, Enriched ∞-categories via non-symmetric ∞-operads, §2.1, unnumbered.
Catalogue: ht-con-a-monoidal-category-viewed-as-a-multicategory. -/
def tensorListAppend : (L₁ L₂ : List V) →
    tensorObjList V (L₁ ++ L₂) ≅ tensorObjList V L₁ ⊗ tensorObjList V L₂ :=
  fun x0 x1 => match x0, x1 with
  | [], _ => (λ_ _).symm
  | [X], [] => (ρ_ X).symm
  | [_], _ :: _ => Iso.refl _
  | X :: Y :: L₁, L₂ => whiskerLeftIso X (tensorListAppend (Y :: L₁) L₂) ≪≫ (α_ _ _ _).symm

/-- The canonical isomorphism `⊗(X :: L) ≅ X ⊗ ⊗L` (`ρ⁻¹` for `L = []`, the identity otherwise).
See more: Gepner–Haugseng, Enriched ∞-categories via non-symmetric ∞-operads, §2.1, unnumbered.
Catalogue: ht-con-a-monoidal-category-viewed-as-a-multicategory. -/
def tensorListCons (X : V) (L : List V) : tensorObjList V (X :: L) ≅ X ⊗ tensorObjList V L :=
  tensorListAppend V [X] L

/-- The canonical isomorphism `⊗(Ls₁ ⋯ Lsₘ) ≅ (⊗Ls₁) ⊗ (⋯ ⊗ (⊗Lsₘ))`.
See more: Gepner–Haugseng, Enriched ∞-categories via non-symmetric ∞-operads, §2.1, unnumbered.
Catalogue: ht-con-a-monoidal-category-viewed-as-a-multicategory. -/
def tensorListFlatten : (Ls : List (List V)) →
    tensorObjList V Ls.flatten ≅ tensorObjList V (Ls.map (tensorObjList V)) :=
  fun x0 => match x0 with
  | [] => Iso.refl _
  | [L] => tensorListAppend V L [] ≪≫ ρ_ _
  | L :: L' :: Ls => tensorListAppend V L _ ≪≫ whiskerLeftIso _ (tensorListFlatten (L' :: Ls))

/-- `g₁ ⊗ (⋯ ⊗ gₘ)` for a list of multimorphisms `gᵢ : ⊗Xsᵢ ⟶ Yᵢ`.
See more: Gepner–Haugseng, Enriched ∞-categories via non-symmetric ∞-operads, §2.1, unnumbered.
Catalogue: ht-con-a-monoidal-category-viewed-as-a-multicategory. -/
def tensorHomList : {Xss : List (List V)} → {Ys : List V} →
    Multicategory.HomList (fun Xs Y => tensorObjList V Xs ⟶ Y) Xss Ys →
      (tensorObjList V (Xss.map (tensorObjList V)) ⟶ tensorObjList V Ys) :=
  fun x0 => match x0 with
  | .nil => 𝟙 _
  | .cons g .nil => g
  | .cons g (.cons g' gs) => g ⊗ₘ tensorHomList (.cons g' gs)

/-- A monoidal category `V` viewed as a multicategory: `V(X₁, …, Xₙ; Y) = V(X₁ ⊗ ⋯ ⊗ Xₙ, Y)`,
`f ∘ (gᵢ) = f ∘ (g₁ ⊗ ⋯ ⊗ gₘ) ∘ can`.
See more: Gepner–Haugseng, Enriched ∞-categories via non-symmetric ∞-operads, §2.1, unnumbered.
Catalogue: ht-con-a-monoidal-category-viewed-as-a-multicategory. -/
def toMulticategoryStruct : MulticategoryStruct.{v + 1} V where
  Hom Xs Y := tensorObjList V Xs ⟶ Y
  id X := 𝟙 X
  comp f gs := (tensorListFlatten V _).hom ≫ tensorHomList V gs ≫ f

section Laws

local notation "T" => tensorObjList V
local notation "A" => tensorListAppend V
local notation "Cn" => tensorListCons V
local notation "F" => tensorListFlatten V
local notation "H" => tensorHomList V

/-- A monoidal category `V` viewed as a multicategory: the data `toMulticategoryStruct V`, whose
unit and associativity laws hold by coherence (inductions on the lists, through the canonical
isomorphisms `tensorListAppend`, `tensorListCons` and `tensorListFlatten`).
See more: Gepner–Haugseng, Enriched ∞-categories via non-symmetric ∞-operads, §2.1, unnumbered.
Catalogue: ht-con-a-monoidal-category-viewed-as-a-multicategory. -/
def toMulticategory : Multicategory.{v + 1} V :=
  have A_nil : ∀ (Xs : List V), (A Xs []).hom ≫ (ρ_ _).hom = eqToHom (congrArg T Xs.append_nil) :=
      by
    intro Xs
    induction Xs with
    | nil => exact (congrArg (· ≫ _) unitors_inv_equal).trans (Iso.inv_hom_id _)
    | cons X L ih =>
      cases L with
      | nil => exact Iso.inv_hom_id _
      | cons Y L =>
        show (X ◁ (A (Y :: L) []).hom ≫ (α_ X _ (𝟙_ V)).inv) ≫ (ρ_ (X ⊗ T (Y :: L))).hom = _
        erw [Category.assoc, rightUnitor_tensor_hom, Iso.inv_hom_id_assoc, ← whiskerLeft_comp, ih,
          whiskerLeft_eqToHom]
        rfl
  have A_cons : ∀ (X : V) (L₁ L₂ : List V), (A (X :: L₁) L₂).hom = (Cn X (L₁ ++ L₂)).hom ≫ X ◁ (A
      L₁ L₂).hom ≫ (α_ X _ _).inv ≫
      (Cn X L₁).inv ▷ T L₂ := by
    intro X L₁ L₂
    cases L₁ with
    | nil =>
      show _ = _ ≫ X ◁ (λ_ _).inv ≫ (α_ X (𝟙_ V) _).inv ≫ (ρ_ X).hom ▷ _
      have h : X ◁ (λ_ (T L₂)).inv ≫ (α_ X (𝟙_ V) (T L₂)).inv ≫ (ρ_ X).hom ▷ T L₂ = 𝟙 _ := by
        monoidal
      rw [h]; exact (Category.comp_id _).symm
    | cons Y L =>
      show X ◁ (A (Y :: L) L₂).hom ≫ (α_ _ _ _).inv = 𝟙 _ ≫ _ ≫ _ ≫ 𝟙 (X ⊗ T (Y :: L)) ▷ _
      rw [id_whiskerRight, Category.comp_id, Category.id_comp]
  have A_singleton_eq : ∀ (X : V) {L L' : List V} (h : L = L'), eqToHom (congrArg (fun L => T (X
      :: L)) h) ≫ (Cn X L').hom =
      (Cn X L).hom ≫ X ◁ eqToHom (congrArg T h) := by
    intro X L L' h
    subst h
    rw [eqToHom_refl, eqToHom_refl, Category.id_comp, whiskerLeft_id]
    exact (Category.comp_id _).symm
  have A_assoc : ∀ (L₁ L₂ L₃ : List V), (A (L₁ ++ L₂) L₃).hom ≫ (A L₁ L₂).hom ▷ T L₃ ≫ (α_ _ _
      _).hom =
      eqToHom (congrArg T (List.append_assoc L₁ L₂ L₃)) ≫ (A L₁ (L₂ ++ L₃)).hom ≫
      T L₁ ◁ (A L₂ L₃).hom := by
    intro L₁ L₂ L₃
    induction L₁ with
    | nil =>
      show (A L₂ L₃).hom ≫ (λ_ _).inv ▷ T L₃ ≫ (α_ _ _ _).hom = 𝟙 _ ≫ (λ_ _).inv ≫ _
      rw [← leftUnitor_tensor_inv, leftUnitor_inv_naturality, Category.id_comp]
      rfl
    | cons X L₁ ih =>
      show (A (X :: (L₁ ++ L₂)) L₃).hom ≫ _ = _
      rw [A_cons X (L₁ ++ L₂), A_cons X L₁ L₂, A_cons X L₁ (L₂ ++ L₃)]
      have e : L₁ ++ L₂ ++ L₃ = L₁ ++ (L₂ ++ L₃) := List.append_assoc _ _ _
      have key := A_singleton_eq X e
      have ih' := congrArg (X ◁ ·) ih
      simp only [whiskerLeft_comp] at ih'
      dsimp only [List.cons_append] at key ih' ⊢
      simp only [comp_whiskerRight, Category.assoc, inv_hom_whiskerRight_assoc]
      erw [reassoc_of% key]
      refine congrArg (_ ≫ ·) ?_
      rw [← whisker_exchange, ← associator_inv_naturality_right_assoc, ← reassoc_of% ih']
      monoidal
  have F_cons : ∀ (L : List V) (Ls : List (List V)), (F (L :: Ls)).hom = (A L Ls.flatten).hom ≫ T
      L ◁ (F Ls).hom ≫ (Cn (T L) (Ls.map T)).inv := by
    intro L Ls
    cases Ls with
    | nil =>
      show (A L []).hom ≫ (ρ_ _).hom = (A L []).hom ≫ T L ◁ 𝟙 (𝟙_ V) ≫ (ρ_ (T L)).hom
      erw [whiskerLeft_id, Category.id_comp]
    | cons L' Ls =>
      show (A L _).hom ≫ T L ◁ (F (L' :: Ls)).hom = (A L _).hom ≫ T L ◁ (F (L' :: Ls)).hom ≫ 𝟙 _
      rw [Category.comp_id]
  have H_cons : ∀ {Xs : List V} {Y : V} {Xss : List (List V)} {Ys : List V} (g : T Xs ⟶ Y) (gs :
      Multicategory.HomList (fun Xs Y => T Xs ⟶ Y) Xss Ys), H (.cons g gs) = (Cn (T Xs) (Xss.map
      T)).hom ≫ (g ⊗ₘ H gs) ≫ (Cn Y Ys).inv := by
    intro Xs Y Xss Ys g gs
    cases gs with
    | nil =>
      show g = (ρ_ (T Xs)).inv ≫ (g ⊗ₘ 𝟙 (𝟙_ V)) ≫ (ρ_ Y).hom
      rw [tensorHom_id, ← rightUnitor_inv_naturality_assoc, Iso.inv_hom_id, Category.comp_id]
    | cons g' gs =>
      show g ⊗ₘ H (.cons g' gs) = 𝟙 _ ≫ (g ⊗ₘ H (.cons g' gs)) ≫ 𝟙 _
      rw [Category.id_comp, Category.comp_id]
  have heq_eqToHom_comp : ∀ {X X' Y : V} (e : X' = X) (g : X ⟶ Y), HEq (eqToHom e ≫ g) g := by
    intro X X' Y e g
    subst e; rw [eqToHom_refl, Category.id_comp]
  have law_id_comp : ∀ {Xs : List V} {Y : V} (g : T Xs ⟶ Y), HEq ((toMulticategoryStruct V).comp
      ((toMulticategoryStruct V).id Y) (.cons g .nil)) g := by
    intro Xs Y g
    have h : (toMulticategoryStruct V).comp ((toMulticategoryStruct V).id Y) (.cons g .nil) =
        eqToHom (congrArg T Xs.append_nil) ≫ g := by
      show ((A Xs []).hom ≫ (ρ_ _).hom) ≫ g ≫ 𝟙 Y = _
      rw [A_nil, Category.comp_id]
    rw [h]; exact heq_eqToHom_comp _ g
  have Cn_cancel : ∀ (X : V) {L L' : List V} (h : L = L'), (Cn X L).hom ≫ X ◁ eqToHom (congrArg T
      h) ≫ (Cn X L').inv =
      eqToHom (congrArg (fun L => T (X :: L)) h) := by
    intro X L L' h
    subst h; rw [eqToHom_refl, whiskerLeft_id, Category.id_comp, Iso.hom_inv_id]; rfl
  have flatten_map_singleton : ∀ (Ys : List V), (Ys.map fun Y => [Y]).flatten = Ys := by
    intro Ys
    induction Ys with
    | nil => rfl
    | cons Y L ih => exact congrArg (Y :: ·) ih
  have FH_ids : ∀ (Ys : List V), (F (Ys.map fun Y => [Y])).hom ≫ H (Multicategory.HomList.ids (fun
      X => 𝟙 X) Ys) =
      eqToHom (congrArg T (flatten_map_singleton Ys)) := by
    intro Ys
    induction Ys with
    | nil => exact Category.id_comp _
    | cons Y L ih =>
      show (F ([Y] :: L.map fun Y => [Y])).hom ≫ H (.cons (𝟙 Y) (Multicategory.HomList.ids _ L)) = _
      erw [F_cons, H_cons]
      show ((Cn Y (L.map fun Y => [Y]).flatten).hom ≫ Y ◁ (F (L.map fun Y => [Y])).hom ≫
        (Cn Y ((L.map fun Y => [Y]).map T)).inv) ≫ (Cn Y ((L.map fun Y => [Y]).map T)).hom ≫
        (𝟙 Y ⊗ₘ H (Multicategory.HomList.ids (fun X => 𝟙 X) L)) ≫ (Cn Y L).inv = _
      rw [Category.assoc, Category.assoc, Iso.inv_hom_id_assoc, id_tensorHom, ←
          whiskerLeft_comp_assoc, ih, Cn_cancel Y (flatten_map_singleton L)]
  have law_comp_id : ∀ {Ys : List V} {Z : V} (f : T Ys ⟶ Z), HEq ((toMulticategoryStruct V).comp f
      (Multicategory.HomList.ids (toMulticategoryStruct V).id Ys)) f := by
    intro Ys Z f
    have h : (toMulticategoryStruct V).comp f
        (Multicategory.HomList.ids (toMulticategoryStruct V).id Ys) =
        eqToHom (congrArg T (flatten_map_singleton Ys)) ≫ f := by
      show (F (Ys.map fun Y => [Y])).hom ≫ H (Multicategory.HomList.ids (fun X => 𝟙 X) Ys) ≫ f = _
      rw [← Category.assoc, FH_ids]
    rw [h]; exact heq_eqToHom_comp _ f
  have A_cons_inv : ∀ (X : V) (L₁ L₂ : List V), (A (X :: L₁) L₂).inv = (Cn X L₁).hom ▷ T L₂ ≫ (α_
      X _ _).hom ≫ X ◁ (A L₁ L₂).inv ≫
      (Cn X (L₁ ++ L₂)).inv := by
    intro X L₁ L₂
    apply Iso.inv_ext
    rw [A_cons]
    simp only [Category.assoc, inv_hom_whiskerRight_assoc, Iso.inv_hom_id_assoc,
      whiskerLeft_hom_inv_assoc, Iso.hom_inv_id]
  have tensor_comp3 : ∀ {P P' Q Q' R R' : V} (f : P ⟶ P') (k : P' ⟶ Q) (d : Q ⟶ Q') (h : R ⟶ R'),
      (f ≫ k ≫ d) ⊗ₘ h = f ▷ R ≫ (k ⊗ₘ h) ≫ d ▷ R' := by
    intro P P' Q Q' R R' f k d h
    simp only [MonoidalCategory.tensorHom_def, comp_whiskerRight, Category.assoc, whisker_exchange]
  have H_append : ∀ {Xss Xss' : List (List V)} {Ys Ys' : List V} (x : Multicategory.HomList (fun
      Xs Y => T Xs ⟶ Y) Xss Ys) (y : Multicategory.HomList (fun Xs Y => T Xs ⟶ Y) Xss' Ys'), H
      (x.append y) = eqToHom (congrArg T (List.map_append ..)) ≫
      (A (Xss.map T) (Xss'.map T)).hom ≫ (H x ⊗ₘ H y) ≫ (A Ys Ys').inv := by
    intro Xss Xss' Ys Ys' x y
    induction x with
    | nil =>
      show H y = 𝟙 _ ≫ (λ_ _).inv ≫ (𝟙 (𝟙_ V) ⊗ₘ H y) ≫ (λ_ _).hom
      rw [id_tensorHom, Category.id_comp, ← leftUnitor_inv_naturality_assoc, Iso.inv_hom_id,
        Category.comp_id]
    | @cons Xs Y Xss Ys g x ih =>
      show H (.cons g (x.append y)) = _
      rw [H_cons, ih, H_cons]
      erw [A_cons (T Xs) (Xss.map T) (Xss'.map T), A_cons_inv Y Ys Ys']
      have key := A_singleton_eq (T Xs) (List.map_append (f := T) (l₁ := Xss) (l₂ := Xss'))
      dsimp only [List.cons_append, List.map_cons] at key ⊢
      rw [tensor_comp3]
      simp only [Category.assoc, inv_hom_whiskerRight_assoc]
      erw [reassoc_of% key]
      refine congrArg (_ ≫ ·) ?_
      rw [MonoidalCategory.tensorHom_def g, whiskerLeft_comp, whiskerLeft_comp, whiskerLeft_comp]
      simp only [Category.assoc]
      rw [← whisker_exchange_assoc, ← whisker_exchange_assoc]
      refine congrArg (_ ≫ ·) (congrArg (_ ≫ ·) ?_)
      simp only [MonoidalCategory.tensorHom_def]
      monoidal
  have A_eq2 : ∀ (L : List V) {M M' : List V} (h : M = M'), (A L M).hom ≫ T L ◁ eqToHom (congrArg
      T h) =
      eqToHom (congrArg (fun M => T (L ++ M)) h) ≫ (A L M').hom := by
    intro L M M' h
    subst h; rw [eqToHom_refl, eqToHom_refl, whiskerLeft_id, Category.id_comp]
    exact Category.comp_id _
  have Cn_inv_eq : ∀ (X : V) {M M' : List V} (h : M = M'), X ◁ eqToHom (congrArg T h) ≫ (Cn X
      M').inv =
      (Cn X M).inv ≫ eqToHom (congrArg (fun M => T (X :: M)) h) := by
    intro X M M' h
    subst h; rw [eqToHom_refl, eqToHom_refl, whiskerLeft_id, Category.id_comp]
    exact (Category.comp_id _).symm
  have A_assoc' : ∀ (L₁ L₂ L₃ : List V), (A (L₁ ++ L₂) L₃).hom ≫ (A L₁ L₂).hom ▷ T L₃ =
      eqToHom (congrArg T (List.append_assoc L₁ L₂ L₃)) ≫ (A L₁ (L₂ ++ L₃)).hom ≫
      T L₁ ◁ (A L₂ L₃).hom ≫ (α_ _ _ _).inv := by
    intro L₁ L₂ L₃
    rw [← reassoc_of% A_assoc, Iso.hom_inv_id, Category.comp_id]
  have F_append : ∀ (Ls₁ Ls₂ : List (List V)), (F (Ls₁ ++ Ls₂)).hom = eqToHom (congrArg T
      List.flatten_append) ≫
      (A Ls₁.flatten Ls₂.flatten).hom ≫ ((F Ls₁).hom ⊗ₘ (F Ls₂).hom) ≫
      (A (Ls₁.map T) (Ls₂.map T)).inv ≫ eqToHom (congrArg T (List.map_append ..).symm) := by
    intro Ls₁ Ls₂
    induction Ls₁ with
    | nil =>
      show (F Ls₂).hom = 𝟙 _ ≫ (λ_ _).inv ≫ (𝟙 (𝟙_ V) ⊗ₘ (F Ls₂).hom) ≫ (λ_ _).hom ≫ 𝟙 _
      rw [Category.id_comp, id_tensorHom, ← leftUnitor_inv_naturality_assoc, Iso.inv_hom_id_assoc,
        Category.comp_id]
    | cons L Ls₁ ih =>
      show (F (L :: (Ls₁ ++ Ls₂))).hom = _
      rw [F_cons, ih, F_cons, tensor_comp3]
      erw [A_cons_inv (T L) (Ls₁.map T) (Ls₂.map T)]
      simp only [whiskerLeft_comp, Category.assoc, inv_hom_whiskerRight_assoc]
      rw [reassoc_of% A_eq2 L (List.flatten_append : (Ls₁ ++ Ls₂).flatten = _),
        Cn_inv_eq (T L) ((List.map_append : (Ls₁ ++ Ls₂).map T = _).symm)]
      erw [reassoc_of% A_assoc' L Ls₁.flatten Ls₂.flatten]
      simp only [eqToHom_trans_assoc, MonoidalCategory.tensorHom_def, Category.assoc]
      monoidal
  have tensor4 : ∀ {P P' P'' P''' Q Q' Q'' Q''' Q'''' R : V} (a : P ⟶ P') (b : Q ⟶ Q') (c : P' ⟶
      P'') (d : Q' ⟶ Q'') (e : Q'' ⟶ Q''') (f : P'' ⟶ P''') (h : Q''' ⟶ Q'''') (k : P''' ⊗ Q'''' ⟶
      R), (a ⊗ₘ b) ≫ (c ⊗ₘ d) ≫ (P'' ◁ e) ≫ (f ⊗ₘ h) ≫ k = ((a ≫ c ≫ f) ⊗ₘ (b ≫ d ≫ e ≫ h)) ≫ k :=
      by
    intro P P' P'' P''' Q Q' Q'' Q''' Q'''' R a b c d e f h k
    rw [← id_tensorHom, ← Category.assoc, ← Category.assoc, ← Category.assoc,
      MonoidalCategory.tensorHom_comp_tensorHom, MonoidalCategory.tensorHom_comp_tensorHom,
      MonoidalCategory.tensorHom_comp_tensorHom]
    simp only [Category.assoc, Category.id_comp]
  have assoc_aux : ∀ {Xss : List (List V)} {Ys : List V} {Wsss : List (List (List V))} (gs :
      Multicategory.HomList (fun Xs Y => T Xs ⟶ Y) Xss Ys) (hss : Multicategory.HomList
      (Multicategory.HomList (fun Xs Y => T Xs ⟶ Y)) Wsss Xss), (F Wsss.flatten).hom ≫ H
      hss.flatten ≫ (F Xss).hom ≫ H gs =
      eqToHom (congrArg T List.flatten_flatten) ≫ (F (Wsss.map List.flatten)).hom ≫
      H (Multicategory.HomList.zipComp (toMulticategoryStruct V).comp gs hss) := by
    intro Xss Ys Wsss gs hss
    induction gs generalizing Wsss with
    | nil =>
      cases hss
      show 𝟙 _ ≫ 𝟙 _ ≫ 𝟙 _ ≫ 𝟙 _ = 𝟙 _ ≫ 𝟙 _ ≫ 𝟙 (𝟙_ V)
      simp only [Category.id_comp]
    | @cons Xs Y Xss' Ys' g gs ih =>
      cases hss with
      | @cons Wss _ Wsss' _ hs hss' =>
        show (F (Wss ++ Wsss'.flatten)).hom ≫ H (hs.append hss'.flatten) ≫ (F (Xs :: Xss')).hom ≫
            H (.cons g gs) = eqToHom _ ≫ (F (Wss.flatten :: Wsss'.map List.flatten)).hom ≫
            H (.cons ((F Wss).hom ≫ H hs ≫ g)
              (Multicategory.HomList.zipComp (toMulticategoryStruct V).comp gs hss'))
        rw [F_append, H_append, F_cons, H_cons, F_cons]
        erw [H_cons ((F Wss).hom ≫ H hs ≫ g)]
        simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp,
          Iso.inv_hom_id_assoc]
        rw [tensor4, ih hss', MonoidalCategory.tensorHom_def' _ (eqToHom _ ≫ _)]
        erw [MonoidalCategory.tensorHom_def' ((F Wss).hom ≫ H hs ≫ g)]
        simp only [whiskerLeft_comp, Category.assoc]
        erw [reassoc_of% A_eq2 Wss.flatten (List.flatten_flatten (L := Wsss'))]
        simp only [eqToHom_trans_assoc]
  have law_assoc : ∀ {Ys : List V} {Z : V} {Xss : List (List V)} {Wsss : List (List (List V))} (f
      : (toMulticategoryStruct V).Hom Ys Z) (gs : Multicategory.HomList (toMulticategoryStruct
      V).Hom Xss Ys) (hss : Multicategory.HomList (Multicategory.HomList (toMulticategoryStruct
      V).Hom) Wsss Xss), HEq ((toMulticategoryStruct V).comp ((toMulticategoryStruct V).comp f gs)
      hss.flatten)
      ((toMulticategoryStruct V).comp f
      (Multicategory.HomList.zipComp (toMulticategoryStruct V).comp gs hss)) := by
    intro Ys Z Xss Wsss f gs hss
    have h : (toMulticategoryStruct V).comp ((toMulticategoryStruct V).comp f gs) hss.flatten =
        eqToHom (congrArg T List.flatten_flatten) ≫ (toMulticategoryStruct V).comp f
          (Multicategory.HomList.zipComp (toMulticategoryStruct V).comp gs hss) := by
      show (F Wsss.flatten).hom ≫ H hss.flatten ≫ (F Xss).hom ≫ H gs ≫ f = _
      erw [reassoc_of% assoc_aux gs hss]
      rfl
    rw [h]; exact heq_eqToHom_comp _ _
  { toMulticategoryStruct := toMulticategoryStruct V
    id_comp := fun g => by
      first
        | exact law_id_comp g
        | exact HEq.rfl
    comp_id := fun f => by
      first
        | exact law_comp_id f
        | exact HEq.rfl
    assoc := fun f gs hss => by
      first
        | exact law_assoc f gs hss
        | exact HEq.rfl }

end Laws

end MonoidalCategory

namespace Multicategory

variable {C : Type u}

/-- The blocks `(X_{φ(j-1)+1}, …, X_{φ(j)})`, `j = 1, …, m`, of `(X₁, …, Xₙ)` cut by
`φ : [m] → [n]`.
See more: Gepner–Haugseng, Enriched ∞-categories via non-symmetric ∞-operads, Definition 2.2.1.
Catalogue: ht-def-category-of-operators-of-a-multicategory. -/
def blocks (Xs : List C) {m : ℕ} (φ : ⦋m⦌ ⟶ ⦋Xs.length⦌) : List (List C) :=
  List.ofFn fun j : Fin m => (Xs.take (φ.toOrderHom j.succ)).drop (φ.toOrderHom j.castSucc)

/-- The blocks `(g_{ψ(j-1)+1}, …, g_{ψ(j)})`, `j = 1, …, m`, of a list of arrows cut by
`ψ : [m] → [n]`: the input of composition in `M^⊗`.
See more: Gepner–Haugseng, Enriched ∞-categories via non-symmetric ∞-operads, Definition 2.2.1.
Catalogue: ht-def-category-of-operators-of-a-multicategory. -/
def HomList.blocks {α : Type u} {β : Type v} {R : α → β → Sort w} {as : List α} {bs : List β}
    (x : HomList R as bs) {m : ℕ}
    (ψ : ⦋m⦌ ⟶ ⦋bs.length⦌) :
    HomList (HomList R)
      (List.ofFn fun j : Fin m => (as.take (ψ.toOrderHom j.succ)).drop (ψ.toOrderHom j.castSucc))
      (Multicategory.blocks bs ψ) :=
  ofFn fun j => (x.take _).drop _

/-- An object of the category of operators `M^⊗`: a list `(X₁, …, Xₙ)` of objects of `M`.
See more: Gepner–Haugseng, Enriched ∞-categories via non-symmetric ∞-operads, Definition 2.2.1.
Catalogue: ht-def-category-of-operators-of-a-multicategory. -/
structure Operators (M : MulticategoryStruct.{w} C) : Type u where
  /-- The list `(X₁, …, Xₙ)`. -/
  objs : List C

/-- A morphism `(X₁, …, Xₙ) → (Y₁, …, Yₘ)` of `M^⊗`: `φ : [m] → [n]` in `Δ` and multimorphisms
`(X_{φ(j-1)+1}, …, X_{φ(j)}) → Yⱼ`.
See more: Gepner–Haugseng, Enriched ∞-categories via non-symmetric ∞-operads, Definition 2.2.1.
Catalogue: ht-def-category-of-operators-of-a-multicategory. -/
instance (M : MulticategoryStruct.{w} C) : Quiver (Operators M) where
  Hom Xs Ys := PLift (PSigma fun φ : ⦋Ys.objs.length⦌ ⟶ ⦋Xs.objs.length⦌ =>
    HomList M.Hom (blocks Xs.objs φ) Ys.objs)

/-- Identities and composition of `M^⊗`: `id = (id_[n], (id_{X₁}, …, id_{Xₙ}))`, and
`(φ, (gⱼ)) ≫ (ψ, (hₖ)) = (ψ ≫ φ, (hₖ ∘ (g_{ψ(k-1)+1}, …, g_{ψ(k)})))` (block concatenation).
See more: Gepner–Haugseng, Enriched ∞-categories via non-symmetric ∞-operads, Definition 2.2.1.
Catalogue: ht-def-category-of-operators-of-a-multicategory. -/
instance instCategoryStructOperators (M : Multicategory.{w} C) :
    CategoryStruct (Operators M.toMulticategoryStruct) :=
  have slices : ∀ (L : List C) {m n : ℕ} (a : ⦋m⦌ ⟶ ⦋n⦌) (i j : ℕ) (hi : i ≤ j) (hj : j < m + 1),
      (((List.ofFn fun l : Fin m => (L.take (a.toOrderHom l.succ)).drop
        (a.toOrderHom l.castSucc)).take j).drop i).flatten =
      (L.take (a.toOrderHom ⟨j, hj⟩)).drop (a.toOrderHom ⟨i, by change _ < m + 1; omega⟩) := by
    intro L m n a i j hi hj
    induction j with
    | zero =>
      obtain rfl : i = 0 := by omega
      simp only [List.take_zero, List.drop_nil, List.flatten_nil, Fin.zero_eta, List.drop_take_self]
    | succ j ih =>
      rcases Nat.eq_or_lt_of_le hi with rfl | hi'
      · simp only [List.drop_take_self, List.flatten_nil]
      have hjm : j < m := by omega
      have hmono := a.toOrderHom.monotone
      have h1 : a.toOrderHom ⟨i, by change _ < m + 1; omega⟩ ≤
          a.toOrderHom ⟨j, by change _ < m + 1; omega⟩ :=
        hmono (Fin.mk_le_mk.2 (by omega))
      have h2 : a.toOrderHom ⟨j, by change _ < m + 1; omega⟩ ≤ a.toOrderHom ⟨j + 1, hj⟩ :=
        hmono (Fin.mk_le_mk.2 (by omega))
      rw [List.take_add_one, List.drop_append_of_le_length
          (by simp only [List.length_take, List.length_ofFn, le_inf_iff]; omega),
        List.flatten_append, ih (by omega) (by omega)]
      rw [List.getElem?_eq_getElem (by simp only [List.length_ofFn]; omega), List.getElem_ofFn]
      simp only [Option.toList, List.flatten_cons, List.flatten_nil, List.append_nil,
        Fin.castSucc_mk, Fin.succ_mk]
      have h1' : (a.toOrderHom ⟨i, by change _ < m + 1; omega⟩ : ℕ) ≤
          a.toOrderHom ⟨j, by change _ < m + 1; omega⟩ := h1
      have h2' : (a.toOrderHom ⟨j, by change _ < m + 1; omega⟩ : ℕ) ≤
          a.toOrderHom ⟨j + 1, hj⟩ := h2
      rw [List.drop_take, List.drop_take, List.drop_take,
        show (a.toOrderHom ⟨j + 1, hj⟩ : ℕ) - a.toOrderHom ⟨i, by change _ < m + 1; omega⟩ =
          (a.toOrderHom ⟨j, by change _ < m + 1; omega⟩ -
            a.toOrderHom ⟨i, by change _ < m + 1; omega⟩) +
          (a.toOrderHom ⟨j + 1, hj⟩ - a.toOrderHom ⟨j, by change _ < m + 1; omega⟩) by omega,
        List.take_add, List.drop_drop, Nat.add_sub_cancel' h1']
  { id X := ⟨⟨𝟙 _, cast (congrArg (HomList M.Hom · X.objs) (Eq.symm (by
      unfold blocks
      refine List.ext_getElem (by
        simp only [SimplexCategory.id_toOrderHom, OrderHom.id_coe, id_eq, Fin.val_castSucc,
          Fin.val_succ, List.length_ofFn, List.length_map]) (fun i h₁ h₂ => ?_)
      simp only [List.getElem_ofFn, List.getElem_map, SimplexCategory.id_toOrderHom]
      simp only [List.length_ofFn] at h₁
      simp only [Fin.castSucc_mk, OrderHom.id_coe, id_eq, Fin.succ_mk, List.drop_take,
        add_tsub_cancel_left, List.take_one, List.head?_drop, h₁, getElem?_pos,
        Option.toList_some]))) (HomList.ids M.id X.objs)⟩⟩
    comp {X Y Z} f g := ⟨⟨g.down.1 ≫ f.down.1, cast (congrArg (HomList M.Hom · Z.objs) (by
      unfold blocks
      rw [List.map_ofFn]
      refine congrArg List.ofFn (funext fun l => ?_)
      exact slices X.objs f.down.1 _ _ (g.down.1.toOrderHom.monotone (Fin.castSucc_le_succ l))
        (g.down.1.toOrderHom l.succ).2))
      (HomList.zipComp M.comp g.down.2 (f.down.2.blocks g.down.1))⟩⟩ }

/-- The category of operators `M^⊗` of a multicategory `M`: the unit and associativity laws
follow from those of `M` (proved inside the definition, through the lists of the arrows).
See more: Gepner–Haugseng, Enriched ∞-categories via non-symmetric ∞-operads, Definition 2.2.1.
Catalogue: ht-def-category-of-operators-of-a-multicategory. -/
instance instCategoryOperators (M : Multicategory.{w} C) :
    Category (Operators M.toMulticategoryStruct) :=
  have laws : (∀ {X Y : Operators M.toMulticategoryStruct} (f : X ⟶ Y), 𝟙 X ≫ f = f) ∧
      (∀ {X Y : Operators M.toMulticategoryStruct} (f : X ⟶ Y), f ≫ 𝟙 Y = f) ∧
      (∀ {W X Y Z : Operators M.toMulticategoryStruct} (f : W ⟶ X) (g : X ⟶ Y) (h : Y ⟶ Z),
        (f ≫ g) ≫ h = f ≫ g ≫ h) := by
    classical
    let SH := Σ (Xs : List C) (Y : C), PLift (M.Hom Xs Y)
    let SL := Σ (Xss : List (List C)) (Ys : List C), PLift (HomList M.Hom Xss Ys)
    let toL : ∀ {as : List (List C)} {bs : List C}, HomList M.Hom as bs → List SH :=
      fun x => HomList.rec (motive := fun _ _ _ => List SH) [] (fun r _ ih => ⟨_, _, ⟨r⟩⟩ :: ih) x
    let toLL : ∀ {as : List (List (List C))} {bs : List (List C)},
        HomList (HomList M.Hom) as bs → List SL :=
      fun x => HomList.rec (motive := fun _ _ _ => List SL) [] (fun r _ ih => ⟨_, _, ⟨r⟩⟩ :: ih) x
    let compS : SH → SL → SH := fun s t =>
      if h : t.2.1 = s.1 then
        ⟨t.1.flatten, s.2.1, ⟨M.comp s.2.2.down (cast (congrArg (HomList M.Hom t.1) h) t.2.2.down)⟩⟩
      else s
    have slicesC : ∀ (L : List C) {m n : ℕ} (a : ⦋m⦌ ⟶ ⦋n⦌) (i j : ℕ) (hi : i ≤ j)
        (hj : j < m + 1), (((List.ofFn fun l : Fin m => (L.take (a.toOrderHom l.succ)).drop
          (a.toOrderHom l.castSucc)).take j).drop i).flatten =
        (L.take (a.toOrderHom ⟨j, hj⟩)).drop (a.toOrderHom ⟨i, by change _ < m + 1; omega⟩) := by
        intro L m n a i j hi hj
        induction j with
        | zero =>
          obtain rfl : i = 0 := by omega
          simp only [List.take_zero, List.drop_nil, List.flatten_nil, Fin.zero_eta,
            List.drop_take_self]
        | succ j ih =>
          rcases Nat.eq_or_lt_of_le hi with rfl | hi'
          · simp only [List.drop_take_self, List.flatten_nil]
          have hjm : j < m := by omega
          have hmono := a.toOrderHom.monotone
          have h1 : a.toOrderHom ⟨i, by change _ < m + 1; omega⟩ ≤
              a.toOrderHom ⟨j, by change _ < m + 1; omega⟩ :=
            hmono (Fin.mk_le_mk.2 (by omega))
          have h2 : a.toOrderHom ⟨j, by change _ < m + 1; omega⟩ ≤ a.toOrderHom ⟨j + 1, hj⟩ :=
            hmono (Fin.mk_le_mk.2 (by omega))
          rw [List.take_add_one, List.drop_append_of_le_length
              (by simp only [List.length_take, List.length_ofFn, le_inf_iff]; omega),
            List.flatten_append,
            ih (by omega) (by omega)]
          rw [List.getElem?_eq_getElem (by simp only [List.length_ofFn]; omega), List.getElem_ofFn]
          simp only [Option.toList, List.flatten_cons, List.flatten_nil, List.append_nil,
            Fin.castSucc_mk, Fin.succ_mk]
          have h1' : (a.toOrderHom ⟨i, by change _ < m + 1; omega⟩ : ℕ) ≤
              a.toOrderHom ⟨j, by change _ < m + 1; omega⟩ := h1
          have h2' : (a.toOrderHom ⟨j, by change _ < m + 1; omega⟩ : ℕ) ≤
              a.toOrderHom ⟨j + 1, hj⟩ := h2
          rw [List.drop_take, List.drop_take, List.drop_take,
            show (a.toOrderHom ⟨j + 1, hj⟩ : ℕ) - a.toOrderHom ⟨i, by change _ < m + 1; omega⟩ =
              (a.toOrderHom ⟨j, by change _ < m + 1; omega⟩ -
                a.toOrderHom ⟨i, by change _ < m + 1; omega⟩) +
              (a.toOrderHom ⟨j + 1, hj⟩ - a.toOrderHom ⟨j, by change _ < m + 1; omega⟩) by omega,
            List.take_add, List.drop_drop, Nat.add_sub_cancel' h1']
    have slicesS : ∀ (L : List SH) {m n : ℕ} (a : ⦋m⦌ ⟶ ⦋n⦌) (i j : ℕ) (hi : i ≤ j)
        (hj : j < m + 1), (((List.ofFn fun l : Fin m => (L.take (a.toOrderHom l.succ)).drop
          (a.toOrderHom l.castSucc)).take j).drop i).flatten =
        (L.take (a.toOrderHom ⟨j, hj⟩)).drop (a.toOrderHom ⟨i, by change _ < m + 1; omega⟩) := by
        intro L m n a i j hi hj
        induction j with
        | zero =>
          obtain rfl : i = 0 := by omega
          simp only [List.take_zero, List.drop_nil, List.flatten_nil, Fin.zero_eta,
            List.drop_take_self]
        | succ j ih =>
          rcases Nat.eq_or_lt_of_le hi with rfl | hi'
          · simp only [List.drop_take_self, List.flatten_nil]
          have hjm : j < m := by omega
          have hmono := a.toOrderHom.monotone
          have h1 : a.toOrderHom ⟨i, by change _ < m + 1; omega⟩ ≤
              a.toOrderHom ⟨j, by change _ < m + 1; omega⟩ :=
            hmono (Fin.mk_le_mk.2 (by omega))
          have h2 : a.toOrderHom ⟨j, by change _ < m + 1; omega⟩ ≤ a.toOrderHom ⟨j + 1, hj⟩ :=
            hmono (Fin.mk_le_mk.2 (by omega))
          rw [List.take_add_one, List.drop_append_of_le_length
              (by simp only [List.length_take, List.length_ofFn, le_inf_iff]; omega),
            List.flatten_append,
            ih (by omega) (by omega)]
          rw [List.getElem?_eq_getElem (by simp only [List.length_ofFn]; omega), List.getElem_ofFn]
          simp only [Option.toList, List.flatten_cons, List.flatten_nil, List.append_nil,
            Fin.castSucc_mk, Fin.succ_mk]
          have h1' : (a.toOrderHom ⟨i, by change _ < m + 1; omega⟩ : ℕ) ≤
              a.toOrderHom ⟨j, by change _ < m + 1; omega⟩ := h1
          have h2' : (a.toOrderHom ⟨j, by change _ < m + 1; omega⟩ : ℕ) ≤
              a.toOrderHom ⟨j + 1, hj⟩ := h2
          rw [List.drop_take, List.drop_take, List.drop_take,
            show (a.toOrderHom ⟨j + 1, hj⟩ : ℕ) - a.toOrderHom ⟨i, by change _ < m + 1; omega⟩ =
              (a.toOrderHom ⟨j, by change _ < m + 1; omega⟩ -
                a.toOrderHom ⟨i, by change _ < m + 1; omega⟩) +
              (a.toOrderHom ⟨j + 1, hj⟩ - a.toOrderHom ⟨j, by change _ < m + 1; omega⟩) by omega,
            List.take_add, List.drop_drop, Nat.add_sub_cancel' h1']
    have L_fst : ∀ {as bs} (x : HomList M.Hom as bs), (toL x).map Sigma.fst = as := by
      intro as bs x
      induction x with
      | nil => rfl
      | cons r t ih => exact congrArg (_ :: ·) ih
    have L_snd : ∀ {as bs} (x : HomList M.Hom as bs), (toL x).map (fun s => s.2.1) = bs := by
      intro as bs x
      induction x with
      | nil => rfl
      | cons r t ih => exact congrArg (_ :: ·) ih
    have L_inj : ∀ {as bs as' bs'} (x : HomList M.Hom as bs) (y : HomList M.Hom as' bs'),
        toL x = toL y → as = as' ∧ bs = bs' ∧ HEq x y := by
      intro as bs as' bs' x y h
      have ha : as = as' := (L_fst x).symm.trans (h ▸ L_fst y)
      have hb : bs = bs' := (L_snd x).symm.trans (h ▸ L_snd y)
      subst ha hb
      refine ⟨rfl, rfl, heq_of_eq ?_⟩
      induction x with
      | nil => cases y; rfl
      | cons r t ih =>
        cases y with
        | cons r' t' =>
          obtain ⟨h1, h2⟩ := List.cons.inj h
          cases h1
          rw [ih t' h2]
    have L_take : ∀ (i : ℕ) {as bs} (x : HomList M.Hom as bs), toL (x.take i) = (toL x).take i := by
      intro i as bs x
      induction x generalizing i with
      | nil => cases i <;> rfl
      | cons r t ih =>
        cases i with
        | zero => rfl
        | succ i => exact congrArg (_ :: ·) (ih i)
    have L_drop : ∀ (i : ℕ) {as bs} (x : HomList M.Hom as bs), toL (x.drop i) = (toL x).drop i := by
      intro i as bs x
      induction x generalizing i with
      | nil => cases i <;> rfl
      | cons r t ih =>
        cases i with
        | zero => rfl
        | succ i => exact ih i
    have LL_take : ∀ (i : ℕ) {as bs} (x : HomList (HomList M.Hom) as bs),
        toLL (x.take i) = (toLL x).take i := by
      intro i as bs x
      induction x generalizing i with
      | nil => cases i <;> rfl
      | cons r t ih =>
        cases i with
        | zero => rfl
        | succ i => exact congrArg (_ :: ·) (ih i)
    have LL_drop : ∀ (i : ℕ) {as bs} (x : HomList (HomList M.Hom) as bs),
        toLL (x.drop i) = (toLL x).drop i := by
      intro i as bs x
      induction x generalizing i with
      | nil => cases i <;> rfl
      | cons r t ih =>
        cases i with
        | zero => rfl
        | succ i => exact ih i
    have L_castA : ∀ {as as' bs} (h : as = as') (x : HomList M.Hom as bs),
        toL (cast (congrArg (HomList M.Hom · bs) h) x) = toL x := by
      intro as as' bs h x; subst h; rfl
    have L_castB : ∀ {as bs bs'} (h : bs = bs') (x : HomList M.Hom as bs),
        toL (cast (congrArg (HomList M.Hom as) h) x) = toL x := by
      intro as bs bs' h x; subst h; rfl
    have LL_cast : ∀ {as as' bs bs'} (e : HomList (HomList M.Hom) as bs =
        HomList (HomList M.Hom) as' bs') (x : HomList (HomList M.Hom) as bs),
        as = as' → bs = bs' → toLL (cast e x) = toLL x := by
      intro as as' bs bs' e x ha hb; subst ha hb; rfl
    have L_ids : ∀ Ys : List C,
        toL (HomList.ids M.id Ys) = Ys.map fun Y => (⟨[Y], Y, ⟨M.id Y⟩⟩ : SH) := by
      intro Ys
      induction Ys with
      | nil => rfl
      | cons Y Ys ih => exact congrArg (_ :: ·) ih
    have LL_ofFn : ∀ {k : ℕ} {A : Fin k → List (List C)} {B : Fin k → List C}
        (h : ∀ j, HomList M.Hom (A j) (B j)),
        toLL (HomList.ofFn h) = List.ofFn fun j => (⟨A j, B j, ⟨h j⟩⟩ : SL) := by
      intro k
      induction k with
      | zero => intro A B h; rfl
      | succ k ih =>
        intro A B h
        refine (LL_cast _ (HomList.cons (h 0) (HomList.ofFn fun j => h j.succ))
          List.ofFn_succ.symm List.ofFn_succ.symm).trans ?_
        rw [List.ofFn_succ]
        exact congrArg (_ :: ·) (ih _)
    have L_append : ∀ {as bs as' bs'} (x : HomList M.Hom as bs) (y : HomList M.Hom as' bs'),
        toL (x.append y) = toL x ++ toL y := by
      intro as bs as' bs' x y
      induction x with
      | nil => rfl
      | cons r t ih => exact congrArg (_ :: ·) ih
    have L_flatten : ∀ {as bs} (x : HomList (HomList M.Hom) as bs),
        toL x.flatten = ((toLL x).map fun t => toL t.2.2.down).flatten := by
      intro as bs x
      induction x with
      | nil => rfl
      | cons r t ih => exact (L_append _ _).trans (congrArg (_ ++ ·) ih)
    have L_zip : ∀ {Xss Ys Wsss} (gs : HomList M.Hom Xss Ys)
        (hss : HomList (HomList M.Hom) Wsss Xss),
        toL (HomList.zipComp M.comp gs hss) = List.zipWith compS (toL gs) (toLL hss) := by
      intro Xss Ys Wsss gs hss
      induction gs generalizing Wsss with
      | nil => cases hss; rfl
      | cons g gs ih =>
        cases hss with
        | cons h hss =>
          refine List.cons_eq_cons.2 ⟨?_, ih hss⟩
          simp only [↓reduceDIte, cast_eq, compS]
    have compS_eq : ∀ {Ys Ys' : List C} {Z : C} {Xss} (f : M.Hom Ys Z)
        (g : HomList M.Hom Xss Ys') (h : Ys' = Ys),
        compS ⟨Ys, Z, ⟨f⟩⟩ ⟨Xss, Ys', ⟨g⟩⟩ =
          ⟨Xss.flatten, Z, ⟨M.comp f (cast (congrArg (HomList M.Hom Xss) h) g)⟩⟩ := by
      intro Ys Ys' Z Xss f g h; subst h; simp only [↓reduceDIte, cast_eq, compS]
    have mkEq : ∀ {A A' : List C} {Z : C} (x : M.Hom A Z) (y : M.Hom A' Z), A = A' → HEq x y →
        (⟨A, Z, ⟨x⟩⟩ : SH) = ⟨A', Z, ⟨y⟩⟩ := by
      intro A A' Z x y hA hxy; subst hA; cases eq_of_heq hxy; rfl
    have compCongr : ∀ {Ys : List C} {Z : C} (f : M.Hom Ys Z) {Xss Xss'}
        (x : HomList M.Hom Xss Ys) (y : HomList M.Hom Xss' Ys), Xss = Xss' → HEq x y →
        HEq (M.comp f x) (M.comp f y) := by
      intro Ys Z f Xss Xss' x y h hxy; subst h; cases eq_of_heq hxy; rfl
    have homExt : ∀ {X Y : Operators M.toMulticategoryStruct} (f g : X ⟶ Y),
        f.down.1 = g.down.1 → toL f.down.2 = toL g.down.2 → f = g := by
      rintro X Y ⟨⟨φ, x⟩⟩ ⟨⟨φ', x'⟩⟩ (hφ : φ = φ') hx
      subst hφ
      obtain ⟨-, -, h⟩ := L_inj x x' hx
      cases eq_of_heq h; rfl
    have len : ∀ {X Y : Operators M.toMulticategoryStruct} (f : X ⟶ Y),
        (toL f.down.2).length = Y.objs.length := by
      intro X Y f
      simpa using congrArg List.length (L_snd f.down.2)
    have blocksId : ∀ Xs : List C, Xs.map (fun X => [X]) = blocks Xs (𝟙 ⦋Xs.length⦌) := by
      intro Xs
      unfold blocks
      refine (List.ext_getElem (by
        simp only [SimplexCategory.id_toOrderHom, OrderHom.id_coe, id_eq, Fin.val_castSucc,
          Fin.val_succ, List.length_ofFn, List.length_map]) (fun i h₁ h₂ => ?_)).symm
      simp only [List.getElem_ofFn, List.getElem_map, SimplexCategory.id_toOrderHom]
      simp only [List.length_ofFn] at h₁
      simp only [Fin.castSucc_mk, OrderHom.id_coe, id_eq, Fin.succ_mk, List.drop_take,
        add_tsub_cancel_left, List.take_one, List.head?_drop, h₁, getElem?_pos,
        Option.toList_some]
    have blocksComp : ∀ (Xs : List C) {m k : ℕ} (φ : ⦋m⦌ ⟶ ⦋Xs.length⦌) (ψ : ⦋k⦌ ⟶ ⦋m⦌),
        (List.ofFn fun l : Fin k => ((blocks Xs φ).take (ψ.toOrderHom l.succ)).drop
          (ψ.toOrderHom l.castSucc)).map List.flatten = blocks Xs (ψ ≫ φ) := by
      intro Xs m k φ ψ
      unfold blocks
      rw [List.map_ofFn]
      refine congrArg List.ofFn (funext fun l => ?_)
      exact slicesC Xs φ _ _ (ψ.toOrderHom.monotone (Fin.castSucc_le_succ l))
        (ψ.toOrderHom l.succ).2
    have LL_blocks : ∀ {as : List (List C)} {bs : List C} (x : HomList M.Hom as bs) {m : ℕ}
        (ψ : ⦋m⦌ ⟶ ⦋bs.length⦌), toLL (x.blocks ψ) = List.ofFn fun j : Fin m =>
          (⟨(as.take (ψ.toOrderHom j.succ)).drop (ψ.toOrderHom j.castSucc),
            (bs.take (ψ.toOrderHom j.succ)).drop (ψ.toOrderHom j.castSucc),
            ⟨(x.take _).drop _⟩⟩ : SL) :=
      by intro as bs x m ψ; exact LL_ofFn _
    have fms : ∀ L : List C, (L.map fun Y => [Y]).flatten = L := by
      intro L
      induction L with
      | nil => rfl
      | cons Y L ih =>
        simp only [List.map_cons, List.flatten_cons, ih, List.cons_append, List.nil_append]
    refine ⟨?_, ?_, ?_⟩
    · rintro X Y ⟨⟨ψ, hs⟩⟩
      have hl : (toL hs).length = Y.objs.length := len (PLift.up ⟨ψ, hs⟩ : X ⟶ Y)
      refine homExt _ _ (Category.comp_id ψ) ?_
      show toL (cast _ (HomList.zipComp M.comp hs
        (HomList.blocks (cast _ (HomList.ids M.id X.objs)) ψ))) = toL hs
      rw [L_castA, L_zip, LL_blocks]
      all_goals (try exact blocksComp _ _ _)
      have key : ∀ (s : SH) (A' : List (List C)) (B' : List C) (t : HomList M.Hom A' B'),
          s.1 = B' → toL t = B'.map (fun Y => (⟨[Y], Y, ⟨M.id Y⟩⟩ : SH)) →
          compS s ⟨A', B', ⟨t⟩⟩ = s := by
        rintro ⟨A, Z, ⟨h⟩⟩ A' B' t hA ht
        dsimp only at hA
        subst hA
        obtain ⟨hA', -, hh⟩ := L_inj t (HomList.ids M.id A) (ht.trans (L_ids A).symm)
        refine (compS_eq _ _ rfl).trans (mkEq _ _ (by rw [hA', fms]) ?_)
        simp only [cast_eq]
        exact (compCongr h _ _ hA' hh).trans (M.comp_id h)
      refine List.ext_getElem (by simp only [List.length_zipWith, hl, List.length_ofFn, min_self])
        (fun l h₁ h₂ => ?_)
      have e := List.getElem_of_eq (L_fst hs) (i := l) (by simpa using h₂)
      rw [List.getElem_map] at e
      simp only [blocks, List.getElem_ofFn] at e
      simp only [List.getElem_zipWith, List.getElem_ofFn]
      refine key _ _ _ _ e ?_
      rw [L_drop, L_take, L_castA, L_ids, List.map_drop, List.map_take]
      all_goals (try exact blocksId _)
    · rintro X Y ⟨⟨φ, gs⟩⟩
      have hl : (toL gs).length = Y.objs.length := len (PLift.up ⟨φ, gs⟩ : X ⟶ Y)
      refine homExt _ _ (Category.id_comp φ) ?_
      show toL (cast _ (HomList.zipComp M.comp (cast _ (HomList.ids M.id Y.objs))
        (HomList.blocks gs (𝟙 _)))) = toL gs
      rw [L_castA, L_zip, L_castA, L_ids, LL_blocks]
      all_goals (try exact blocksId _); all_goals (try exact blocksComp _ _ _)
      have key : ∀ (s : SH) (Y0 : C) (A' : List (List C)) (B' : List C)
          (t : HomList M.Hom A' B'), toL t = [s] → B' = [Y0] →
          compS ⟨[Y0], Y0, ⟨M.id Y0⟩⟩ ⟨A', B', ⟨t⟩⟩ = s := by
        rintro ⟨Xs, Y', ⟨g⟩⟩ Y0 A' B' t ht hB
        obtain ⟨hA', hB', hh⟩ := L_inj t (HomList.cons g HomList.nil) ht
        obtain rfl : Y' = Y0 := by simpa using hB'.symm.trans hB
        refine (compS_eq _ _ hB).trans (mkEq _ _
          (by rw [hA']; simp only [List.flatten_cons, List.flatten_nil, List.append_nil]) ?_)
        exact (compCongr _ _ (HomList.cons g HomList.nil) hA'
          ((cast_heq _ _).trans hh)).trans (M.id_comp g)
      refine List.ext_getElem (by
        simp only [SimplexCategory.id_toOrderHom, List.length_zipWith, List.length_map,
          List.length_ofFn, min_self, hl]) (fun l h₁ h₂ => ?_)
      have hlY : l < Y.objs.length := hl ▸ h₂
      simp only [List.getElem_zipWith, List.getElem_ofFn, List.getElem_map]
      refine key _ _ _ _ _ ?_ ?_
      · rw [L_drop, L_take]
        simp only [SimplexCategory.id_toOrderHom, Fin.castSucc_mk, OrderHom.id_coe, id_eq,
          Fin.succ_mk, List.drop_take, add_tsub_cancel_left, List.take_one, List.head?_drop, h₂,
          getElem?_pos, Option.toList_some]
      · simp only [SimplexCategory.id_toOrderHom, Fin.castSucc_mk, OrderHom.id_coe, id_eq,
          Fin.succ_mk, List.drop_take, add_tsub_cancel_left, List.take_one, List.head?_drop, hlY,
          getElem?_pos, Option.toList_some]
    · rintro X0 X Y Z ⟨⟨φ, gs⟩⟩ ⟨⟨ψ, hs⟩⟩ ⟨⟨χ, ks⟩⟩
      have hl : (toL ks).length = Z.objs.length := len (PLift.up ⟨χ, ks⟩ : Y ⟶ Z)
      refine homExt _ _ (Category.assoc χ ψ φ).symm ?_
      show toL (cast _ (HomList.zipComp M.comp ks (HomList.blocks
          (cast _ (HomList.zipComp M.comp hs (HomList.blocks gs ψ))) χ))) =
        toL (cast _ (HomList.zipComp M.comp (cast _ (HomList.zipComp M.comp ks
          (HomList.blocks hs χ))) (HomList.blocks gs (χ ≫ ψ))))
      rw [L_castA, L_castA, L_zip, L_zip, L_castA, L_zip, LL_blocks, LL_blocks, LL_blocks]
      all_goals (try exact blocksComp _ _ _)
      have key : ∀ (s : SH) {B : List C} {HA : List (List C)} {GsA : List (List (List C))}
          {PA GA : List (List C)} {GB : List C} (hsl : HomList M.Hom HA B)
          (Gsl : HomList (HomList M.Hom) GsA HA) (Pl : HomList M.Hom PA B)
          (gsl : HomList M.Hom GA GB), s.1 = B →
          toL Pl = toL (HomList.zipComp M.comp hsl Gsl) → toL gsl = toL Gsl.flatten →
          compS s ⟨PA, B, ⟨Pl⟩⟩ = compS (compS s ⟨HA, B, ⟨hsl⟩⟩) ⟨GA, GB, ⟨gsl⟩⟩ := by
        rintro ⟨A, Wl, ⟨k⟩⟩ B HA GsA PA GA GB hsl Gsl Pl gsl hA hP hg
        dsimp only at hA
        subst hA
        obtain ⟨hPA, -, hPh⟩ := L_inj _ _ hP
        obtain ⟨hGA, hGB, hgh⟩ := L_inj _ _ hg
        rw [compS_eq k Pl rfl, compS_eq k hsl rfl, compS_eq _ gsl hGB]
        refine mkEq _ _ (by rw [hPA, hGA, List.flatten_flatten]) ?_
        simp only [cast_eq]
        exact (compCongr k _ _ hPA hPh).trans ((M.assoc k hsl Gsl).symm.trans
          (compCongr _ _ _ hGA.symm (hgh.symm.trans (cast_heq _ _).symm)))
      refine List.ext_getElem (by
        simp only [List.length_zipWith, hl, List.length_ofFn, min_self,
          SimplexCategory.comp_toOrderHom]) (fun l h₁ h₂ => ?_)
      have hlZ : l < Z.objs.length := by simpa [hl] using h₁
      have e := List.getElem_of_eq (L_fst ks) (i := l) (by simpa [hl] using hlZ)
      rw [List.getElem_map] at e
      simp only [blocks, List.getElem_ofFn] at e
      simp only [List.getElem_zipWith, List.getElem_ofFn]
      refine key _ _ (HomList.drop (χ.toOrderHom (Fin.castSucc ⟨l, hlZ⟩))
        (HomList.take (χ.toOrderHom (Fin.succ ⟨l, hlZ⟩)) (HomList.blocks gs ψ))) _ _ e ?_ ?_
      · rw [L_drop, L_take, L_castA, L_zip, L_zip, L_drop, L_take, LL_drop, LL_take,
          List.take_zipWith, List.drop_zipWith]
        all_goals (try exact blocksComp _ _ _)
      · rw [L_drop, L_take, L_flatten, LL_drop, LL_take]
        simp only [LL_blocks, List.map_drop, List.map_take, List.map_ofFn,
          Function.comp_def, L_drop, L_take]
        exact (slicesS (toL gs) ψ _ _
          (χ.toOrderHom.monotone (Fin.castSucc_le_succ _)) (χ.toOrderHom _).2).symm
  { id_comp := laws.1, comp_id := laws.2.1, assoc := laws.2.2 }

/-- The projection `M^⊗ → Δᵒᵖ`, `(X₁, …, Xₙ) ↦ [n]`, `(φ, (gⱼ)) ↦ φᵒᵖ`, a functor.
See more: Gepner–Haugseng, Enriched ∞-categories via non-symmetric ∞-operads, Definition 2.2.1.
Catalogue: ht-def-category-of-operators-of-a-multicategory. -/
def Operators.proj (M : Multicategory.{w} C) :
    Operators M.toMulticategoryStruct ⥤ SimplexCategoryᵒᵖ where
  obj Xs := op ⦋Xs.objs.length⦌
  map f := (PLift.down f).1.op
  map_id _ := rfl
  map_comp _ _ := rfl

end Multicategory

/-- `π : E ⥤ Δᵒᵖ` is an object of `Cat^mult_{/Δᵒᵖ}`: (i) coCartesian lifts of inert maps; (ii)
every `(c₁, …, cₘ)` over `[1]` is the target of coCartesian lifts `Y → cᵢ` of the `ρᵢ` from some
`Y` over `[m]`; (iii) for such lifts and every `X` over the source `R` of `φ : R ⟶ [m]`,
`Hom^φ(X, Y) → ∏ᵢ Hom^{ρᵢ∘φ}(X, cᵢ)` is a bijection.
⸤π-coCartesian⸥ is read in the strong sense, Mathlib's `Functor.IsStronglyCocartesian`, in all
three clauses. Definition 2.2.4 (p. 9) writes ⸤π-coCartesian⸥ without qualification, and clause
(i) there asks for coCartesian lifts of inert maps; the strong reading is ours. The weak
(fibrewise) `Functor.IsCocartesian` allows a wide
subcategory of `Δᵒᵖ` whose inert lifts are all weakly, but not all strongly, coCartesian.
See more: Gepner–Haugseng, Enriched ∞-categories via non-symmetric ∞-operads, Definition 2.2.4.
Catalogue: ht-def-the-subcategory-cat-mult-op-characterizing-categories-of-ope. -/
def Functor.IsOperatorCategory {E : Type u} [Category.{v} E] (π : E ⥤ SimplexCategoryᵒᵖ) : Prop :=
  (∀ (X : E) (R : SimplexCategoryᵒᵖ) (f : π.obj X ⟶ R), SimplexCategory.IsInert f.unop →
      ∃ (Y : E) (g : X ⟶ Y), π.IsStronglyCocartesian f g) ∧
  (∀ (m : ℕ) (c : Fin m → E), (∀ i, π.obj (c i) = op ⦋1⦌) →
      ∃ (Y : E) (e : ∀ i, Y ⟶ c i), π.obj Y = op ⦋m⦌ ∧
        ∀ i, π.IsStronglyCocartesian (SimplexCategory.mkOfSucc i).op (e i)) ∧
  ∀ (m : ℕ) (Y : E) (c : Fin m → E) (e : ∀ i, Y ⟶ c i), π.obj Y = op ⦋m⦌ →
    (∀ i, π.IsStronglyCocartesian (SimplexCategory.mkOfSucc i).op (e i)) →
    ∀ (X : E) (R : SimplexCategoryᵒᵖ) (φ : R ⟶ op ⦋m⦌) (g : ∀ i, X ⟶ c i), π.obj X = R →
      (∀ i, π.IsHomLift (φ ≫ (SimplexCategory.mkOfSucc i).op) (g i)) →
      ∃! h : X ⟶ Y, π.IsHomLift φ h ∧ ∀ i, h ≫ e i = g i

/-- An object of `Cat^mult_{/Δᵒᵖ}`: a category `E` with `π : E ⥤ Δᵒᵖ` satisfying (i)–(iii).
See more: Gepner–Haugseng, Enriched ∞-categories via non-symmetric ∞-operads, Definition 2.2.4.
Catalogue: ht-def-the-subcategory-cat-mult-op-characterizing-categories-of-ope. -/
structure OperatorCategory where
  /-- The category `E`. -/
  carrier : Type u
  [str : Category.{u} carrier]
  /-- The projection `π : E ⥤ Δᵒᵖ`. -/
  proj : carrier ⥤ SimplexCategoryᵒᵖ
  isOperatorCategory : proj.IsOperatorCategory

attribute [instance] OperatorCategory.str

/-- `Cat^mult_{/Δᵒᵖ}`: functors over `Δᵒᵖ` (strict equality `F ⋙ π_D = π_C`) preserving
coCartesian morphisms over inert maps, ⸤coCartesian⸥ in the strong sense
(our reading) (`Functor.IsStronglyCocartesian`), as in the objects' clauses.
See more: Gepner–Haugseng, Enriched ∞-categories via non-symmetric ∞-operads, Definition 2.2.4.
Catalogue: ht-def-the-subcategory-cat-mult-op-characterizing-categories-of-ope. -/
instance : Category.{u} OperatorCategory.{u} where
  Hom C D := {F : C.carrier ⥤ D.carrier // F ⋙ D.proj = C.proj ∧
    ∀ {R S : SimplexCategoryᵒᵖ} (f : R ⟶ S), SimplexCategory.IsInert f.unop →
      ∀ {X Y : C.carrier} (g : X ⟶ Y), C.proj.IsStronglyCocartesian f g →
        D.proj.IsStronglyCocartesian f (F.map g)}
  id C := ⟨𝟭 _, Functor.id_comp _, fun {_ _} _ _ {_ _} _ h => h⟩
  comp F G := ⟨F.1 ⋙ G.1, by rw [Functor.assoc, G.2.1, F.2.1],
    fun {_ _} f hf {_ _} g h => G.2.2 f hf (F.1.map g) (F.2.2 f hf g h)⟩
  id_comp F := Subtype.ext (Functor.id_comp F.1)
  comp_id F := Subtype.ext (Functor.comp_id F.1)
  assoc F G H := Subtype.ext (Functor.assoc F.1 G.1 H.1)

end CategoryTheory
