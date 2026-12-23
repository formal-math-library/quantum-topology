import Canon.CategoryTheory.InfinityTwo.Multicategory
import Mathlib.CategoryTheory.Monoidal.Types.Basic

universe u v

open CategoryTheory MonoidalCategory Simplicial Opposite

namespace CategoryTheory.Multicategory.Sanity

/-- Boolean multimorphisms on one object. -/
abbrev BH : List Unit → Unit → Type := fun _ _ => Bool

/-- `b₁ && ⋯ && bₘ` along a list of Boolean multimorphisms. -/
def allB {Xss : List (List Unit)} {Ys : List Unit} (x : HomList BH Xss Ys) : Bool :=
  match x with
  | .nil => true
  | .cons b t => b && allB t

/-- `allB` along a list of lists. -/
def allB2 {Wsss : List (List (List Unit))} {Xss : List (List Unit)}
    (x : HomList (HomList BH) Wsss Xss) : Bool :=
  match x with
  | .nil => true
  | .cons h t => allB h && allB2 t

/-- The Boolean multicategory structure, `f ∘ (gᵢ) = f && ⋀ᵢ gᵢ`, `id = true`. -/
abbrev boolStruct : MulticategoryStruct.{1} Unit where
  Hom := BH
  id _ := true
  comp f gs := f && allB gs

/-- A structure with the Boolean homs whose composition is constantly `false`. -/
abbrev falseStruct : MulticategoryStruct.{1} Unit where
  Hom := BH
  id _ := true
  comp _ _ := false

/-- `allB` of a concatenation. Catalogue: ht-def-multicategory. -/
theorem allB_append {Xss Xss' : List (List Unit)} {Ys Ys' : List Unit} (x : HomList BH Xss Ys)
    (y : HomList BH Xss' Ys') : allB (x.append y) = (allB x && allB y) := by
  induction x with
  | nil => exact (Bool.true_and _).symm
  | cons b t ih =>
    show (b && allB (t.append y)) = ((b && allB t) && allB y)
    rw [ih, Bool.and_assoc]

/-- `allB` of a flattening. Catalogue: ht-def-multicategory. -/
theorem allB_flatten {Wsss : List (List (List Unit))} {Xss : List (List Unit)}
    (h : HomList (HomList BH) Wsss Xss) : allB h.flatten = allB2 h := by
  induction h with
  | nil => rfl
  | cons x t ih => show allB (x.append t.flatten) = (allB x && allB2 t); rw [allB_append, ih]

/-- `allB` of a list of identities. Catalogue: ht-def-multicategory. -/
theorem allB_ids (Ys : List Unit) : allB (HomList.ids boolStruct.id Ys) = true := by
  induction Ys with
  | nil => rfl
  | cons Y Ys ih => show (true && allB (HomList.ids boolStruct.id Ys)) = true; rw [ih]; rfl

/-- `allB` of componentwise composites. Catalogue: ht-def-multicategory. -/
theorem allB_zipComp {Xss : List (List Unit)} {Ys : List Unit} {Wsss : List (List (List Unit))}
    (gs : HomList boolStruct.Hom Xss Ys) (hss : HomList (HomList boolStruct.Hom) Wsss Xss) :
    allB (HomList.zipComp boolStruct.comp gs hss) = (allB gs && allB2 hss) := by
  induction gs generalizing Wsss with
  | nil => cases hss; rfl
  | cons g gs ih =>
    cases hss with
    | cons hs hss =>
      show ((g && allB hs) && allB (HomList.zipComp boolStruct.comp gs hss)) =
        ((g && allB gs) && (allB hs && allB2 hss))
      rw [ih]
      generalize allB hs = a; generalize allB gs = b; generalize allB2 hss = c
      cases g <;> cases a <;> cases b <;> cases c <;> rfl

/-- The Boolean multicategory (the monoid `(Bool, &&)` on one object): its homs have two elements,
so the laws are tested on non-subsingleton data. A `Multicategory` whose laws had the wrong shape
(`id_comp` against `id Y`, `assoc` without the flattening) would reject it.
Catalogue: ht-def-multicategory. -/
def boolMC : Multicategory.{1} Unit where
  toMulticategoryStruct := boolStruct
  id_comp g := heq_of_eq (by show (true && (g && true)) = g; cases g <;> rfl)
  comp_id f := heq_of_eq (by
    show (f && allB (HomList.ids boolStruct.id _)) = f; rw [allB_ids, Bool.and_true])
  assoc f gs hss := heq_of_eq (by
    show ((f && allB gs) && allB hss.flatten) = (f && allB (HomList.zipComp boolStruct.comp gs hss))
    rw [allB_flatten, allB_zipComp, Bool.and_assoc])

/-- Non-instance: a composition that is constantly `false` is not left unital, so no multicategory
has it. Catches a `Multicategory` whose unit and associativity laws were dropped (any structure
would then be a multicategory). Catalogue: ht-def-multicategory. -/
theorem not_multicategory_falseStruct (M : Multicategory.{1} Unit) :
    M.toMulticategoryStruct ≠ falseStruct := by
  obtain ⟨s, hid, -, -⟩ := M
  intro h
  change s = falseStruct at h
  subst h
  exact Bool.false_ne_true (eq_of_heq (hid (Xs := []) (Y := ()) true))

/-- The one-element list `(b) : (()) → ()` of Boolean multimorphisms. -/
abbrev hl1 (b : Bool) : HomList BH [[]] [()] := .cons b .nil

/-- `(true) ++ (false) = (true, false)`: concatenation keeps the order of the arrows.
Catalogue: ht-def-multicategory. -/
theorem homList_append_pair : (hl1 true).append (hl1 false) = .cons true (.cons false .nil) := rfl

/-- Flattening `((true), (false))` gives `(true, false)`. Catalogue: ht-def-multicategory. -/
theorem homList_flatten_pair :
    HomList.flatten (.cons (hl1 true) (.cons (hl1 false) .nil)) = .cons true (.cons false .nil) :=
  rfl

/-- The identity list of `((), ())` in the Boolean structure is `(true, true)`.
Catalogue: ht-def-multicategory. -/
theorem homList_ids_pair : HomList.ids boolStruct.id [(), ()] = .cons true (.cons true .nil) := rfl

/-- `true ∘ (false)` componentwise is `(false)`: `zipComp` applies the composition to each
component. Catalogue: ht-def-multicategory. -/
theorem homList_zipComp_single :
    HomList.zipComp boolStruct.comp (.cons true .nil : HomList boolStruct.Hom [[()]] [()])
      (.cons (hl1 false) .nil) = .cons false .nil := rfl

/-- A multifunctor preserves identities, so it cannot send every multimorphism of the Boolean
multicategory to `false`. Catches a `Multifunctor` without `map_id`.
Catalogue: ht-def-multifunctor. -/
theorem not_multifunctor_const_false (F : Multifunctor boolMC boolMC) :
    ¬ ∀ {Xs : List Unit} {Y : Unit} (f : boolMC.Hom Xs Y), F.map f = false :=
  fun h => Bool.false_ne_true ((h (boolMC.id ())).symm.trans (F.map_id ()))

/-- A multifunctor preserves the composite `f ∘ (g)` of a unary `f` with a nullary `g`. Catches a
`Multifunctor` without `map_comp`: then `F` could treat nullary and unary maps independently.
Catalogue: ht-def-multifunctor. -/
theorem multifunctor_map_comp_nullary (F : Multifunctor boolMC boolMC) (f : boolMC.Hom [()] ())
    (g : boolMC.Hom [] ()) : F.map (boolMC.comp f (.cons g .nil)) = (F.map f && F.map g) := by
  refine (eq_of_heq (F.map_comp f (.cons g .nil))).trans ?_
  show (F.map f && (F.map g && true)) = (F.map f && F.map g)
  exact congrArg (fun x => F.map f && x) (Bool.and_true _)

/-- `(true, false) ↦ (false, true)` under negation: `HomList.map` maps each arrow in place.
Catalogue: ht-def-multifunctor. -/
theorem homList_map_not :
    HomList.map (R := BH) (R' := BH) id id (fun b => !b)
      (.cons true (.cons false .nil) : HomList BH [[], []] [(), ()]) =
      .cons false (.cons true .nil) := rfl

/-- Chains are carried along a map of sets. Catalogue: ht-def-multifunctor. -/
theorem isPairChain_map {S T : Type} (f : S → T) (a : S) (L : List (S × S)) (b : S)
    (h : IsPairChain a L b) : IsPairChain (f a) (L.map (Prod.map f f)) (f b) := by
  induction L generalizing a with
  | nil => exact congrArg f h
  | cons p L ih => obtain ⟨h1, h2⟩ := h; exact ⟨congrArg f h1, ih p.2 h2⟩

/-- `S ↦ O_S` is functorial: `succ : ℕ → ℕ` induces the multifunctor `O_ℕ → O_ℕ`,
`(a, b) ↦ (a + 1, b + 1)`. Catalogue: ht-def-multifunctor. -/
def pairChainsSucc : Multifunctor (pairChains ℕ) (pairChains ℕ) where
  obj := Prod.map Nat.succ Nat.succ
  map {_ Y} h := isPairChain_map Nat.succ Y.1 _ Y.2 h
  map_id _ := rfl
  map_comp _ _ := proof_irrel_heq _ _

/-- `((0,1),(1,2))` is a chain from `0` to `2`. Catches swapped pair components.
Catalogue: ht-con-the-multicategory-o-s-associated-to-a-set-s. -/
theorem isPairChain_two : IsPairChain (0 : ℕ) [(0, 1), (1, 2)] 2 := ⟨rfl, rfl, rfl⟩

/-- `O_S(; (x, x))` is a point (`n = 0` is allowed; these are the units of an enriched category).
Catches the `n ≥ 1` wording of the `V`-enriched category definition.
Catalogue: ht-con-the-multicategory-o-s-associated-to-a-set-s. -/
theorem pairChains_nullary (x : ℕ) : (pairChains ℕ).Hom [] (x, x) := (rfl : x = x)

/-- `O_S(; (x, y))` is empty for `x ≠ y`. Catches a carrier with every multimorphism set a point. Catalogue: ht-con-the-multicategory-o-s-associated-to-a-set-s. -/
theorem not_pairChains_nullary : ¬ (pairChains Bool).Hom [] (false, true) :=
  fun h => Bool.false_ne_true h

/-- `((0,1),(2,3)) → (0,3)` is not a multimorphism of `O_ℕ`: `1 ≠ 2`. Catches a carrier that
checks only the ends of the chain, or nothing.
Catalogue: ht-con-the-multicategory-o-s-associated-to-a-set-s. -/
theorem not_pairChains_gap : ¬ (pairChains ℕ).Hom [(0, 1), (2, 3)] (0, 3) := by
  rintro ⟨-, h, -⟩
  exact absurd h (by decide)

section Monoidal

variable {V : Type u} [Category.{v} V] [MonoidalCategory V]

/-- Binary multimorphisms of `V` are maps out of `X ⊗ X'` (no trailing unit `X ⊗ (X' ⊗ 𝟙)`).
Catalogue: ht-con-a-monoidal-category-viewed-as-a-multicategory. -/
theorem tensorObjList_pair (X X' : V) : tensorObjList V [X, X'] = X ⊗ X' := rfl

/-- `⊗([X] ++ []) ≅ X ⊗ 𝟙` is `ρ⁻¹`.
Catalogue: ht-con-a-monoidal-category-viewed-as-a-multicategory. -/
theorem tensorListAppend_single_nil (X : V) : (tensorListAppend V [X] []).hom = (ρ_ X).inv := rfl

/-- The canonical isomorphism `⊗(X, Y) ≅ (⊗(X)) ⊗ (⊗(Y))` is the identity of `X ⊗ Y`.
Catalogue: ht-con-a-monoidal-category-viewed-as-a-multicategory. -/
theorem tensorListFlatten_pair (X Y : V) : (tensorListFlatten V [[X], [Y]]).hom = 𝟙 (X ⊗ Y) := by
  show 𝟙 (X ⊗ Y) ≫ X ◁ ((ρ_ Y).inv ≫ (ρ_ Y).hom) = 𝟙 (X ⊗ Y)
  simp

/-- `tensorHomList (g, g') = g ⊗ g'`.
Catalogue: ht-con-a-monoidal-category-viewed-as-a-multicategory. -/
theorem tensorHomList_pair {X X' Y Y' : V} (g : X ⟶ Y) (g' : X' ⟶ Y') :
    tensorHomList V (Xss := [[X], [X']]) (Ys := [Y, Y']) (.cons g (.cons g' .nil)) = g ⊗ₘ g' :=
  rfl

/-- Composing unary multimorphisms of `V` is composition in `V`, in the usual order.
Catalogue: ht-con-a-monoidal-category-viewed-as-a-multicategory. -/
theorem toMulticategoryStruct_comp_unary {X Y Z : V} (f : Y ⟶ Z) (g : X ⟶ Y) :
    (MonoidalCategory.toMulticategoryStruct V).comp (Ys := [Y]) (Xss := [[X]]) f (.cons g .nil) =
      g ≫ f := by
  show ((ρ_ X).inv ≫ (ρ_ X).hom) ≫ g ≫ f = g ≫ f
  rw [Iso.inv_hom_id, Category.id_comp]

/-- Catalogue: ht-con-a-monoidal-category-viewed-as-a-multicategory. -/
theorem toMulticategoryStruct_id_comp_pair {X X' Y : V} (g : X ⊗ X' ⟶ Y) :
    (MonoidalCategory.toMulticategoryStruct V).comp (Ys := [Y]) (Xss := [[X, X']]) (𝟙 Y)
      (.cons g .nil) = g := by
  show ((X ◁ (ρ_ X').inv ≫ (α_ X X' (𝟙_ V)).inv) ≫ (ρ_ (X ⊗ X')).hom) ≫ g ≫ 𝟙 Y = g
  simp

/-- The canonical isomorphism `⊗(X :: []) ≅ X ⊗ 𝟙` is `ρ⁻¹` (the one case that is not the identity).
Catalogue: ht-con-a-monoidal-category-viewed-as-a-multicategory. -/
theorem tensorListCons_nil (X : V) : (tensorListCons V X []).hom = (ρ_ X).inv := rfl

/-- In the multicategory `V`, composing unary multimorphisms is composition in `V`, in the usual
order (`f ∘ (g) = g ≫ f`). Catalogue: ht-con-a-monoidal-category-viewed-as-a-multicategory. -/
theorem toMulticategory_comp_unary {X Y Z : V} (f : Y ⟶ Z) (g : X ⟶ Y) :
    (MonoidalCategory.toMulticategory V).comp (Ys := [Y]) (Xss := [[X]]) f (.cons g .nil) =
      g ≫ f :=
  toMulticategoryStruct_comp_unary f g

/-- Nullary multimorphisms of `V` are maps out of the unit: `V(; Y) = V(𝟙_ V, Y)` (`n = 0`).
Catalogue: ht-con-a-monoidal-category-viewed-as-a-multicategory. -/
theorem toMulticategory_hom_nil (Y : V) :
    (MonoidalCategory.toMulticategory V).Hom [] Y = (𝟙_ V ⟶ Y) :=
  rfl

/-- A binary `f : Y₁ ⊗ Y₂ ⟶ Z` composed with two nullary `gᵢ : 𝟙_ V ⟶ Yᵢ` is
`λ⁻¹ ≫ (g₁ ⊗ g₂) ≫ f : 𝟙_ V ⟶ Z` (the degenerate case `n = 0` of the composition).
Catalogue: ht-con-a-monoidal-category-viewed-as-a-multicategory. -/
theorem toMulticategory_comp_nullary {Y₁ Y₂ Z : V} (f : Y₁ ⊗ Y₂ ⟶ Z) (g₁ : 𝟙_ V ⟶ Y₁)
    (g₂ : 𝟙_ V ⟶ Y₂) :
    (MonoidalCategory.toMulticategory V).comp (Ys := [Y₁, Y₂]) (Xss := [[], []]) f
      (.cons g₁ (.cons g₂ .nil)) = (λ_ (𝟙_ V)).inv ≫ (g₁ ⊗ₘ g₂) ≫ f := by
  show ((λ_ _).inv ≫ 𝟙_ V ◁ ((λ_ _).inv ≫ (ρ_ _).hom)) ≫ (g₁ ⊗ₘ g₂) ≫ f = _
  rw [unitors_inv_equal, Iso.inv_hom_id, whiskerLeft_id, Category.comp_id]

end Monoidal

/-- In `Type`, `V(Bool, Bool; Bool)` is the set of maps `Bool × Bool ⟶ Bool`: binary
multimorphisms are maps out of the binary product, with no trailing unit (`Bool × (Bool × PUnit)`).
Catalogue: ht-con-a-monoidal-category-viewed-as-a-multicategory. -/
theorem toMulticategoryStruct_types_hom :
    (MonoidalCategory.toMulticategoryStruct (Type)).Hom [Bool, Bool] Bool = (Bool × Bool ⟶ Bool) :=
  rfl

/-- GH §2.1: an algebra for `O_S` in `V` is a multifunctor `O_S → V`, which `toMulticategory` makes
stateable. The terminal algebra of `O_Unit` in `(Type, ×)`: every object goes to `PUnit`. Catalogue: ht-con-a-monoidal-category-viewed-as-a-multicategory. -/
def unitAlgebra : Multifunctor (pairChains Unit) (MonoidalCategory.toMulticategory (Type)) where
  obj _ := PUnit
  map _ := TypeCat.ofHom fun _ => PUnit.unit
  map_id _ := TypeCat.Hom.ext rfl
  map_comp {_ _ Xss} _ _ := by
    have key : ∀ {X X' : Type} (_ : X = X') (f : X ⟶ PUnit) (g : X' ⟶ PUnit), HEq f g := by
      intro X X' h f g; subst h; exact heq_of_eq (by ext)
    exact key (congrArg (tensorObjList (Type))
      (List.map_flatten : (Xss.flatten).map (fun _ : Unit × Unit => PUnit) = _)) _ _

/-- The block of `(0, 1, 2)` over the inert `ρ₂ = mkOfSucc 1 : [1] → [3]` is `(1)`. Catches blocks
cut without the `take` or with the ends exchanged.
Catalogue: ht-def-category-of-operators-of-a-multicategory. -/
theorem blocks_mkOfSucc : blocks [0, 1, 2] (SimplexCategory.mkOfSucc (1 : Fin 3)) = [[1]] := by
  decide

/-- Over `δ² : [2] → [3]` (`0 ↦ 0, 1 ↦ 1, 2 ↦ 3`) the blocks of `(0, 1, 2)` are `(0), (1, 2)`, as
`List.ofFn` of the two blocks. Catches blocks cut without the `take`.
Catalogue: ht-def-category-of-operators-of-a-multicategory. -/
theorem blocks_δ_ofFn :
    blocks [0, 1, 2] (SimplexCategory.δ (n := 2) 2) = List.ofFn ![[0], [1, 2]] := by
  decide

/-- The object `((0,1),(1,2))` of `O_ℕ^⊗`. -/
def operatorsPair : Operators (pairChains ℕ).toMulticategoryStruct := ⟨[(0, 1), (1, 2)]⟩

/-- The identity-shaped morphism `((0,1),(1,2)) → ((0,1),(1,2))` over `id_[2]`, made of the two
unary identities of `O_ℕ`. Catches morphisms whose `j`-th multimorphism does not land in `Yⱼ`. Catalogue: ht-def-category-of-operators-of-a-multicategory. -/
theorem operators_hom_id : Nonempty (operatorsPair ⟶ operatorsPair) :=
  ⟨⟨⟨𝟙 _, .cons ⟨rfl, rfl⟩ (.cons ⟨rfl, rfl⟩ .nil)⟩⟩⟩

/-- The projection `M^⊗ → Δᵒᵖ` sends the inert morphism `((0,1),(1,2)) → ((1,2))` over `ρ₂` to
`ρ₂ᵒᵖ`. Catalogue: ht-def-category-of-operators-of-a-multicategory. -/
theorem operators_proj_map_ρ :
    (Operators.proj _).map (X := operatorsPair) (Y := ⟨[(1, 2)]⟩)
      ⟨⟨SimplexCategory.mkOfSucc (1 : Fin 2), .cons ⟨rfl, rfl⟩ .nil⟩⟩ =
        (SimplexCategory.mkOfSucc (1 : Fin 2)).op :=
  rfl

/-- The Booleans of a list of Boolean multimorphisms, in order. -/
def boolsOf {Xss : List (List Unit)} {Ys : List Unit} (x : HomList BH Xss Ys) : List Bool :=
  match x with
  | .nil => []
  | .cons b t => b :: boolsOf t

/-- The Boolean list `(true, false) : ((), ()) → ((), ())`. -/
abbrev tf : HomList BH [[], []] [(), ()] := .cons true (.cons false .nil)

/-- The first arrow of `(true, false)` is `(true)`. Catalogue:
ht-def-category-of-operators-of-a-multicategory. -/
theorem homList_take_one : boolsOf (tf.take 1) = [true] := rfl

/-- Dropping the first arrow of `(true, false)` leaves `(false)`. Catalogue:
ht-def-category-of-operators-of-a-multicategory. -/
theorem homList_drop_one : boolsOf (tf.drop 1) = [false] := rfl

/-- `HomList.ofFn` lists `(h 0, h 1)` in order. Catalogue:
ht-def-category-of-operators-of-a-multicategory. -/
theorem homList_ofFn_pair :
    boolsOf (HomList.ofFn (R := BH) (A := fun _ => []) (B := fun _ => ()) ![false, true]) =
      [false, true] := rfl

/-- Cut along `mkOfSucc 1 : [1] → [2]`, the arrows `(true, false)` give the one block `(false)`
(the arrows between `1` and `2`). Catalogue: ht-def-category-of-operators-of-a-multicategory. -/
theorem homList_blocks_mkOfSucc :
    boolsOf (HomList.blocks tf (SimplexCategory.mkOfSucc (1 : Fin 2))).flatten = [false] := rfl

/-- The object `((), …, ())` (`n` entries) of the Boolean multicategory's `M^⊗`. -/
abbrev opsB (n : ℕ) : Operators boolMC.toMulticategoryStruct := ⟨List.replicate n ()⟩

/-- `((), (), ()) → ((), ())` over `δ² : [2] → [3]` (blocks `(X₁)`, `(X₂, X₃)`), with
multimorphisms `(false, true)`. -/
def opsF : opsB 3 ⟶ opsB 2 := ⟨⟨SimplexCategory.δ (n := 2) 2, .cons false (.cons true .nil)⟩⟩

/-- `((), ()) → (())` over `mkOfSucc 0 : [1] → [2]` (block `(Y₁)`), multimorphism
`true`. -/
def opsG : opsB 2 ⟶ opsB 1 := ⟨⟨SimplexCategory.mkOfSucc (0 : Fin 2), .cons true .nil⟩⟩

/-- The identity of `((), ())` in `M^⊗` lies over `id_[2]` and is made of the two identities
`true`. Catalogue: ht-def-category-of-operators-of-a-multicategory. -/
theorem operators_id_pair :
    (PLift.down (𝟙 (opsB 2))).1 = 𝟙 _ ∧ boolsOf (PLift.down (𝟙 (opsB 2))).2 = [true, true] :=
  ⟨rfl, rfl⟩

/-- Composition in `M^⊗` by block concatenation: `opsF ≫ opsG` lies over `mkOfSucc 0 ≫ δ²` and
its multimorphism is `true ∘ (false) = false` (the second morphism's `true` composed with the
block of the first over `[0, 1]`). Catches a composition that keeps only the second morphism's
multimorphisms. Catalogue: ht-def-category-of-operators-of-a-multicategory. -/
theorem operators_comp :
    (PLift.down (opsF ≫ opsG)).1 =
        SimplexCategory.mkOfSucc (0 : Fin 2) ≫ SimplexCategory.δ (n := 2) 2 ∧
      boolsOf (PLift.down (opsF ≫ opsG)).2 = [false] :=
  ⟨rfl, rfl⟩

/-- The projection functor sends the composite `opsF ≫ opsG` to `δ²ᵒᵖ ≫ (mkOfSucc 0)ᵒᵖ`.
Catalogue: ht-def-category-of-operators-of-a-multicategory. -/
theorem operators_proj_map_comp :
    (Operators.proj boolMC).map (opsF ≫ opsG) =
      (SimplexCategory.δ (n := 2) 2).op ≫ (SimplexCategory.mkOfSucc (0 : Fin 2)).op :=
  rfl

/-- `(()) → ((), ())` over the degeneracy `σ 0 : [2] → [1]` (blocks `()` and `(X₁)`), with
the nullary multimorphism `false` on the empty block and `true` on `(X₁)`. -/
def opsS : opsB 1 ⟶ opsB 2 := ⟨⟨SimplexCategory.σ (n := 1) 0, .cons false (.cons true .nil)⟩⟩

/-- The degenerate case of `M^⊗`: over the degeneracy `σ 0 : [2] → [1]` the blocks of `(X₁)` are
`()` and `(X₁)`, so a morphism `opsS` of the Boolean multicategory's `M^⊗` over `σ 0` carries a
nullary multimorphism (a unit) on the empty block, and the projection sends it to `(σ 0)ᵒᵖ`.
Composed with `opsG` (over `mkOfSucc 0`), it lies over the map `[1] → [1]` constant at `0`, whose
only block is empty, and its multimorphism is `true ∘ (false) = false`, the nullary `false`.
Catches blocks cut without the `take` (giving blocks `(X₁), (X₁)`) and a composition that keeps only
the second morphism's multimorphisms (giving `true`).
Catalogue: ht-def-category-of-operators-of-a-multicategory. -/
theorem operators_σ_zero :
    blocks [()] (SimplexCategory.σ (n := 1) 0) = [[], [()]] ∧
      (Operators.proj boolMC).map opsS = (SimplexCategory.σ (n := 1) 0).op ∧
      blocks [()] (SimplexCategory.mkOfSucc (0 : Fin 2) ≫ SimplexCategory.σ 0) = [[]] ∧
      boolsOf (PLift.down (opsS ≫ opsG)).2 = [false] :=
  ⟨by decide, rfl, by decide, rfl⟩

/-- Every morphism lies over itself along the identity functor. -/
theorem isHomLift_id_self {C : Type*} [Category C] {R S : C} (f : R ⟶ S) :
    (𝟭 C).IsHomLift f f :=
  IsHomLift.map (p := 𝟭 C) f

/-- Along the identity functor, a lift of `f` with the same ends is `f`. -/
theorem eq_of_isHomLift_id {C : Type*} [Category C] {R S : C} (f φ : R ⟶ S)
    [(𝟭 C).IsHomLift f φ] : φ = f := by
  simpa using IsHomLift.fac' (𝟭 C) f φ

/-- Along the identity functor, every lift is coCartesian. -/
theorem isCocartesian_id {C : Type*} [Category C] {R S a b : C} (f : R ⟶ S) (φ : a ⟶ b)
    [(𝟭 C).IsHomLift f φ] : (𝟭 C).IsCocartesian f φ := by
  obtain rfl : a = R := IsHomLift.domain_eq (𝟭 C) f φ
  obtain rfl : b = S := IsHomLift.codomain_eq (𝟭 C) f φ
  obtain rfl := eq_of_isHomLift_id f φ
  refine ⟨fun {b'} φ' _ => ?_⟩
  obtain rfl : b' = b := IsHomLift.codomain_eq (𝟭 C) φ φ'
  obtain rfl := eq_of_isHomLift_id φ φ'
  exact ⟨𝟙 _, ⟨isHomLift_id_self _, Category.comp_id _⟩,
    fun χ ⟨_, _⟩ => eq_of_isHomLift_id (𝟙 _) χ⟩

/-- The identity `Δᵒᵖ → Δᵒᵖ` (the category of operators of the associative operad `O_*`) is an
object of `Cat^mult_{/Δᵒᵖ}`. Catches clause (iii) without the hypothesis
`π.obj X = R` (which no functor satisfies).
Catalogue: ht-def-the-subcategory-cat-mult-op-characterizing-categories-of-ope. -/
theorem isOperatorCategory_id : (𝟭 SimplexCategoryᵒᵖ).IsOperatorCategory := by
  have isStronglyCocartesian_id : ∀ {R S a b : SimplexCategoryᵒᵖ} (f : R ⟶ S) (φ : a ⟶ b)
      [(𝟭 SimplexCategoryᵒᵖ).IsHomLift f φ], (𝟭 SimplexCategoryᵒᵖ).IsStronglyCocartesian f φ := by
    intro R S a b f φ _
    obtain rfl : a = R := IsHomLift.domain_eq (𝟭 SimplexCategoryᵒᵖ) f φ
    obtain rfl : b = S := IsHomLift.codomain_eq (𝟭 SimplexCategoryᵒᵖ) f φ
    obtain rfl := eq_of_isHomLift_id f φ
    refine ⟨fun {b'} g φ' _ => ?_⟩
    obtain rfl := eq_of_isHomLift_id (φ ≫ g) φ'
    exact ⟨g, ⟨isHomLift_id_self g, rfl⟩, fun χ ⟨_, _⟩ => eq_of_isHomLift_id g χ⟩
  refine ⟨fun X R f _ =>
    ⟨R, f, have := isHomLift_id_self f; isStronglyCocartesian_id f f⟩, fun m c hc => ?_, ?_⟩
  · refine ⟨op ⦋m⦌, fun i => (SimplexCategory.mkOfSucc i).op ≫ eqToHom (hc i).symm, rfl,
      fun i => ?_⟩
    have : (𝟭 SimplexCategoryᵒᵖ).IsHomLift (SimplexCategory.mkOfSucc i).op
        ((SimplexCategory.mkOfSucc i).op ≫ eqToHom (hc i).symm) :=
      IsHomLift.of_fac _ _ _ rfl (hc i) (by simp)
    exact isStronglyCocartesian_id _ _
  · intro m Y c e hY he X R φ g hX hg
    obtain rfl : Y = op ⦋m⦌ := hY
    obtain rfl : X = R := hX
    refine ⟨φ, ⟨isHomLift_id_self φ, fun i => ?_⟩, fun h ⟨_, _⟩ => eq_of_isHomLift_id φ h⟩
    have he' := IsHomLift.fac' (𝟭 SimplexCategoryᵒᵖ) (SimplexCategory.mkOfSucc i).op (e i)
    have hg' := IsHomLift.fac' (𝟭 SimplexCategoryᵒᵖ) (φ ≫ (SimplexCategory.mkOfSucc i).op) (g i)
    simp only [Functor.id_map, eqToHom_refl, Category.id_comp] at he' hg'
    rw [he', hg', Category.assoc]

/-- Boundary fact: an object of `Cat^mult_{/Δᵒᵖ}` has an object over `[0]` (clause (ii) at `m = 0`:
the empty list), so the empty category over `Δᵒᵖ` is not one. Catches a definition without
clause (ii). Catalogue: ht-def-the-subcategory-cat-mult-op-characterizing-categories-of-ope. -/
theorem not_isOperatorCategory_of_isEmpty {E : Type u} [Category.{v} E] [IsEmpty E]
    (π : E ⥤ SimplexCategoryᵒᵖ) : ¬ π.IsOperatorCategory := by
  rintro ⟨-, h2, -⟩
  obtain ⟨Y, -⟩ := h2 0 Fin.elim0 (fun i => i.elim0)
  exact IsEmpty.false Y

/-- A point over `[1]` is not an object of `Cat^mult_{/Δᵒᵖ}`: nothing lies over `[0]`. Catches a
definition without clause (ii). Catalogue:
ht-def-the-subcategory-cat-mult-op-characterizing-categories-of-ope. -/
theorem not_isOperatorCategory_fromPUnit_one :
    ¬ (Functor.fromPUnit.{0} (op ⦋1⦌ : SimplexCategoryᵒᵖ)).IsOperatorCategory := by
  rintro ⟨-, h2, -⟩
  obtain ⟨Y, -, hY, -⟩ := h2 0 Fin.elim0 (fun i => i.elim0)
  have h10 : (1 : ℕ) = 0 := congrArg (fun x : SimplexCategoryᵒᵖ => x.unop.len) hY
  omega

/-- The category of operators of the associative operad: `Δᵒᵖ` over itself, an object of
`Cat^mult_{/Δᵒᵖ}` with objects `[n]` over every `[n]`.
Catalogue: ht-def-the-subcategory-cat-mult-op-characterizing-categories-of-ope. -/
def assocOperatorCategory : OperatorCategory.{0} where
  carrier := SimplexCategoryᵒᵖ
  proj := 𝟭 _
  isOperatorCategory := isOperatorCategory_id

/-- A morphism of `Cat^mult_{/Δᵒᵖ}` from `Δᵒᵖ` over itself to itself is the identity: it must
commute with the projections, so its functor is `𝟭`. Catches a `Category` instance on
`OperatorCategory` whose morphisms need not lie over `Δᵒᵖ`.
Catalogue: ht-def-the-subcategory-cat-mult-op-characterizing-categories-of-ope. -/
theorem assocOperatorCategory_hom_eq_id (F : assocOperatorCategory ⟶ assocOperatorCategory) :
    F = 𝟙 _ :=
  Subtype.ext ((Functor.comp_id F.1).symm.trans F.2.1)

/-- `ρ₂ = mkOfSucc 1 : [1] → [3]` (image `{1, 2}`, an interval) is inert.
Catalogue: ht-def-convex-morphism. -/
theorem isInert_mkOfSucc : SimplexCategory.IsInert (SimplexCategory.mkOfSucc (1 : Fin 3)) :=
  ⟨1, by simp, by ext i; fin_cases i <;> rfl⟩

/-- A category over `Δᵒᵖ` with an object over every `[n]`, whose maps over `α : [n] → [m]` (a map
`[m] → [n]` of `Δᵒᵖ`) exist exactly when `n = 0` or every step `α i < α (i + 1)` is an edge or
starts off `0`, is not an object of `Cat^mult_{/Δᵒᵖ}`: over the inert `[2] ↪ [3]` (shift `1`)
the map over `[1] → [3]`, `0 ↦ 1, 1 ↦ 3`, would factor through the strong lift over
`[1] → [2]`, `0 ↦ 0, 1 ↦ 2`, which has no map. In the wide-subcategory model its lifts are all
weakly coCartesian, so it catches clause (i) with Mathlib's weak `IsCocartesian`.
Catalogue: ht-def-the-subcategory-cat-mult-op-characterizing-categories-of-ope. -/
theorem not_isOperatorCategory_of_positional_maps {E : Type} [Category.{0} E]
    (π : E ⥤ SimplexCategoryᵒᵖ) (hobj : ∀ n : ℕ, ∃ X : E, π.obj X = op ⦋n⦌)
    (hmap : ∀ (X Y : E) (m n : ℕ) (α : ⦋n⦌ ⟶ ⦋m⦌), π.obj X = op ⦋m⦌ → π.obj Y = op ⦋n⦌ →
      ((∃ g : X ⟶ Y, π.IsHomLift α.op g) ↔ (n = 0 ∨ ∀ i : Fin n,
        (α.toOrderHom i.castSucc : ℕ) < α.toOrderHom i.succ ∧
        ((α.toOrderHom i.succ : ℕ) = α.toOrderHom i.castSucc + 1 ∨
          0 < (α.toOrderHom i.castSucc : ℕ))))) :
    ¬ π.IsOperatorCategory := by
  intro hπ
  obtain ⟨X, hX⟩ := hobj 3
  obtain ⟨Z, hZ⟩ := hobj 1
  let F : op ⦋3⦌ ⟶ op ⦋2⦌ := (SimplexCategory.subinterval 1 2 (by norm_num)).op
  let V : op ⦋2⦌ ⟶ op ⦋1⦌ := (SimplexCategory.δ (1 : Fin 3)).op
  have hin : SimplexCategory.IsInert (eqToHom hX ≫ F).unop := by
    have key : ∀ {A B C : SimplexCategoryᵒᵖ} (h : A = B) (G : B ⟶ C),
        SimplexCategory.IsInert G.unop → SimplexCategory.IsInert (eqToHom h ≫ G).unop := by
      intro A B C h G hG
      subst h
      simpa using hG
    exact key hX F ⟨1, by simp, rfl⟩
  obtain ⟨Y, g, hg⟩ := hπ.1 X _ (eqToHom hX ≫ F) hin
  obtain ⟨φ', hφ'⟩ := (hmap X Z 3 1 (SimplexCategory.δ (1 : Fin 3) ≫
    SimplexCategory.subinterval (n := 3) 1 2 (by norm_num)) hX hZ).2 (by
      refine Or.inr fun i => ?_
      obtain rfl : i = 0 := Subsingleton.elim _ _
      decide)
  have h2 : π.IsHomLift (F ≫ V) φ' := hφ'
  have h3 : π.IsHomLift ((eqToHom hX ≫ F) ≫ V) φ' := by
    rw [Category.assoc]
    infer_instance
  obtain ⟨χ, ⟨hχ, -⟩, -⟩ :=
    Functor.IsStronglyCocartesian.universal_property π (eqToHom hX ≫ F) g V _ rfl φ'
  have hY : π.obj Y = op ⦋2⦌ := IsHomLift.codomain_eq π (eqToHom hX ≫ F) g
  rcases (hmap Y Z 2 1 (SimplexCategory.δ (1 : Fin 3)) hY hZ).1 ⟨χ, hχ⟩ with h0 | h0
  · exact absurd h0 (by decide)
  · have := h0 0
    revert this
    decide

/-- Bridge: in an object of `Cat^mult_{/Δᵒᵖ}`, a weakly coCartesian lift of an inert map is
strongly coCartesian (it is isomorphic in the fibre to the strong lift given by clause (i)).
Catalogue: ht-def-the-subcategory-cat-mult-op-characterizing-categories-of-ope. -/
theorem isStronglyCocartesian_of_isCocartesian {E : Type u} [Category.{v} E]
    {π : E ⥤ SimplexCategoryᵒᵖ} (hπ : π.IsOperatorCategory) {R S : SimplexCategoryᵒᵖ}
    (f : R ⟶ S) (hf : SimplexCategory.IsInert f.unop) {X Y : E} (g : X ⟶ Y)
    [π.IsCocartesian f g] : π.IsStronglyCocartesian f g := by
  obtain rfl := IsHomLift.domain_eq π f g
  obtain ⟨Y', g', hg'⟩ := hπ.1 X S f hf
  let e := Functor.IsCocartesian.codomainUniqueUpToIso π f g' g
  have h1 : g' ≫ e.hom = g := Functor.IsCocartesian.fac π f g' g
  have : π.IsHomLift (𝟙 S) e.hom := Functor.IsCocartesian.map_isHomLift π f g' g
  have : π.IsStronglyCocartesian (𝟙 S) e.hom := Functor.IsStronglyCocartesian.of_iso π (𝟙 S) e
  have h2 : π.IsStronglyCocartesian (f ≫ 𝟙 S) (g' ≫ e.hom) := inferInstance
  rw [Category.comp_id, h1] at h2
  exact h2

/-- Weakly coCartesian lifts of two inert maps compose to a weakly coCartesian lift, through the
bridge and the composition of strongly coCartesian morphisms.
Catalogue: ht-def-the-subcategory-cat-mult-op-characterizing-categories-of-ope. -/
theorem isCocartesian_comp {E : Type u} [Category.{v} E] {π : E ⥤ SimplexCategoryᵒᵖ}
    (hπ : π.IsOperatorCategory) {R S T : SimplexCategoryᵒᵖ} (f₁ : R ⟶ S) (f₂ : S ⟶ T)
    (hf₁ : SimplexCategory.IsInert f₁.unop) (hf₂ : SimplexCategory.IsInert f₂.unop)
    {X Y Z : E} (g₁ : X ⟶ Y) (g₂ : Y ⟶ Z) [π.IsCocartesian f₁ g₁] [π.IsCocartesian f₂ g₂] :
    π.IsCocartesian (f₁ ≫ f₂) (g₁ ≫ g₂) := by
  have := isStronglyCocartesian_of_isCocartesian hπ f₁ hf₁ g₁
  have := isStronglyCocartesian_of_isCocartesian hπ f₂ hf₂ g₂
  infer_instance

/-- Clause (i) read back: every inert map out of `π X` has a strongly coCartesian lift at `X`.
Catalogue: ht-def-the-subcategory-cat-mult-op-characterizing-categories-of-ope. -/
theorem exists_isStronglyCocartesian {E : Type u} [Category.{v} E] {π : E ⥤ SimplexCategoryᵒᵖ}
    (hπ : π.IsOperatorCategory) (X : E) (R : SimplexCategoryᵒᵖ) (f : π.obj X ⟶ R)
    (hf : SimplexCategory.IsInert f.unop) :
    ∃ (Y : E) (g : X ⟶ Y), π.IsStronglyCocartesian f g :=
  hπ.1 X R f hf

end CategoryTheory.Multicategory.Sanity
