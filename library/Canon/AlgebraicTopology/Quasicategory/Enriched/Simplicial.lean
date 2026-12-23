import Canon.AlgebraicTopology.SimplicialCategory.Functor
import Mathlib.AlgebraicTopology.SimplicialSet.KanComplex
import Mathlib.CategoryTheory.Enriched.Opposite

universe w v u

open CategoryTheory MonoidalCategory Simplicial Opposite

namespace CategoryTheory.Multicategory

variable {Obj : Type u} {M : List Obj → Obj → Type w}

variable (M) in
/-- A row `(ψ₁, …, ψₘ)` of multimorphisms `ψᵢ ∈ M(Xsᵢ; Yᵢ)`, sources concatenated to `Xs`.
See more: Gepner–Haugseng, Enriched ∞-categories via non-symmetric ∞-operads, Definition 3.1.6.
Catalogue: ht-def-simplicial-multicategory. -/
inductive Row : List Obj → List Obj → Type (max u w)
  /-- The empty row. -/
  | nil : Row [] []
  /-- `ψ` followed by a row. -/
  | cons {Xs Xs' : List Obj} {Y : Obj} {Ys : List Obj} :
      M Xs Y → Row Xs' Ys → Row (Xs ++ Xs') (Y :: Ys)

/-- Applying `f` to every cell of a row.
See more: Gepner–Haugseng, Enriched ∞-categories via non-symmetric ∞-operads, Definition 3.1.6.
Catalogue: ht-def-simplicial-multicategory. -/
def Row.map {M' : List Obj → Obj → Type w} (f : ∀ {Xs Y}, M Xs Y → M' Xs Y) :
    ∀ {Xs Ys : List Obj}, Row M Xs Ys → Row M' Xs Ys
  | _, _, .nil => .nil
  | _, _, .cons ψ ρ => .cons (f ψ) (ρ.map f)

/-- The row of identities `(id_{Y₁}, …, id_{Yₘ})`.
See more: Gepner–Haugseng, Enriched ∞-categories via non-symmetric ∞-operads, Definition 3.1.6.
Catalogue: ht-def-simplicial-multicategory. -/
def Row.ids (id : ∀ X, M [X] X) : ∀ Ys : List Obj, Row M Ys Ys
  | [] => .nil
  | Y :: Ys => .cons (id Y) (Row.ids id Ys)

/-- Concatenation of rows.
See more: Gepner–Haugseng, Enriched ∞-categories via non-symmetric ∞-operads, Definition 3.1.6.
Catalogue: ht-def-simplicial-multicategory. -/
def Row.append : ∀ {A B A' B' : List Obj}, Row M A B → Row M A' B' → Row M (A ++ A') (B ++ B')
  | _, _, _, _, .nil, ρ' => ρ'
  | _, _, _, _, .cons ψ ρ, ρ' => cast (by rw [List.append_assoc]; rfl) (Row.cons ψ (ρ.append ρ'))

/-- A row of rows over `σ`: for the `i`-th cell of `σ` a row with targets its sources.
See more: Gepner–Haugseng, Enriched ∞-categories via non-symmetric ∞-operads, Definition 3.1.6.
Catalogue: ht-def-simplicial-multicategory. -/
inductive Rows : ∀ {Xs Ys : List Obj}, Row M Xs Ys → List Obj → Type (max u w)
  /-- Over the empty row. -/
  | nil : Rows .nil []
  /-- A row into the sources of `ψ`, then rows over `σ`. -/
  | cons {Xs Xs' Ws Ws' : List Obj} {Y : Obj} {Ys : List Obj} {ψ : M Xs Y} {σ : Row M Xs' Ys} :
      Row M Ws Xs → Rows σ Ws' → Rows (.cons ψ σ) (Ws ++ Ws')

/-- The concatenation of a row of rows over `σ`: a row into the sources of `σ`.
See more: Gepner–Haugseng, Enriched ∞-categories via non-symmetric ∞-operads, Definition 3.1.6.
Catalogue: ht-def-simplicial-multicategory. -/
def Rows.flatten : ∀ {Xs Ys Ws : List Obj} {σ : Row M Xs Ys}, Rows σ Ws → Row M Ws Xs
  | _, _, _, _, .nil => .nil
  | _, _, _, _, .cons τ r => τ.append r.flatten

/-- Composing each cell of `σ` with its row, by `comp`.
See more: Gepner–Haugseng, Enriched ∞-categories via non-symmetric ∞-operads, Definition 3.1.6.
Catalogue: ht-def-simplicial-multicategory. -/
def Rows.map (comp : ∀ {Xs Ys : List Obj} {Z : Obj}, Row M Xs Ys → M Ys Z → M Xs Z) :
    ∀ {Xs Ys Ws : List Obj} {σ : Row M Xs Ys}, Rows σ Ws → Row M Ws Ys
  | _, _, _, _, .nil => .nil
  | _, _, _, _, .cons (ψ := ψ) τ r => .cons (comp τ ψ) (r.map comp)

/-- Splitting a row along a decomposition `B ++ B'` of its targets.
See more: Gepner–Haugseng, Enriched ∞-categories via non-symmetric ∞-operads, Definition 3.1.7.
Catalogue: ht-con-o-the-category-of-operators-of-a-simplicial-multicategory. -/
def Row.split : ∀ {A : List Obj} (B : List Obj) {B' : List Obj}, Row M A (B ++ B') →
    Σ' (A₁ A₂ : List Obj), Row M A₁ B ×' Row M A₂ B' ×' A₁ ++ A₂ = A
  | _, [], _, ρ => ⟨[], _, .nil, ρ, rfl⟩
  | _, _ :: B, _, .cons ψ ρ =>
    match ρ.split B with
    | ⟨A₁, A₂, ρ₁, ρ₂, h⟩ => ⟨_ ++ A₁, A₂, .cons ψ ρ₁, ρ₂, by rw [List.append_assoc, h]⟩

/-- A row into the sources of `σ`, cut into a row of rows over `σ`.
See more: Gepner–Haugseng, Enriched ∞-categories via non-symmetric ∞-operads, Definition 3.1.7.
Catalogue: ht-con-o-the-category-of-operators-of-a-simplicial-multicategory. -/
def Row.toRows : ∀ {Ws Xs Ys : List Obj} (σ : Row M Xs Ys), Row M Ws Xs → Rows σ Ws
  | _, _, _, .nil, .nil => .nil
  | _, _, _, .cons (Xs := Xs) ψ σ, ρ =>
    match ρ.split Xs with
    | ⟨_, _, ρ₁, ρ₂, h⟩ => h ▸ (Rows.cons (ψ := ψ) ρ₁ (σ.toRows ρ₂))

/-- The cut points of a row `(ψ₁, …, ψₘ)`: `i ↦ |Xs₁| + ⋯ + |Xsᵢ|`, a map `[m] → [n]` with
`0 ↦ 0`, `m ↦ n`, and `i - (i - 1)` the arity of `ψᵢ`.
See more: Gepner–Haugseng, Enriched ∞-categories via non-symmetric ∞-operads, Definition 3.1.7.
Catalogue: ht-con-o-the-category-of-operators-of-a-simplicial-multicategory. -/
def Row.cut : ∀ {Xs Ys : List Obj}, Row M Xs Ys → Fin (Ys.length + 1) →o Fin (Xs.length + 1)
  | _, _, .nil => OrderHom.const _ 0
  | _, _, .cons (Xs := Xs) (Xs' := Xs') _ ρ =>
    { toFun := Fin.cases 0 fun j ↦ ⟨Xs.length + ρ.cut j, by
        have := (ρ.cut j).isLt; simp only [List.length_append]; omega⟩
      monotone' := by
        intro a b hab
        induction a using Fin.cases with
        | zero => exact Fin.zero_le _
        | succ a =>
          induction b using Fin.cases with
          | zero => exact absurd hab (Fin.succ_pos a).not_ge
          | succ b =>
            exact Fin.le_iff_val_le_val.mpr <|
              Nat.add_le_add_left (ρ.cut.monotone (Fin.succ_le_succ_iff.mp hab)) _ }

end CategoryTheory.Multicategory

namespace CategoryTheory

open Multicategory

set_option linter.checkUnivs false in
/-- The operations of a simplicial multicategory: objects, multimorphism simplicial sets
`O(X₁, …, Xₙ; Y)` and, on `k`-simplices, identities and composition along rows.
See more: Gepner–Haugseng, Enriched ∞-categories via non-symmetric ∞-operads, Definition 3.1.6.
Catalogue: ht-def-simplicial-multicategory. -/
structure SimplicialMulticategory.Data where
  /-- The objects. -/
  Obj : Type u
  /-- The multimorphism simplicial sets `O(X₁, …, Xₙ; Y)`. -/
  Mul : List Obj → Obj → SSet.{v}
  /-- The identity `id_X ∈ O(X; X)_k`. -/
  id (k : SimplexCategoryᵒᵖ) (X : Obj) : (Mul [X] X).obj k
  /-- The composite `ω ∘ (ψ₁, …, ψₘ)` on `k`-simplices. -/
  comp (k : SimplexCategoryᵒᵖ) {Xs Ys : List Obj} {Z : Obj} :
    Row (fun Xs Y ↦ (Mul Xs Y).obj k) Xs Ys → (Mul Ys Z).obj k → (Mul Xs Z).obj k

set_option linter.checkUnivs false in
/-- A *simplicial multicategory*: identities and composition are maps of simplicial sets, unital
and associative.
See more: Gepner–Haugseng, Enriched ∞-categories via non-symmetric ∞-operads, Definition 3.1.6.
Catalogue: ht-def-simplicial-multicategory. -/
structure SimplicialMulticategory extends SimplicialMulticategory.Data where
  map_id {k k' : SimplexCategoryᵒᵖ} (θ : k ⟶ k') (X : Obj) : (Mul [X] X).map θ (id k X) = id k' X
  map_comp {k k' : SimplexCategoryᵒᵖ} (θ : k ⟶ k') {Xs Ys : List Obj} {Z : Obj}
    (ρ : Row (fun Xs Y ↦ (Mul Xs Y).obj k) Xs Ys) (ω : (Mul Ys Z).obj k) :
    (Mul Xs Z).map θ (comp k ρ ω) = comp k' (ρ.map fun ψ ↦ (Mul _ _).map θ ψ) ((Mul Ys Z).map θ ω)
  ids_comp (k : SimplexCategoryᵒᵖ) {Ys : List Obj} {Z : Obj} (ω : (Mul Ys Z).obj k) :
    comp k (Row.ids (id k) Ys) ω = ω
  comp_id (k : SimplexCategoryᵒᵖ) {Xs : List Obj} {Z : Obj} (ψ : (Mul Xs Z).obj k) :
    HEq (comp k (.cons ψ .nil) (id k Z)) ψ
  assoc (k : SimplexCategoryᵒᵖ) {Ws Xs Ys : List Obj} {Z : Obj}
    (σ : Row (fun Xs Y ↦ (Mul Xs Y).obj k) Xs Ys) (τ : Rows σ Ws) (ω : (Mul Ys Z).obj k) :
    comp k τ.flatten (comp k σ ω) = comp k (τ.map (comp k)) ω

/-- A simplicial multicategory is *fibrant* if every `O(X₁, …, Xₙ; Y)` is a Kan complex.
See more: Gepner–Haugseng, Enriched ∞-categories via non-symmetric ∞-operads, Definition 3.1.6.
Catalogue: ht-def-simplicial-multicategory. -/
def SimplicialMulticategory.IsFibrant (O : SimplicialMulticategory) : Prop :=
  ∀ (Xs : List O.Obj) (Y : O.Obj), (O.Mul Xs Y).KanComplex

namespace SimplicialMulticategory.Data

variable (O : SimplicialMulticategory.Data.{u, v})

/-- The `k`-simplices of the hom simplicial sets of `O^⊗`:
`∐_{φ : [m] → [n]} ∏ᵢ O(X_{φ(i-1)+1}, …, X_{φ(i)}; Yᵢ)_k`, an element being a splitting
`Xs = pre ++ mid ++ post` with a row of `k`-simplices `mid → Ys`.
See more: Gepner–Haugseng, Enriched ∞-categories via non-symmetric ∞-operads, Definition 3.1.7.
Catalogue: ht-con-o-the-category-of-operators-of-a-simplicial-multicategory. -/
abbrev operatorHom (k : SimplexCategoryᵒᵖ) (Xs Ys : List O.Obj) : Type (max u v) :=
  Σ' (pre mid post : List O.Obj),
    Row (fun Xs Y ↦ (O.Mul Xs Y).obj k) mid Ys ×' pre ++ mid ++ post = Xs

/-- The simplicial operator `θ` on the homs of `O^⊗`, cellwise.
See more: Gepner–Haugseng, Enriched ∞-categories via non-symmetric ∞-operads, Definition 3.1.7.
Catalogue: ht-con-o-the-category-of-operators-of-a-simplicial-multicategory. -/
def operatorMap {k k' : SimplexCategoryᵒᵖ} (θ : k ⟶ k') {Xs Ys : List O.Obj}
    (x : O.operatorHom k Xs Ys) : O.operatorHom k' Xs Ys :=
  ⟨x.1, x.2.1, x.2.2.1, x.2.2.2.1.map fun ψ ↦ (O.Mul _ _).map θ ψ, x.2.2.2.2⟩

/-- The hom simplicial set `O^⊗((X₁, …, Xₙ), (Y₁, …, Yₘ))`: `k`-simplices `operatorHom k`,
simplicial operators `operatorMap`.
See more: Gepner–Haugseng, Enriched ∞-categories via non-symmetric ∞-operads, Definition 3.1.7.
Catalogue: ht-con-o-the-category-of-operators-of-a-simplicial-multicategory. -/
def operatorSSet (Xs Ys : List O.Obj) : SSet.{max u v} where
  obj k := O.operatorHom k Xs Ys
  map θ := ↾O.operatorMap θ
  map_id k := by
    have key : ∀ {A B : List O.Obj} (ρ : Row (fun Xs Y ↦ (O.Mul Xs Y).obj k) A B),
        ρ.map (fun ψ ↦ (O.Mul _ _).map (𝟙 k) ψ) = ρ := by
      intro A B ρ
      induction ρ with
      | nil => rfl
      | cons ψ ρ ih =>
        exact (congrArg (Row.cons _) ih).trans
          (congrArg (Row.cons · ρ) (Functor.map_id_apply (O.Mul _ _) _ ψ))
    ext x : 3
    obtain ⟨pre, mid, post, ρ, h⟩ := x
    show O.operatorMap (𝟙 k) ⟨pre, mid, post, ρ, h⟩ = ⟨pre, mid, post, ρ, h⟩
    simp only [operatorMap, key ρ]
  map_comp θ θ' := by
    have key : ∀ {A B : List O.Obj} (ρ : Row (fun Xs Y ↦ (O.Mul Xs Y).obj _) A B),
        ρ.map (fun ψ ↦ (O.Mul _ _).map (θ ≫ θ') ψ) =
          (ρ.map fun ψ ↦ (O.Mul _ _).map θ ψ).map fun ψ ↦ (O.Mul _ _).map θ' ψ := by
      intro A B ρ
      induction ρ with
      | nil => rfl
      | cons ψ ρ ih =>
        exact (congrArg (Row.cons _) ih).trans
          (congrArg (Row.cons · _) (Functor.map_comp_apply (O.Mul _ _) θ θ' ψ))
    ext x : 3
    obtain ⟨pre, mid, post, ρ, h⟩ := x
    show O.operatorMap (θ ≫ θ') ⟨pre, mid, post, ρ, h⟩ =
      O.operatorMap θ' (O.operatorMap θ ⟨pre, mid, post, ρ, h⟩)
    simp only [operatorMap, key ρ]

/-- The projection `O^⊗ → Δᵒᵖ` on `k`-simplices: `(pre, mid, post, ρ)` lies over
`φ : [m] → [n]`, `φ(0) = |pre|` and `φ(i) - φ(i - 1)` the arity of the `i`-th cell of `ρ`.
See more: Gepner–Haugseng, Enriched ∞-categories via non-symmetric ∞-operads, Definition 3.1.7.
Catalogue: ht-con-o-the-category-of-operators-of-a-simplicial-multicategory. -/
def operatorProj {k : SimplexCategoryᵒᵖ} {Xs Ys : List O.Obj} (x : O.operatorHom k Xs Ys) :
    ⦋Ys.length⦌ ⟶ ⦋Xs.length⦌ :=
  SimplexCategory.mkHom
    { toFun i := ⟨x.1.length + x.2.2.2.1.cut i, by
        have h := congrArg List.length x.2.2.2.2
        have := (x.2.2.2.1.cut i).isLt
        simp only [List.length_append] at h
        omega⟩
      monotone' _ _ hab := by
        simp only [Fin.le_iff_val_le_val]
        exact Nat.add_le_add_left (x.2.2.2.1.cut.monotone hab) _ }

/-- The identity of `(X₁, …, Xₙ)` in `O^⊗` (over `id_{[n]}`), on `k`-simplices.
See more: Gepner–Haugseng, Enriched ∞-categories via non-symmetric ∞-operads, Definition 3.1.7.
Catalogue: ht-con-o-the-category-of-operators-of-a-simplicial-multicategory. -/
def operatorId (k : SimplexCategoryᵒᵖ) (Xs : List O.Obj) : O.operatorHom k Xs Xs :=
  ⟨[], Xs, [], Row.ids (O.id k) Xs, by simp only [List.nil_append, List.append_nil]⟩

/-- Composition in `O^⊗` (first `f`, then `g`), defined using composition in `O`, on `k`-simplices.
See more: Gepner–Haugseng, Enriched ∞-categories via non-symmetric ∞-operads, Definition 3.1.7.
Catalogue: ht-con-o-the-category-of-operators-of-a-simplicial-multicategory. -/
def operatorComp (k : SimplexCategoryᵒᵖ) {Xs Ys Zs : List O.Obj} (f : O.operatorHom k Xs Ys)
    (g : O.operatorHom k Ys Zs) : O.operatorHom k Xs Zs :=
  match f, g with
  | ⟨pre, _, post, ρ, h⟩, ⟨pre', mid', post', σ, h'⟩ =>
    match Ys, h', ρ with
    | _, rfl, ρ =>
    match ρ.split (pre' ++ mid') with
    | ⟨_, A₃, ρ₁₂, _, e₁⟩ =>
      match ρ₁₂.split pre' with
      | ⟨A₀, A₂, _, ρ₂, e₂⟩ =>
        ⟨pre ++ A₀, A₂, A₃ ++ post, (σ.toRows ρ₂).map (O.comp k), by
          subst e₁ e₂ h; simp only [List.append_assoc]⟩

end SimplicialMulticategory.Data

namespace SimplicialMulticategory

/-- The objects of `O^⊗`: finite lists `(X₁, …, Xₙ)` of objects of `O` (a type synonym for
`List O.Obj`, carrying the simplicial category structure).
See more: Gepner–Haugseng, Enriched ∞-categories via non-symmetric ∞-operads, Definition 3.1.7.
Catalogue: ht-con-o-the-category-of-operators-of-a-simplicial-multicategory. -/
@[nolint unusedArguments]
def OperatorCategory (O : SimplicialMulticategory.{u, v}) : Type u := List O.Obj

section Plumbing

variable {O : SimplicialMulticategory.Data.{u, v}}

/-- The cells of a row, each with its source list and target.
See more: Gepner–Haugseng, Enriched ∞-categories via non-symmetric ∞-operads, Definition 3.1.7.
Catalogue: ht-con-o-the-category-of-operators-of-a-simplicial-multicategory. -/
private def cl {k : SimplexCategoryᵒᵖ} : ∀ {A B : List O.Obj},
    Row (fun Xs Y ↦ (O.Mul Xs Y).obj k) A B →
      List (Σ p : List O.Obj × O.Obj, (O.Mul p.1 p.2).obj k)
  | _, _, .nil => []
  | _, _, .cons ψ ρ => ⟨(_, _), ψ⟩ :: cl ρ

/-- The empty row has no cells.
See more: Gepner–Haugseng, Enriched ∞-categories via non-symmetric ∞-operads, Definition 3.1.7.
Catalogue: ht-con-o-the-category-of-operators-of-a-simplicial-multicategory. -/
private theorem cl_nil {k : SimplexCategoryᵒᵖ} : cl (O := O) (k := k) Row.nil = [] := rfl

/-- The cells of `ψ :: ρ`.
See more: Gepner–Haugseng, Enriched ∞-categories via non-symmetric ∞-operads, Definition 3.1.7.
Catalogue: ht-con-o-the-category-of-operators-of-a-simplicial-multicategory. -/
private theorem cl_cons {k : SimplexCategoryᵒᵖ} {Xs Xs' : List O.Obj} {Y : O.Obj}
    {Ys : List O.Obj} (ψ : (O.Mul Xs Y).obj k) (ρ : Row (fun Xs Y ↦ (O.Mul Xs Y).obj k) Xs' Ys) :
    cl (Row.cons ψ ρ) = ⟨(Xs, Y), ψ⟩ :: cl ρ := rfl

/-- The sources of the cells of a row concatenate to its source list.
See more: Gepner–Haugseng, Enriched ∞-categories via non-symmetric ∞-operads, Definition 3.1.7.
Catalogue: ht-con-o-the-category-of-operators-of-a-simplicial-multicategory. -/
private theorem cl_src : ∀ {k A B} (ρ : Row (fun Xs Y ↦ (O.Mul Xs Y).obj k) A B),
    (cl ρ).flatMap (fun c ↦ c.1.1) = A := by
  intro k A B ρ
  induction ρ with
  | nil => rw [cl_nil]; rfl
  | cons ψ ρ ih => rw [cl_cons, List.flatMap_cons, ih]

/-- The targets of the cells of a row are its target list.
See more: Gepner–Haugseng, Enriched ∞-categories via non-symmetric ∞-operads, Definition 3.1.7.
Catalogue: ht-con-o-the-category-of-operators-of-a-simplicial-multicategory. -/
private theorem cl_tgt : ∀ {k A B} (ρ : Row (fun Xs Y ↦ (O.Mul Xs Y).obj k) A B),
    (cl ρ).map (fun c ↦ c.1.2) = B := by
  intro k A B ρ
  induction ρ with
  | nil => rw [cl_nil]; rfl
  | cons ψ ρ ih => rw [cl_cons, List.map_cons, ih]

/-- A row has one cell per target.
See more: Gepner–Haugseng, Enriched ∞-categories via non-symmetric ∞-operads, Definition 3.1.7.
Catalogue: ht-con-o-the-category-of-operators-of-a-simplicial-multicategory. -/
private theorem cl_len : ∀ {k A B} (ρ : Row (fun Xs Y ↦ (O.Mul Xs Y).obj k) A B),
    (cl ρ).length = B.length := fun ρ ↦ by
  simpa only [List.length_map] using congrArg List.length (cl_tgt ρ)

/-- A row is determined by its cells.
See more: Gepner–Haugseng, Enriched ∞-categories via non-symmetric ∞-operads, Definition 3.1.7.
Catalogue: ht-con-o-the-category-of-operators-of-a-simplicial-multicategory. -/
private theorem cl_inj : ∀ {k A B A' B'} (ρ : Row (fun Xs Y ↦ (O.Mul Xs Y).obj k) A B)
    (ρ' : Row (fun Xs Y ↦ (O.Mul Xs Y).obj k) A' B'), cl ρ = cl ρ' → HEq ρ ρ' := by
  intro k A B A' B' ρ
  induction ρ generalizing A' B' with
  | nil =>
    intro ρ' h
    cases ρ' with
    | nil => rfl
    | cons ψ ρ' => rw [cl_nil, cl_cons] at h; exact absurd h.symm (List.cons_ne_nil _ _)
  | cons ψ ρ ih =>
    intro ρ' h
    cases ρ' with
    | nil => rw [cl_nil, cl_cons] at h; exact absurd h (List.cons_ne_nil _ _)
    | cons ψ' ρ' =>
      rw [cl_cons, cl_cons, List.cons.injEq, Sigma.mk.inj_iff, Prod.mk.injEq] at h
      obtain ⟨⟨⟨rfl, rfl⟩, hψ⟩, h⟩ := h
      have e₁ := (cl_src ρ).symm.trans ((congrArg _ h).trans (cl_src ρ'))
      have e₂ := (cl_tgt ρ).symm.trans ((congrArg _ h).trans (cl_tgt ρ'))
      subst e₁ e₂
      cases eq_of_heq hψ
      cases eq_of_heq (ih ρ' h)
      rfl

/-- Splitting a row cuts its cell list in two.
See more: Gepner–Haugseng, Enriched ∞-categories via non-symmetric ∞-operads, Definition 3.1.7.
Catalogue: ht-con-o-the-category-of-operators-of-a-simplicial-multicategory. -/
private theorem cl_split : ∀ {k A} (B : List O.Obj) {B'}
    (ρ : Row (fun Xs Y ↦ (O.Mul Xs Y).obj k) A (B ++ B')),
    cl (ρ.split B).2.2.1 ++ cl (ρ.split B).2.2.2.1 = cl ρ := by
  intro k A B
  induction B generalizing A with
  | nil => intro B' ρ; dsimp only [Row.split]; rw [cl_nil]; rfl
  | cons Y B ih =>
    intro B' ρ
    cases ρ with
    | cons ψ ρ =>
      have h := ih ρ
      show cl (Row.cons ψ (ρ.split B).2.2.1) ++ cl (ρ.split B).2.2.2.1 = _
      rw [cl_cons, cl_cons, ← h]; rfl

/-- A row over `B₁ ++ B₂` has cells those of a row over `B₁` followed by one over `B₂`.
See more: Gepner–Haugseng, Enriched ∞-categories via non-symmetric ∞-operads, Definition 3.1.7.
Catalogue: ht-con-o-the-category-of-operators-of-a-simplicial-multicategory. -/
private theorem decomp : ∀ {k A B} (ρ : Row (fun Xs Y ↦ (O.Mul Xs Y).obj k) A B)
    (B₁ B₂ : List O.Obj),
    B = B₁ ++ B₂ → ∃ (A₁ A₂ : List O.Obj) (ρ₁ : Row (fun Xs Y ↦ (O.Mul Xs Y).obj k) A₁ B₁)
      (ρ₂ : Row (fun Xs Y ↦ (O.Mul Xs Y).obj k) A₂ B₂), cl ρ = cl ρ₁ ++ cl ρ₂ := by
  intro k A B ρ B₁ B₂ e
  subst e
  exact ⟨_, _, _, _, (cl_split B₁ ρ).symm⟩

/-- The cells of `(ψ :: σ) ∘ ρ`: `ψ` composed with the first block of `ρ`, then the rest.
See more: Gepner–Haugseng, Enriched ∞-categories via non-symmetric ∞-operads, Definition 3.1.7.
Catalogue: ht-con-o-the-category-of-operators-of-a-simplicial-multicategory. -/
private theorem rc_cons : ∀ {k A Xs Xs' Y Ys} (ψ : (O.Mul Xs Y).obj k)
    (σ : Row (fun Xs Y ↦ (O.Mul Xs Y).obj k) Xs' Ys)
    (ρ : Row (fun Xs Y ↦ (O.Mul Xs Y).obj k) A (Xs ++ Xs')),
    cl (((Row.cons ψ σ).toRows ρ).map (O.comp k)) =
      ⟨((ρ.split Xs).1, Y), O.comp k (ρ.split Xs).2.2.1 ψ⟩ ::
        cl ((σ.toRows (ρ.split Xs).2.2.2.1).map (O.comp k)) := by
  intro k A Xs Xs' Y Ys ψ σ ρ
  dsimp only [Row.toRows]
  generalize ρ.split Xs = s
  obtain ⟨A₁, A₂, ρ₁, ρ₂, rfl⟩ := s
  exact cl_cons _ _

/-- Composing the empty row with a row gives no cells.
See more: Gepner–Haugseng, Enriched ∞-categories via non-symmetric ∞-operads, Definition 3.1.7.
Catalogue: ht-con-o-the-category-of-operators-of-a-simplicial-multicategory. -/
private theorem rc_nil : ∀ {k A} (ρ : Row (fun Xs Y ↦ (O.Mul Xs Y).obj k) A []),
    cl ((Row.toRows Row.nil ρ).map (O.comp k)) = [] := by
  intro k A ρ; cases ρ; exact cl_nil

/-- The cells of `σ ∘ ρ` depend only on the cells of `σ` and `ρ`.
See more: Gepner–Haugseng, Enriched ∞-categories via non-symmetric ∞-operads, Definition 3.1.7.
Catalogue: ht-con-o-the-category-of-operators-of-a-simplicial-multicategory. -/
private theorem rc_congr : ∀ {k A A' B B' C C'} (ρ : Row (fun Xs Y ↦ (O.Mul Xs Y).obj k) A B)
    (ρ' : Row (fun Xs Y ↦ (O.Mul Xs Y).obj k) A' B')
    (σ : Row (fun Xs Y ↦ (O.Mul Xs Y).obj k) B C)
    (σ' : Row (fun Xs Y ↦ (O.Mul Xs Y).obj k) B' C'), cl ρ = cl ρ' → cl σ = cl σ' →
    cl ((σ.toRows ρ).map (O.comp k)) = cl ((σ'.toRows ρ').map (O.comp k)) := by
  intro k A A' B B' C C' ρ ρ' σ σ' h h'
  have e₁ := (cl_src ρ).symm.trans ((congrArg _ h).trans (cl_src ρ'))
  have e₂ := (cl_src σ).symm.trans ((congrArg _ h').trans (cl_src σ'))
  have e₃ := (cl_tgt σ).symm.trans ((congrArg _ h').trans (cl_tgt σ'))
  subst e₁ e₂ e₃
  cases eq_of_heq (cl_inj ρ ρ' h); cases eq_of_heq (cl_inj σ σ' h'); rfl

/-- A composite in `O` depends only on the cells of the input row.
See more: Gepner–Haugseng, Enriched ∞-categories via non-symmetric ∞-operads, Definition 3.1.7.
Catalogue: ht-con-o-the-category-of-operators-of-a-simplicial-multicategory. -/
private theorem comp_congr : ∀ {k A A' B Z} (ρ : Row (fun Xs Y ↦ (O.Mul Xs Y).obj k) A B)
    (ρ' : Row (fun Xs Y ↦ (O.Mul Xs Y).obj k) A' B) (ω : (O.Mul B Z).obj k), cl ρ = cl ρ' →
    (⟨(A, Z), O.comp k ρ ω⟩ : Σ p : List O.Obj × O.Obj, (O.Mul p.1 p.2).obj k) =
      ⟨(A', Z), O.comp k ρ' ω⟩ := by
  intro k A A' B Z ρ ρ' ω h
  have e₁ := (cl_src ρ).symm.trans ((congrArg _ h).trans (cl_src ρ'))
  subst e₁; cases eq_of_heq (cl_inj ρ ρ' h); rfl

/-- The cells of the composite in `O^⊗`: the window of `g` cut out of the cells of `f`.
See more: Gepner–Haugseng, Enriched ∞-categories via non-symmetric ∞-operads, Definition 3.1.7.
Catalogue: ht-con-o-the-category-of-operators-of-a-simplicial-multicategory. -/
private theorem comp_cl : ∀ {k Xs Ys Zs} (f : O.operatorHom k Xs Ys) (g : O.operatorHom k Ys Zs),
    ∃ (A₀ A₂ A₃ : List O.Obj) (ρ₁ : Row (fun Xs Y ↦ (O.Mul Xs Y).obj k) A₀ g.1)
      (ρ₂ : Row (fun Xs Y ↦ (O.Mul Xs Y).obj k) A₂ g.2.1)
      (ρ₃ : Row (fun Xs Y ↦ (O.Mul Xs Y).obj k) A₃ g.2.2.1),
      cl f.2.2.2.1 = cl ρ₁ ++ cl ρ₂ ++ cl ρ₃ ∧ (O.operatorComp k f g).1 = f.1 ++ A₀ ∧
        cl (O.operatorComp k f g).2.2.2.1 = cl ((g.2.2.2.1.toRows ρ₂).map (O.comp k)) := by
  intro k Xs Ys Zs f g
  obtain ⟨p', m', q', σ, rfl⟩ := g
  obtain ⟨p, m, q, ρ, rfl⟩ := f
  unfold SimplicialMulticategory.Data.operatorComp
  dsimp only
  refine ⟨_, _, _, (Row.split p' (ρ.split (p' ++ m')).2.2.1).2.2.1,
    (Row.split p' (ρ.split (p' ++ m')).2.2.1).2.2.2.1,
    (ρ.split (p' ++ m')).2.2.2.1, ?_, rfl, rfl⟩
  rw [cl_split p', cl_split (p' ++ m')]

/-- A morphism of `O^⊗` is determined by `|pre|` and its cells.
See more: Gepner–Haugseng, Enriched ∞-categories via non-symmetric ∞-operads, Definition 3.1.7.
Catalogue: ht-con-o-the-category-of-operators-of-a-simplicial-multicategory. -/
private theorem hom_ext : ∀ {k Xs Ys} (x y : O.operatorHom k Xs Ys), x.1.length = y.1.length →
    cl x.2.2.2.1 = cl y.2.2.2.1 → x = y := by
  intro k Xs Ys x y e₁ e₃
  obtain ⟨p, m, q, ρ, h⟩ := x
  obtain ⟨p', m', q', ρ', h'⟩ := y
  dsimp only at e₁ e₃
  have em : m = m' := (cl_src ρ).symm.trans ((congrArg _ e₃).trans (cl_src ρ'))
  subst em
  have := List.append_inj (by simpa only [List.append_assoc] using h.trans h'.symm) e₁
  obtain ⟨rfl, hq⟩ := this
  cases List.append_cancel_left hq
  cases eq_of_heq (cl_inj ρ ρ' e₃)
  rfl

/-- The cells of `θ^* ρ` are the cells of `ρ` with `θ^*` applied.
See more: Gepner–Haugseng, Enriched ∞-categories via non-symmetric ∞-operads, Definition 3.1.7.
Catalogue: ht-con-o-the-category-of-operators-of-a-simplicial-multicategory. -/
private theorem cl_map : ∀ {k k' : SimplexCategoryᵒᵖ} (θ : k ⟶ k') {A B}
    (ρ : Row (fun Xs Y ↦ (O.Mul Xs Y).obj k) A B),
    cl (ρ.map fun ψ ↦ (O.Mul _ _).map θ ψ) =
      (cl ρ).map fun c ↦ ⟨c.1, (O.Mul _ _).map θ c.2⟩ := by
  intro k k' θ A B ρ
  induction ρ with
  | nil => exact cl_nil.trans (by rw [cl_nil]; rfl)
  | cons ψ ρ ih =>
    exact (cl_cons _ _).trans ((congrArg _ ih).trans (by rw [cl_cons]; rfl))

/-- The cells of the row of identities.
See more: Gepner–Haugseng, Enriched ∞-categories via non-symmetric ∞-operads, Definition 3.1.7.
Catalogue: ht-con-o-the-category-of-operators-of-a-simplicial-multicategory. -/
private theorem cl_ids : ∀ {k} (Ys : List O.Obj),
    cl (Row.ids (M := fun Xs Y ↦ (O.Mul Xs Y).obj k) (O.id k) Ys) =
      Ys.map fun Y ↦ ⟨([Y], Y), O.id k Y⟩ := by
  intro k Ys
  induction Ys with
  | nil => exact cl_nil
  | cons Y Ys ih => exact (cl_cons _ _).trans (congrArg _ ih)

/-- The cells of a concatenation of rows concatenate.
See more: Gepner–Haugseng, Enriched ∞-categories via non-symmetric ∞-operads, Definition 3.1.7.
Catalogue: ht-con-o-the-category-of-operators-of-a-simplicial-multicategory. -/
private theorem cl_append : ∀ {k A B A' B'} (ρ : Row (fun Xs Y ↦ (O.Mul Xs Y).obj k) A B)
    (ρ' : Row (fun Xs Y ↦ (O.Mul Xs Y).obj k) A' B'), cl (ρ.append ρ') = cl ρ ++ cl ρ' := by
  have cl_cast : ∀ {k A A' B B'} (ρ : Row (fun Xs Y ↦ (O.Mul Xs Y).obj k) A B)
      (h : Row (fun Xs Y ↦ (O.Mul Xs Y).obj k) A B =
        Row (fun Xs Y ↦ (O.Mul Xs Y).obj k) A' B'),
      A = A' → B = B' → cl (cast h ρ) = cl ρ := by
    intro k A A' B B' ρ h e e'; subst e e'; rfl
  intro k A B A' B' ρ ρ'
  induction ρ with
  | nil => rw [cl_nil]; rfl
  | cons ψ ρ ih =>
    rw [Row.append, cl_cast _ _ (List.append_assoc _ _ _).symm rfl, cl_cons, cl_cons, ih]
    rfl

/-- Cutting `ρ` into a row of rows over `σ` and flattening returns `ρ`.
See more: Gepner–Haugseng, Enriched ∞-categories via non-symmetric ∞-operads, Definition 3.1.7.
Catalogue: ht-con-o-the-category-of-operators-of-a-simplicial-multicategory. -/
private theorem ft : ∀ {k B C} (σ : Row (fun Xs Y ↦ (O.Mul Xs Y).obj k) B C) {A}
    (ρ : Row (fun Xs Y ↦ (O.Mul Xs Y).obj k) A B), (σ.toRows ρ).flatten = ρ := by
  have ft_cl : ∀ {k B C} (σ : Row (fun Xs Y ↦ (O.Mul Xs Y).obj k) B C) {A}
      (ρ : Row (fun Xs Y ↦ (O.Mul Xs Y).obj k) A B), cl (σ.toRows ρ).flatten = cl ρ := by
    intro k B C σ
    induction σ with
    | nil => intro A ρ; cases ρ; rfl
    | @cons Xs Xs' Y Ys ψ σ ih =>
      intro A ρ
      have e := cl_split Xs ρ
      dsimp only [Row.toRows]
      generalize ρ.split Xs = s at e ⊢
      obtain ⟨A₁, A₂, ρ₁, ρ₂, rfl⟩ := s
      exact (cl_append _ _).trans ((congrArg _ (ih ρ₂)).trans e)
  intro k B C σ A ρ; exact eq_of_heq (cl_inj _ _ (ft_cl σ ρ))

/-- The cut points of a row are the lengths of the sources of its first cells.
See more: Gepner–Haugseng, Enriched ∞-categories via non-symmetric ∞-operads, Definition 3.1.7.
Catalogue: ht-con-o-the-category-of-operators-of-a-simplicial-multicategory. -/
private theorem cut_eq : ∀ {k A B} (ρ : Row (fun Xs Y ↦ (O.Mul Xs Y).obj k) A B)
    (i : Fin (B.length + 1)), (ρ.cut i : ℕ) = (((cl ρ).take i).flatMap fun c ↦ c.1.1).length := by
  intro k A B ρ
  induction ρ with
  | nil => intro i; rw [cl_nil, List.take_nil]; rfl
  | @cons Xs Xs' Y Ys ψ ρ ih =>
    intro i
    induction i using Fin.cases with
    | zero => rw [cl_cons, Fin.val_zero, List.take_zero]; rfl
    | succ j =>
      show Xs.length + (ρ.cut j : ℕ) = _
      rw [cl_cons, Fin.val_succ, List.take_succ_cons, List.flatMap_cons, List.length_append,
        ← ih j]

/-- The first cut point of a row is `0`.
See more: Gepner–Haugseng, Enriched ∞-categories via non-symmetric ∞-operads, Definition 3.1.7.
Catalogue: ht-con-o-the-category-of-operators-of-a-simplicial-multicategory. -/
private theorem cut_zero {k : SimplexCategoryᵒᵖ} {A B : List O.Obj}
    (ρ : Row (fun Xs Y ↦ (O.Mul Xs Y).obj k) A B) : (ρ.cut 0 : ℕ) = 0 := by
  rw [cut_eq, Fin.val_zero, List.take_zero, List.flatMap_nil, List.length_nil]

/-- The first `i` cells of `σ ∘ ρ` have the sources of the first `σ.cut i` cells of `ρ`.
See more: Gepner–Haugseng, Enriched ∞-categories via non-symmetric ∞-operads, Definition 3.1.7.
Catalogue: ht-con-o-the-category-of-operators-of-a-simplicial-multicategory. -/
private theorem rc_take : ∀ {k B C} (σ : Row (fun Xs Y ↦ (O.Mul Xs Y).obj k) B C) {A}
    (ρ : Row (fun Xs Y ↦ (O.Mul Xs Y).obj k) A B) (i : Fin (C.length + 1)),
    ((cl ((σ.toRows ρ).map (O.comp k))).take i).flatMap (fun c ↦ c.1.1) =
      ((cl ρ).take (σ.cut i)).flatMap fun c ↦ c.1.1 := by
  intro k B C σ
  induction σ with
  | nil => intro A ρ i; cases ρ; rw [rc_nil, cl_nil, List.take_nil, List.take_nil]
  | @cons Xs Xs' Y Ys ψ σ ih =>
    intro A ρ i
    have e := cl_split Xs ρ
    have hr := rc_cons ψ σ ρ
    generalize ρ.split Xs = s at e hr
    obtain ⟨A₁, A₂, ρ₁, ρ₂, rfl⟩ := s
    dsimp only at e hr
    rw [hr, ← e]
    induction i using Fin.cases with
    | zero => rw [cut_zero, Fin.val_zero, List.take_zero, List.take_zero]
    | succ j =>
      have hc : ((Row.cons ψ σ).cut j.succ : ℕ) = (cl ρ₁).length + σ.cut j := by
        rw [cl_len]; rfl
      rw [Fin.val_succ, List.take_succ_cons, List.flatMap_cons, hc, List.take_length_add_append,
        List.flatMap_append, ih ρ₂ j, cl_src]

/-- The identity of `(X₁, …, Xₙ)` in `O^⊗` lies over `id_{[n]}`.
See more: Gepner–Haugseng, Enriched ∞-categories via non-symmetric ∞-operads, Definition 3.1.7.
Catalogue: ht-con-o-the-category-of-operators-of-a-simplicial-multicategory. -/
private theorem proj_operatorId (k : SimplexCategoryᵒᵖ) (Xs : List O.Obj) :
    O.operatorProj (O.operatorId k Xs) = 𝟙 _ := by
  have key : ∀ (Xs : List O.Obj) (i : Fin (Xs.length + 1)),
      ((Row.ids (M := fun Xs Y ↦ (O.Mul Xs Y).obj k) (O.id k) Xs).cut i : ℕ) = i := by
    intro Xs
    induction Xs with
    | nil => intro i; exact (Nat.lt_one_iff.mp i.isLt).symm ▸ rfl
    | cons X Xs ih =>
      intro i
      induction i using Fin.cases with
      | zero => rfl
      | succ j =>
        show 1 + ((Row.ids (M := fun Xs Y ↦ (O.Mul Xs Y).obj k) (O.id k) Xs).cut j : ℕ) = j + 1
        rw [ih j, Nat.add_comm]
  ext i : 3
  exact Fin.ext ((Nat.zero_add _).trans (key Xs i))

end Plumbing

variable (O : SimplicialMulticategory.{u, v})

/-- `θ^*` preserves the identities of `O^⊗` (naturality of `operatorId` in `[k]`).
See more: Gepner–Haugseng, Enriched ∞-categories via non-symmetric ∞-operads, Definition 3.1.7.
Catalogue: ht-con-o-the-category-of-operators-of-a-simplicial-multicategory. -/
private theorem operatorMap_operatorId {k k' : SimplexCategoryᵒᵖ} (θ : k ⟶ k')
    (Xs : List O.Obj) : O.operatorMap θ (O.operatorId k Xs) = O.operatorId k' Xs :=
  hom_ext _ _ rfl ((cl_map θ _).trans ((congrArg (List.map _) (cl_ids Xs)).trans
      ((List.map_map ..).trans ((List.map_congr_left fun Y _ ↦
        congrArg (Sigma.mk _) (O.map_id θ Y)).trans (cl_ids Xs).symm))))

/-- `θ^*` preserves composition in `O^⊗` (naturality of `operatorComp` in `[k]`).
See more: Gepner–Haugseng, Enriched ∞-categories via non-symmetric ∞-operads, Definition 3.1.7.
Catalogue: ht-con-o-the-category-of-operators-of-a-simplicial-multicategory. -/
private theorem operatorMap_operatorComp {k k' : SimplexCategoryᵒᵖ} (θ : k ⟶ k')
    {Xs Ys Zs : List O.Obj} (f : O.operatorHom k Xs Ys) (g : O.operatorHom k Ys Zs) :
    O.operatorMap θ (O.operatorComp k f g) =
      O.operatorComp k' (O.operatorMap θ f) (O.operatorMap θ g) := by
  have rc_map : ∀ {k k' : SimplexCategoryᵒᵖ} (θ : k ⟶ k') {B C}
      (σ : Row (fun Xs Y ↦ (O.Mul Xs Y).obj k) B C) {A}
      (ρ : Row (fun Xs Y ↦ (O.Mul Xs Y).obj k) A B),
      cl (((σ.map fun ψ ↦ (O.Mul _ _).map θ ψ).toRows
        (ρ.map fun ψ ↦ (O.Mul _ _).map θ ψ)).map (O.comp k')) =
        (cl ((σ.toRows ρ).map (O.comp k))).map fun c ↦ ⟨c.1, (O.Mul _ _).map θ c.2⟩ := by
    intro k k' θ B C σ
    induction σ with
    | nil => intro A ρ; cases ρ; exact (rc_nil _).trans (by rw [rc_nil]; rfl)
    | @cons Xs Xs' Y Ys ψ σ ih =>
      intro A ρ
      have hm := (cl_split Xs (ρ.map fun ψ ↦ (O.Mul _ _).map θ ψ)).trans ((cl_map θ ρ).trans
        (by rw [← cl_split Xs ρ, List.map_append, ← cl_map, ← cl_map]))
      obtain ⟨h₁, h₂⟩ := List.append_inj hm (by rw [cl_len, cl_len])
      show cl (((Row.cons _ (σ.map _)).toRows _).map _) = _
      rw [rc_cons, rc_cons, List.map_cons, comp_congr _ _ _ h₁, rc_congr _ _ _ _ h₂ rfl, ih]
      dsimp only
      rw [O.map_comp]
  obtain ⟨p, m, q, ρ, hf⟩ := f
  obtain ⟨p', m', q', σ, hg⟩ := g
  obtain ⟨A₀, A₂, A₃, ρ₁, ρ₂, ρ₃, hρ, h₁, h₂⟩ :=
    comp_cl ⟨p, m, q, ρ, hf⟩ ⟨p', m', q', σ, hg⟩
  obtain ⟨B₀, B₂, B₃, π₁, π₂, π₃, hπ, h₁', h₂'⟩ :=
    comp_cl ⟨p, m, q, ρ.map fun ψ ↦ (O.Mul _ _).map θ ψ, hf⟩
      ⟨p', m', q', σ.map fun ψ ↦ (O.Mul _ _).map θ ψ, hg⟩
  dsimp only at hρ h₁ h₂ hπ h₁' h₂'
  have hm : cl (ρ.map fun ψ ↦ (O.Mul _ _).map θ ψ) =
      cl (ρ₁.map fun ψ ↦ (O.Mul _ _).map θ ψ) ++ cl (ρ₂.map fun ψ ↦ (O.Mul _ _).map θ ψ) ++
        cl (ρ₃.map fun ψ ↦ (O.Mul _ _).map θ ψ) := by
    rw [cl_map θ ρ, hρ, List.map_append, List.map_append, cl_map θ ρ₁, cl_map θ ρ₂,
      cl_map θ ρ₃]
  obtain ⟨e, -⟩ := List.append_inj (hπ.symm.trans hm)
    (by simp only [List.length_append, cl_len])
  obtain ⟨e₁, e₂⟩ := List.append_inj e (by simp only [cl_len])
  have hB : B₀ = A₀ := (cl_src π₁).symm.trans ((congrArg _ e₁).trans (cl_src _))
  have key : O.operatorMap θ (O.operatorComp k ⟨p, m, q, ρ, hf⟩ ⟨p', m', q', σ, hg⟩) =
      O.operatorComp k' ⟨p, m, q, ρ.map fun ψ ↦ (O.Mul _ _).map θ ψ, hf⟩
        ⟨p', m', q', σ.map fun ψ ↦ (O.Mul _ _).map θ ψ, hg⟩ := by
    refine hom_ext _ _ ?_ ?_
    · show (O.operatorComp k _ _).1.length = _
      rw [h₁, h₁', hB]
    · show cl ((O.operatorComp k _ _).2.2.2.1.map fun ψ ↦ (O.Mul _ _).map θ ψ) = _
      exact (cl_map θ _).trans ((congrArg _ h₂).trans ((rc_map θ _ _).symm.trans
        ((rc_congr _ _ _ _ e₂ rfl).symm.trans h₂'.symm)))
  exact key

/-- The left unit law of `O^⊗`: `operatorId ≫ f = f`.
See more: Gepner–Haugseng, Enriched ∞-categories via non-symmetric ∞-operads, Definition 3.1.7.
Catalogue: ht-con-o-the-category-of-operators-of-a-simplicial-multicategory. -/
private theorem operatorComp_id_left (k : SimplexCategoryᵒᵖ) {Xs Ys : List O.Obj}
    (f : O.operatorHom k Xs Ys) : O.operatorComp k (O.operatorId k Xs) f = f := by
  have rc_idsL : ∀ {k B C} (σ : Row (fun Xs Y ↦ (O.Mul Xs Y).obj k) B C) {A}
      (ρ : Row (fun Xs Y ↦ (O.Mul Xs Y).obj k) A B),
      cl ρ = cl (Row.ids (M := fun Xs Y ↦ (O.Mul Xs Y).obj k) (O.id k) B) →
        cl ((σ.toRows ρ).map (O.comp k)) = cl σ := by
    intro k B C σ
    induction σ with
    | nil => intro A ρ _; cases ρ; exact (rc_nil _).trans cl_nil.symm
    | @cons Xs Xs' Y Ys ψ σ ih =>
      intro A ρ h
      rw [cl_ids, List.map_append, ← cl_ids, ← cl_ids] at h
      obtain ⟨h₁, h₂⟩ := List.append_inj ((cl_split Xs ρ).trans h) (by rw [cl_len, cl_len])
      rw [rc_cons, comp_congr _ _ ψ h₁, O.ids_comp, ih _ h₂, cl_cons]
  obtain ⟨p', m', q', σ, rfl⟩ := f
  obtain ⟨A₀, A₂, A₃, ρ₁, ρ₂, ρ₃, hρ, h₁, h₂⟩ :=
    comp_cl (O.operatorId k (p' ++ m' ++ q')) ⟨p', m', q', σ, rfl⟩
  have hi : cl (Row.ids (M := fun Xs Y ↦ (O.Mul Xs Y).obj k) (O.id k) (p' ++ m' ++ q')) =
      cl (Row.ids (M := fun Xs Y ↦ (O.Mul Xs Y).obj k) (O.id k) p') ++
        cl (Row.ids (M := fun Xs Y ↦ (O.Mul Xs Y).obj k) (O.id k) m') ++
          cl (Row.ids (M := fun Xs Y ↦ (O.Mul Xs Y).obj k) (O.id k) q') := by
    rw [cl_ids, cl_ids, cl_ids, cl_ids, List.map_append, List.map_append]
  obtain ⟨e, -⟩ := List.append_inj (hρ.symm.trans hi) (by simp only [List.length_append, cl_len])
  obtain ⟨e₁, e₂⟩ := List.append_inj e (by simp only [cl_len])
  refine hom_ext _ _ ?_ ?_
  · rw [h₁, ← cl_src ρ₁, e₁, cl_src]; rfl
  · exact h₂.trans (rc_idsL _ _ e₂)

/-- The right unit law of `O^⊗`: `f ≫ operatorId = f`.
See more: Gepner–Haugseng, Enriched ∞-categories via non-symmetric ∞-operads, Definition 3.1.7.
Catalogue: ht-con-o-the-category-of-operators-of-a-simplicial-multicategory. -/
private theorem operatorComp_id_right (k : SimplexCategoryᵒᵖ) {Xs Ys : List O.Obj}
    (f : O.operatorHom k Xs Ys) : O.operatorComp k f (O.operatorId k Ys) = f := by
  have rc_idsR : ∀ {k A B} (ρ : Row (fun Xs Y ↦ (O.Mul Xs Y).obj k) A B),
      cl (((Row.ids (M := fun Xs Y ↦ (O.Mul Xs Y).obj k) (O.id k) B).toRows ρ).map
        (O.comp k)) = cl ρ := by
    intro k A B ρ
    induction ρ with
    | nil => exact (rc_nil Row.nil).trans cl_nil.symm
    | @cons Xs Xs' Y Ys ψ ρ ih =>
      obtain ⟨h₁, h₂⟩ := List.append_inj ((cl_split [Y] (Row.cons ψ ρ)).trans
        (show cl (Row.cons ψ ρ) = cl (Row.cons (Xs' := []) (Ys := []) ψ Row.nil) ++ cl ρ by
          rw [cl_cons, cl_cons, cl_nil]; rfl)) (by rw [cl_len, cl_len])
      rw [Row.ids, rc_cons, comp_congr _ _ _ h₁, rc_congr _ _ _ _ h₂ rfl, ih, cl_cons]
      exact congrArg (· :: cl ρ) (Sigma.ext (by simp only [List.append_nil]) (O.comp_id k ψ))
  obtain ⟨p, m, q, ρ, hf⟩ := f
  obtain ⟨A₀, A₂, A₃, ρ₁, ρ₂, ρ₃, hρ, h₁, h₂⟩ := comp_cl ⟨p, m, q, ρ, hf⟩ (O.operatorId k Ys)
  have l₁ : cl ρ₁ = [] := List.eq_nil_of_length_eq_zero (cl_len ρ₁)
  have l₃ : cl ρ₃ = [] := List.eq_nil_of_length_eq_zero (cl_len ρ₃)
  dsimp only at hρ h₁
  rw [l₁, l₃, List.nil_append, List.append_nil] at hρ
  refine hom_ext _ _ ?_ ((h₂.trans (rc_congr ρ₂ ρ _
    (Row.ids (M := fun Xs Y ↦ (O.Mul Xs Y).obj k) (O.id k) Ys) hρ.symm rfl)).trans (rc_idsR ρ))
  rw [h₁, ← cl_src ρ₁, l₁, List.flatMap_nil, List.append_nil]

/-- Associativity of composition in `O^⊗`.
See more: Gepner–Haugseng, Enriched ∞-categories via non-symmetric ∞-operads, Definition 3.1.7.
Catalogue: ht-con-o-the-category-of-operators-of-a-simplicial-multicategory. -/
private theorem operatorComp_assoc' (k : SimplexCategoryᵒᵖ) {Ws Xs Ys Zs : List O.Obj}
    (f : O.operatorHom k Ws Xs) (g : O.operatorHom k Xs Ys) (h : O.operatorHom k Ys Zs) :
    O.operatorComp k (O.operatorComp k f g) h = O.operatorComp k f (O.operatorComp k g h) := by
  have ra : ∀ {k B₁ C₁} (σ₁ : Row (fun Xs Y ↦ (O.Mul Xs Y).obj k) B₁ C₁) {A A₁ A₂ B B₂ C C₂}
      (σ₂ : Row (fun Xs Y ↦ (O.Mul Xs Y).obj k) B₂ C₂)
      (σ : Row (fun Xs Y ↦ (O.Mul Xs Y).obj k) B C)
      (ρ₁ : Row (fun Xs Y ↦ (O.Mul Xs Y).obj k) A₁ B₁)
      (ρ₂ : Row (fun Xs Y ↦ (O.Mul Xs Y).obj k) A₂ B₂)
      (ρ : Row (fun Xs Y ↦ (O.Mul Xs Y).obj k) A B), cl σ = cl σ₁ ++ cl σ₂ →
      cl ρ = cl ρ₁ ++ cl ρ₂ → cl ((σ.toRows ρ).map (O.comp k)) =
        cl ((σ₁.toRows ρ₁).map (O.comp k)) ++ cl ((σ₂.toRows ρ₂).map (O.comp k)) := by
    intro k B₁ C₁ σ₁
    induction σ₁ with
    | nil =>
      intro A A₁ A₂ B B₂ C C₂ σ₂ σ ρ₁ ρ₂ ρ hσ hρ
      cases ρ₁
      rw [cl_nil, List.nil_append] at hσ hρ
      rw [rc_nil, List.nil_append]
      exact rc_congr _ _ _ _ hρ hσ
    | @cons Xs Xs' Y Ys ψ σ₁ ih =>
      intro A A₁ A₂ B B₂ C C₂ σ₂ σ ρ₁ ρ₂ ρ hσ hρ
      cases σ with
      | nil =>
        rw [cl_nil, cl_cons, List.cons_append] at hσ
        exact absurd hσ (List.cons_ne_nil _ _).symm
      | @cons Xs₀ Xs₀' Y₀ Ys₀ ψ' σ =>
        rw [cl_cons, cl_cons, List.cons_append, List.cons.injEq, Sigma.mk.inj_iff,
          Prod.mk.injEq] at hσ
        obtain ⟨⟨⟨e₁, e₂⟩, hψ⟩, hσ⟩ := hσ
        subst Xs₀ Y₀
        have e₃ := eq_of_heq hψ
        subst ψ'
        obtain ⟨h₁, h₂⟩ := List.append_inj ((cl_split Xs ρ).trans
          (hρ.trans (by rw [← cl_split Xs ρ₁, List.append_assoc] : cl ρ₁ ++ cl ρ₂ =
            cl (ρ₁.split Xs).2.2.1 ++ (cl (ρ₁.split Xs).2.2.2.1 ++ cl ρ₂))))
          (by rw [cl_len, cl_len])
        rw [rc_cons, rc_cons, List.cons_append, comp_congr _ _ ψ h₁, ih σ₂ σ _ ρ₂ _ hσ h₂]
  have rca : ∀ {k C D} (τ : Row (fun Xs Y ↦ (O.Mul Xs Y).obj k) C D) {A B}
      (ρ : Row (fun Xs Y ↦ (O.Mul Xs Y).obj k) A B)
      (σ : Row (fun Xs Y ↦ (O.Mul Xs Y).obj k) B C),
      cl ((τ.toRows ((σ.toRows ρ).map (O.comp k))).map (O.comp k)) =
        cl ((((τ.toRows σ).map (O.comp k)).toRows ρ).map (O.comp k)) := by
    intro k C D τ
    induction τ with
    | nil => intro A B ρ σ; cases σ; cases ρ; exact (rc_nil _).trans (rc_nil _).symm
    | @cons Xs Xs' Z Zs ω τ ih =>
      intro A B ρ σ
      have hu := cl_split Xs σ
      have hr := rc_cons ω τ σ
      generalize σ.split Xs = u at hu hr
      obtain ⟨B₁, B₂, σ₁, σ₂, rfl⟩ := u
      dsimp only at hu hr
      have hv := cl_split B₁ ρ
      rw [rc_congr ρ ρ _ (Row.cons (O.comp k σ₁ ω) ((τ.toRows σ₂).map (O.comp k))) rfl
        (hr.trans (cl_cons _ _).symm), rc_cons, rc_cons]
      obtain ⟨h₁, h₂⟩ := List.append_inj ((cl_split Xs _).trans
        (ra σ₁ σ₂ σ _ _ ρ hu.symm hv.symm)) (by rw [cl_len, cl_len])
      rw [comp_congr _ _ ω h₁, ← O.assoc, ft, rc_congr _ _ τ τ h₂ rfl, ih]
  obtain ⟨A₀, A₂, A₃, ρ₁, ρ₂, ρ₃, hρ, hx₁, hx₂⟩ := comp_cl f g
  obtain ⟨C₀, C₂, C₃, σ₁, σ₂, σ₃, hσ, hy₁, hy₂⟩ := comp_cl g h
  obtain ⟨B₀, B₂, B₃, χ₁, χ₂, χ₃, hχ, hl₁, hl₂⟩ := comp_cl (O.operatorComp k f g) h
  obtain ⟨D₀, D₂, D₃, ρ₁', ρ₂', ρ₃', hρ', hr₁, hr₂⟩ := comp_cl f (O.operatorComp k g h)
  have hm : g.2.1 = C₀ ++ C₂ ++ C₃ := by
    rw [← cl_src g.2.2.2.1, hσ, List.flatMap_append, List.flatMap_append, cl_src, cl_src,
      cl_src]
  obtain ⟨P₁₂, P₃, π₁₂, π₃, hπ⟩ := decomp ρ₂ _ _ hm
  obtain ⟨P₁, P₂, π₁, π₂, hπ'⟩ := decomp π₁₂ _ _ rfl
  have hrc : cl ((g.2.2.2.1.toRows ρ₂).map (O.comp k)) =
      cl ((σ₁.toRows π₁).map (O.comp k)) ++ cl ((σ₂.toRows π₂).map (O.comp k)) ++
        cl ((σ₃.toRows π₃).map (O.comp k)) := by
    rw [ra (σ₁.append σ₂) σ₃ g.2.2.2.1 (π₁.append π₂) π₃ ρ₂ (by rw [hσ, cl_append])
      (by rw [hπ, hπ', cl_append]), ra σ₁ σ₂ (σ₁.append σ₂) π₁ π₂ (π₁.append π₂) (cl_append _ _)
      (cl_append _ _)]
  obtain ⟨e, -⟩ := List.append_inj (hχ.symm.trans (hx₂.trans hrc))
    (by simp only [List.length_append, cl_len])
  obtain ⟨e₁, e₂⟩ := List.append_inj e (by simp only [cl_len])
  have hym : (O.operatorComp k g h).2.1 = C₂ :=
    (cl_src _).symm.trans ((congrArg _ hy₂).trans (cl_src _))
  have hR : cl f.2.2.2.1 = (cl ρ₁ ++ cl π₁) ++ (cl π₂ ++ (cl π₃ ++ cl ρ₃)) := by
    rw [hρ, hπ, hπ']; simp only [List.append_assoc]
  obtain ⟨e₁', e'⟩ := List.append_inj ((by rw [hρ', List.append_assoc] :
    cl f.2.2.2.1 = cl ρ₁' ++ (cl ρ₂' ++ cl ρ₃')).symm.trans hR)
    (by rw [cl_len, hy₁, List.length_append, List.length_append, cl_len, cl_len])
  obtain ⟨e₂', -⟩ := List.append_inj e' (by rw [cl_len, cl_len, hym])
  have hB : B₀ = P₁ := (cl_src χ₁).symm.trans ((congrArg _ e₁).trans (cl_src _))
  have hD : D₀ = A₀ ++ P₁ := (cl_src ρ₁').symm.trans ((congrArg _ e₁').trans
    (by rw [List.flatMap_append, cl_src, cl_src]))
  refine hom_ext _ _ ?_ ?_
  · rw [hl₁, hx₁, hr₁, hB, hD, List.append_assoc]
  · rw [hl₂, hr₂, rc_congr χ₂ _ h.2.2.2.1 h.2.2.2.1 e₂ rfl]
    exact (rca _ _ _).trans (rc_congr _ _ _ _ e₂' hy₂).symm

/-- `O^⊗` is a simplicial category: homs `operatorSSet`, identities `operatorId` and composition
`operatorComp`, natural in `[k]`, unital and associative (from the laws of `O`).
See more: Gepner–Haugseng, Enriched ∞-categories via non-symmetric ∞-operads, Definition 3.1.7.
Catalogue: ht-con-o-the-category-of-operators-of-a-simplicial-multicategory. -/
instance : EnrichedCategory SSet.{max u v} (OperatorCategory O) where
  Hom Xs Ys := O.operatorSSet Xs Ys
  id Xs :=
    { app k := ↾fun _ ↦ O.operatorId k Xs
      naturality k k' θ := by
        ext
        exact (operatorMap_operatorId O θ Xs).symm }
  comp Xs Ys Zs :=
    { app k := ↾fun p ↦ O.operatorComp k p.1 p.2
      naturality k k' θ := by
        ext ⟨f, g⟩
        exact (operatorMap_operatorComp O θ f g).symm }
  id_comp Xs Ys := by
    ext k f
    exact operatorComp_id_left O k f
  comp_id Xs Ys := by
    ext k f
    exact operatorComp_id_right O k f
  assoc Ws Xs Ys Zs := by
    ext k ⟨f, g, h⟩
    exact operatorComp_assoc' O k f g h

/-- The projection to `Δᵒᵖ` respects composition: `f ≫ g` lies over `φ_f ∘ φ_g`.
See more: Gepner–Haugseng, Enriched ∞-categories via non-symmetric ∞-operads, Definition 3.1.7.
Catalogue: ht-con-o-the-category-of-operators-of-a-simplicial-multicategory. -/
private theorem operatorProj_operatorComp (k : SimplexCategoryᵒᵖ) {Xs Ys Zs : List O.Obj}
    (f : O.operatorHom k Xs Ys) (g : O.operatorHom k Ys Zs) :
    O.operatorProj (O.operatorComp k f g) = O.operatorProj g ≫ O.operatorProj f := by
  obtain ⟨A₀, A₂, A₃, ρ₁, ρ₂, ρ₃, hρ, h₁, h₂⟩ := comp_cl f g
  ext i : 3
  refine Fin.ext ?_
  show (O.operatorComp k f g).1.length + ((O.operatorComp k f g).2.2.2.1.cut i : ℕ) =
    f.1.length + (f.2.2.2.1.cut ⟨g.1.length + g.2.2.2.1.cut i, _⟩ : ℕ)
  have hc : ((g.2.2.2.1.cut i : ℕ)) ≤ (cl ρ₂).length := by
    rw [cl_len]; exact Nat.lt_succ_iff.mp (g.2.2.2.1.cut i).isLt
  rw [cut_eq, cut_eq, h₂, rc_take, hρ, h₁]
  dsimp only
  generalize ((g.2.2.2.1.cut i : ℕ)) = c at hc ⊢
  rw [← cl_len ρ₁, List.append_assoc (cl ρ₁), List.take_length_add_append,
    List.take_append_of_le_length hc, List.flatMap_append, cl_src, List.length_append,
    List.length_append, Nat.add_assoc]

/-- The projection `O^⊗ → Δᵒᵖ` at level `k`, the functor on the level category `(O^⊗)_k` sending
`(X₁, …, Xₙ)` to `[n]` and a morphism over `φ : [m] → [n]` to `φ`.
See more: Gepner–Haugseng, Enriched ∞-categories via non-symmetric ∞-operads, Definition 3.1.7.
Catalogue: ht-con-o-the-category-of-operators-of-a-simplicial-multicategory. -/
def operatorProjFunctor (k : SimplexCategoryᵒᵖ) :
    SimplicialCategory.EnrichedLevel (OperatorCategory O) k ⥤ SimplexCategoryᵒᵖ where
  obj Xs := op ⦋List.length (show List O.Obj from Xs)⦌
  map f := (O.operatorProj f).op
  map_id Xs := congrArg Quiver.Hom.op (proj_operatorId k Xs)
  map_comp f g := congrArg Quiver.Hom.op (operatorProj_operatorComp O k f g)

end SimplicialMulticategory

namespace SimplicialCategory

variable (C : Type u) [EnrichedCategory SSet.{v} C]

/-- `Chain C k s Xs t = C(s, x₀) × C(y₁, x₁) × ⋯ × C(yₙ, t)` in `C_k`, for `Xs = ((x₀, y₁), …)`.
See more: Gepner–Haugseng, Enriched ∞-categories via non-symmetric ∞-operads, Definition 4.2.4.
Catalogue: ht-def-simplicial-multicategory-oc-associated-to-a-simplicial-categ. -/
def Chain (k : SimplexCategoryᵒᵖ) : C → List (C × C) → C → Type v
  | s, [], t => (show EnrichedLevel C k from s) ⟶ (show EnrichedLevel C k from t)
  | s, p :: Xs, t => ((show EnrichedLevel C k from s) ⟶ (show EnrichedLevel C k from p.1)) ×
      Chain k p.2 Xs t

variable {C}

/-- An object of `C` viewed in the level category `C_k` (so that `⟶` is the level hom).
See more: Gepner–Haugseng, Enriched ∞-categories via non-symmetric ∞-operads, Definition 4.2.4.
Catalogue: ht-def-simplicial-multicategory-oc-associated-to-a-simplicial-categ. -/
abbrev lv (k : SimplexCategoryᵒᵖ) (x : C) : EnrichedLevel C k := x

/-- The simplicial operator `θ` on chains, factorwise.
See more: Gepner–Haugseng, Enriched ∞-categories via non-symmetric ∞-operads, Definition 4.2.4.
Catalogue: ht-def-simplicial-multicategory-oc-associated-to-a-simplicial-categ. -/
def Chain.map {k k' : SimplexCategoryᵒᵖ} (θ : k ⟶ k') :
    ∀ {s : C} {Xs : List (C × C)} {t : C}, Chain C k s Xs t → Chain C k' s Xs t
  | _, [], _, f => (levelMap C θ).map f
  | _, _ :: _, _, f =>
    _root_.Prod.mk ((levelMap C θ).map (_root_.Prod.fst f)) (Chain.map θ (_root_.Prod.snd f))

/-- Precomposing the first factor of a chain with `g`.
See more: Gepner–Haugseng, Enriched ∞-categories via non-symmetric ∞-operads, Definition 4.2.4.
Catalogue: ht-def-simplicial-multicategory-oc-associated-to-a-simplicial-categ. -/
def Chain.precomp {k : SimplexCategoryᵒᵖ} {s s' : C} (g : lv k s ⟶ lv k s') :
    ∀ {Xs : List (C × C)} {t : C}, Chain C k s' Xs t → Chain C k s Xs t
  | [], _, f => g ≫ f
  | _ :: _, _, f => _root_.Prod.mk (g ≫ _root_.Prod.fst f) (_root_.Prod.snd f)

/-- Splicing chains `s ⇝ b` and `b ⇝ t`: the last factor of the first meets the first of the
second.
See more: Gepner–Haugseng, Enriched ∞-categories via non-symmetric ∞-operads, Definition 4.2.4.
Catalogue: ht-def-simplicial-multicategory-oc-associated-to-a-simplicial-categ. -/
def Chain.append {k : SimplexCategoryᵒᵖ} : ∀ {s b t : C} {Xs Ys : List (C × C)},
    Chain C k s Xs b → Chain C k b Ys t → Chain C k s (Xs ++ Ys) t
  | _, _, _, [], _, f, r => Chain.precomp f r
  | _, _, _, _ :: _, _, f, r =>
    _root_.Prod.mk (_root_.Prod.fst f) (Chain.append (_root_.Prod.snd f) r)

variable (C) in
/-- The simplicial set of chains `OC((x₀, y₁), …, (xₙ₋₁, yₙ); (s, t))`.
See more: Gepner–Haugseng, Enriched ∞-categories via non-symmetric ∞-operads, Definition 4.2.4.
Catalogue: ht-def-simplicial-multicategory-oc-associated-to-a-simplicial-categ. -/
def chainSSet (s : C) (Xs : List (C × C)) (t : C) : SSet.{v} where
  obj k := Chain C k s Xs t
  map θ := ↾Chain.map θ
  map_id k := by
    have key : ∀ (s : C) (Xs : List (C × C)) (t : C) (f : Chain C k s Xs t),
        Chain.map (𝟙 k) f = f := by
      intro s Xs t f
      induction Xs generalizing s with
      | nil =>
        exact ConcreteCategory.congr_hom ((EnrichedCategory.Hom (V := SSet.{v}) s t).map_id k) f
      | cons p Xs ih =>
        exact _root_.Prod.ext
          (Functor.map_id_apply (EnrichedCategory.Hom (V := SSet.{v}) s p.1) k _)
          (ih p.2 (_root_.Prod.snd f))
    ext f; exact key s Xs t f
  map_comp θ θ' := by
    have key : ∀ (s : C) (Xs : List (C × C)) (t : C) (f : Chain C _ s Xs t),
        Chain.map (θ ≫ θ') f = Chain.map θ' (Chain.map θ f) := by
      intro s Xs t f
      induction Xs generalizing s with
      | nil =>
        exact ConcreteCategory.congr_hom
          ((EnrichedCategory.Hom (V := SSet.{v}) s t).map_comp θ θ') f
      | cons p Xs ih =>
        exact _root_.Prod.ext
          (Functor.map_comp_apply (EnrichedCategory.Hom (V := SSet.{v}) s p.1) θ θ' _)
          (ih p.2 (_root_.Prod.snd f))
    ext f; exact key s Xs t f

/-- Composition in `O_C` on `k`-simplices: each input chain, precomposed with the factor of `ω`
before its slot, is spliced in.
See more: Gepner–Haugseng, Enriched ∞-categories via non-symmetric ∞-operads, Definition 4.2.4.
Catalogue: ht-def-simplicial-multicategory-oc-associated-to-a-simplicial-categ. -/
def chainComp (k : SimplexCategoryᵒᵖ) : ∀ {Xs Ys : List (C × C)} {Z : C × C},
    Row (fun Xs Y ↦ Chain C k Y.1 Xs Y.2) Xs Ys → Chain C k Z.1 Ys Z.2 → Chain C k Z.1 Xs Z.2
  | _, _, _, .nil, ω => ω
  | _, _, _, .cons ψ ρ, ω =>
    Chain.append (Chain.precomp (_root_.Prod.fst ω) ψ)
      (chainComp k (Z := (_, _)) ρ (_root_.Prod.snd ω))

variable (C) in
/-- The simplicial multicategory `O_C` (its operations): objects `ob C × ob C`, multimorphisms
`OC((x₀,y₁),…,(xₙ₋₁,yₙ);(y₀,xₙ)) = C(y₀,x₀) × ⋯ × C(yₙ,xₙ)`, composition from that of `C`.
See more: Gepner–Haugseng, Enriched ∞-categories via non-symmetric ∞-operads, Definition 4.2.4.
Catalogue: ht-def-simplicial-multicategory-oc-associated-to-a-simplicial-categ. -/
def multicategory : SimplicialMulticategory.Data where
  Obj := C × C
  Mul Xs Y := chainSSet C Y.1 Xs Y.2
  id _ _ := _root_.Prod.mk (𝟙 _) (𝟙 _)
  comp k := chainComp k

variable (C) in
/-- Gepner–Haugseng's simplicial multicategory `O_C` of a simplicial category `C`: the operations
`multicategory C` with their laws (operators act factorwise, composition splices chains).
See more: Gepner–Haugseng, Enriched ∞-categories via non-symmetric ∞-operads, Definition 4.2.4.
Catalogue: ht-def-simplicial-multicategory-oc-associated-to-a-simplicial-categ. -/
def simplicialMulticategory : SimplicialMulticategory.{u, v} where
  toData := multicategory C
  map_id θ _ := _root_.Prod.ext ((levelMap C θ).map_id _) ((levelMap C θ).map_id _)
  map_comp θ _ _ _ ρ ω := by
    have map_precomp : ∀ {s s' : C} (g : lv _ s ⟶ lv _ s') {Xs : List (C × C)} {t : C}
        (f : Chain C _ s' Xs t), Chain.map θ (Chain.precomp g f) =
          Chain.precomp (C := C) ((levelMap C θ).map g) (Chain.map θ f) := by
      intro s s' g Xs t f
      cases Xs with
      | nil => exact (levelMap C θ).map_comp g f
      | cons _ _ => exact _root_.Prod.ext ((levelMap C θ).map_comp _ _) rfl
    have map_append : ∀ {s b t : C} {Xs Ys : List (C × C)} (f : Chain C _ s Xs b)
        (r : Chain C _ b Ys t),
          Chain.map θ (Chain.append f r) = Chain.append (Chain.map θ f) (Chain.map θ r) := by
      intro s b t Xs Ys f r
      induction Xs generalizing s with
      | nil => exact map_precomp f r
      | cons _ _ ih => exact _root_.Prod.ext rfl (ih f.2)
    have key : ∀ {Xs Ys : List (C × C)} {Z : C × C}
        (ρ : Row (fun Xs Y ↦ Chain C _ Y.1 Xs Y.2) Xs Ys) (ω : Chain C _ Z.1 Ys Z.2),
          Chain.map θ (chainComp _ ρ ω) =
            chainComp _ (ρ.map fun ψ ↦ Chain.map θ ψ) (Chain.map θ ω) := by
      intro Xs Ys Z ρ ω
      induction ρ generalizing Z with
      | nil => rfl
      | cons ψ ρ ih =>
        show Chain.map θ (Chain.append (Chain.precomp ω.1 ψ) (chainComp _ (Z := (_, _)) ρ ω.2)) =
          Chain.append (Chain.precomp (C := C) ((levelMap C θ).map ω.1) (Chain.map θ ψ))
            (chainComp _ (Z := (_, _)) (ρ.map fun ψ ↦ Chain.map θ ψ) (Chain.map θ ω.2))
        rw [map_append, map_precomp]
        exact congrArg (Chain.append _) (ih (Z := (_, _)) ω.2)
    exact key ρ ω
  ids_comp k Ys _ ω := by
    have precomp_id : ∀ {s : C} {Xs : List (C × C)} {t : C} (f : Chain C k s Xs t),
        Chain.precomp (𝟙 (lv k s)) f = f := by
      intro s Xs t f
      cases Xs with
      | nil => exact Category.id_comp (obj := EnrichedLevel C k) f
      | cons _ _ => exact _root_.Prod.ext (Category.id_comp _) rfl
    have key : ∀ (Ys : List (C × C)) {Z : C × C} (ω : Chain C k Z.1 Ys Z.2),
        chainComp k (Row.ids (fun X ↦ _root_.Prod.mk (𝟙 (lv k X.1)) (𝟙 (lv k X.2))) Ys) ω =
          ω := by
      intro Ys
      induction Ys with
      | nil => intro _ _; rfl
      | cons Y Ys ih =>
        intro Z ω
        exact _root_.Prod.ext (Category.comp_id _)
          ((precomp_id _).trans (ih (Z := (Y.2, Z.2)) ω.2))
    exact key Ys ω
  comp_id k _ _ ψ := by
    have precomp_id : ∀ {s : C} {Xs : List (C × C)} {t : C} (f : Chain C k s Xs t),
        Chain.precomp (𝟙 (lv k s)) f = f := by
      intro s Xs t f
      cases Xs with
      | nil => exact Category.id_comp (obj := EnrichedLevel C k) f
      | cons _ _ => exact _root_.Prod.ext (Category.id_comp _) rfl
    have cons_heq : ∀ {s t : C} {p : C × C} {Xs Xs' : List (C × C)} (_ : Xs = Xs')
        (a : lv k s ⟶ lv k p.1) {x : Chain C k p.2 Xs t} {y : Chain C k p.2 Xs' t}
        (_ : HEq x y), HEq (show Chain C k s (p :: Xs) t from (a, x))
          (show Chain C k s (p :: Xs') t from (a, y)) := by
      intro s t p Xs Xs' h a x y hxy
      subst h; cases eq_of_heq hxy; rfl
    have append_id : ∀ {b : C} {Xs : List (C × C)} {s : C} (f : Chain C k s Xs b),
        HEq (Chain.append (Ys := []) (t := b) f (show Chain C k b [] b from 𝟙 (lv k b))) f := by
      intro b Xs
      induction Xs with
      | nil => intro s f; exact heq_of_eq (Category.comp_id (obj := EnrichedLevel C k) f)
      | cons _ Xs ih => intro s f; exact cons_heq (List.append_nil Xs) f.1 (ih f.2)
    exact HEq.trans (heq_of_eq (congrArg (Chain.append · _) (precomp_id ψ))) (append_id ψ)
  assoc k _ _ _ _ σ τ ω := by
    have precomp_comp : ∀ {s s' s'' : C} (g : lv k s ⟶ lv k s') (h : lv k s' ⟶ lv k s'')
        {Xs : List (C × C)} {t : C} (f : Chain C k s'' Xs t),
          Chain.precomp (g ≫ h) f = Chain.precomp g (Chain.precomp h f) := by
      intro s s' s'' g h Xs t f
      cases Xs with
      | nil => exact Category.assoc (obj := EnrichedLevel C k) g h f
      | cons _ _ => exact _root_.Prod.ext (Category.assoc _ _ _) rfl
    have append_precomp : ∀ {s s' b t : C} (g : lv k s ⟶ lv k s') {Xs Ys : List (C × C)}
        (f : Chain C k s' Xs b) (r : Chain C k b Ys t),
          Chain.append (Chain.precomp g f) r = Chain.precomp g (Chain.append f r) := by
      intro s s' b t g Xs Ys f r
      cases Xs with
      | nil => exact precomp_comp g f r
      | cons _ _ => rfl
    have cons_heq : ∀ {s t : C} {p : C × C} {Xs Xs' : List (C × C)} (_ : Xs = Xs')
        (a : lv k s ⟶ lv k p.1) {x : Chain C k p.2 Xs t} {y : Chain C k p.2 Xs' t}
        (_ : HEq x y), HEq (show Chain C k s (p :: Xs) t from (a, x))
          (show Chain C k s (p :: Xs') t from (a, y)) := by
      intro s t p Xs Xs' h a x y hxy
      subst h; cases eq_of_heq hxy; rfl
    have append_assoc : ∀ {X : List (C × C)} {s a b t : C} {Y Z : List (C × C)}
        (f : Chain C k s X a) (g : Chain C k a Y b) (h : Chain C k b Z t),
          HEq (Chain.append f (Chain.append g h)) (Chain.append (Chain.append f g) h) := by
      intro X
      induction X with
      | nil => intro s a b t Y Z f g h; exact heq_of_eq (append_precomp f g h).symm
      | cons _ X ih =>
        intro s a b t Y Z f g h
        exact cons_heq (List.append_assoc X Y Z).symm f.1 (ih f.2 g h)
    have comp_precomp : ∀ {s s' t : C} (g : lv k s ⟶ lv k s') {Xs Ys : List (C × C)}
        (ρ : Row (fun Xs Y ↦ Chain C k Y.1 Xs Y.2) Xs Ys) (α : Chain C k s' Ys t),
          chainComp k (Z := (s, t)) ρ (Chain.precomp g α) =
            Chain.precomp g (chainComp k (Z := (s', t)) ρ α) := by
      intro s s' t g Xs Ys ρ α
      cases ρ with
      | nil => rfl
      | cons ψ ρ =>
        show Chain.append (Chain.precomp (g ≫ α.1) ψ) (chainComp k (Z := (_, _)) ρ α.2) =
          Chain.precomp g (Chain.append (Chain.precomp α.1 ψ) (chainComp k (Z := (_, _)) ρ α.2))
        rw [precomp_comp, append_precomp]
    have comp_congr : ∀ {Z : C × C} {A A' B : List (C × C)}
        (ρ : Row (fun Xs Y ↦ Chain C k Y.1 Xs Y.2) A B)
        (ρ' : Row (fun Xs Y ↦ Chain C k Y.1 Xs Y.2) A' B) (_ : A = A') (_ : HEq ρ ρ')
        (ω : Chain C k Z.1 B Z.2), HEq (chainComp k ρ ω) (chainComp k ρ' ω) := by
      intro Z A A' B ρ ρ' h hρ ω
      subst h; cases eq_of_heq hρ; rfl
    have comp_append : ∀ {A B A' B' : List (C × C)} {s b t : C}
        (ρ : Row (fun Xs Y ↦ Chain C k Y.1 Xs Y.2) A B)
        (ρ' : Row (fun Xs Y ↦ Chain C k Y.1 Xs Y.2) A' B')
        (α : Chain C k s B b) (β : Chain C k b B' t),
          chainComp k (Z := (s, t)) (ρ.append ρ') (Chain.append α β) =
            Chain.append (chainComp k (Z := (s, b)) ρ α) (chainComp k (Z := (b, t)) ρ' β) := by
      intro A B A' B' s b t ρ
      induction ρ generalizing s with
      | nil => intro ρ' α β; exact comp_precomp α ρ' β
      | cons ψ ρ ih =>
        intro ρ' α β
        refine eq_of_heq ((comp_congr _ (Row.cons ψ (ρ.append ρ')) (List.append_assoc _ _ _)
          (by simp only [Row.append]; exact cast_heq _ _) _).trans ?_)
        show HEq (Chain.append (Chain.precomp α.1 ψ)
          (chainComp k (Z := (_, _)) (ρ.append ρ') (Chain.append α.2 β))) _
        rw [ih ρ' α.2 β]
        exact append_assoc _ _ _
    have key : ∀ {Ws Xs Ys : List (C × C)} {Z : C × C}
        (σ : Row (fun Xs Y ↦ Chain C k Y.1 Xs Y.2) Xs Ys) (τ : Rows σ Ws)
        (ω : Chain C k Z.1 Ys Z.2),
          chainComp k τ.flatten (chainComp k σ ω) = chainComp k (τ.map (chainComp k)) ω := by
      intro Ws Xs Ys Z σ τ ω
      induction τ generalizing Z with
      | nil => rfl
      | @cons _ _ _ _ _ _ ψ σ τ r ih =>
        show chainComp k (Z := (_, _)) (τ.append r.flatten)
            (Chain.append (Chain.precomp ω.1 ψ) (chainComp k (Z := (_, _)) σ ω.2)) =
          Chain.append (Chain.precomp ω.1 (chainComp k (Z := (_, _)) τ ψ))
            (chainComp k (Z := (_, _)) (r.map (chainComp k)) ω.2)
        rw [comp_append, comp_precomp]
        exact congrArg (Chain.append _) (ih (Z := (_, _)) ω.2)
    exact key σ τ ω

variable (C) in
/-- A *simplicial groupoid*: a simplicial category each of whose categories `C_k` is a groupoid
(that is, every morphism of every `C_k` is invertible).
See more: Gepner–Haugseng, Enriched ∞-categories via non-symmetric ∞-operads, §4.2, unnumbered.
Catalogue: ht-def-simplicial-groupoid. -/
class IsSimplicialGroupoid : Prop where
  isIso {k : SimplexCategoryᵒᵖ} {x y : C} (f : lv k x ⟶ lv k y) : IsIso f

attribute [instance] IsSimplicialGroupoid.isIso

variable (C) in
/-- The involution `i : G → Gᵒᵖ` of a simplicial groupoid, sending a morphism to its inverse.
See more: Gepner–Haugseng, Enriched ∞-categories via non-symmetric ∞-operads, §4.2, unnumbered.
Catalogue: ht-con-inverse-involution-on-a-simplicial-groupoid. -/
noncomputable def inverseInvolution [IsSimplicialGroupoid C] : SimplicialFunctor C Cᵒᵖ where
  obj := op
  map x y :=
    { app k := ↾fun (f : lv k x ⟶ lv k y) ↦ (inv f : lv k y ⟶ lv k x)
      naturality k k' θ := by ext f; exact ((levelMap C θ).map_inv f).symm }
  map_id x := by ext k u; exact IsIso.inv_id
  map_comp x y z := by ext k ⟨f, g⟩; exact IsIso.inv_comp

variable (C) in
/-- An object `(c₀, …, cₙ)` of `D(C)`: a finite sequence of objects of `C`.
See more: Gepner–Haugseng, Enriched ∞-categories via non-symmetric ∞-operads, Definition 4.2.2.
Catalogue: ht-def-edgewise-subdivision-type-simplicial-category-d-c. -/
structure EdgewiseSubdivision where
  /-- The length `n`. -/
  len : ℕ
  /-- The sequence `(c₀, …, cₙ)`. -/
  obj : Fin (len + 1) → C

/-- `D(C)(c, d) = ∐_{φ : [m] → [n]} ∏ᵢ C(c_{φ(i)}, dᵢ)`, levelwise.
See more: Gepner–Haugseng, Enriched ∞-categories via non-symmetric ∞-operads, Definition 4.2.2.
Catalogue: ht-def-edgewise-subdivision-type-simplicial-category-d-c. -/
def EdgewiseSubdivision.hom (c d : EdgewiseSubdivision C) : SSet.{v} where
  obj k := Σ φ : ⦋d.len⦌ ⟶ ⦋c.len⦌,
    ∀ i, lv k (c.obj (φ.toOrderHom i)) ⟶ lv k (d.obj i)
  map θ := ↾fun x ↦ ⟨x.1, fun i ↦ (levelMap C θ).map (x.2 i)⟩
  map_id _ := by
    ext x : 3; exact Sigma.ext rfl (heq_of_eq (funext fun i ↦
      Functor.map_id_apply (EnrichedCategory.Hom (V := SSet.{v}) (C := C) _ _) _ (x.2 i)))
  map_comp _ _ := by
    ext x : 3; exact Sigma.ext rfl (heq_of_eq (funext fun i ↦
      Functor.map_comp_apply (EnrichedCategory.Hom (V := SSet.{v}) (C := C) _ _) _ _ (x.2 i)))

/-- `D(C)` is a simplicial category, composition `(φ, f), (ψ, g) ↦ (φ ∘ ψ, (f_{ψ(i)} ≫ gᵢ)ᵢ)`.
See more: Gepner–Haugseng, Enriched ∞-categories via non-symmetric ∞-operads, Definition 4.2.2.
Catalogue: ht-def-edgewise-subdivision-type-simplicial-category-d-c. -/
instance : EnrichedCategory SSet.{v} (EdgewiseSubdivision C) where
  Hom := EdgewiseSubdivision.hom
  id c := { app _ := ↾fun _ ↦ Sigma.mk (𝟙 _) fun i ↦ 𝟙 (lv _ (c.obj i))
            naturality _ _ θ := by
              ext; exact Sigma.ext (by rfl)
                (heq_of_eq (funext fun _ ↦ ((levelMap C θ).map_id _).symm)) }
  comp c d e :=
    { app _ := ↾fun p ↦ Sigma.mk (p.2.1 ≫ p.1.1) fun i ↦ p.1.2 (p.2.1.toOrderHom i) ≫ p.2.2 i
      naturality _ _ θ := by
        ext; exact Sigma.ext (by rfl)
          (heq_of_eq (funext fun _ ↦ ((levelMap C θ).map_comp _ _).symm)) }
  id_comp _ _ := by
    ext; with_unfolding_all exact Sigma.ext rfl (heq_of_eq (funext fun _ ↦ Category.id_comp _))
  comp_id _ _ := by
    ext; with_unfolding_all exact Sigma.ext rfl (heq_of_eq (funext fun _ ↦ Category.comp_id _))
  assoc _ _ _ _ := by
    ext
    with_unfolding_all exact Sigma.ext rfl (heq_of_eq (funext fun _ ↦ Category.assoc _ _ _))

/-- The list `((c₀, c₁), …, (cₙ₋₁, cₙ))`: `Φ` on objects.
See more: Gepner–Haugseng, Enriched ∞-categories via non-symmetric ∞-operads, Definition 4.2.6.
Catalogue: ht-def-comparison-functor-from-d-g-to-the-operator-category-of-og. -/
def consecutivePairs : ∀ {n : ℕ}, (Fin (n + 1) → C) → List (C × C)
  | 0, _ => []
  | _ + 1, c => (c 0, c (Fin.succ 0)) :: consecutivePairs (c ∘ Fin.succ)

/-- The chain `s → e₀ = e₀ = ⋯ = e_l → t` with identities inserted in the middle factors.
See more: Gepner–Haugseng, Enriched ∞-categories via non-symmetric ∞-operads, Definition 4.2.6.
Catalogue: ht-def-comparison-functor-from-d-g-to-the-operator-category-of-og. -/
def pathChain {k : SimplexCategoryᵒᵖ} : ∀ {l : ℕ} (e : Fin (l + 1) → C) {s t : C},
    (lv k s ⟶ lv k (e 0)) → (lv k (e (Fin.last l)) ⟶ lv k t) →
      Chain C k s (consecutivePairs e) t
  | 0, e, _, _, g, h => g ≫ eqToHom (congrArg e (Subsingleton.elim (α := Fin 1) _ _)) ≫ h
  | _ + 1, e, _, _, g, h => _root_.Prod.mk g (pathChain (e ∘ Fin.succ) (𝟙 _) h)

/-- The window `(c_a, …, c_b)` of a sequence (empty-indexed at `a` when `b < a`).
See more: Gepner–Haugseng, Enriched ∞-categories via non-symmetric ∞-operads, Definition 4.2.6.
Catalogue: ht-def-comparison-functor-from-d-g-to-the-operator-category-of-og. -/
def window {n : ℕ} (c : Fin (n + 1) → C) (a b : Fin (n + 1)) : Fin ((b : ℕ) - a + 1) → C :=
  fun t ↦ c ⟨a + t, by have := t.isLt; have := a.isLt; have := b.isLt; omega⟩

/-- The sources `(c_{φ(0)}, c_{φ(0)+1}), …, (c_{φ(m)-1}, c_{φ(m)})` of `Φ(φ, f)`, block by block.
See more: Gepner–Haugseng, Enriched ∞-categories via non-symmetric ∞-operads, Definition 4.2.6.
Catalogue: ht-def-comparison-functor-from-d-g-to-the-operator-category-of-og. -/
def comparisonSource {n : ℕ} (c : Fin (n + 1) → C) :
    ∀ {m : ℕ}, (Fin (m + 1) → Fin (n + 1)) → List (C × C)
  | 0, _ => []
  | _ + 1, φ =>
    consecutivePairs (window c (φ 0) (φ (Fin.succ 0))) ++ comparisonSource c (φ ∘ Fin.succ)

/-- `Φ` on a `k`-simplex `(φ, f)` of `D(G)(c, d)`: over the same `φ`, the `i`-th multimorphism is
`(i(fᵢ₋₁), id, …, id, fᵢ) ∈ O_G((c_{φ(i-1)}, …), …; (dᵢ₋₁, dᵢ))`, `i` the inverse involution.
See more: Gepner–Haugseng, Enriched ∞-categories via non-symmetric ∞-operads, Definition 4.2.6.
Catalogue: ht-def-comparison-functor-from-d-g-to-the-operator-category-of-og. -/
noncomputable def comparisonRow [IsSimplicialGroupoid C] (k : SimplexCategoryᵒᵖ) {n : ℕ}
    (c : Fin (n + 1) → C) : ∀ {m : ℕ} (d : Fin (m + 1) → C) (φ : Fin (m + 1) → Fin (n + 1)),
      Monotone φ → (∀ i, lv k (c (φ i)) ⟶ lv k (d i)) →
        Row (fun Xs Y ↦ Chain C k Y.1 Xs Y.2) (comparisonSource c φ) (consecutivePairs d)
  | 0, _, _, _, _ => .nil
  | _ + 1, d, φ, hφ, f =>
    .cons (pathChain (window c (φ 0) (φ (Fin.succ 0)))
        (inv (f 0) ≫ eqToHom (congrArg c (Fin.ext (by
          simp only [Fin.succ_zero_eq_one, Fin.coe_ofNat_eq_mod, Nat.zero_mod, add_zero]))))
        (eqToHom (congrArg c (Fin.ext (by
          have h : (φ 0 : ℕ) ≤ φ (Fin.succ 0) := hφ (Fin.zero_le _)
          simp only [Fin.val_last]; omega))) ≫ f (Fin.succ 0)))
      (comparisonRow k c (d ∘ Fin.succ) (φ ∘ Fin.succ) (hφ.comp Fin.strictMono_succ.monotone)
        fun i ↦ f (Fin.succ i))

/-- `Φ` on a `k`-simplex `(φ, f)` of `D(G)(c, d)`: the morphism `Φ(c) → Φ(d)` of `O_G^⊗` over `φ`
with `pre = ((c₀, c₁), …, (c_{φ(0)-1}, c_{φ(0)}))`, the cells `comparisonRow` and
`post = ((c_{φ(m)}, c_{φ(m)+1}), …, (cₙ₋₁, cₙ))`.
See more: Gepner–Haugseng, Enriched ∞-categories via non-symmetric ∞-operads, Definition 4.2.6.
Catalogue: ht-def-comparison-functor-from-d-g-to-the-operator-category-of-og. -/
noncomputable def comparisonHom [IsSimplicialGroupoid C] {c d : EdgewiseSubdivision C}
    {k : SimplexCategoryᵒᵖ} (x : (c ⟶[SSet.{v}] d).obj k) :
    (multicategory C).operatorHom k (consecutivePairs c.obj) (consecutivePairs d.obj) :=
  ⟨consecutivePairs (window c.obj 0 (x.1.toOrderHom 0)), comparisonSource c.obj x.1.toOrderHom,
    consecutivePairs (window c.obj (x.1.toOrderHom (Fin.last _)) (Fin.last _)),
    comparisonRow k c.obj d.obj x.1.toOrderHom x.1.toOrderHom.monotone x.2, by
      have pairs : ∀ (g : ℕ → C) (l s : ℕ) (e : Fin (l + 1) → C), (∀ i, e i = g (s + i)) →
          consecutivePairs e = (List.range' s l).map fun j ↦ (g j, g (j + 1)) := by
        intro g l
        induction l with
        | zero => intro _ _ _; rfl
        | succ l ih =>
          intro s e he
          refine congrArg₂ List.cons ?_ ((ih (s + 1) _ fun i ↦ ?_).trans rfl)
          · exact _root_.Prod.ext ((he 0).trans (congrArg g (Nat.add_zero s)))
              ((he (Fin.succ 0)).trans rfl)
          · exact (he i.succ).trans (congrArg g (by simp only [Fin.val_succ]; omega))
      have app : ∀ a b e : ℕ, a ≤ b → b ≤ e →
          List.range' a (b - a) ++ List.range' b (e - b) = List.range' a (e - a) := by
        intro a b e hab hbe
        have := List.range'_append_1 (s := a) (m := b - a) (n := e - b)
        rw [Nat.add_sub_cancel' hab] at this
        rw [this]
        congr 1
        omega
      let n := c.len
      let g : ℕ → C := fun j ↦ c.obj ⟨min j n, Nat.lt_succ_of_le (Nat.min_le_right j n)⟩
      have hw : ∀ (a b : Fin (n + 1)), consecutivePairs (window c.obj a b) =
          (List.range' a (b - a)).map fun j ↦ (g j, g (j + 1)) := fun a b ↦
        pairs g _ a _ fun t ↦ congrArg c.obj (Fin.ext (by
          have := t.isLt; have := b.isLt
          dsimp only; omega))
      have hsrc : ∀ {m : ℕ} (φ : Fin (m + 1) → Fin (n + 1)), Monotone φ →
          comparisonSource c.obj φ =
            (List.range' (φ 0) (φ (Fin.last m) - φ 0)).map fun j ↦ (g j, g (j + 1)) := by
        intro m
        induction m with
        | zero => intro φ _; simp only [comparisonSource, Fin.last_zero, Nat.sub_self,
            List.range'_zero, List.map_nil]
        | succ m ih =>
          intro φ hφ
          have h₁ : (φ 0 : ℕ) ≤ φ (Fin.succ 0) := hφ (Fin.zero_le _)
          have h₂ : (φ (Fin.succ 0) : ℕ) ≤ φ (Fin.last (m + 1)) := hφ (Fin.le_last _)
          rw [comparisonSource, hw, ih (φ ∘ Fin.succ) (hφ.comp Fin.strictMono_succ.monotone),
            ← List.map_append]
          simp only [Function.comp_apply, Fin.succ_last]
          rw [app _ _ _ h₁ h₂]
      have hc : consecutivePairs c.obj = (List.range' 0 n).map fun j ↦ (g j, g (j + 1)) :=
        pairs g n 0 c.obj fun i ↦ congrArg c.obj (Fin.ext (by
          have := i.isLt; dsimp only; omega))
      have key : ∀ φ : Fin (d.len + 1) →o Fin (n + 1), consecutivePairs (window c.obj 0 (φ 0)) ++
          comparisonSource c.obj φ ++ consecutivePairs (window c.obj (φ (Fin.last _)) (Fin.last _))
            = consecutivePairs c.obj := by
        intro φ
        rw [hw, hw, hsrc _ φ.monotone, hc, ← List.map_append, ← List.map_append]
        simp only [Fin.val_zero, Fin.val_last]
        rw [app _ _ _ (Nat.zero_le _) (φ.monotone (Fin.zero_le _)),
          app 0 _ c.len (Nat.zero_le _) (Nat.lt_succ_iff.mp (Fin.isLt _))]
        rfl
      exact key x.1.toOrderHom⟩

/-- `Φ` is natural in `[k]`: a map of simplicial sets `D(G)(c, d) → O_G^⊗(Φ(c), Φ(d))` (through
`ULift`, `D(G)` being enriched in `SSet.{v}` and `O_G^⊗` in `SSet.{max u v}`).
See more: Gepner–Haugseng, Enriched ∞-categories via non-symmetric ∞-operads, Definition 4.2.6.
Catalogue: ht-def-comparison-functor-from-d-g-to-the-operator-category-of-og. -/
noncomputable def comparisonNatTrans [IsSimplicialGroupoid C] (c d : EdgewiseSubdivision C) :
    (c ⟶[SSet.{v}] d) ⋙ uliftFunctor.{u} ⟶
      (multicategory C).operatorSSet (consecutivePairs c.obj) (consecutivePairs d.obj) where
  app k := ↾fun x ↦ comparisonHom x.down
  naturality k k' θ := by
    have eqMap : ∀ {a b : C} (p : a = b),
        (levelMap C θ).map (eqToHom p : lv k a ⟶ lv k b) = (eqToHom p : lv k' a ⟶ lv k' b) := by
      intro a b p; subst p; exact (levelMap C θ).map_id _
    have path : ∀ {l : ℕ} (e : Fin (l + 1) → C) {s t : C} (g : lv k s ⟶ lv k (e 0))
        (h : lv k (e (Fin.last l)) ⟶ lv k t),
          Chain.map θ (pathChain e g h) =
            pathChain e ((levelMap C θ).map g) ((levelMap C θ).map h) := by
      intro l
      induction l with
      | zero =>
        intro e s t g h
        show (levelMap C θ).map (g ≫ eqToHom _ ≫ h) =
          (levelMap C θ).map g ≫ eqToHom _ ≫ (levelMap C θ).map h
        erw [Functor.map_comp, Functor.map_comp, eqMap]; rfl
      | succ l ih =>
        intro e s t g h
        refine _root_.Prod.ext rfl ((ih (e ∘ Fin.succ) (𝟙 _) h).trans ?_)
        rw [Functor.map_id]
        rfl
    have row : ∀ {n : ℕ} (c : Fin (n + 1) → C) {m : ℕ} (d : Fin (m + 1) → C)
        (φ : Fin (m + 1) → Fin (n + 1)) (hφ : Monotone φ) (f : ∀ i, lv k (c (φ i)) ⟶ lv k (d i)),
          (comparisonRow k c d φ hφ f).map (fun ψ ↦ Chain.map θ ψ) =
            comparisonRow k' c d φ hφ fun i ↦ (levelMap C θ).map (f i) := by
      intro n c m
      induction m with
      | zero => intro _ _ _ _; rfl
      | succ m ih =>
        intro d φ hφ f
        refine congrArg₂ Row.cons ?_ (ih _ _ _ _)
        beta_reduce
        rw [path]
        congr 1
        · erw [Functor.map_comp, Functor.map_inv, eqMap]; rfl
        · erw [Functor.map_comp, eqMap]; rfl
    ext ⟨x⟩ : 3
    show comparisonHom _ = (multicategory C).operatorMap θ (comparisonHom x)
    exact (congrArg (fun ρ ↦ (⟨_, _, _, ρ, _⟩ : (multicategory C).operatorHom k' _ _))
      (row c.obj d.obj x.1.toOrderHom x.1.toOrderHom.monotone x.2)).symm

end SimplicialCategory

end CategoryTheory
