import Canon.AlgebraicTopology.Quasicategory.Enriched.Simplicial
import Mathlib.AlgebraicTopology.SimplicialSet.CategoryWithFibrations
import Mathlib.Algebra.Group.Int.TypeTags
import Mathlib.SetTheory.Cardinal.Finite

universe v u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Limits Simplicial Opposite

noncomputable section

open SSet.modelCategoryQuillen in
/-- A terminal simplicial set is a Kan complex. -/
private theorem kanComplex_of_isTerminal {T : SSet.{u}} (hT : IsTerminal T) :
    SSet.KanComplex T := by
  have : IsIso (terminal.from T) := isIso_of_isTerminal hT terminalIsTerminal _
  infer_instance

namespace CategoryTheory.Multicategory

variable {Obj : Type u} {M : List Obj → Obj → Type v}

/-- The row `(ψ)` of a single unary multimorphism. -/
abbrev rowSingle {X Y : Obj} (ψ : M [X] Y) : Row M [X] [Y] :=
  Row.cons (Xs := [X]) (Xs' := []) ψ .nil

end CategoryTheory.Multicategory

namespace CategoryTheory.SimplicialMulticategory

open Multicategory

/-- The terminal simplicial multicategory: one object, every `O(X₁, …, Xₙ; Y)` the point `Δ⁰`
(the associative operad). -/
def terminal : SimplicialMulticategory.{0, 0} where
  Obj := PUnit
  Mul _ _ := 𝟙_ SSet.{0}
  id _ _ := PUnit.unit
  comp _ := fun _ _ ↦ PUnit.unit
  map_id := by intros; rfl
  map_comp := by intros; rfl
  ids_comp := by intros; rfl
  comp_id := by intros; exact HEq.rfl
  assoc := by intros; rfl

/-- The terminal simplicial multicategory is fibrant (`Δ⁰` is a Kan complex); fails if fibrancy
asks for anything other than Kan multimorphism spaces, e.g. quasi-categories.
Catalogue: ht-def-simplicial-multicategory. -/
theorem terminal_isFibrant : terminal.IsFibrant :=
  fun _ _ ↦ kanComplex_of_isTerminal isTerminalTensorUnit

/-- Fibrancy is exactly: every multimorphism space, of every arity including `0`, is a Kan
complex (Mathlib's `SSet.KanComplex`); fails for inner-fibrant or unary-only variants.
Catalogue: ht-def-simplicial-multicategory. -/
theorem isFibrant_iff (O : SimplicialMulticategory.{u, v}) :
    O.IsFibrant ↔ ∀ (Xs : List O.Obj) (Y : O.Obj), (O.Mul Xs Y).KanComplex :=
  Iff.rfl

/-- Unary composition is associative, `(f ∘ g) ∘ h = f ∘ (g ∘ h)` on `k`-simplices, read off the
row-of-rows associativity law; fails if the associativity law is dropped or misstated.
Catalogue: ht-def-simplicial-multicategory. -/
theorem comp_unary_assoc (O : SimplicialMulticategory.{u, v}) (k : SimplexCategoryᵒᵖ)
    {X Y Z W : O.Obj} (f : (O.Mul [X] Y).obj k) (g : (O.Mul [Y] Z).obj k)
    (h : (O.Mul [Z] W).obj k) :
    O.comp k (rowSingle f) (O.comp k (rowSingle g) h) =
      O.comp k (rowSingle (O.comp k (rowSingle f) g)) h :=
  O.assoc k (rowSingle g) (.cons (rowSingle f) .nil) h

/-- Identities are units for unary composition on both sides; fails if a unit law is dropped.
Catalogue: ht-def-simplicial-multicategory. -/
theorem comp_unary_id (O : SimplicialMulticategory.{u, v}) (k : SimplexCategoryᵒᵖ)
    {X Y : O.Obj} (f : (O.Mul [X] Y).obj k) :
    O.comp k (rowSingle (O.id k X)) f = f ∧ O.comp k (rowSingle f) (O.id k Y) = f :=
  ⟨O.ids_comp k f, eq_of_heq (O.comp_id k f)⟩

namespace Data

/-- `(𝟙 k)^*` fixes every row. -/
private theorem row_map_id (O : SimplicialMulticategory.Data.{u, v}) (k : SimplexCategoryᵒᵖ) :
    ∀ {Xs Ys : List O.Obj} (ρ : Row (fun Xs Y ↦ (O.Mul Xs Y).obj k) Xs Ys),
      ρ.map (fun ψ ↦ (O.Mul _ _).map (𝟙 k) ψ) = ρ
  | _, _, .nil => rfl
  | _, _, .cons ψ ρ => by
    simp only [Row.map]
    rw [row_map_id O k ρ]
    exact congrArg (Row.cons · ρ) (by simp)

/-- `(θ ≫ θ')^* = θ'^* ∘ θ^*` on rows. -/
private theorem row_map_comp (O : SimplicialMulticategory.Data.{u, v})
    {k k' k'' : SimplexCategoryᵒᵖ} (θ : k ⟶ k') (θ' : k' ⟶ k'') :
    ∀ {Xs Ys : List O.Obj} (ρ : Row (fun Xs Y ↦ (O.Mul Xs Y).obj k) Xs Ys),
      ρ.map (fun ψ ↦ (O.Mul _ _).map (θ ≫ θ') ψ) =
        (ρ.map fun ψ ↦ (O.Mul _ _).map θ ψ).map fun ψ ↦ (O.Mul _ _).map θ' ψ
  | _, _, .nil => rfl
  | _, _, .cons ψ ρ => by
    simp only [Row.map]
    rw [row_map_comp O θ θ' ρ]
    exact congrArg (Row.cons · _) (by simp)

/-- Catalogue: ht-con-o-the-category-of-operators-of-a-simplicial-multicategory. -/
theorem operatorMap_id (O : SimplicialMulticategory.Data.{u, v}) (k : SimplexCategoryᵒᵖ)
    {Xs Ys : List O.Obj} (x : O.operatorHom k Xs Ys) : O.operatorMap (𝟙 k) x = x := by
  obtain ⟨pre, mid, post, ρ, h⟩ := x
  simp only [operatorMap, row_map_id O k ρ]

/-- Catalogue: ht-con-o-the-category-of-operators-of-a-simplicial-multicategory. -/
theorem operatorMap_comp (O : SimplicialMulticategory.Data.{u, v}) {k k' k'' : SimplexCategoryᵒᵖ}
    (θ : k ⟶ k') (θ' : k' ⟶ k'') {Xs Ys : List O.Obj} (x : O.operatorHom k Xs Ys) :
    O.operatorMap (θ ≫ θ') x = O.operatorMap θ' (O.operatorMap θ x) := by
  obtain ⟨pre, mid, post, ρ, h⟩ := x
  simp only [operatorMap, row_map_comp O θ θ' ρ]

/-- The projection `O^⊗ → Δᵒᵖ` sends the identity of `(X₁, …, Xₙ)` to `id_{[n]}`; fails if `φ(0)`
is not `|pre|` or if the cut points are not the partial sums of the arities.
Catalogue: ht-con-o-the-category-of-operators-of-a-simplicial-multicategory. -/
theorem operatorProj_operatorId (O : SimplicialMulticategory.Data.{u, v})
    (k : SimplexCategoryᵒᵖ) (Xs : List O.Obj) : O.operatorProj (O.operatorId k Xs) = 𝟙 _ := by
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

end Data

/-- In `terminal^⊗ = Δᵒᵖ`, composing `f` over `φ : [1] → [3]`, `0 ↦ 1, 1 ↦ 2`, with `g` over
`ψ : [0] → [1]`, `0 ↦ 1`, lies over `φ ∘ ψ : 0 ↦ 2`: the composite has `pre` of length `2` and
`post` of length `1`; fails if the inert parts (`pre`, `post`) are spliced in the wrong place.
Catalogue: ht-con-o-the-category-of-operators-of-a-simplicial-multicategory. -/
theorem operatorComp_terminal (k : SimplexCategoryᵒᵖ) :
    let f : terminal.operatorHom k [.unit, .unit, .unit] [.unit] :=
      ⟨[.unit], [.unit], [.unit], rowSingle PUnit.unit, rfl⟩
    let g : terminal.operatorHom k [.unit] [] := ⟨[.unit], [], [], .nil, rfl⟩
    (terminal.operatorComp k f g).1 = [.unit, .unit] ∧
      (terminal.operatorComp k f g).2.1 = [] ∧ (terminal.operatorComp k f g).2.2.1 = [.unit] :=
  ⟨rfl, rfl, rfl⟩

/-- In `terminal^⊗ = Δᵒᵖ`, the morphism `(u, u, u) → (u)` with `pre = (u, u)`, one unary cell and
`post = ()` lies over `φ : [1] → [3]`, `0 ↦ 2, 1 ↦ 3`: `φ(0) = |pre|` and `φ(1) - φ(0)` is the
arity of the cell; fails if `φ(0)` is read off `post` or dropped, or if arities are not summed.
Catalogue: ht-con-o-the-category-of-operators-of-a-simplicial-multicategory. -/
theorem operatorProj_terminal (k : SimplexCategoryᵒᵖ) :
    let x : terminal.operatorHom k [.unit, .unit, .unit] [.unit] :=
      ⟨[.unit, .unit], [.unit], [], rowSingle PUnit.unit, rfl⟩
    (terminal.operatorProj x).toOrderHom 0 = 2 ∧ (terminal.operatorProj x).toOrderHom 1 = 3 :=
  ⟨rfl, rfl⟩

/-- The unit laws of `O^⊗` at level `k`: composing with `operatorId` on either side returns the
morphism, read off the simplicial category `OperatorCategory O`; fails if composition misplaces
`pre`/`post` or drops the unit laws of `O`.
Catalogue: ht-con-o-the-category-of-operators-of-a-simplicial-multicategory. -/
theorem operatorComp_operatorId (O : SimplicialMulticategory.{u, v}) (k : SimplexCategoryᵒᵖ)
    {Xs Ys : List O.Obj} (f : O.operatorHom k Xs Ys) :
    O.operatorComp k (O.operatorId k Xs) f = f ∧ O.operatorComp k f (O.operatorId k Ys) = f :=
  ⟨Category.id_comp (obj := SimplicialCategory.EnrichedLevel (OperatorCategory O) k)
      (X := Xs) (Y := Ys) f,
    Category.comp_id (obj := SimplicialCategory.EnrichedLevel (OperatorCategory O) k)
      (X := Xs) (Y := Ys) f⟩

/-- The projection `O^⊗ → Δᵒᵖ` respects composition: the composite of `f` over `φ` and `g` over
`ψ` lies over `φ ∘ ψ`, read off the functor `operatorProjFunctor O k`; fails if composition
misplaces `pre` or the cells of `f` under the window of `g`.
Catalogue: ht-con-o-the-category-of-operators-of-a-simplicial-multicategory. -/
theorem operatorProj_comp (O : SimplicialMulticategory.{u, v}) (k : SimplexCategoryᵒᵖ)
    {Xs Ys Zs : List O.Obj} (f : O.operatorHom k Xs Ys) (g : O.operatorHom k Ys Zs) :
    O.operatorProj (O.operatorComp k f g) = O.operatorProj g ≫ O.operatorProj f :=
  Quiver.Hom.op_inj ((O.operatorProjFunctor k).map_comp (X := Xs) (Y := Ys) (Z := Zs) f g)

end CategoryTheory.SimplicialMulticategory

namespace CategoryTheory.SimplicialCategory

open Multicategory

section OC

variable {C : Type u} [EnrichedCategory SSet.{v} C]

/-- Precomposing a chain with an identity does nothing. -/
private theorem precomp_id {k : SimplexCategoryᵒᵖ} {s : C} :
    ∀ {Xs : List (C × C)} {t : C} (f : Chain C k s Xs t), Chain.precomp (𝟙 (lv k s)) f = f
  | [], _, f => Category.id_comp (X := lv k s) f
  | _ :: _, _, _ => _root_.Prod.ext (Category.id_comp _) rfl

/-- `O_C(; (s, t)) = C(s, t)` and `O_C((a, b); (s, t)) = C(s, a) × C(b, t)` on `k`-simplices;
fails if an output `(s, t)` is read as `(t, s)` or an input `(a, b)` as `(b, a)`.
Catalogue: ht-def-simplicial-multicategory-oc-associated-to-a-simplicial-categ. -/
theorem multicategory_mul (k : SimplexCategoryᵒᵖ) (a b s t : C) :
    ((multicategory C).Mul [] (s, t)).obj k = (lv k s ⟶ lv k t) ∧
      ((multicategory C).Mul [(a, b)] (s, t)).obj k = ((lv k s ⟶ lv k a) × (lv k b ⟶ lv k t)) :=
  ⟨rfl, rfl⟩

/-- The left unit law of `O_C`: composing with the row of identities `(id, …, id)` is the
identity, in every arity (including `0`); fails if composition does not splice the chain of `ω`
unchanged around identity inputs.
Catalogue: ht-def-simplicial-multicategory-oc-associated-to-a-simplicial-categ. -/
theorem multicategory_ids_comp (k : SimplexCategoryᵒᵖ) : ∀ (Ys : List (C × C)) {Z : C × C}
    (ω : ((multicategory C).Mul Ys Z).obj k),
    (multicategory C).comp k (Row.ids ((multicategory C).id k) Ys) ω = ω
  | [], _, _ => rfl
  | Y :: Ys, Z, ω => _root_.Prod.ext (Category.comp_id _)
      ((precomp_id _).trans (multicategory_ids_comp k Ys (Z := (Y.2, Z.2)) ω.2))

end OC

open HomotopicalAlgebra SSet.modelCategoryQuillen in
/-- The fibrancy clause of GH 4.2.4: if every mapping space `C(x, y)` is a Kan complex, then `O_C`
is a fibrant simplicial multicategory (its multimorphism spaces are finite products of mapping
spaces); fails if a multimorphism space is not the product of the mapping spaces of its factors.
Catalogue: ht-def-simplicial-multicategory-oc-associated-to-a-simplicial-categ. -/
theorem simplicialMulticategory_isFibrant (C : Type u) [EnrichedCategory SSet.{v} C]
    (hC : ∀ x y : C, (EnrichedCategory.Hom (V := SSet.{v}) x y).KanComplex) :
    (simplicialMulticategory C).IsFibrant := by
  have ofIso : ∀ {X Y : SSet.{v}} (_ : X ≅ Y), Y.KanComplex → X.KanComplex :=
    fun e _ ↦ isFibrant_of_fibration e.hom
  have : (fibrations SSet.{v}).IsStableUnderBaseChange :=
    inferInstanceAs J.rlp.IsStableUnderBaseChange
  have key : ∀ (Xs : List (C × C)) (s t : C), (chainSSet C s Xs t).KanComplex := by
    intro Xs
    induction Xs with
    | nil =>
      intro s t
      exact ofIso (NatIso.ofComponents (fun _ ↦ Iso.refl _) fun _ ↦ rfl) (hC s t)
    | cons p Xs ih =>
      intro s t
      have := hC s p.1
      have := ih p.2 t
      have : (EnrichedCategory.Hom (V := SSet.{v}) s p.1 ⨯ chainSSet C p.2 Xs t).KanComplex :=
        isFibrant_of_fibration (prod.fst : _ ⨯ _ ⟶ EnrichedCategory.Hom (V := SSet.{v}) s p.1)
      refine ofIso ((NatIso.ofComponents (fun _ ↦ Iso.refl _) fun _ ↦ rfl :
        chainSSet C s (p :: Xs) t ≅
          EnrichedCategory.Hom (V := SSet.{v}) s p.1 ⊗ chainSSet C p.2 Xs t) ≪≫
        IsLimit.conePointUniqueUpToIso (tensorProductIsBinaryProduct _ _) (limit.isLimit _)) this
  intro Xs Y
  exact key Xs Y.1 Y.2

end CategoryTheory.SimplicialCategory

namespace SimplicialSanity

open CategoryTheory.SimplicialCategory

/-- The codiscrete groupoid on `Fin 3` with trivial simplicial direction, every mapping
space the point. -/
instance codiscreteEnriched : EnrichedCategory SSet.{0} (Fin 3) where
  Hom _ _ := 𝟙_ SSet.{0}
  id _ := 𝟙 _
  comp _ _ _ := (λ_ _).hom
  id_comp _ _ := toUnit_unique _ _
  comp_id _ _ := toUnit_unique _ _
  assoc _ _ _ _ := toUnit_unique _ _

/-- The simplicial set `[k] ↦ ℤ^{k+1}` of integer functions on the vertices of `[k]`
(multiplicative notation). -/
def vertexFun : SSet.{0} where
  obj k := Fin (k.unop.len + 1) → Multiplicative ℤ
  map θ := ↾fun f i ↦ f (θ.unop.toOrderHom i)
  map_id _ := rfl
  map_comp _ _ := rfl

/-- The one object of the simplicial group `vertexFun`. -/
def Loop : Type := Unit

/-- The object of `Loop`. -/
def Loop.pt : Loop := ()

/-- `vertexFun` as a one-object simplicial category, composing pointwise. -/
instance loopEnriched : EnrichedCategory SSet.{0} Loop where
  Hom _ _ := vertexFun
  id _ := { app _ := ↾fun _ _ ↦ 1, naturality _ _ _ := rfl }
  comp _ _ _ := { app _ := ↾fun p i ↦ p.1 i * p.2 i, naturality _ _ _ := rfl }
  id_comp _ _ := by ext k f; funext i; exact one_mul (f i)
  comp_id _ _ := by ext k f; funext i; exact mul_one (f i)
  assoc _ _ _ _ := by ext k ⟨f, g, h⟩; funext i; exact mul_assoc (f i) (g i) (h i)

/-- A discrete groupoid (here the codiscrete groupoid on three objects, with trivial
simplicial direction) is a simplicial groupoid.
Catalogue: ht-def-simplicial-groupoid. -/
theorem isSimplicialGroupoid_fin3 : IsSimplicialGroupoid (Fin 3) where
  isIso f := ⟨⟨f, rfl, rfl⟩⟩

attribute [instance] isSimplicialGroupoid_fin3

/-- The one-object simplicial group `[k] ↦ ℤ^{k+1}` is a simplicial groupoid, although its
mapping space is not discrete; this would fail if the definition were misread as asking for
discrete mapping spaces.
Catalogue: ht-def-simplicial-groupoid. -/
theorem Loop.isSimplicialGroupoid : IsSimplicialGroupoid Loop where
  isIso {k _ _} f := ⟨⟨(fun i ↦ (f i)⁻¹ : vertexFun.obj k),
    funext fun i ↦ mul_inv_cancel (f i), funext fun i ↦ inv_mul_cancel (f i)⟩⟩

attribute [instance] Loop.isSimplicialGroupoid

end SimplicialSanity

namespace CategoryTheory.SimplicialCategory

open Multicategory SimplicialSanity

/-- On the simplicial group `[k] ↦ ℤ^{k+1}` the involution sends a `k`-simplex `f` to its
pointwise inverse `f⁻¹`; fails for an involution that is not levelwise inversion.
Catalogue: ht-con-inverse-involution-on-a-simplicial-groupoid. -/
theorem inverseInvolution_loop_app (k : SimplexCategoryᵒᵖ) (f : lv k Loop.pt ⟶ lv k Loop.pt) :
    ((inverseInvolution Loop).map Loop.pt Loop.pt).app k f = (fun i ↦ (f i)⁻¹ : vertexFun.obj k) :=
  IsIso.inv_eq_of_hom_inv_id (funext fun i ↦ mul_inv_cancel (f i))

/-- `iᵒᵖ ∘ i = id` levelwise: applying the involution twice returns every `k`-simplex.
Catalogue: ht-con-inverse-involution-on-a-simplicial-groupoid. -/
theorem inverseInvolution_app_app {C : Type u} [EnrichedCategory SSet.{v} C]
    [IsSimplicialGroupoid C] (k : SimplexCategoryᵒᵖ) {x y : C} (f : lv k x ⟶ lv k y) :
    ((inverseInvolution C).map y x).app k (((inverseInvolution C).map x y).app k f) = f :=
  IsIso.inv_inv

/-- The object `(0)` of `D(Fin 3)`, a sequence of length `0`. -/
def seqLen0 : EdgewiseSubdivision (Fin 3) := ⟨0, fun _ ↦ 0⟩

/-- The object `(0, 0)` of `D(Fin 3)`, a sequence of length `1`. -/
def seqLen1 : EdgewiseSubdivision (Fin 3) := ⟨1, fun _ ↦ 0⟩

/-- Maps into `[0]` are equal. -/
private theorem hom_to_zero_ext {a : SimplexCategory} (f g : a ⟶ ⦋0⦌) : f = g :=
  SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun _ ↦ Subsingleton.elim (α := Fin 1) _ _))

/-- Over a point-hom category `D(C)((c₀), (d₀, d₁))` is `Δ([1], [0])`, a single simplex in each
degree, while `D(C)((c₀, c₁), (d₀))` is `Δ([0], [1])`, two; fails if `φ` runs covariantly
`[n] → [m]` instead of `[m] → [n]`.
Catalogue: ht-def-edgewise-subdivision-type-simplicial-category-d-c. -/
theorem edgewise_hom_subsingleton (k : SimplexCategoryᵒᵖ) :
    Subsingleton ((seqLen0 ⟶[SSet.{0}] seqLen1).obj k) ∧
      ¬ Subsingleton ((seqLen1 ⟶[SSet.{0}] seqLen0).obj k) := by
  refine ⟨⟨fun ⟨φ, f⟩ ⟨ψ, g⟩ ↦ ?_⟩, fun h ↦ ?_⟩
  · obtain rfl := hom_to_zero_ext φ ψ
    exact Sigma.ext rfl (heq_of_eq (funext fun _ ↦ Subsingleton.elim (α := PUnit) _ _))
  · have := congrArg (fun x : (seqLen1 ⟶[SSet.{0}] seqLen0).obj k ↦ x.1.toOrderHom 0)
      (h.elim ⟨SimplexCategory.const ⦋0⦌ ⦋1⦌ 0, fun _ ↦ 𝟙 (lv k (0 : Fin 3))⟩
        ⟨SimplexCategory.const ⦋0⦌ ⦋1⦌ 1, fun _ ↦ 𝟙 (lv k (0 : Fin 3))⟩)
    change (0 : Fin 2) = 1 at this
    exact absurd this (by decide)

/-- Composition in `D(C)` lies over composition in `Δ` in the contravariant order: the composite
of `(φ, f) : c → d` and `(ψ, g) : d → e` lies over `ψ ≫ φ`; fails for the covariant order.
Catalogue: ht-def-edgewise-subdivision-type-simplicial-category-d-c. -/
theorem edgewise_comp_fst {C : Type u} [EnrichedCategory SSet.{v} C]
    {c d e : EdgewiseSubdivision C} (k : SimplexCategoryᵒᵖ) (f : (c ⟶[SSet.{v}] d).obj k)
    (g : (d ⟶[SSet.{v}] e).obj k) : ((eComp SSet.{v} c d e).app k ⟨f, g⟩).1 = g.1 ≫ f.1 :=
  rfl

/-- Over point mapping spaces `D(C)((c₀, c₁, c₂), (d₀, d₁))` has `|Δ([1], [2])| = 6` simplices in
each degree: the coproduct runs over all of `Δ([1], [2])`; fails if `φ` is restricted to injective
(`3`) or surjective (`2`) maps, or runs covariantly (`|Δ([2], [1])| = 4`).
Catalogue: ht-def-edgewise-subdivision-type-simplicial-category-d-c. -/
theorem edgewise_card_point (k : SimplexCategoryᵒᵖ) :
    Nat.card (((⟨2, fun _ ↦ 0⟩ : EdgewiseSubdivision (Fin 3)) ⟶[SSet.{0}]
      (⟨1, fun _ ↦ 0⟩ : EdgewiseSubdivision (Fin 3))).obj k) = 6 := by
  let e : (((⟨2, fun _ ↦ 0⟩ : EdgewiseSubdivision (Fin 3)) ⟶[SSet.{0}]
      (⟨1, fun _ ↦ 0⟩ : EdgewiseSubdivision (Fin 3))).obj k) ≃
        {f : Fin 2 → Fin 3 // ∀ a b, a ≤ b → f a ≤ f b} :=
    { toFun x := ⟨x.1.toOrderHom, fun _ _ h ↦ x.1.toOrderHom.monotone h⟩
      invFun f := ⟨SimplexCategory.mkHom ⟨f.1, fun _ _ h ↦ f.2 _ _ h⟩, fun _ ↦ PUnit.unit⟩
      left_inv x := by
        obtain ⟨φ, f⟩ := x
        exact Sigma.ext (by ext : 2; rfl)
          (heq_of_eq (funext fun _ ↦ Subsingleton.elim (α := PUnit) _ _))
      right_inv _ := rfl }
  rw [Nat.card_congr e, Nat.card_eq_fintype_card]
  decide

/-- `Φ(c₀, c₁, c₂) = ((c₀, c₁), (c₁, c₂))`; fails if pairs are reversed or a loop is added.
Catalogue: ht-def-comparison-functor-from-d-g-to-the-operator-category-of-og. -/
theorem consecutivePairs_fin3 :
    consecutivePairs (C := Fin 3) ![0, 1, 2] = [(0, 1), (1, 2)] :=
  rfl

/-- For `c = (0, 1, 2, 0)` and `φ : [1] → [3]`, `0 ↦ 1, 1 ↦ 3`, the sources of `Φ(φ, f)` are
`(c₁, c₂), (c₂, c₃)`, and with `pre = ((c₀, c₁))`, `post = ()` they splice back to `Φ(c)`;
fails if the window of `φ` is misplaced.
Catalogue: ht-def-comparison-functor-from-d-g-to-the-operator-category-of-og. -/
theorem comparisonSource_fin3 :
    comparisonSource (C := Fin 3) ![0, 1, 2, 0] ![1, 3] = [(1, 2), (2, 0)] ∧
      [((0 : Fin 3), (1 : Fin 3))] ++ comparisonSource (C := Fin 3) ![0, 1, 2, 0] ![1, 3] ++ [] =
        consecutivePairs (C := Fin 3) ![0, 1, 2, 0] :=
  ⟨rfl, rfl⟩

/-- On the simplicial group `[k] ↦ ℤ^{k+1}`, `Φ` sends `(φ, (f₀, f₁)) : (∗) → (∗, ∗)` to the single
cell `i(f₀) · f₁ = f₀⁻¹ f₁`, levelwise; fails if the involution is not applied to the first factor
on the nose at level `k`.
Catalogue: ht-def-comparison-functor-from-d-g-to-the-operator-category-of-og. -/
theorem comparisonRow_loop (k : SimplexCategoryᵒᵖ) (f : Fin 2 → (lv k Loop.pt ⟶ lv k Loop.pt)) :
    comparisonRow k (fun _ : Fin 1 ↦ Loop.pt) (fun _ : Fin 2 ↦ Loop.pt) (fun _ ↦ 0)
      (fun _ _ _ ↦ le_rfl) f =
      Row.cons (Xs := []) (Xs' := []) (Y := (Loop.pt, Loop.pt)) (Ys := [])
        (show Chain Loop k Loop.pt [] Loop.pt from fun i ↦ (f 0 i)⁻¹ * f 1 i) .nil := by
  have h : inv (f 0) = (fun i ↦ (f 0 i)⁻¹ : vertexFun.obj k) :=
    IsIso.inv_eq_of_hom_inv_id (funext fun i ↦ mul_inv_cancel (f 0 i))
  simp only [comparisonRow, pathChain, h]
  show Row.cons (M := fun Xs Y ↦ Chain Loop k Y.1 Xs Y.2) (Xs := []) (Xs' := [])
    (Y := (Loop.pt, Loop.pt)) (Ys := [])
    (show Chain Loop k Loop.pt [] Loop.pt from fun i ↦ (f 0 i)⁻¹ * 1 * (1 * (1 * f 1 i))) .nil = _
  simp only [mul_one, one_mul]

/-- `Φ` on the `k`-simplex of `D(Fin 3)((0, 1, 2, 0), (1, 2))` over `φ : [1] → [3]`, `0 ↦ 1, 1 ↦ 2`:
`pre = ((c₀, c₁))`, the cells run over `((c₁, c₂))` and `post = ((c₂, c₃))`, splicing back to
`Φ(c)`; fails if `pre` or `post` is cut at the wrong place or taken from the wrong end.
Catalogue: ht-def-comparison-functor-from-d-g-to-the-operator-category-of-og. -/
theorem comparisonHom_split (k : SimplexCategoryᵒᵖ) :
    let x : ((⟨3, ![0, 1, 2, 0]⟩ : EdgewiseSubdivision (Fin 3)) ⟶[SSet.{0}]
        (⟨1, ![1, 2]⟩ : EdgewiseSubdivision (Fin 3))).obj k :=
      ⟨SimplexCategory.mkHom ⟨fun i ↦ i.succ.castSucc, fun _ _ h ↦
        Fin.castSucc_le_castSucc_iff.mpr (Fin.succ_le_succ_iff.mpr h)⟩,
        fun _ ↦ PUnit.unit⟩
    (comparisonHom x).1 = [(0, 1)] ∧ (comparisonHom x).2.1 = [(1, 2)] ∧
      (comparisonHom x).2.2.1 = [(2, 0)] :=
  ⟨rfl, rfl, rfl⟩

end CategoryTheory.SimplicialCategory
