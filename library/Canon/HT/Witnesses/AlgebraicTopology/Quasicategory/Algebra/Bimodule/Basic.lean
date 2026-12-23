import Canon.AlgebraicTopology.Quasicategory.Algebra.Bimodule.Basic

universe u

open CategoryTheory

noncomputable section

namespace HT.Witnesses.AlgebraicTopology.Quasicategory.Algebra.Bimodule.Basic

/-- The colours `a₋, m, a₊` of `BM`. -/
inductive BMColour
  | aMinus
  | md
  | aPlus
  deriving DecidableEq

/-- The swap `a₋ ↔ a₊` fixing `m`. -/
def BMColour.swap : BMColour → BMColour
  | .aMinus => .aPlus
  | .md => .md
  | .aPlus => .aMinus

theorem BMColour.swap_swap (c : BMColour) : c.swap.swap = c := by cases c <;> rfl

/-- The type of a word of colours: empty, all `a₋`, `a₋⋯m⋯a₊`, all `a₊`, or none. -/
inductive BMType
  | one
  | minus
  | md
  | plus
  | bad
  deriving DecidableEq

/-- Concatenation of types. -/
def BMType.mul : BMType → BMType → BMType
  | .one, x => x
  | x, .one => x
  | .minus, .minus => .minus
  | .minus, .md => .md
  | .md, .plus => .md
  | .plus, .plus => .plus
  | _, _ => .bad

/-- The reversal of a type. -/
def BMType.rev : BMType → BMType
  | .minus => .plus
  | .plus => .minus
  | x => x

/-- `x` is admissible for the target type `y` (the empty word is admissible for `a±`). -/
def BMType.le (x y : BMType) : Bool :=
  x == y || y == .bad || (x == .one && (y == .minus || y == .plus))

theorem BMType.mul_assoc (x y z : BMType) : (x.mul y).mul z = x.mul (y.mul z) := by
  cases x <;> cases y <;> cases z <;> rfl

theorem BMType.mul_one (x : BMType) : x.mul .one = x := by cases x <;> rfl

theorem BMType.le_refl (x : BMType) : x.le x := by cases x <;> rfl

theorem BMType.le_trans {x y z : BMType} : x.le y → y.le z → x.le z := by
  cases x <;> cases y <;> cases z <;> decide

theorem BMType.mul_le_mul {x y x' y' : BMType} :
    x.le y → x'.le y' → (x.mul x').le (y.mul y') := by
  cases x <;> cases y <;> cases x' <;> cases y' <;> decide

theorem BMType.rev_mul (x y : BMType) : (x.mul y).rev = y.rev.mul x.rev := by
  cases x <;> cases y <;> rfl

theorem BMType.le_rev {x y : BMType} : x.le y → x.rev.le y.rev := by
  cases x <;> cases y <;> decide

/-- The type of a word. -/
def BMType.prod : List BMType → BMType
  | [] => .one
  | x :: l => x.mul (BMType.prod l)

theorem BMType.prod_append (l l' : List BMType) :
    BMType.prod (l ++ l') = (BMType.prod l).mul (BMType.prod l') := by
  induction l with
  | nil => rfl
  | cons x l ih => simp only [List.cons_append, BMType.prod, ih, BMType.mul_assoc]

theorem BMType.prod_flatMap {α : Type} (l : List α) (F : α → List BMType) :
    BMType.prod (l.flatMap F) = BMType.prod (l.map fun a => BMType.prod (F a)) := by
  induction l with
  | nil => rfl
  | cons x l ih => rw [List.flatMap_cons, BMType.prod_append, ih]; rfl

theorem BMType.prod_le {α : Type} (l : List α) (F G : α → BMType) (h : ∀ a ∈ l, (F a).le (G a)) :
    (BMType.prod (l.map F)).le (BMType.prod (l.map G)) := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    exact BMType.mul_le_mul (h x (List.mem_cons_self ..))
      (ih fun a ha => h a (List.mem_cons_of_mem _ ha))

theorem BMType.prod_reverse (l : List BMType) :
    BMType.prod (l.reverse.map BMType.rev) = (BMType.prod l).rev := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    rw [List.reverse_cons, List.map_append, BMType.prod_append, ih, BMType.prod, BMType.rev_mul]
    simp only [List.map_cons, List.map_nil, BMType.prod, BMType.mul_one]

/-- The type of a colour. -/
def BMColour.type : BMColour → BMType
  | .aMinus => .minus
  | .md => .md
  | .aPlus => .plus

theorem BMColour.type_swap (c : BMColour) : c.swap.type = c.type.rev := by cases c <;> rfl

/-- An object `(⟨n⟩, colouring)` of `BM^⊗`. -/
structure BMObj where
  /-- The size `n` of `⟨n⟩`. -/
  n : ℕ
  /-- The colouring of `⟨n⟩°`. -/
  col : Fin n → BMColour

/-- The underlying object of `Assoc^⊗`. -/
def BMObj.a (X : BMObj) : Assoc := X.n

/-- A map of `BM^⊗`: a map of `Assoc^⊗` whose fibres are admissible for their targets. -/
@[ext] structure BMHom (X Y : BMObj) where
  /-- The underlying map of `Assoc^⊗`. -/
  hom : Ass.Hom X.n Y.n
  adm (j : Fin Y.n) : (BMType.prod ((hom.fibre j).map fun i => (X.col i).type)).le (Y.col j).type

/-- The underlying map, as a morphism of `Assoc^⊗`. -/
def BMHom.a {X Y : BMObj} (f : BMHom X Y) : X.a ⟶ Y.a := f.hom

/-- `BM^⊗`, a wide subcategory of the colourings of `Assoc^⊗`. -/
instance : Category BMObj where
  Hom := BMHom
  id X := BMHom.mk (𝟙 X.a) fun j => by
    change (BMType.mul _ .one).le _
    rw [BMType.mul_one]; exact BMType.le_refl _
  comp {X Y Z} f g := BMHom.mk (f.a ≫ g.a) fun k => by
    change (BMType.prod (((g.hom.fibre k).flatMap f.hom.fibre).map _)).le _
    rw [List.map_flatMap, BMType.prod_flatMap]
    exact BMType.le_trans (BMType.prod_le _ _ (fun j => (Y.col j).type)
      (fun j _ => f.adm j)) (g.adm k)
  id_comp f := BMHom.ext (Category.id_comp f.a)
  comp_id f := BMHom.ext (Category.comp_id f.a)
  assoc f g h := BMHom.ext (Category.assoc f.a g.a h.a)

theorem BMObj.comp_hom {X Y Z : BMObj} (f : X ⟶ Y) (g : Y ⟶ Z) :
    BMHom.hom (f ≫ g) = BMHom.a f ≫ BMHom.a g := rfl

theorem BMObj.comp_a {X Y Z : BMObj} (f : X ⟶ Y) (g : Y ⟶ Z) :
    BMHom.a (f ≫ g) = BMHom.a f ≫ BMHom.a g := rfl

theorem BMObj.id_hom (X : BMObj) : BMHom.hom (𝟙 X) = 𝟙 X.a := rfl

theorem BMObj.eqToHom_a {X Y : BMObj} (h : X = Y) :
    BMHom.a (eqToHom h) = eqToHom (congrArg BMObj.a h) := by
  subst h; rfl

/-- The forgetful functor `BM^⊗ → Assoc^⊗`. -/
def BMObj.toAss : BMObj ⥤ Assoc where
  obj X := X.a
  map f := BMHom.a f

/-- The reversal `rev : BM^⊗ → BM^⊗`: every fibre reversed, `a₋ ↔ a₊`, `m` fixed. -/
def BMObj.reverse : BMObj ⥤ BMObj where
  obj X := ⟨X.n, fun i => (X.col i).swap⟩
  map {X Y} f := BMHom.mk (BMHom.hom f).reverse fun j => by
    change (BMType.prod ((((BMHom.hom f).fibre j).reverse).map
      fun i => (X.col i).swap.type)).le _
    simp only [BMColour.type_swap]
    rw [show (fun i => (X.col i).type.rev) = BMType.rev ∘ fun i => (X.col i).type from rfl,
      ← List.map_map, List.map_reverse, BMType.prod_reverse]
    exact BMType.le_rev (BMHom.adm f j)
  map_id X := BMHom.ext (Ass.reverse.map_id X.a)
  map_comp f g := BMHom.ext (Ass.reverse.map_comp (BMHom.a f) (BMHom.a g))

theorem BMObj.reverse_reverse : BMObj.reverse ⋙ BMObj.reverse = 𝟭 BMObj := by
  refine CategoryTheory.Functor.ext (fun X => ?_) (fun X Y f => ?_)
  · obtain ⟨n, c⟩ := X
    change BMObj.mk n (fun i => (c i).swap.swap) = BMObj.mk n c
    simp only [BMColour.swap_swap]
  · apply BMHom.ext
    rw [BMObj.comp_hom, BMObj.comp_a, BMObj.eqToHom_a, BMObj.eqToHom_a]
    change _ = 𝟙 X.a ≫ BMHom.a f ≫ 𝟙 Y.a
    rw [Category.id_comp, Category.comp_id]
    exact Ass.Hom.ext rfl (funext fun _ => List.reverse_reverse _)

/-- The algebra colours `a₋ = 0`, `a₊ = 1`. -/
def algColour (i : Fin 2) : BMColour := if i.val = 0 then .aMinus else .aPlus

theorem algColour_type_prod (i : Fin 2) (l : List BMType) (hl : ∀ x ∈ l, x = (algColour i).type) :
    (BMType.prod l).le (algColour i).type := by
  induction l with
  | nil => fin_cases i <;> rfl
  | cons x l ih =>
    rw [hl x (List.mem_cons_self ..)]
    have := ih fun y hy => hl y (List.mem_cons_of_mem _ hy)
    change (BMType.mul _ _).le _
    fin_cases i <;> revert this <;> generalize BMType.prod l = t <;> cases t <;> decide

/-- The inclusion `Assoc^⊗ → BM^⊗` of the algebra colour `a₋` (`i = 0`) or `a₊` (`i = 1`). -/
def BMObj.ofAlg (i : Fin 2) : Assoc ⥤ BMObj where
  obj n := ⟨n, fun _ => algColour i⟩
  map f := BMHom.mk f fun _ => algColour_type_prod i _ fun x hx => by
    obtain ⟨_, _, rfl⟩ := List.mem_map.1 hx; rfl

open Simplicial

/-- `N(BM^⊗)` in `SSet.{u}`. -/
abbrev bmNerve : SSet.{u} := SSet.uliftFunctor.obj (nerve BMObj)

/-- `N(BM^⊗) → N(Fin∗)`. -/
def bmProj : bmNerve.{u} ⟶ SSet.finPointedNerve.{u} :=
  SSet.uliftFunctor.map (nerveMap (BMObj.toAss ⋙ Ass.toFinPointed))

/-- `rev` on `N(BM^⊗)`. -/
def bmReverse : bmNerve.{u} ⟶ bmNerve.{u} := SSet.uliftFunctor.map (nerveMap BMObj.reverse)

/-- The algebra colours `N(Assoc^⊗) → N(BM^⊗)`. -/
def bmAlg (i : Fin 2) : SSet.assNerve.{u} ⟶ bmNerve.{u} :=
  SSet.uliftFunctor.map (nerveMap (BMObj.ofAlg i))

/-- The module colour `m`, over `⟨1⟩`. -/
def bmModVertex : bmNerve.{u} _⦋0⦌ := ULift.up (ComposableArrows.mk₀ ⟨1, fun _ => .md⟩)

theorem bmReverse_comp_bmProj : bmReverse.{u} ≫ bmProj.{u} = bmProj := rfl

theorem bmReverse_comp_bmReverse : bmReverse.{u} ≫ bmReverse.{u} = 𝟙 _ := by
  change SSet.uliftFunctor.map (nerveMap (BMObj.reverse ⋙ BMObj.reverse)) = _
  rw [BMObj.reverse_reverse]
  rfl

theorem isCocartesianEdge_bmReverse {e : bmNerve.{u} _⦋1⦌}
    (he : SSet.IsCocartesianEdge bmProj e) : SSet.IsCocartesianEdge bmProj (bmReverse.app _ e) := by
  intro n σ τ hσ sq
  have hσ' : (σ ≫ bmReverse).app _ (SSet.horn.edge (n + 2) 0 0 1 (Fin.zero_le _) (by
      rw [Finset.insert_eq_of_mem (Finset.mem_insert_self _ _)]
      exact Finset.card_le_two.trans (by omega))) = e := by
    rw [NatTrans.comp_app_apply, hσ, ← NatTrans.comp_app_apply, bmReverse_comp_bmReverse]
    rfl
  obtain ⟨⟨l⟩⟩ := he n (σ ≫ bmReverse) τ hσ'
    ⟨by rw [Category.assoc, bmReverse_comp_bmProj, sq.w]⟩
  refine ⟨⟨⟨l.l ≫ bmReverse, ?_, ?_⟩⟩⟩
  · rw [← Category.assoc, l.fac_left, Category.assoc, bmReverse_comp_bmReverse,
      Category.comp_id]
  · exact (congrArg (fun φ => l.l ≫ φ) bmReverse_comp_bmProj).trans l.fac_right

/-- The reversal involution of the bimodule ∞-operad `BM^⊗` (algebra colours `a₋`, `a₊`,
module colour `m`): fibres reversed, `a₋ ↔ a₊`.
See more: Lurie, Higher Algebra, Definition 4.3.1.1 and Construction 4.6.3.1.
Catalogue: ht-con-opposite-bimodule -/
def bmReversal : SSet.BimoduleReversal.{u} bmProj bmAlg bmModVertex where
  rev := bmReverse
  rev_p := bmReverse_comp_bmProj
  rev_rev := bmReverse_comp_bmReverse
  rev_inert e he := ⟨by
      rw [← NatTrans.comp_app_apply, bmReverse_comp_bmProj]; exact he.1,
    isCocartesianEdge_bmReverse he.2⟩
  col_rev i := by fin_cases i <;> rfl
  rev_c := rfl

open SSet Limits MonoidalCategory MonoidalClosed CartesianMonoidalCategory Opposite

/-- The simplex of a pullback with given components. -/
def pairElt {X Y Z : SSet.{u}} {f : X ⟶ Z} {g : Y ⟶ Z} {k : SimplexCategory} (x : X.obj (op k))
    (y : Y.obj (op k)) (h : f.app _ x = g.app _ y) : (pullback f g).obj (op k) :=
  yonedaEquiv (pullback.lift (yonedaEquiv.symm x) (yonedaEquiv.symm y)
    (by rw [yonedaEquiv_symm_comp, yonedaEquiv_symm_comp, h]))

theorem pairElt_fst {X Y Z : SSet.{u}} {f : X ⟶ Z} {g : Y ⟶ Z} {k : SimplexCategory}
    (x : X.obj (op k)) (y : Y.obj (op k)) (h : f.app _ x = g.app _ y) :
    (pullback.fst f g).app _ (pairElt x y h) = x := by
  rw [pairElt, ← yonedaEquiv_comp, pullback.lift_fst, Equiv.apply_symm_apply]

theorem pairElt_snd {X Y Z : SSet.{u}} {f : X ⟶ Z} {g : Y ⟶ Z} {k : SimplexCategory}
    (x : X.obj (op k)) (y : Y.obj (op k)) (h : f.app _ x = g.app _ y) :
    (pullback.snd f g).app _ (pairElt x y h) = y := by
  rw [pairElt, ← yonedaEquiv_comp, pullback.lift_snd, Equiv.apply_symm_apply]

theorem pullback_elt_ext {X Y Z : SSet.{u}} {f : X ⟶ Z} {g : Y ⟶ Z} {k : SimplexCategory}
    {a b : (pullback f g).obj (op k)} (h₁ : (pullback.fst f g).app _ a = (pullback.fst f g).app _ b)
    (h₂ : (pullback.snd f g).app _ a = (pullback.snd f g).app _ b) : a = b :=
  yonedaEquiv.symm.injective (pullback.hom_ext
    (by rw [yonedaEquiv_symm_comp, yonedaEquiv_symm_comp, h₁])
    (by rw [yonedaEquiv_symm_comp, yonedaEquiv_symm_comp, h₂]))

theorem pullback_cond_elt {X Y Z : SSet.{u}} {f : X ⟶ Z} {g : Y ⟶ Z} {k : SimplexCategoryᵒᵖ}
    (a : (pullback f g).obj k) :
    f.app _ ((pullback.fst f g).app _ a) = g.app _ ((pullback.snd f g).app _ a) := by
  rw [← NatTrans.comp_app_apply, pullback.condition, NatTrans.comp_app_apply]

theorem isCocartesianEdge_id' {X : SSet.{u}} (e : X _⦋1⦌) : IsCocartesianEdge (𝟙 X) e :=
  fun _ _ τ _ sq => ⟨⟨⟨τ, by rw [← sq.w, Category.comp_id], Category.comp_id _⟩⟩⟩

/-- An edge of `X ×_Z Y` with coCartesian components is coCartesian over `Z`. -/
theorem isCocartesianEdge_pullback {X Y Z : SSet.{u}} {f : X ⟶ Z} {g : Y ⟶ Z}
    {w : (pullback f g) _⦋1⦌} (h₁ : IsCocartesianEdge f ((pullback.fst f g).app _ w))
    (h₂ : IsCocartesianEdge g ((pullback.snd f g).app _ w)) :
    IsCocartesianEdge (pullback.snd f g ≫ g) w := by
  intro n σ τ hσ sq
  obtain ⟨⟨l₁⟩⟩ := h₁ n (σ ≫ pullback.fst f g) τ (by rw [← hσ]; rfl)
    ⟨by rw [Category.assoc, pullback.condition]; exact sq.w⟩
  obtain ⟨⟨l₂⟩⟩ := h₂ n (σ ≫ pullback.snd f g) τ (by rw [← hσ]; rfl)
    ⟨by rw [Category.assoc]; exact sq.w⟩
  refine ⟨⟨⟨pullback.lift l₁.l l₂.l (l₁.fac_right.trans l₂.fac_right.symm), ?_, ?_⟩⟩⟩
  · apply pullback.hom_ext
    · rw [Category.assoc, pullback.lift_fst, l₁.fac_left]
    · rw [Category.assoc, pullback.lift_snd, l₂.fac_left]
  · rw [← Category.assoc, pullback.lift_snd, l₂.fac_right]

theorem edgeOfArrowVertex_map' {X Y : SSet.{u}} (g : X ⟶ Y) (v : ((ihom Δ[1]).obj X) _⦋0⦌) :
    edgeOfArrowVertex (((ihom Δ[1]).map g).app _ v) = g.app _ (edgeOfArrowVertex v) := by
  have h : yonedaEquiv.symm (((ihom Δ[1]).map g).app _ v) =
      yonedaEquiv.symm v ≫ (ihom Δ[1]).map g := by
    apply yonedaEquiv.injective
    rw [yonedaEquiv_comp, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
  rw [edgeOfArrowVertex, edgeOfArrowVertex, h, uncurry_natural_right, ← Category.assoc,
    yonedaEquiv_comp]

theorem evalArrow_natural {X Y : SSet.{u}} (g : X ⟶ Y) (i : Fin 2) :
    (ihom Δ[1]).map g ≫ evalArrow Y i = evalArrow X i ≫ g := by
  rw [evalArrow, evalArrow, Category.assoc, ← ihom.ev_naturality, ← Category.assoc,
    ← Category.assoc]
  congr 1

theorem isSemiInertOver_assProj {e : assNerve.{u} _⦋1⦌} (he : IsSemiInertOver assProj e) :
    IsSemiInertOver (𝟙 finPointedNerve.{u}) (assProj.app _ e) :=
  ⟨he.1, fun _ _ _ h => ⟨h, isCocartesianEdge_id' _⟩⟩

theorem isInertOver_id_assProj {e : assNerve.{u} _⦋1⦌} (he : IsInertOver assProj e) :
    IsInertOver (𝟙 finPointedNerve.{u}) (assProj.app _ e) :=
  ⟨he.1, isCocartesianEdge_id' _⟩

theorem of_mem_largestWith' {X : SSet.{u}} {n : ℕ} {R : X _⦋n⦌ → Prop} {x : X _⦋n⦌}
    (hx : x ∈ (Subcomplex.largestWith X n R).obj (op ⦋n⦌)) : R x := by
  simp only [Subcomplex.largestWith, Subfunctor.sSup_obj, Set.sSup_eq_sUnion,
    Set.mem_sUnion] at hx
  obtain ⟨_, ⟨B, hB, rfl⟩, hxB⟩ := hx
  exact hB x hxB

theorem range_le_largestWith {X Y : SSet.{u}} {n : ℕ} {R : Y _⦋n⦌ → Prop} (g : X ⟶ Y)
    (h : ∀ x, R (g.app _ x)) : Subcomplex.range g ≤ Subcomplex.largestWith Y n R := by
  refine le_sSup fun s hs => ?_
  obtain ⟨x, rfl⟩ := hs
  exact h x

theorem nat_apply {X Y : SSet.{u}} (g : X ⟶ Y) {n m : SimplexCategoryᵒᵖ} (φ : n ⟶ m)
    (x : X.obj n) : g.app m (X.map φ x) = Y.map φ (g.app n x) :=
  ConcreteCategory.congr_hom (g.naturality φ) x

theorem mem_fullSubcomplex_iff' {X : SSet.{u}} (P : X _⦋0⦌ → Prop) {k : SimplexCategory}
    (s : X.obj (op k)) :
    s ∈ (X.fullSubcomplex P).obj (op k) ↔ ∀ f : ⦋0⦌ ⟶ k, P (X.map f.op s) := by
  simp [SSet.fullSubcomplex]

theorem of_mem_fullSubcomplex_zero {X : SSet.{u}} {P : X _⦋0⦌ → Prop} {x : X _⦋0⦌}
    (hx : x ∈ (X.fullSubcomplex P).obj (op ⦋0⦌)) : P x := by
  simpa using hx (𝟙 _)

theorem range_le_fullSubcomplex {X Y : SSet.{u}} {P : Y _⦋0⦌ → Prop} (g : X ⟶ Y)
    (h : ∀ x, P (g.app _ x)) : Subcomplex.range g ≤ Y.fullSubcomplex P := by
  rintro n _ ⟨x, rfl⟩ f
  rw [← nat_apply]
  exact h _

theorem yoneda_symm_app {X Y : SSet.{u}} (F : X ⟶ Y) {n : SimplexCategory} (x : X.obj (op n)) :
    yonedaEquiv.symm (F.app _ x) = yonedaEquiv.symm x ≫ F := by
  rw [Equiv.symm_apply_eq, yonedaEquiv_comp, Equiv.apply_symm_apply]

/-- `F : K_Ass → K_Comm`, `Fun(Δ¹, Assoc^⊗ → Comm^⊗)` on semi-inert arrows. -/
def assArrowMap : (semiInertArrowCategory assProj.{u} : SSet.{u}) ⟶
    (semiInertArrowCategory (𝟙 finPointedNerve.{u}) : SSet.{u}) :=
  Subcomplex.lift ((semiInertArrowCategory assProj).ι ≫ (ihom Δ[1]).map assProj)
    (range_le_fullSubcomplex _ fun x => by
      rw [NatTrans.comp_app_apply, edgeOfArrowVertex_map']
      exact isSemiInertOver_assProj (of_mem_fullSubcomplex_zero
        (P := fun v => IsSemiInertArrow assProj (edgeOfArrowVertex v)) x.2))

theorem assArrowMap_ι : assArrowMap.{u} ≫ (semiInertArrowCategory _).ι =
    (semiInertArrowCategory assProj).ι ≫ (ihom Δ[1]).map assProj := rfl

theorem assArrowMap_eval {n : SimplexCategoryᵒᵖ} (i : Fin 2)
    (y : (semiInertArrowCategory assProj.{u} : SSet.{u}).obj n) :
    (semiInertEval (𝟙 finPointedNerve.{u}) i).app _ (assArrowMap.app _ y) =
      assProj.app _ ((semiInertEval assProj i).app _ y) := by
  change ((semiInertArrowCategory assProj).ι ≫ (ihom Δ[1]).map assProj ≫
    evalArrow _ i).app _ y = _
  rw [evalArrow_natural]; rfl

variable {C : SSet.{u}} (q : C ⟶ finPointedNerve.{u})

/-- The value of the comparison at `(a, y)`: `(x(F y), e₁ y)` when `a^* o = e₀ y`. -/
def cmpValue {n : SimplexCategoryᵒᵖ}
    (x : (moduleOperad (𝟙 finPointedNerve.{u}) q : SSet.{u}).obj n) (o : assNerve.{u}.obj n)
    (k : SimplexCategory) (a : k ⟶ n.unop)
    (y : (semiInertArrowCategory assProj.{u} : SSet.{u}).obj (op k)) :
    Option ((pullback q assProj.{u}).obj (op k)) := by
  classical
  exact if assNerve.map a.op o = (semiInertEval assProj 0).app _ y then
    (x.1.1.1.1.2 k a (assArrowMap.app _ y)).pmap
      (fun c hc => pairElt c ((semiInertEval assProj 1).app _ y) hc)
      (fun c hc => (x.1.1.1.2.2.2 k a _ c hc).trans (assArrowMap_eval 1 y))
  else none

theorem cmpValue_some {n : SimplexCategoryᵒᵖ}
    {x : (moduleOperad (𝟙 finPointedNerve.{u}) q : SSet.{u}).obj n} {o : assNerve.{u}.obj n}
    {k : SimplexCategory} {a : k ⟶ n.unop}
    {y : (semiInertArrowCategory assProj.{u} : SSet.{u}).obj (op k)}
    {c : (pullback q assProj.{u}).obj (op k)} (h : cmpValue q x o k a y = some c) :
    assNerve.map a.op o = (semiInertEval assProj 0).app _ y ∧
      ∃ c₀, x.1.1.1.1.2 k a (assArrowMap.app _ y) = some c₀ ∧
        (pullback.fst q assProj).app _ c = c₀ ∧
        (pullback.snd q assProj).app _ c = (semiInertEval assProj 1).app _ y := by
  unfold cmpValue at h
  split_ifs at h with h1
  · obtain ⟨c₀, hp, hc₀, rfl⟩ := Option.pmap_eq_some_iff.1 h
    exact ⟨h1, c₀, hc₀, pairElt_fst _ _ _, pairElt_snd _ _ _⟩

/-- The simplex of `Mod-bar^Assoc(C ×_Comm Assoc)^⊗` of `(x, o)`. -/
def cmpElt {n : SimplexCategoryᵒᵖ}
    (x : (moduleOperad (𝟙 finPointedNerve.{u}) q : SSet.{u}).obj n) (o : assNerve.{u}.obj n)
    (hxo : x.1.1.1.1.1 = assProj.app n o) :
    (modObjectsTilde assProj.{u} (pullback.snd q assProj)).obj n :=
  ⟨(o, cmpValue q x o), fun k a y => by
      classical
      change (cmpValue q x o k a y).isSome = true ↔ assNerve.map a.op o = _
      unfold cmpValue
      by_cases h1 : assNerve.map a.op o = (semiInertEval assProj 0).app _ y
      · rw [if_pos h1, Option.isSome_pmap]
        refine iff_of_true ((x.1.1.1.2.1 k a _).2 ?_) h1
        rw [hxo, assArrowMap_eval, ← h1]
        exact (nat_apply assProj a.op o).symm
      · rw [if_neg h1]
        exact iff_of_false (by simp) h1,
    fun k j b a y c h => by
      classical
      obtain ⟨h1, c₀, hc₀, hf, hs⟩ := cmpValue_some q h
      have h1' : assNerve.map (b ≫ a).op o =
          (semiInertEval assProj 0).app _
            ((semiInertArrowCategory assProj : SSet).map b.op y) := by
        rw [op_comp, Functor.map_comp_apply, h1, nat_apply]
      have hF : assArrowMap.app _ ((semiInertArrowCategory assProj : SSet).map b.op y) =
          (semiInertArrowCategory _ : SSet).map b.op (assArrowMap.app _ y) := nat_apply _ _ _
      have hx := x.1.1.1.2.2.1 k j b a _ c₀ hc₀
      change cmpValue q x o j (b ≫ a) _ = _
      unfold cmpValue
      rw [if_pos h1', Option.pmap_eq_some_iff]
      have hx' : x.1.1.1.1.2 j (b ≫ a) (assArrowMap.app _
          ((semiInertArrowCategory assProj : SSet).map b.op y)) = some (C.map b.op c₀) := by
        rw [hF]; exact hx
      refine ⟨_, (x.1.1.1.2.2.2 j (b ≫ a) _ _ hx').trans (assArrowMap_eval 1 _), hx',
        pullback_elt_ext ?_ ?_⟩
      · rw [pairElt_fst, nat_apply, hf]
      · rw [pairElt_snd, nat_apply, hs, nat_apply],
    fun k a y c h => (cmpValue_some q h).2.choose_spec.2.2⟩

theorem cmpElt_congr {n : SimplexCategoryᵒᵖ}
    {x x' : (moduleOperad (𝟙 finPointedNerve.{u}) q : SSet.{u}).obj n} {o o' : assNerve.{u}.obj n}
    (hx : x = x') (ho : o = o') (h : x.1.1.1.1.1 = assProj.app n o)
    (h' : x'.1.1.1.1.1 = assProj.app n o') : cmpElt q x o h = cmpElt q x' o' h' := by
  subst hx ho; rfl

theorem cmpElt_map {n m : SimplexCategoryᵒᵖ} (φ : n ⟶ m)
    (x : (moduleOperad (𝟙 finPointedNerve.{u}) q : SSet.{u}).obj n) (o : assNerve.{u}.obj n)
    (h : x.1.1.1.1.1 = assProj.app n o) (h') :
    cmpElt q ((moduleOperad (𝟙 finPointedNerve.{u}) q : SSet.{u}).map φ x) (assNerve.map φ o) h' =
      (modObjectsTilde assProj.{u} (pullback.snd q assProj)).map φ (cmpElt q x o h) := by
  refine Subtype.ext (Prod.ext rfl (funext fun k => funext fun a => funext fun y => ?_))
  change cmpValue q _ _ k a y = cmpValue q x o k (a ≫ φ.unop) y
  have e : assNerve.map a.op (assNerve.map φ o) = assNerve.map (a ≫ φ.unop).op o := by
    rw [op_comp, Quiver.Hom.op_unop, Functor.map_comp_apply]
  unfold cmpValue
  simp only [e]
  rfl

/-- `Mod^Comm(C)^⊗ ×_{Comm^⊗} Assoc^⊗`. -/
abbrev cmpSource : SSet.{u} := pullback (moduleOperadProj (𝟙 finPointedNerve.{u}) q) assProj.{u}

/-- The comparison into `Mod-bar~^Assoc(C ×_Comm Assoc)^⊗`. -/
def cmpMap : cmpSource q ⟶ modObjectsTilde assProj.{u} (pullback.snd q assProj) where
  app n := ↾fun z => cmpElt q ((pullback.fst _ _ : cmpSource q ⟶ _).app n z)
    ((pullback.snd _ _ : cmpSource q ⟶ _).app n z) (pullback_cond_elt z)
  naturality n m φ := by
    refine ConcreteCategory.hom_ext _ _ fun z => ?_
    have h := pullback_cond_elt z
    have h' : (((moduleOperad (𝟙 finPointedNerve.{u}) q : SSet.{u}).map φ
        ((pullback.fst _ _ : cmpSource q ⟶ _).app n z)).1.1.1.1.1 = assProj.app m (assNerve.map φ
          ((pullback.snd _ _ : cmpSource q ⟶ _).app n z))) := by
      rw [nat_apply]; exact congrArg (finPointedNerve.map φ) h
    exact (cmpElt_congr q (nat_apply _ φ z) (nat_apply _ φ z)
      (pullback_cond_elt ((cmpSource q).map φ z)) h').trans (cmpElt_map q φ _ _ h h')

theorem isCocartesianEdge_comp_id {X Y : SSet.{u}} {g : X ⟶ Y} {e : X _⦋1⦌}
    (h : IsCocartesianEdge (g ≫ 𝟙 Y) e) : IsCocartesianEdge g e := by
  rwa [Category.comp_id] at h

theorem cmpMap_inert (z : (cmpSource q) _⦋0⦌) : ∀ (a : ⦋1⦌ ⟶ ⦋0⦌) y c,
    semiInertArrowCategory.IsInert assProj.{u} y →
    ((cmpMap q).app _ z).1.2 ⦋1⦌ a y = some c →
      IsInertOver (pullback.snd q assProj ≫ assProj) c := by
  intro a y c hy hc
  obtain ⟨-, c₀, hc₀, hf, hs⟩ := cmpValue_some q hc
  have hx := (of_mem_fullSubcomplex_zero
    (P := fun (p : (modObjectsTilde (𝟙 finPointedNerve.{u}) q) _⦋0⦌) => ∀ (a : ⦋1⦌ ⟶ ⦋0⦌) y c,
      semiInertArrowCategory.IsInert (𝟙 finPointedNerve.{u}) y → p.1.2 ⦋1⦌ a y = some c →
        IsInertOver (q ≫ 𝟙 _) c) ((pullback.fst _ _ : cmpSource q ⟶ _).app _ z).1.1.2)
    a _ c₀ ⟨by rw [assArrowMap_eval]; exact isInertOver_id_assProj hy.1,
      by rw [assArrowMap_eval]; exact isInertOver_id_assProj hy.2⟩ hc₀
  refine ⟨?_, isCocartesianEdge_pullback ?_ ?_⟩
  · rw [NatTrans.comp_app_apply, hs]; exact hy.2.1
  · rw [hf]; exact isCocartesianEdge_comp_id hx.2
  · rw [hs]; exact hy.2.2

/-- The comparison into `Mod-bar^Assoc(C ×_Comm Assoc)^⊗`. -/
def cmpBar : cmpSource q ⟶ (modObjects assProj.{u} (pullback.snd q assProj) : SSet.{u}) :=
  Subcomplex.lift (cmpMap q) (range_le_fullSubcomplex _ fun z => cmpMap_inert q z)

theorem uncurry_const_base {A S : SSet.{u}} (f : A ⟶ S) :
    uncurry (const (X := Δ[0]) (SSet.yonedaEquiv (curry (fst A Δ[0] ≫ f)))) = fst A Δ[0] ≫ f := by
  rw [← yonedaEquiv_symm_zero, Equiv.symm_apply_apply, uncurry_curry]

/-- `uncurry` of the first projection of `Fun_S(A, C)` lies over `f`. -/
theorem uncurry_relFst {A S : SSet.{u}} (f : A ⟶ S) (p : C ⟶ S) :
    uncurry (pullback.fst _ _ : relativeFunctorSpace f p ⟶ (ihom A).obj C) ≫ p =
      fst A _ ≫ f := by
  have h : (pullback.fst _ _ : relativeFunctorSpace f p ⟶ _) ≫ (ihom A).map p =
      pullback.snd _ _ ≫ const (SSet.yonedaEquiv (curry (fst A Δ[0] ≫ f))) :=
    pullback.condition
  rw [← uncurry_natural_right, h, uncurry_natural_left, uncurry_const_base, whiskerLeft_fst_assoc]

/-- The map `W → Fun_S(A, C)` of a map `A × W → C` over `f`. -/
def relLift {A S W : SSet.{u}} {f : A ⟶ S} {p : C ⟶ S} (G : A ⊗ W ⟶ C)
    (hG : G ≫ p = fst A W ≫ f) : W ⟶ relativeFunctorSpace f p :=
  pullback.lift (curry G) (stdSimplex.isTerminalObj₀.from W) (uncurry_injective (by
    rw [uncurry_natural_right, uncurry_curry, hG, uncurry_natural_left, uncurry_const_base,
      whiskerLeft_fst_assoc]))

theorem relLift_fst {A S W : SSet.{u}} {f : A ⟶ S} {p : C ⟶ S} (G : A ⊗ W ⟶ C)
    (hG : G ≫ p = fst A W ≫ f) : relLift G hG ≫ pullback.fst _ _ = curry G :=
  pullback.lift_fst _ _ _

theorem toHom_relLift {A S W : SSet.{u}} {f : A ⟶ S} {p : C ⟶ S} (G : A ⊗ W ⟶ C)
    (hG : G ≫ p = fst A W ≫ f) (x : W _⦋0⦌) :
    relativeFunctorSpace.toHom ((relLift G hG).app _ x) =
      lift (𝟙 A) (stdSimplex.isTerminalObj₀.from A) ≫ (A ◁ yonedaEquiv.symm x) ≫ G := by
  simp only [relativeFunctorSpace.toHom, homOfVertex, yoneda_symm_app, Category.assoc,
    relLift_fst, uncurry_natural_left, uncurry_curry]

theorem toHom_eq {A S : SSet.{u}} {f : A ⟶ S} {p : C ⟶ S}
    (v : (relativeFunctorSpace f p) _⦋0⦌) :
    relativeFunctorSpace.toHom v = lift (𝟙 A) (stdSimplex.isTerminalObj₀.from A) ≫
      (A ◁ yonedaEquiv.symm v) ≫ uncurry (pullback.fst _ _) := by
  simp only [relativeFunctorSpace.toHom, homOfVertex, yoneda_symm_app, uncurry_natural_left]

/-- `Assoc^⊗ × Fun_Comm(Comm^⊗, C^⊗) → C^⊗ ×_Comm Assoc^⊗`, `(x, A) ↦ (A(p x), x)`. -/
def algBaseChangeMap :
    assNerve.{u} ⊗ relativeFunctorSpace (𝟙 finPointedNerve.{u}) q ⟶ pullback q assProj.{u} :=
  pullback.lift ((assProj ▷ _) ≫ uncurry (pullback.fst _ _)) (fst _ _) (by
    rw [Category.assoc, uncurry_relFst, Category.comp_id, whiskerRight_fst])

theorem algBaseChangeMap_fst_app {k : SimplexCategory} (b : assNerve.{u}.obj (op k))
    (w : (relativeFunctorSpace (𝟙 finPointedNerve.{u}) q).obj (op k)) :
    (pullback.fst q assProj).app _ ((algBaseChangeMap q).app _
      (show (assNerve.{u} ⊗ relativeFunctorSpace (𝟙 finPointedNerve.{u}) q).obj (op k) from
        (b, w))) =
      (uncurry (pullback.fst ((ihom finPointedNerve.{u}).map q) _ :
        relativeFunctorSpace (𝟙 finPointedNerve.{u}) q ⟶ _)).app _
        (show (finPointedNerve.{u} ⊗ relativeFunctorSpace (𝟙 finPointedNerve.{u}) q).obj (op k)
          from (assProj.app _ b, w)) := by
  rw [← NatTrans.comp_app_apply, algBaseChangeMap, pullback.lift_fst]
  rfl

theorem algBaseChangeMap_snd_app {k : SimplexCategory} (b : assNerve.{u}.obj (op k))
    (w : (relativeFunctorSpace (𝟙 finPointedNerve.{u}) q).obj (op k)) :
    (pullback.snd q assProj).app _ ((algBaseChangeMap q).app _
      (show (assNerve.{u} ⊗ relativeFunctorSpace (𝟙 finPointedNerve.{u}) q).obj (op k) from
        (b, w))) = b := by
  rw [← NatTrans.comp_app_apply, algBaseChangeMap, pullback.lift_snd]
  rfl

/-- `Fun_Comm(Comm^⊗, C^⊗) → Fun_Ass(Assoc^⊗, C^⊗ ×_Comm Assoc^⊗)`, `A ↦ (A ∘ p, id)`. -/
def algBaseChange : relativeFunctorSpace (𝟙 finPointedNerve.{u}) q ⟶
    relativeFunctorSpace (𝟙 assNerve.{u}) (pullback.snd q assProj) :=
  relLift (algBaseChangeMap q) (by rw [algBaseChangeMap, pullback.lift_snd, Category.comp_id])

theorem toHom_algBaseChange_fst (v : (relativeFunctorSpace (𝟙 finPointedNerve.{u}) q) _⦋0⦌) :
    relativeFunctorSpace.toHom ((algBaseChange q).app _ v) ≫ pullback.fst q assProj =
      assProj ≫ relativeFunctorSpace.toHom v := by
  rw [algBaseChange, toHom_relLift, toHom_eq, Category.assoc, Category.assoc, algBaseChangeMap,
    pullback.lift_fst, ← Category.assoc, ← Category.assoc, ← Category.assoc, ← Category.assoc]
  congr 1

theorem toHom_algBaseChange_snd (v : (relativeFunctorSpace (𝟙 finPointedNerve.{u}) q) _⦋0⦌) :
    relativeFunctorSpace.toHom ((algBaseChange q).app _ v) ≫ pullback.snd q assProj = 𝟙 _ := by
  rw [algBaseChange, toHom_relLift, Category.assoc, Category.assoc, algBaseChangeMap,
    pullback.lift_snd, whiskerLeft_fst, lift_fst]

theorem algBaseChange_inert (v : (relativeFunctorSpace (𝟙 finPointedNerve.{u}) q) _⦋0⦌)
    (hv : ∀ e, IsInertOver (𝟙 finPointedNerve.{u}) e →
      IsInertOver (q ≫ 𝟙 _) ((relativeFunctorSpace.toHom v).app _ e))
    (e : assNerve.{u} _⦋1⦌) (he : IsInertOver assProj.{u} e) :
    IsInertOver (pullback.snd q assProj ≫ assProj)
      ((relativeFunctorSpace.toHom ((algBaseChange q).app _ v)).app _ e) := by
  have h1 : (pullback.fst q assProj).app _
      ((relativeFunctorSpace.toHom ((algBaseChange q).app _ v)).app _ e) =
        (relativeFunctorSpace.toHom v).app _ (assProj.app _ e) := by
    rw [← NatTrans.comp_app_apply, toHom_algBaseChange_fst]; rfl
  have h2 : (pullback.snd q assProj).app _
      ((relativeFunctorSpace.toHom ((algBaseChange q).app _ v)).app _ e) = e := by
    rw [← NatTrans.comp_app_apply, toHom_algBaseChange_snd]; rfl
  refine ⟨?_, isCocartesianEdge_pullback ?_ ?_⟩
  · rw [NatTrans.comp_app_apply, h2]; exact he.1
  · rw [h1]; exact isCocartesianEdge_comp_id (hv _ (isInertOver_id_assProj he)).2
  · rw [h2]; exact he.2

/-- `CAlg(C) = Alg_{/Comm}(C) → Alg_{/Assoc}(C ×_Comm Assoc)`. -/
def algBaseChangeAlg : (algSections (𝟙 finPointedNerve.{u}) q : SSet.{u}) ⟶
    (algSections assProj.{u} (pullback.snd q assProj) : SSet.{u}) :=
  Subcomplex.lift ((algSections (𝟙 _) q).ι ≫ algBaseChange q) (range_le_largestWith _ fun x =>
    algBaseChange_inert q x.1 (of_mem_largestWith' (n := 0)
      (R := fun v => ∀ e, IsInertOver (𝟙 finPointedNerve.{u}) e →
        IsInertOver (q ≫ 𝟙 _) ((relativeFunctorSpace.toHom v).app _ e)) x.2))

/-- The algebra coordinate of the comparison, `(M, A, o) ↦ A ∘ p`. -/
def cmpAlg : cmpSource q ⟶ (algSections assProj.{u} (pullback.snd q assProj) : SSet.{u}) :=
  pullback.fst _ _ ≫ (moduleOperad (𝟙 _) q).ι ≫ snd _ _ ≫ algBaseChangeAlg q

theorem uncurry_yoneda_app {W A D : SSet.{u}} (F : W ⟶ (ihom A).obj D) {n k : SimplexCategory}
    (v : W.obj (op n)) (b : A.obj (op k)) (a : k ⟶ n) :
    (uncurry (yonedaEquiv.symm (F.app _ v))).app _ (b, stdSimplex.objEquiv.symm a) =
      (uncurry F).app _ (b, W.map a.op v) := by
  rw [yoneda_symm_app, uncurry_natural_left]
  rfl

theorem of_mem_modObjectsOperad {O : SSet.{u}} {pO : O ⟶ finPointedNerve.{u}} {D : SSet.{u}}
    {p : D ⟶ O} {n : SimplexCategoryᵒᵖ} {s : ((modObjects pO p : SSet.{u}) ⊗
      (algSections pO p : SSet.{u})).obj n} (hs : s ∈ (modObjectsOperad pO p).obj n) :
    ∀ k a y c, y ∈ (nullArrows pO).obj (op k) →
    s.1.1.1.2 k a y = some c → c = (uncurry (yonedaEquiv.symm ((algSections.toFun p).app _
      s.2.1))).app _ ((semiInertArrowCategory.eval pO 1).app _ y, stdSimplex.objEquiv.symm a) := by
  rw [modObjectsOperad, Subfunctor.sSup_obj] at hs
  obtain ⟨_, ⟨T, hT, rfl⟩, hsT⟩ := hs
  exact hT _ s hsT

theorem cmp_null (n : SimplexCategoryᵒᵖ) (z : (cmpSource q).obj n) :
    ∀ k a y c, y ∈ (nullArrows assProj.{u}).obj (op k) →
    ((cmpMap q).app n z).1.2 k a y = some c →
    c = (uncurry (yonedaEquiv.symm ((algSections.toFun (pullback.snd q assProj)).app _
      ((cmpAlg q).app n z).1))).app _
        ((semiInertArrowCategory.eval assProj 1).app _ y, stdSimplex.objEquiv.symm a) := by
  intro k a y c hy hc
  obtain ⟨-, c₀, hc₀, hf, hs⟩ := cmpValue_some q hc
  have hnull : assArrowMap.app _ y ∈ (nullArrows (𝟙 finPointedNerve.{u})).obj (op k) := by
    rw [nullArrows, mem_fullSubcomplex_iff'] at hy ⊢
    intro g
    have hE : edgeOfArrowVertex ((semiInertArrowCategory (𝟙 finPointedNerve.{u})).ι.app _
        ((semiInertArrowCategory _ : SSet).map g.op (assArrowMap.app _ y))) =
        assProj.app _ (edgeOfArrowVertex ((semiInertArrowCategory assProj).ι.app _
          ((semiInertArrowCategory assProj : SSet).map g.op y))) := by
      rw [← nat_apply assArrowMap, ← edgeOfArrowVertex_map']; rfl
    rw [hE]
    exact hy g
  have h₀ := of_mem_modObjectsOperad ((pullback.fst _ _ : cmpSource q ⟶ _).app _ z).2 k a _ c₀
    hnull hc₀
  change c = (uncurry (yonedaEquiv.symm ((algBaseChange q ≫ pullback.fst _ _).app _ _))).app _ _
  rw [algBaseChange, relLift_fst, uncurry_yoneda_app, uncurry_curry]
  rw [uncurry_yoneda_app, assArrowMap_eval] at h₀
  refine pullback_elt_ext ?_ ?_
  · rw [hf, h₀]; exact (algBaseChangeMap_fst_app q _ _).symm
  · rw [hs]; exact (algBaseChangeMap_snd_app q _ _).symm

/-- The comparison `Mod^Comm(C)^⊗ ×_{Comm^⊗} Assoc^⊗ → Mod^Assoc(C ×_Comm Assoc)^⊗`. -/
def cmpMapLift : cmpSource q ⟶ (moduleOperad assProj.{u} (pullback.snd q assProj) : SSet.{u}) :=
  Subcomplex.lift (lift (cmpBar q) (cmpAlg q)) (le_sSup fun n s hs => by
    obtain ⟨z, rfl⟩ := hs
    exact cmp_null q n z)

/-- The comparison functor of HA 4.5.1.2 for `Assoc^⊗ → Comm^⊗`, for any `q : C^⊗ → Comm^⊗`. -/
def assComparison : ModuleOperadComparison (𝟙 finPointedNerve.{u}) q assProj assProj where
  arrowMap := assArrowMap
  arrowMap_ι := assArrowMap_ι
  map := cmpMapLift q
  map_proj := rfl
  map_value n z k a y c h := by
    obtain ⟨-, c₀, hc₀, hf, -⟩ := cmpValue_some q h
    rw [hf]; exact hc₀
  map_algebra n z := by
    obtain ⟨n⟩ := n
    change uncurry (yonedaEquiv.symm ((algBaseChange q ≫ pullback.fst _ _).app _ _)) ≫ _ = _
    rw [algBaseChange, relLift_fst, yoneda_symm_app, uncurry_natural_left, uncurry_curry,
      Category.assoc, algBaseChangeMap, pullback.lift_fst, ← Category.assoc, whisker_exchange,
      Category.assoc, ← uncurry_natural_left, ← yoneda_symm_app]
    rfl

/-- Pushing an `n`-tuple along a based map, taking the maximum over fibres. -/
def maxPush {X Y : FinPointed} (f : X ⟶ Y) (a : Fin X → ℕ) (j : Fin Y) : ℕ :=
  (Finset.univ.filter fun i => f.hom.toFun (some i) = some j).sup a

theorem maxPush_id_le (X : FinPointed) (a : Fin X → ℕ) (j : Fin X) : maxPush (𝟙 X) a j ≤ a j :=
  Finset.sup_le fun i hi => by
    obtain rfl : i = j := Option.some.inj (Finset.mem_filter.1 hi).2
    exact le_rfl

theorem maxPush_mono {X Y : FinPointed} (f : X ⟶ Y) {a b : Fin X → ℕ} (h : ∀ i, a i ≤ b i)
    (j : Fin Y) : maxPush f a j ≤ maxPush f b j :=
  Finset.sup_mono_fun fun i _ => h i

theorem maxPush_comp_le {X Y Z : FinPointed} (f : X ⟶ Y) (g : Y ⟶ Z) (a : Fin X → ℕ)
    (l : Fin Z) : maxPush (f ≫ g) a l ≤ maxPush g (maxPush f a) l := by
  refine Finset.sup_le fun i hi => ?_
  have hi : g.hom.toFun (f.hom.toFun (some i)) = some l := (Finset.mem_filter.1 hi).2
  cases hf : f.hom.toFun (some i) with
  | none => rw [hf, g.hom.map_point] at hi; exact absurd hi (by simp)
  | some k =>
    rw [hf] at hi
    exact (Finset.le_sup (f := a) (Finset.mem_filter.2 ⟨Finset.mem_univ _, hf⟩)).trans
      (Finset.le_sup (f := maxPush f a) (Finset.mem_filter.2 ⟨Finset.mem_univ _, hi⟩))

/-- An object of `(ℕ, ≤, max, 0)^⊗`: `⟨n⟩` and `a : ℕⁿ`. -/
structure MaxObj where
  /-- The underlying `⟨n⟩`. -/
  n : ℕ
  /-- The entries. -/
  val : Fin n → ℕ

/-- `(ℕ, ≤, max, 0)^⊗` as a category over `Fin∗` (HA Construction 2.0.0.1). -/
instance : Category MaxObj where
  Hom X Y := {f : FinPointed.of X.n ⟶ FinPointed.of Y.n // ∀ j, maxPush f X.val j ≤ Y.val j}
  id X := ⟨𝟙 _, maxPush_id_le _ X.val⟩
  comp f g := ⟨f.1 ≫ g.1, fun l => (maxPush_comp_le f.1 g.1 _ l).trans
    ((maxPush_mono g.1 f.2 l).trans (g.2 l))⟩
  id_comp f := Subtype.ext (Category.id_comp f.1)
  comp_id f := Subtype.ext (Category.comp_id f.1)
  assoc f g h := Subtype.ext (Category.assoc f.1 g.1 h.1)

/-- The projection `(ℕ, ≤, max, 0)^⊗ ⥤ Fin∗`. -/
def MaxObj.proj : MaxObj ⥤ FinPointed where
  obj X := FinPointed.of X.n
  map f := f.1

/-- `N((ℕ, ≤, max, 0)^⊗)`. -/
abbrev maxTotal : SSet.{0} := uliftFunctor.{0}.obj (nerve MaxObj)

/-- `(ℕ, ≤, max, 0)^⊗ ⟶ N(Fin∗)`. -/
def maxProj : maxTotal ⟶ finPointedNerve.{0} := uliftFunctor.map (nerveMap MaxObj.proj)

/-- The commutative algebra `n` of `(ℕ, ≤, max, 0)`: its multiplication over the fold
`⟨2⟩ → ⟨1⟩` is `max n n ≤ n`. -/
def maxMul (n : ℕ) : (⟨2, fun _ => n⟩ : MaxObj) ⟶ ⟨1, fun _ => n⟩ :=
  ⟨FinPointed.fold 2, fun _ => Finset.sup_le fun _ _ => le_rfl⟩

/-- The action `max n M ≤ M` of the algebra `n` on a module `M ≥ n`. -/
def maxAct {n M : ℕ} (h : n ≤ M) : (⟨2, ![n, M]⟩ : MaxObj) ⟶ ⟨1, fun _ => M⟩ :=
  ⟨FinPointed.fold 2, fun _ => Finset.sup_le fun i _ => by fin_cases i <;> simp [h]⟩

/-- The comparison functor `Mod^Comm(C)^⊗ ×_{Comm^⊗} Assoc^⊗ → Mod^Assoc(C ×_Comm Assoc)^⊗` of
HA 4.5.1.2 along `Assoc^⊗ → Comm^⊗`, for the symmetric monoidal poset `C = (ℕ, ≤, max, 0)`
(commutative algebras: every `n`; modules over `n`: every `M ≥ n`).
See more: Lurie, Higher Algebra, Remark 4.5.1.2 and Construction 2.0.0.1.
Catalogue: ht-con-modo-c-and-the-comparison-functor-to-modo-c -/
def maxComparison : ModuleOperadComparison (𝟙 finPointedNerve.{0}) maxProj assProj assProj :=
  assComparison maxProj

end HT.Witnesses.AlgebraicTopology.Quasicategory.Algebra.Bimodule.Basic
