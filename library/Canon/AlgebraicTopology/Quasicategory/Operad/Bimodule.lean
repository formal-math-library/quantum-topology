import Canon.AlgebraicTopology.Quasicategory.Operad.Monoidal
import Canon.AlgebraicTopology.Quasicategory.Operad.Module
import Canon.AlgebraicTopology.Quasicategory.Ambidexterity.BeckChevalley
import Mathlib.RingTheory.TensorProduct.Basic
import Mathlib.Algebra.Category.ModuleCat.Basic

/-!
# Bimodules over associative algebras

Associative algebras and bimodules in a fibration `q : C⊗ ⟶ Assoc⊗` of `∞`-operads, organised by
the category `Tens⊗` of chains of algebras and bimodules and by its model `Step` (Lurie, Higher
Algebra, Section 4.4.1), the fold map `LM⊗ ⥤ Assoc⊗` by which an algebra `A` is a left module over
`A ⊗ Aʳᵉᵛ` (Construction 4.6.3.7), and balanced bimodules over a ring (Definition 7.5.2.1).

## Main definitions

* `CategoryTheory.LM.FoldMap`: the fold map.
* `CategoryTheory.Tens`: chains of algebras and bimodules.
* `SSet.bimoduleBar`: the `∞`-category of chains of algebras and bimodules in `C`.
* `SSet.bimoduleObjects`: the `∞`-category of bimodules in `C`.
* `ModuleCat.Balanced`: the balanced bimodules over a ring.
-/

universe u

open CategoryTheory Limits MonoidalCategory MonoidalClosed CartesianMonoidalCategory Simplicial
  Opposite TensorProduct

noncomputable section

namespace CategoryTheory

/-- The points of the algebra colour of an object of `LM⊗`, in increasing order. -/
def LM.aPoints (x : LM) : List (Fin x.n) := (List.finRange x.n).filter (x.col · = .a)

/-- The copy of a point `i` of the algebra colour among the points of the fold `⟨n + k⟩` of an
object of `LM⊗` with `n` points, `k` of them of the algebra colour; no point for the module
colour. -/
def LM.foldCopy (x : LM) (i : Fin x.n) : Option (Fin (x.n + x.aPoints.length)) :=
  if h : x.n + x.aPoints.idxOf i < x.n + x.aPoints.length then some ⟨_, h⟩ else none

/-- The fold of a map `α` of `LM⊗` on points: `α` on the points themselves, while the copy of `i`
goes to `α i` if that point has the module colour, and to the copy of `α i` otherwise. -/
def LM.foldBase {x y : LM} (α : x ⟶ y) (p : Fin (x.n + x.aPoints.length)) :
    Option (Fin (y.n + y.aPoints.length)) :=
  if h : p.val < x.n then ((LM.Hom.toAss α).toFun ⟨p, h⟩).map (Fin.castAdd _)
  else (x.aPoints[p.val - x.n]?).bind fun i => ((LM.Hom.toAss α).toFun i).bind fun j =>
    if y.col j = .m then some (Fin.castAdd _ j) else y.foldCopy j

/-- The ordered fibres of the fold of a map `α` of `LM⊗`. Over a point of the module colour: the
fibre of `α`, then the copies of its points in the reverse order. Over a point of the algebra
colour: the fibre of `α`; over its copy: the copies, in the reverse order. -/
def LM.foldFibre {x y : LM} (α : x ⟶ y) (j : Fin (y.n + y.aPoints.length)) :
    List (Fin (x.n + x.aPoints.length)) :=
  if h : j.val < y.n then ((LM.Hom.toAss α).fibre ⟨j, h⟩).map (Fin.castAdd _) ++
    if y.col ⟨j, h⟩ = .m then ((LM.Hom.toAss α).fibre ⟨j, h⟩).reverse.filterMap x.foldCopy else []
  else ((y.aPoints[j.val - y.n]?).map fun j₀ =>
    ((LM.Hom.toAss α).fibre j₀).reverse.filterMap x.foldCopy).getD []

/-- The **fold map** `LM⊗ ⥤ Assoc⊗` on morphisms: `LM.foldBase` on points and `LM.foldFibre` on
fibres, compatible with identities and composition. -/
structure LM.FoldMap where
  /-- The fold of a morphism. -/
  map {x y : LM} (α : x ⟶ y) : Ass.Hom (x.n + x.aPoints.length) (y.n + y.aPoints.length)
  /-- The fold keeps identities. -/
  map_id (x : LM) : map (𝟙 x) = 𝟙 (show Assoc from x.n + x.aPoints.length)
  /-- The fold keeps composition. -/
  map_comp {x y z : LM} (α : x ⟶ y) (β : y ⟶ z) : map (α ≫ β) =
    @CategoryStruct.comp Assoc _ (x.n + x.aPoints.length) (y.n + y.aPoints.length)
      (z.n + z.aPoints.length) (map α) (map β)
  /-- The map on points. -/
  map_base {x y : LM} (α : x ⟶ y) (p) : (map α).toFinPointed.hom.toFun (some p) = LM.foldBase α p
  /-- The ordered fibres. -/
  map_fibre {x y : LM} (α : x ⟶ y) : (map α).fibre = LM.foldFibre α

/-- The fold map as a functor `LM⊗ ⥤ Assoc⊗`. -/
def LM.FoldMap.toFunctor (F : LM.FoldMap) : LM ⥤ Assoc where
  obj x := show Assoc from x.n + x.aPoints.length
  map α := F.map α
  map_id := F.map_id
  map_comp := F.map_comp

/-- The map `⟨n + k⟩ ⟶ ⟨n⟩` that sends each point and its copy to the point; it is natural in the
object of `LM⊗`. -/
def LM.foldCounit (x : LM) : FinPointed.of (x.n + x.aPoints.length) ⟶ FinPointed.of x.n :=
  FinPointed.ofPartial fun p => if h : p.val < x.n then some ⟨p, h⟩ else x.aPoints[p.val - x.n]?

/-- An object `(⟨n⟩, [k], c₋, c₊)` of `Tens⊗`: a point `i` with `c₋ i = c₊ i` has the colour of the
algebra `A_{c₋ i}`, and one with `c₊ i = c₋ i + 1` that of an `A_{c₋ i}`-`A_{c₊ i}`-bimodule. -/
structure Tens : Type where
  /-- The number of points. -/
  n : ℕ
  /-- The length of the chain of algebras `A₀, …, A_k`. -/
  k : ℕ
  /-- The index `c₋` of the algebra that acts from the left. -/
  lo : Fin n → Fin (k + 1)
  /-- The index `c₊` of the algebra that acts from the right. -/
  hi : Fin n → Fin (k + 1)
  /-- `c₋ ≤ c₊`. -/
  lo_le_hi (i : Fin n) : lo i ≤ hi i
  /-- `c₊ ≤ c₋ + 1`. -/
  hi_le_succ (i : Fin n) : (hi i : ℕ) ≤ lo i + 1

/-- Runs through a list of pairs `(c₋, c₊)` from the vertex `a`: each `c₋` must be the vertex
reached so far, and the next vertex is `c₊`. The value is the last vertex, if no link fails. -/
def Tens.chain {k : ℕ} (a : Fin (k + 1)) (l : List (Fin (k + 1) × Fin (k + 1))) :
    Option (Fin (k + 1)) :=
  l.foldlM (fun s p => if s = p.1 then some p.2 else none) a

/-- A morphism of `Tens⊗`: a morphism `α` of `Assoc⊗` and a map `λ : [k'] ⟶ [k]` such that the
colours of the fibre of `α` over each point `j` form a chain from `λ (c₋ j)` to `λ (c₊ j)`. -/
@[ext] structure Tens.Hom (x y : Tens) where
  /-- The underlying morphism of `Assoc⊗`. -/
  toAss : Ass.Hom x.n y.n
  /-- The map of the index sets of the algebras. -/
  lam : SimplexCategory.mk y.k ⟶ SimplexCategory.mk x.k
  /-- The colours of each fibre form a chain. -/
  chain (j : Fin y.n) : Tens.chain (lam.toOrderHom (y.lo j))
    ((toAss.fibre j).map fun i => (x.lo i, x.hi i)) = some (lam.toOrderHom (y.hi j))

instance : Category Tens where
  Hom := Tens.Hom
  id x := ⟨𝟙 (show Assoc from x.n), 𝟙 _, fun j => by
    change Tens.chain (x.lo j) [(x.lo j, x.hi j)] = some (x.hi j)
    simp only [Tens.chain, List.foldlM_cons, List.foldlM_nil, ↓reduceIte, Option.bind_eq_bind,
      Option.bind_some, Option.pure_def]⟩
  comp {x y z} f g := ⟨@CategoryStruct.comp Assoc _ x.n y.n z.n f.toAss g.toAss, g.lam ≫ f.lam,
    fun k => by
    change Tens.chain (f.lam.toOrderHom (g.lam.toOrderHom (z.lo k)))
      (((g.toAss.fibre k).flatMap f.toAss.fibre).map _) =
        some (f.lam.toOrderHom (g.lam.toOrderHom (z.hi k)))
    suffices ∀ (L : List (Fin y.n)) (a b : Fin (y.k + 1)),
        Tens.chain a (L.map fun j => (y.lo j, y.hi j)) = some b →
        Tens.chain (f.lam.toOrderHom a)
          ((L.flatMap f.toAss.fibre).map fun i => (x.lo i, x.hi i)) =
            some (f.lam.toOrderHom b) from
      this _ _ _ (g.chain k)
    intro L
    induction L with
    | nil => intro a b h; cases h; rfl
    | cons j L ih =>
      intro a b h
      have hf := f.chain j
      simp only [Tens.chain, List.map_cons, List.foldlM_cons] at h
      split_ifs at h with ha
      · subst ha
        simp only [Tens.chain, List.flatMap_cons, List.map_append, List.foldlM_append] at hf ⊢
        rw [hf]
        exact ih _ _ h
      · simp only [Option.bind_eq_bind, Option.bind_none, reduceCtorEq] at h⟩
  id_comp f := Tens.Hom.ext (Category.id_comp (obj := Assoc) f.toAss) (Category.comp_id f.lam)
  comp_id f := Tens.Hom.ext (Category.comp_id (obj := Assoc) f.toAss) (Category.id_comp f.lam)
  assoc f g h := Tens.Hom.ext (Category.assoc (obj := Assoc) f.toAss g.toAss h.toAss)
    (Category.assoc h.lam g.lam f.lam).symm

/-- The projection `Tens⊗ ⥤ Δᵒᵖ` to the length of the chain. -/
def Tens.toDeltaOp : Tens ⥤ SimplexCategoryᵒᵖ where
  obj x := op (SimplexCategory.mk x.k)
  map f := (Tens.Hom.lam f).op

/-- The forgetful functor `Tens⊗ ⥤ Assoc⊗`. -/
def Tens.toAss : Tens ⥤ Assoc where
  obj x := show Assoc from x.n
  map f := Tens.Hom.toAss f

/-- A morphism of `Tens⊗` is *inert* if it is inert in `Assoc⊗` and an isomorphism in `Δ`. -/
def Tens.IsInert {x y : Tens} (f : x ⟶ y) : Prop :=
  FinPointed.inert (Tens.Hom.toAss f).toFinPointed ∧ IsIso (Tens.Hom.lam f)

/-- The inclusion `Assoc⊗ ⥤ BM⊗` of the left (`c = 0`) or right (`c = 1`) algebra colour. -/
def BM.algColour (c : Fin 2) : Assoc ⥤ BM where
  obj n := ⟨show ℕ from n, fun _ => c, fun _ => c, fun _ => le_rfl⟩
  map {m n} α := ⟨α, fun j => by
    change BM.chain c ((Ass.Hom.fibre α j).map fun _ => (c, c)) = some c
    induction Ass.Hom.fibre α j with
    | nil => rfl
    | cons i L ih =>
      simpa only [BM.chain, List.map_cons, List.foldlM_cons, ↓reduceIte, Option.bind_eq_bind,
        Option.bind_some] using ih⟩
  map_id _ := rfl
  map_comp _ _ := rfl

end CategoryTheory

namespace SimplexCategory

/-- A morphism `f : [n] ⟶ [k]` of `Δ` takes steps of length at most one:
`f (i + 1) ≤ f i + 1`. -/
def IsStep : ObjectProperty (Arrow SimplexCategory)ᵒᵖ := fun f =>
  ∀ i : Fin f.unop.left.len,
    (f.unop.hom.toOrderHom i.succ : ℕ) ≤ f.unop.hom.toOrderHom i.castSucc + 1

/-- The category `Step`, a model for `Tens⊗`: the full subcategory of `(Δ^[1])ᵒᵖ` of the morphisms
with steps of length at most one. -/
abbrev Step : Type := IsStep.FullSubcategory

/-- An object of `Step` is a constant map `[n] ⟶ [k]`. -/
def IsStepConst : ObjectProperty Step := fun f =>
  ∀ i j, f.obj.unop.hom.toOrderHom i = f.obj.unop.hom.toOrderHom j

/-- The full subcategory of `Step` of the constant maps. -/
abbrev Step0 : Type := IsStepConst.FullSubcategory

/-- The functor `Step ⥤ Δᵒᵖ`, `([n] ⟶ [k]) ↦ [k]`. -/
def Step.target : Step ⥤ SimplexCategoryᵒᵖ := IsStep.ι ⋙ (Comma.snd (𝟭 _) (𝟭 _)).op

/-- The functor `Step ⥤ Δᵒᵖ`, `([n] ⟶ [k]) ↦ [n]`. -/
def Step.source : Step ⥤ SimplexCategoryᵒᵖ := IsStep.ι ⋙ (Comma.fst (𝟭 _) (𝟭 _)).op

/-- A morphism of `Step` is *inert* if it is the inclusion of an interval on the sources and an
isomorphism on the targets. -/
def Step.IsInert {f g : Step} (α : f ⟶ g) : Prop :=
  SimplexCategory.IsInert α.hom.unop.left ∧ IsIso α.hom.unop.right

end SimplexCategory

namespace SSet

open SimplexCategory

variable {B C S Y : SSet.{u}}

/-- The simplicial set over `B` of the sections of `q : C ⟶ S` over the fibres of `π : Y ⟶ B`: maps
`K ⟶ relativeSections π r q` over `B` are maps `K ×_B Y ⟶ C` over `S`. An `n`-simplex over `b` is
given by its values at the pairs of a map `a : [k] ⟶ [n]` and a simplex `y ∈ Y_k`, which are
defined where `π y = a^* b`. -/
def relativeSections (π : Y ⟶ B) (r : Y ⟶ S) (q : C ⟶ S) : SSet.{u} where
  obj n := {p : B.obj n × (∀ k : SimplexCategory, (k ⟶ n.unop) → Y.obj (op k) →
      Option (C.obj (op k))) //
    (∀ k a y, (p.2 k a y).isSome ↔ B.map a.op p.1 = π.app _ y) ∧
    (∀ k j (b : j ⟶ k) a y c, p.2 k a y = some c →
      p.2 j (b ≫ a) (Y.map b.op y) = some (C.map b.op c)) ∧
    ∀ k a y c, p.2 k a y = some c → q.app _ c = r.app _ y}
  map f := ↾fun p => ⟨(B.map f p.1.1, fun k a y => p.1.2 k (a ≫ f.unop) y),
    fun k a y => (p.2.1 k (a ≫ f.unop) y).trans (by
      rw [op_comp, Quiver.Hom.op_unop, Functor.map_comp_apply]),
    fun k j b a y c h => by simpa only [Category.assoc] using p.2.2.1 k j b (a ≫ f.unop) y c h,
    fun k a y c h => p.2.2.2 k (a ≫ f.unop) y c h⟩
  map_id n := by
    refine ConcreteCategory.hom_ext _ _ fun p => Subtype.ext (Prod.ext ?_ ?_)
    · exact Functor.map_id_apply B _ p.1.1
    · funext k a y; exact congrArg (p.1.2 k · y) (Category.comp_id a)
  map_comp f g := by
    refine ConcreteCategory.hom_ext _ _ fun p => Subtype.ext (Prod.ext ?_ ?_)
    · exact Functor.map_comp_apply B f g p.1.1
    · funext k a y; exact congrArg (p.1.2 k · y) (Category.assoc a g.unop f.unop).symm

/-- The projection of the simplicial set of sections to `B`. -/
def relativeSections.proj (π : Y ⟶ B) (r : Y ⟶ S) (q : C ⟶ S) : relativeSections π r q ⟶ B where
  app _ := ↾fun p => p.1.1
  naturality _ _ _ := rfl

/-- The restriction of sections along a map `j : Y' ⟶ Y` over `B`. -/
def relativeSections.restrict {Y' : SSet.{u}} (j : Y' ⟶ Y) (π : Y ⟶ B) (r : Y ⟶ S) (q : C ⟶ S) :
    relativeSections π r q ⟶ relativeSections (j ≫ π) (j ≫ r) q where
  app n := ↾fun p => ⟨(p.1.1, fun k a y => p.1.2 k a (j.app _ y)), fun k a y => p.2.1 k a _,
    fun k l b a y c h => by simpa only [NatTrans.naturality_apply] using p.2.2.1 k l b a _ c h,
    fun k a y c h => p.2.2.2 k a _ c h⟩
  naturality _ _ _ := rfl

/-- The full simplicial subset of the sections on the vertices that carry edges with the property
`IY` to edges with the property `IC`. -/
def relativeSections.inertPreserving (π : Y ⟶ B) (r : Y ⟶ S) (q : C ⟶ S)
    (IY : Y _⦋1⦌ → Prop) (IC : C _⦋1⦌ → Prop) : (relativeSections π r q).Subcomplex :=
  Subcomplex.largestWith _ 0 fun p => ∀ (a : ⦋1⦌ ⟶ ⦋0⦌) y c, IY y → p.1.2 ⦋1⦌ a y = some c → IC c

/-- The nerve of `Step`. -/
abbrev stepNerve : SSet.{u} := uliftFunctor.obj (nerve Step)

/-- The nerve of the category of constant maps in `Step`. -/
abbrev step0Nerve : SSet.{u} := uliftFunctor.obj (nerve Step0)

/-- The map `N(Step) ⟶ N(Δ)ᵒᵖ`, `([n] ⟶ [k]) ↦ [k]`. -/
def stepTarget : stepNerve.{u} ⟶ deltaOpNerve.{u} := uliftFunctor.map (nerveMap Step.target)

/-- The map `N(Step) ⟶ Assoc⊗`, `([n] ⟶ [k]) ↦ ⟨n⟩`, by the cuts of `[n]`. -/
def stepCut : stepNerve.{u} ⟶ assNerve.{u} := uliftFunctor.map (nerveMap (Step.source ⋙ cutFunctor))

/-- The inclusion of the nerve of the constant maps in that of `Step`. -/
def step0Incl : step0Nerve.{u} ⟶ stepNerve.{u} := uliftFunctor.map (nerveMap IsStepConst.ι)

/-- An edge of the nerve of `Step` is inert. -/
def IsInertStepEdge (e : stepNerve.{u} _⦋1⦌) : Prop := Step.IsInert e.down.hom

variable (q : C ⟶ assNerve.{u})

/-- The simplicial set over `N(Δ)ᵒᵖ` whose simplices are the maps from `N(Step)` to `C⊗` over
`Assoc⊗`. -/
abbrev bimodule0 : SSet.{u} := relativeSections stepTarget stepCut q

/-- Chains of algebras and bimodules in `C`, by the model `Step`: the full simplicial subset of
`bimodule0 q` on the maps that preserve inert edges. -/
abbrev bimodule0Bar : (bimodule0 q).Subcomplex :=
  relativeSections.inertPreserving _ _ q IsInertStepEdge (IsInertOver (q ≫ assProj))

/-- The fibre over `[n]` of `bimodule0Bar q`: chains of `n + 1` algebras and `n` bimodules. -/
abbrev bimodule0Fiber (n : ℕ) : SSet.{u} :=
  fiber ((bimodule0Bar q).ι ≫ relativeSections.proj _ _ _) (deltaOpVertex n)

/-- The nerve of `Tens⊗`. -/
abbrev tensNerve : SSet.{u} := uliftFunctor.obj (nerve Tens)

/-- The projection of the nerve of `Tens⊗` to `N(Δ)ᵒᵖ`. -/
def tensTarget : tensNerve.{u} ⟶ deltaOpNerve.{u} := uliftFunctor.map (nerveMap Tens.toDeltaOp)

/-- The projection of the nerve of `Tens⊗` to `Assoc⊗`. -/
def tensProj : tensNerve.{u} ⟶ assNerve.{u} := uliftFunctor.map (nerveMap Tens.toAss)

/-- An edge of the nerve of `Tens⊗` is inert. -/
def IsInertTensEdge (e : tensNerve.{u} _⦋1⦌) : Prop := Tens.IsInert e.down.hom

/-- The simplicial set over `N(Δ)ᵒᵖ` whose simplices are the maps from `Tens⊗` to `C⊗` over
`Assoc⊗`. -/
abbrev bimodule : SSet.{u} := relativeSections tensTarget tensProj q

/-- The `∞`-category of chains of algebras and bimodules in `C`: the full simplicial subset of
`bimodule q` on the maps that preserve inert edges. -/
abbrev bimoduleBar : (bimodule q).Subcomplex :=
  relativeSections.inertPreserving _ _ q IsInertTensEdge (IsInertOver (q ≫ assProj))

/-- The fibre over `[n]` of `bimoduleBar q`: chains of `n + 1` algebras and `n` bimodules. -/
abbrev bimoduleFiber (n : ℕ) : SSet.{u} :=
  fiber ((bimoduleBar q).ι ≫ relativeSections.proj _ _ _) (deltaOpVertex n)

/-- The simplicial set over `N(Δ)ᵒᵖ` whose simplices are the maps from the constant part of
`N(Step)` to `C⊗` over `Assoc⊗`. -/
abbrev bimodule00 : SSet.{u} := relativeSections (step0Incl ≫ stepTarget) (step0Incl ≫ stepCut) q

/-- Sequences of algebras in `C`: the full simplicial subset of `bimodule00 q` on the maps that
preserve inert edges. -/
abbrev bimodule00Bar : (bimodule00 q).Subcomplex :=
  relativeSections.inertPreserving _ _ q (fun e => IsInertStepEdge (step0Incl.app _ e))
    (IsInertOver (q ≫ assProj))

/-- The forgetful map from chains of algebras and bimodules to the sequence of the algebras. -/
abbrev bimodule0Forget : bimodule0 q ⟶ bimodule00 q := relativeSections.restrict step0Incl _ _ q

/-- The map from the constant part of `N(Step)` to `N(Δ)ᵒᵖ`, `([n] ⟶ [k]) ↦ [n]`. -/
def step0Source : step0Nerve.{u} ⟶ deltaOpNerve.{u} :=
  uliftFunctor.map (nerveMap (IsStepConst.ι ⋙ Step.source))

open Classical in
/-- The diagonal map, which sends `[k]` and an `A∞`-algebra `A` in `C` to the constant sequence
`(A, …, A)` of length `k + 1`. -/
structure Bimodule00Diagonal where
  /-- The underlying map. -/
  map : deltaOpNerve.{u} ⊗ (fibrationAInfinityAlgebras q : SSet.{u}) ⟶ bimodule00 q
  /-- The map lies over `N(Δ)ᵒᵖ`. -/
  map_base : map ≫ relativeSections.proj _ _ _ = fst _ _
  /-- The value at a constant map `[n] ⟶ [k]` is that of the algebra at `[n]`. -/
  map_value (m : SimplexCategoryᵒᵖ) (x) (k : SimplexCategory) (a : k ⟶ m.unop) (y) :
    (map.app m x).1.2 k a y = if deltaOpNerve.map a.op x.1 = (step0Incl ≫ stepTarget).app _ y then
      some ((uncurry (yonedaEquiv.symm ((pullback.fst ((ihom deltaOpNerve.{u}).map q)
        (const (X := Δ[0]) (yonedaEquiv (curry (fst deltaOpNerve.{u} Δ[0] ≫ cutNerve))))).app m
          x.2.1))).app (op k)
        (step0Source.app _ y, stdSimplex.objEquiv.symm a)) else none

/-- The forgetful map `BM⊗ ⟶ Assoc⊗`. -/
def bmToAss : bmNerve.{u} ⟶ assNerve.{u} := uliftFunctor.map (nerveMap BM.toAss)

/-- The `∞`-category of bimodules in `C`: the maps `BM⊗ ⟶ C⊗` over `Assoc⊗` that preserve inert
edges. -/
def bimoduleObjects : (relativeFunctorSpace bmToAss q).Subcomplex :=
  edgePreservingFunctors _ q (IsInertOver bmProj) (IsInertOver (q ≫ assProj))

/-- An algebra as a bimodule over itself: restriction along `BM⊗ ⟶ Assoc⊗`. -/
def selfBimodule : (assocAlgebras q : SSet.{u}) ⟶ relativeFunctorSpace bmToAss q :=
  (assocAlgebras q).ι ≫ relativeFunctorSpace.precomp bmToAss (Category.comp_id _) q

/-- The algebra `A` as a bimodule over itself. -/
abbrev selfBimoduleOf (A : (assocAlgebras q : SSet.{u}) _⦋0⦌) :
    (relativeFunctorSpace bmToAss q) _⦋0⦌ := (selfBimodule q).app _ A

/-- The inclusion `Assoc⊗ ⟶ BM⊗` of the left (`c = 0`) or right (`c = 1`) algebra colour, on
nerves. -/
def bmAlgColour (c : Fin 2) : assNerve.{u} ⟶ bmNerve.{u} :=
  uliftFunctor.map (nerveMap (BM.algColour c))

/-- The pair of algebras `(A, B)` of an `A`-`B`-bimodule. -/
def bimoduleRestrict : relativeFunctorSpace bmToAss q ⟶
    relativeFunctorSpace (𝟙 assNerve.{u}) q ⊗ relativeFunctorSpace (𝟙 assNerve.{u}) q :=
  lift (relativeFunctorSpace.precomp (bmAlgColour 0) rfl q)
    (relativeFunctorSpace.precomp (bmAlgColour 1) rfl q)

/-- The bimodule `M` is the algebra `A`, with the left action restricted along a map `f` to `A` and
the right action along `f'`: there is a cartesian edge from `M` to `A` over `(f, f')`. -/
def IsBaseChangeBimodule (A : (assocAlgebras q : SSet.{u}) _⦋0⦌)
    (f f' : (assocAlgebras q : SSet.{u}) _⦋1⦌) (M : (bimoduleObjects q : SSet.{u}) _⦋0⦌) : Prop :=
  ∃ e : (bimoduleObjects q : SSet.{u}) _⦋1⦌, (bimoduleObjects q : SSet.{u}).δ 1 e = M ∧
    (bimoduleObjects q).ι.app _ ((bimoduleObjects q : SSet.{u}).δ 0 e) = selfBimoduleOf q A ∧
    ((bimoduleObjects q).ι ≫ bimoduleRestrict q).app _ e =
      ((assocAlgebras q).ι.app _ f, (assocAlgebras q).ι.app _ f') ∧
    IsCartesianEdge ((bimoduleObjects q).ι ≫ bimoduleRestrict q) e

end SSet

namespace ModuleCat

variable {R : Type u} [Ring R]

/-- An `R`-bimodule `M` is `x`-*balanced* if the difference of the left and right multiplication by
`x` is locally nilpotent on `M`. -/
def IsBalancedAt (x : R) : ObjectProperty (ModuleCat.{u} (R ⊗[ℤ] Rᵐᵒᵖ)) := fun M =>
  ∀ y : M, ∃ n : ℕ,
    (fun z : M => (x ⊗ₜ[ℤ] (1 : Rᵐᵒᵖ) - (1 : R) ⊗ₜ[ℤ] MulOpposite.op x) • z)^[n] y = 0

/-- An `R`-bimodule is *balanced* if it is `x`-balanced for every `x` in `R`. -/
def IsBalanced : ObjectProperty (ModuleCat.{u} (R ⊗[ℤ] Rᵐᵒᵖ)) := fun M => ∀ x : R, IsBalancedAt x M

/-- The category of `x`-balanced `R`-bimodules. -/
abbrev BalancedAt (x : R) : Type _ := (IsBalancedAt x).FullSubcategory

/-- The category of balanced `R`-bimodules. -/
abbrev Balanced : Type _ := (IsBalanced (R := R)).FullSubcategory

end ModuleCat
