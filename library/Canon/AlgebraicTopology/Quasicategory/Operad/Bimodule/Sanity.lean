import Canon.AlgebraicTopology.Quasicategory.Operad.Bimodule
import Canon.AlgebraicTopology.Quasicategory.Operad.EkModule

universe u

open CategoryTheory Limits Simplicial Opposite TensorProduct SimplexCategory MonoidalCategory
  MonoidalClosed CartesianMonoidalCategory

noncomputable section

namespace CategoryTheory.LM

/-- The fold map on `(a, a, m) → m`: fibre `a₁ a₂ m a₂' a₁'` (copies reversed), i.e. the action of
`A ⊗ A^rev` on `A` by `x ⊗ y ↦ x · − · y`. -/
theorem foldFibre_act_two :
    (LM.foldFibre (LM.act 2) ⟨0, by decide⟩).map Fin.val = [0, 1, 2, 4, 3] := by decide

/-- The copy of the algebra point of `(a, m)` goes, under `(a, m) → m`, to the module point. -/
theorem foldBase_act_one_copy :
    (LM.foldBase (LM.act 1) ⟨2, by decide⟩).map Fin.val = some 0 := by decide

/-- `ι_{(a,a,m)} : ⟨5⟩ → ⟨3⟩` sends the copy `n + 2` to the second algebra point `1`. -/
theorem foldCounit_tuple_two_copy :
    ((LM.foldCounit (LM.tuple 2)).hom.toFun (some ⟨4, by decide⟩)).map Fin.val = some 1 := by
  decide

/-- Degenerate case: the module colour `(m)` has no `a`-points, so `f(m) = ⟨1⟩` and `ι_{(m)}` is the
identity. -/
theorem foldCounit_ofColor_m : (LM.ofColor .m).aPoints = [] ∧
    ∀ p : Fin ((LM.ofColor .m).n + (LM.ofColor .m).aPoints.length),
      ((LM.foldCounit (LM.ofColor .m)).hom.toFun (some p)).map Fin.val = some p.val := by
  decide

end CategoryTheory.LM

namespace CategoryTheory.Tens

/-- The object `(⟨3⟩, [1], c₋ = (0, 0, 1), c₊ = (0, 1, 1))` of `Tens⊗` (Lurie, Higher Algebra,
Definition 4.4.1.1): over `[1]` the colours `a₋ = (0, 0)`, `m = (0, 1)`, `a₊ = (1, 1)`, i.e. the
object `(a₋, m, a₊)` of `Tens⊗_[1] ≃ BM⊗` (HA Notation 4.4.1.21). -/
def bimoduleTriple : Tens := ⟨3, 1, ![0, 0, 1], ![0, 1, 1], by decide, by decide⟩

/-- The module colour `(⟨1⟩, [1], c₋ = 0, c₊ = 1)` of `Tens⊗`. -/
def moduleColour : Tens := ⟨1, 1, ![0], ![1], by decide, by decide⟩

/-- The active map `(a₋, m, a₊) → m` of `Tens⊗` over `id_[1]` (Lurie, Higher Algebra, Definition
4.4.1.1): `α : ⟨3⟩ → ⟨1⟩` with fibre `a₋ ≺ m ≺ a₊`, along which `0 = c₋(a₋) ≤ c₊(a₋) = c₋(m) ≤
c₊(m) = c₋(a₊) ≤ c₊(a₊) = 1`; under `Tens⊗_[1] ≃ BM⊗` the two-sided action `A ⊗ M ⊗ B → M`. -/
def bimoduleAction : Tens.Hom bimoduleTriple moduleColour where
  toAss := Ass.ofOrdering (m := 3) [0, 1, 2] (by decide)
  lam := 𝟙 _
  chain j := by fin_cases j; rfl

/-- Over `⟨1⟩` and `[1]` the objects of `Tens⊗` are exactly the three colours `a₋ = (0, 0)`,
`m = (0, 1)`, `a₊ = (1, 1)` (`Tens⊗_[1] ≃ BM⊗`, HA Notation 4.4.1.21). -/
theorem colours_one (x : Tens) (hn : x.n = 1) (hk : x.k = 1) :
    ((x.lo ⟨0, by omega⟩ : ℕ), (x.hi ⟨0, by omega⟩ : ℕ)) ∈ [(0, 0), (0, 1), (1, 1)] := by
  revert hn hk
  obtain ⟨n, k, lo, hi, h₁, -⟩ := x
  dsimp only
  rintro rfl rfl
  revert lo hi
  decide

/-- The active map `(a₋, m, a₊) → m` is not inert: three points of `⟨3⟩` go to the one point of
`⟨1⟩`. -/
theorem not_isInert_bimoduleAction : ¬ Tens.IsInert bimoduleAction := fun h => by
  obtain ⟨i, hi, hu⟩ := h.1 ⟨0, by decide⟩
  have h0 := hu (some ⟨0, by decide⟩) rfl
  have h1 := hu (some ⟨1, by decide⟩) rfl
  exact absurd (h0.trans h1.symm) (by decide)

/-- The reversed fibre order `a₊ ≺ m ≺ a₋` violates the chain condition: no map
`(a₋, m, a₊) → m` of `Tens⊗` has fibre order `[2, 1, 0]`. -/
theorem fibre_ne_reverse (f : bimoduleTriple ⟶ moduleColour) :
    ((Tens.Hom.toAss f).fibre ⟨0, by decide⟩).map Fin.val ≠ [2, 1, 0] := by
  intro h
  have hf : (Tens.Hom.toAss f).fibre ⟨0, by decide⟩ =
      ([⟨2, by decide⟩, ⟨1, by decide⟩, ⟨0, by decide⟩] : List (Fin bimoduleTriple.n)) :=
    List.map_injective_iff.2 Fin.val_injective (h.trans rfl)
  have hc := f.chain ⟨0, by decide⟩
  rw [hf] at hc
  revert hc
  generalize f.lam.toOrderHom (moduleColour.lo ⟨0, by decide⟩) = a
  generalize f.lam.toOrderHom (moduleColour.hi ⟨0, by decide⟩) = b
  revert a b
  decide

end CategoryTheory.Tens

namespace CategoryTheory

/-- `a₋, a₊ : Assoc⊗ → BM⊗` send `⟨1⟩` to the colours `a₋ = (⟨1⟩, 0, 0)`, `a₊ = (⟨1⟩, 1, 1)`. -/
theorem BM.algColour_obj_one (c : Fin 2) :
    ((BM.algColour c).obj (show Assoc from (1 : ℕ))).lo ⟨0, Nat.one_pos⟩ = c ∧
      ((BM.algColour c).obj (show Assoc from (1 : ℕ))).hi ⟨0, Nat.one_pos⟩ = c :=
  ⟨rfl, rfl⟩

/-- A map `⟨m⟩ → ⟨n⟩` over `α` of the one-colour operad of `M` in `(Set, ×)`. -/
@[ext] structure SetMonoidHom (M : Type) (m n : ℕ) where
  toAss : Ass.Hom m n
  act : Fin n → (Fin m → M) → M
  act_local (j : Fin n) (x y : Fin m → M) : (∀ i ∈ toAss.fibre j, x i = y i) → act j x = act j y

/-- The one-colour operad of `M` in `(Set, ×)` over `Assoc⊗`. -/
def SetMonoidOperad (_M : Type) : Type := ℕ

instance (M : Type) : Category (SetMonoidOperad M) where
  Hom m n := SetMonoidHom M m n
  id n := ⟨𝟙 (show Assoc from n), fun j x => x j, fun j _ _ h => h j (List.mem_singleton_self j)⟩
  comp {l m n} f g := ⟨@CategoryStruct.comp Assoc _ l m n f.toAss g.toAss,
    fun k x => g.act k fun j => f.act j x, fun k x y h => g.act_local k _ _ fun j hj =>
      f.act_local j x y fun i hi => h i (List.mem_flatMap.2 ⟨j, hj, hi⟩)⟩
  id_comp f := SetMonoidHom.ext (Category.id_comp (obj := Assoc) f.toAss) rfl
  comp_id f := SetMonoidHom.ext (Category.comp_id (obj := Assoc) f.toAss) rfl
  assoc f g h := SetMonoidHom.ext (Category.assoc (obj := Assoc) f.toAss g.toAss h.toAss) rfl

/-- `(Set, ×)⊗_M → Assoc⊗`. -/
def SetMonoidOperad.toAss (M : Type) : SetMonoidOperad M ⥤ Assoc where
  obj n := n
  map f := SetMonoidHom.toAss f

/-- The algebra `M`: `α ↦ (x ↦ ∏_{i ∈ α⁻¹(j)} xᵢ)`, the product in the fibre order. -/
def SetMonoidOperad.algebra (M : Type) [Monoid M] : Assoc ⥤ SetMonoidOperad M where
  obj n := n
  map {m n} α := ⟨α, fun j x => ((Ass.Hom.fibre α j).map x).prod, fun j x y h =>
    congrArg List.prod (List.map_congr_left h)⟩
  map_id n := SetMonoidHom.ext rfl (funext fun j => funext fun x => List.prod_singleton)
  map_comp {l m n} α β := SetMonoidHom.ext rfl (funext fun k => funext fun x => by
    change (((Ass.Hom.fibre β k).flatMap (Ass.Hom.fibre α)).map x).prod =
      ((Ass.Hom.fibre β k).map fun j => ((Ass.Hom.fibre α j).map x).prod).prod
    rw [List.map_flatMap]
    induction Ass.Hom.fibre β k with
    | nil => rfl
    | cons j L ih => rw [List.flatMap_cons, List.prod_append, ih, List.map_cons, List.prod_cons])

/-- `(x, m, y) ↦ x · m · y` over `⟨3⟩ → ⟨1⟩` with fibre `0 ≺ 1 ≺ 2`. -/
def SetMonoidOperad.triple (M : Type) [Monoid M] :
    (show SetMonoidOperad M from (3 : ℕ)) ⟶ (show SetMonoidOperad M from (1 : ℕ)) :=
  ⟨Ass.ofOrdering (m := 3) [0, 1, 2] (by decide), fun _ x => x 0 * x 1 * x 2, fun j x y h => by
    have hm (i : Fin 3) : i ∈ (Ass.ofOrdering (m := 3) [0, 1, 2] (by decide)).fibre j := by
      change i ∈ [0, 1, 2]
      fin_cases i <;> decide
    rw [h 0 (hm 0), h 1 (hm 1), h 2 (hm 2)]⟩

/-- The object `(a₋, m, a₊)` of `BM⊗`. -/
def BM.triple : BM := ⟨3, ![0, 0, 1], ![0, 1, 1], by decide⟩

/-- The active map `(a₋, m, a₊) → m` of `BM⊗`. -/
def BM.action : BM.triple ⟶ (⟨1, fun _ => 0, fun _ => 1, fun _ => by decide⟩ : BM) where
  toAss := Ass.ofOrdering (m := 3) [0, 1, 2] (by decide)
  chain j := by fin_cases j; rfl

end CategoryTheory

namespace SimplexCategory

/-- `[1] → [2]`, `0 ↦ 0`, `1 ↦ 2`. -/
def jumpArrow : (Arrow SimplexCategory)ᵒᵖ :=
  op (Arrow.mk (SimplexCategory.mkHom
    (⟨fun i : Fin 2 => ⟨2 * i.val, by omega⟩, fun _ _ h => Nat.mul_le_mul_left 2 h⟩ :
      Fin 2 →o Fin 3)))

/-- The constant map `[2] → [1]` at `0`. -/
def constArrow : (Arrow SimplexCategory)ᵒᵖ :=
  op (Arrow.mk (SimplexCategory.mkHom (⟨fun _ : Fin 3 => (0 : Fin 2), fun _ _ _ => le_rfl⟩ :
    Fin 3 →o Fin 2)))

/-- A map skipping a vertex of the target is not an object of `Step`. -/
theorem not_isStep_jumpArrow : ¬ IsStep jumpArrow :=
  fun h => absurd (h ⟨0, by decide⟩) (by decide)

/-- A constant map is an object of `Step0`. -/
theorem isStepConst_constArrow :
    ∃ h : IsStep constArrow, IsStepConst ⟨constArrow, h⟩ :=
  ⟨fun _ => Nat.zero_le _, fun _ _ => rfl⟩

/-- `id_[0]` as an object of `Step`. -/
def stepIdZero : Step := ⟨op (Arrow.mk (𝟙 ⦋0⦌)), fun i => i.elim0⟩

/-- The constant map `[0] → [1]` as an object of `Step`. -/
def stepConstZeroOne : Step := ⟨op (Arrow.mk (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0)), fun i => i.elim0⟩

/-- The `Step` morphism `id_[0] → ([0] → [1])` with source component `id_[0]` and target
component `[1] → [0]`. -/
def stepCollapse : stepIdZero ⟶ stepConstZeroOne :=
  ObjectProperty.homMk (Arrow.homMk (𝟙 ⦋0⦌) (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0)
    (SimplexCategory.hom_zero_zero _ |>.trans (SimplexCategory.hom_zero_zero _).symm)).op

/-- A `Step` morphism whose target component `[1] → [0]` is not invertible is not inert, although
its source component `id_[0]` is a subinterval inclusion. -/
theorem not_isInert_stepCollapse : ¬ Step.IsInert stepCollapse := fun h => by
  have : IsIso (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0) := h.2
  exact absurd (SimplexCategory.len_le_of_mono (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0))
    (by simp only [nonpos_iff_eq_zero, one_ne_zero, not_false_eq_true])

/-- The constant map `[n] → [k]` at `i`, an object of `Step0`. -/
def constStep0 (n k : ℕ) (i : Fin (k + 1)) : Step0 :=
  ⟨⟨op (Arrow.mk (SimplexCategory.const ⦋n⦌ ⦋k⦌ i)), fun _ => Nat.le_succ _⟩, fun _ _ => rfl⟩

end SimplexCategory

namespace SSet

variable {B C S Y : SSet.{u}}

/-- `Δ[0]` has one simplex in each degree. -/
theorem stdSimplex_zero_ext (n : SimplexCategory) (a b : (Δ[0] : SSet.{u}).obj (op n)) : a = b :=
  yonedaEquiv.symm.injective (stdSimplex.isTerminalObj₀.hom_ext _ _)

/-- A vertex of `largestWith X 0 R` satisfies `R`. -/
theorem largestWith_zero_spec {X : SSet.{u}} {R : X _⦋0⦌ → Prop} {s : X _⦋0⦌}
    (hs : s ∈ (Subcomplex.largestWith X 0 R).obj (op ⦋0⦌)) : R s := by
  rw [Subcomplex.largestWith, Subfunctor.sSup_obj] at hs
  obtain ⟨_, ⟨A, hA, rfl⟩, hs⟩ := hs
  exact hA s hs

/-- A vertex satisfying `R` lies in `largestWith X 0 R`. -/
theorem mem_largestWith_zero {X : SSet.{u}} {R : X _⦋0⦌ → Prop} {s : X _⦋0⦌} (h : R s) :
    s ∈ (Subcomplex.largestWith X 0 R).obj (op ⦋0⦌) := by
  have hs (t : (Δ[0] : SSet.{u}) _⦋0⦌) : (yonedaEquiv.symm s).app _ t = s := by
    rw [stdSimplex_zero_ext _ t (yonedaEquiv (𝟙 _)), ← yonedaEquiv_comp, Category.id_comp,
      Equiv.apply_symm_apply]
  refine (show Subcomplex.range (yonedaEquiv.symm s) ≤ Subcomplex.largestWith X 0 R from
    le_sSup ?_) (op ⦋0⦌) ⟨yonedaEquiv (𝟙 _), hs _⟩
  rintro _ ⟨t, rfl⟩
  rw [hs]
  exact h

/-- The functor of a vertex of `Fun_S(A, C)`, evaluated through the uncurried map. -/
theorem toHom_app {A S : SSet.{u}} {f : A ⟶ S} {q : C ⟶ S} (v : (relativeFunctorSpace f q) _⦋0⦌)
    (k : SimplexCategory) (a : A.obj (op k)) (t : (Δ[0] : SSet.{u}).obj (op k)) :
    (relativeFunctorSpace.toHom v).app _ a =
      (uncurry (yonedaEquiv.symm
        ((pullback.fst _ _ : relativeFunctorSpace f q ⟶ _).app _ v))).app _ (a, t) := by
  rw [stdSimplex_zero_ext k t ((stdSimplex.isTerminalObj₀.from A).app _ a)]
  rfl

/-- Restriction along `g` precomposes the functor with `g`. -/
theorem toHom_precomp {A A' S : SSet.{u}} {f : A ⟶ S} {f' : A' ⟶ S} (g : A' ⟶ A)
    (h : g ≫ f = f') (q : C ⟶ S) (v : (relativeFunctorSpace f q) _⦋0⦌) :
    relativeFunctorSpace.toHom ((relativeFunctorSpace.precomp g h q).app _ v) =
      g ≫ relativeFunctorSpace.toHom v := by
  have e : (pullback.fst _ _ : relativeFunctorSpace f' q ⟶ _).app _
      ((relativeFunctorSpace.precomp g h q).app _ v) =
        ((pre g).app C).app _ ((pullback.fst _ _ : relativeFunctorSpace f q ⟶ _).app _ v) := by
    rw [← ConcreteCategory.comp_apply, ← NatTrans.comp_app, relativeFunctorSpace.precomp,
      pullback.lift_fst, NatTrans.comp_app, ConcreteCategory.comp_apply]
  rw [relativeFunctorSpace.toHom, relativeFunctorSpace.toHom, homOfVertex, homOfVertex, e,
    ← yonedaEquiv_symm_comp, uncurry_natural_left, uncurry_pre, whisker_exchange_assoc,
    ← uncurry_eq, ← Category.assoc, lift_whiskerRight, ← Category.assoc, comp_lift,
    Category.id_comp, Category.comp_id,
    stdSimplex.isTerminalObj₀.hom_ext (g ≫ stdSimplex.isTerminalObj₀.from A)]

/-- The empty simplicial set. -/
def bimoduleEmpty : SSet.{u} := (Functor.const _).obj PEmpty

/-- The unique map out of the empty simplicial set. -/
def bimoduleEmptyFrom (X : SSet.{u}) : bimoduleEmpty.{u} ⟶ X where
  app _ := ↾fun x => PEmpty.elim x
  naturality _ _ _ := by ext x; exact PEmpty.elim x

/-- The empty ∞-operad `∅ → Assoc⊗`. -/
abbrev bimoduleEmptyOperad : bimoduleEmpty.{u} ⟶ assNerve.{u} := bimoduleEmptyFrom _

instance : IsEmpty (bimoduleEmpty.{u} _⦋0⦌) := inferInstanceAs (IsEmpty PEmpty)

/-- The vertex of `N(Step)` at an object. -/
abbrev stepVertex (s : Step) : stepNerve.{u} _⦋0⦌ := ULift.up (ComposableArrows.mk₀ s)

/-- The vertex of `N(Step0)` at an object. -/
abbrev step0Vertex (s : Step0) : step0Nerve.{u} _⦋0⦌ := ULift.up (ComposableArrows.mk₀ s)

/-- A vertex of `relativeSections π r q` over `σ` takes a value at every `y` over `σ`; so if `C`
has no vertices and some `y` lies over `σ`, there is no vertex over `σ` (e.g. `Bim00(∅) = ∅`). -/
theorem relativeSections.false_of_isEmpty (π : Y ⟶ B) (r : Y ⟶ S) (q : C ⟶ S)
    (p : (relativeSections π r q) _⦋0⦌) (y : Y _⦋0⦌) (hy : π.app _ y = p.1.1)
    [IsEmpty (C _⦋0⦌)] : False := by
  have h := (p.2.1 ⦋0⦌ (𝟙 _) y).2 (by rw [op_id, Functor.map_id_apply]; exact hy.symm)
  obtain ⟨c, -⟩ := Option.isSome_iff_exists.1 h
  exact IsEmpty.false c

/-- If every edge of `C` is inert, every vertex is inert-preserving: the bar is everything. -/
theorem relativeSections.inertPreserving_eq_top (π : Y ⟶ B) (r : Y ⟶ S) (q : C ⟶ S)
    (IY : Y _⦋1⦌ → Prop) (IC : C _⦋1⦌ → Prop) (h : ∀ c, IC c) :
    relativeSections.inertPreserving π r q IY IC = ⊤ :=
  top_le_iff.1 (le_sSup fun _ _ _ _ c _ _ => h c)

/-- `Bim0(∅)[n]` is empty: a vertex over `[m]` must take a value at the identity step of `[m]`. -/
theorem isEmpty_bimodule0Fiber_empty (n : ℕ) :
    IsEmpty ((bimodule0Fiber bimoduleEmptyOperad.{u} n) _⦋0⦌) := ⟨fun v => by
  let p := ((pullback.fst _ _ : bimodule0Fiber bimoduleEmptyOperad.{u} n ⟶ _).app _ v).1
  exact relativeSections.false_of_isEmpty _ _ _ p
    (stepVertex ⟨op (Arrow.mk (𝟙 (p.1.1.down.obj 0).unop)), fun i => by
      simp only [Nat.reduceAdd, Fin.isValue, Arrow.mk_right, Arrow.mk_left, Arrow.mk_hom,
        id_toOrderHom, OrderHom.id_coe, _root_.id_eq, Fin.val_succ, Fin.val_castSucc,
        Std.le_refl]⟩)
    (ULift.ext _ _ (ComposableArrows.ext₀ rfl))⟩

/-- A vertex of `Bim0(C)[n]` lies over `[n]` and carries inert edges of `N(Step)` to inert edges
of `C⊗`. -/
theorem bimodule0Fiber_spec (q : C ⟶ assNerve.{u}) (n : ℕ) (v : (bimodule0Fiber q n) _⦋0⦌) :
    ((pullback.fst _ _ : bimodule0Fiber q n ⟶ _).app _ v).1.1.1 = deltaOpVertex n ∧
      ∀ a y c, IsInertStepEdge y →
        ((pullback.fst _ _ : bimodule0Fiber q n ⟶ _).app _ v).1.1.2 ⦋1⦌ a y = some c →
          IsInertOver (q ≫ assProj) c := by
  refine ⟨?_, largestWith_zero_spec
    ((pullback.fst _ _ : bimodule0Fiber q n ⟶ _).app _ v).2⟩
  have h := congrArg (fun φ => φ.app (op ⦋0⦌) v)
    (pullback.condition (f := (bimodule0Bar q).ι ≫ relativeSections.proj _ _ _)
      (g := const (X := Δ[0]) (deltaOpVertex n)))
  exact h.trans (ULift.ext _ _ (ComposableArrows.ext₀ rfl))

/-- `q` carries `Bim0(C)‾` into `Bim00(C)‾`: an inert edge of `N(Step0)` is inert in `N(Step)`. -/
theorem bimodule0Forget_bar_le (q : C ⟶ assNerve.{u}) :
    (bimodule0Bar q).image (bimodule0Forget q) ≤ bimodule00Bar q := by
  refine le_sSup ?_
  rintro _ ⟨p, hp, rfl⟩ a y c hy hc
  exact largestWith_zero_spec hp a (step0Incl.app _ y) c hy hc

/-- `q` evaluates a vertex of `Bim0(C)` at a constant step `s ∈ Step0` as at `s ∈ Step`. -/
theorem bimodule0Forget_value (q : C ⟶ assNerve.{u}) (p : (bimodule0 q) _⦋0⦌) (s : Step0) :
    ((bimodule0Forget q).app _ p).1.2 ⦋0⦌ (𝟙 _) (step0Vertex s) =
      p.1.2 ⦋0⦌ (𝟙 _) (stepVertex s.obj) :=
  congrArg (p.1.2 ⦋0⦌ (𝟙 _)) (ULift.ext _ _ (ComposableArrows.ext₀ rfl))

/-- The vertex of `N(Tens⊗)` at an object. -/
abbrev tensVertex (x : Tens) : tensNerve.{u} _⦋0⦌ := ULift.up (ComposableArrows.mk₀ x)

/-- The object `(⟨0⟩, [k])` of `Tens⊗`. -/
def tensEmptyOver (k : ℕ) : Tens := ⟨0, k, Fin.elim0, Fin.elim0, fun i => i.elim0, fun i => i.elim0⟩

/-- `Bim(∅)[n]` is empty: a vertex over `[m]` must take a value at the object `(⟨0⟩, [m])` of
`Tens⊗`. -/
theorem isEmpty_bimoduleFiber_empty (n : ℕ) :
    IsEmpty ((bimoduleFiber bimoduleEmptyOperad.{u} n) _⦋0⦌) := ⟨fun v => by
  let p := ((pullback.fst _ _ : bimoduleFiber bimoduleEmptyOperad.{u} n ⟶ _).app _ v).1
  exact relativeSections.false_of_isEmpty _ _ _ p
    (tensVertex (tensEmptyOver (p.1.1.down.obj 0).unop.len))
    (ULift.ext _ _ (ComposableArrows.ext₀ rfl))⟩

/-- A vertex of `Bim(C)[n]` lies over `[n]` and carries inert edges of `N(Tens⊗)` to inert edges of
`C⊗`. -/
theorem bimoduleFiber_spec (q : C ⟶ assNerve.{u}) (n : ℕ) (v : (bimoduleFiber q n) _⦋0⦌) :
    ((pullback.fst _ _ : bimoduleFiber q n ⟶ _).app _ v).1.1.1 = deltaOpVertex n ∧
      ∀ a y c, IsInertTensEdge y →
        ((pullback.fst _ _ : bimoduleFiber q n ⟶ _).app _ v).1.1.2 ⦋1⦌ a y = some c →
          IsInertOver (q ≫ assProj) c := by
  refine ⟨?_, largestWith_zero_spec
    ((pullback.fst _ _ : bimoduleFiber q n ⟶ _).app _ v).2⟩
  have h := congrArg (fun φ => φ.app (op ⦋0⦌) v)
    (pullback.condition (f := (bimoduleBar q).ι ≫ relativeSections.proj _ _ _)
      (g := const (X := Δ[0]) (deltaOpVertex n)))
  exact h.trans (ULift.ext _ _ (ComposableArrows.ext₀ rfl))

/-- The empty ∞-operad has no `A∞`-algebras: an `m`-simplex of `Alg_{A∞}(∅)` would be a map
`N(Δ)ᵒᵖ × Δ[m] → ∅`. -/
theorem isEmpty_aInfinityAlgebras_empty (m : SimplexCategoryᵒᵖ) :
    IsEmpty ((fibrationAInfinityAlgebras bimoduleEmptyOperad.{u} : SSet.{u}).obj m) :=
  ⟨fun z => PEmpty.elim ((MonoidalClosed.uncurry (yonedaEquiv.symm
    ((pullback.fst _ _ : relativeFunctorSpace cutNerve bimoduleEmptyOperad.{u} ⟶ _).app m
      z.1))).app (op ⦋0⦌)
      (ULift.up (ComposableArrows.mk₀ (op ⦋0⦌)),
        SSet.stdSimplex.objEquiv.symm (SimplexCategory.const ⦋0⦌ m.unop 0)))⟩

/-- `δ` lands in `Bim00(C)‾`: at an inert edge of `Step0` its value is `A` on an inert edge of
`N(Δ)ᵒᵖ`. -/
theorem Bimodule00Diagonal.range_le_bar {q : C ⟶ assNerve.{u}} (δ : Bimodule00Diagonal q) :
    Subcomplex.range δ.map ≤ bimodule00Bar q := by
  refine le_sSup ?_
  rintro _ ⟨x, rfl⟩ a y c hy hc
  rw [δ.map_value] at hc
  split_ifs at hc
  cases hc
  rw [← toHom_app]
  exact (by simpa using x.2.2 (𝟙 _) : IsFibrationAInfinityAlgebra q (relativeFunctorSpace.toHom x.2.1)).2 _ hy.1

/-- The fibre of `δ` over `[k]` is the diagonal: at the constant step `[n] → [k]` with value `i`
(any of the `k + 1` components), `δ([k], A)` is `A([n])`. -/
theorem Bimodule00Diagonal.value_constStep0 {q : C ⟶ assNerve.{u}} (δ : Bimodule00Diagonal q)
    (x : (deltaOpNerve.{u} ⊗ (fibrationAInfinityAlgebras q : SSet.{u})) _⦋0⦌)
    (n k : ℕ) (i : Fin (k + 1)) (hx : x.1 = deltaOpVertex k) :
    (δ.map.app _ x).1.2 ⦋0⦌ (𝟙 _) (step0Vertex (constStep0 n k i)) =
      some ((relativeFunctorSpace.toHom x.2.1).app _ (deltaOpVertex n)) := by
  have hs : step0Source.app _ (step0Vertex.{u} (constStep0 n k i)) = deltaOpVertex n :=
    ULift.ext _ _ (ComposableArrows.ext₀ rfl)
  rw [δ.map_value, if_pos (by rw [hx]; exact ULift.ext _ _ (ComposableArrows.ext₀ rfl)),
    toHom_app _ _ _ (stdSimplex.objEquiv.symm (𝟙 _)), hs]

/-- The degenerate diagonal map `δ` of the empty ∞-operad (its source is empty). -/
def bimoduleEmptyDiagonal : Bimodule00Diagonal bimoduleEmptyOperad.{u} where
  map :=
    { app m := ↾fun x => (isEmpty_aInfinityAlgebras_empty m).elim x.2
      naturality m _ _ := by ext x; exact (isEmpty_aInfinityAlgebras_empty m).elim x.2 }
  map_base := by ext m x; exact (isEmpty_aInfinityAlgebras_empty m).elim x.2
  map_value m x := (isEmpty_aInfinityAlgebras_empty m).elim x.2

/-- The identity `BM⊗ → BM⊗`, a vertex of `Fun_{Assoc⊗}(BM⊗, BM⊗)`. -/
def bmIdVertex : (relativeFunctorSpace bmToAss.{u} bmToAss.{u}) _⦋0⦌ :=
  yonedaEquiv (pullback.lift (curry (fst bmNerve.{u} Δ[0])) (𝟙 _) (by
    rw [← curry_natural_right, Category.id_comp, ← yonedaEquiv_symm_zero,
      Equiv.symm_apply_apply]))

theorem toHom_bmIdVertex : relativeFunctorSpace.toHom bmIdVertex.{u} = 𝟙 _ := by
  rw [relativeFunctorSpace.toHom, homOfVertex, bmIdVertex, ← yonedaEquiv_comp, pullback.lift_fst,
    Equiv.symm_apply_apply, uncurry_curry, lift_fst]

/-- `BMod(BM⊗ → Assoc⊗)` contains the identity (the universal bimodule): inert edges of `BM⊗`
are inert; a constraint on active edges would leave `BMod` empty. -/
theorem bmIdVertex_mem : bmIdVertex.{u} ∈ (bimoduleObjects bmToAss.{u}).obj (op ⦋0⦌) :=
  mem_largestWith_zero fun e he => by
    rw [toHom_bmIdVertex]
    exact he

/-- `s` lands in `BMod(C)` as soon as `BM⊗ → Assoc⊗` carries inert edges to inert edges
(HA Remark 4.3.1.8). -/
theorem selfBimodule_range_le (q : C ⟶ assNerve.{u})
    (hBM : ∀ e, IsInertOver bmProj.{u} e → IsInertOver assProj (bmToAss.app _ e)) :
    Subcomplex.range (selfBimodule q) ≤ bimoduleObjects q := by
  refine le_sSup ?_
  rintro _ ⟨A, rfl⟩ e he
  change IsInertOver _ ((relativeFunctorSpace.toHom ((relativeFunctorSpace.precomp bmToAss
    (Category.comp_id _) q).app _ A.1)).app _ e)
  rw [toHom_precomp]
  exact largestWith_zero_spec A.2 _ (hBM e he)

/-- The module colour `m = (⟨1⟩, 0, 1)` of `BM⊗`. -/
def bmModuleColour : BM := ⟨1, fun _ => 0, fun _ => 1, fun _ => by decide⟩

/-- `A-A-A` at the module colour `m` of `BM⊗` is `A(⟨1⟩)`. -/
theorem selfBimoduleOf_value_m (q : C ⟶ assNerve.{u}) (A : (assocAlgebras q : SSet.{u}) _⦋0⦌) :
    (relativeFunctorSpace.toHom (selfBimoduleOf q A)).app _
        (ULift.up (ComposableArrows.mk₀ bmModuleColour) : bmNerve.{u} _⦋0⦌) =
      (relativeFunctorSpace.toHom A.1).app _ (assVertex 1) := by
  change (relativeFunctorSpace.toHom ((relativeFunctorSpace.precomp bmToAss
    (Category.comp_id _) q).app _ A.1)).app _ _ = _
  rw [toHom_precomp]
  exact congrArg ((relativeFunctorSpace.toHom A.1).app _)
    (ULift.ext _ _ (ComposableArrows.ext₀ rfl))

/-- `(Set, ×)⊗_M → Assoc⊗` on nerves. -/
abbrev setMonoidProj (M : Type) :
    (uliftFunctor.obj (nerve (SetMonoidOperad M)) : SSet.{u}) ⟶ assNerve.{u} :=
  uliftFunctor.map (nerveMap (SetMonoidOperad.toAss M))

/-- Test (discrete case): for `C⊗` the one-colour operad of a monoid `M` in `(Set, ×)` and `A` the
algebra `M`, `s(A)` on the active map `(a₋, m, a₊) → m` of `BM⊗` is `(x, m, y) ↦ x · m · y`. -/
theorem selfBimodule_monoid_act (M : Type) [Monoid M]
    (A : (assocAlgebras (setMonoidProj.{u} M) : SSet.{u}) _⦋0⦌)
    (hA : relativeFunctorSpace.toHom A.1 =
      uliftFunctor.map (nerveMap (SetMonoidOperad.algebra M))) :
    (relativeFunctorSpace.toHom (selfBimoduleOf _ A)).app _
        (ULift.up (ComposableArrows.mk₁ BM.action) : bmNerve.{u} _⦋1⦌) =
      ULift.up (ComposableArrows.mk₁ (SetMonoidOperad.triple M)) := by
  change (relativeFunctorSpace.toHom ((relativeFunctorSpace.precomp bmToAss
    (Category.comp_id _) (setMonoidProj.{u} M)).app _ A.1)).app _ _ = _
  rw [toHom_precomp, hA]
  change ULift.up ((nerveMap (SetMonoidOperad.algebra M)).app (op ⦋1⦌)
    ((nerveMap BM.toAss).app (op ⦋1⦌) (ComposableArrows.mk₁ BM.action : (nerve BM) _⦋1⦌))) = _
  rw [nerveMap_app_mk₁, nerveMap_app_mk₁]
  refine congrArg (fun g => ULift.up (ComposableArrows.mk₁ g))
    (SetMonoidHom.ext rfl (funext fun _ => funext fun x => ?_))
  change (List.map x
    [⟨0, Nat.zero_lt_succ 2⟩, ⟨1, Nat.one_lt_succ_succ 1⟩, ⟨2, Nat.lt_succ_self 2⟩]).prod = _
  rw [List.map_cons, List.map_cons, List.map_singleton, List.prod_cons, List.prod_cons,
    List.prod_singleton]
  exact (mul_assoc _ _ _).symm

/-- There is no `A-A-A` over the empty ∞-operad: `Alg(∅)` has no vertex. -/
theorem isEmpty_assocAlgebras_empty :
    IsEmpty ((assocAlgebras bimoduleEmptyOperad.{u} : SSet.{u}) _⦋0⦌) :=
  ⟨fun A => IsEmpty.false ((relativeFunctorSpace.toHom A.1).app _ (assVertex 1))⟩

/-- `a₋, a₊` are sections of `BM⊗ → Assoc⊗`. -/
theorem bmAlgColour_comp_bmToAss (c : Fin 2) : bmAlgColour.{u} c ≫ bmToAss = 𝟙 _ := rfl

/-- `A-A-A` restricts along `a₋` and `a₊` to `A` and `A`. -/
theorem toHom_bimoduleRestrict_selfBimoduleOf (q : C ⟶ assNerve.{u})
    (A : (assocAlgebras q : SSet.{u}) _⦋0⦌) :
    relativeFunctorSpace.toHom ((bimoduleRestrict q).app _ (selfBimoduleOf q A)).1 =
        relativeFunctorSpace.toHom A.1 ∧
      relativeFunctorSpace.toHom ((bimoduleRestrict q).app _ (selfBimoduleOf q A)).2 =
        relativeFunctorSpace.toHom A.1 := by
  constructor <;>
  · change relativeFunctorSpace.toHom ((relativeFunctorSpace.precomp (bmAlgColour _) rfl q).app _
      ((relativeFunctorSpace.precomp bmToAss (Category.comp_id _) q).app _ A.1)) = _
    rw [toHom_precomp, toHom_precomp, ← Category.assoc, bmAlgColour_comp_bmToAss,
      Category.id_comp]

/-- A `B-A-C` restricts to `(B, C)`, the sources of `f : B → A` and `f' : C → A`. -/
theorem IsBaseChangeBimodule.restrict_eq {q : C ⟶ assNerve.{u}}
    {A : (assocAlgebras q : SSet.{u}) _⦋0⦌} {f f' : (assocAlgebras q : SSet.{u}) _⦋1⦌}
    {M : (bimoduleObjects q : SSet.{u}) _⦋0⦌} (h : IsBaseChangeBimodule q A f f' M) :
    ((bimoduleObjects q).ι ≫ bimoduleRestrict q).app _ M =
      ((assocAlgebras q).ι.app _ ((assocAlgebras q : SSet.{u}).δ 1 f),
        (assocAlgebras q).ι.app _ ((assocAlgebras q : SSet.{u}).δ 1 f')) := by
  obtain ⟨e, rfl, -, he, -⟩ := h
  refine (NatTrans.naturality_apply ((bimoduleObjects q).ι ≫ bimoduleRestrict q)
    (SimplexCategory.δ (n := 0) 1).op e).trans ?_
  rw [he, SimplicialObject.δ, NatTrans.naturality_apply (assocAlgebras q).ι,
    NatTrans.naturality_apply (assocAlgebras q).ι]
  rfl

end SSet

namespace ModuleCat

/-- Every bimodule is `1`-balanced (`l₁ = r₁`). -/
theorem isBalancedAt_one {R : Type u} [Ring R] (M : ModuleCat.{u} (R ⊗[ℤ] Rᵐᵒᵖ)) :
    IsBalancedAt (1 : R) M := fun y => by
  refine ⟨1, ?_⟩
  show ((1 : R) ⊗ₜ[ℤ] (1 : Rᵐᵒᵖ) - (1 : R) ⊗ₜ[ℤ] MulOpposite.op (1 : R)) • y = 0
  rw [MulOpposite.op_one, sub_self]
  exact zero_smul (R ⊗[ℤ] Rᵐᵒᵖ) y

/-- The zero bimodule is balanced. -/
theorem isBalanced_of_subsingleton {R : Type u} [Ring R] (M : ModuleCat.{u} (R ⊗[ℤ] Rᵐᵒᵖ))
    [Subsingleton M] : IsBalanced M := fun _ _ => ⟨0, Subsingleton.elim _ _⟩

/-- The free rank-one bimodule over `ℤ × ℤ` is not balanced: for `e = (1, 0)`, `d = l_e − r_e`
satisfies `χ(d) = 1` under the character `x ⊗ op y ↦ x.1 · y.2`, so no power of `d` kills `1`. -/
theorem not_isBalanced_intProd :
    ¬ IsBalanced (ModuleCat.of ((ℤ × ℤ) ⊗[ℤ] (ℤ × ℤ)ᵐᵒᵖ) ((ℤ × ℤ) ⊗[ℤ] (ℤ × ℤ)ᵐᵒᵖ)) := by
  let χ : (ℤ × ℤ) ⊗[ℤ] (ℤ × ℤ)ᵐᵒᵖ →ₐ[ℤ] ℤ :=
    Algebra.TensorProduct.lift (RingHom.fst ℤ ℤ).toIntAlgHom
      (RingHom.fromOpposite (RingHom.snd ℤ ℤ) fun _ _ => Commute.all _ _).toIntAlgHom
      fun _ _ => Commute.all _ _
  let d : (ℤ × ℤ) ⊗[ℤ] (ℤ × ℤ)ᵐᵒᵖ :=
    ((1, 0) : ℤ × ℤ) ⊗ₜ[ℤ] (1 : (ℤ × ℤ)ᵐᵒᵖ) - (1 : ℤ × ℤ) ⊗ₜ[ℤ] MulOpposite.op ((1, 0) : ℤ × ℤ)
  have hd : χ d = 1 := by
    simp only [d, map_sub]
    erw [Algebra.TensorProduct.lift_tmul, Algebra.TensorProduct.lift_tmul]
    rfl
  have key (m : ℕ) : χ ((fun z => d * z)^[m] 1) = 1 := by
    induction m with
    | zero => simp only [Function.iterate_zero, id_eq, map_one]
    | succ m ih => rw [Function.iterate_succ_apply', map_mul, hd, ih, one_mul]
  intro h
  obtain ⟨n, hn⟩ := h ((1, 0) : ℤ × ℤ) (1 : (ℤ × ℤ) ⊗[ℤ] (ℤ × ℤ)ᵐᵒᵖ)
  have hn' : (fun z => d * z)^[n] 1 = 0 := hn
  have := key n
  rw [hn', map_zero] at this
  exact zero_ne_one this

end ModuleCat

namespace CategoryTheory.BimodulePrep

/-- A map of `Assoc^⊗` is determined by its ordered fibres. -/
theorem assHom_ext_of_fibre {m n : ℕ} (f g : Ass.Hom m n) (h : f.fibre = g.fibre) : f = g := by
  refine Ass.Hom.ext (InducedCategory.hom_ext (Pointed.Hom.ext (funext fun o => ?_))) h
  cases o with
  | none => exact f.toFinPointed.hom.map_point.trans g.toFinPointed.hom.map_point.symm
  | some i =>
    cases hf : f.toFinPointed.hom.toFun (some i) with
    | some j =>
      have := (f.mem_fibre i j).2 hf
      rw [h] at this
      exact ((g.mem_fibre i j).1 this).symm
    | none =>
      cases hg : g.toFinPointed.hom.toFun (some i) with
      | none => rfl
      | some j =>
        have := (g.mem_fibre i j).2 hg
        rw [← h, f.mem_fibre, hf] at this
        exact absurd this (by simp)

/-- The product over a `flatMap` is the product of the blockwise products. -/
theorem prod_flatMap {M : Type} [Monoid M] {α : Type} (l : List α) (h : α → List M) :
    (l.flatMap h).prod = (l.map fun j => (h j).prod).prod := by
  induction l with
  | nil => rfl
  | cons j l ih => rw [List.flatMap_cons, List.prod_append, ih, List.map_cons, List.prod_cons]

end CategoryTheory.BimodulePrep

namespace CategoryTheory.BimodulePrep

namespace FoldMap

variable (x : LM)

theorem mem_aPoints {i : Fin x.n} : i ∈ x.aPoints ↔ x.col i = .a := by
  simp [LM.aPoints]

theorem foldCopy_eq_some_iff {i : Fin x.n} {c : Fin (x.n + x.aPoints.length)} :
    x.foldCopy i = some c ↔ x.col i = .a ∧ (c : ℕ) = x.n + x.aPoints.idxOf i := by
  unfold LM.foldCopy
  rw [← mem_aPoints, ← List.idxOf_lt_length_iff]
  split_ifs with h
  · simp only [Option.some.injEq, Fin.ext_iff]
    omega
  · simp only [false_iff, not_and]
    omega

theorem foldCopy_eq_none_iff {i : Fin x.n} : x.foldCopy i = none ↔ x.col i = .m := by
  have e : x.col i = .m ↔ ¬ x.col i = .a := by cases x.col i <;> simp
  rw [e, ← mem_aPoints, ← List.idxOf_lt_length_iff]
  unfold LM.foldCopy
  split_ifs with h <;> simp <;> omega

theorem le_of_foldCopy {i : Fin x.n} {c} (h : x.foldCopy i = some c) : x.n ≤ c := by
  rw [(foldCopy_eq_some_iff x).1 h |>.2]; omega

theorem foldCopy_inj {i i' : Fin x.n} {c} (h : x.foldCopy i = some c)
    (h' : x.foldCopy i' = some c) : i = i' := by
  obtain ⟨ha, hc⟩ := (foldCopy_eq_some_iff x).1 h
  obtain ⟨ha', hc'⟩ := (foldCopy_eq_some_iff x).1 h'
  have e : x.aPoints.idxOf i = x.aPoints.idxOf i' := by omega
  have := List.getElem?_idxOf ((mem_aPoints x).2 ha)
  rw [e, List.getElem?_idxOf ((mem_aPoints x).2 ha')] at this
  exact (Option.some_injective _ this).symm

theorem cases_ext (c : Fin (x.n + x.aPoints.length)) :
    (∃ p : Fin x.n, c = Fin.castAdd _ p) ∨ ∃ i, x.foldCopy i = some c := by
  by_cases h : (c : ℕ) < x.n
  · exact .inl ⟨⟨c, h⟩, rfl⟩
  · have ht : (c : ℕ) - x.n < x.aPoints.length := by omega
    refine .inr ⟨x.aPoints[(c : ℕ) - x.n], (foldCopy_eq_some_iff x).2 ⟨(mem_aPoints x).1
      (List.getElem_mem ht), ?_⟩⟩
    have hnd : x.aPoints.Nodup := (List.nodup_finRange _).filter _
    rw [hnd.idxOf_getElem]
    omega

variable {x} {y : LM} (α : x ⟶ y)

theorem foldBase_castAdd (p : Fin x.n) :
    LM.foldBase α (Fin.castAdd _ p) = (α.toAss.toFun p).map (Fin.castAdd _) := by
  unfold LM.foldBase
  rw [dif_pos (show ((Fin.castAdd _ p : Fin _) : ℕ) < x.n from p.isLt)]
  rfl

theorem foldBase_copy {i : Fin x.n} {c} (h : x.foldCopy i = some c) :
    LM.foldBase α c = (α.toAss.toFun i).bind fun j =>
      if y.col j = .m then some (Fin.castAdd _ j) else y.foldCopy j := by
  obtain ⟨ha, hc⟩ := (foldCopy_eq_some_iff x).1 h
  unfold LM.foldBase
  rw [dif_neg (by omega), show (c : ℕ) - x.n = x.aPoints.idxOf i by omega,
    List.getElem?_idxOf ((mem_aPoints x).2 ha), Option.bind_some]

theorem foldFibre_castAdd (j : Fin y.n) :
    LM.foldFibre α (Fin.castAdd _ j) = (α.toAss.fibre j).map (Fin.castAdd _) ++
      if y.col j = .m then (α.toAss.fibre j).reverse.filterMap x.foldCopy else [] := by
  unfold LM.foldFibre
  rw [dif_pos (show ((Fin.castAdd _ j : Fin _) : ℕ) < y.n from j.isLt)]
  rfl

theorem foldFibre_copy {j : Fin y.n} {c} (h : y.foldCopy j = some c) :
    LM.foldFibre α c = (α.toAss.fibre j).reverse.filterMap x.foldCopy := by
  obtain ⟨ha, hc⟩ := (foldCopy_eq_some_iff y).1 h
  unfold LM.foldFibre
  rw [dif_neg (by omega), show (c : ℕ) - y.n = y.aPoints.idxOf j by omega,
    List.getElem?_idxOf ((mem_aPoints y).2 ha), Option.map_some, Option.getD_some]

variable (x) in
theorem castAdd_not_mem_copies (p : Fin x.n) (l : List (Fin x.n)) :
    Fin.castAdd _ p ∉ l.filterMap x.foldCopy := by
  simp only [List.mem_filterMap, not_exists, not_and]
  intro i _ h
  have := le_of_foldCopy x h
  simp at this
  omega

theorem mem_copies {i : Fin x.n} {c} (h : x.foldCopy i = some c) (l : List (Fin x.n)) :
    c ∈ l.filterMap x.foldCopy ↔ i ∈ l := by
  simp only [List.mem_filterMap]
  exact ⟨fun ⟨i', hi', h'⟩ => foldCopy_inj x h' h ▸ hi', fun hi => ⟨i, hi, h⟩⟩

theorem castAdd_ne_of_foldCopy {i : Fin x.n} {c} (h : x.foldCopy i = some c) (p : Fin x.n) :
    Fin.castAdd _ p ≠ c := by
  rintro rfl
  have := le_of_foldCopy x h
  simp at this
  omega

theorem nodup_copies (l : List (Fin x.n)) (hl : l.Nodup) : (l.filterMap x.foldCopy).Nodup :=
  hl.filterMap fun _ _ _ h h' => foldCopy_inj x h h'

theorem nodup_foldFibre (j : Fin (y.n + y.aPoints.length)) : (LM.foldFibre α j).Nodup := by
  rcases cases_ext y j with ⟨j, rfl⟩ | ⟨j₀, h⟩
  · rw [foldFibre_castAdd]
    refine List.nodup_append.2 ⟨(α.toAss.nodup j).map (Fin.castAdd_injective _ _), ?_, ?_⟩
    · split_ifs
      exacts [nodup_copies _ (List.nodup_reverse.2 (α.toAss.nodup j)), List.nodup_nil]
    · intro a ha b hb hab
      subst hab
      obtain ⟨p, -, rfl⟩ := List.mem_map.1 ha
      split_ifs at hb
      exacts [castAdd_not_mem_copies x p _ hb, List.not_mem_nil hb]
  · rw [foldFibre_copy α h]
    exact nodup_copies _ (List.nodup_reverse.2 (α.toAss.nodup j₀))

theorem mem_foldFibre (i : Fin (x.n + x.aPoints.length)) (j : Fin (y.n + y.aPoints.length)) :
    i ∈ LM.foldFibre α j ↔ LM.foldBase α i = some j := by
  have hf (p : Fin x.n) (j : Fin y.n) : p ∈ α.toAss.fibre j ↔ α.toAss.toFun p = some j :=
    α.toAss.mem_fibre p j
  rcases cases_ext x i with ⟨p, rfl⟩ | ⟨i₀, hi⟩ <;>
    rcases cases_ext y j with ⟨j, rfl⟩ | ⟨j₀, hj⟩
  · rw [foldFibre_castAdd, foldBase_castAdd, List.mem_append,
      List.mem_map_of_injective (Fin.castAdd_injective _ _), hf]
    have : Fin.castAdd _ p ∉
        (if y.col j = .m then (α.toAss.fibre j).reverse.filterMap x.foldCopy else []) := by
      split_ifs
      exacts [castAdd_not_mem_copies x p _, List.not_mem_nil]
    simp only [this, or_false, Option.map_eq_some_iff]
    exact ⟨fun h => ⟨j, h, rfl⟩, fun ⟨j', h, e⟩ => Fin.castAdd_injective _ _ e ▸ h⟩
  · rw [foldFibre_copy α hj, foldBase_castAdd]
    simp only [castAdd_not_mem_copies x p, false_iff, Option.map_eq_some_iff, not_exists,
      not_and]
    exact fun j' _ e => castAdd_ne_of_foldCopy hj j' e
  · have hn : i ∉ (α.toAss.fibre j).map (Fin.castAdd _) := fun h => by
      obtain ⟨p, -, e⟩ := List.mem_map.1 h
      exact castAdd_ne_of_foldCopy hi p e
    rw [foldFibre_castAdd, foldBase_copy α hi, List.mem_append, or_iff_right hn]
    cases hα : α.toAss.toFun i₀ with
    | none =>
      simp only [Option.bind_none, reduceCtorEq, iff_false]
      split_ifs
      · rw [mem_copies hi, List.mem_reverse, hf, hα]; simp
      · exact List.not_mem_nil
    | some j' =>
      simp only [Option.bind_some]
      by_cases hm : y.col j' = .m
      · rw [if_pos hm, Option.some_inj, (Fin.castAdd_injective _ _).eq_iff]
        split_ifs with hm'
        · rw [mem_copies hi, List.mem_reverse, hf, hα, Option.some_inj]
        · simp only [List.not_mem_nil, false_iff]
          rintro rfl; exact hm' hm
      · rw [if_neg hm]
        have : y.foldCopy j' ≠ some (Fin.castAdd _ j) := fun h =>
          castAdd_ne_of_foldCopy h j rfl
        simp only [this, iff_false]
        split_ifs with hm'
        · rw [mem_copies hi, List.mem_reverse, hf, hα, Option.some_inj]
          rintro rfl; exact hm hm'
        · exact List.not_mem_nil
  · rw [foldFibre_copy α hj, foldBase_copy α hi, mem_copies hi, List.mem_reverse, hf]
    cases hα : α.toAss.toFun i₀ with
    | none => simp
    | some j' =>
      simp only [Option.bind_some, Option.some_inj]
      by_cases hm : y.col j' = .m
      · rw [if_pos hm, Option.some_inj]
        have ha := ((foldCopy_eq_some_iff y).1 hj).1
        constructor
        · rintro rfl; rw [hm] at ha; cases ha
        · intro e; exact absurd e (castAdd_ne_of_foldCopy hj j')
      · rw [if_neg hm]
        exact ⟨fun e => e ▸ hj, fun h => foldCopy_inj y h hj⟩

/-- The map `f(α)` of `Assoc⊗` with based map `foldBase α` and fibres `foldFibre α`. -/
def foldAss : Ass.Hom (x.n + x.aPoints.length) (y.n + y.aPoints.length) where
  toFinPointed := FinPointed.ofPartial (LM.foldBase α)
  fibre := LM.foldFibre α
  nodup := nodup_foldFibre α
  mem_fibre i j := mem_foldFibre α i j

variable (x) in
theorem foldFibre_id (j : Fin (x.n + x.aPoints.length)) : LM.foldFibre (𝟙 x) j = [j] := by
  rcases cases_ext x j with ⟨j, rfl⟩ | ⟨j₀, h⟩
  · rw [foldFibre_castAdd]
    change [Fin.castAdd _ j] ++ (if x.col j = .m then [j].reverse.filterMap x.foldCopy else []) = _
    split_ifs with hm
    · rw [List.reverse_singleton, List.filterMap_cons_none ((foldCopy_eq_none_iff x).2 hm)]
      rfl
    · rfl
  · rw [foldFibre_copy _ h]
    change [j₀].reverse.filterMap x.foldCopy = _
    rw [List.reverse_singleton, List.filterMap_cons_some h]
    rfl

theorem flatMap_copies {l : List (Fin y.n)} :
    (l.filterMap y.foldCopy).flatMap (LM.foldFibre α) = l.flatMap fun j =>
      if y.col j = .a then (α.toAss.fibre j).reverse.filterMap x.foldCopy else [] := by
  induction l with
  | nil => rfl
  | cons j l ih =>
    rw [List.flatMap_cons]
    cases h : y.foldCopy j with
    | none =>
      rw [List.filterMap_cons_none h, ih, if_neg (by rw [(foldCopy_eq_none_iff y).1 h]; simp),
        List.nil_append]
    | some c =>
      rw [List.filterMap_cons_some h, List.flatMap_cons, ih, foldFibre_copy α h,
        if_pos ((foldCopy_eq_some_iff y).1 h).1]

theorem foldFibre_comp {z : LM} (β : y ⟶ z) (k : Fin (z.n + z.aPoints.length)) :
    LM.foldFibre (α ≫ β) k = (LM.foldFibre β k).flatMap (LM.foldFibre α) := by
  rcases cases_ext z k with ⟨k, rfl⟩ | ⟨k₀, h⟩
  · rw [foldFibre_castAdd, foldFibre_castAdd, List.flatMap_append, List.flatMap_map]
    change List.map _ ((β.toAss.fibre k).flatMap α.toAss.fibre) ++
      (if z.col k = .m then ((β.toAss.fibre k).flatMap α.toAss.fibre).reverse.filterMap
        x.foldCopy else []) = _
    obtain ⟨r, hr⟩ := β.colouring k
    generalize β.toAss.fibre k = l at hr ⊢
    generalize z.col k = Z at hr ⊢
    by_cases hZ : Z = .m
    · subst hZ
      simp only [if_true] at hr ⊢
      rw [flatMap_copies]
      induction l generalizing r with
      | nil => simp at hr
      | cons j l ih =>
        rcases r with _ | r
        · simp only [List.map_cons, List.replicate_zero, List.nil_append, List.cons.injEq,
            List.map_eq_nil_iff] at hr
          obtain ⟨hm, rfl⟩ := hr
          simp [foldFibre_castAdd, hm]
        · simp only [List.map_cons, List.replicate_succ, List.cons_append, List.cons.injEq] at hr
          have hm : y.col j ≠ .m := by rw [hr.1]; simp
          rw [List.flatMap_cons, List.flatMap_cons, List.map_append, List.reverse_append,
            List.filterMap_append, foldFibre_castAdd, if_neg hm, List.reverse_cons,
            List.flatMap_append, List.flatMap_singleton, if_pos hr.1]
          simp only [List.append_nil]
          rw [List.append_assoc, ← List.append_assoc (List.map _ (List.flatMap _ l)), ih r hr.2]
          simp only [List.append_assoc]
    · rw [if_neg hZ, List.append_nil] at hr
      simp only [if_neg hZ, List.flatMap_nil, List.append_nil, List.map_flatMap]
      refine List.flatMap_congr fun j hj => ?_
      have hj' := List.mem_map_of_mem (f := y.col) hj
      rw [hr] at hj'
      rw [foldFibre_castAdd, if_neg (by rw [List.eq_of_mem_replicate hj']; simp), List.append_nil]
  · rw [foldFibre_copy _ h, foldFibre_copy _ h, flatMap_copies]
    change ((β.toAss.fibre k₀).flatMap α.toAss.fibre).reverse.filterMap x.foldCopy = _
    obtain ⟨r, hr⟩ := β.colouring k₀
    rw [if_neg (by rw [((foldCopy_eq_some_iff z).1 h).1]; simp), List.append_nil] at hr
    have ha : ∀ j ∈ (β.toAss.fibre k₀).reverse, y.col j = .a := fun j hj =>
      List.eq_of_mem_replicate (hr ▸ List.mem_map_of_mem (List.mem_reverse.1 hj))
    rw [List.reverse_flatMap, List.filterMap_flatMap]
    exact List.flatMap_congr fun j hj => by rw [if_pos (ha j hj)]; rfl

end FoldMap

/-- The fold map `f : LM⊗ → Assoc⊗` of Lurie, Higher Algebra, Construction 4.6.3.7:
`(⟨n⟩, S) ↦ ⟨n + k⟩`, each map `α` sent to the map of `Assoc⊗` with based map `foldBase α` and
ordered fibres `foldFibre α` (originals in the order of `α`, then the copies in reverse order);
functoriality holds on the fibres, which determine a map of `Assoc⊗`.
Catalogue: qt-con-fold-map-from-the-left-module-operad-to-the-associative-oper. -/
def foldMap_prepWitness : LM.FoldMap where
  map α := FoldMap.foldAss α
  map_id x := assHom_ext_of_fibre _ _ (funext (FoldMap.foldFibre_id x))
  map_comp α β := assHom_ext_of_fibre _ _ (funext (FoldMap.foldFibre_comp α β))
  map_base _ _ := rfl
  map_fibre _ := rfl

end CategoryTheory.BimodulePrep

namespace SSet.BimodulePrep

namespace Diagonal

variable {C : SSet.{u}} (q : C ⟶ assNerve.{u})

/-- An `m`-simplex `A` of `Fun_{Assoc⊗}(N(Δ)ᵒᵖ, C⊗)` as `N(Δ)ᵒᵖ × Δ[m] → C`. -/
def algUncurry (m : SimplexCategoryᵒᵖ) (z : (relativeFunctorSpace cutNerve q).obj m) :
    deltaOpNerve.{u} ⊗ SSet.stdSimplex.obj m.unop ⟶ C :=
  uncurry (yonedaEquiv.symm ((pullback.fst ((ihom deltaOpNerve.{u}).map q)
    (const (X := Δ[0]) (yonedaEquiv (curry (fst deltaOpNerve.{u} Δ[0] ≫ cutNerve))))).app m z))

theorem algUncurry_map {m m' : SimplexCategoryᵒᵖ} (f : m ⟶ m') (z) :
    algUncurry q m' ((relativeFunctorSpace cutNerve q).map f z) =
      (deltaOpNerve.{u} ◁ SSet.stdSimplex.map f.unop) ≫ algUncurry q m z := by
  unfold algUncurry
  rw [← uncurry_natural_left, yonedaEquiv_symm_naturality_left, Quiver.Hom.op_unop,
    NatTrans.naturality_apply]

theorem algUncurry_comp (m : SimplexCategoryᵒᵖ) (z) :
    algUncurry q m z ≫ q = fst _ _ ≫ cutNerve := by
  unfold algUncurry
  rw [← uncurry_natural_right, yonedaEquiv_symm_comp, ← ConcreteCategory.comp_apply,
    ← NatTrans.comp_app, pullback.condition, NatTrans.comp_app, ConcreteCategory.comp_apply,
    ← yonedaEquiv_symm_comp, comp_const,
    ← comp_const (const (yonedaEquiv (𝟙 Δ[0])) : SSet.stdSimplex.obj m.unop ⟶ Δ[0]),
    ← yonedaEquiv_symm_zero, Equiv.symm_apply_apply, uncurry_natural_left, uncurry_curry,
    whiskerLeft_fst_assoc]

open Classical in
/-- The map of simplicial sets underlying `δ`. -/
def deltaMap : deltaOpNerve.{u} ⊗ (fibrationAInfinityAlgebras q : SSet.{u}) ⟶
    bimodule00 q where
  app m := ↾fun x => ⟨(x.1, fun k a y =>
    if deltaOpNerve.map a.op x.1 = (step0Incl ≫ stepTarget).app _ y then
      some ((algUncurry q m x.2.1).app (op k)
        (step0Source.app _ y, SSet.stdSimplex.objEquiv.symm a))
    else none), fun k a y => by
      dsimp only
      split_ifs with h
      · simpa only [Option.isSome_some, true_iff] using h
      · simpa only [Option.isSome_none, Bool.false_eq_true, false_iff] using h,
    fun k j b a y c h => by
      dsimp only at h ⊢
      split_ifs at h with hc
      cases h
      rw [if_pos (by rw [op_comp, Functor.map_comp_apply, hc, NatTrans.naturality_apply])]
      refine congrArg some (Eq.trans ?_ (NatTrans.naturality_apply (algUncurry q m x.2.1) b.op _))
      exact congrArg _ (Prod.ext (NatTrans.naturality_apply step0Source b.op y)
        (SSet.stdSimplex.map_objEquiv_symm a b.op).symm), fun k a y c h => by
      dsimp only at h
      split_ifs at h with hc
      cases h
      exact (congrArg (fun φ : deltaOpNerve.{u} ⊗ SSet.stdSimplex.obj m.unop ⟶ assNerve.{u} =>
        φ.app (op k)
        (step0Source.app _ y, SSet.stdSimplex.objEquiv.symm a)) (algUncurry_comp q m x.2.1)).trans
          rfl⟩
  naturality m m' f := by
    ext x
    refine Subtype.ext (Prod.ext rfl (funext fun k => funext fun a => funext fun y => ?_))
    change (if _ then _ else _) = if _ then _ else _
    rw [show (a ≫ f.unop).op = f ≫ a.op from rfl, Functor.map_comp_apply]
    split_ifs with h1 h2 h2
    · congr 1
      change (algUncurry q m' ((relativeFunctorSpace cutNerve q).map f x.2.1)).app _ _ = _
      rw [algUncurry_map]
      rfl
    · exact absurd h1 h2
    · exact absurd h2 h1
    · rfl

/-- `δ : N(Δ)ᵒᵖ × Alg_{A∞}(C) → Bim00(C)` of Lurie, Higher Algebra, Remark 4.4.1.26, for any
`q : C⊗ → Assoc⊗`: `(τ, A) ↦ τ` with value `A([n])` at each `f : [n] → [k]` of `Step0` over `τ`. -/
def diagonal : Bimodule00Diagonal q where
  map := deltaMap q
  map_base := rfl
  map_value _ _ _ _ _ := rfl

end Diagonal

/-- `(M, ·, 1)` as a discrete monoidal category over `Assoc⊗`: objects `(⟨n⟩, X)`,
and a map over `f : ⟨n⟩ → ⟨n'⟩` of `Assoc⊗` when `Y_j` is the ordered product of `X` over
`f⁻¹(j)`. -/
structure MonoidOperad (M : Type) [Monoid M] : Type where
  /-- `⟨n⟩`. -/
  n : ℕ
  /-- The objects `X_i`. -/
  X : Fin n → M

namespace MonoidOperad
variable {M : Type} [Monoid M]

/-- Maps of `Assoc⊗` whose fibres multiply the source to the target. -/
instance : Category (MonoidOperad M) where
  Hom a b := {f : Ass.Hom a.n b.n // ∀ j, ((f.fibre j).map a.X).prod = b.X j}
  id a := ⟨𝟙 (show Assoc from a.n), fun _ => List.prod_singleton⟩
  comp {a b c} f g := ⟨@CategoryStruct.comp Assoc _ a.n b.n c.n f.1 g.1, fun k => by
    change (((g.1.fibre k).flatMap f.1.fibre).map a.X).prod = c.X k
    rw [List.map_flatMap, CategoryTheory.BimodulePrep.prod_flatMap, ← g.2 k]
    simp only [f.2]⟩
  id_comp f := Subtype.ext (Category.id_comp (obj := Assoc) f.1)
  comp_id f := Subtype.ext (Category.comp_id (obj := Assoc) f.1)
  assoc f g h := Subtype.ext (Category.assoc (obj := Assoc) f.1 g.1 h.1)

/-- The projection to `Assoc⊗`. -/
def toAss : MonoidOperad M ⥤ Assoc where
  obj a := show Assoc from a.n
  map f := f.1

end MonoidOperad

/-- The ∞-operad `N(MonoidOperad M) → Assoc⊗`. -/
def monoidOperadProj (M : Type) [Monoid M] :
    (uliftFunctor.obj (nerve (MonoidOperad M)) : SSet.{u}) ⟶ assNerve.{u} :=
  uliftFunctor.map (nerveMap MonoidOperad.toAss)

/-- The diagonal map `δ : N(Δ)ᵒᵖ × Alg_{A∞}(C) → Bim00(C)` (Lurie, Higher Algebra, Remark
4.4.1.26) for `C⊗ → Assoc⊗` the ∞-operad of the monoidal category `(ℕ, ·, 1)` (discrete): the
source's formula `(τ, A) ↦ (τ, A([n]) at f)`, not the vacuous map of the empty ∞-operad.
Catalogue: qt-con-the-diagonal-map-n-op-alg-a-c-bim00-c. -/
def monoidDiagonal_prepWitness : Bimodule00Diagonal (monoidOperadProj.{u} ℕ) :=
  Diagonal.diagonal _

end SSet.BimodulePrep

namespace SSet

/-- Agreement (Lurie, Higher Algebra, Construction 5.1.4.6): the section `s` of `A ∈ Alg_{/E_k}(C)`
into `D^⊗ = C^⊗ ×_{E_k^⊗} (E₁^⊗ × E_{k-1}^⊗)` is ⸢composition with `A`⸣: a map
`g : P × E_{k-1}^⊗ → D^⊗` is `ekAlgebraSection` exactly when its `C^⊗`-component is
`A ∘ ⊠ ∘ (π × id)` and its base component is `π × id`.
Catalogue: qt-con-the-category-rmoda-c-of-module-objects-over-an-e-algebra-a. -/
theorem ekAlgebraSection_agreement {C E E' Ek P : SSet.{u}} (π : P ⟶ E) (q : C ⟶ Ek)
    (pEk : Ek ⟶ finPointedNerve.{u}) (box : E ⊗ E' ⟶ Ek)
    (A : (edgePreservingFunctors (𝟙 Ek) q (IsInertOver pEk) (IsInertOver (q ≫ pEk)) :
      SSet.{u}) _⦋0⦌) (g : P ⊗ E' ⟶ pullback q box) :
    g = ekAlgebraSection π q pEk box A ↔
      g ≫ pullback.fst q box = (π ⊗ₘ 𝟙 E') ≫ box ≫ relativeFunctorSpace.toHom A.1 ∧
        g ≫ pullback.snd q box = π ⊗ₘ 𝟙 E' := by
  constructor
  · rintro rfl
    exact ⟨pullback.lift_fst _ _ _, pullback.lift_snd _ _ _⟩
  · rintro ⟨h₁, h₂⟩
    exact pullback.hom_ext (h₁.trans (pullback.lift_fst _ _ _).symm)
      (h₂.trans (pullback.lift_snd _ _ _).symm)

/-- Agreement (Lurie, Higher Algebra, Construction 5.1.4.6): `RModA²(C) = rmodSqOver` is the fibre
product `E_{k-1}^⊗ ×_{Alg²(D)} RMod²(D)` of the section of `A` (`ekAlgebraSection`, with the base)
and the restriction `RMod²(D) → Alg²(D)` along `Assoc² → LM²`.
Catalogue: qt-con-the-category-rmoda-c-of-module-objects-over-an-e-algebra-a. -/
theorem rmodSqOver_agreement {C E E' Ek L P : SSet.{u}} (π : P ⟶ E) (πL : L ⟶ E)
    (IL : L _⦋1⦌ → Prop) (j : P ⟶ L) (q : C ⟶ Ek) (pEk : Ek ⟶ finPointedNerve.{u})
    (pE : E ⟶ finPointedNerve.{u}) (box : E ⊗ E' ⟶ Ek)
    (A : (edgePreservingFunctors (𝟙 Ek) q (IsInertOver pEk) (IsInertOver (q ≫ pEk)) :
      SSet.{u}) _⦋0⦌) :
    IsPullback (pullback.fst _ _ : rmodSqOver π πL IL j q pEk pE box A ⟶ E') (pullback.snd _ _)
      (lift (curry (ekAlgebraSection π q pEk box A)) (𝟙 E'))
      (lift ((familyAlgebras πL IL (pullback.snd q box) pE).ι ≫ pullback.fst _ _ ≫ (pre j).app _)
        ((familyAlgebras πL IL (pullback.snd q box) pE).ι ≫ pullback.snd _ _)) :=
  IsPullback.of_hasPullback _ _

/-- Agreement (Lurie, Higher Algebra, Construction 5.1.4.9): `γ = ekModuleArrow h ⊠` sends
`(l, t) ∈ LM² × E_{k-1}^⊗` to the arrow `s ↦ h(l, s) ⊠ t` of `E_k^⊗`, simplexwise.
Catalogue: qt-con-the-comparison-functor-and-the-forgetful-functor-from-e-modu. -/
theorem ekModuleArrow_agreement {E E' Ek L : SSet.{u}} (h : L ⊗ Δ[1] ⟶ E) (box : E ⊗ E' ⟶ Ek)
    (n : SimplexCategoryᵒᵖ) (s : (Δ[1] : SSet.{u}).obj n) (l : L.obj n) (t : E'.obj n) :
    (uncurry (ekModuleArrow h box)).app n (s, (l, t)) = box.app n (h.app n (l, s), t) := by
  rw [ekModuleArrow, uncurry_curry]
  rfl

end SSet

