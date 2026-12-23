import Canon.AlgebraicTopology.Quasicategory.Algebra.Bimodule.Basic.Sanity
import Canon.AlgebraicTopology.Quasicategory.Operad.OperadicColimit
import Canon.Lemmas.FoundationalLemmas.MaxOrder.SymmetricMonoidal
import Canon.Lemmas.SSet.CoconeSpaceMap
import Canon.Lemmas.SSet.MapsToColimitNerve

/-!
# Modules in a semilattice

A semilattice with a least element is a symmetric monoidal ∞-category under the join, and each of
its elements is an algebra.  Over any ∞-operad, and for elements `c ≤ m`, the algebra `c` has a
module with the value `m`: at a semi-inert arrow its family has the member `m` at the elements in
the image of the arrow and the member `c` at the others.

## Main results

* `Supplements.JoinModules.moduleAt`: this module, and `pairAt_value` for its values.
* `Supplements.JoinModules.isCompatibleWithColimitsOfShape_proj`: geometric realizations exist
  in a semilattice, and its tensor product preserves them.
-/

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonoidalClosed Simplicial
  Opposite

noncomputable section

namespace Supplements.JoinModules

open SSet FoundationalLemmas.MaxOrder

/-- The pointed map of an edge of `N(Fin∗)` sends the element `i` to the element `j`. -/
def Sends (e : finPointedNerve.{0} _⦋1⦌) (i j : ℕ) : Prop :=
  ∃ (a : Fin (e.down.obj 0)) (b : Fin (e.down.obj 1)), a.val = i ∧ b.val = j ∧
    e.down.hom.hom.toFun (some a) = some b

theorem sends_mk₁_iff {X Y : FinPointed} (f : X ⟶ Y) (i j : ℕ) :
    Sends (ULift.up (ComposableArrows.mk₁ f)) i j ↔
      ∃ (a : Fin X) (b : Fin Y), a.val = i ∧ b.val = j ∧ f.hom.toFun (some a) = some b :=
  Iff.rfl

theorem sends_comp_iff {X Y Z : FinPointed} (f : X ⟶ Y) (g : Y ⟶ Z) (i k : ℕ) :
    Sends (ULift.up (ComposableArrows.mk₁ (f ≫ g))) i k ↔
      ∃ j, Sends (ULift.up (ComposableArrows.mk₁ f)) i j ∧
        Sends (ULift.up (ComposableArrows.mk₁ g)) j k := by
  simp only [sends_mk₁_iff]
  have key : ∀ a : Fin X, (f ≫ g).hom.toFun (some a) = g.hom.toFun (f.hom.toFun (some a)) :=
    fun _ => rfl
  constructor
  · rintro ⟨a, c, rfl, rfl, h⟩
    rw [key] at h
    cases hf : f.hom.toFun (some a) with
    | none =>
      rw [hf, show g.hom.toFun none = none from g.hom.map_point] at h
      exact absurd h (by simp)
    | some b => exact ⟨b, ⟨a, b, rfl, rfl, hf⟩, b, c, rfl, rfl, by rwa [hf] at h⟩
  · rintro ⟨j, ⟨a, b, rfl, rfl, h⟩, b', c, hb, rfl, h'⟩
    obtain rfl := Fin.ext hb
    exact ⟨a, c, rfl, rfl, by rw [key, h, h']⟩

/-- The pointed map of the long edge of a triangle is the composite of the other two. -/
theorem sends_δ_one_iff (τ : finPointedNerve.{0} _⦋2⦌) (i k : ℕ) :
    Sends (finPointedNerve.{0}.δ 1 τ) i k ↔
      ∃ j, Sends (finPointedNerve.{0}.δ 2 τ) i j ∧ Sends (finPointedNerve.{0}.δ 0 τ) j k := by
  obtain ⟨τ⟩ := τ
  obtain ⟨X, Y, Z, f, g, rfl⟩ := ComposableArrows.mk₂_surjective τ
  exact sends_comp_iff f g i k

variable {M : Type} [SemilatticeSup M] {A : SSet.{0}}

theorem δ_one_map_mkOfLe {n : ℕ} (x : A _⦋n⦌) (i j : Fin (n + 1)) (h : i ≤ j) :
    A.δ 1 (A.map (SimplexCategory.mkOfLe i j h).op x) =
      A.map (SimplexCategory.const ⦋0⦌ ⦋n⦌ i).op x := by
  change A.map (SimplexCategory.δ 1).op (A.map _ x) = _
  rw [← Functor.map_comp_apply, ← op_comp, SimplexCategory.eq_const_of_zero
    (SimplexCategory.δ 1 ≫ _)]
  rfl

theorem δ_zero_map_mkOfLe {n : ℕ} (x : A _⦋n⦌) (i j : Fin (n + 1)) (h : i ≤ j) :
    A.δ 0 (A.map (SimplexCategory.mkOfLe i j h).op x) =
      A.map (SimplexCategory.const ⦋0⦌ ⦋n⦌ j).op x := by
  change A.map (SimplexCategory.δ 0).op (A.map _ x) = _
  rw [← Functor.map_comp_apply, ← op_comp, SimplexCategory.eq_const_of_zero
    (SimplexCategory.δ 0 ≫ _)]
  rfl

/-- A simplex of families from values at its vertices. -/
def simplex (b : A ⟶ finPointedNerve.{0}) (v : A _⦋0⦌ → ℕ → M)
    (h : ∀ (e : A _⦋1⦌) i j, Sends (b.app _ e) i j → v (A.δ 1 e) i ≤ v (A.δ 0 e) j) {n : ℕ}
    (x : A _⦋n⦌) : ComposableArrows (Family M) n where
  obj i := ⟨(b.app _ x).down.obj i, fun z => v (A.map (SimplexCategory.const ⦋0⦌ ⦋n⦌ i).op x) z.val⟩
  map {i j} u := ⟨(b.app _ x).down.map u, fun a c hac => by
    have := h (A.map (SimplexCategory.mkOfLe i j (leOfHom u)).op x) a.val c.val (by
      rw [NatTrans.naturality_apply]
      exact ⟨a, c, rfl, rfl, hac⟩)
    rwa [δ_one_map_mkOfLe, δ_zero_map_mkOfLe] at this⟩
  map_id i := Subtype.ext ((b.app _ x).down.map_id i)
  map_comp u w := Subtype.ext ((b.app _ x).down.map_comp u w)

omit [SemilatticeSup M] in
theorem family_congr {X X' : FinPointed} {w w' : ℕ → M} (hX : X = X') (hw : w = w') :
    (⟨X, fun z => w z.val⟩ : Family M) = ⟨X', fun z => w' z.val⟩ := by
  subst hX hw
  rfl

/-- A map into the nerve of families from a map to `N(Fin∗)` and values at the vertices. -/
def toTotal (b : A ⟶ finPointedNerve.{0}) (v : A _⦋0⦌ → ℕ → M)
    (h : ∀ (e : A _⦋1⦌) i j, Sends (b.app _ e) i j → v (A.δ 1 e) i ≤ v (A.δ 0 e) j) :
    A ⟶ total M where
  app n := ↾fun x => ULift.up (simplex b v h (n := n.unop.len) x)
  naturality n n' θ := by
    ext x
    refine ULift.ext _ _ (simplex_ext ?_ fun i => ?_)
    · exact congrArg ULift.down (NatTrans.naturality_apply b θ (x := x))
    · refine family_congr
        (congrArg (fun t => t.down.obj i) (NatTrans.naturality_apply b θ (x := x))) ?_
      change v (A.map _ (A.map θ x)) = v (A.map _ x)
      rw [← Functor.map_comp_apply]
      refine congrArg (fun g => v (A.map g x)) (Quiver.Hom.unop_inj ?_)
      exact SimplexCategory.const_comp _ _ _

theorem toTotal_proj (b : A ⟶ finPointedNerve.{0}) (v : A _⦋0⦌ → ℕ → M)
    (h : ∀ (e : A _⦋1⦌) i j, Sends (b.app _ e) i j → v (A.δ 1 e) i ≤ v (A.δ 0 e) j) :
    toTotal b v h ≫ proj M = b :=
  rfl

theorem toTotal_vertex (b : A ⟶ finPointedNerve.{0}) (v : A _⦋0⦌ → ℕ → M)
    (h : ∀ (e : A _⦋1⦌) i j, Sends (b.app _ e) i j → v (A.δ 1 e) i ≤ v (A.δ 0 e) j)
    (x : A _⦋0⦌) : ((toTotal b v h).app _ x).down.obj 0 =
      ⟨(b.app _ x).down.obj 0, fun z => v x z.val⟩ :=
  family_congr rfl (congrArg v ((congrArg (fun g => A.map g x) (congrArg Quiver.Hom.op
    (Subsingleton.elim _ (𝟙 _)))).trans (Functor.map_id_apply _ _ _)))

section Square

variable {O : SSet.{0}}

/-- The square of an edge of the arrows. -/
abbrev square (E : ((ihom Δ[1]).obj O) _⦋1⦌) : Δ[1] ⊗ Δ[1] ⟶ O :=
  uncurry (SSet.yonedaEquiv.symm E)

theorem square_app (E : ((ihom Δ[1]).obj O) _⦋1⦌) {n : SimplexCategoryᵒᵖ}
    (a b : (Δ[1] : SSet.{0}).obj n) :
    (square E).app n (a, b) = ((ihom.ev Δ[1]).app O).app n (a, (SSet.yonedaEquiv.symm E).app n b) := by
  rw [square, uncurry_eq]
  rfl

theorem evalArrow_eq (E : ((ihom Δ[1]).obj O) _⦋1⦌) (i : Fin 2) :
    (evalArrow O i).app _ E = (square E).app _
      (stdSimplex.objEquiv.symm (SimplexCategory.const ⦋1⦌ ⦋1⦌ i), stdSimplex.objEquiv.symm (𝟙 _)) := by
  rw [square_app, evalArrow, NatTrans.comp_app_apply]
  refine congrArg (((ihom.ev Δ[1]).app O).app _) (Prod.ext ?_ ?_)
  · exact stdSimplex.objEquiv.injective (by ext j; rfl)
  · exact ((SSet.yonedaEquiv.apply_symm_apply E).symm : _)

theorem edgeOfArrowVertex_eq (E : ((ihom Δ[1]).obj O) _⦋1⦌) (i : Fin 2) :
    edgeOfArrowVertex (((ihom Δ[1]).obj O).map (SimplexCategory.const ⦋0⦌ ⦋1⦌ i).op E) =
      (square E).app _
        (stdSimplex.objEquiv.symm (𝟙 _), stdSimplex.objEquiv.symm (SimplexCategory.const ⦋1⦌ ⦋1⦌ i)) := by
  rw [square_app, edgeOfArrowVertex, uncurry_eq, SSet.yonedaEquiv_comp, NatTrans.comp_app_apply]
  refine congrArg (((ihom.ev Δ[1]).app O).app _) (Prod.ext rfl ?_)
  change (SSet.yonedaEquiv.symm (((ihom Δ[1]).obj O).map (SimplexCategory.const ⦋0⦌ ⦋1⦌ i).op E)).app
    (op ⦋1⦌) (stdSimplex.objEquiv.symm (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0)) =
      (SSet.yonedaEquiv.symm E).app _ (stdSimplex.objEquiv.symm (SimplexCategory.const ⦋1⦌ ⦋1⦌ i))
  rw [SSet.yonedaEquiv_symm_app_objEquiv_symm, SSet.yonedaEquiv_symm_app_objEquiv_symm,
    ← Functor.map_comp_apply, ← op_comp]
  exact congrArg (fun g => ((ihom Δ[1]).obj O).map (Quiver.Hom.op g) E)
    (SimplexCategory.const_comp _ _ _)

theorem δ_square (E : ((ihom Δ[1]).obj O) _⦋1⦌) (k : Fin 3) (s t : ⦋2⦌ ⟶ ⦋1⦌) :
    O.δ k ((square E).app _ (stdSimplex.objEquiv.symm s, stdSimplex.objEquiv.symm t)) =
      (square E).app _ (stdSimplex.objEquiv.symm (SimplexCategory.δ k ≫ s),
        stdSimplex.objEquiv.symm (SimplexCategory.δ k ≫ t)) :=
  (NatTrans.naturality_apply (square E) _ (x := _)).symm

/-- A square of arrows commutes on elements. -/
theorem exists_sends_iff (pO : O ⟶ finPointedNerve.{0}) (E : ((ihom Δ[1]).obj O) _⦋1⦌) (i k : ℕ) :
    (∃ j, Sends (pO.app _ (edgeOfArrowVertex (((ihom Δ[1]).obj O).δ 1 E))) i j ∧
        Sends (pO.app _ ((evalArrow O 1).app _ E)) j k) ↔
      ∃ j, Sends (pO.app _ ((evalArrow O 0).app _ E)) i j ∧
        Sends (pO.app _ (edgeOfArrowVertex (((ihom Δ[1]).obj O).δ 0 E))) j k := by
  have h (s t : ⦋2⦌ ⟶ ⦋1⦌) := sends_δ_one_iff (pO.app _ ((square E).app (op ⦋2⦌)
    (stdSimplex.objEquiv.symm s, stdSimplex.objEquiv.symm t))) i k
  simp only [SimplicialObject.δ, ← NatTrans.naturality_apply] at h
  have e (k : Fin 3) (s t : ⦋2⦌ ⟶ ⦋1⦌) (s' t' : ⦋1⦌ ⟶ ⦋1⦌) (hs : SimplexCategory.δ k ≫ s = s')
      (ht : SimplexCategory.δ k ≫ t = t') := (δ_square E k s t).trans
    (congrArg₂ (fun s t => (square E).app (op ⦋1⦌) (stdSimplex.objEquiv.symm s,
      stdSimplex.objEquiv.symm t)) hs ht)
  have h1 := h (SimplexCategory.σ 1) (SimplexCategory.σ 0)
  have h2 := h (SimplexCategory.σ 0) (SimplexCategory.σ 1)
  simp only [SimplicialObject.δ] at e
  rw [e 1 _ _ (𝟙 _) (𝟙 _) (by ext j; fin_cases j <;> rfl) (by ext j; fin_cases j <;> rfl),
    e 2 _ _ (𝟙 _) (SimplexCategory.const ⦋1⦌ ⦋1⦌ 0) (by ext j; fin_cases j <;> rfl)
      (by ext j; fin_cases j <;> rfl),
    e 0 _ _ (SimplexCategory.const ⦋1⦌ ⦋1⦌ 1) (𝟙 _) (by ext j; fin_cases j <;> rfl)
      (by ext j; fin_cases j <;> rfl), ← edgeOfArrowVertex_eq, ← evalArrow_eq] at h1
  rw [e 1 _ _ (𝟙 _) (𝟙 _) (by ext j; fin_cases j <;> rfl) (by ext j; fin_cases j <;> rfl),
    e 2 _ _ (SimplexCategory.const ⦋1⦌ ⦋1⦌ 0) (𝟙 _) (by ext j; fin_cases j <;> rfl)
      (by ext j; fin_cases j <;> rfl),
    e 0 _ _ (𝟙 _) (SimplexCategory.const ⦋1⦌ ⦋1⦌ 1) (by ext j; fin_cases j <;> rfl)
      (by ext j; fin_cases j <;> rfl), ← edgeOfArrowVertex_eq, ← evalArrow_eq] at h2
  have d (i : Fin 2) : SimplexCategory.δ i.rev = SimplexCategory.const ⦋0⦌ ⦋1⦌ i :=
    SimplexCategory.eq_const_of_zero _ |>.trans (by fin_cases i <;> rfl)
  rw [SimplicialObject.δ, SimplicialObject.δ, show SimplexCategory.δ 1 = _ from d 0,
    show SimplexCategory.δ 0 = _ from d 1]
  exact h1.symm.trans h2

end Square

theorem map_const_eq (e : A _⦋1⦌) (i : Fin 2) :
    A.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ i).op e = A.δ i.rev e :=
  congrArg (fun g => A.map (Quiver.Hom.op g) e)
    ((SimplexCategory.eq_const_of_zero (SimplexCategory.δ i.rev)).trans (by fin_cases i <;> rfl)).symm

/-- An edge over an inert map that keeps the values is coCartesian. -/
theorem isCocartesianEdge_toTotal [OrderBot M] (b : A ⟶ finPointedNerve.{0}) (v : A _⦋0⦌ → ℕ → M)
    (h : ∀ (e : A _⦋1⦌) i j, Sends (b.app _ e) i j → v (A.δ 1 e) i ≤ v (A.δ 0 e) j) (e : A _⦋1⦌)
    (hi : FinPointed.inert (b.app _ e).down.hom)
    (he : ∀ i j, Sends (b.app _ e) i j → v (A.δ 1 e) i = v (A.δ 0 e) j) :
    IsCocartesianEdge (proj M) ((toTotal b v h).app _ e) := by
  have e1 : (toTotal b v h).app _ e = edge (simplex b v h e).hom :=
    ULift.ext _ _ (ComposableArrows.ext₁ rfl rfl (by simp; rfl))
  rw [e1, isCocartesianEdge_edge_iff]
  funext j
  have hs : ∀ (i : Fin ((b.app _ e).down.obj 0)),
      (b.app _ e).down.hom.hom.toFun (some i) = some j →
        ((simplex b v h e).obj 0).val i = ((simplex b v h e).obj 1).val j := fun i hij =>
    (congrArg (fun x => v x i.val) (map_const_eq e 0)).trans ((he i.val j.val
      ⟨i, j, rfl, rfl, hij⟩).trans (congrArg (fun x => v x j.val) (map_const_eq e 1)).symm)
  obtain ⟨_ | i, hij, -⟩ := hi j
  · exact absurd ((b.app _ e).down.hom.hom.map_point.symm.trans hij) (by simp)
  · refine le_antisymm ?_ (Finset.sup_le fun i hi => (hs i (Finset.mem_filter.1 hi).2).le)
    exact (hs i hij).ge.trans (Finset.le_sup (f := ((simplex b v h e).obj 0).val)
      (Finset.mem_filter.2 ⟨Finset.mem_univ _, hij⟩))

section Arrows

variable {O : SSet.{0}} (pO : O ⟶ finPointedNerve.{0}) (c m : M)

open Classical in
/-- The value `m` at the elements in the image of an arrow and `c` at the others. -/
def mark (y : ((ihom Δ[1]).obj O) _⦋0⦌) (z : ℕ) : M :=
  if ∃ i, Sends (pO.app _ (edgeOfArrowVertex y)) i z then m else c

variable {c m}

/-- The families of the marked values, over the targets of the arrows. -/
def arrowFamilies (h : c ≤ m) : (ihom Δ[1]).obj O ⟶ total M :=
  toTotal (evalArrow O 1 ≫ pO) (mark pO c m) fun E i j hij => by
    unfold mark
    by_cases h0 : ∃ x, Sends (pO.app _ (edgeOfArrowVertex (((ihom Δ[1]).obj O).δ 1 E))) x i
    · obtain ⟨x, hx⟩ := h0
      obtain ⟨y, -, hy⟩ := (exists_sends_iff pO E x j).1 ⟨i, hx, hij⟩
      rw [if_pos ⟨x, hx⟩, if_pos ⟨y, hy⟩]
    · rw [if_neg h0]
      split_ifs
      exacts [h, le_rfl]

theorem exists_sends_of_inert {e e' : finPointedNerve.{0} _⦋1⦌} (hi : FinPointed.inert e.down.hom)
    (h : e.down.obj 1 = e'.down.obj 0) {y j : ℕ} (hy : Sends e' y j) : ∃ x, Sends e x y := by
  obtain ⟨a, b, rfl, rfl, -⟩ := hy
  obtain ⟨_ | x, hx, -⟩ := hi ⟨a.val, a.2.trans_eq h.symm⟩
  · exact absurd (e.down.hom.hom.map_point.symm.trans hx) (by simp)
  · exact ⟨x.val, x, _, rfl, rfl, hx⟩

theorem eq_of_sends_of_inert {e : finPointedNerve.{0} _⦋1⦌} (hi : FinPointed.inert e.down.hom)
    {x x' j : ℕ} (hx : Sends e x j) (hx' : Sends e x' j) : x = x' := by
  obtain ⟨a, b, rfl, rfl, hab⟩ := hx
  obtain ⟨a', b', rfl, hb, hab'⟩ := hx'
  obtain rfl := Fin.ext hb
  exact congrArg Fin.val (Option.some.inj ((hi b').unique hab hab'))

theorem obj_eq (E : ((ihom Δ[1]).obj O) _⦋1⦌) :
    (pO.app _ ((evalArrow O 0).app _ E)).down.obj 1 =
      (pO.app _ (edgeOfArrowVertex (((ihom Δ[1]).obj O).δ 0 E))).down.obj 0 := by
  have h : O.δ 0 ((evalArrow O 0).app _ E) =
      O.δ 1 (edgeOfArrowVertex (((ihom Δ[1]).obj O).δ 0 E)) := by
    rw [evalArrow_eq, show ((ihom Δ[1]).obj O).δ 0 E = _ from (map_const_eq E 1).symm,
      edgeOfArrowVertex_eq]
    refine ((NatTrans.naturality_apply (square E) _ (x := _)).symm.trans
      (congrArg ((square E).app _) (Prod.ext ?_ ?_))).trans
        (NatTrans.naturality_apply (square E) _ (x := _))
    · exact stdSimplex.objEquiv.injective (by ext j; fin_cases j; rfl)
    · exact stdSimplex.objEquiv.injective (by ext j; fin_cases j; rfl)
  have h' := congrArg (fun t => (pO.app _ t).down.obj 0) h
  simp only [SimplicialObject.δ, NatTrans.naturality_apply] at h'
  exact h'

/-- Edges with inert ends go to coCartesian edges. -/
theorem isCocartesianEdge_arrowFamilies [OrderBot M] (h : c ≤ m) (E : ((ihom Δ[1]).obj O) _⦋1⦌)
    (h₀ : FinPointed.inert (pO.app _ ((evalArrow O 0).app _ E)).down.hom)
    (h₁ : FinPointed.inert (pO.app _ ((evalArrow O 1).app _ E)).down.hom) :
    IsCocartesianEdge (proj M) ((arrowFamilies pO h).app _ E) := by
  refine isCocartesianEdge_toTotal _ _ _ E h₁ fun i j hij => ?_
  unfold mark
  classical
  refine if_congr ⟨?_, ?_⟩ rfl rfl
  · rintro ⟨x, hx⟩
    obtain ⟨y, -, hy⟩ := (exists_sends_iff pO E x j).1 ⟨i, hx, hij⟩
    exact ⟨y, hy⟩
  · rintro ⟨y, hy⟩
    obtain ⟨x, hx⟩ := exists_sends_of_inert h₀ (obj_eq pO E) hy
    obtain ⟨z, hz, hz'⟩ := (exists_sends_iff pO E x j).2 ⟨y, hx, hy⟩
    obtain rfl := eq_of_sends_of_inert h₁ hij hz'
    exact ⟨x, hz⟩

/-- The semi-inert arrows with their marked values. -/
def values (h : c ≤ m) : (semiInertArrowCategory pO : SSet.{0}) ⟶ pullback (proj M) pO :=
  pullback.lift ((semiInertArrowCategory pO).ι ≫ arrowFamilies pO h)
    (semiInertArrowCategory.eval pO 1) (by rw [Category.assoc, arrowFamilies, toTotal_proj]; rfl)

theorem values_fst (h : c ≤ m) : values pO h ≫ pullback.fst (proj M) pO =
    (semiInertArrowCategory pO).ι ≫ arrowFamilies pO h :=
  pullback.lift_fst _ _ _

theorem values_snd (h : c ≤ m) :
    values pO h ≫ pullback.snd (proj M) pO = semiInertArrowCategory.eval pO 1 :=
  pullback.lift_snd _ _ _

variable (c) in
/-- The constant families. -/
def constant : O ⟶ pullback (proj M) pO :=
  pullback.lift (toTotal pO (fun _ _ => c) fun _ _ _ _ => le_rfl) (𝟙 O)
    (by rw [toTotal_proj, Category.id_comp])

variable (c) in
theorem constant_snd : constant pO c ≫ pullback.snd (proj M) pO = 𝟙 O :=
  pullback.lift_snd _ _ _

/-- At the null arrows the marked values are constant. -/
theorem values_null (h : c ≤ m) : (nullArrows pO).ι ≫ values pO h =
    nullArrows.eval pO 1 ≫ constant pO c := by
  refine pullback.hom_ext ?_ ?_
  · rw [Category.assoc, Category.assoc, values_fst, constant, pullback.lift_fst]
    refine hom_ext_vertices (M := M) rfl fun y => ULift.ext _ _ (ComposableArrows.ext₀ ?_)
    refine ((toTotal_vertex (M := M) _ _ _ _).trans ?_).trans (toTotal_vertex (M := M) _ _ _ _).symm
    refine family_congr (w' := fun _ => c) rfl (funext fun z => if_neg ?_)
    rintro ⟨_, a, b, -, -, hab⟩
    exact absurd ((BimoduleSanity.mem_fullSubcomplex_zero.1 y.2 (some a)).symm.trans hab) (by simp)
  · rw [Category.assoc, Category.assoc, values_snd, constant_snd, Category.comp_id]

variable (c) in
/-- The constant algebra. -/
def algebra [OrderBot M] : (algSections pO (pullback.snd (proj M) pO) : SSet.{0}) _⦋0⦌ :=
  ⟨BimoduleSanity.vertexOfHom' (constant pO c) (constant_snd pO c),
    (mem_edgePreservingFunctors_iff _).2 fun e he => by
      rw [BimoduleSanity.toHom_vertexOfHom']
      have h2 : (pullback.snd (proj M) pO).app _ ((constant pO c).app _ e) = e :=
        congrArg (fun φ => φ.app _ e) (constant_snd pO c)
      refine ⟨by rw [NatTrans.comp_app_apply, h2]; exact he.1,
        BimoduleSanity.isCocartesianEdge_pullback ?_ (by rw [h2]; exact he.2)⟩
      rw [← NatTrans.comp_app_apply, constant, pullback.lift_fst]
      exact isCocartesianEdge_toTotal _ _ _ _ he.1 fun _ _ _ => rfl⟩

open Classical in
/-- The family over `x` of the values of a map. -/
def sectionAt {B C S Y : SSet.{0}} (π : Y ⟶ B) {r : Y ⟶ S} {q : C ⟶ S} (T : Y ⟶ C)
    (hT : T ≫ q = r) {n : SimplexCategoryᵒᵖ} (x : B.obj n) : (fiberwiseSections π r q).obj n :=
  ⟨(x, fun _ a y => if B.map a.op x = π.app _ y then some (T.app _ y) else none),
    fun k a y => by by_cases h : B.map a.op x = π.app _ y <;> simp [h],
    fun k j b a y c h => by
      dsimp only at h ⊢
      by_cases hx : B.map a.op x = π.app _ y
      · rw [if_pos hx, Option.some.injEq] at h
        subst h
        have e : B.map (b ≫ a).op x = π.app _ (Y.map b.op y) := by
          rw [op_comp, Functor.map_comp_apply, hx, NatTrans.naturality_apply]
        rw [if_pos e, NatTrans.naturality_apply]
      · rw [if_neg hx] at h; exact absurd h (by simp),
    fun k a y c h => by
      dsimp only at h
      by_cases hx : B.map a.op x = π.app _ y
      · rw [if_pos hx, Option.some.injEq] at h
        rw [← h, ← NatTrans.comp_app_apply, hT]
      · rw [if_neg hx] at h; exact absurd h (by simp)⟩

theorem eq_of_sectionAt {B C S Y : SSet.{0}} (π : Y ⟶ B) {r : Y ⟶ S} {q : C ⟶ S} (T : Y ⟶ C)
    (hT : T ≫ q = r) {n : SimplexCategoryᵒᵖ} (x : B.obj n) {k : SimplexCategory} {a : k ⟶ n.unop}
    {y : Y.obj (op k)} {c : C.obj (op k)} (h : (sectionAt π T hT x).1.2 k a y = some c) :
    c = T.app _ y := by
  dsimp only [sectionAt] at h
  split_ifs at h
  exact (Option.some.inj h).symm

theorem sectionAt_mem [OrderBot M] (h : c ≤ m) {n : SimplexCategoryᵒᵖ} (x : O.obj n) :
    sectionAt (semiInertArrowCategory.eval pO 0) (values pO h) (values_snd pO h) x ∈
      (modObjects pO (pullback.snd (proj M) pO)).obj n := by
  intro f a y z hy hz
  obtain rfl := eq_of_sectionAt _ _ (values_snd pO h) _ (a := a ≫ f) hz
  have h2 : (pullback.snd (proj M) pO).app _ ((values pO h).app _ y) =
      (semiInertArrowCategory.eval pO 1).app _ y := congrArg (fun φ => φ.app _ y) (values_snd pO h)
  refine ⟨by rw [NatTrans.comp_app_apply, h2]; exact hy.2.1,
    BimoduleSanity.isCocartesianEdge_pullback ?_ (by rw [h2]; exact hy.2.2)⟩
  rw [← NatTrans.comp_app_apply, values_fst]
  exact isCocartesianEdge_arrowFamilies pO h _ hy.1.1 hy.2.1

theorem uncurry_const {C : SSet.{0}} (q : C ⟶ O) (A : (algSections pO q : SSet.{0}) _⦋0⦌)
    {n : SimplexCategory} (t : (Δ[0] : SSet.{0}).obj (op n)) :
    uncurry (SSet.yonedaEquiv.symm ((algSections.toFun q).app _
      ((algSections pO q).ι.app _ ((const (X := Δ[0]) A).app _ t)))) =
        fst O _ ≫ relativeFunctorSpace.toHom A.1 := by
  have hu : uncurry (SSet.yonedaEquiv.symm ((algSections.toFun q).app _ A.1)) =
      fst O Δ[0] ≫ relativeFunctorSpace.toHom A.1 := by
    have h1 : fst O Δ[0] ≫ lift (𝟙 O) (stdSimplex.isTerminalObj₀.from O) = 𝟙 _ :=
      CartesianMonoidalCategory.hom_ext _ _ (by simp) (stdSimplex.isTerminalObj₀.hom_ext _ _)
    rw [← Category.id_comp (uncurry _), ← h1, Category.assoc]
    rfl
  have e : SSet.yonedaEquiv.symm A ≫ (algSections pO q).ι ≫ algSections.toFun q =
      SSet.yonedaEquiv.symm ((algSections.toFun q).app _ A.1) := by
    rw [← Category.assoc, ← BimoduleSanity.yonedaEquiv_symm_app,
      ← BimoduleSanity.yonedaEquiv_symm_app]; rfl
  rw [BimoduleSanity.yonedaEquiv_symm_app, BimoduleSanity.yonedaEquiv_symm_app,
    BimoduleSanity.yonedaEquiv_symm_app, ← yonedaEquiv_symm_zero,
    Category.assoc, Category.assoc, e, uncurry_natural_left, hu, whiskerLeft_fst_assoc]

/-- The pairs of the marked values and the constant algebra. -/
def pairs [OrderBot M] (h : c ≤ m) : ((modObjects pO (pullback.snd (proj M) pO) : SSet.{0}) ⊗
    (algSections pO (pullback.snd (proj M) pO) : SSet.{0})).Subcomplex where
  obj n := {s | (∀ k a y z, s.1.1.1.2 k a y = some z → z = (values pO h).app (op k) y) ∧
    ∃ t : (Δ[0] : SSet.{0}).obj n, s.2 = (const (algebra pO c) : Δ[0] ⟶ _).app n t}
  map g _ := fun ⟨hv, t, ht⟩ => ⟨fun k a y => hv k (a ≫ g.unop) y, Δ[0].map g t,
    (congrArg ((algSections pO (pullback.snd (proj M) pO) : SSet.{0}).map g) ht).trans
      (NatTrans.naturality_apply (const (algebra pO c) : Δ[0] ⟶ _) g t).symm⟩

theorem pairs_le [OrderBot M] (h : c ≤ m) :
    pairs pO h ≤ modObjectsOperad pO (pullback.snd (proj M) pO) :=
  le_sSup fun n s ⟨hv, t, ht⟩ k a y z hy hz => by
    change z = (uncurry (SSet.yonedaEquiv.symm ((algSections.toFun _).app _
      ((algSections pO _).ι.app _ s.2)))).app _ _
    rw [ht, uncurry_const, hv k a y z hz]
    refine (congrArg (fun φ => φ.app (op k) ⟨y, hy⟩) (values_null pO h)).trans ?_
    rw [algebra, BimoduleSanity.toHom_vertexOfHom']
    rfl

/-- The pair of the marked values over `x` and the constant algebra. -/
def pairAt [OrderBot M] (h : c ≤ m) (x : O _⦋0⦌) :
    (modObjectsOperad pO (pullback.snd (proj M) pO) : SSet.{0}) _⦋0⦌ :=
  ⟨(⟨sectionAt _ (values pO h) (values_snd pO h) x, sectionAt_mem pO h x⟩, algebra pO c),
    pairs_le pO h _ ⟨fun _ _ _ _ => eq_of_sectionAt _ _ (values_snd pO h) x,
      stdSimplex.objEquiv.symm (𝟙 _), (BimoduleSanity.const_app_zero' _ _).symm⟩⟩

/-- The marked values over `x` as a module over the constant algebra. -/
def moduleAt [OrderBot M] (h : c ≤ m) (x : O _⦋0⦌) :
    (modObjectsOver pO (pullback.snd (proj M) pO) (algebra pO c)) _⦋0⦌ :=
  SSet.yonedaEquiv (pullback.lift (SSet.yonedaEquiv.symm (pairAt pO h x)) (𝟙 _)
    (SSet.yonedaEquiv.injective (by
      rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply, Category.id_comp]
      exact (BimoduleSanity.const_app_zero' (X := Δ[0]) (algebra pO c)
        (stdSimplex.objEquiv.symm (𝟙 _))).symm)))

theorem moduleAt_fst [OrderBot M] (h : c ≤ m) (x : O _⦋0⦌) :
    (pullback.fst ((modObjectsOperad pO _).ι ≫ snd _ _) (const (algebra pO c))).app _
      (moduleAt pO h x) = pairAt pO h x := by
  rw [moduleAt, ← SSet.yonedaEquiv_comp, pullback.lift_fst, Equiv.apply_symm_apply]

/-- The values of the module at the semi-inert arrows from `x`. -/
theorem pairAt_value [OrderBot M] (h : c ≤ m) (x : O _⦋0⦌)
    (y : (semiInertArrowCategory pO : SSet.{0}) _⦋0⦌)
    (hy : (semiInertArrowCategory.eval pO 0).app _ y = x) :
    (pairAt pO h x).1.1.1.1.2 ⦋0⦌ (𝟙 _) y = some ((values pO h).app _ y) := by
  dsimp only [pairAt, sectionAt]
  exact if_pos ((Functor.map_id_apply O _ x).trans hy.symm)

end Arrows

section Colimits

variable (M) in
/-- The families over a fixed index set, ordered by their members. -/
def Members (X : FinPointed) : Type := Fin X → M

instance (X : FinPointed) : PartialOrder (Members M X) :=
  inferInstanceAs (PartialOrder (Fin X → M))

/-- A family of members as a family. -/
def familiesAt (X : FinPointed) : Members M X ⥤ Family M where
  obj a := ⟨X, a⟩
  map u := ⟨𝟙 X, fun i j h => by rw [Option.some_injective _ h]; exact leOfHom u j⟩
  map_id _ := rfl
  map_comp _ _ := Subtype.ext (Category.comp_id _).symm

/-- The inclusion of the families over a fixed index set. -/
def ofFamilies (X : FinPointed) : nerve (Members M X) ⟶ total M where
  app _ := ↾fun s => ULift.up (s ⋙ familiesAt X)

variable (M) in
/-- The families over a vertex of `N(Fin∗)`. -/
def toFiber (X : FinPointed) :
    nerve (Members M X) ⟶ fiber (proj M) (ULift.up (ComposableArrows.mk₀ X)) :=
  pullback.lift (ofFamilies X) (stdSimplex.isTerminalObj₀.from _) (by ext n s; rfl)

instance isIso_toFiber (X : FinPointed) : IsIso (toFiber M X) := by
  rw [NatTrans.isIso_iff_isIso_app]
  intro n
  induction n using Opposite.rec with | op n => ?_
  rw [isIso_iff_bijective]
  constructor
  · intro s s' h
    have h' := congrArg (fun z => (pullback.fst (proj M) (const (X := Δ[0]) _)).app _ z) h
    rw [← NatTrans.comp_app_apply, ← NatTrans.comp_app_apply, toFiber, pullback.lift_fst] at h'
    refine CategoryTheory.Functor.ext (fun i => ?_) fun _ _ _ => Subsingleton.elim _ _
    exact eq_of_heq (Family.mk.inj (congrArg (fun z => z.down.obj i) h')).2
  · intro w
    let W := ((pullback.fst (proj M) (const (X := Δ[0]) _)).app _ w).down
    have hW : W ⋙ forget M = (Functor.const _).obj X :=
      congrArg (fun f => (f.app _ w).down) (pullback.condition (f := proj M))
    have h (i) : ∃ a : Members M X, W.obj i = ⟨X, a⟩ := by
      have hi : (W.obj i).card = X := congrArg (fun f => f.obj i) hW
      generalize W.obj i = F at hi ⊢
      obtain ⟨Y, a⟩ := F
      obtain rfl : Y = X := hi
      exact ⟨a, rfl⟩
    choose a ha using h
    have hle {i j} (u : i ⟶ j) : a i ≤ a j := fun z => by
      let f : (⟨X, a i⟩ : Family M) ⟶ ⟨X, a j⟩ := eqToHom (ha i).symm ≫ W.map u ≫ eqToHom (ha j)
      refine f.2 z z ?_
      have : (W.map u).1 = _ := CategoryTheory.Functor.congr_hom hW u
      have h2 : f.1 = 𝟙 X := by
        change (eqToHom (ha i).symm).1 ≫ (W.map u).1 ≫ (eqToHom (ha j)).1 = _
        rw [eqToHom_val, eqToHom_val, this]
        simp
      rw [h2]
      rfl
    let s : (nerve (Members M X)).obj (op n) :=
      { obj := a
        map := fun u => homOfLE (hle u)
        map_id := fun _ => Subsingleton.elim _ _
        map_comp := fun _ _ => Subsingleton.elim _ _ }
    have hs : (pullback.fst (proj M) (const _)).app _ ((toFiber M X).app _ s) =
        (ofFamilies X).app _ s :=
      congrArg (fun f : _ ⟶ total M => f.app (op n) s) (pullback.lift_fst _ _ _)
    exact ⟨s, BimoduleSanity.pullback_obj_ext
      (hs.trans (ULift.ext _ _ (simplex_ext hW.symm fun i => (ha i).symm)))
      (stdSimplex.objEquiv.injective (Subsingleton.elim _ _))⟩

section Constant

variable {P Q : Type} [PartialOrder P] [PartialOrder Q]

theorem le_of_edge {K : SSet.{0}} (p : K ⟶ nerve P) (e : K _⦋1⦌) :
    nerveEquiv (p.app _ (K.δ 1 e)) ≤ nerveEquiv (p.app _ (K.δ 0 e)) := by
  rw [δ_naturality_apply, δ_naturality_apply]
  exact leOfHom ((p.app _ e).map' 0 1)

/-- A diagram of the shape `Δᵒᵖ` in an ordered set is constant. -/
theorem nerveEquiv_eq (p : deltaOpNerve.{0} ⟶ nerve P) (k k' : deltaOpNerve.{0} _⦋0⦌) :
    nerveEquiv (p.app _ k) = nerveEquiv (p.app _ k') := by
  have h (k k' : deltaOpNerve.{0} _⦋0⦌) : nerveEquiv (p.app _ k) ≤ nerveEquiv (p.app _ k') := by
    obtain ⟨k⟩ := k
    obtain ⟨k'⟩ := k'
    obtain ⟨a, rfl⟩ := ComposableArrows.mk₀_surjective k
    obtain ⟨b, rfl⟩ := ComposableArrows.mk₀_surjective k'
    have := le_of_edge p (ULift.up (ComposableArrows.mk₁
      (SimplexCategory.const b.unop a.unop 0).op))
    have h₁ : deltaOpNerve.{0}.δ 1 (ULift.up (ComposableArrows.mk₁
        (SimplexCategory.const b.unop a.unop 0).op)) = ULift.up (ComposableArrows.mk₀ a) :=
      ULift.ext _ _ (ComposableArrows.ext₀ rfl)
    have h₀ : deltaOpNerve.{0}.δ 0 (ULift.up (ComposableArrows.mk₁
        (SimplexCategory.const b.unop a.unop 0).op)) = ULift.up (ComposableArrows.mk₀ b) :=
      ULift.ext _ _ (ComposableArrows.ext₀ rfl)
    rwa [h₁, h₀] at this
  exact le_antisymm (h k k') (h k' k)

theorem isLUB_range (p : deltaOpNerve.{0} ⟶ nerve P) (k : deltaOpNerve.{0} _⦋0⦌) :
    IsLUB (Set.range fun k : deltaOpNerve.{0} _⦋0⦌ => nerveEquiv (p.app _ k))
      (nerveEquiv (p.app _ k)) :=
  ⟨by rintro _ ⟨k', rfl⟩; exact (nerveEquiv_eq p k' k).le, fun _ h => h ⟨k, rfl⟩⟩

/-- Diagrams of the shape `Δᵒᵖ` in an ordered set have colimits. -/
theorem exists_isColimitCocone (p : deltaOpNerve.{0} ⟶ nerve P) :
    ∃ c : (coconeSpace p) _⦋0⦌, IsColimitCocone c := by
  let k : deltaOpNerve.{0} _⦋0⦌ := ULift.up (ComposableArrows.mk₀ (op ⦋0⦌))
  obtain ⟨c, hc⟩ := (exists_coconeApex_eq_nerve_iff p _).2 (isLUB_range p k).1
  exact ⟨c, (isColimitCocone_nerve_iff_isLUB p c).2 (hc ▸ isLUB_range p k)⟩

/-- They are preserved by every map. -/
theorem mapsToColimit (F : nerve P ⟶ nerve Q) (p : deltaOpNerve.{0} ⟶ nerve P)
    (c : (coconeSpace p) _⦋0⦌) (hc : IsColimitCocone c) : MapsToColimit F c := by
  let k : deltaOpNerve.{0} _⦋0⦌ := ULift.up (ComposableArrows.mk₀ (op ⦋0⦌))
  have h : coconeApex c = p.app _ k := nerveEquiv.injective
    (((isColimitCocone_nerve_iff_isLUB p c).1 hc).unique (isLUB_range p k))
  rw [mapsToColimit_nerve_iff_isLUB, h]
  exact isLUB_range (p ≫ F) k

variable {X Y : SSet.{0}}

theorem exists_isColimitCocone_of_iso (e : nerve P ≅ X) (d : deltaOpNerve.{0} ⟶ X) :
    ∃ c : (coconeSpace d) _⦋0⦌, IsColimitCocone c := by
  obtain ⟨c, hc⟩ := exists_isColimitCocone (d ≫ e.inv)
  obtain ⟨c', -, -, hc'⟩ := mapsToColimit_of_isIso e.hom hc
  have hd : (d ≫ e.inv) ≫ e.hom = d := by rw [Category.assoc, e.inv_hom_id, Category.comp_id]
  exact hd ▸ ⟨c', hc'⟩

theorem mapsToColimit_of_iso (e : nerve P ≅ X) (e' : nerve Q ≅ Y) (G : X ⟶ Y)
    (d : deltaOpNerve.{0} ⟶ X) (c : (coconeSpace d) _⦋0⦌) (hc : IsColimitCocone c) :
    MapsToColimit G c := by
  have hG : e.inv ≫ (e.hom ≫ G ≫ e'.inv) ≫ e'.hom = G := by simp
  rw [← hG]
  exact (mapsToColimit_of_isIso e.inv hc).comp fun c hc =>
    (mapsToColimit _ _ c hc).comp fun c' hc' => mapsToColimit_of_isIso _ hc'

end Constant

variable (M) in
/-- The geometric realizations in a semilattice exist, and its tensor product preserves them. -/
theorem isCompatibleWithColimitsOfShape_proj :
    SSet.IsCompatibleWithColimitsOfShape (𝟙 finPointedNerve.{0}) (proj M) deltaOpNerve.{0} := by
  have hx (x : finPointedNerve.{0} _⦋0⦌) : ∃ X, x = ULift.up (ComposableArrows.mk₀ X) := by
    obtain ⟨x⟩ := x
    obtain ⟨X, rfl⟩ := ComposableArrows.mk₀_surjective x
    exact ⟨X, rfl⟩
  refine ⟨fun x _ d => ?_, fun f n i c x y G _ d cc hcc => ?_⟩
  · obtain ⟨X, rfl⟩ := hx x
    exact exists_isColimitCocone_of_iso (asIso (toFiber M X)) d
  · obtain ⟨X, rfl⟩ := hx x
    obtain ⟨Y, rfl⟩ := hx y
    exact mapsToColimit_of_iso (asIso (toFiber M X)) (asIso (toFiber M Y)) G d cc hcc

end Colimits

end Supplements.JoinModules
