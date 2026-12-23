import Canon.AlgebraicTopology.Spectrum.PowerOperation.Cyclic
import Mathlib.AlgebraicTopology.Quasicategory.Nerve
import Mathlib.CategoryTheory.Category.Cat.CartesianClosed
import Mathlib.CategoryTheory.Monoidal.Closed.Functor
import Mathlib.Algebra.Homology.HomotopyCategory.Pretriangulated
import Mathlib.Algebra.Homology.HomologicalComplexLimits
import Mathlib.Algebra.Category.ModuleCat.Abelian
import Mathlib.Algebra.Category.ModuleCat.Colimits
import Mathlib.CategoryTheory.Linear.FunctorCategory
import Mathlib.Algebra.MvPolynomial.Basic

universe u

open CategoryTheory MonoidalCategory
open CartesianMonoidalCategory MonoidalClosed Limits
open Simplicial Opposite SimplicialCategory SSet

noncomputable section

namespace HT.Witnesses
namespace AlgebraicTopology.Spectrum.PowerOperation.Cyclic

/-- The vertex number `j` of a `d`-dimensional simplex `s`. -/
def vtx {S : SSet.{u}} {d : ℕ} (s : S _⦋d⦌) (j : Fin (d + 1)) : S _⦋0⦌ :=
  S.map (SimplexCategory.const ⦋0⦌ ⦋d⦌ j).op s

theorem vtx_app {S T : SSet.{u}} (p : S ⟶ T) {d : ℕ} (s : S _⦋d⦌) (j : Fin (d + 1)) :
    p.app _ (vtx s j) = vtx (p.app _ s) j := by
  unfold vtx
  exact NatTrans.naturality_apply p _ s

theorem vtx_map {S : SSet.{u}} {c d : ℕ} (r : ⦋c⦌ ⟶ ⦋d⦌) (s : S _⦋d⦌) (j : Fin (c + 1)) :
    vtx (S.map r.op s) j = vtx s (r.toOrderHom j) := by
  unfold vtx
  simp only [← Functor.map_comp_apply, ← op_comp, SimplexCategory.const_comp]

theorem vtx_zero {S : SSet.{u}} (s : S _⦋0⦌) (j : Fin 1) : vtx s j = s := by
  obtain rfl : j = 0 := Subsingleton.elim j 0
  rw [vtx, SimplexCategory.const_eq_id, op_id, Functor.map_id_apply]

/-- The degenerate edge at the vertex `v`. -/
def degEdge {S : SSet.{u}} (v : S _⦋0⦌) : S _⦋1⦌ :=
  S.map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op v

theorem vtx_degEdge {S : SSet.{u}} (v : S _⦋0⦌) (j : Fin 2) : vtx (degEdge v) j = v := by
  rw [degEdge, vtx_map]
  exact vtx_zero v _

theorem yonedaEquiv_symm_app_vtx {S : SSet.{u}} {d : ℕ} (s : S _⦋d⦌) (j : Fin (d + 1)) :
    (yonedaEquiv.symm s).app _ (stdSimplex.obj₀Equiv.symm j) = vtx s j := rfl

/-- We call `X` *separated* when two maps into `X` agreeing on all vertices are equal. -/
def Sep (X : SSet.{u}) : Prop :=
  ∀ ⦃S : SSet.{u}⦄ (p q : S ⟶ X), (∀ v : S _⦋0⦌, p.app _ v = q.app _ v) → p = q

theorem Sep.ext {X : SSet.{u}} (hX : Sep X) {d : ℕ} {s t : X _⦋d⦌}
    (same : ∀ j, vtx s j = vtx t j) : s = t := by
  refine yonedaEquiv.symm.injective (hX _ _ fun v => ?_)
  obtain ⟨j, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective v
  exact same j

/-- Thinness of `X` with respect to a transitive relation `R` on its vertices: `X` is separated,
the endpoints of each edge are `R`-related, and a function on vertices that sends edges to
`R`-related pairs comes from a (necessarily unique) map into `X`. -/
structure Thin (X : SSet.{u}) where
  /-- The transitive relation between vertices. -/
  R : X _⦋0⦌ → X _⦋0⦌ → Prop
  sep : Sep X
  rel (c : X _⦋1⦌) : R (vtx c 0) (vtx c 1)
  trans {v w z : X _⦋0⦌} : R v w → R w z → R v z
  /-- Extension of a compatible vertex function to a map. -/
  lift {S : SSet.{u}} (m : S _⦋0⦌ → X _⦋0⦌)
    (hm : ∀ c : S _⦋1⦌, R (m (vtx c 0)) (m (vtx c 1))) : S ⟶ X
  lift_app {S : SSet.{u}} (m : S _⦋0⦌ → X _⦋0⦌)
    (hm : ∀ c : S _⦋1⦌, R (m (vtx c 0)) (m (vtx c 1))) (v : S _⦋0⦌) :
    (lift m hm).app _ v = m v

theorem Thin.refl {X : SSet.{u}} (H : Thin X) (v : X _⦋0⦌) : H.R v v := by
  have loop := H.rel (degEdge v)
  rw [vtx_degEdge, vtx_degEdge] at loop
  exact loop

theorem Thin.rel_app {S X : SSet.{u}} (H : Thin X) (p : S ⟶ X) (c : S _⦋1⦌) :
    H.R (p.app _ (vtx c 0)) (p.app _ (vtx c 1)) := by
  rw [vtx_app, vtx_app]
  exact H.rel (p.app _ c)

theorem nerve_vtx {L : Type u} [Preorder L] {d : ℕ} (s : (nerve L) _⦋d⦌) (j : Fin (d + 1)) :
    nerveEquiv (vtx s j) = s.obj j := rfl

theorem nerve_ext {L : Type u} [Preorder L] {d : ℕ} {s t : (nerve L) _⦋d⦌}
    (same : ∀ j, s.obj j = t.obj j) : s = t := by
  refine _root_.CategoryTheory.Functor.ext same ?_
  intro _ _ _
  exact Subsingleton.elim _ _

/-- The action on `d`-simplices of a vertex function that is monotone along edges. -/
def nerveLiftApp {L : Type u} [Preorder L] {S : SSet.{u}} (m : S _⦋0⦌ → L)
    (hm : ∀ c : S _⦋1⦌, m (vtx c 0) ≤ m (vtx c 1)) (d : ℕ) (s : S _⦋d⦌) : (nerve L) _⦋d⦌ :=
  Monotone.functor (f := fun i : Fin (d + 1) => m (vtx s i)) (fun i j hij => by
    have step := hm (S.map (SimplexCategory.mkOfLe i j hij).op s)
    rw [vtx_map, vtx_map] at step
    exact step)

/-- Nerves of preorders are thin, the relation being the order. -/
def thinNerve (L : Type u) [Preorder L] : Thin (nerve L) where
  R v w := nerveEquiv v ≤ nerveEquiv w
  sep S p q agree := by
    refine NatTrans.ext ?_
    funext d
    refine ConcreteCategory.hom_ext _ _ fun s => ?_
    exact nerve_ext fun j => by
      rw [← nerve_vtx, ← nerve_vtx, ← vtx_app, ← vtx_app, agree]
  rel c := leOfHom (c.map (homOfLE (Fin.zero_le 1)))
  trans := le_trans
  lift {S} m hm :=
    { app d := ↾fun s => nerveLiftApp (fun v => nerveEquiv (m v)) hm d.unop.len s
      naturality := by
        rintro ⟨⟨c⟩⟩ ⟨⟨d⟩⟩ r
        refine ConcreteCategory.hom_ext _ _ fun s => ?_
        exact nerve_ext fun j => by
          change nerveEquiv (m (vtx (S.map r.unop.op s) j)) = nerveEquiv (m (vtx s _))
          rw [vtx_map]
          rfl }
  lift_app m hm w := by
    refine nerveEquiv.injective ?_
    change nerveEquiv (m (vtx w 0)) = _
    rw [vtx_zero]

/-- The unique vertex of the standard `0`-simplex. -/
abbrev pt : (Δ[0] : SSet.{u}) _⦋0⦌ :=
  stdSimplex.obj₀Equiv.symm 0

theorem eq_pt (v : (Δ[0] : SSet.{u}) _⦋0⦌) : v = pt := by
  refine stdSimplex.obj₀Equiv.injective ?_
  exact (Fin.fin_one_eq_zero _).trans (Fin.fin_one_eq_zero _).symm

theorem comp_app_apply {S T W : SSet.{u}} (p : S ⟶ T) (q : T ⟶ W) {d : SimplexCategoryᵒᵖ}
    (s : S.obj d) : (p ≫ q).app _ s = q.app _ (p.app _ s) := rfl

theorem const_app_zero {S T : SSet.{u}} (w : T _⦋0⦌) (v : S _⦋0⦌) :
    (const w : S ⟶ T).app _ v = w :=
  vtx_zero w 0

theorem yonedaEquiv_symm_app_zero {S : SSet.{u}} (w : S _⦋0⦌)
    (v : (Δ[0] : SSet.{u}) _⦋0⦌) : (yonedaEquiv.symm w).app _ v = w := by
  obtain rfl := eq_pt v
  exact (yonedaEquiv_symm_app_vtx w 0).trans (vtx_zero w 0)

theorem yonedaEquiv_symm_comp' {S T : SSet.{u}} {d : ℕ} (s : S _⦋d⦌) (p : S ⟶ T) :
    yonedaEquiv.symm s ≫ p = yonedaEquiv.symm (p.app _ s) := by
  refine yonedaEquiv.injective ?_
  rw [yonedaEquiv_comp, Equiv.apply_symm_apply, Equiv.apply_symm_apply]

/-- The standard `0`-simplex is thin, for the relation that always holds. -/
def thinPoint :
    Thin (Δ[0] : SSet.{u}) where
  R _ _ := True
  sep _ p q _ := stdSimplex.isTerminalObj₀.hom_ext p q
  rel _ := trivial
  trans _ _ := trivial
  lift {S} _ _ := stdSimplex.isTerminalObj₀.from S
  lift_app _ _ _ := Eq.trans (eq_pt _) (Eq.symm (eq_pt _))

theorem pullback_cond_app {S T B : SSet.{u}} (p : S ⟶ B) (q : T ⟶ B) {d : SimplexCategoryᵒᵖ}
    (s : (pullback p q).obj d) :
    p.app _ ((pullback.fst p q).app _ s) = q.app _ ((pullback.snd p q).app _ s) := by
  have square := NatTrans.congr_app (pullback.condition (f := p) (g := q)) d
  exact ConcreteCategory.congr_hom square s

theorem pullback_ext' {S T B : SSet.{u}} {p : S ⟶ B} {q : T ⟶ B} {d : ℕ}
    {s t : (pullback p q) _⦋d⦌}
    (left : (pullback.fst p q).app _ s = (pullback.fst p q).app _ t)
    (right : (pullback.snd p q).app _ s = (pullback.snd p q).app _ t) : s = t := by
  refine yonedaEquiv.symm.injective (pullback.hom_ext ?_ ?_)
  · rw [yonedaEquiv_symm_comp', yonedaEquiv_symm_comp', left]
  · rw [yonedaEquiv_symm_comp', yonedaEquiv_symm_comp', right]

/-- Two vertices with the same image in the base determine a vertex of the pullback. -/
def pullbackVertex {S T B : SSet.{u}} {p : S ⟶ B} {q : T ⟶ B} (v : S _⦋0⦌) (w : T _⦋0⦌)
    (hvw : p.app _ v = q.app _ w) : (pullback p q) _⦋0⦌ :=
  yonedaEquiv (pullback.lift (yonedaEquiv.symm v) (yonedaEquiv.symm w)
    (by rw [yonedaEquiv_symm_comp', yonedaEquiv_symm_comp', hvw]))

theorem pullbackVertex_fst {S T B : SSet.{u}} {p : S ⟶ B} {q : T ⟶ B} (v : S _⦋0⦌)
    (w : T _⦋0⦌) (hvw : p.app _ v = q.app _ w) :
    (pullback.fst p q).app _ (pullbackVertex v w hvw) = v := by
  unfold pullbackVertex
  rw [← yonedaEquiv_comp, pullback.lift_fst, Equiv.apply_symm_apply]

theorem pullbackVertex_snd {S T B : SSet.{u}} {p : S ⟶ B} {q : T ⟶ B} (v : S _⦋0⦌)
    (w : T _⦋0⦌) (hvw : p.app _ v = q.app _ w) :
    (pullback.snd p q).app _ (pullbackVertex v w hvw) = w := by
  unfold pullbackVertex
  rw [← yonedaEquiv_comp, pullback.lift_snd, Equiv.apply_symm_apply]

/-- If `S` and `T` are thin and `B` is separated, then the pullback of `S` and `T` over `B` is
thin, with the componentwise relation. -/
def thinPullback {S T B : SSet.{u}} (p : S ⟶ B) (q : T ⟶ B) (tS : Thin S) (tT : Thin T)
    (hB : Sep B) : Thin (pullback p q) where
  R v w := tS.R ((pullback.fst p q).app _ v) ((pullback.fst p q).app _ w) ∧
    tT.R ((pullback.snd p q).app _ v) ((pullback.snd p q).app _ w)
  sep W a b agree := by
    refine pullback.hom_ext (tS.sep _ _ fun v => ?_) (tT.sep _ _ fun v => ?_) <;>
      simp only [comp_app_apply, agree]
  rel c := ⟨tS.rel_app (pullback.fst p q) c, tT.rel_app (pullback.snd p q) c⟩
  trans r r' := ⟨tS.trans r.1 r'.1, tT.trans r.2 r'.2⟩
  lift m hm := pullback.lift
    (tS.lift (fun v => (pullback.fst p q).app _ (m v)) fun c => (hm c).1)
    (tT.lift (fun v => (pullback.snd p q).app _ (m v)) fun c => (hm c).2)
    (hB _ _ fun v => by simp only [comp_app_apply, tS.lift_app, tT.lift_app, pullback_cond_app])
  lift_app m hm v := pullback_ext'
    (by rw [← comp_app_apply, pullback.lift_fst, tS.lift_app])
    (by rw [← comp_app_apply, pullback.lift_snd, tT.lift_app])

theorem sep_tensor {S T : SSet.{u}} (hS : Sep S) (hT : Sep T) : Sep (S ⊗ T) := by
  intro W p q agree
  refine CartesianMonoidalCategory.hom_ext _ _ (hS _ _ fun v => ?_) (hT _ _ fun v => ?_) <;>
    simp only [comp_app_apply, agree]

/-- The simplex of `S ⊗ T` with components `s` and `t`. -/
abbrev pair {S T : SSet.{u}} {d : ℕ} (s : S _⦋d⦌) (t : T _⦋d⦌) : (S ⊗ T) _⦋d⦌ :=
  (s, t)

theorem vtx_pair {S T : SSet.{u}} {d : ℕ} (s : S _⦋d⦌) (t : T _⦋d⦌) (j : Fin (d + 1)) :
    vtx (pair s t) j = pair (vtx s j) (vtx t j) := rfl

theorem whiskerLeft_app_pair {S T W : SSet.{u}} (p : T ⟶ W) {d : ℕ} (s : S _⦋d⦌)
    (t : T _⦋d⦌) : (S ◁ p).app _ (pair s t) = pair s (p.app _ t) := rfl

/-- Data exhibiting `M` as an exponential `X^S`: maps into `M` from `T` correspond naturally to
maps `S ⊗ T ⟶ X`. -/
structure ExpData (M S X : SSet.{u}) where
  /-- The bijection between maps and their transposes. -/
  Φ {T : SSet.{u}} : (T ⟶ M) ≃ (S ⊗ T ⟶ X)
  nat {T W : SSet.{u}} (p : T ⟶ W) (q : W ⟶ M) : Φ (p ≫ q) = S ◁ p ≫ Φ q

namespace ExpData

variable {M S X : SSet.{u}} (D : ExpData M S X)

/-- The value at a vertex `s` of `S` of a vertex `m` of the exponential. -/
def ev (s : S _⦋0⦌) (m : M _⦋0⦌) : X _⦋0⦌ :=
  (D.Φ (yonedaEquiv.symm m)).app _ (pair s pt)

theorem Φ_app {T : SSet.{u}} (p : T ⟶ M) (s : S _⦋0⦌) (t : T _⦋0⦌) :
    (D.Φ p).app _ (pair s t) = D.ev s (p.app _ t) := by
  symm
  rw [ev, ← yonedaEquiv_symm_comp', D.nat, comp_app_apply, whiskerLeft_app_pair,
    yonedaEquiv_symm_app_zero]

theorem ext₀ (hX : Sep X) {m m' : M _⦋0⦌} (same : ∀ s, D.ev s m = D.ev s m') : m = m' := by
  have transposes : D.Φ (yonedaEquiv.symm m) = D.Φ (yonedaEquiv.symm m') := by
    refine hX _ _ fun v => ?_
    rw [show v = pair v.1 v.2 from rfl, D.Φ_app, D.Φ_app, yonedaEquiv_symm_app_zero,
      yonedaEquiv_symm_app_zero, same]
  exact yonedaEquiv.symm.injective (D.Φ.injective transposes)

theorem rel_ev (H : Thin X) (m : M _⦋0⦌) (c : S _⦋1⦌) :
    H.R (D.ev (vtx c 0) m) (D.ev (vtx c 1) m) := by
  have step := H.rel_app (D.Φ (yonedaEquiv.symm m)) (pair c (degEdge pt))
  rw [vtx_pair, vtx_pair, vtx_degEdge, vtx_degEdge] at step
  exact step

/-- An exponential of a thin simplicial set is again thin; vertices are compared pointwise. -/
def thin (H : Thin X) : Thin M where
  R m m' := ∀ s, H.R (D.ev s m) (D.ev s m')
  sep T p q agree := by
    refine D.Φ.injective (H.sep _ _ fun v => ?_)
    rw [show v = pair v.1 v.2 from rfl, D.Φ_app, D.Φ_app, agree]
  rel c s := by
    have step := H.rel_app (D.Φ (𝟙 M)) (pair (degEdge s) c)
    rw [vtx_pair, vtx_pair, vtx_degEdge, vtx_degEdge, D.Φ_app, D.Φ_app] at step
    exact step
  trans r r' s := H.trans (r s) (r' s)
  lift {T} f hf := D.Φ.symm (H.lift (fun v : (S ⊗ T) _⦋0⦌ => D.ev v.1 (f v.2)) fun c =>
    H.trans (hf c.2 (vtx c.1 0)) (D.rel_ev H (f (vtx c.2 1)) c.1))
  lift_app f hf t := D.ext₀ H.sep fun s => by
    rw [← D.Φ_app, Equiv.apply_symm_apply, H.lift_app]

/-- A map `S ⟶ X`, regarded as a vertex of the exponential. -/
def vert (p : S ⟶ X) : M _⦋0⦌ :=
  yonedaEquiv (D.Φ.symm (fst S Δ[0] ≫ p))

theorem ev_vert (p : S ⟶ X) (s : S _⦋0⦌) : D.ev s (D.vert p) = p.app _ s := by
  rw [ev, vert, Equiv.symm_apply_apply, Equiv.apply_symm_apply]
  rfl

end ExpData

/-- The internal hom `ihom S X` as an exponential, via currying. -/
def expIhom (S X : SSet.{u}) : ExpData ((ihom S).obj X) S X where
  Φ := Equiv.mk uncurry curry curry_uncurry uncurry_curry
  nat p q := uncurry_natural_left p q

/-- The simplicial hom `sHom S X` as an exponential. -/
def expSHom (S X : SSet.{u}) : ExpData (sHom S X) S X where
  Φ {T} := (Functor.functorHomEquiv S X T).trans (Functor.homObjEquiv S X T)
  nat _ _ := rfl

theorem expIhom_ev {S X : SSet.{u}} (s : S _⦋0⦌) (m : ((ihom S).obj X) _⦋0⦌) :
    (expIhom S X).ev s m = ((ihom.ev S).app X).app _ (pair s m) := by
  rw [ExpData.ev]
  change (uncurry (yonedaEquiv.symm m)).app _ (pair s pt) = _
  rw [uncurry_eq, comp_app_apply, whiskerLeft_app_pair,
    yonedaEquiv_symm_app_zero]

theorem lift_const_ev_app {S X : SSet.{u}} (s : S _⦋0⦌) (m : ((ihom S).obj X) _⦋0⦌) :
    (lift (const s) (𝟙 _) ≫ (ihom.ev S).app X).app _ m = (expIhom S X).ev s m := by
  rw [expIhom_ev]
  change ((ihom.ev S).app X).app _ (pair ((const s).app _ m) m) = _
  rw [const_app_zero]

/-- For related vertices `v` and `w` of a thin simplicial set, the edge from `v` to `w`. -/
def edgeMap {X : SSet.{u}} (H : Thin X) {v w : X _⦋0⦌} (r : H.R v w) : Δ[1] ⟶ X :=
  H.lift (fun z => if stdSimplex.obj₀Equiv z = 0 then v else w) fun c => by
    have mono : stdSimplex.obj₀Equiv (vtx c 0) ≤ stdSimplex.obj₀Equiv (vtx c 1) :=
      stdSimplex.monotone_apply c (Fin.zero_le 1)
    generalize stdSimplex.obj₀Equiv (vtx c 0) = i at *
    generalize stdSimplex.obj₀Equiv (vtx c 1) = j at *
    fin_cases i <;> fin_cases j <;> simp_all [H.refl]

theorem edgeMap_zero {X : SSet.{u}} (H : Thin X) {v w : X _⦋0⦌} (r : H.R v w) :
    (edgeMap H r).app _ (stdSimplex.obj₀Equiv.symm 0) = v := by
  unfold edgeMap
  rw [H.lift_app]
  simp only [Equiv.apply_symm_apply, if_pos]

theorem edgeMap_one {X : SSet.{u}} (H : Thin X) {v w : X _⦋0⦌} (r : H.R v w) :
    (edgeMap H r).app _ (stdSimplex.obj₀Equiv.symm 1) = w := by
  unfold edgeMap
  rw [H.lift_app]
  simp only [Equiv.apply_symm_apply]
  rfl

theorem vtx_yonedaEquiv {S : SSet.{u}} {d : ℕ} (p : Δ[d] ⟶ S) (j : Fin (d + 1)) :
    vtx (yonedaEquiv p) j = p.app _ (stdSimplex.obj₀Equiv.symm j) := by
  rw [← yonedaEquiv_symm_app_vtx, Equiv.symm_apply_apply]

/-- The source of an edge, that is its face `δ 1`, is its vertex number `0`. -/
theorem δ_one_eq_vtx {S : SSet.{u}} (c : S _⦋1⦌) :
    S.δ 1 c = vtx c 0 := by
  have face := congrArg (fun r : ⦋0⦌ ⟶ ⦋1⦌ => S.map r.op c) SimplexCategory.δ_one_eq_const
  exact face

/-- The target of an edge, that is its face `δ 0`, is its vertex number `1`. -/
theorem δ_zero_eq_vtx {S : SSet.{u}} (c : S _⦋1⦌) :
    S.δ 0 c = vtx c 1 := by
  have face := congrArg (fun r : ⦋0⦌ ⟶ ⦋1⦌ => S.map r.op c) SimplexCategory.δ_zero_eq_const
  exact face

/-- A full subcomplex of a thin simplicial set, on any set of vertices, is thin. -/
def thinFull {X : SSet.{u}} (H : Thin X) (P : X _⦋0⦌ → Prop) :
    Thin (fullSubcomplex X P : SSet.{u}) where
  R v w := H.R v.1 w.1
  sep W p q agree := (cancel_mono (fullSubcomplex X P).ι).mp
    (H.sep _ _ fun v => congrArg Subtype.val (agree v))
  rel c := H.rel_app (fullSubcomplex X P).ι c
  trans := H.trans
  lift m hm := Subcomplex.lift (H.lift (fun v => (m v).1) hm) (by
    rintro e _ ⟨s, rfl⟩ r
    rw [← NatTrans.naturality_apply, H.lift_app]
    simpa only [id_apply, op_id, CategoryTheory.Functor.map_id]
      using (m _).2 (𝟙 _))
  lift_app m hm v := Subtype.ext (H.lift_app _ _ v)

theorem nonempty_of_trivialFibrations {S : SSet.{u}}
    (triv : trivialFibrations (toUnit S)) : Nonempty (S _⦋0⦌) := by
  have lifting := triv (⊥ : (Δ[0] : SSet.{u}).Subcomplex).ι
    (MorphismProperty.monomorphisms.infer_property _)
  have sq : CommSq (Subcomplex.isInitialBot.to S) (⊥ : (Δ[0] : SSet.{u}).Subcomplex).ι
      (toUnit S) (toUnit Δ[0]) :=
    ⟨CartesianMonoidalCategory.toUnit_unique _ _⟩
  exact ⟨yonedaEquiv sq.lift⟩

/-- A vertex of `homSpace X v w` yields, by evaluation along `Δ¹`, an edge of `X` from `v`
to `w`. -/
theorem exists_edge_of_homSpace {X : SSet.{u}} {v w : X _⦋0⦌}
    (m : (homSpace X v w) _⦋0⦌) :
    ∃ c : X _⦋1⦌, X.δ 1 c = v ∧ X.δ 0 c = w := by
  unfold homSpace at m
  let g := yonedaEquiv.symm m
  have stays : const (yonedaEquiv (g ≫ pullback.fst _ _)) = g ≫ pullback.fst _ _ := by
    rw [← yonedaEquiv_symm_zero]
    exact Equiv.symm_apply_apply _ _
  have slice (z : (Δ[1] : SSet.{u}) _⦋0⦌) :
      const z ≫ lift (𝟙 Δ[1]) (const (yonedaEquiv (g ≫ pullback.fst _ _))) =
        g ≫ pullback.fst _ _ ≫ lift (const z) (𝟙 _) := by
    apply CartesianMonoidalCategory.hom_ext
    · simp only [Category.comp_id, Category.assoc, comp_const, lift_fst]
    · simp only [Category.comp_id, Category.assoc, comp_const, lift_snd]
      exact stays
  have square := g ≫= pullback.condition
  have source := square =≫ fst _ _
  have target := square =≫ snd _ _
  simp only [Category.assoc, lift_fst, lift_snd, comp_const] at source target
  refine ⟨yonedaEquiv (lift (𝟙 Δ[1]) (const (yonedaEquiv (g ≫ pullback.fst _ _))) ≫
    (ihom.ev Δ[1]).app X), ?_, ?_⟩
  · rw [← stdSimplex.yonedaEquiv_δ_comp, stdSimplex.δ_one_eq_const, reassoc_of% (slice _),
      source, yonedaEquiv_const]
  · rw [← stdSimplex.yonedaEquiv_δ_comp, stdSimplex.δ_zero_eq_const, reassoc_of% (slice _),
      target, yonedaEquiv_const]

/-- A vertex of a thin simplicial set to which all vertices are related is a final object. -/
theorem isFinalObject_of_thin {X : SSet.{u}} (H : Thin X) (z : X _⦋0⦌)
    (below : ∀ v, H.R v z) : IsHomTerminal X z := fun v => by
  let E := expIhom Δ[1] X
  let ends : (ihom Δ[1]).obj X ⟶ X ⊗ X := lift
    (lift (const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 _) ≫ (ihom.ev Δ[1]).app X)
    (lift (const (stdSimplex.obj₀Equiv.symm 1)) (𝟙 _) ≫ (ihom.ev Δ[1]).app X)
  let corner : Δ[0] ⟶ X ⊗ X := lift (const v) (const z)
  change trivialFibrations (toUnit (pullback ends corner))
  have ends_app (m : ((ihom Δ[1]).obj X) _⦋0⦌) : ends.app _ m = pair
      (E.ev (stdSimplex.obj₀Equiv.symm 0) m) (E.ev (stdSimplex.obj₀Equiv.symm 1) m) :=
    Prod.ext
      (lift_const_ev_app _ m)
      (lift_const_ev_app _ m)
  have corner_app (o : (Δ[0] : SSet.{u}) _⦋0⦌) : corner.app _ o = pair v z := by
    have atSource : (const v : Δ[0] ⟶ X).app _ o = v := const_app_zero v o
    have atTarget : (const z : Δ[0] ⟶ X).app _ o = z := const_app_zero z o
    exact Prod.ext atSource atTarget
  have thinP : Thin (pullback ends corner) :=
    thinPullback _ _ (E.thin H) thinPoint (sep_tensor H.sep H.sep)
  -- a vertex of the pullback has an underlying edge whose two ends are `v` and `z`
  have prescribed (k : (pullback ends corner) _⦋0⦌) :
      pair (E.ev (stdSimplex.obj₀Equiv.symm 0) ((pullback.fst ends corner).app _ k))
        (E.ev (stdSimplex.obj₀Equiv.symm 1) ((pullback.fst ends corner).app _ k)) = pair v z :=
    (ends_app ((pullback.fst ends corner).app _ k)).symm.trans
      ((pullback_cond_app ends corner k).trans (corner_app _))
  have starts (k : (pullback ends corner) _⦋0⦌) :
      E.ev (stdSimplex.obj₀Equiv.symm 0) ((pullback.fst ends corner).app _ k) = v :=
    congrArg Prod.fst (prescribed k)
  have stops (k : (pullback ends corner) _⦋0⦌) :
      E.ev (stdSimplex.obj₀Equiv.symm 1) ((pullback.fst ends corner).app _ k) = z :=
    congrArg Prod.snd (prescribed k)
  have only (a b : (pullback ends corner) _⦋0⦌) : a = b := by
    refine pullback_ext' (E.ext₀ H.sep fun e => ?_) ((eq_pt _).trans (eq_pt _).symm)
    obtain ⟨j, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective e
    fin_cases j
    · exact (starts a).trans (starts b).symm
    · exact (stops a).trans (stops b).symm
  -- the pullback has a vertex, given by the edge from `v` to `z`
  let γ := edgeMap H (below v)
  have edge₀ : E.ev (stdSimplex.obj₀Equiv.symm 0) (E.vert γ) = v :=
    (E.ev_vert γ _).trans (edgeMap_zero H (below v))
  have edge₁ : E.ev (stdSimplex.obj₀Equiv.symm 1) (E.vert γ) = z :=
    (E.ev_vert γ _).trans (edgeMap_one H (below v))
  have meets : yonedaEquiv.symm (E.vert γ) ≫ ends =
      yonedaEquiv.symm (pt : (Δ[0] : SSet.{u}) _⦋0⦌) ≫ corner := by
    rw [yonedaEquiv_symm_comp', yonedaEquiv_symm_comp', ends_app, corner_app, edge₀, edge₁]
  let centre : (pullback ends corner) _⦋0⦌ := yonedaEquiv (pullback.lift _ _ meets)
  have isTerm : IsTerminal (pullback ends corner) := IsTerminal.ofUniqueHom
    (fun W => thinP.lift (fun _ => centre) fun _ => thinP.refl _)
    fun W m => thinP.sep _ _ fun a => only _ _
  have iso : IsIso (toUnit (pullback ends corner)) :=
    IsIso.mk ⟨isTerm.from _, isTerm.hom_ext _ _,
      CartesianMonoidalCategory.isTerminalTensorUnit.hom_ext _ _⟩
  refine MorphismProperty.rlp_of_isIso _ _

namespace Pos

/-- Vertex number `j` of an `n`-dimensional simplex, with the simplicial set explicit. -/
def vtx (S : SSet.{u}) {n : ℕ} (j : Fin (n + 1)) (s : S _⦋n⦌) : S _⦋0⦌ :=
  S.map (SimplexCategory.const ⦋0⦌ ⦋n⦌ j).op s

/-- The starting vertex of an edge. -/
def src (S : SSet.{u}) (c : S _⦋1⦌) : S _⦋0⦌ :=
  S.map (SimplexCategory.δ (1 : Fin 2)).op c

/-- The final vertex of an edge. -/
def tgt (S : SSet.{u}) (c : S _⦋1⦌) : S _⦋0⦌ :=
  S.map (SimplexCategory.δ (0 : Fin 2)).op c

theorem δ_one_eq_const : SimplexCategory.δ (1 : Fin 2) = SimplexCategory.const ⦋0⦌ ⦋1⦌ 0 :=
  SimplexCategory.δ_one_eq_const

theorem δ_zero_eq_const : SimplexCategory.δ (0 : Fin 2) = SimplexCategory.const ⦋0⦌ ⦋1⦌ 1 :=
  SimplexCategory.δ_zero_eq_const

theorem src_eq_vtx (S : SSet.{u}) (c : S _⦋1⦌) :
    src S c = vtx S 0 c :=
  Cyclic.δ_one_eq_vtx c

theorem tgt_eq_vtx (S : SSet.{u}) (c : S _⦋1⦌) :
    tgt S c = vtx S 1 c :=
  Cyclic.δ_zero_eq_vtx c

theorem vtx_map (S : SSet.{u}) {c d : ℕ} (r : ⦋c⦌ ⟶ ⦋d⦌) (j : Fin (c + 1))
    (s : S _⦋d⦌) : vtx S j (S.map r.op s) = vtx S (r.toOrderHom j) s :=
  Cyclic.vtx_map r s j

theorem vtx_zero (S : SSet.{u}) (v : S _⦋0⦌) : vtx S 0 v = v :=
  Cyclic.vtx_zero v 0

theorem vtx_app {S T : SSet.{u}} (p : S ⟶ T) {d : ℕ} (j : Fin (d + 1))
    (s : S _⦋d⦌) : vtx T j (p.app _ s) = p.app _ (vtx S j s) :=
  (Cyclic.vtx_app p s j).symm

/-- Data identifying `X` with the simplicial set of chains of a preorder on the vertices
of `X`. -/
structure Posetal (X : SSet.{u}) where
  le (v w : X _⦋0⦌) : Prop
  le_refl (v : X _⦋0⦌) : le v v
  le_trans (v w z : X _⦋0⦌) : le v w → le w z → le v z
  edge_le (c : X _⦋1⦌) : le (src X c) (tgt X c)
  simplex_ext {n : ℕ} (s t : X _⦋n⦌) (same : ∀ j, vtx X j s = vtx X j t) : s = t
  lift {K : SSet.{u}} (m : K _⦋0⦌ → X _⦋0⦌)
    (up : ∀ c : K _⦋1⦌, le (m (src K c)) (m (tgt K c))) : K ⟶ X
  lift_app {K : SSet.{u}} (m : K _⦋0⦌ → X _⦋0⦌)
    (up : ∀ c : K _⦋1⦌, le (m (src K c)) (m (tgt K c))) (v : K _⦋0⦌) :
    (lift m up).app _ v = m v

namespace Posetal

theorem hom_ext {X : SSet.{u}} (H : Posetal X) {S : SSet.{u}} (p q : S ⟶ X)
    (agree : ∀ v : S _⦋0⦌, p.app _ v = q.app _ v) : p = q := by
  ext d s
  obtain ⟨d⟩ := d
  induction d using SimplexCategory.rec with | _ d => ?_
  change p.app _ s = q.app _ s
  refine H.simplex_ext _ _ fun j => ?_
  rw [vtx_app, vtx_app, agree]

theorem app_le {X : SSet.{u}} (H : Posetal X) {S : SSet.{u}} (p : S ⟶ X)
    (c : S _⦋1⦌) : H.le (p.app _ (src S c)) (p.app _ (tgt S c)) := by
  have step := H.edge_le (p.app _ c)
  simp only [src_eq_vtx, tgt_eq_vtx, vtx_app] at step ⊢
  exact step

end Posetal

theorem arrows_ext {L : Type u} [Preorder L] {d : ℕ} (a b : ComposableArrows L d)
    (same : ∀ j, a.obj j = b.obj j) : a = b := by
  refine CategoryTheory.Functor.ext same ?_
  intro _ _ _
  exact Subsingleton.elim _ _

/-- The nerve of a preorder is posetal. -/
def nervePosetal (L : Type u) [Preorder L] : Posetal (nerve L) where
  le v w := v.obj 0 ≤ w.obj 0
  le_refl _ := le_rfl
  le_trans _ _ _ := le_trans
  edge_le c := leOfHom (c.map (homOfLE (Fin.zero_le 1)))
  simplex_ext s t same := arrows_ext _ _ fun j =>
    congrArg (fun a : ComposableArrows L 0 => a.obj 0) (same j)
  lift {S} m up :=
    { app d := ↾fun s => (Monotone.functor (f := fun j => (m (vtx S j s)).obj 0) (by
        intro i j hij
        have step := up (S.map (SimplexCategory.mkOfLe i j hij).op s)
        rwa [src_eq_vtx, tgt_eq_vtx, vtx_map, vtx_map] at step) : Fin (d.unop.len + 1) ⥤ L)
      naturality d e r := by
        ext s
        rename_i j
        change (m (vtx S j (S.map r s))).obj 0 = (m (vtx S _ s)).obj 0
        have back : r = r.unop.op := rfl
        rw [back, vtx_map]
        rfl }
  lift_app {S} m up v := ComposableArrows.ext₀ (by
    change (m (vtx S 0 v)).obj 0 = (m v).obj 0
    rw [vtx_zero])

theorem hom_zero_eq {e : SimplexCategoryᵒᵖ} (r r' : op ⦋0⦌ ⟶ e) : r = r' := by
  apply Quiver.Hom.unop_inj
  exact (SimplexCategory.eq_const_to_zero _).trans (SimplexCategory.eq_const_to_zero _).symm

section IHom

variable {A B : SSet.{u}}

/-- The component at `r` of a simplex of `ihom A B`, as a function on simplices of `A`. -/
def happ {n : SimplexCategoryᵒᵖ} (s : ((ihom A).obj B).obj n)
    (e : SimplexCategoryᵒᵖ) (r : n ⟶ e) (a : A.obj e) : B.obj e :=
  Functor.HomObj.app (A := coyoneda.obj (op n)) s e r a

theorem happ_map {n k : SimplexCategoryᵒᵖ} (f : n ⟶ k) (s : ((ihom A).obj B).obj n)
    (e : SimplexCategoryᵒᵖ) (r : k ⟶ e) (a : A.obj e) :
    happ (((ihom A).obj B).map f s) e r a = happ s e (f ≫ r) a := rfl

theorem happ_nat {n : SimplexCategoryᵒᵖ} (s : ((ihom A).obj B).obj n)
    {e e' : SimplexCategoryᵒᵖ} (f : e ⟶ e') (r : n ⟶ e) (a : A.obj e) :
    B.map f (happ s e r a) = happ s e' (r ≫ f) (A.map f a) := by
  have square := ConcreteCategory.congr_hom
    (Functor.HomObj.naturality (A := coyoneda.obj (op n)) s f r) a
  exact square.symm

theorem happ_ext {n : SimplexCategoryᵒᵖ} {s t : ((ihom A).obj B).obj n}
    (same : ∀ (d : ℕ) (r : n ⟶ op ⦋d⦌) (a : A _⦋d⦌), happ s _ r a = happ t _ r a) :
    s = t := by
  apply Functor.functorHom_ext
  rintro ⟨e⟩ r
  induction e using SimplexCategory.rec with | _ d => ?_
  ext a
  exact same d r a

/-- The map `A ⟶ B` corresponding to a vertex of `ihom A B`. -/
def evV (m : ((ihom A).obj B) _⦋0⦌) : A ⟶ B where
  app e := ↾fun a => happ m e (SimplexCategory.const e.unop ⦋0⦌ 0).op a
  naturality e e' f := by
    ext a
    change happ m e' _ (A.map f a) = B.map f (happ m e _ a)
    rw [happ_nat, hom_zero_eq (_ ≫ f)]

theorem evV_app_zero (m : ((ihom A).obj B) _⦋0⦌) (a : A _⦋0⦌) :
    (evV m).app _ a = happ m _ (𝟙 _) a := by
  refine congrArg (fun r => happ m _ r a) (hom_zero_eq _ _)

theorem vtx_happ {n : SimplexCategoryᵒᵖ} (s : ((ihom A).obj B).obj n) {d : ℕ}
    (r : n ⟶ op ⦋d⦌) (a : A _⦋d⦌) (j : Fin (d + 1)) : vtx B j (happ s _ r a) =
      happ s _ (r ≫ (SimplexCategory.const ⦋0⦌ ⦋d⦌ j).op) (vtx A j a) :=
  happ_nat s _ r a

variable (H : Posetal B)

/-- The pointwise comparison of vertices of `ihom A B`, over all vertices of `A`. -/
def ihomLe (v w : ((ihom A).obj B) _⦋0⦌) : Prop :=
  ∀ a : A _⦋0⦌, H.le (happ v _ (𝟙 _) a) (happ w _ (𝟙 _) a)

/-- The map `A ⊗ S ⟶ B` assembled from vertices of `ihom A B` indexed by the vertices of `S`,
when these increase along edges. -/
def ihomUncurried {S : SSet.{u}} (m : S _⦋0⦌ → ((ihom A).obj B) _⦋0⦌)
    (up : ∀ c : S _⦋1⦌, ihomLe H (m (src S c)) (m (tgt S c))) : A ⊗ S ⟶ B :=
  H.lift (K := A ⊗ S) (fun v => happ (m v.2) _ (𝟙 _) v.1) (by
    rintro ⟨α, β⟩
    have step := H.app_le (evV (m (src S β))) α
    rw [evV_app_zero, evV_app_zero] at step
    exact H.le_trans _ _ _ step (up β _))

/-- If `B` is posetal, then so is each internal hom into `B`, with the pointwise order. -/
def ihomPosetal (S : SSet.{u}) : Posetal ((ihom S).obj B) where
  le := ihomLe H
  le_refl _ _ := H.le_refl _
  le_trans _ _ _ r r' a := H.le_trans _ _ _ (r a) (r' a)
  edge_le c a := by
    have step := H.edge_le
      (happ c (op ⦋1⦌) (𝟙 _) (S.map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op a))
    rw [src, tgt, happ_nat, happ_nat] at step
    rw [← Functor.map_comp_apply, ← Functor.map_comp_apply] at step
    rw [hom_zero_eq (_ ≫ (SimplexCategory.δ 1).op) (𝟙 _)] at step
    rw [hom_zero_eq (_ ≫ (SimplexCategory.δ 0).op) (𝟙 _)] at step
    rw [FunctorToTypes.map_id_apply, Category.id_comp, Category.id_comp] at step
    rw [src, tgt]
    rw [happ_map, happ_map, Category.comp_id, Category.comp_id]
    exact step
  simplex_ext {n} s t same := by
    refine happ_ext fun d r a => H.simplex_ext _ _ fun j => ?_
    rw [vtx_happ, vtx_happ]
    have factor : r ≫ (SimplexCategory.const ⦋0⦌ ⦋d⦌ j).op =
        (SimplexCategory.const ⦋0⦌ ⦋n⦌ (r.unop.toOrderHom j)).op ≫ 𝟙 _ := by
      rw [Category.comp_id, ← SimplexCategory.const_comp]
      rfl
    rw [factor, ← happ_map, ← happ_map]
    change happ (vtx _ _ s) _ _ _ = happ (vtx _ _ t) _ _ _
    rw [same]
  lift {W} m up := (FunctorToTypes.functorHomEquiv S W B).symm (ihomUncurried H m up)
  lift_app {W} m up v := by
    apply happ_ext
    intro d r a
    apply H.simplex_ext
    intro j
    change vtx B j ((ihomUncurried H m up).app _ (a, W.map r v)) = vtx B j (happ (m v) _ r a)
    refine (vtx_app (ihomUncurried H m up) j
      (show (S ⊗ W) _⦋d⦌ from (a, W.map r v))).trans ?_
    rw [vtx_happ (m v), hom_zero_eq (r ≫ _) (𝟙 _)]
    change (H.lift _ _).app _
      (show (S ⊗ W) _⦋0⦌ from (vtx S j a, vtx W j (W.map r v))) = _
    rw [H.lift_app]
    change happ (m (vtx W j (W.map r v))) _ (𝟙 _) (vtx S j a) = _
    rw [vtx, ← Functor.map_comp_apply, hom_zero_eq (r ≫ _) (𝟙 _),
      FunctorToTypes.map_id_apply]

end IHom

namespace Posetal

variable {K : SSet.{u}}
variable (hK : Posetal K)
include hK

/-- The `n`-simplex with vertices a given monotone family, in a posetal simplicial set. -/
def simplexOf {n : ℕ} (pts : Fin (n + 1) → K _⦋0⦌)
    (incr : ∀ k l, k ≤ l → hK.le (pts k) (pts l)) : K _⦋n⦌ :=
  (hK.lift (K := Δ[n]) (fun z => pts (z 0)) (fun c =>
    incr _ _ (stdSimplex.monotone_apply c (Fin.zero_le 1)))).app _
      (stdSimplex.objEquiv.symm (𝟙 _))

theorem vtx_simplexOf {n : ℕ} (pts : Fin (n + 1) → K _⦋0⦌) (incr)
    (k : Fin (n + 1)) : vtx K k (hK.simplexOf pts incr) = pts k := by
  unfold simplexOf
  rw [vtx_app, hK.lift_app]
  rfl

theorem edge_eq (c c' : K _⦋1⦌) (starts : src K c = src K c')
    (stops : tgt K c = tgt K c') : c = c' := by
  rw [tgt_eq_vtx, tgt_eq_vtx] at stops
  rw [src_eq_vtx, src_eq_vtx] at starts
  refine hK.simplex_ext _ _ fun k => ?_
  fin_cases k
  · exact starts
  · exact stops

theorem face_eq (τ : K _⦋2⦌) (r : ⦋1⦌ ⟶ ⦋2⦌) (c : K _⦋1⦌)
    (starts : vtx K (r.toOrderHom 0) τ = src K c)
    (stops : vtx K (r.toOrderHom 1) τ = tgt K c) : K.map r.op τ = c := by
  refine hK.edge_eq _ _ ?_ ?_
  · exact (src_eq_vtx K _).trans ((vtx_map K r 0 τ).trans starts)
  · exact (tgt_eq_vtx K _).trans ((vtx_map K r 1 τ).trans stops)

theorem le_of_edge {x y : K _⦋0⦌}
    (c : Truncated.Edge (X := (truncation 2).obj K) x y) : hK.le x y := by
  obtain ⟨γ, rfl, rfl⟩ := c
  exact hK.edge_le γ

/-- Comparable vertices `x ≤ y` of a posetal simplicial set are joined by an edge. -/
def edgeOf {x y : K _⦋0⦌} (below : hK.le x y) :
    Truncated.Edge (X := (truncation 2).obj K) x y where
  edge := hK.simplexOf ![x, y] (by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp at hij ⊢ <;>
      first | (exact below) | (exact hK.le_refl _))
  src_eq := by
    change src K _ = x
    refine (src_eq_vtx K _).trans ?_
    rw [hK.vtx_simplexOf]; rfl
  tgt_eq := by
    change tgt K _ = y
    refine (tgt_eq_vtx K _).trans ?_
    rw [hK.vtx_simplexOf]; rfl

open Truncated in
/-- Any two parallel morphisms in the homotopy category of a posetal simplicial set agree. -/
theorem hoHom_subsingleton
    (v w : ((truncation 2).obj K).HomotopyCategory) : Subsingleton (v ⟶ w) := by
  -- The morphisms represented by a single edge; we show that these are all the morphisms.
  let P : MorphismProperty ((truncation 2).obj K).HomotopyCategory := fun a b φ =>
    ∃ c : Truncated.Edge a.as.as b.as.as, φ = HomotopyCategory.homMk c
  have hasId : P.ContainsIdentities :=
    ⟨fun a => ⟨Truncated.Edge.id _, (HomotopyCategory.homMk_id _).symm⟩⟩
  have hasComp : P.IsStableUnderComposition := by
    refine ⟨?_⟩
    rintro a b c _ _ ⟨p, rfl⟩ ⟨q, rfl⟩
    have hab : hK.le a.as.as b.as.as := by
      exact hK.le_of_edge p
    have hbc : hK.le b.as.as c.as.as := by
      exact hK.le_of_edge q
    let pts : Fin 3 → K _⦋0⦌ := ![a.as.as, b.as.as, c.as.as]
    have incr : ∀ i j, i ≤ j → hK.le (pts i) (pts j) := by
      intro i j hij
      fin_cases i <;> fin_cases j <;> simp [pts] at hij ⊢ <;>
        first | (exact hK.le_refl _) | (exact hab) | (exact hbc) |
          (exact hK.le_trans _ _ _ hab hbc)
    -- The triangle on the three vertices exhibits its long edge as the composite.
    let tri := hK.simplexOf pts incr
    let long : Truncated.Edge a.as.as c.as.as :=
      { edge := K.map (SimplexCategory.δ 1).op tri
        src_eq := by
          change src K (K.map (SimplexCategory.δ 1).op tri) = pts 0
          rw [src_eq_vtx, vtx_map]
          exact hK.vtx_simplexOf pts incr 0
        tgt_eq := by
          change tgt K (K.map (SimplexCategory.δ 1).op tri) = pts 2
          rw [tgt_eq_vtx, vtx_map]
          exact hK.vtx_simplexOf pts incr 2 }
    exact ⟨long, HomotopyCategory.homMk_comp_homMk
      { simplex := tri
        d₂ := hK.face_eq tri (SimplexCategory.δ 2) p.edge
          ((hK.vtx_simplexOf pts incr 0).trans p.src_eq.symm)
          ((hK.vtx_simplexOf pts incr 1).trans p.tgt_eq.symm)
        d₀ := hK.face_eq tri (SimplexCategory.δ 0) q.edge
          ((hK.vtx_simplexOf pts incr 1).trans q.src_eq.symm)
          ((hK.vtx_simplexOf pts incr 2).trans q.tgt_eq.symm)
        d₁ := rfl }⟩
  have mult : P.IsMultiplicative := {}
  have all := HomotopyCategory.morphismProperty_eq_top (W := P) (fun c => ⟨c, rfl⟩)
  refine ⟨fun φ ψ => ?_⟩
  obtain ⟨p, rfl⟩ : P φ := by rw [all]; trivial
  obtain ⟨q, rfl⟩ : P ψ := by rw [all]; trivial
  congr 1
  ext
  exact hK.edge_eq _ _ (p.src_eq.trans q.src_eq.symm) (p.tgt_eq.trans q.tgt_eq.symm)

end Posetal

section QCat

/-- The category structure on the 1-cells `a ⟶ b` of the bicategory `QCat`. -/
local instance homCategoryQCat (S T : QCat.{u}) :
    Category (S ⟶ T) :=
  Bicategory.homCategory S T

theorem twoCell_subsingleton {A B : QCat.{u}} (ord : Posetal B.obj)
    (p q : A ⟶ B) : Subsingleton (p ⟶ q) := by
  refine ⟨fun φ ψ => CatEnrichedOrdinary.Hom.ext φ ψ ?_⟩
  exact @Subsingleton.elim _ ((ihomPosetal ord A.obj).hoHom_subsingleton _ _) _ _

/-- A vertexwise inequality `f ≤ g` between maps into a posetal quasi-category gives a 2-cell
`f ⟶ g`. -/
def twoCell {A B : QCat.{u}} (ord : Posetal B.obj) (p q : A ⟶ B)
    (below : ∀ v : A.obj _⦋0⦌, ord.le (p.hom.app _ v) (q.hom.app _ v)) : p ⟶ q :=
  CatEnrichedOrdinary.Hom.mk <| Truncated.HomotopyCategory.homMk <|
    (ihomPosetal ord A.obj).edgeOf
      (x := (CatEnrichedOrdinary.homEquiv p).as.as)
      (y := (CatEnrichedOrdinary.homEquiv q).as.as) below

/-- A Galois connection between posetal quasi-categories, given by the inequalities `a ≤ g (f a)`
and `f (g b) ≤ b`, is an adjunction in `QCat`. -/
def adjOfLe {A B : QCat.{u}} (ordA : Posetal A.obj) (ordB : Posetal B.obj)
    (l : A ⟶ B) (r : B ⟶ A)
    (unit : ∀ v : A.obj _⦋0⦌, ordA.le v (r.hom.app _ (l.hom.app _ v)))
    (counit : ∀ w : B.obj _⦋0⦌, ordB.le (l.hom.app _ (r.hom.app _ w)) w) :
    Bicategory.Adjunction l r where
  unit := twoCell ordA (𝟙 A) (l ≫ r) unit
  counit := twoCell ordB (r ≫ l) (𝟙 B) counit
  left_triangle := @Subsingleton.elim _ (twoCell_subsingleton ordB _ _) _ _
  right_triangle := @Subsingleton.elim _ (twoCell_subsingleton ordA _ _) _ _

end QCat

end Pos

/-- Thinness implies posetality, with the same relation on vertices. -/
def posetalOfThin {B : SSet.{u}} (thin : Thin B) : Pos.Posetal B where
  le := thin.R
  le_refl := thin.refl
  le_trans _ _ _ := thin.trans
  edge_le c := by
    have step := thin.rel c
    rw [Pos.tgt_eq_vtx, Pos.src_eq_vtx]
    exact step
  simplex_ext s t same := thin.sep.ext same
  lift m up := thin.lift m fun c => by
    have step := up c
    rwa [Pos.src_eq_vtx, Pos.tgt_eq_vtx] at step
  lift_app m up v := thin.lift_app m _ v

theorem map_zero_self {X : SSet.{u}} (v : X _⦋0⦌) (r : ⦋0⦌ ⟶ ⦋0⦌) :
    X.map r.op v = v := by
  have triv : r.op = 𝟙 _ := Pos.hom_zero_eq _ _
  rw [triv, CategoryTheory.Functor.map_id_apply]

/-- The tautological edge of `Δ¹`, running from `0` to `1`. -/
abbrev edge01 :
    (Δ[1] : SSet.{u}) _⦋1⦌ :=
  yonedaEquiv (𝟙 Δ[1])

section NerveCat

variable {D : Type u}
  [Category.{u} D]

/-- A map into the nerve of a category is determined by its values on edges, because the nerve is
strict Segal. -/
theorem nerve_hom_ext {A : SSet.{u}} (p q : A ⟶ nerve D)
    (same : ∀ c : A _⦋1⦌, p.app _ c = q.app _ c) : p = q := by
  ext d s
  obtain ⟨d⟩ := d
  induction d using SimplexCategory.rec with | _ d => ?_
  cases d with
  | zero =>
    have atVertex := congrArg (fun c => vtx c 0) (same (degEdge s))
    simp only [← vtx_app, vtx_degEdge] at atVertex
    exact atVertex
  | succ d =>
    refine (Nerve.strictSegal D).spineInjective ?_
    apply Path.ext'
    intro i
    change (nerve D).map (SimplexCategory.mkOfSucc i).op (p.app _ s) =
      (nerve D).map (SimplexCategory.mkOfSucc i).op (q.app _ s)
    rw [← NatTrans.naturality_apply p, ← NatTrans.naturality_apply q]
    exact same _

/-- If there is at most one morphism between the ends of an edge of `N(D)`, then that edge is
determined by its ends. -/
theorem nerve_edge_ext {c c' : (nerve D) _⦋1⦌}
    (starts : vtx c 0 = vtx c' 0) (stops : vtx c 1 = vtx c' 1)
    (uniq : Subsingleton (c.left ⟶ c.right)) : c = c' := by
  refine ComposableArrows.ext₁ (congrArg nerveEquiv starts) (congrArg nerveEquiv stops) ?_
  exact Subsingleton.elim _ _

/-- Edges of `Δ[1]` with the same vertices are equal. -/
theorem stdSimplex_edge_ext {c c' : (Δ[1] : SSet.{u}) _⦋1⦌}
    (same : ∀ j, vtx c j = vtx c' j) : c = c' := by
  refine stdSimplex.objEquiv.injective ?_
  ext i : 3
  exact congrArg (fun z => stdSimplex.obj₀Equiv z) (same i)

theorem vtx_const_app {A X : SSet.{u}} (v : X _⦋0⦌) (c : A _⦋1⦌)
    (j : Fin 2) : vtx ((const v : A ⟶ X).app _ c) j = v :=
  (vtx_app (const v : A ⟶ X) c j).symm.trans (const_app_zero v _)

/-- The mapping space `Map_{N(D)}(a, b)` is terminal as soon as there is a unique morphism
`a ⟶ b`. -/
def isTerminalHomSpaceNerve (x y : D) [Unique (x ⟶ y)] :
    IsTerminal (homSpace (nerve D) (nerveEquiv.symm x) (nerveEquiv.symm y)) := by
  let expo := expIhom Δ[1] (nerve D)
  let dom : (ihom Δ[1]).obj (nerve D) ⟶ nerve D :=
    lift (const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 _) ≫
      (ihom.ev Δ[1]).app _
  let cod : (ihom Δ[1]).obj (nerve D) ⟶ nerve D :=
    lift (const (stdSimplex.obj₀Equiv.symm 1)) (𝟙 _) ≫
      (ihom.ev Δ[1]).app _
  let bdry : (ihom Δ[1]).obj (nerve D) ⟶ nerve D ⊗ nerve D := lift dom cod
  let corner : Δ[0] ⟶ nerve D ⊗ nerve D :=
    lift (const (nerveEquiv.symm x)) (const (nerveEquiv.symm y))
  change IsTerminal (pullback bdry corner)
  -- Every family of edges in the pullback starts at `x` and stops at `y`.
  have sides {S : SSet.{u}} (f : S ⟶ pullback bdry corner) :
      f ≫ pullback.fst bdry corner ≫ dom = const (nerveEquiv.symm x) ∧
        f ≫ pullback.fst bdry corner ≫ cod = const (nerveEquiv.symm y) := by
    have square := f ≫= pullback.condition (f := bdry) (g := corner)
    have atDom := square =≫ fst _ _
    have atCod := square =≫ snd _ _
    simp only [Category.assoc, bdry, corner, lift_fst, lift_snd] at atDom atCod
    exact ⟨atDom, atCod⟩
  -- On a degenerate edge of `Δ[1]`, the uncurried map is evaluation at the corresponding vertex.
  have onDeg {S : SSet.{u}} (f : S ⟶ pullback bdry corner) (i : Fin 2)
      (c : (Δ[1] : SSet.{u}) _⦋1⦌)
      (stays : ∀ j, vtx c j = stdSimplex.obj₀Equiv.symm i) (w : S _⦋1⦌) :
      (uncurry (f ≫ pullback.fst bdry corner)).app _ (pair c w) =
        (lift (const (stdSimplex.obj₀Equiv.symm i)) (𝟙 _) ≫
          (ihom.ev Δ[1]).app _).app _ ((f ≫ pullback.fst bdry corner).app _ w) := by
    have asLift : pair c w = (lift (const (stdSimplex.obj₀Equiv.symm i)) (𝟙 S)).app _ w :=
      Prod.ext
        (stdSimplex_edge_ext fun j => (stays j).trans (vtx_const_app _ w j).symm) rfl
    have slide : lift (const (stdSimplex.obj₀Equiv.symm i)) (𝟙 S) ≫
        uncurry (f ≫ pullback.fst bdry corner) = (f ≫ pullback.fst bdry corner) ≫
          (lift (const (stdSimplex.obj₀Equiv.symm i)) (𝟙 _) ≫
            (ihom.ev Δ[1]).app _) := by
      rw [uncurry_eq]
      rw [← Category.assoc, ← Category.assoc]
      exact congrArg (· ≫ _)
        (CartesianMonoidalCategory.hom_ext _ _ (by simp) (by simp))
    rw [asLift, ← comp_app_apply, slide]
    rfl
  let arrow : Δ[1] ⟶ nerve D := yonedaEquiv.symm (ComposableArrows.mk₁ (default : x ⟶ y))
  have arrow₀ : expo.ev (stdSimplex.obj₀Equiv.symm 0) (expo.vert arrow) =
      nerveEquiv.symm x := by
    rw [expo.ev_vert]
    refine nerveEquiv.injective ?_
    rw [Equiv.apply_symm_apply]
    rfl
  have arrow₁ : expo.ev (stdSimplex.obj₀Equiv.symm 1) (expo.vert arrow) =
      nerveEquiv.symm y := by
    rw [expo.ev_vert]
    refine nerveEquiv.injective ?_
    rw [Equiv.apply_symm_apply]
    rfl
  have bdry_app (z : ((ihom Δ[1]).obj (nerve D)) _⦋0⦌) : bdry.app _ z =
      pair (expo.ev (stdSimplex.obj₀Equiv.symm 0) z)
        (expo.ev (stdSimplex.obj₀Equiv.symm 1) z) :=
    Prod.ext (lift_const_ev_app _ z) (lift_const_ev_app _ z)
  let pole : (pullback bdry corner) _⦋0⦌ := pullbackVertex (expo.vert arrow) pt (by
    rw [bdry_app, arrow₀, arrow₁]
    show _ = ((const (nerveEquiv.symm x) : Δ[0] ⟶ nerve D).app _ pt,
      (const (nerveEquiv.symm y) : Δ[0] ⟶ nerve D).app _ pt)
    exact Prod.ext
      (const_app_zero (S := Δ[0]) (T := nerve D) (nerveEquiv.symm x) pt).symm
      (const_app_zero (S := Δ[0]) (T := nerve D) (nerveEquiv.symm y) pt).symm)
  refine IsTerminal.ofUniqueHom (fun S => const pole) fun S m => ?_
  -- Uniqueness: compare the uncurried maps on each edge `(c, w)` of the product with `Δ[1]`.
  refine pullback.hom_ext ?_
    (stdSimplex.isTerminalObj₀.hom_ext _ _)
  refine uncurry_injective (nerve_hom_ext _ _ fun cw => ?_)
  obtain ⟨c, w⟩ := cw
  have values {T : SSet.{u}} (f : T ⟶ pullback bdry corner) {n : SimplexCategoryᵒᵖ}
      (s : T.obj n) :
      dom.app _ ((f ≫ pullback.fst bdry corner).app _ s) =
          (const (nerveEquiv.symm x)).app _ s ∧
        cod.app _ ((f ≫ pullback.fst bdry corner).app _ s) =
          (const (nerveEquiv.symm y)).app _ s :=
    ⟨congrArg (fun h => h.app _ s) (sides f).1, congrArg (fun h => h.app _ s) (sides f).2⟩
  have corners {T : SSet.{u}} (f : T ⟶ pullback bdry corner) (s : T _⦋1⦌) (j : Fin 2) :
      vtx ((uncurry (f ≫ pullback.fst bdry corner)).app _ (pair c s)) j =
        expo.ev (vtx c j) ((f ≫ pullback.fst bdry corner).app _ (vtx s j)) := by
    rw [← vtx_app, vtx_pair]
    exact expo.Φ_app _ _ _
  have c₀ := (stdSimplex.obj₀Equiv.symm_apply_apply (vtx c 0)).symm
  have c₁ := (stdSimplex.obj₀Equiv.symm_apply_apply (vtx c 1)).symm
  have incr : stdSimplex.obj₀Equiv (vtx c 0) ≤ stdSimplex.obj₀Equiv (vtx c 1) :=
    stdSimplex.monotone_apply c (Fin.zero_le 1)
  generalize stdSimplex.obj₀Equiv (vtx c 0) = i₀ at c₀ incr
  generalize stdSimplex.obj₀Equiv (vtx c 1) = i₁ at c₁ incr
  fin_cases i₀ <;> fin_cases i₁
  -- `c` is degenerate at `0`
  · have stays : ∀ j, vtx c j = stdSimplex.obj₀Equiv.symm 0 := by
      intro i
      fin_cases i
      · exact c₀
      · exact c₁
    rw [onDeg m 0 c stays w, onDeg _ 0 c stays w]
    exact (values m w).1.trans (values _ w).1.symm
  -- `c` is the edge from `0` to `1`, so both values are edges from `x` to `y`
  · have starts (f : S ⟶ pullback bdry corner) :
        vtx ((uncurry (f ≫ pullback.fst bdry corner)).app _ (pair c w)) 0 =
          nerveEquiv.symm x := by
      rw [corners, c₀, ← lift_const_ev_app]
      exact ((values f _).1).trans (const_app_zero _ _)
    have stops (f : S ⟶ pullback bdry corner) :
        vtx ((uncurry (f ≫ pullback.fst bdry corner)).app _ (pair c w)) 1 =
          nerveEquiv.symm y := by
      rw [corners, c₁, ← lift_const_ev_app]
      exact ((values f _).2).trans (const_app_zero _ _)
    refine nerve_edge_ext ((starts m).trans (starts _).symm) ((stops m).trans (stops _).symm) ?_
    have isLeft :
        ((uncurry (m ≫ pullback.fst bdry corner)).app _ (pair c w)).left = x := by
      change nerveEquiv
        (vtx ((uncurry (m ≫ pullback.fst bdry corner)).app _ (pair c w)) 0) = x
      rw [starts, Equiv.apply_symm_apply]
    have isRight :
        ((uncurry (m ≫ pullback.fst bdry corner)).app _ (pair c w)).right = y := by
      change nerveEquiv
        (vtx ((uncurry (m ≫ pullback.fst bdry corner)).app _ (pair c w)) 1) = y
      rw [stops, Equiv.apply_symm_apply]
    rw [isLeft, isRight]
    infer_instance
  -- no edge of `Δ[1]` runs from `1` to `0`
  · exact absurd incr (by decide)
  -- `c` is degenerate at `1`
  · have stays : ∀ j, vtx c j = stdSimplex.obj₀Equiv.symm 1 := by
      intro i
      fin_cases i
      · exact c₀
      · exact c₁
    rw [onDeg m 1 c stays w, onDeg _ 1 c stays w]
    exact (values m w).2.trans (values _ w).2.symm

/-- The mapping space `Map_{N(D)}(a, b)` is contractible when there is a unique morphism
`a ⟶ b`. -/
theorem trivialFibration_homSpace_nerve (x y : D) [Unique (x ⟶ y)] :
    trivialFibrations
      (toUnit (homSpace (nerve D) (nerveEquiv.symm x) (nerveEquiv.symm y))) := by
  have isTerm := isTerminalHomSpaceNerve x y
  have iso :
      IsIso (toUnit (homSpace (nerve D) (nerveEquiv.symm x) (nerveEquiv.symm y))) := by
    refine ⟨⟨isTerm.from _, isTerm.hom_ext _ _, ?_⟩⟩
    exact CartesianMonoidalCategory.isTerminalTensorUnit.hom_ext _ _
  refine MorphismProperty.rlp_of_isIso _ _

/-- If `o` is a zero object of the category `D`, then the corresponding vertex is a zero object of
the ∞-category `N(D)`. -/
theorem isZeroObj_nerve {o : D} (ho : Limits.IsZero o) :
    IsZeroVertex (nerve D) (nerveEquiv.symm o) := by
  constructor
  · intro v
    obtain ⟨e, rfl⟩ := nerveEquiv.symm.surjective v
    have : Unique (o ⟶ e) := ⟨⟨ho.to_ e⟩, fun _ => ho.eq_of_src _ _⟩
    exact trivialFibration_homSpace_nerve o e
  · intro v
    obtain ⟨e, rfl⟩ := nerveEquiv.symm.surjective v
    have : Unique (e ⟶ o) := ⟨⟨ho.from_ e⟩, fun _ => ho.eq_of_tgt _ _⟩
    exact trivialFibration_homSpace_nerve e o

end NerveCat

/-- A skeletal model of Segal's category `Γᵒᵖ`: its objects are the finite pointed sets
`⟨n⟩ = {0, 1, …, n}` with base point `0`, one for every `n`. -/
structure SegalGamma : Type where
  card : ℕ

namespace SegalGamma

/-- Morphisms `⟨s⟩ ⟶ ⟨t⟩`: functions that preserve the base point. -/
@[ext]
structure Hom (s t : SegalGamma) : Type where
  toFun : Fin (s.card + 1) → Fin (t.card + 1)
  map_zero : toFun 0 = 0

instance :
    Category SegalGamma where
  Hom := Hom
  id s := ⟨id, rfl⟩
  comp p q := ⟨q.toFun ∘ p.toFun, by
    change q.toFun (p.toFun 0) = 0
    rw [p.map_zero, q.map_zero]⟩

@[ext]
theorem hom_ext {s t : SegalGamma} {p q : s ⟶ t} (same : p.toFun = q.toFun) : p = q :=
  Hom.ext same

/-- The one-point set `⟨0⟩ = {0}`, which is the zero object. -/
abbrev zero : SegalGamma := ⟨0⟩

theorem eq_zero_of_card (e : Fin (zero.card + 1)) : e = 0 :=
  Subsingleton.elim (α := Fin 1) e _

instance (t : SegalGamma) : Subsingleton (zero ⟶ t) :=
  ⟨fun p q => hom_ext (funext fun e => by
    obtain rfl := eq_zero_of_card e
    exact p.map_zero.trans q.map_zero.symm)⟩

instance (s : SegalGamma) : Subsingleton (s ⟶ zero) :=
  ⟨fun _ _ => hom_ext (funext fun _ => (eq_zero_of_card _).trans (eq_zero_of_card _).symm)⟩

/-- The unique morphism `⟨0⟩ ⟶ t`. -/
def fromZero (t : SegalGamma) : zero ⟶ t :=
  ⟨fun _ => 0, rfl⟩

/-- The unique morphism `s ⟶ ⟨0⟩`. -/
def toZero (s : SegalGamma) : s ⟶ zero :=
  ⟨fun _ => 0, rfl⟩

instance (t : SegalGamma) : Unique (zero ⟶ t) :=
  ⟨⟨fromZero t⟩, fun _ => Subsingleton.elim _ _⟩

instance (s : SegalGamma) : Unique (s ⟶ zero) :=
  ⟨⟨toZero s⟩, fun _ => Subsingleton.elim _ _⟩

/-- The smash product `⟨e⟩ ∧ s` with `e` either `0` or `1`: it is `⟨0⟩` or `s` respectively. -/
def smash (e : Fin 2) (s : SegalGamma) : SegalGamma :=
  match e with
  | ⟨0, _⟩ => zero
  | ⟨_ + 1, _⟩ => s

/-- The morphism `⟨d⟩ ∧ s ⟶ ⟨e⟩ ∧ t` induced by `p : s ⟶ t` and an inequality `d ≤ e` in
`{0, 1}`. -/
def smashMap (d e : Fin 2) (hde : d ≤ e) {s t : SegalGamma} (p : s ⟶ t) :
    smash d s ⟶ smash e t :=
  match d, e, hde with
  | ⟨0, _⟩, _, _ => fromZero _
  | ⟨_ + 1, _⟩, ⟨_ + 1, _⟩, _ => p
  | ⟨_ + 1, _⟩, ⟨0, _⟩, bad => absurd bad (by simp)

theorem smashMap_id (e : Fin 2) (s : SegalGamma) :
    smashMap e e le_rfl (𝟙 s) = 𝟙 (smash e s) := by
  match e with
  | ⟨0, _⟩ => exact Subsingleton.elim (α := zero ⟶ zero) _ _
  | ⟨_ + 1, _⟩ => rfl

theorem smashMap_comp (c d e : Fin 2) (hcd : c ≤ d) (hde : d ≤ e) {r s t : SegalGamma}
    (p : r ⟶ s) (q : s ⟶ t) :
    smashMap c e (hcd.trans hde) (p ≫ q) =
      smashMap c d hcd p ≫ smashMap d e hde q := by
  match c, d, e, hcd, hde with
  | ⟨0, _⟩, _, top, _, _ => exact Subsingleton.elim (α := zero ⟶ smash top t) _ _
  | ⟨_ + 1, _⟩, ⟨0, _⟩, _, bad, _ => exact absurd bad (by simp)
  | ⟨_ + 1, _⟩, ⟨_ + 1, _⟩, ⟨0, _⟩, _, bad => exact absurd bad (by simp)
  | ⟨_ + 1, _⟩, ⟨_ + 1, _⟩, ⟨_ + 1, _⟩, _, _ => exact rfl

end SegalGamma

open SegalGamma

/-- Smash a `d`-simplex of `Δ[1]` with a `d`-simplex of `N(Γᵒᵖ)`, vertex by vertex. -/
def smashSimplex {d : ℕ} (c : (Δ[1] : SSet.{0}) _⦋d⦌) (s : ComposableArrows SegalGamma d) :
    ComposableArrows SegalGamma d where
  obj i := smash (c i) (s.obj i)
  map {i j} r := smashMap (c i) (c j) (stdSimplex.monotone_apply c (leOfHom r)) (s.map r)
  map_id i := by
    simp only [s.map_id]
    exact smashMap_id _ _
  map_comp {i j k} p q := by
    simp only [s.map_comp]
    exact smashMap_comp _ _ _ _ _ _ _

/-- The map `Δ¹ × N(Γᵒᵖ) ⟶ N(Γᵒᵖ)` sending `(i, x)` to `⟨i⟩ ∧ x`; over each `x` it traces the
arrow `⟨0⟩ ⟶ x`. -/
def smashNerve :
    (Δ[1] : SSet.{0}) ⊗ nerve SegalGamma ⟶ nerve SegalGamma where
  app d := TypeCat.ofHom fun cs => smashSimplex cs.1 cs.2
  naturality d d' r := by
    ext cs
    rfl

theorem smashNerve_one {d : ℕ} (s : (nerve SegalGamma) _⦋d⦌) :
    smashNerve.app _
      (((const (stdSimplex.obj₀Equiv.symm 1) : nerve SegalGamma ⟶ Δ[1]).app _ s, s) :
        ((Δ[1] : SSet.{0}) ⊗ nerve SegalGamma) _⦋d⦌) = s := by
  rfl

theorem curry_evAt {S X : SSet.{0}} (p : Δ[1] ⊗ S ⟶ X) (v : (Δ[1] : SSet.{0}) _⦋0⦌) :
    curry p ≫ lift (const v) (𝟙 _) ≫ (ihom.ev Δ[1]).app X =
      lift (const v) (𝟙 _) ≫ p := by
  have factor : lift (const v) (curry p) = lift (const v) (𝟙 S) ≫ (Δ[1] ◁ curry p) := by
    rw [lift_whiskerLeft, Category.id_comp]
  rw [← Category.assoc, comp_lift, comp_const, Category.comp_id, factor, Category.assoc,
    ← uncurry_eq, uncurry_curry]

/-- Shorthand for the simplicial set `N(Γᵒᵖ)`. -/
abbrev GammaN : SSet.{0} :=
  nerve SegalGamma

/-- The vertex of `N(Γᵒᵖ)` given by the zero object `⟨0⟩`. -/
abbrev zV : GammaN _⦋0⦌ :=
  nerveEquiv.symm SegalGamma.zero

theorem isHomTerminal_zV : IsHomTerminal GammaN zV := fun v => by
  obtain ⟨s, rfl⟩ := nerveEquiv.symm.surjective v
  exact trivialFibration_homSpace_nerve s SegalGamma.zero

theorem lift_const_comp_uncurry_any {X S : SSet.{0}} (v : (Δ[1] : SSet.{0}) _⦋0⦌)
    (p : S ⟶ (ihom Δ[1]).obj X) :
    lift (const v) (𝟙 S) ≫ uncurry p =
      p ≫ lift (const v) (𝟙 _) ≫ (ihom.ev Δ[1]).app X := by
  rw [uncurry_eq]
  rw [← Category.assoc, ← Category.assoc]
  congr 1

theorem uncurry_app_const {S X : SSet.{0}} (p : S ⟶ (ihom Δ[1]).obj X)
    (v : (Δ[1] : SSet.{0}) _⦋0⦌) {d : SimplexCategoryᵒᵖ} (s : S.obj d) :
    (uncurry p).app d (((const v : S ⟶ Δ[1]).app d s, s) : (Δ[1] ⊗ S).obj d) =
      (p ≫ lift (const v) (𝟙 _) ≫ (ihom.ev Δ[1]).app X).app d s := by
  have maps := lift_const_comp_uncurry_any v p
  exact congrArg (fun q => q.app d s) maps

/-- An edge of `Δ[1]` is either degenerate at `0`, or the nondegenerate edge, or degenerate
at `1`. -/
theorem stdSimplex_one_edge_cases (c : (Δ[1] : SSet.{0}) _⦋1⦌) :
    c = (Δ[1] : SSet.{0}).map
        (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op (stdSimplex.obj₀Equiv.symm 0) ∨
      c = stdSimplex.objEquiv.symm (𝟙 ⦋1⦌) ∨
      c = (Δ[1] : SSet.{0}).map
        (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op (stdSimplex.obj₀Equiv.symm 1) := by
  have table : ∀ r : Fin 2 → Fin 2, Monotone r →
      r = ![0, 0] ∨ r = ![0, 1] ∨ r = ![1, 1] := by
    decide
  have byValues : ∀ a b : (Δ[1] : SSet.{0}) _⦋1⦌,
      ⇑(stdSimplex.objEquiv a).toOrderHom = ⇑(stdSimplex.objEquiv b).toOrderHom → a = b := by
    intro a b same
    exact stdSimplex.objEquiv.injective
      (SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ same))
  rcases table _ (stdSimplex.objEquiv c).toOrderHom.monotone with low | mid | high
  · refine Or.inl ?_
    exact byValues _ _ (low.trans (funext fun i => by fin_cases i <;> rfl))
  · refine Or.inr (Or.inl ?_)
    exact byValues _ _ (mid.trans (funext fun i => by fin_cases i <;> rfl))
  · refine Or.inr (Or.inr ?_)
    exact byValues _ _ (high.trans (funext fun i => by fin_cases i <;> rfl))

/-- If the face `δ₂` of a `2`-simplex of the nerve is degenerate, then its faces `δ₁` and `δ₀`
coincide. -/
theorem nerve_δ_one_eq_δ_zero {s : GammaN _⦋2⦌} {v : GammaN _⦋0⦌}
    (flat : GammaN.δ 2 s = GammaN.map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op v) :
    GammaN.δ 1 s = GammaN.δ 0 s := by
  obtain ⟨v₀, v₁, v₂, e, e', e'', tri, rfl⟩ := Edge.CompStruct.exists_of_simplex s
  have collapse : SimplexCategory.const ⦋1⦌ ⦋0⦌ 0 = SimplexCategory.σ 0 :=
    Subsingleton.elim _ _
  rw [tri.d₂, collapse] at flat
  replace flat : e.edge = (Edge.id v).edge := flat
  rw [tri.d₁, tri.d₀]
  have at₀ : v₀ = v := by rw [← e.src_eq, flat, Edge.src_eq]
  have at₁ : v₁ = v := by rw [← e.tgt_eq, flat, Edge.tgt_eq]
  subst at₀ at₁
  obtain rfl : e = Edge.id _ := Edge.ext flat
  have composite := nerve.homEquiv_comp tri
  rw [show nerve.homEquiv (Edge.id v₁) = 𝟙 _ from nerve.homEquiv_id v₁,
    Category.id_comp] at composite
  rw [nerve.homEquiv.injective composite]

/-- If the face `δ₀` of a `2`-simplex of the nerve is degenerate, then its faces `δ₁` and `δ₂`
coincide. -/
theorem nerve_δ_one_eq_δ_two {s : GammaN _⦋2⦌} {v : GammaN _⦋0⦌}
    (flat : GammaN.δ 0 s = GammaN.map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op v) :
    GammaN.δ 1 s = GammaN.δ 2 s := by
  obtain ⟨v₀, v₁, v₂, e, e', e'', tri, rfl⟩ := Edge.CompStruct.exists_of_simplex s
  have collapse : SimplexCategory.const ⦋1⦌ ⦋0⦌ 0 = SimplexCategory.σ 0 :=
    Subsingleton.elim _ _
  rw [tri.d₀, collapse] at flat
  replace flat : e'.edge = (Edge.id v).edge := flat
  rw [tri.d₁, tri.d₂]
  have at₁ : v₁ = v := by rw [← e'.src_eq, flat, Edge.src_eq]
  have at₂ : v₂ = v := by rw [← e'.tgt_eq, flat, Edge.tgt_eq]
  subst at₁ at₂
  obtain rfl : e' = Edge.id _ := Edge.ext flat
  have composite := nerve.homEquiv_comp tri
  rw [show nerve.homEquiv (Edge.id v₂) = 𝟙 _ from nerve.homEquiv_id v₂,
    Category.comp_id] at composite
  rw [nerve.homEquiv.injective composite]

/-- Restricting `uncurry p` to the vertex `j` of `Δ[1]` is the same as following `p` by evaluation
at `j`. -/
theorem lift_const_comp_uncurry {X S : SSet.{0}} (j : Fin 2) (p : S ⟶ (ihom Δ[1]).obj X) :
    lift (const (stdSimplex.obj₀Equiv.symm j)) (𝟙 S) ≫ uncurry p =
      p ≫ lift (const (stdSimplex.obj₀Equiv.symm j)) (𝟙 _) ≫ (ihom.ev Δ[1]).app X :=
  lift_const_comp_uncurry_any (stdSimplex.obj₀Equiv.symm j) p

/-- For a map into the mapping space from `x` to `y`, the uncurried homotopy is constant at `x` over
the vertex `0` and constant at `y` over the vertex `1`. -/
theorem lift_const_comp_uncurry_homSpace {X S : SSet.{0}} {x y : X _⦋0⦌}
    (f : S ⟶ homSpace X x y) :
    lift (const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 S) ≫ uncurry (f ≫ pullback.fst _ _) =
        (f ≫ pullback.snd _ _) ≫ const x ∧
      lift (const (stdSimplex.obj₀Equiv.symm 1)) (𝟙 S) ≫ uncurry (f ≫ pullback.fst _ _) =
        (f ≫ pullback.snd _ _) ≫ const y := by
  have atDom := f ≫= pullback.condition_assoc (fst X X)
  have atCod := f ≫= pullback.condition_assoc (snd X X)
  refine ⟨?_, ?_⟩
  · refine (lift_const_comp_uncurry 0 _).trans ((Category.assoc _ _ _).trans ?_)
    exact (congrArg (f ≫ pullback.fst _ _ ≫ ·) (lift_fst _ _).symm).trans (atDom.trans
      ((congrArg (f ≫ pullback.snd _ _ ≫ ·) (lift_fst _ _)).trans
        (Category.assoc _ _ _).symm))
  · refine (lift_const_comp_uncurry 1 _).trans ((Category.assoc _ _ _).trans ?_)
    exact (congrArg (f ≫ pullback.fst _ _ ≫ ·) (lift_snd _ _).symm).trans (atCod.trans
      ((congrArg (f ≫ pullback.snd _ _ ≫ ·) (lift_snd _ _)).trans
        (Category.assoc _ _ _).symm))

/-- A simplex of `Δ[1]` is determined by the underlying function on vertices. -/
theorem stdSimplex_one_ext {d : ℕ} {a b : (Δ[1] : SSet.{0}) _⦋d⦌}
    (same : ∀ j, (stdSimplex.objEquiv a).toOrderHom j = (stdSimplex.objEquiv b).toOrderHom j) :
    a = b := by
  refine stdSimplex.objEquiv.injective ?_
  exact SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext same))

/-- A map from `Δ[1] ⊗ S` to a path space `Map(a, b)` of the nerve always factors through the
projection to `S`. To see this, compare values on the edges `(t, z)` of `Δ[1] ⊗ (Δ[1] ⊗ S)`. For
constant `t` the value is degenerate at `a` or at `b`. For the nondegenerate `t`, two `2`-simplices
with one degenerate face each show that an endpoint of `z` determines the value; endpoints over the
same vertex of `S` are joined by an edge, and therefore give the same value. -/
theorem homSpace_nerve_forall_eq (a b : GammaN _⦋0⦌) (S : SSet.{0})
    (p : Δ[1] ⊗ S ⟶ homSpace GammaN a b) :
    p = snd _ _ ≫
      lift (const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 S) ≫ p := by
  apply pullback.hom_ext ?_ (IsTerminal.hom_ext stdSimplex.isTerminalObj₀ _ _)
  apply uncurry_injective
  have ends := lift_const_comp_uncurry_homSpace p
  refine Eq.trans ?_
    ((congrArg uncurry
      (((Category.assoc _ _ _).trans
        (congrArg (fun r => snd _ _ ≫ r) (Category.assoc _ _ _))).trans
          (Category.assoc _ _ _).symm)).trans (uncurry_natural_left _ _)).symm
  set H := uncurry (p ≫ pullback.fst _ _)
  let P := Δ[1] ⊗ S
  -- names for the two vertices and the three edges of `Δ[1]`
  let v₀ : (Δ[1] : SSet.{0}) _⦋0⦌ := stdSimplex.obj₀Equiv.symm 0
  let v₁ : (Δ[1] : SSet.{0}) _⦋0⦌ := stdSimplex.obj₀Equiv.symm 1
  let flat₀ : (Δ[1] : SSet.{0}) _⦋1⦌ :=
    (Δ[1] : SSet.{0}).map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op v₀
  let flat₁ : (Δ[1] : SSet.{0}) _⦋1⦌ :=
    (Δ[1] : SSet.{0}).map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op v₁
  let arr : (Δ[1] : SSet.{0}) _⦋1⦌ := stdSimplex.objEquiv.symm (𝟙 ⦋1⦌)
  -- `H` on edges, and the faces of `H` on triangles
  let val (t : (Δ[1] : SSet.{0}) _⦋1⦌) (z : P _⦋1⦌) : GammaN _⦋1⦌ :=
    H.app _ ((t, z) : (Δ[1] ⊗ P).obj (op ⦋1⦌))
  have face (i : Fin 3) (t : (Δ[1] : SSet.{0}) _⦋2⦌) (z : P _⦋2⦌) :
      GammaN.δ i (H.app _ ((t, z) : (Δ[1] ⊗ P).obj (op ⦋2⦌))) =
        val ((Δ[1] : SSet.{0}).δ i t) (P.δ i z) := (NatTrans.naturality_apply H _ _).symm
  have val₀ (z : P _⦋1⦌) :
      val flat₀ z = GammaN.map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op a :=
    congrArg (fun r => r.app _ z) ends.1
  have val₁ (z : P _⦋1⦌) :
      val flat₁ z = GammaN.map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op b :=
    congrArg (fun r => r.app _ z) ends.2
  -- over the nondegenerate edge, the source of `z` determines the value
  have onSource (z : P _⦋1⦌) : val arr z = val arr (P.σ 0 (P.δ 1 z)) := by
    let tri : (Δ[1] : SSet.{0}) _⦋2⦌ := stdSimplex.objMk ⟨![0, 1, 1], by decide⟩
    obtain ⟨tri₀, tri₁, tri₂⟩ : (Δ[1] : SSet.{0}).δ 0 tri = flat₁ ∧
        (Δ[1] : SSet.{0}).δ 1 tri = arr ∧ (Δ[1] : SSet.{0}).δ 2 tri = arr := by
      refine ⟨stdSimplex_one_ext ?_, stdSimplex_one_ext ?_, stdSimplex_one_ext ?_⟩ <;>
        intro i <;> fin_cases i <;> rfl
    have collapse := nerve_δ_one_eq_δ_two (v := b) ((face 0 tri (P.σ 0 z)).trans
      ((congrArg₂ val tri₀ (δ_comp_σ_self_apply (S := P) 0 z)).trans (val₁ z)))
    have start := (congrArg₂ val tri₁ (δ_comp_σ_succ_apply (S := P) 0 z)).symm.trans
      (face 1 tri (P.σ 0 z)).symm
    exact start.trans (collapse.trans ((face 2 tri (P.σ 0 z)).trans
      (congrArg₂ val tri₂ (δ_comp_σ_of_gt_apply (S := P) (i := 1) (j := 0) (by decide) z))))
  -- and so does the target of `z`
  have onTarget (z : P _⦋1⦌) : val arr z = val arr (P.σ 0 (P.δ 0 z)) := by
    let tri : (Δ[1] : SSet.{0}) _⦋2⦌ := stdSimplex.objMk ⟨![0, 0, 1], by decide⟩
    obtain ⟨tri₀, tri₁, tri₂⟩ : (Δ[1] : SSet.{0}).δ 0 tri = arr ∧
        (Δ[1] : SSet.{0}).δ 1 tri = arr ∧ (Δ[1] : SSet.{0}).δ 2 tri = flat₀ := by
      refine ⟨stdSimplex_one_ext ?_, stdSimplex_one_ext ?_, stdSimplex_one_ext ?_⟩ <;>
        intro i <;> fin_cases i <;> rfl
    have collapse := nerve_δ_one_eq_δ_zero (v := a) ((face 2 tri (P.σ 1 z)).trans
      ((congrArg₂ val tri₂ (δ_comp_σ_succ_apply (S := P) 1 z)).trans (val₀ z)))
    have start := (congrArg₂ val tri₁ (δ_comp_σ_self_apply (S := P) 1 z)).symm.trans
      (face 1 tri (P.σ 1 z)).symm
    exact start.trans (collapse.trans ((face 0 tri (P.σ 1 z)).trans
      (congrArg₂ val tri₀ (δ_comp_σ_of_le_apply (S := P) (i := 0) (j := 0) (by decide) z))))
  -- so the value is the same for both vertices of the inner interval
  have slide (o : (Δ[1] : SSet.{0}) _⦋0⦌) (w : S _⦋0⦌) :
      val arr (P.σ 0 ((o, w) : P _⦋0⦌)) = val arr (P.σ 0 ((v₀, w) : P _⦋0⦌)) := by
    obtain ⟨c, src, tgt⟩ : ∃ c : (Δ[1] : SSet.{0}) _⦋1⦌,
        (Δ[1] : SSet.{0}).δ 1 c = v₀ ∧ (Δ[1] : SSet.{0}).δ 0 c = o := by
      obtain ⟨j, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective o
      fin_cases j
      · exact ⟨flat₀, stdSimplex.obj₀Equiv.injective rfl, stdSimplex.obj₀Equiv.injective rfl⟩
      · exact ⟨arr, stdSimplex.obj₀Equiv.injective rfl, stdSimplex.obj₀Equiv.injective rfl⟩
    have atTarget : val arr ((c, S.σ 0 w) : P _⦋1⦌) = val arr (P.σ 0 ((o, w) : P _⦋0⦌)) :=
      (onTarget _).trans (congrArg (fun z => val arr (P.σ 0 z))
        (Prod.ext tgt (δ_comp_σ_self_apply (S := S) 0 w)))
    have atSource : val arr ((c, S.σ 0 w) : P _⦋1⦌) = val arr (P.σ 0 ((v₀, w) : P _⦋0⦌)) :=
      (onSource _).trans (congrArg (fun z => val arr (P.σ 0 z))
        (Prod.ext src (δ_comp_σ_succ_apply (S := S) 0 w)))
    exact atTarget.symm.trans atSource
  refine nerve_hom_ext _ _ ?_
  rintro ⟨t, c, w⟩
  change val t (c, w) = val t ((const v₀).app _ w, w)
  obtain rfl | rfl | rfl := stdSimplex_one_edge_cases t
  · exact (val₀ _).trans (val₀ _).symm
  · have left := (onSource ((c, w) : P _⦋1⦌)).trans
      (slide ((Δ[1] : SSet.{0}).δ 1 c) (S.δ 1 w))
    have right := (onSource (((const v₀).app _ w, w) : P _⦋1⦌)).trans
      (slide ((Δ[1] : SSet.{0}).δ 1 ((const v₀).app _ w)) (S.δ 1 w))
    exact left.trans right.symm
  · exact (val₁ _).trans (val₁ _).symm

/-- Two points, as a discrete simplicial set. -/
abbrev twoPts : SSet.{0} :=
  (Functor.const SimplexCategoryᵒᵖ).obj (Fin 2)

/-- The two endpoints of `Δ[1]`, as a map from `twoPts`. -/
def twoPtsι : twoPts ⟶ Δ[1] where
  app d := TypeCat.ofHom fun j => stdSimplex.objEquiv.symm (SimplexCategory.const d.unop ⦋1⦌ j)
  naturality _ _ r := by ext j; rfl

instance : Mono twoPtsι := by
  have levelwise (d : SimplexCategoryᵒᵖ) : Mono (twoPtsι.app d) := by
    refine (mono_iff_injective _).2 fun j k same => ?_
    have first := congrArg (fun c => (stdSimplex.objEquiv c).toOrderHom 0) same
    exact first
  exact NatTrans.mono_of_mono_app _

/-- The map out of `twoPts` with values the vertices `v` and `w`. -/
def twoPtsMap {S : SSet.{0}} (v w : S _⦋0⦌) :
    twoPts ⟶ S where
  app d := TypeCat.ofHom fun j => S.map (SimplexCategory.const d.unop ⦋0⦌ 0).op (![v, w] j)
  naturality _ _ r := by
    ext j
    change S.map _ _ = S.map r (S.map _ _)
    rw [← Functor.map_comp_apply]
    rfl

/-- A simplicial set `S` has at most one vertex if `S ⟶ Δ[0]` is a trivial fibration and all maps
`Δ[1] ⊗ T ⟶ S` are constant in the direction of `Δ[1]`. -/
theorem vertex_eq_of_forall_eq {S : SSet.{0}}
    (rigid : ∀ (T : SSet.{0}) (r : Δ[1] ⊗ T ⟶ S),
      r = snd _ _ ≫
        lift (const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 T) ≫ r)
    (triv : trivialFibrations (toUnit S)) (v w : S _⦋0⦌) : v = w := by
  have lifting := triv twoPtsι (MorphismProperty.monomorphisms.infer_property _)
  have square : CommSq (twoPtsMap v w) twoPtsι (toUnit S) (toUnit Δ[1]) :=
    CommSq.mk (CartesianMonoidalCategory.toUnit_unique _ _)
  have atPt (o : (Δ[1] : SSet.{0}) _⦋0⦌) :
      (const o : (Δ[0] : SSet.{0}) ⟶ Δ[1]).app (op ⦋0⦌) pt = o :=
    const_app_zero _ _
  -- the lift is a path from `v` to `w`, and it does not move
  have still (c : (Δ[1] : SSet.{0}) _⦋0⦌) :
      square.lift.app _ c = square.lift.app _ (stdSimplex.obj₀Equiv.symm 0) := by
    have moved := congrArg (fun r => r.app _ ((c, pt) : (Δ[1] ⊗ Δ[0] : SSet.{0}) _⦋0⦌))
      (rigid Δ[0] (fst _ _ ≫ square.lift))
    exact moved.trans
      (congrArg (square.lift.app _) (atPt (stdSimplex.obj₀Equiv.symm 0)))
  have valv : (twoPtsMap v w).app (op ⦋0⦌) (0 : Fin 2) = v := map_zero_self v _
  have valw : (twoPtsMap v w).app (op ⦋0⦌) (1 : Fin 2) = w := map_zero_self w _
  have endv := (congrArg (fun r => r.app (op ⦋0⦌) (0 : Fin 2)) square.fac_left).trans valv
  have endw := (congrArg (fun r => r.app (op ⦋0⦌) (1 : Fin 2)) square.fac_left).trans valw
  exact endv.symm.trans ((still _).trans ((still _).symm.trans endw))

/-- The point of the path space `Map_{N(Γᵒᵖ)}(s, t)` given by a morphism `m : s ⟶ t`. -/
def hsPoint {s t : SegalGamma} (m : s ⟶ t) :
    Δ[0] ⟶ homSpace GammaN (nerveEquiv.symm s) (nerveEquiv.symm t) :=
  pullback.lift
    (curry (fst _ _ ≫ SSet.yonedaEquiv.symm (ComposableArrows.mk₁ m)))
    (𝟙 _) (by
      apply CartesianMonoidalCategory.hom_ext
      · simp only [Category.assoc, Category.id_comp, lift_fst, curry_evAt,
          lift_fst_assoc, const_comp]
        refine congrArg const (ComposableArrows.ext₀ ?_)
        exact rfl
      · simp only [Category.assoc, Category.id_comp, lift_snd, curry_evAt,
          lift_fst_assoc, const_comp]
        refine congrArg const (ComposableArrows.ext₀ ?_)
        exact rfl)

theorem hsPoint_fst {s t : SegalGamma} (m : s ⟶ t) :
    hsPoint m ≫ pullback.fst _ _ =
      curry (fst _ _ ≫ SSet.yonedaEquiv.symm (ComposableArrows.mk₁ m : GammaN _⦋1⦌)) := by
  exact pullback.lift_fst _ _ _

theorem yonedaEquiv_symm_app_edge01 (c : GammaN _⦋1⦌) :
    (SSet.yonedaEquiv.symm c).app _ edge01 = c := by
  rw [edge01, ← SSet.yonedaEquiv_comp, Category.id_comp]
  exact Equiv.apply_symm_apply _ _

theorem hsPoint_injective {s t : SegalGamma} {m m' : s ⟶ t}
    (same : hsPoint m = hsPoint m') : m = m' := by
  have maps := congrArg
    (fun r : Δ[0] ⟶ homSpace GammaN (nerveEquiv.symm s) (nerveEquiv.symm t) =>
      uncurry (r ≫ pullback.fst _ _)) same
  simp only [hsPoint_fst, uncurry_curry] at maps
  have edges := congrArg (fun r => r.app (op ⦋1⦌)
    ((edge01, degEdge pt) : (Δ[1] ⊗ Δ[0] : SSet.{0}) _⦋1⦌)) maps
  change
    ((SSet.yonedaEquiv (X := GammaN) (n := ⦋1⦌)).symm
        (ComposableArrows.mk₁ m)).app _ edge01 =
      ((SSet.yonedaEquiv (X := GammaN) (n := ⦋1⦌)).symm
        (ComposableArrows.mk₁ m')).app _ edge01 at edges
  have arrows : (ComposableArrows.mk₁ m : GammaN _⦋1⦌) = ComposableArrows.mk₁ m' :=
    (yonedaEquiv_symm_app_edge01 _).symm.trans (edges.trans (yonedaEquiv_symm_app_edge01 _))
  have homs := Functor.congr_hom arrows (homOfLE (show (0 : Fin 2) ≤ 1 by decide))
  simp only [ComposableArrows.mk₁_map, ComposableArrows.Mk₁.map] at homs
  change m = eqToHom (rfl : s = s) ≫ m' ≫ eqToHom (rfl : t = t) at homs
  simpa using homs

/-- The only final vertex of `N(Γᵒᵖ)` is `⟨0⟩`: when `n ≥ 1`, the object `⟨n⟩` has two different
endomorphisms, the identity and the zero map. -/
theorem eq_zV_of_isHomTerminal {v : GammaN _⦋0⦌}
    (last : IsHomTerminal GammaN v) : v = zV := by
  obtain ⟨s, rfl⟩ := nerveEquiv.symm.surjective v
  have idZero := hsPoint_injective <| SSet.yonedaEquiv.injective <|
    vertex_eq_of_forall_eq (homSpace_nerve_forall_eq _ _)
      (last (nerveEquiv.symm s))
      (SSet.yonedaEquiv (hsPoint (𝟙 s)))
      (SSet.yonedaEquiv (hsPoint (toZero s ≫ fromZero s)))
  have card0 : s.card = 0 := by
    by_contra pos
    have atOne := congrArg (fun r : s ⟶ s => (r.toFun ⟨1, by omega⟩).val) idZero
    change (1 : ℕ) = ((0 : Fin (s.card + 1)) : ℕ) at atOne
    simp at atOne
  obtain ⟨k⟩ := s
  simp only at card0
  subst card0
  rfl

/-- The adjunction between a 1-morphism and a strict inverse of it. -/
def adjOfInverse {K : Type*} [Bicategory K] {x y : K}
    (p : x ⟶ y) (q : y ⟶ x)
    (hpq : p ≫ q = 𝟙 x) (hqp : q ≫ p = 𝟙 y) :
    Bicategory.Adjunction p q :=
  let Q := Bicategory.Equivalence.mkOfAdjointifyCounit (eqToIso hpq.symm) (eqToIso hqp)
  ⟨Q.unit.hom, Q.counit.hom, Q.left_triangle_hom, Q.right_triangle_hom⟩

section NerveTwoCells

variable {C D E : Type u}
variable [Category.{u} C] [Category.{u} D] [Category.{u} E]

/-- The simplex of `Fun(N C, N D)` that corresponds to a chain of natural transformations between
functors `C ⥤ D`. -/
def funSHomSimplex {d : SimplexCategoryᵒᵖ}
    (s : (nerve (C ⥤ D)).obj d) : (sHom (nerve C) (nerve D)).obj d where
  app c r := ↾fun t => ((SimplexCategory.toCat.map r.unop).toFunctor.prod' t) ⋙
    Functor.uncurry.obj s
  naturality r c := by ext t; rfl

/-- The canonical map `N(C ⥤ D) ⟶ Fun(N C, N D)`. -/
def funToSHom :
    nerve (C ⥤ D) ⟶ sHom (nerve C) (nerve D) where
  app d := ↾fun s => funSHomSimplex s
  naturality c d r := by ext s; rfl

/-- The object of `QCat` given by the nerve of `A`. -/
abbrev nerveQ (A : Type u) [Category.{u} A] : QCat.{u} :=
  ⟨nerve A, inferInstance⟩

/-- The nerve of a functor `K`, as a 1-cell of `QCat`. -/
abbrev nerveQMap (K : C ⥤ D) :
    nerveQ C ⟶ nerveQ D :=
  ObjectProperty.homMk (nerveMap K)

/-- The vertex of `Fun(K, L)` that corresponds to a 1-cell `K ⟶ L` of `QCat`. -/
abbrev qVertex {K L : QCat.{u}} (p : K ⟶ L) :
    (sHom K.obj L.obj) _⦋0⦌ :=
  (CatEnrichedOrdinary.homEquiv p).as.as

/-- The vertex of `N(C ⥤ D)` given by a functor `K` goes under `funToSHom` to the vertex of
`N K`. -/
theorem funToSHom_vertex (K : C ⥤ D) :
    (funToSHom (C := C) (D := D)).app (op ⦋0⦌) (nerveEquiv.symm K) =
      qVertex (nerveQMap K) := by
  apply Functor.functorHom_ext
  intro c r
  ext t
  show _ = t ⋙ K
  refine CategoryTheory.Functor.ext (fun _ => rfl) (fun _ _ _ => ?_)
  change (((SimplexCategory.toCat.map r.unop).toFunctor.prod' t) ⋙
    Functor.uncurry.obj ((Functor.const (Fin 1)).obj K)).map _ = _
  refine (Category.id_comp _).trans ?rest
  exact (Category.comp_id _).symm.trans (Category.id_comp _).symm

/-- The edge of `Fun(N C, N D)` from `N K` to `N L` given by a natural transformation
`K ⟶ L`. -/
def natTransEdge {K L : C ⥤ D} (t : K ⟶ L) :
    SSet.Edge (qVertex (nerveQMap K)) (qVertex (nerveQMap L)) :=
  ((nerve.edgeMk t).map funToSHom).ofEq
    (funToSHom_vertex K) (funToSHom_vertex L)

/-- 1-cells between two fixed objects of `QCat` form a category. -/
local instance homCategoryQCatNerve (K L : QCat.{u}) :
    Category (K ⟶ L) :=
  Bicategory.homCategory K L

/-- A natural transformation `K ⟶ L`, as a 2-cell of `QCat` from `N K` to `N L`. -/
def natTransCell {K L : C ⥤ D} (t : K ⟶ L) :
    nerveQMap K ⟶ nerveQMap L :=
  CatEnrichedOrdinary.Hom.mk
    (Truncated.HomotopyCategory.homMk (natTransEdge t).toTruncated)

open Truncated in
/-- Two edges `c` and `c'` with the same underlying simplex have the same class in the homotopy
category, once their endpoints are identified by `eqToHom`s. -/
theorem eqToHom_homMk_eqToHom {S : SSet.{u}} {v v' w w' : S _⦋0⦌}
    (c : Edge (X := (truncation 2).obj S) v v')
    (c' : Edge (X := (truncation 2).obj S) w w')
    (same : c.edge = c'.edge)
    (src : HomotopyCategory.mk (V := (truncation 2).obj S) w = HomotopyCategory.mk v)
    (tgt : HomotopyCategory.mk (V := (truncation 2).obj S) v' = HomotopyCategory.mk w') :
    eqToHom src ≫ HomotopyCategory.homMk c ≫ eqToHom tgt =
      HomotopyCategory.homMk c' := by
  obtain rfl : v' = w' := c.tgt_eq.symm.trans ((congrArg _ same).trans c'.tgt_eq)
  obtain rfl : w = v := c'.src_eq.symm.trans ((congrArg _ same.symm).trans c.src_eq)
  obtain rfl : c = c' := by
    cases c
    cases c'
    cases same
    rfl
  simp

/-- The 2-cell attached to an identity transformation is an identity. -/
theorem natTransCell_id (K : C ⥤ D) :
    natTransCell (𝟙 K) = 𝟙 (nerveQMap K) := by
  apply CatEnrichedOrdinary.Hom.ext
  refine (congrArg Truncated.HomotopyCategory.homMk
    (SSet.Edge.ext ?_)).trans (Truncated.HomotopyCategory.homMk_id _)
  change (funToSHom (C := C) (D := D)).app (op ⦋1⦌) (nerve.edgeMk (𝟙 K)).edge =
    (sHom _ _).σ 0 (qVertex (nerveQMap K))
  rw [nerve.edgeMk_id, ← funToSHom_vertex]
  rfl

/-- The 2-cell of a vertical composite is the composite of the 2-cells. -/
theorem natTransCell_comp {K L M : C ⥤ D} (s : K ⟶ L) (t : L ⟶ M) :
    natTransCell s ≫ natTransCell t = natTransCell (s ≫ t) := by
  obtain ⟨filler⟩ := (nerve.nonempty_compStruct_iff s t (s ≫ t)).2 rfl
  apply CatEnrichedOrdinary.Hom.ext
  -- push the 2-simplex that exhibits the composite forward along `funToSHom`
  refine Truncated.HomotopyCategory.homMk_comp_homMk
    { simplex := funToSHom.app _ filler.simplex
      d₂ := congrArg (fun c => funToSHom.app _ c) filler.d₂
      d₀ := congrArg (fun c => funToSHom.app _ c) filler.d₀
      d₁ := congrArg (fun c => funToSHom.app _ c) filler.d₁ }

/-- Whiskering a 2-cell on the left by `N K` amounts to whiskering the transformation by `K`. -/
theorem whiskerLeft_natTransCell (K : C ⥤ D) {L L' : D ⥤ E} (t : L ⟶ L') :
    Bicategory.whiskerLeft (nerveQMap K) (natTransCell t) =
      natTransCell (Functor.whiskerLeft K t) := by
  have moved := nerveMap_app_mk₁ ((Functor.whiskeringLeft C D E).obj K) t
  apply CatEnrichedOrdinary.Hom.ext
  refine eqToHom_homMk_eqToHom _ _ ?edges _ _
  change (sHomComp _ _ _).app _ ((sHom _ _).σ 0 (qVertex (nerveQMap K)),
      (funToSHom (C := D) (D := E)).app (op ⦋1⦌) (ComposableArrows.mk₁ t : (nerve (D ⥤ E)) _⦋1⦌)) =
    (funToSHom (C := C) (D := E)).app (op ⦋1⦌) (ComposableArrows.mk₁
      (Functor.whiskerLeft K t) : (nerve (C ⥤ E)) _⦋1⦌)
  refine Eq.trans ?_ (congrArg
    (fun c => (funToSHom (C := C) (D := E)).app (op ⦋1⦌) c) moved)
  rfl

/-- Whiskering a 2-cell on the right by `N K` amounts to whiskering the transformation by `K`. -/
theorem natTransCell_whiskerRight {L L' : C ⥤ D} (t : L ⟶ L') (K : D ⥤ E) :
    Bicategory.whiskerRight (natTransCell t) (nerveQMap K) =
      natTransCell (Functor.whiskerRight t K) := by
  have moved := nerveMap_app_mk₁ ((Functor.whiskeringRight C D E).obj K) t
  apply CatEnrichedOrdinary.Hom.ext
  refine eqToHom_homMk_eqToHom _ _ ?edges _ _
  change (sHomComp _ _ _).app _
      ((funToSHom (C := C) (D := D)).app (op ⦋1⦌) (ComposableArrows.mk₁ t : (nerve (C ⥤ D)) _⦋1⦌),
        (sHom _ _).σ 0 (qVertex (nerveQMap K))) =
    (funToSHom (C := C) (D := E)).app (op ⦋1⦌) (ComposableArrows.mk₁
      (Functor.whiskerRight t K) : (nerve (C ⥤ E)) _⦋1⦌)
  refine Eq.trans ?_ (congrArg
    (fun c => (funToSHom (C := C) (D := E)).app (op ⦋1⦌) c) moved)
  apply Functor.functorHom_ext
  intro c r
  ext s
  change ((SimplexCategory.toCat.map r.unop).toFunctor.prod' s ⋙
      Functor.uncurry.obj (ComposableArrows.mk₁ t)) ⋙ K =
    (SimplexCategory.toCat.map r.unop).toFunctor.prod' s ⋙
      Functor.uncurry.obj (ComposableArrows.mk₁ t ⋙ (Functor.whiskeringRight C D E).obj K)
  refine CategoryTheory.Functor.ext (fun _ => rfl) (fun _ _ _ => ?_)
  simp only [eqToHom_refl, Category.comp_id, Category.id_comp, Functor.comp_map]
  exact K.map_comp _ _

/-- The nerve sends an adjunction `K ⊣ L` of categories to an adjunction `N K ⊣ N L` in the
homotopy 2-category `SSet.QCat`. The unit and the counit are the 2-cells of those of `K ⊣ L`, and
the triangle identities follow from the compatibility of `natTransCell` with identities,
composition and whiskering. -/
def nerveQCatAdjunction {K : C ⥤ D} {L : D ⥤ C} (ad : K ⊣ L) :
    Bicategory.Adjunction (nerveQMap K) (nerveQMap L) where
  unit := natTransCell ad.unit
  counit := natTransCell ad.counit
  left_triangle := by
    have zigzag : Functor.whiskerRight ad.unit K ≫ Functor.whiskerLeft K ad.counit = 𝟙 K :=
      NatTrans.ext (funext fun x => ad.left_triangle_components x)
    have onUnit := natTransCell_whiskerRight ad.unit K
    have onCounit := whiskerLeft_natTransCell K ad.counit
    dsimp only [bicategoricalComp, Bicategory.leftZigzag]
    erw [onUnit, onCounit]
    change natTransCell _ ≫ 𝟙 _ ≫
      natTransCell _ = 𝟙 _ ≫ 𝟙 _
    rw [Category.id_comp, Category.id_comp]
    rw [natTransCell_comp]
    erw [zigzag]
    exact natTransCell_id K
  right_triangle := by
    have zigzag : Functor.whiskerLeft L ad.unit ≫ Functor.whiskerRight ad.counit L = 𝟙 L :=
      NatTrans.ext (funext fun y => ad.right_triangle_components y)
    have onCounit := natTransCell_whiskerRight ad.counit L
    have onUnit := whiskerLeft_natTransCell L ad.unit
    dsimp only [bicategoricalComp, Bicategory.rightZigzag]
    erw [onCounit, onUnit]
    change natTransCell _ ≫ 𝟙 _ ≫
      natTransCell _ = 𝟙 _ ≫ 𝟙 _
    rw [Category.id_comp, Category.id_comp]
    rw [natTransCell_comp]
    erw [zigzag]
    exact natTransCell_id L

end NerveTwoCells

section NerveClosed

section General
variable {V : Type*} {W : Type*} [Category V] [Category W]
  [CartesianMonoidalCategory V] [CartesianMonoidalCategory W]
  [MonoidalClosed V] [MonoidalClosed W]
  (G : V ⥤ W) [PreservesLimitsOfShape (Discrete WalkingPair) G]
  [MonoidalClosedFunctor G]

/-- The evaluation `G a × G(b^a) ⟶ G b` induced by a functor `G` that preserves binary
products. -/
def expEv (a b : V) :
    G.obj a ⊗ G.obj ((ihom a).obj b) ⟶ G.obj b :=
  inv (prodComparison G a ((ihom a).obj b)) ≫ G.map ((ihom.ev a).app b)

omit [MonoidalClosed W] [MonoidalClosedFunctor G] in
theorem prodComparison_expEv (a b : V) :
    CartesianMonoidalCategory.prodComparison G a ((ihom a).obj b) ≫ expEv G a b =
      G.map ((ihom.ev a).app b) := by
  unfold expEv
  exact IsIso.hom_inv_id_assoc _ _

theorem bijective_whisker_expEv (a b : V) (T : W) :
    Function.Bijective
      (fun u : T ⟶ G.obj ((ihom a).obj b) => (G.obj a ◁ u) ≫ expEv G a b) := by
  rw [expEv]
  rw [← uncurry_expComparison]
  have twoSteps : (fun u : T ⟶ G.obj ((ihom a).obj b) =>
      (G.obj a ◁ u) ≫ uncurry ((expComparison G a).natTrans.app b)) =
      (fun w => uncurry w) ∘ (fun u => u ≫ (expComparison G a).natTrans.app b) := by
    funext u
    exact (uncurry_natural_left _ _).symm
  rw [twoSteps]
  refine Function.Bijective.comp ?transpose ?compare
  · refine ⟨fun w w' same => ?_, fun w => ⟨curry w, uncurry_curry w⟩⟩
    simpa using congrArg curry same
  · exact (asIso ((expComparison G a).natTrans.app b)).homToEquiv.bijective
end General

instance :
    MonoidalClosedFunctor nerveFunctor.{0, 0} :=
  cartesianClosedFunctorOfLeftAdjointPreservesBinaryProducts
    nerveFunctor nerveAdjunction

instance preservesPairNerve :
    PreservesLimitsOfShape (Discrete WalkingPair) nerveFunctor.{0, 0} :=
  inferInstance

instance (c d : Cat.{0, 0}) :
    IsIso (CartesianMonoidalCategory.prodComparison nerveFunctor.{0, 0} c d) :=
  inferInstance

section FullSub

variable {J : Type} [SmallCategory J] (Q : ObjectProperty J)

theorem lift_congr {d : ℕ} {s t : Fin (d + 1) ⥤ J} (same : s = t) (hs ht) :
    Q.lift s hs = Q.lift t ht := by
  subst same
  rfl

/-- A map into `N J` that sends each vertex to an object satisfying `Q` factors through the nerve
of the full subcategory given by `Q`. -/
def nerveFullLift {S : SSet.{0}} (p : S ⟶ nerve J)
    (hp : ∀ v : S _⦋0⦌, Q ((p.app _ v).obj 0)) :
    S ⟶ nerve Q.FullSubcategory where
  app d := ↾fun s => Q.lift (p.app d s) fun j => by
    have atj := hp (S.map (SimplexCategory.const ⦋0⦌ d.unop j).op s)
    rw [NatTrans.naturality_apply] at atj
    exact atj
  naturality _ _ r := by
    ext s
    exact lift_congr Q (NatTrans.naturality_apply p r s) _ _

theorem nerveFullLift_ι {S : SSet.{0}} (p : S ⟶ nerve J) (hp) :
    nerveFullLift Q p hp ≫ nerveMap Q.ι = p :=
  rfl

theorem nerveFullLift_comp {S T : SSet.{0}} (q : T ⟶ S) (p : S ⟶ nerve J) (hp) :
    q ≫ nerveFullLift Q p hp =
      nerveFullLift Q (q ≫ p) (fun v => hp (q.app _ v)) :=
  rfl

theorem nerveFullLift_congr {S : SSet.{0}} {p q : S ⟶ nerve J} (same : p = q) (hp hq) :
    nerveFullLift Q p hp = nerveFullLift Q q hq := by
  subst same
  rfl

theorem nerveFullLift_self :
    nerveFullLift Q (nerveMap Q.ι) (fun v => (v.obj 0).2) = 𝟙 _ :=
  rfl

end FullSub

theorem nerveEquiv_symm_obj {J : Type} [SmallCategory J] (v : (nerve J) _⦋0⦌) :
    nerveEquiv.symm (v.obj 0) = v :=
  nerveEquiv.symm_apply_apply v

end NerveClosed

section Grid

variable (I : Type) [Preorder I] (Q : Type) [SmallCategory Q]

/-- Evaluation as a map `N I × N(I ⥤ Q) ⟶ N Q`. -/
def evNK : nerve I ⊗ nerve (I ⥤ Q) ⟶ nerve Q :=
  expEv nerveFunctor (Cat.of I) (Cat.of Q)

/-- The canonical isomorphism from `N(I ⥤ Q)` to `Fun(N I, N Q)`, as a map. -/
def homK : nerve (I ⥤ Q) ⟶ (ihom (nerve I)).obj (nerve Q) :=
  curry (evNK I Q)

instance : IsIso (homK I Q) := by
  have bij (T : SSet.{0}) :
      Function.Bijective (fun u : T ⟶ nerve (I ⥤ Q) => u ≫ homK I Q) := by
    have twoSteps : (fun u : T ⟶ nerve (I ⥤ Q) => u ≫ homK I Q) =
        (fun w => curry w) ∘ (fun u : T ⟶ nerve (I ⥤ Q) => (nerve I ◁ u) ≫ evNK I Q) := by
      funext u
      simp only [homK, Function.comp_apply]
      rw [← curry_natural_left]
    rw [twoSteps]
    refine Function.Bijective.comp ?_
      (bijective_whisker_expEv nerveFunctor (Cat.of I) (Cat.of Q) T)
    refine ⟨fun w w' same => ?_, fun w => ⟨uncurry w, curry_uncurry w⟩⟩
    simpa using congrArg uncurry same
  apply isIso_of_yoneda_map_bijective; exact bij

theorem mapIdCompAppK (p q : I ⥤ Q) (t : p ⟶ q) (i : I) :
    p.map (𝟙 i) ≫ t.app i = t.app i := by
  rw [p.map_id, Category.id_comp]

/-- The vertex of `N K` given by an element of `K`. -/
abbrev kv {K : Type} [Preorder K] (i : K) : (nerve K) _⦋0⦌ :=
  nerveEquiv.symm i

/-- Evaluation of functors, as a morphism of the cartesian closed category `Cat`. -/
def evCatK : Cat.of I ⊗ Cat.of (I ⥤ Q) ⟶ Cat.of Q :=
  (ihom.ev (Cat.of I)).app (Cat.of Q)

theorem catEvK (i : I) :
    lift ((Functor.const (I ⥤ Q)).obj i).toCatHom (𝟙 (Cat.of (I ⥤ Q))) ≫
      evCatK I Q = ((evaluation I Q).obj i).toCatHom := by
  apply Cat.Hom.ext
  refine CategoryTheory.Functor.ext (fun p => rfl) (fun p q t => ?_)
  simp only [Cat.Hom.comp_map]
  change _ = 𝟙 _ ≫ t.app _ ≫ 𝟙 _
  rw [Category.id_comp]
  rw [Category.comp_id]
  dsimp [evCatK, Cat.closed]
  change (p : I ⥤ Q).map (𝟙 i) ≫ t.app i = t.app i
  exact mapIdCompAppK I Q p q t i

theorem nerveMap_constK (i : I) :
    nerveMap ((Functor.const (I ⥤ Q)).obj i) = const (kv i) :=
  (thinNerve I).sep _ _ fun _ => nerve_ext fun _ => rfl

theorem lift_const_evNK (i : I) :
    lift (const (kv i)) (𝟙 _) ≫ evNK I Q = nerveMap ((evaluation I Q).obj i) := by
  -- inserting `i` in the first factor is already possible in `Cat`
  have insert_eq : lift (const (kv i)) (𝟙 (nerve (I ⥤ Q))) = nerveFunctor.map
        (lift ((Functor.const (I ⥤ Q)).obj i).toCatHom (𝟙 (Cat.of (I ⥤ Q)))) ≫
        CartesianMonoidalCategory.prodComparison nerveFunctor.{0, 0} (Cat.of I)
          (Cat.of (I ⥤ Q)) := by
    refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
    · have image := nerveFunctor.{0, 0}.map_comp
        (lift ((Functor.const (I ⥤ Q)).obj i).toCatHom (𝟙 (Cat.of (I ⥤ Q))))
        (fst (Cat.of I) (Cat.of (I ⥤ Q)))
      have proj := lift_fst ((Functor.const (I ⥤ Q)).obj i).toCatHom (𝟙 (Cat.of (I ⥤ Q)))
      have comparison := CartesianMonoidalCategory.prodComparison_fst nerveFunctor.{0, 0}
        (Cat.of I) (Cat.of (I ⥤ Q))
      rw [proj] at image
      refine (lift_fst _ _).trans ((nerveMap_constK I Q i).symm.trans ?_)
      exact image.trans
        ((congrArg (_ ≫ ·) comparison.symm).trans (Category.assoc _ _ _).symm)
    · have image := nerveFunctor.{0, 0}.map_comp
        (lift ((Functor.const (I ⥤ Q)).obj i).toCatHom (𝟙 (Cat.of (I ⥤ Q))))
        (snd (Cat.of I) (Cat.of (I ⥤ Q)))
      have proj := lift_snd ((Functor.const (I ⥤ Q)).obj i).toCatHom (𝟙 (Cat.of (I ⥤ Q)))
      have comparison := CartesianMonoidalCategory.prodComparison_snd nerveFunctor.{0, 0}
        (Cat.of I) (Cat.of (I ⥤ Q))
      rw [proj, CategoryTheory.Functor.map_id] at image
      refine (lift_snd _ _).trans ?_
      exact image.trans
        ((congrArg (_ ≫ ·) comparison.symm).trans (Category.assoc _ _ _).symm)
  rw [insert_eq]
  exact (Category.assoc _ _ _).trans
    ((congrArg (_ ≫ ·) (prodComparison_expEv nerveFunctor (Cat.of I) (Cat.of Q))).trans
      ((Functor.map_comp _ _ _).symm.trans
        (congrArg nerveFunctor.map (catEvK I Q i))))

theorem curry_evalAt {R S T : SSet.{0}} (p : T ⊗ R ⟶ S) (v : T _⦋0⦌) :
    curry p ≫ evalAt S v = lift (const v) (𝟙 _) ≫ p := by
  have apart : lift (const v) (curry p) = lift (const v) (𝟙 R) ≫ (T ◁ curry p) := by
    rw [lift_whiskerLeft, Category.id_comp]
  rw [evalAt, ← Category.assoc, comp_lift, comp_const, Category.comp_id, apart,
    Category.assoc, ← uncurry_eq, uncurry_curry]

theorem homK_evalAt (i : I) :
    homK I Q ≫ evalAt (nerve Q) (kv i) = nerveMap ((evaluation I Q).obj i) :=
  (curry_evalAt (evNK I Q) (kv i)).trans (lift_const_evNK I Q i)

theorem homK_pre {I' : Type} [Preorder I'] (r : I' ⥤ I) :
    homK I Q ≫ (pre (nerveMap r)).app (nerve Q) =
      nerveMap ((Functor.whiskeringLeft I' I Q).obj r) ≫ homK I' Q := by
  -- first compare the two evaluations in `Cat`
  have inCat : (r.toCatHom ▷ Cat.of (I ⥤ Q)) ≫ evCatK I Q =
      (Cat.of I' ◁ ((Functor.whiskeringLeft I' I Q).obj r).toCatHom) ≫ evCatK I' Q := by
    apply Cat.Hom.ext
    refine CategoryTheory.Functor.ext (fun p => rfl) (fun p q t => ?_)
    simp only [Cat.Hom.comp_map]
    change _ = 𝟙 _ ≫ _ ≫ 𝟙 _
    refine Eq.symm ?_
    exact (Category.id_comp _).trans (Category.comp_id _)
  have viaSource := prodComparison_inv_natural_whiskerRight_assoc nerveFunctor.{0, 0}
    (r.toCatHom : Cat.of I' ⟶ Cat.of I) (B := Cat.of (I ⥤ Q)) (nerveFunctor.map (evCatK I Q))
  have viaFunctors := prodComparison_inv_natural_whiskerLeft_assoc nerveFunctor.{0, 0}
    (A := Cat.of I')
    (((Functor.whiskeringLeft I' I Q).obj r).toCatHom : Cat.of (I ⥤ Q) ⟶ Cat.of (I' ⥤ Q))
    (nerveFunctor.map (evCatK I' Q))
  apply uncurry_injective
  rw [uncurry_pre_app, uncurry_natural_left,
    homK, homK, uncurry_curry, uncurry_curry,
    evNK, evNK, expEv, expEv]
  refine (viaSource.symm.trans ?_).trans viaFunctors
  rw [← Functor.map_comp, ← Functor.map_comp, inCat]

end Grid

section Fibre

variable {K K' : Type}
variable [Preorder K] [Preorder K']
variable {D : Type} [SmallCategory D]

/-- An object of a small category, seen as a vertex of its nerve. -/
abbrev cv {E : Type} [SmallCategory E] (a : E) : (nerve E) _⦋0⦌ :=
  nerveEquiv.symm a

/-- A morphism of a small category, seen as an edge of its nerve. -/
abbrev ce {E : Type} [SmallCategory E] {a b : E} (m : a ⟶ b) :
    (nerve E) _⦋1⦌ :=
  ComposableArrows.mk₁ m

/-- A functor `p : K ⥤ D`, seen as a vertex of `Fun(N K, N D)`. -/
abbrev fv (p : K ⥤ D) : ((ihom (nerve K)).obj (nerve D)) _⦋0⦌ :=
  (homK K D).app _ (cv p)

theorem vtx_nerve {E : Type} [SmallCategory E] {d : ℕ}
    (s : (nerve E) _⦋d⦌) (j : Fin (d + 1)) :
    vtx s j = cv (s.obj j) :=
  nerveEquiv.injective rfl

theorem homK_inv_app {d : SimplexCategoryᵒᵖ}
    (s : ((ihom (nerve K)).obj (nerve D)).obj d) :
    (homK K D).app d ((inv (homK K D)).app d s) = s :=
  congrArg (fun u => u.app d s) (IsIso.inv_hom_id (homK K D))

theorem homK_app_injective (d : SimplexCategoryᵒᵖ) :
    Function.Injective ((homK K D).app d) := by
  intro s t same
  have back (w : (nerve (K ⥤ D)).obj d) :
      (inv (homK K D)).app d ((homK K D).app d w) = w :=
    congrArg (fun u => u.app d w) (IsIso.hom_inv_id (homK K D))
  rw [← back s, same, back t]

theorem pre_homK_app (r : K' ⥤ K) {d : SimplexCategoryᵒᵖ}
    (s : (nerve (K ⥤ D)).obj d) :
    ((pre (nerveMap r)).app (nerve D)).app d ((homK K D).app d s) =
      (homK K' D).app d ((nerveMap ((Functor.whiskeringLeft K' K D).obj r)).app d s) := by
  have restrict := homK_pre K D r
  exact congrArg (fun u => u.app d s) restrict

theorem mk₁_inj {E : Type} [SmallCategory E] {a b : E} {m m' : a ⟶ b}
    (same : ComposableArrows.mk₁ m = ComposableArrows.mk₁ m') : m = m' :=
  eq_of_heq (congr_arg_heq ComposableArrows.hom same)

theorem nerve_map_cv {E : Type} [SmallCategory E] (r : ⦋1⦌ ⟶ ⦋0⦌) (a : E) :
    (nerve E).map r.op (cv a) = ce (𝟙 a) := by
  have unique := Pos.hom_zero_eq r.op (SimplexCategory.σ 0).op
  rw [unique]
  exact nerve.σ_zero_nerveEquiv_symm a

theorem nerveMap_cv {E E' : Type} [SmallCategory E] [SmallCategory E']
    (p : E ⥤ E') (a : E) :
    (nerveMap p).app _ (cv a) = cv (p.obj a) := by
  exact nerveEquiv.injective rfl

theorem vtx_homK_mk₁ {p q : K ⥤ D} (t : p ⟶ q) :
    vtx ((homK K D).app _ (ce t)) 0 = fv p ∧
      vtx ((homK K D).app _ (ce t)) 1 = fv q := by
  rw [← vtx_app, ← vtx_app]
  rw [vtx_nerve, vtx_nerve]
  constructor <;> rfl

theorem pre_homK_mk₁ (r : K' ⥤ K) {p q : K ⥤ D} (t : p ⟶ q) :
    ((pre (nerveMap r)).app (nerve D)).app _ ((homK K D).app _ (ce t)) =
      (homK K' D).app _ (ce (Functor.whiskerLeft r t)) := by
  refine (pre_homK_app r (ce t)).trans ?_
  rw [nerveMap_app_mk₁]
  rfl

theorem map_pre_fv (r : K' ⥤ K) (c : ⦋1⦌ ⟶ ⦋0⦌) (p : K ⥤ D) :
    ((ihom (nerve K')).obj (nerve D)).map c.op
        (((pre (nerveMap r)).app (nerve D)).app _ (fv p)) =
      (homK K' D).app _ (ce (𝟙 (r ⋙ p))) := by
  rw [fv, pre_homK_app]
  rw [← NatTrans.naturality_apply (homK K' D), ← NatTrans.naturality_apply (nerveMap _),
    nerve_map_cv, nerveMap_app_mk₁]
  congr 2

theorem pre_fv (r : K' ⥤ K) (p : K ⥤ D) :
    ((pre (nerveMap r)).app (nerve D)).app _ (fv p) = fv (r ⋙ p) := by
  refine (pre_homK_app r (cv p)).trans ?_
  rw [nerveMap_cv]
  rfl

end Fibre

theorem isZero_segalZero : IsZero SegalGamma.zero := by
  constructor
  · exact fun _ => ⟨inferInstance⟩
  · exact fun _ => ⟨inferInstance⟩

section Spectrification

/-- The poset `ℤ × ℤ` indexing grids, lifted to `Type`. -/
abbrev ZZ : Type :=
  ULift.{0} (ℤ × ℤ)

theorem zz_le {x y : ZZ} :
    x ≤ y ↔ x.down.1 ≤ y.down.1 ∧ x.down.2 ≤ y.down.2 :=
  Iff.rfl

variable {D : Type}
variable [SmallCategory D]

theorem gridValue_fvZ (p : ZZ ⥤ D) (x : ℤ × ℤ) :
    gridValue (nerve D) (fv p) x = cv (p.obj ⟨x⟩) := by
  change (homK ZZ D ≫ evalAt (nerve D) (kv (⟨x⟩ : ZZ))).app _ (cv p) = _
  rw [homK_evalAt, nerveMap_cv]
  rfl

/-- A vertex of `Fun(N(ℤ × ℤ), N D)` is a prespectrum: its off-diagonal values are zero. -/
def PsVertex (w : ((ihom (nerve ZZ)).obj (nerve D)) _⦋0⦌) : Prop :=
  ∀ i j : ℤ, i ≠ j → IsZeroVertex (nerve D) (gridValue (nerve D) w (i, j))

theorem mem_ps_zero (w : ((ihom (nerve ZZ)).obj (nerve D)) _⦋0⦌) :
    w ∈ (prespectrumObjects (nerve D)).obj (op ⦋0⦌) ↔ PsVertex w := by
  show (∀ r : ⦋0⦌ ⟶ ⦋0⦌, _) ↔ _
  constructor
  · intro all
    simpa [map_zero_self, PsVertex] using all (𝟙 _)
  · intro hw r
    rw [map_zero_self]
    exact hw

/-- The property of a functor `ℤ × ℤ ⥤ D` of defining a prespectrum in `N D`. -/
def psProp : ObjectProperty (ZZ ⥤ D) := fun p => PsVertex (fv p)

/-- The comparison map `N(PSp D) ⟶ PSp(N D)`. -/
def psHom :
    nerve (psProp (D := D)).FullSubcategory ⟶
      (prespectrumObjects (nerve D) : SSet.{0}) :=
  Subcomplex.lift
    (nerveMap (psProp (D := D)).ι ≫ homK ZZ D)
    (by
      rintro d _ ⟨s, rfl⟩ r
      rw [← NatTrans.naturality_apply]
      have atVertex : (nerveMap (psProp (D := D)).ι ≫ homK ZZ D).app _
          ((nerve _).map r.op s) = fv ((((nerve _).map r.op s).obj 0).obj) :=
        congrArg ((homK ZZ D).app _)
          (ComposableArrows.ext₀ rfl)
      rw [atVertex]
      exact (((nerve _).map r.op s).obj 0).2)

/-- The comparison map in the other direction, `PSp(N D) ⟶ N(PSp D)`. -/
def psInv :
    (prespectrumObjects (nerve D) : SSet.{0}) ⟶
      nerve (psProp (D := D)).FullSubcategory :=
  nerveFullLift psProp ((prespectrumObjects (nerve D)).ι ≫ inv (homK ZZ D)) fun w => by
    have back : (homK ZZ D).app _
        (((prespectrumObjects (nerve D)).ι ≫ inv (homK ZZ D)).app _ w) = w.1 := by
      rw [← NatTrans.comp_app_apply, Category.assoc, IsIso.inv_hom_id, Category.comp_id]
      rfl
    have vert :=
      nerveEquiv_symm_obj (((prespectrumObjects (nerve D)).ι ≫ inv (homK ZZ D)).app _ w)
    have total :
        fv ((((prespectrumObjects (nerve D)).ι ≫ inv (homK ZZ D)).app _ w).obj 0) = w.1 :=
      (congrArg ((homK ZZ D).app _) vert).trans back
    show PsVertex _
    rw [total]
    exact (mem_ps_zero _).1 w.2

theorem psHom_ι :
    psHom (D := D) ≫ (prespectrumObjects (nerve D)).ι =
      nerveMap (psProp (D := D)).ι ≫ homK ZZ D :=
  rfl

/-- The nerve of `PSp D` is isomorphic to `PSp(N D)`. -/
def psIso :
    nerve (psProp (D := D)).FullSubcategory ≅
      (prespectrumObjects (nerve D) : SSet.{0}) where
  hom := psHom
  inv := psInv
  hom_inv_id := by
    have through : psHom (D := D) ≫ (prespectrumObjects (nerve D)).ι ≫ inv (homK ZZ D) =
        nerveMap (psProp (D := D)).ι := by
      rw [← Category.assoc, psHom_ι,
        Category.assoc, IsIso.hom_inv_id, Category.comp_id]
    rw [psInv, nerveFullLift_comp]
    exact (nerveFullLift_congr _ through _ (fun w => (w.obj 0).2)).trans
      (nerveFullLift_self _)
  inv_hom_id := by
    refine (cancel_mono (prespectrumObjects (nerve D)).ι).1 ?_
    rw [Category.assoc, psHom_ι, ← Category.assoc, psInv, nerveFullLift_ι, Category.assoc,
      IsIso.inv_hom_id, Category.comp_id, Category.id_comp]

end Spectrification

theorem isZero_of_isHomTerminal_gamma (a : SegalGamma)
    (ha : IsHomTerminal GammaN (cv a)) :
    IsZero a := by
  have isPoint : a = SegalGamma.zero :=
    nerveEquiv.symm.injective (eq_zV_of_isHomTerminal ha)
  rw [isPoint]
  exact isZero_segalZero

section ShiftedSuspension

variable {D : Type}
variable [SmallCategory D]

theorem comp_eq_of_isZero {x y o o' : D} (ho : IsZero o) (ho' : IsZero o')
    (p : x ⟶ o) (q : o ⟶ y) (p' : x ⟶ o') (q' : o' ⟶ y) :
    p ≫ q = p' ≫ q' := by
  have into : p' = p ≫ ho.to_ o' := ho'.eq_of_tgt _ _
  have out : q = ho.to_ o' ≫ q' := ho.eq_of_src _ _
  rw [into, out, Category.assoc]

/-- Horns in `PSp(N D)` fill, because `psIso` identifies it with the nerve of `PSp D`. -/
instance quasicategory_psNerve :
    (prespectrumObjects (nerve D) : SSet.{0}).Quasicategory where
  hornFilling' _ _ horn h0 hn := by
    obtain ⟨s, hs⟩ := Quasicategory.hornFilling' (horn ≫ (psIso (D := D)).inv) h0 hn
    refine ⟨s ≫ (psIso (D := D)).hom, ?_⟩
    rw [← Category.assoc, ← hs, Category.assoc, Iso.inv_hom_id, Category.comp_id]

variable {o : D} (ho : IsZero o) (k : ℤ)

/-- The point of the grid with both coordinates `k`. -/
abbrev diag (k : ℤ) : ZZ := ⟨(k, k)⟩

/-- The value of `Σ̃^{∞-k} a` at `x`: this is `a` if `x = (k, k)`, and `o` otherwise. -/
@[nolint unusedArguments]
def sigO (_ho : IsZero o) (k : ℤ) (a : D) (x : ZZ) : D :=
  if x = diag k then a else o

theorem sigO_pos {a : D} {x : ZZ} (hx : x = diag k) : sigO ho k a x = a :=
  if_pos hx

theorem isZero_sigO {a : D} {x : ZZ} (hx : x ≠ diag k) : IsZero (sigO ho k a x) := by
  have value : sigO ho k a x = o := if_neg hx
  rw [value]
  exact ho

/-- The transition maps of `Σ̃^{∞-k} a`: the identity of `a` on `(k, k)`, and the zero map as soon
as one end is another point. -/
def sigM (a : D) {x y : ZZ} (_r : x ⟶ y) : sigO ho k a x ⟶ sigO ho k a y :=
  if hx : x = diag k then
    if hy : y = diag k then
      eqToHom ((sigO_pos ho k hx).trans (sigO_pos ho k hy).symm)
    else (isZero_sigO ho k hy).from_ _
  else (isZero_sigO ho k hx).to_ _

/-- `Σ̃^{∞-k} a` as a functor `ℤ × ℤ ⥤ D`. -/
def sigF (a : D) : ZZ ⥤ D where
  obj := sigO ho k a
  map r := sigM ho k a r
  map_id x := by
    rcases eq_or_ne x (diag k) with hx | hx
    · simp only [sigM, dif_pos hx, eqToHom_refl]
    · exact (isZero_sigO ho k hx).eq_of_src _ _
  map_comp {x y w} r t := by
    rcases eq_or_ne x (diag k) with hx | hx
    · rcases eq_or_ne w (diag k) with hw | hw
      · have hy : y = diag k :=
          le_antisymm (hw ▸ leOfHom t) (hx ▸ leOfHom r)
        simp only [sigM, dif_pos hx, dif_pos hy, dif_pos hw, eqToHom_trans]
      · exact (isZero_sigO ho k hw).eq_of_tgt _ _
    · exact (isZero_sigO ho k hx).eq_of_src _ _

theorem sigF_ps (a : D) : psProp (sigF ho k a) := by
  intro i j hij
  have off : (⟨(i, j)⟩ : ZZ) ≠ diag k := by
    intro onDiag
    have coords := Prod.ext_iff.1 (congrArg ULift.down onDiag)
    exact hij (coords.1.trans coords.2.symm)
  rw [gridValue_fvZ]
  exact isZeroObj_nerve (isZero_sigO ho k off)

/-- `Σ̃^{∞-k} a` as an object of the full subcategory `PSp D`. -/
def sigObj (a : D) : (psProp (D := D)).FullSubcategory :=
  ⟨sigF ho k a, sigF_ps ho k a⟩

/-- The functor `Ω̃^{∞-k} : PSp D ⥤ D` taking a prespectrum to its value at `(k, k)`. -/
def omegaF :
    (psProp (D := D)).FullSubcategory ⥤ D :=
  (psProp (D := D)).ι ⋙ (evaluation ZZ D).obj (diag k)

/-- Given `m : a ⟶ T(k, k)`, the component at `x` of the induced map `Σ̃^{∞-k} a ⟶ T`: it is `m`
at `(k, k)` and zero at every other point. -/
def sigInvApp (a : D) (T : (psProp (D := D)).FullSubcategory)
    (m : a ⟶ T.obj.obj (diag k)) (x : ZZ) :
    sigO ho k a x ⟶ T.obj.obj x :=
  if hx : x = diag k then
    eqToHom (sigO_pos ho k hx) ≫ m ≫ eqToHom (congrArg T.obj.obj hx.symm)
  else (isZero_sigO ho k hx).to_ _

/-- If `y` is strictly above `(k, k)`, some point off the diagonal lies between the two. -/
theorem exists_offDiag {y : ZZ} (above : diag k ≤ y) (hy : y ≠ diag k) :
    ∃ w : ZZ, diag k ≤ w ∧ w ≤ y ∧ w.down.1 ≠ w.down.2 := by
  have coords := zz_le.1 above
  obtain ⟨h₁, h₂⟩ : k ≤ y.down.1 ∧ k ≤ y.down.2 := coords
  have notBoth : ¬ (y.down.1 = k ∧ y.down.2 = k) :=
    fun both => hy (ULift.ext _ _ (Prod.ext both.1 both.2))
  by_cases second : k < y.down.2
  · exact ⟨⟨(k, k + 1)⟩, zz_le.2 ⟨le_refl _, by simp⟩, zz_le.2 ⟨h₁, by simp only; omega⟩,
      by simp⟩
  · exact ⟨⟨(k + 1, k)⟩, zz_le.2 ⟨by simp, le_refl _⟩, zz_le.2 ⟨by simp only; omega, h₂⟩,
      by simp⟩

theorem psInv_omegaF :
    (psIso (D := D)).inv ≫ nerveMap (omegaF (D := D) k) =
      prespectrumEval (nerve D) k := by
  refine (cancel_epi (psIso (D := D)).hom).1 ?_
  rw [Iso.hom_inv_id_assoc]
  change _ = (psHom ≫ (prespectrumObjects (nerve D)).ι) ≫
    evalAt (nerve D) (kv (diag k))
  rw [psHom_ι, Category.assoc,
    homK_evalAt]
  rfl

variable (hfin : ∀ a : D, IsHomTerminal (nerve D) (cv a) → IsZero a)

include hfin

theorem isZero_ps {p : ZZ ⥤ D} (hp : psProp p) {x : ZZ}
    (off : x.down.1 ≠ x.down.2) :
    IsZero (p.obj x) := by
  have final := (hp x.down.1 x.down.2 off).2
  rw [gridValue_fvZ] at final
  exact hfin _ final

/-- The map of prespectra `Σ̃^{∞-k} a ⟶ T` induced by `m : a ⟶ T(k, k)`. -/
def sigInv (a : D) (T : (psProp (D := D)).FullSubcategory)
    (m : a ⟶ T.obj.obj (diag k)) :
    sigF ho k a ⟶ T.obj where
  app := sigInvApp ho k a T m
  naturality x y r := by
    by_cases hx : x = diag k
    · subst hx
      by_cases hy : y = diag k
      · subst hy
        have isId : r = 𝟙 _ := Subsingleton.elim _ _
        subst isId
        simp [sigF, sigM, sigInvApp]
      · -- the map of `T` passes through an off-diagonal value, which is zero
        obtain ⟨w, hkw, hwy, hw⟩ := exists_offDiag k (leOfHom r) hy
        have split : r = homOfLE hkw ≫ homOfLE hwy := Subsingleton.elim _ _
        rw [split, T.obj.map_comp]
        exact (comp_eq_of_isZero (isZero_sigO ho k hy) (isZero_ps hfin T.2 hw) _ _ _ _).trans
          (Category.assoc _ _ _)
    · exact (isZero_sigO ho k hx).eq_of_src _ _

/-- Maps `Σ̃^{∞-k} a ⟶ T` of prespectra correspond to maps `a ⟶ T(k, k)` in `D`. -/
def sigHomEquiv (a : D) (T : (psProp (D := D)).FullSubcategory) :
    (sigObj ho k a ⟶ T) ≃ (a ⟶ (omegaF k).obj T) where
  toFun t := eqToHom (sigO_pos ho k rfl).symm ≫ t.hom.app (diag k)
  invFun m := ObjectProperty.homMk (sigInv ho k hfin a T m)
  left_inv t := by
    refine ObjectProperty.hom_ext _ (NatTrans.ext (funext fun x => ?_))
    change sigInvApp ho k a T _ x = t.hom.app x
    by_cases hx : x = diag k
    · subst hx
      simp only [dif_pos, eqToHom_refl, sigInvApp]
      erw [Category.comp_id, eqToHom_trans_assoc,
        eqToHom_refl, Category.id_comp]
    · exact (isZero_sigO ho k hx).eq_of_src _ _
  right_inv m := by
    change eqToHom _ ≫ sigInvApp ho k a T m (diag k) = m
    simp only [sigInvApp, dif_pos, eqToHom_refl,
      eqToHom_trans_assoc, Category.id_comp]
    exact Category.comp_id m

theorem sigHomEquiv_nat (a : D) (T T' : (psProp (D := D)).FullSubcategory)
    (r : T ⟶ T') (t : sigObj ho k a ⟶ T) :
    sigHomEquiv ho k hfin a T' (t ≫ r) =
      sigHomEquiv ho k hfin a T t ≫ (omegaF k).map r := by
  change eqToHom _ ≫ (t ≫ r).hom.app (diag k) =
    (eqToHom _ ≫ t.hom.app (diag k)) ≫ r.hom.app (diag k)
  simp

/-- The adjunction `Σ̃^{∞-k} ⊣ Ω̃^{∞-k}` between `D` and `PSp D`, given by `sigHomEquiv`. -/
def sigAdj :
    Adjunction.leftAdjointOfEquiv (G := omegaF k) (sigHomEquiv ho k hfin)
      (sigHomEquiv_nat ho k hfin) ⊣ omegaF k := Adjunction.adjunctionOfEquivLeft _ _

/-- The adjunction `Σ̃^{∞-k} ⊣ Ω̃^{∞-k}` for the quasi-category `N(D)`, where `D` has a zero object
and every final vertex of `N(D)` is a zero object of `D`. It is obtained by applying the nerve to
`sigAdj` and composing with the isomorphism `psIso`. -/
def shiftedSuspensionNerve :
    ShiftedSuspensionAdjunction (nerve D) k where
  sigma :=
    nerveQMap (Adjunction.leftAdjointOfEquiv (G := omegaF k) (sigHomEquiv ho k hfin)
      (sigHomEquiv_nat ho k hfin)) ≫
        ObjectProperty.homMk (psIso (D := D)).hom
  adj := by
    have evalEq : (ObjectProperty.homMk (psIso (D := D)).inv :
        (⟨prespectrumObjects (nerve D), inferInstance⟩ : QCat.{0}) ⟶
          nerveQ _) ≫ nerveQMap (omegaF k) =
        ObjectProperty.homMk (prespectrumEval (nerve D) k) := by
      ext1
      exact psInv_omegaF k
    rw [← evalEq]
    exact (nerveQCatAdjunction (sigAdj ho k hfin)).comp
      (adjOfInverse _ _
        (by
          ext1
          exact (psIso (D := D)).hom_inv_id)
        (by
          ext1
          exact (psIso (D := D)).inv_hom_id))

end ShiftedSuspension

/-- The adjunction `Σ̃^{∞-0} ⊣ Ω̃^{∞-0}` for `N(Γᵒᵖ)`, with `Γᵒᵖ` Segal's category of the finite
pointed sets `⟨k⟩ = {0, …, k}`. This nerve is a pointed quasi-category whose only final vertex is
the zero object `⟨0⟩`. Under `PSp(N(Γᵒᵖ)) ≅ N(PSp Γᵒᵖ)`, the prespectrum `Σ̃^{∞-0} X` has value `X`
at `(0, 0)` and `⟨0⟩` at all other points, while `Ω̃^{∞-0} Y = Y(0, 0)`. The unit and counit come
from the `Cat` adjunction `(Σ̃^{∞-0} X ⟶ Y) ≃ (X ⟶ Y(0, 0))` by taking nerves of 2-cells.
See more: Groth, A short course on ∞-categories, p. 65, unnumbered (construction of Σ̃^{∞-n},
Ω̃^{∞-n}). -/
def shiftedSuspensionGamma :
    ShiftedSuspensionAdjunction GammaN 0 :=
  shiftedSuspensionNerve isZero_segalZero 0
    isZero_of_isHomTerminal_gamma

section Koszul

open Pretriangulated

variable {T : Type*} [Category* T]
variable [HasZeroObject T] [HasShift T ℤ] [Preadditive T]
variable [∀ m : ℤ, (shiftFunctor T m).Additive] [Pretriangulated T]
variable [HasCoproductsOfShape ℕ T]
variable (deg : ℕ → ℤ) (ξ : ∀ k, shiftFunctor T (deg k) ⟶ 𝟭 T) (A : T)

/-- The iterated quotients `A/(ξ₁, …, ξₙ)`, built recursively: start from `A`, and at each step
choose a cone of the action of `ξₙ` on the object already constructed. -/
def koszulStage (k : ℕ) : T :=
  Nat.rec (motive := fun _ => T) A
    (fun j B => (distinguished_cocone_triangle ((ξ j).app B)).choose) k

/-- The map from one stage to the next, `A/(ξ_{<k}) ⟶ A/(ξ_{≤k})`, given by the chosen cone. -/
def koszulToSucc (k : ℕ) :
    koszulStage deg ξ A k ⟶ koszulStage deg ξ A (k + 1) :=
  (distinguished_cocone_triangle
    ((ξ k).app (koszulStage deg ξ A k))).choose_spec.choose

/-- The endomorphism `1 - shift` of `∐ₖ A/(ξ_{<k})`, whose cone is the telescope. -/
def koszulTelescopeMap :
    ∐ koszulStage deg ξ A ⟶ ∐ koszulStage deg ξ A :=
  Limits.Sigma.desc fun j =>
    Limits.Sigma.ι (koszulStage deg ξ A) j -
      koszulToSucc deg ξ A j ≫ Limits.Sigma.ι (koszulStage deg ξ A) (j + 1)

/-- The Koszul quotient `A/(ξ₁, ξ₂, …)`, available in every pretriangulated category that has
countable coproducts. -/
def koszulQuotientOf : KoszulQuotient T deg ξ A where
  stage := koszulStage deg ξ A
  stageZero := Iso.refl _
  toSucc := koszulToSucc deg ξ A
  δ j := (distinguished_cocone_triangle
    ((ξ j).app (koszulStage deg ξ A j))).choose_spec.choose_spec.choose
  dist j := (distinguished_cocone_triangle
    ((ξ j).app (koszulStage deg ξ A j))).choose_spec.choose_spec.choose_spec
  colim := (distinguished_cocone_triangle (koszulTelescopeMap deg ξ A)).choose
  π := (distinguished_cocone_triangle (koszulTelescopeMap deg ξ A)).choose_spec.choose
  δColim := (distinguished_cocone_triangle
    (koszulTelescopeMap deg ξ A)).choose_spec.choose_spec.choose
  distColim := (distinguished_cocone_triangle
    (koszulTelescopeMap deg ξ A)).choose_spec.choose_spec.choose_spec

end Koszul

/-- `ℤ[x₀, x₁, …]`, the integral polynomial ring on variables indexed by `ℕ`. -/
abbrev PolyRing : Type :=
  MvPolynomial ℕ ℤ

/-- The category `Ch(R)` of `ℤ`-indexed cochain complexes of modules over `R = ℤ[x₀, x₁, …]`. -/
abbrev PolyCh : Type 1 :=
  CochainComplex (ModuleCat.{0} PolyRing) ℤ

/-- `K(R)`: complexes of `R`-modules with chain maps taken up to homotopy. -/
abbrev KPoly : Type 1 :=
  HomotopyCategory (ModuleCat.{0} PolyRing) (ComplexShape.up ℤ)

/-- The projection `Ch(R) → K(R)` sending a chain map to its homotopy class. -/
abbrev polyQ : PolyCh ⥤ KPoly :=
  HomotopyCategory.quotient _ _

/-- Coproducts of complexes are formed degreewise, i.e. evaluation in degree `p` carries
the coproduct cocone to a colimit cocone. -/
def polySigmaEvalIsColimit (K : ℕ → PolyCh) (p : ℤ) :
    IsColimit
      ((HomologicalComplex.eval _ _ p).mapCocone (colimit.cocone (Discrete.functor K))) :=
  isColimitOfPreserves _ <| colimit.isColimit _

/-- Glue the `(p, q)` components of maps given on the summands into one map out of the
degree `p` part of the coproduct. -/
def polySigmaHomotopyHom {K : ℕ → PolyCh} {L : PolyCh}
    (s : ∀ k, ∀ p q, (K k).X p ⟶ L.X q) (p q : ℤ) : (∐ K).X p ⟶ L.X q :=
  (polySigmaEvalIsColimit K p).desc ⟨L.X q, Discrete.natTrans fun k => s k.as p q⟩

theorem ι_polySigmaHomotopyHom {K : ℕ → PolyCh} {L : PolyCh}
    (s : ∀ k, ∀ p q, (K k).X p ⟶ L.X q) (p q : ℤ) (k : ℕ) :
    (Sigma.ι K k).f p ≫ polySigmaHomotopyHom s p q = s k p q := by
  exact (polySigmaEvalIsColimit K p).fac _ (Discrete.mk k)

theorem polySigma_hom_ext {K : ℕ → PolyCh}
    {B : ModuleCat.{0} PolyRing} {p : ℤ} {u v : (∐ K).X p ⟶ B}
    (same : ∀ k, (Sigma.ι K k).f p ≫ u = (Sigma.ι K k).f p ≫ v) : u = v := by
  refine (polySigmaEvalIsColimit K p).hom_ext ?_
  intro j
  exact same j.as

/-- Two maps out of a coproduct of complexes are homotopic as soon as their restrictions to every
summand are. -/
def polySigmaHomotopy {K : ℕ → PolyCh} {L : PolyCh} (u v : ∐ K ⟶ L)
    (s : ∀ k, Homotopy (Sigma.ι K k ≫ u) (Sigma.ι K k ≫ v)) :
    Homotopy u v where
  hom := polySigmaHomotopyHom fun k => (s k).hom
  zero p q hpq := by
    refine polySigma_hom_ext fun k => ?_
    rw [ι_polySigmaHomotopyHom, comp_zero]
    exact (s k).zero p q hpq
  comm p := by
    have up : (ComplexShape.up ℤ).Rel p (p + 1) := rfl
    have down : (ComplexShape.up ℤ).Rel (p - 1) p := sub_add_cancel p 1
    refine polySigma_hom_ext fun k => ?_
    have onSummand := (s k).comm p
    rw [dNext_eq _ up, prevD_eq _ down] at onSummand ⊢
    rw [HomologicalComplex.comp_f, HomologicalComplex.comp_f] at onSummand
    rw [onSummand, Preadditive.comp_add, Preadditive.comp_add]
    rw [← Category.assoc, HomologicalComplex.Hom.comm, Category.assoc]
    rw [ι_polySigmaHomotopyHom, reassoc_of% ι_polySigmaHomotopyHom]

/-- The quotient functor `Ch(R) → K(R)` takes the coproduct of a countable family of complexes to
a coproduct in `K(R)`. -/
def polySigmaIsColimit (K : ℕ → PolyCh) :
    IsColimit
      (Cofan.mk (polyQ.obj (∐ K)) fun k => polyQ.map (Sigma.ι K k) :
        Cofan fun k => (polyQ.obj (K k) : KPoly)) :=
  Cofan.IsColimit.mk _
    (fun t => polyQ.map (Sigma.desc fun j => (polyQ.map_surjective (t.inj j)).choose))
    (fun t j => by
      refine (polyQ.map_comp _ _).symm.trans ?_
      rw [Sigma.ι_desc]
      exact (polyQ.map_surjective (t.inj j)).choose_spec)
    (fun t r hr => by
      obtain ⟨ψ, rfl⟩ := polyQ.map_surjective r
      refine HomotopyCategory.eq_of_homotopy _ _
        (polySigmaHomotopy _ _ fun j => HomotopyCategory.homotopyOfEq _ _ ?_)
      rw [Sigma.ι_desc, (polyQ.map_surjective (t.inj j)).choose_spec, polyQ.map_comp]
      exact hr j)

instance (K : ℕ → KPoly) :
    HasColimit (Discrete.functor K) :=
  HasColimit.mk ⟨_, polySigmaIsColimit fun j => (K j).as⟩

instance :
    HasCoproductsOfShape ℕ KPoly :=
  ⟨fun G => hasColimit_of_iso (Discrete.natIsoFunctor (F := G))⟩

/-- The ring `R` as an object of `K(R)`: the complex `R[0]` concentrated in degree `0`. -/
def polyUnit : KPoly :=
  polyQ.obj <|
    (HomologicalComplex.single (ModuleCat.{0} PolyRing) (ComplexShape.up ℤ) 0).obj
      (ModuleCat.of PolyRing PolyRing)

/-- The action of the variable `xₖ ∈ π₀ R` on `K(R)`, as a natural transformation `Σ⁰ ⟶ 𝟭`:
identify `Σ⁰` with the identity functor, then multiply by `xₖ`. -/
def polyVar (k : ℕ) :
    shiftFunctor KPoly (0 : ℤ) ⟶ 𝟭 KPoly :=
  (shiftFunctorZero KPoly ℤ).hom ≫
    ((MvPolynomial.X k : PolyRing) • 𝟙 (𝟭 KPoly))

/-- For `R = ℤ[x₀, x₁, …]`, the Koszul quotient `R/(x₀, x₁, …)` by the regular sequence of all
variables, formed in the homotopy category `K(R)` of complexes of `R`-modules, which is the
algebraic analogue of `HR`-modules. Its stages are `R/(x₀, …, x_{n-1})`; they are linked by the
cofibre sequences `R/(x_{<n}) → R/(x_{<n}) → R/(x_{≤n})`, where the first map is multiplication by
`xₙ` and has degree `0`; the quotient itself is the telescope of the stages.
See more: Hill–Hopkins–Ravenel, On the nonexistence of elements of Kervaire invariant one, (2.37). -/
def koszulQuotientPoly :
    Pretriangulated.KoszulQuotient KPoly (fun _ => 0) polyVar polyUnit :=
  koszulQuotientOf _ _ _

end AlgebraicTopology.Spectrum.PowerOperation.Cyclic
end HT.Witnesses
