import Canon.AlgebraicTopology.Quasicategory.AlgebraicTheory
import Mathlib.AlgebraicTopology.Quasicategory.Nerve

universe u

noncomputable section

namespace TheoryTMWidening

open CategoryTheory MonoidalCategory CartesianMonoidalCategory
open MonoidalClosed Limits Simplicial Opposite
open SimplicialCategory SSet

def vtx {S : SSet.{u}} {m : ℕ} (x : S _⦋m⦌) (j : Fin (m + 1)) : S _⦋0⦌ :=
  S.map (SimplexCategory.const ⦋0⦌ ⦋m⦌ j).op x

theorem vtx_app {S T : SSet.{u}} (p : S ⟶ T) {m : ℕ} (x : S _⦋m⦌) (j : Fin (m + 1)) :
    p.app _ (vtx x j) = vtx (p.app _ x) j :=
  NatTrans.naturality_apply p (SimplexCategory.const ⦋0⦌ ⦋m⦌ j).op x

theorem vtx_map {S : SSet.{u}} {k m : ℕ} (θ : ⦋k⦌ ⟶ ⦋m⦌) (x : S _⦋m⦌) (j : Fin (k + 1)) :
    vtx (S.map θ.op x) j = vtx x (θ.toOrderHom j) := by
  unfold vtx
  simp only [← Functor.map_comp_apply, ← op_comp, SimplexCategory.const_comp]

theorem vtx_zero {S : SSet.{u}} (x : S _⦋0⦌) (j : Fin 1) : vtx x j = x := by
  obtain rfl : j = 0 := Subsingleton.elim j 0
  rw [vtx, SimplexCategory.const_eq_id, op_id, Functor.map_id_apply]

def degEdge {S : SSet.{u}} (v : S _⦋0⦌) : S _⦋1⦌ :=
  S.map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op v

theorem vtx_degEdge {S : SSet.{u}} (v : S _⦋0⦌) (j : Fin 2) :
    vtx (degEdge v) j = v := by
  unfold degEdge
  exact (vtx_map _ v j).trans (vtx_zero v _)

theorem yonedaEquiv_symm_app_vtx {S : SSet.{u}} {m : ℕ} (x : S _⦋m⦌) (j : Fin (m + 1)) :
    (yonedaEquiv.symm x).app _ (stdSimplex.obj₀Equiv.symm j) = vtx x j := rfl

def Sep (X : SSet.{u}) : Prop :=
  ∀ ⦃S : SSet.{u}⦄ (p q : S ⟶ X), (∀ v : S _⦋0⦌, p.app _ v = q.app _ v) → p = q

theorem Sep.ext {X : SSet.{u}} (hX : Sep X) {m : ℕ} {s t : X _⦋m⦌}
    (hst : ∀ j, vtx s j = vtx t j) : s = t := by
  have classify : yonedaEquiv.symm s = yonedaEquiv.symm t := by
    refine hX _ _ fun w => ?_
    rcases stdSimplex.obj₀Equiv.symm.surjective w with ⟨j, rfl⟩
    exact hst j
  exact yonedaEquiv.symm.injective classify

structure Thin (X : SSet.{u}) where
  R : X _⦋0⦌ → X _⦋0⦌ → Prop
  sep : Sep X
  rel (s : X _⦋1⦌) : R (vtx s 0) (vtx s 1)
  trans {p q r : X _⦋0⦌} : R p q → R q r → R p r
  lift {A : SSet.{u}} (χ : A _⦋0⦌ → X _⦋0⦌)
    (hχ : ∀ e : A _⦋1⦌, R (χ (vtx e 0)) (χ (vtx e 1))) : A ⟶ X
  lift_app {A : SSet.{u}} (χ : A _⦋0⦌ → X _⦋0⦌)
    (hχ : ∀ e : A _⦋1⦌, R (χ (vtx e 0)) (χ (vtx e 1))) (v : A _⦋0⦌) :
    (lift χ hχ).app _ v = χ v

theorem Thin.refl {X : SSet.{u}} (t : Thin X) (v : X _⦋0⦌) : t.R v v := by
  have loop := t.rel (degEdge v)
  rw [vtx_degEdge, vtx_degEdge] at loop
  exact loop

theorem Thin.rel_app {S X : SSet.{u}} (t : Thin X) (p : S ⟶ X) (s : S _⦋1⦌) :
    t.R (p.app _ (vtx s 0)) (p.app _ (vtx s 1)) := by
  rw [vtx_app, vtx_app]
  exact t.rel _

theorem nerve_vtx {L : Type u} [Preorder L] {m : ℕ} (x : (nerve L) _⦋m⦌) (j : Fin (m + 1)) :
    nerveEquiv (vtx x j) = x.obj j := rfl

theorem nerve_ext {L : Type u} [Preorder L] {m : ℕ} {s t : (nerve L) _⦋m⦌}
    (hobj : ∀ j, s.obj j = t.obj j) : s = t := by
  refine _root_.CategoryTheory.Functor.ext hobj ?_
  intro _ _ _
  exact Subsingleton.elim _ _

def nerveLiftApp {L : Type u} [Preorder L] {S : SSet.{u}} (χ : S _⦋0⦌ → L)
    (hχ : ∀ s : S _⦋1⦌, χ (vtx s 0) ≤ χ (vtx s 1)) (m : ℕ) (x : S _⦋m⦌) : (nerve L) _⦋m⦌ :=
  Monotone.functor (f := fun j : Fin (m + 1) => χ (vtx x j)) (fun a b hab => by
    have along := hχ (S.map (SimplexCategory.mkOfLe a b hab).op x)
    rw [vtx_map, vtx_map] at along
    exact along)

def thinNerve (L : Type u) [Preorder L] : Thin (nerve L) where
  R v w := nerveEquiv v ≤ nerveEquiv w
  sep S p q agree := by
    refine NatTrans.ext (funext fun k => ?_)
    refine ConcreteCategory.hom_ext _ _ fun x => ?_
    exact nerve_ext fun j => by
      rw [← nerve_vtx, ← nerve_vtx,
        ← vtx_app, ← vtx_app, agree]
  rel s := leOfHom (s.map (homOfLE (Fin.zero_le 1)))
  trans hpq hqr := le_trans hpq hqr
  lift {S} χ hχ :=
    { app k := ↾fun x => nerveLiftApp (fun v => nerveEquiv (χ v)) hχ k.unop.len x
      naturality := by
        rintro ⟨⟨a⟩⟩ ⟨⟨b⟩⟩ θ
        refine ConcreteCategory.hom_ext _ _ fun x => ?_
        exact nerve_ext fun j => by
          show nerveEquiv (χ (vtx (S.map θ.unop.op x) j)) = nerveEquiv (χ (vtx x _))
          rw [vtx_map]
          rfl }
  lift_app χ hχ v := by
    refine nerveEquiv.injective ?_
    show nerveEquiv (χ (vtx v 0)) = nerveEquiv (χ v)
    rw [vtx_zero]

abbrev pt : (Δ[0] : SSet.{u}) _⦋0⦌ :=
  stdSimplex.obj₀Equiv.symm 0

theorem eq_pt (v : (Δ[0] : SSet.{u}) _⦋0⦌) : v = pt := by
  refine stdSimplex.obj₀Equiv.injective ?_
  exact (Fin.fin_one_eq_zero _).trans (Fin.fin_one_eq_zero _).symm

theorem comp_app_apply {S T U : SSet.{u}} (p : S ⟶ T) (q : T ⟶ U)
    {k : SimplexCategoryᵒᵖ} (x : S.obj k) :
    (p ≫ q).app _ x = q.app _ (p.app _ x) := rfl

theorem const_app_zero {S T : SSet.{u}} (w : T _⦋0⦌) (v : S _⦋0⦌) :
    (const w : S ⟶ T).app _ v = w := by
  exact vtx_zero w 0

theorem yonedaEquiv_symm_app_zero {S : SSet.{u}} (v : S _⦋0⦌)
    (o : (Δ[0] : SSet.{u}) _⦋0⦌) : (yonedaEquiv.symm v).app _ o = v := by
  obtain rfl := eq_pt o
  exact (yonedaEquiv_symm_app_vtx v _).trans (vtx_zero v _)

theorem yonedaEquiv_symm_comp' {S T : SSet.{u}} {m : ℕ} (s : S _⦋m⦌) (p : S ⟶ T) :
    yonedaEquiv.symm s ≫ p = yonedaEquiv.symm (p.app _ s) := by
  refine yonedaEquiv.injective ?_
  rw [yonedaEquiv_comp, Equiv.apply_symm_apply, Equiv.apply_symm_apply]

def thinPoint :
    Thin (Δ[0] : SSet.{u}) where
  R _ _ := True
  sep _ p q _ := stdSimplex.isTerminalObj₀.hom_ext p q
  rel _ := trivial
  trans _ _ := trivial
  lift {S} _ _ := stdSimplex.isTerminalObj₀.from S
  lift_app χ _ v := (eq_pt _).trans (eq_pt (χ v)).symm

theorem pullback_cond_app {U V W : SSet.{u}} (p : U ⟶ W) (q : V ⟶ W)
    {k : SimplexCategoryᵒᵖ} (x : (pullback p q).obj k) :
    p.app _ ((pullback.fst p q).app _ x) = q.app _ ((pullback.snd p q).app _ x) := by
  have square := NatTrans.congr_app (pullback.condition (f := p) (g := q)) k
  exact ConcreteCategory.congr_hom square x

theorem pullback_ext' {U V W : SSet.{u}} {f : U ⟶ W} {g : V ⟶ W} {m : ℕ}
    {s t : (pullback f g) _⦋m⦌}
    (hfst : (pullback.fst f g).app _ s = (pullback.fst f g).app _ t)
    (hsnd : (pullback.snd f g).app _ s = (pullback.snd f g).app _ t) : s = t := by
  refine yonedaEquiv.symm.injective (pullback.hom_ext ?_ ?_)
  · rw [yonedaEquiv_symm_comp', yonedaEquiv_symm_comp', hfst]
  · rw [yonedaEquiv_symm_comp', yonedaEquiv_symm_comp', hsnd]

def pullbackVertex {U V W : SSet.{u}} {f : U ⟶ W} {g : V ⟶ W}
    (a : U _⦋0⦌) (b : V _⦋0⦌) (hab : f.app _ a = g.app _ b) :
    (pullback f g) _⦋0⦌ :=
  yonedaEquiv (pullback.lift (yonedaEquiv.symm a) (yonedaEquiv.symm b) (by
    rw [yonedaEquiv_symm_comp', hab, yonedaEquiv_symm_comp']))

theorem pullbackVertex_fst {U V W : SSet.{u}} {f : U ⟶ W} {g : V ⟶ W}
    (a : U _⦋0⦌) (b : V _⦋0⦌) (hab : f.app _ a = g.app _ b) :
    (pullback.fst f g).app _ (pullbackVertex a b hab) = a := by
  unfold pullbackVertex
  rw [← yonedaEquiv_comp, pullback.lift_fst, Equiv.apply_symm_apply]

theorem pullbackVertex_snd {U V W : SSet.{u}} {f : U ⟶ W} {g : V ⟶ W}
    (a : U _⦋0⦌) (b : V _⦋0⦌) (hab : f.app _ a = g.app _ b) :
    (pullback.snd f g).app _ (pullbackVertex a b hab) = b := by
  unfold pullbackVertex
  rw [← yonedaEquiv_comp, pullback.lift_snd, Equiv.apply_symm_apply]

def thinPullback {U V W : SSet.{u}} (p : U ⟶ W) (q : V ⟶ W)
    (tU : Thin U) (tV : Thin V) (hW : Sep W) : Thin (pullback p q) where
  R a b := tU.R ((pullback.fst p q).app _ a) ((pullback.fst p q).app _ b) ∧
    tV.R ((pullback.snd p q).app _ a) ((pullback.snd p q).app _ b)
  sep S i j agree := by
    refine pullback.hom_ext (tU.sep _ _ fun x => ?_) (tV.sep _ _ fun x => ?_)
    · simp only [comp_app_apply, agree]
    · simp only [comp_app_apply, agree]
  rel s := ⟨tU.rel_app (pullback.fst p q) s, tV.rel_app (pullback.snd p q) s⟩
  trans hab hbc := ⟨tU.trans hab.1 hbc.1, tV.trans hab.2 hbc.2⟩
  lift χ hχ := pullback.lift
    (tU.lift (fun x => (pullback.fst p q).app _ (χ x)) fun s => (hχ s).1)
    (tV.lift (fun x => (pullback.snd p q).app _ (χ x)) fun s => (hχ s).2)
    (hW _ _ fun x => by
      simp only [comp_app_apply, tU.lift_app, tV.lift_app, pullback_cond_app])
  lift_app χ hχ x := by
    refine pullback_ext' ?_ ?_
    · rw [← comp_app_apply, pullback.lift_fst, tU.lift_app]
    · rw [← comp_app_apply, pullback.lift_snd, tV.lift_app]

theorem sep_tensor {U V : SSet.{u}} (hU : Sep U) (hV : Sep V) : Sep (U ⊗ V) := by
  intro S p q agree
  refine CartesianMonoidalCategory.hom_ext _ _ (hU _ _ fun x => ?_) (hV _ _ fun x => ?_)
  · simp only [comp_app_apply, agree]
  · simp only [comp_app_apply, agree]

abbrev pair {J S : SSet.{u}} {m : ℕ} (j : J _⦋m⦌) (s : S _⦋m⦌) :
    (J ⊗ S) _⦋m⦌ :=
  (j, s)

theorem vtx_pair {J S : SSet.{u}} {m : ℕ} (j : J _⦋m⦌) (s : S _⦋m⦌)
    (i : Fin (m + 1)) :
    vtx (pair j s) i = pair (vtx j i) (vtx s i) := rfl

theorem whiskerLeft_app_pair {J S T : SSet.{u}} (p : S ⟶ T) {m : ℕ}
    (j : J _⦋m⦌) (s : S _⦋m⦌) :
    (J ◁ p).app _ (pair j s) = pair j (p.app _ s) := rfl

structure ExpData (M J N : SSet.{u}) where
  Φ {A : SSet.{u}} : (A ⟶ M) ≃ (J ⊗ A ⟶ N)
  nat {S T : SSet.{u}} (p : S ⟶ T) (q : T ⟶ M) : Φ (p ≫ q) = J ◁ p ≫ Φ q

namespace ExpData

variable {M J N : SSet.{u}} (D : ExpData M J N)

def ev (j : J _⦋0⦌) (m : M _⦋0⦌) : N _⦋0⦌ :=
  (D.Φ (yonedaEquiv.symm m)).app _ (pair j pt)

theorem Φ_app {S : SSet.{u}} (q : S ⟶ M) (j : J _⦋0⦌) (s : S _⦋0⦌) :
    (D.Φ q).app _ (pair j s) = D.ev j (q.app _ s) := by
  have classify : yonedaEquiv.symm (q.app _ s) = yonedaEquiv.symm s ≫ q :=
    (yonedaEquiv_symm_comp' s q).symm
  rw [ev, classify, D.nat, comp_app_apply, whiskerLeft_app_pair, yonedaEquiv_symm_app_zero]

theorem ext₀ (hN : Sep N) {m m' : M _⦋0⦌} (agree : ∀ j, D.ev j m = D.ev j m') :
    m = m' := by
  refine yonedaEquiv.symm.injective ?_
  refine D.Φ.injective ?_
  refine hN _ _ fun z => ?_
  rw [show z = pair z.1 z.2 from rfl, D.Φ_app, D.Φ_app,
    yonedaEquiv_symm_app_zero, yonedaEquiv_symm_app_zero, agree]

theorem rel_ev (t : Thin N) (m : M _⦋0⦌) (s : J _⦋1⦌) :
    t.R (D.ev (vtx s 0) m) (D.ev (vtx s 1) m) := by
  have step := t.rel_app (D.Φ (yonedaEquiv.symm m)) (pair s (degEdge pt))
  rw [vtx_pair, vtx_pair, vtx_degEdge, vtx_degEdge] at step
  exact step

def thin (t : Thin N) : Thin M where
  R a b := ∀ j, t.R (D.ev j a) (D.ev j b)
  sep S p q agree := by
    refine D.Φ.injective ?_
    refine t.sep _ _ fun z => ?_
    rw [show z = pair z.1 z.2 from rfl, D.Φ_app, D.Φ_app, agree]
  rel s j := by
    have step := t.rel_app (D.Φ (𝟙 M)) (pair (degEdge j) s)
    rw [vtx_pair, vtx_pair, vtx_degEdge, vtx_degEdge, D.Φ_app, D.Φ_app] at step
    exact step
  trans hab hbc j := t.trans (hab j) (hbc j)
  lift {S} χ hχ := D.Φ.symm (t.lift (fun z : (J ⊗ S) _⦋0⦌ => D.ev z.1 (χ z.2)) fun s =>
    t.trans (hχ s.2 (vtx s.1 0)) (D.rel_ev t (χ (vtx s.2 1)) s.1))
  lift_app χ hχ x := by
    refine D.ext₀ t.sep fun j => ?_
    rw [← D.Φ_app, Equiv.apply_symm_apply, t.lift_app]

def vert (p : J ⟶ N) : M _⦋0⦌ :=
  yonedaEquiv (D.Φ.symm (fst J Δ[0] ≫ p))

theorem ev_vert (p : J ⟶ N) (j : J _⦋0⦌) :
    D.ev j (D.vert p) = p.app _ j := by
  rw [ev, vert, Equiv.symm_apply_apply, Equiv.apply_symm_apply]
  rfl

end ExpData

def expIhom (J N : SSet.{u}) : ExpData ((ihom J).obj N) J N where
  Φ :=
    { toFun := uncurry
      invFun := curry
      left_inv := curry_uncurry
      right_inv := uncurry_curry }
  nat _ _ := uncurry_natural_left _ _

def expSHom (J N : SSet.{u}) : ExpData (sHom J N) J N where
  Φ {S} := (Functor.functorHomEquiv J N S).trans (Functor.homObjEquiv J N S)
  nat _ _ := rfl

theorem expIhom_ev {J N : SSet.{u}} (j : J _⦋0⦌) (m : ((ihom J).obj N) _⦋0⦌) :
    (expIhom J N).ev j m = ((ihom.ev J).app N).app _ (pair j m) := by
  unfold ExpData.ev
  show (uncurry (yonedaEquiv.symm m)).app _ (pair j pt) = _
  rw [uncurry_eq, comp_app_apply,
    whiskerLeft_app_pair, yonedaEquiv_symm_app_zero]

theorem lift_const_ev_app {J N : SSet.{u}} (j : J _⦋0⦌) (m : ((ihom J).obj N) _⦋0⦌) :
    (lift (const j) (𝟙 _) ≫ (ihom.ev J).app N).app _ m = (expIhom J N).ev j m := by
  refine Eq.trans ?_ (expIhom_ev j m).symm
  show ((ihom.ev J).app N).app _ (pair ((const j).app _ m) m) = _
  rw [const_app_zero]

def edgeMap {X : SSet.{u}} (t : Thin X) {a b : X _⦋0⦌} (hab : t.R a b) : Δ[1] ⟶ X :=
  t.lift (fun v => if stdSimplex.obj₀Equiv v = 0 then a else b) fun s => by
    have hmono : stdSimplex.obj₀Equiv (vtx s 0) ≤ stdSimplex.obj₀Equiv (vtx s 1) :=
      stdSimplex.monotone_apply s (Fin.zero_le 1)
    generalize stdSimplex.obj₀Equiv (vtx s 0) = i at *
    generalize stdSimplex.obj₀Equiv (vtx s 1) = j at *
    fin_cases i <;> fin_cases j <;> simp_all [t.refl]

theorem edgeMap_zero {X : SSet.{u}} (t : Thin X) {a b : X _⦋0⦌} (hab : t.R a b) :
    (edgeMap t hab).app _ (stdSimplex.obj₀Equiv.symm 0) = a := by
  unfold edgeMap
  rw [t.lift_app]
  simp only [Equiv.apply_symm_apply, if_pos]

theorem edgeMap_one {X : SSet.{u}} (t : Thin X) {a b : X _⦋0⦌} (hab : t.R a b) :
    (edgeMap t hab).app _ (stdSimplex.obj₀Equiv.symm 1) = b := by
  unfold edgeMap
  rw [t.lift_app]
  simp only [Equiv.apply_symm_apply]
  rfl

theorem isHomInitial_of_thin {X : SSet.{u}} (t : Thin X) (o : X _⦋0⦌)
    (least : ∀ v, t.R o v) : IsHomInitial X o := fun v => by
  let D := expIhom Δ[1] X
  let bdry : (ihom Δ[1]).obj X ⟶ X ⊗ X := lift
    (lift (const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 _) ≫ (ihom.ev Δ[1]).app X)
    (lift (const (stdSimplex.obj₀Equiv.symm 1)) (𝟙 _) ≫ (ihom.ev Δ[1]).app X)
  let corner : Δ[0] ⟶ X ⊗ X := lift (const o) (const v)
  change trivialFibrations (toUnit (pullback bdry corner))
  have bdry_app (m : ((ihom Δ[1]).obj X) _⦋0⦌) : bdry.app _ m =
      pair (D.ev (stdSimplex.obj₀Equiv.symm 0) m)
        (D.ev (stdSimplex.obj₀Equiv.symm 1) m) :=
    Prod.ext (lift_const_ev_app _ m)
      (lift_const_ev_app _ m)
  have corner_app (x : (Δ[0] : SSet.{u}) _⦋0⦌) : corner.app _ x = pair o v :=
    Prod.ext (const_app_zero (S := Δ[0]) o x) (const_app_zero (S := Δ[0]) v x)
  -- The mapping space is inhabited by the edge that `least` supplies.
  let arrow := edgeMap t (least v)
  have arrow_zero : D.ev (stdSimplex.obj₀Equiv.symm 0) (D.vert arrow) = o := by
    rw [D.ev_vert, edgeMap_zero]
  have arrow_one : D.ev (stdSimplex.obj₀Equiv.symm 1) (D.vert arrow) = v := by
    rw [D.ev_vert, edgeMap_one]
  let centre : (pullback bdry corner) _⦋0⦌ := pullbackVertex (D.vert arrow) pt (by
    rw [bdry_app, corner_app, arrow_zero, arrow_one])
  -- A vertex of the mapping space is pinned down by its two ends.
  have pinned (r : (pullback bdry corner) _⦋0⦌) :
      D.ev (stdSimplex.obj₀Equiv.symm 0) ((pullback.fst bdry corner).app _ r) = o ∧
        D.ev (stdSimplex.obj₀Equiv.symm 1) ((pullback.fst bdry corner).app _ r) = v := by
    have glue := pullback_cond_app bdry corner r
    rw [bdry_app, corner_app] at glue
    exact ⟨congrArg Prod.fst glue, congrArg Prod.snd glue⟩
  have collapse (r s : (pullback bdry corner) _⦋0⦌) : r = s := by
    refine pullback_ext' (D.ext₀ t.sep fun x => ?_) ((eq_pt _).trans (eq_pt _).symm)
    rcases stdSimplex.obj₀Equiv.symm.surjective x with ⟨i, rfl⟩
    fin_cases i
    · exact (pinned r).1.trans (pinned s).1.symm
    · exact (pinned r).2.trans (pinned s).2.symm
  have slim : Thin (pullback bdry corner) :=
    thinPullback _ _ (D.thin t) thinPoint
      (sep_tensor t.sep t.sep)
  have final : IsTerminal (pullback bdry corner) := IsTerminal.ofUniqueHom
    (fun S => slim.lift (fun _ => centre) fun _ => slim.refl _)
    fun S m => slim.sep _ _ fun x => collapse _ _
  have invertible : IsIso (toUnit (pullback bdry corner)) :=
    ⟨⟨final.from _, final.hom_ext _ _,
      CartesianMonoidalCategory.isTerminalTensorUnit.hom_ext _ _⟩⟩
  refine MorphismProperty.rlp_of_isIso _ _

theorem ExpData.ev_symm_app {M J N S : SSet.{u}} (D : ExpData M J N)
    (q : J ⊗ S ⟶ N) (j : J _⦋0⦌) (s : S _⦋0⦌) :
    D.ev j ((D.Φ.symm q).app _ s) = q.app _ (pair j s) := by
  rw [← D.Φ_app, Equiv.apply_symm_apply]

theorem expIhom_ev_map {J N N' : SSet.{u}} (f : N ⟶ N') (j : J _⦋0⦌)
    (m : ((ihom J).obj N) _⦋0⦌) :
    (expIhom J N').ev j (((ihom J).map f).app _ m) =
      f.app _ ((expIhom J N).ev j m) := by
  simp only [expIhom_ev]
  have square := NatTrans.congr_app (ihom.ev_naturality J f) (op ⦋0⦌)
  exact ConcreteCategory.congr_hom square (pair (S := (ihom J).obj N) j m)

theorem evS_evVertex (Y : SSet.{u}) (e : Fin 2) (m : (sHom Δ[1] Y) _⦋0⦌) :
    (expSHom Δ[0] Y).ev pt ((Y.evVertex e).app _ m) =
      (expSHom Δ[1] Y).ev (stdSimplex.obj₀Equiv.symm e) m := by
  have reindex : (expSHom Δ[0] Y).ev pt ((Y.evVertex e).app _ m) =
      (expSHom Δ[1] Y).ev
        ((const (stdSimplex.obj₀Equiv.symm e) : Δ[0] ⟶ Δ[1]).app _ pt) m := rfl
  rw [reindex, const_app_zero]

theorem evS_toE (Y : SSet.{u}) (v : Y _⦋0⦌) :
    (expSHom Δ[0] Y).ev pt (Y.toEHomStdSimplexZero.app _ v) = v := by
  obtain ⟨θ, hθ⟩ : ∃ θ : op ⦋0⦌ ⟶ op ⦋0⦌,
      (expSHom Δ[0] Y).ev pt (Y.toEHomStdSimplexZero.app _ v) = Y.map θ v := ⟨_, rfl⟩
  have trivial_θ : θ = 𝟙 _ := Quiver.Hom.unop_inj (Subsingleton.elim _ _)
  rw [hθ, trivial_θ, Functor.map_id_apply]

section Cocone

variable {J Y : SSet.{u}} (d : J ⟶ Y)

theorem cocone_leg (c : (coconeSpace d) _⦋0⦌) (j : J _⦋0⦌) :
    (expSHom Δ[1] Y).ev (stdSimplex.obj₀Equiv.symm 0)
          ((expIhom J _).ev j (coconeLegs c)) = d.app _ j ∧
      (expSHom Δ[1] Y).ev (stdSimplex.obj₀Equiv.symm 1)
          ((expIhom J _).ev j (coconeLegs c)) = coconeApex c := by
  have glue := pullback_cond_app _ _ c
  have named : diagramVertex (d ≫ Y.toEHomStdSimplexZero) =
      (expIhom J (sHom Δ[0] Y)).vert (d ≫ Y.toEHomStdSimplexZero) := rfl
  have lower : ((ihom J).map (Y.evVertex 0)).app _ (coconeLegs c) =
      (const (diagramVertex (d ≫ Y.toEHomStdSimplexZero))).app _ (coconeApex c) :=
    congrArg Prod.fst glue
  have upper : ((ihom J).map (Y.evVertex 1)).app _ (coconeLegs c) =
      ((expIhom J (sHom Δ[0] Y)).Φ.symm (snd J Y ≫ Y.toEHomStdSimplexZero)).app _
        (coconeApex c) :=
    congrArg Prod.snd glue
  have lower_j := congrArg (fun m => (expSHom Δ[0] Y).ev pt ((expIhom J _).ev j m)) lower
  have upper_j := congrArg (fun m => (expSHom Δ[0] Y).ev pt ((expIhom J _).ev j m)) upper
  dsimp only at lower_j upper_j
  refine ⟨?_, ?_⟩
  · rw [expIhom_ev_map, evS_evVertex, const_app_zero, named, ExpData.ev_vert,
      comp_app_apply, evS_toE] at lower_j
    exact lower_j
  · rw [expIhom_ev_map, evS_evVertex, ExpData.ev_symm_app, comp_app_apply] at upper_j
    exact upper_j.trans (evS_toE Y _)

def thinCocone (t : Thin Y) : Thin (coconeSpace d) :=
  thinPullback _ _
    ((expIhom J _).thin ((expSHom Δ[1] Y).thin t)) t
    (sep_tensor
      ((expIhom J _).thin ((expSHom Δ[0] Y).thin t)).sep
      ((expIhom J _).thin ((expSHom Δ[0] Y).thin t)).sep)

theorem thinCocone_rel (t : Thin Y) (c c' : (coconeSpace d) _⦋0⦌)
    (apices : t.R (coconeApex c) (coconeApex c')) : (thinCocone d t).R c c' := by
  refine ⟨fun j x => ?_, apices⟩
  rcases stdSimplex.obj₀Equiv.symm.surjective x with ⟨i, rfl⟩
  change t.R
    ((expSHom Δ[1] Y).ev _ ((expIhom J _).ev j (coconeLegs c)))
    ((expSHom Δ[1] Y).ev _ ((expIhom J _).ev j (coconeLegs c')))
  rcases (show i = 0 ∨ i = 1 by fin_cases i <;> simp) with rfl | rfl
  · rw [(cocone_leg d c j).1, (cocone_leg d c' j).1]
    exact t.refl _
  · rw [(cocone_leg d c j).2, (cocone_leg d c' j).2]
    exact apices

theorem isColimitCocone_of_thin (t : Thin Y) (c : (coconeSpace d) _⦋0⦌)
    (least : ∀ c' : (coconeSpace d) _⦋0⦌, t.R (coconeApex c) (coconeApex c')) :
    IsColimitCocone c := by
  exact isHomInitial_of_thin (thinCocone d t) c fun c' =>
    thinCocone_rel d t c c' (least c')

variable (t : Thin Y) (z : Y _⦋0⦌) (hz : ∀ j : J _⦋0⦌, t.R (d.app _ j) z)

def legsMap : J ⟶ sHom Δ[1] Y :=
  ((expSHom Δ[1] Y).thin t).lift (fun j => (expSHom Δ[1] Y).vert (edgeMap t (hz j)))
    fun s x => by
      rcases stdSimplex.obj₀Equiv.symm.surjective x with ⟨i, rfl⟩
      rcases (show i = 0 ∨ i = 1 by fin_cases i <;> simp) with rfl | rfl
      · rw [ExpData.ev_vert, ExpData.ev_vert, edgeMap_zero, edgeMap_zero]
        exact t.rel_app d s
      · rw [ExpData.ev_vert, ExpData.ev_vert, edgeMap_one, edgeMap_one]
        exact t.refl z

theorem legsMap_ev (j : J _⦋0⦌) (i : Fin 2) :
    (expSHom Δ[1] Y).ev (stdSimplex.obj₀Equiv.symm i)
        ((expIhom J _).ev j ((expIhom J _).vert (legsMap d t z hz))) =
      if i = 0 then d.app _ j else z := by
  rw [ExpData.ev_vert, legsMap]
  erw [Thin.lift_app]
  rw [ExpData.ev_vert]
  rcases (show i = 0 ∨ i = 1 by fin_cases i <;> simp) with rfl | rfl
  · rw [edgeMap_zero]
    rfl
  · rw [edgeMap_one]
    rfl

theorem mkCocone_cond :
    (lift ((ihom J).map (Y.evVertex 0)) ((ihom J).map (Y.evVertex 1))).app _
        ((expIhom J _).vert (legsMap d t z hz)) =
      (lift (const (diagramVertex (d ≫ Y.toEHomStdSimplexZero)))
        (curry (snd J Y ≫ Y.toEHomStdSimplexZero))).app _ z := by
  have named : diagramVertex (d ≫ Y.toEHomStdSimplexZero) =
      (expIhom J (sHom Δ[0] Y)).vert (d ≫ Y.toEHomStdSimplexZero) := rfl
  have lower : ((ihom J).map (Y.evVertex 0)).app _ ((expIhom J _).vert (legsMap d t z hz)) =
      (const (diagramVertex (d ≫ Y.toEHomStdSimplexZero))).app _ z := by
    refine (expIhom J _).ext₀ ((expSHom Δ[0] Y).thin t).sep fun j =>
      (expSHom Δ[0] Y).ext₀ t.sep fun o => ?_
    rw [eq_pt o, expIhom_ev_map, evS_evVertex, legsMap_ev, const_app_zero, named,
      ExpData.ev_vert, comp_app_apply,
      evS_toE]
    rfl
  have upper : ((ihom J).map (Y.evVertex 1)).app _ ((expIhom J _).vert (legsMap d t z hz)) =
      ((expIhom J (sHom Δ[0] Y)).Φ.symm (snd J Y ≫ Y.toEHomStdSimplexZero)).app _ z := by
    refine (expIhom J _).ext₀ ((expSHom Δ[0] Y).thin t).sep fun j =>
      (expSHom Δ[0] Y).ext₀ t.sep fun o => ?_
    rw [eq_pt o, expIhom_ev_map, evS_evVertex, legsMap_ev,
      ExpData.ev_symm_app, comp_app_apply, evS_toE]
    rfl
  refine Prod.ext ?_ ?_
  exacts [lower, upper]

def mkCocone : (coconeSpace d) _⦋0⦌ :=
  pullbackVertex ((expIhom J _).vert (legsMap d t z hz)) z
    (mkCocone_cond d t z hz)

theorem coconeApex_mkCocone : coconeApex (mkCocone d t z hz) = z := by
  refine pullbackVertex_snd _ _ _

end Cocone

theorem vtx_yonedaEquiv {S : SSet.{u}} {m : ℕ} (p : Δ[m] ⟶ S) (j : Fin (m + 1)) :
    vtx (yonedaEquiv p) j = p.app _ (stdSimplex.obj₀Equiv.symm j) := by
  rw [← yonedaEquiv_symm_app_vtx, Equiv.symm_apply_apply]

theorem δ_one_eq_vtx {S : SSet.{u}} (s : S _⦋1⦌) :
    S.δ 1 s = vtx s 0 := by
  show S.map (SimplexCategory.δ 1).op s = _
  rw [SimplexCategory.δ_one_eq_const]
  rfl

theorem δ_zero_eq_vtx {S : SSet.{u}} (s : S _⦋1⦌) :
    S.δ 0 s = vtx s 1 := by
  show S.map (SimplexCategory.δ 0).op s = _
  rw [SimplexCategory.δ_zero_eq_const]
  rfl

theorem rel_coconeApex {J Y : SSet.{u}} {d : J ⟶ Y} (t : Thin Y)
    (c : (coconeSpace d) _⦋0⦌) (j : J _⦋0⦌) :
    t.R (d.app _ j) (coconeApex c) := by
  rcases cocone_leg d c j with ⟨lower, upper⟩
  have step := ExpData.rel_ev (expSHom Δ[1] Y) t ((expIhom J _).ev j (coconeLegs c))
    (yonedaEquiv (𝟙 Δ[1]))
  rw [vtx_yonedaEquiv, vtx_yonedaEquiv] at step
  erw [lower, upper] at step
  exact step

theorem vtx_op {S : SSet.{u}} {m : ℕ} (s : S.op _⦋m⦌) (j : Fin (m + 1)) :
    vtx s j = opObjEquiv.symm (vtx (opObjEquiv s) j.rev) := by
  rw [vtx, op_map]
  congr 2

instance : (opFunctor.{u}).Faithful :=
  opEquivalence.faithful_functor

def thinOp {Y : SSet.{u}} (t : Thin Y) : Thin Y.op where
  R v w := t.R (opObjEquiv w) (opObjEquiv v)
  sep S p q agree := by
    refine opFunctor.map_injective ?_
    refine (cancel_mono (opFunctorCompOpFunctorIso.hom.app Y)).1 ?_
    exact t.sep _ _ fun x => agree x
  rel e := by
    rw [vtx_op, vtx_op]
    exact t.rel (opObjEquiv e)
  trans hab hbc := t.trans hbc hab
  lift {S} χ hχ := opFunctorCompOpFunctorIso.inv.app S ≫ opFunctor.map
    (t.lift (fun x => opObjEquiv (χ (opObjEquiv x))) fun e => by
      rw [vtx_op, vtx_op]
      exact hχ (opObjEquiv e))
  lift_app χ hχ v := by
    exact t.lift_app (fun x => opObjEquiv (χ (opObjEquiv x))) _ v

def thinFull {Y : SSet.{u}} (t : Thin Y) (P : Y _⦋0⦌ → Prop) :
    Thin (fullSubcomplex Y P : SSet.{u}) where
  R v w := t.R v.1 w.1
  sep S p q agree := (cancel_mono (fullSubcomplex Y P).ι).1
    (t.sep _ _ fun x => congrArg Subtype.val (agree x))
  rel e := t.rel_app (fullSubcomplex Y P).ι e
  trans hab hbc := t.trans hab hbc
  lift χ hχ := Subcomplex.lift (t.lift (fun x => (χ x).1) hχ) (by
    rintro k _ ⟨x, rfl⟩ θ
    rw [← NatTrans.naturality_apply, t.lift_app]
    simpa only [op_id, CategoryTheory.Functor.map_id, id_apply] using (χ _).2 (𝟙 _))
  lift_app χ hχ x := Subtype.ext (t.lift_app _ _ x)

theorem Thin.rel_map {U V : SSet.{u}} (tU : Thin U) (tV : Thin V) (q : U ⟶ V)
    {v w : U _⦋0⦌} (hvw : tU.R v w) : tV.R (q.app _ v) (q.app _ w) := by
  have pushed := tV.rel_app q (yonedaEquiv (edgeMap tU hvw))
  rw [vtx_yonedaEquiv, vtx_yonedaEquiv, edgeMap_zero, edgeMap_one] at pushed
  exact pushed

theorem exists_edge_of_homSpace {Y : SSet.{u}} {v w : Y _⦋0⦌}
    (m : (homSpace Y v w) _⦋0⦌) :
    ∃ s : Y _⦋1⦌, Y.δ 1 s = v ∧ Y.δ 0 s = w := by
  unfold homSpace at m
  let g := yonedaEquiv.symm m
  have constant : const (yonedaEquiv (g ≫ pullback.fst _ _)) = g ≫ pullback.fst _ _ := by
    rw [← yonedaEquiv_symm_zero]
    exact Equiv.symm_apply_apply _ _
  have at_end (o : (Δ[1] : SSet.{u}) _⦋0⦌) :
      const o ≫ lift (𝟙 Δ[1]) (const (yonedaEquiv (g ≫ pullback.fst _ _))) =
        g ≫ pullback.fst _ _ ≫ lift (const o) (𝟙 _) := by
    apply CartesianMonoidalCategory.hom_ext
    · simp only [comp_const, Category.comp_id, Category.assoc, lift_fst]
    · simp only [comp_const, Category.comp_id, Category.assoc, lift_snd]
      exact constant
  have glue := g ≫= pullback.condition
  have lower := glue =≫ fst _ _
  have upper := glue =≫ snd _ _
  simp only [Category.assoc, lift_fst, lift_snd, comp_const] at lower upper
  refine ⟨yonedaEquiv (lift (𝟙 Δ[1]) (const (yonedaEquiv (g ≫ pullback.fst _ _))) ≫
    (ihom.ev Δ[1]).app Y), ?_, ?_⟩
  · rw [← stdSimplex.yonedaEquiv_δ_comp, stdSimplex.δ_one_eq_const,
      reassoc_of% (at_end _), lower, yonedaEquiv_const]
  · rw [← stdSimplex.yonedaEquiv_δ_comp, stdSimplex.δ_zero_eq_const,
      reassoc_of% (at_end _), upper, yonedaEquiv_const]

theorem nonempty_of_trivialFibrations {S : SSet.{u}}
    (triv : trivialFibrations (toUnit S)) : Nonempty (S _⦋0⦌) := by
  have lifts := triv (⊥ : (Δ[0] : SSet.{u}).Subcomplex).ι
    (MorphismProperty.monomorphisms.infer_property _)
  have sq : CommSq (Subcomplex.isInitialBot.to S) (⊥ : (Δ[0] : SSet.{u}).Subcomplex).ι
      (toUnit S) (toUnit Δ[0]) :=
    ⟨CartesianMonoidalCategory.toUnit_unique _ _⟩
  exact ⟨yonedaEquiv sq.lift⟩

theorem exists_edge_coconeApex {J Y : SSet.{u}} {d : J ⟶ Y}
    {c c' : (coconeSpace d) _⦋0⦌} (m : (homSpace (coconeSpace d) c c') _⦋0⦌) :
    ∃ s : Y _⦋1⦌, Y.δ 1 s = coconeApex c ∧ Y.δ 0 s = coconeApex c' := by
  rcases exists_edge_of_homSpace m with ⟨e, he, he'⟩
  refine ⟨(pullback.snd _ _ : coconeSpace d ⟶ Y).app _ e, ?_, ?_⟩
  · rw [coconeApex, ← he, δ_naturality_apply]
  · rw [coconeApex, ← he', δ_naturality_apply]

theorem rel_of_isColimitCocone {J Y : SSet.{u}} {d : J ⟶ Y} (t : Thin Y)
    {c : (coconeSpace d) _⦋0⦌} (colim : IsColimitCocone c)
    (c' : (coconeSpace d) _⦋0⦌) : t.R (coconeApex c) (coconeApex c') := by
  rcases nonempty_of_trivialFibrations (colim c') with ⟨m⟩
  rcases exists_edge_coconeApex m with ⟨e, he, he'⟩
  have step := t.rel e
  rw [← δ_one_eq_vtx, ← δ_zero_eq_vtx, he, he'] at step
  exact step

theorem expSHom_ev_map {J N N' : SSet.{u}} (f : N ⟶ N') (j : J _⦋0⦌)
    (m : (sHom J N) _⦋0⦌) :
    (expSHom J N').ev j (((ihom J).map f).app _ m) =
      f.app _ ((expSHom J N).ev j m) := by
  exact expIhom_ev_map f j m

theorem mapsToColimit_of_thin {I U V : SSet.{u}} {d : I ⟶ U}
    (tU : Thin U) (tV : Thin V) (q : U ⟶ V) (c : (coconeSpace d) _⦋0⦌)
    (least : ∀ c' : (coconeSpace (d ≫ q)) _⦋0⦌,
      tV.R (q.app _ (coconeApex c)) (coconeApex c')) :
    MapsToColimit q c := by
  have under : ∀ j : I _⦋0⦌, tV.R ((d ≫ q).app _ j) (q.app _ (coconeApex c)) :=
    fun j => Thin.rel_map tU tV q (rel_coconeApex tU c j)
  have universal : IsColimitCocone (mkCocone (d ≫ q) tV _ under) :=
    isColimitCocone_of_thin _ tV _ fun c' => by
      rw [coconeApex_mkCocone]
      exact least c'
  refine ⟨mkCocone (d ≫ q) tV _ under, coconeApex_mkCocone _ _ _ _, ?_, universal⟩
  refine (expIhom I _).ext₀ ((expSHom Δ[1] V).thin tV).sep fun j =>
    (expSHom Δ[1] V).ext₀ tV.sep fun o => ?_
  rcases stdSimplex.obj₀Equiv.symm.surjective o with ⟨i, rfl⟩
  have push : (expIhom I (sHom Δ[1] V)).ev j
      (((ihom I).map ((ihom Δ[1]).map q)).app _ (coconeLegs c)) =
      ((ihom Δ[1]).map q).app _ ((expIhom I (sHom Δ[1] U)).ev j (coconeLegs c)) :=
    expIhom_ev_map _ j _
  rw [push, expSHom_ev_map]
  rcases (show i = 0 ∨ i = 1 by fin_cases i <;> simp) with rfl | rfl
  · rw [(cocone_leg _ (mkCocone (d ≫ q) tV _ under) j).1, (cocone_leg d c j).1]
    rfl
  · rw [(cocone_leg _ (mkCocone (d ≫ q) tV _ under) j).2, (cocone_leg d c j).2,
      coconeApex_mkCocone]

theorem exists_isColimitCocone_nerve (L : Type u) [CompleteLattice L]
    {J : SSet.{u}} (d : J ⟶ nerve L) :
    ∃ c : (coconeSpace d) _⦋0⦌, IsColimitCocone c ∧
      nerveEquiv (coconeApex c) = ⨆ j : J _⦋0⦌, nerveEquiv (d.app _ j) := by
  obtain ⟨z, hz⟩ : ∃ z : (nerve L) _⦋0⦌,
      nerveEquiv z = ⨆ j : J _⦋0⦌, nerveEquiv (d.app _ j) := nerveEquiv.surjective _
  have under (j : J _⦋0⦌) : (thinNerve L).R (d.app _ j) z := by
    change _ ≤ nerveEquiv z
    rw [hz]
    exact le_iSup (fun i : J _⦋0⦌ => nerveEquiv (d.app _ i)) j
  refine ⟨mkCocone d (thinNerve L) z under,
    isColimitCocone_of_thin d (thinNerve L) _ fun c' => ?_, ?_⟩
  · rw [coconeApex_mkCocone]
    change nerveEquiv z ≤ _
    rw [hz]
    exact iSup_le fun j => rel_coconeApex (thinNerve L) c' j
  · rw [coconeApex_mkCocone]
    exact hz

theorem isCoproductPower_nerve {L : Type u} [CompleteLattice L] (b s : L) (k : ℕ)
    (hs : ⨆ _ : ULift.{u} (Fin k), b = s) :
    IsCoproductPower (nerve L) (nerveEquiv.symm b) (nerveEquiv.symm s) k := by
  obtain ⟨c, colim, value⟩ := exists_isColimitCocone_nerve L
    (const (X := finDiscrete.{u} k) (nerveEquiv.symm b))
  have apex : coconeApex c = nerveEquiv.symm s := by
    apply nerveEquiv.injective
    rw [value]
    change ⨆ _ : ULift.{u} (Fin k), nerveEquiv (nerveEquiv.symm b) = _
    rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply, hs]
  exact ⟨c, apex, colim⟩

theorem homOfVertex_vert {A B : SSet.{u}} (f : A ⟶ B) :
    homOfVertex ((expIhom A B).vert f) = f := by
  unfold homOfVertex
  simp only [ExpData.vert, expIhom, Equiv.coe_fn_symm_mk,
    Equiv.symm_apply_apply, uncurry_curry, lift_fst_assoc,
    Category.id_comp]

theorem mem_models_of {S X : SSet.{u}} (v : ((ihom S).obj X) _⦋0⦌)
    (pres : PreservesFiniteProducts (homOfVertex v)) :
    v ∈ (models S X).obj (op ⦋0⦌) := fun θ => by
  have trivial_op : θ = 𝟙 _ := SimplexCategory.isTerminalZero.hom_ext _ _
  rw [trivial_op]
  simpa only [op_id, CategoryTheory.Functor.map_id, id_apply] using pres

theorem evalAt_app_vertex {X Y : SSet.{u}} (v : ((ihom X).obj Y) _⦋0⦌) (x : X _⦋0⦌) :
    (evalAt Y x).app (op ⦋0⦌) v = (homOfVertex v).app (op ⦋0⦌) x := by
  have factor : homOfVertex v = lift (𝟙 X) (const v) ≫ (ihom.ev X).app Y := by
    unfold homOfVertex
    rw [uncurry_eq, lift_whiskerLeft_assoc]
    congr 2
  rw [factor]
  change ((ihom.ev X).app Y).app _ ((const x).app _ v, v) =
    ((ihom.ev X).app Y).app _ (x, (const v).app _ x)
  rw [const_app_zero,
    const_app_zero]

abbrev boolQCat : QCat.{0} :=
  ⟨nerve Bool, inferInstance⟩

def boolIdMonad : MonadicFunctor boolQCat :=
  { modules := boolQCat
    forget := 𝟙 _
    free := 𝟙 _
    adj := Bicategory.Adjunction.id _
    conservative := ⟨fun {_ _} _ inv => by
      change IsIso ((hoFunctor.map (𝟙 (nerve Bool))).toFunctor.map _) at inv
      rwa [CategoryTheory.Functor.map_id] at inv⟩
    createsColimits _ c hc := ⟨c, hc.1, hc.2 _ (𝟙 _)⟩ }

def boolTop : (nerve Bool) _⦋0⦌ :=
  nerveEquiv.symm ⊤

theorem isFiniteFree_bool (v : (nerve Bool) _⦋0⦌) :
    boolIdMonad.IsFiniteFree boolTop v := by
  rcases nerveEquiv.symm.surjective v with ⟨b, rfl⟩
  cases b with
  | false =>
    have : IsEmpty (ULift.{0} (Fin 0)) := ⟨fun i => Fin.elim0 i.down⟩
    refine ⟨0, _, isCoproductPower_nerve ⊤ ⊥ 0 (iSup_of_empty _),
      ⟨Iso.refl _⟩⟩
  | true =>
    have : Nonempty (ULift.{0} (Fin 1)) := ⟨⟨0⟩⟩
    refine ⟨1, _, isCoproductPower_nerve ⊤ ⊤ 1 iSup_const,
      ⟨Iso.refl _⟩⟩

def thinTheory : Thin (boolIdMonad.theory boolTop) :=
  thinOp (thinFull (thinNerve Bool) _)

def tval (s : (boolIdMonad.theory boolTop) _⦋0⦌) : Bool :=
  nerveEquiv (opObjEquiv s).1

def boolV (x : Bool) : (nerve Bool) _⦋0⦌ :=
  nerveEquiv.symm x

@[simp]
theorem nerveEquiv_boolV (x : Bool) :
    nerveEquiv (boolV x) = x :=
  Equiv.apply_symm_apply _ x

theorem thinNerve_R {L : Type u} [Preorder L] (v w : (nerve L) _⦋0⦌) :
    (thinNerve L).R v w ↔ nerveEquiv v ≤ nerveEquiv w :=
  ⟨fun hvw => hvw, fun hvw => hvw⟩

def yonedaMap (b : Bool) :
    boolIdMonad.theory boolTop ⟶ nerve Bool :=
  (thinNerve Bool).lift (fun t => boolV (tval t ⇨ b)) fun s => by
    have along := thinTheory.rel s
    rw [thinNerve_R,
      nerveEquiv_boolV, nerveEquiv_boolV]
    exact himp_le_himp_right along

theorem yonedaMap_app (b : Bool) (s : (boolIdMonad.theory boolTop) _⦋0⦌) :
    nerveEquiv ((yonedaMap b).app _ s) = tval s ⇨ b := by
  unfold yonedaMap
  rw [Thin.lift_app, nerveEquiv_boolV]

theorem preservesFiniteProducts_yonedaMap (b : Bool) :
    PreservesFiniteProducts (yonedaMap b) := by
  intro J _ _ d c colim
  let tS : Thin (boolIdMonad.theory boolTop).op := thinOp thinTheory
  let tB : Thin (nerve Bool).op := thinOp (thinNerve Bool)
  refine mapsToColimit_of_thin tS tB _ c fun c' => ?_
  have bound (j : J _⦋0⦌) : nerveEquiv (opObjEquiv (coconeApex c')) ≤
      tval (opObjEquiv (d.app _ j)) ⇨ b := by
    have leg := rel_coconeApex tB c' j
    change nerveEquiv (opObjEquiv (coconeApex c')) ≤
      nerveEquiv ((yonedaMap b).app _ (opObjEquiv (d.app _ j))) at leg
    rwa [yonedaMap_app] at leg
  let join : Bool := ⨆ j : J _⦋0⦌, tval (opObjEquiv (d.app _ j))
  let z : (boolIdMonad.theory boolTop).op _⦋0⦌ :=
    opObjEquiv.symm (opObjEquiv.symm ⟨boolV join, fun _ => isFiniteFree_bool _⟩)
  have under (j : J _⦋0⦌) : tS.R (d.app _ j) z := by
    change tval (opObjEquiv (d.app _ j)) ≤ nerveEquiv (boolV join)
    rw [nerveEquiv_boolV]
    exact le_iSup (fun i : J _⦋0⦌ => tval (opObjEquiv (d.app _ i))) j
  have apex_le : tval (opObjEquiv (coconeApex c)) ≤ join := by
    have step := rel_of_isColimitCocone tS colim (mkCocone d tS z under)
    rw [coconeApex_mkCocone] at step
    exact step
  change nerveEquiv (opObjEquiv (coconeApex c')) ≤
    nerveEquiv ((yonedaMap b).app _ (opObjEquiv (coconeApex c)))
  rw [yonedaMap_app]
  refine le_trans ?_ (himp_le_himp_right apex_le)
  rw [le_himp_iff, inf_iSup_eq]
  exact iSup_le fun j => le_himp_iff.1 (bound j)

def yonedaVertex (b : Bool) : (models (boolIdMonad.theory boolTop) (nerve Bool) :
    SSet.{0}) _⦋0⦌ :=
  ⟨(expIhom _ _).vert (yonedaMap b), mem_models_of _ (by
    have pres := preservesFiniteProducts_yonedaMap b
    rw [homOfVertex_vert]
    exact pres)⟩

def thinModels :
    Thin (models (boolIdMonad.theory boolTop) (nerve Bool) : SSet.{0}) :=
  thinFull
    ((expIhom _ _).thin (thinNerve Bool)) _

def yonedaFun :
    nerve Bool ⟶ (models (boolIdMonad.theory boolTop) (nerve Bool) : SSet.{0}) :=
  thinModels.lift (fun v => yonedaVertex (nerveEquiv v)) fun s t => by
    have value (b : Bool) : (expIhom (boolIdMonad.theory boolTop) (nerve Bool)).ev t
        (yonedaVertex b).1 = (yonedaMap b).app _ t := ExpData.ev_vert _ _ _
    change (thinNerve Bool).R _ _
    rw [value, value, thinNerve_R, yonedaMap_app, yonedaMap_app]
    exact himp_le_himp_left ((thinNerve Bool).rel s)

theorem yonedaFun_app (v : (nerve Bool) _⦋0⦌) :
    yonedaFun.app _ v = yonedaVertex (nerveEquiv v) :=
  Thin.lift_app thinModels _ _ v

theorem isCoproductPower_two_boolTop :
    IsCoproductPower (nerve Bool) boolTop boolTop 2 := by
  have : Nonempty (ULift.{0} (Fin 2)) := ⟨⟨0⟩⟩
  refine isCoproductPower_nerve ⊤ ⊤ 2 ?_
  exact iSup_const

end TheoryTMWidening
