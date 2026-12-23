import Canon.AlgebraicTopology.Quasicategory.AlgebraicTheory
import Mathlib.AlgebraicTopology.Quasicategory.Nerve

universe u

noncomputable section

namespace IsAlgebraicWidening

open CategoryTheory MonoidalCategory CartesianMonoidalCategory
open MonoidalClosed Limits Simplicial Opposite SimplicialCategory SSet

def vtx {A : SSet.{u}} {n : ℕ} (s : A _⦋n⦌) (j : Fin (n + 1)) : A _⦋0⦌ :=
  A.map (SimplexCategory.const ⦋0⦌ ⦋n⦌ j).op s

theorem vtx_app {A B : SSet.{u}} (f : A ⟶ B) {n : ℕ} (s : A _⦋n⦌) (j : Fin (n + 1)) :
    f.app _ (vtx s j) = vtx (f.app _ s) j :=
  NatTrans.naturality_apply f (SimplexCategory.const ⦋0⦌ ⦋n⦌ j).op s

theorem vtx_map {A : SSet.{u}} {m n : ℕ} (g : ⦋m⦌ ⟶ ⦋n⦌) (s : A _⦋n⦌) (j : Fin (m + 1)) :
    vtx (A.map g.op s) j = vtx s (g.toOrderHom j) := by
  unfold vtx
  simp only [← Functor.map_comp_apply, ← op_comp, SimplexCategory.const_comp]

theorem vtx_zero {A : SSet.{u}} (s : A _⦋0⦌) (j : Fin 1) : vtx s j = s := by
  obtain rfl : j = 0 := Subsingleton.elim j 0
  rw [vtx, SimplexCategory.const_eq_id, op_id, Functor.map_id_apply]

def degEdge {A : SSet.{u}} (v : A _⦋0⦌) : A _⦋1⦌ :=
  A.map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op v

theorem vtx_degEdge {A : SSet.{u}} (v : A _⦋0⦌) (j : Fin 2) : vtx (degEdge v) j = v := by
  unfold degEdge
  rw [vtx_map]
  exact vtx_zero _ _

theorem yonedaEquiv_symm_app_vtx {A : SSet.{u}} {n : ℕ} (s : A _⦋n⦌) (j : Fin (n + 1)) :
    (yonedaEquiv.symm s).app _ (stdSimplex.obj₀Equiv.symm j) = vtx s j := rfl

def Sep (Q : SSet.{u}) : Prop :=
  ∀ ⦃A : SSet.{u}⦄ (p q : A ⟶ Q), (∀ v : A _⦋0⦌, p.app _ v = q.app _ v) → p = q

theorem Sep.ext {X : SSet.{u}} (sepX : Sep X) {d : ℕ} {s t : X _⦋d⦌}
    (agree : ∀ j, vtx s j = vtx t j) : s = t := by
  have key : yonedaEquiv.symm s = yonedaEquiv.symm t := by
    refine sepX _ _ fun v => ?_
    obtain ⟨j, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective v
    exact agree j
  exact yonedaEquiv.symm.injective key

structure Thin (X : SSet.{u}) where
  R : X _⦋0⦌ → X _⦋0⦌ → Prop
  sep : Sep X
  rel (edge : X _⦋1⦌) : R (vtx edge 0) (vtx edge 1)
  trans {a b c : X _⦋0⦌} : R a b → R b c → R a c
  lift {A : SSet.{u}} (lab : A _⦋0⦌ → X _⦋0⦌)
    (hlab : ∀ edge : A _⦋1⦌, R (lab (vtx edge 0)) (lab (vtx edge 1))) : A ⟶ X
  lift_app {A : SSet.{u}} (lab : A _⦋0⦌ → X _⦋0⦌)
    (hlab : ∀ edge : A _⦋1⦌, R (lab (vtx edge 0)) (lab (vtx edge 1))) (v : A _⦋0⦌) :
    (lift lab hlab).app _ v = lab v

theorem Thin.refl {Q : SSet.{u}} (T : Thin Q) (v : Q _⦋0⦌) : T.R v v := by
  have h := T.rel (degEdge v)
  rw [vtx_degEdge, vtx_degEdge] at h
  exact h

theorem Thin.rel_app {S X : SSet.{u}} (T : Thin X) (p : S ⟶ X) (edge : S _⦋1⦌) :
    T.R (p.app _ (vtx edge 0)) (p.app _ (vtx edge 1)) := by
  rw [vtx_app, vtx_app]
  exact T.rel (p.app _ edge)

theorem nerve_vtx {P : Type u} [Preorder P] {n : ℕ} (s : (nerve P) _⦋n⦌) (j : Fin (n + 1)) :
    nerveEquiv (vtx s j) = s.obj j := rfl

theorem nerve_ext {P : Type u} [Preorder P] {d : ℕ} {s t : (nerve P) _⦋d⦌}
    (agree : ∀ j, s.obj j = t.obj j) : s = t := by
  refine _root_.CategoryTheory.Functor.ext agree ?_
  intro _ _ _
  exact Subsingleton.elim _ _

def nerveLiftApp {P : Type u} [Preorder P] {S : SSet.{u}} (lab : S _⦋0⦌ → P)
    (hlab : ∀ edge : S _⦋1⦌, lab (vtx edge 0) ≤ lab (vtx edge 1)) (d : ℕ) (s : S _⦋d⦌) :
    (nerve P) _⦋d⦌ :=
  Monotone.functor (f := fun k : Fin (d + 1) => lab (vtx s k)) (fun k l hkl => by
    have key := hlab (S.map (SimplexCategory.mkOfLe k l hkl).op s)
    rw [vtx_map, vtx_map] at key
    exact key)

def thinNerve (I : Type u) [Preorder I] : Thin (nerve I) where
  R v w := nerveEquiv v ≤ nerveEquiv w
  sep S p q agree := by
    refine NatTrans.ext (funext fun m => ConcreteCategory.hom_ext _ _ fun s => ?_)
    refine nerve_ext fun j => ?_
    rw [← nerve_vtx, ← nerve_vtx, ← vtx_app, ← vtx_app, agree]
  rel edge := leOfHom (edge.map (homOfLE (Fin.zero_le 1)))
  trans := le_trans
  lift {A} φ hφ :=
    { app m := ↾fun s => nerveLiftApp (fun v => nerveEquiv (φ v)) hφ m.unop.len s
      naturality := by
        rintro ⟨⟨m⟩⟩ ⟨⟨n⟩⟩ g
        refine ConcreteCategory.hom_ext _ _ fun s => ?_
        exact nerve_ext fun j => by
          change nerveEquiv (φ (vtx (A.map g.unop.op s) j)) = nerveEquiv (φ (vtx s _))
          rw [vtx_map]
          rfl }
  lift_app φ hφ v := by
    apply nerveEquiv.injective
    change nerveEquiv (φ (vtx v 0)) = _
    rw [vtx_zero]

abbrev pt : (Δ[0] : SSet.{u}) _⦋0⦌ :=
  stdSimplex.obj₀Equiv.symm 0

theorem eq_pt (v : (Δ[0] : SSet.{u}) _⦋0⦌) : v = pt := by
  apply stdSimplex.obj₀Equiv.injective
  exact (Fin.fin_one_eq_zero _).trans (Fin.fin_one_eq_zero _).symm

theorem comp_app_apply {S T W : SSet.{u}} (p : S ⟶ T) (q : T ⟶ W) {d : SimplexCategoryᵒᵖ}
    (s : S.obj d) : (p ≫ q).app _ s = q.app _ (p.app _ s) := rfl

theorem const_app_zero {S T : SSet.{u}} (t : T _⦋0⦌) (s : S _⦋0⦌) :
    (const t : S ⟶ T).app _ s = t :=
  vtx_zero t 0

theorem yonedaEquiv_symm_app_zero {A : SSet.{u}} (x : A _⦋0⦌) (v : (Δ[0] : SSet.{u}) _⦋0⦌) :
    (yonedaEquiv.symm x).app _ v = x := by
  obtain rfl := eq_pt v
  exact (yonedaEquiv_symm_app_vtx x 0).trans (vtx_zero x 0)

theorem yonedaEquiv_symm_comp' {A B : SSet.{u}} {n : ℕ} (s : A _⦋n⦌) (f : A ⟶ B) :
    yonedaEquiv.symm s ≫ f = yonedaEquiv.symm (f.app _ s) := by
  refine yonedaEquiv.injective ?_
  rw [yonedaEquiv_comp, Equiv.apply_symm_apply, Equiv.apply_symm_apply]

def thinPoint :
    Thin (Δ[0] : SSet.{u}) where
  R _ _ := True
  sep _ p q _ := stdSimplex.isTerminalObj₀.hom_ext p q
  rel _ := trivial
  trans _ _ := trivial
  lift {S} _ _ := stdSimplex.isTerminalObj₀.from S
  lift_app lab _ v := (eq_pt _).trans (eq_pt (lab v)).symm

theorem pullback_cond_app {S T W : SSet.{u}} (p : S ⟶ W) (q : T ⟶ W)
    {d : SimplexCategoryᵒᵖ} (z : (pullback p q).obj d) :
    p.app _ ((pullback.fst p q).app _ z) = q.app _ ((pullback.snd p q).app _ z) := by
  have square := NatTrans.congr_app (pullback.condition (f := p) (g := q)) d
  exact ConcreteCategory.congr_hom square z

theorem pullback_ext' {S T W : SSet.{u}} {f : S ⟶ W} {g : T ⟶ W} {d : ℕ}
    {z z' : (pullback f g) _⦋d⦌}
    (eqFst : (pullback.fst f g).app _ z = (pullback.fst f g).app _ z')
    (eqSnd : (pullback.snd f g).app _ z = (pullback.snd f g).app _ z') : z = z' := by
  refine yonedaEquiv.symm.injective (pullback.hom_ext ?_ ?_)
  · rw [yonedaEquiv_symm_comp', yonedaEquiv_symm_comp', eqFst]
  · rw [yonedaEquiv_symm_comp', yonedaEquiv_symm_comp', eqSnd]

def pullbackVertex {S T W : SSet.{u}} {f : S ⟶ W} {g : T ⟶ W} (s : S _⦋0⦌) (t : T _⦋0⦌)
    (glue : f.app _ s = g.app _ t) : (pullback f g) _⦋0⦌ :=
  yonedaEquiv (pullback.lift (yonedaEquiv.symm s) (yonedaEquiv.symm t) (by
    rw [yonedaEquiv_symm_comp', yonedaEquiv_symm_comp', glue]))

theorem pullbackVertex_fst {S T W : SSet.{u}} {f : S ⟶ W} {g : T ⟶ W} (s : S _⦋0⦌)
    (t : T _⦋0⦌) (glue : f.app _ s = g.app _ t) :
    (pullback.fst f g).app _ (pullbackVertex s t glue) = s := by
  unfold pullbackVertex
  rw [← yonedaEquiv_comp, pullback.lift_fst, Equiv.apply_symm_apply]

theorem pullbackVertex_snd {S T W : SSet.{u}} {f : S ⟶ W} {g : T ⟶ W} (s : S _⦋0⦌)
    (t : T _⦋0⦌) (glue : f.app _ s = g.app _ t) :
    (pullback.snd f g).app _ (pullbackVertex s t glue) = t := by
  unfold pullbackVertex
  rw [← yonedaEquiv_comp, pullback.lift_snd, Equiv.apply_symm_apply]

def thinPullback {S T W : SSet.{u}} (p : S ⟶ W) (q : T ⟶ W) (thS : Thin S) (thT : Thin T)
    (sepW : Sep W) : Thin (pullback p q) where
  R v w := thS.R ((pullback.fst p q).app _ v) ((pullback.fst p q).app _ w) ∧
    thT.R ((pullback.snd p q).app _ v) ((pullback.snd p q).app _ w)
  sep _ a b agree := pullback.hom_ext
    (thS.sep _ _ fun v => by simp only [comp_app_apply, agree])
    (thT.sep _ _ fun v => by simp only [comp_app_apply, agree])
  rel edge := ⟨thS.rel_app (pullback.fst p q) edge, thT.rel_app (pullback.snd p q) edge⟩
  trans h h' := ⟨thS.trans h.1 h'.1, thT.trans h.2 h'.2⟩
  lift lab hlab := pullback.lift
    (thS.lift (fun v => (pullback.fst p q).app _ (lab v)) fun edge => (hlab edge).1)
    (thT.lift (fun v => (pullback.snd p q).app _ (lab v)) fun edge => (hlab edge).2)
    (sepW _ _ fun v => by
      simp only [comp_app_apply, thS.lift_app, thT.lift_app, pullback_cond_app])
  lift_app lab hlab v := pullback_ext'
    (by rw [← comp_app_apply, pullback.lift_fst, thS.lift_app])
    (by rw [← comp_app_apply, pullback.lift_snd, thT.lift_app])

theorem sep_tensor {X Y : SSet.{u}} (hX : Sep X) (hY : Sep Y) : Sep (X ⊗ Y) := by
  intro A p q h
  refine CartesianMonoidalCategory.hom_ext _ _ (hX _ _ fun v => ?_) (hY _ _ fun v => ?_)
  · simp only [comp_app_apply, h]
  · simp only [comp_app_apply, h]

abbrev pair {L S : SSet.{u}} {d : ℕ} (l : L _⦋d⦌) (s : S _⦋d⦌) : (L ⊗ S) _⦋d⦌ :=
  (l, s)

theorem vtx_pair {K A : SSet.{u}} {n : ℕ} (k : K _⦋n⦌) (a : A _⦋n⦌) (j : Fin (n + 1)) :
    vtx (pair k a) j = pair (vtx k j) (vtx a j) := rfl

theorem whiskerLeft_app_pair {L S T : SSet.{u}} (p : S ⟶ T) {d : ℕ} (l : L _⦋d⦌)
    (s : S _⦋d⦌) : (L ◁ p).app _ (pair l s) = pair l (p.app _ s) := rfl

structure ExpData (X L Z : SSet.{u}) where
  Φ {A : SSet.{u}} : (A ⟶ X) ≃ (L ⊗ A ⟶ Z)
  nat {A B : SSet.{u}} (p : A ⟶ B) (q : B ⟶ X) : Φ (p ≫ q) = L ◁ p ≫ Φ q

namespace ExpData

variable {X L Z : SSet.{u}} (E : ExpData X L Z)

def ev (l : L _⦋0⦌) (x : X _⦋0⦌) : Z _⦋0⦌ :=
  (E.Φ (yonedaEquiv.symm x)).app _ (pair l pt)

theorem Φ_app {S : SSet.{u}} (p : S ⟶ X) (l : L _⦋0⦌) (s : S _⦋0⦌) :
    (E.Φ p).app _ (pair l s) = E.ev l (p.app _ s) := by
  have square := E.nat (yonedaEquiv.symm s) p
  rw [yonedaEquiv_symm_comp'] at square
  rw [ev, square, comp_app_apply, whiskerLeft_app_pair, yonedaEquiv_symm_app_zero]

theorem ext₀ (sepZ : Sep Z) {y y' : X _⦋0⦌} (agree : ∀ l, E.ev l y = E.ev l y') :
    y = y' := by
  refine yonedaEquiv.symm.injective (E.Φ.injective (sepZ _ _ fun w => ?_))
  rw [show w = pair w.1 w.2 from rfl, E.Φ_app, E.Φ_app]
  rw [yonedaEquiv_symm_app_zero, yonedaEquiv_symm_app_zero, agree]

theorem rel_ev (T : Thin Z) (x : X _⦋0⦌) (edge : L _⦋1⦌) :
    T.R (E.ev (vtx edge 0) x) (E.ev (vtx edge 1) x) := by
  have key := T.rel_app (E.Φ (yonedaEquiv.symm x)) (pair edge (degEdge pt))
  rw [vtx_pair, vtx_pair, vtx_degEdge, vtx_degEdge] at key
  exact key

def thin (T : Thin Z) : Thin X where
  R v w := ∀ l, T.R (E.ev l v) (E.ev l w)
  sep _ p q agree := E.Φ.injective (T.sep _ _ fun w => by
    rw [show w = pair w.1 w.2 from rfl, E.Φ_app, E.Φ_app, agree])
  rel edge l := by
    have key := T.rel_app (E.Φ (𝟙 X)) (pair (degEdge l) edge)
    rw [vtx_pair, vtx_pair, vtx_degEdge, vtx_degEdge, E.Φ_app, E.Φ_app] at key
    exact key
  trans h h' l := T.trans (h l) (h' l)
  lift {S} lab hlab := E.Φ.symm (T.lift (fun z : (L ⊗ S) _⦋0⦌ => E.ev z.1 (lab z.2))
    fun edge =>
      T.trans (hlab edge.2 (vtx edge.1 0)) (E.rel_ev T (lab (vtx edge.2 1)) edge.1))
  lift_app lab hlab v := E.ext₀ T.sep fun l => by
    rw [← E.Φ_app, Equiv.apply_symm_apply]
    rw [T.lift_app]

def vert (q : L ⟶ Z) : X _⦋0⦌ :=
  yonedaEquiv (E.Φ.symm (fst L Δ[0] ≫ q))

theorem ev_vert (q : L ⟶ Z) (l : L _⦋0⦌) : E.ev l (E.vert q) = q.app _ l := by
  rw [ev, vert]
  rw [Equiv.symm_apply_apply, Equiv.apply_symm_apply]
  rfl

end ExpData

def expIhom (L Z : SSet.{u}) : ExpData ((ihom L).obj Z) L Z where
  Φ := Equiv.mk uncurry curry curry_uncurry uncurry_curry
  nat p q := uncurry_natural_left p q

def expSHom (L Z : SSet.{u}) : ExpData (sHom L Z) L Z where
  Φ {S} := (Functor.functorHomEquiv L Z S).trans (Functor.homObjEquiv L Z S)
  nat _ _ := rfl

theorem expIhom_ev {L Z : SSet.{u}} (l : L _⦋0⦌) (x : ((ihom L).obj Z) _⦋0⦌) :
    (expIhom L Z).ev l x = ((ihom.ev L).app Z).app _ (pair l x) := by
  change (uncurry (yonedaEquiv.symm x)).app _ (pair l pt) = _
  rw [uncurry_eq, comp_app_apply]
  rw [whiskerLeft_app_pair, yonedaEquiv_symm_app_zero]

theorem lift_const_ev_app {L Z : SSet.{u}} (l : L _⦋0⦌) (x : ((ihom L).obj Z) _⦋0⦌) :
    (lift (const l) (𝟙 _) ≫ (ihom.ev L).app Z).app _ x = (expIhom L Z).ev l x := by
  rw [expIhom_ev]
  change ((ihom.ev L).app Z).app _ (pair ((const l).app _ x) x) = _
  rw [const_app_zero]

def edgeMap {X : SSet.{u}} (T : Thin X) {x y : X _⦋0⦌} (xy : T.R x y) : Δ[1] ⟶ X :=
  T.lift (fun v => if stdSimplex.obj₀Equiv v = 0 then x else y) fun edge => by
    have hle : stdSimplex.obj₀Equiv (vtx edge 0) ≤ stdSimplex.obj₀Equiv (vtx edge 1) :=
      stdSimplex.monotone_apply edge (Fin.zero_le 1)
    generalize stdSimplex.obj₀Equiv (vtx edge 0) = i at *
    generalize stdSimplex.obj₀Equiv (vtx edge 1) = j at *
    fin_cases i <;> fin_cases j <;> simp_all [T.refl]

theorem edgeMap_zero {X : SSet.{u}} (T : Thin X) {x y : X _⦋0⦌} (xy : T.R x y) :
    (edgeMap T xy).app _ (stdSimplex.obj₀Equiv.symm 0) = x := by
  rw [edgeMap, T.lift_app]
  exact if_pos (Equiv.apply_symm_apply _ _)

theorem edgeMap_one {X : SSet.{u}} (T : Thin X) {x y : X _⦋0⦌} (xy : T.R x y) :
    (edgeMap T xy).app _ (stdSimplex.obj₀Equiv.symm 1) = y := by
  rw [edgeMap, T.lift_app]
  simp only [Equiv.apply_symm_apply]
  rfl

theorem isHomInitial_of_thin {X : SSet.{u}} (thX : Thin X) (x : X _⦋0⦌)
    (below : ∀ y, thX.R x y) : IsHomInitial X x := by
  intro y
  let E := expIhom Δ[1] X
  let bdry : (ihom Δ[1]).obj X ⟶ X ⊗ X := lift
    (lift (const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 _) ≫
      (ihom.ev Δ[1]).app X)
    (lift (const (stdSimplex.obj₀Equiv.symm 1)) (𝟙 _) ≫
      (ihom.ev Δ[1]).app X)
  let corner : Δ[0] ⟶ X ⊗ X := lift (const x) (const y)
  change trivialFibrations (toUnit (pullback bdry corner))
  have bdry_app (s : ((ihom Δ[1]).obj X) _⦋0⦌) :
      bdry.app _ s = pair (E.ev (stdSimplex.obj₀Equiv.symm 0) s)
        (E.ev (stdSimplex.obj₀Equiv.symm 1) s) :=
    Prod.ext
      (lift_const_ev_app _ s)
      (lift_const_ev_app _ s)
  have corner_app (v : (Δ[0] : SSet.{u}) _⦋0⦌) : corner.app _ v = pair x y :=
    Prod.ext (@const_app_zero Δ[0] X x v) (@const_app_zero Δ[0] X y v)
  have ends (z : (pullback bdry corner) _⦋0⦌) :
      E.ev (stdSimplex.obj₀Equiv.symm 0) ((pullback.fst bdry corner).app _ z) = x ∧
        E.ev (stdSimplex.obj₀Equiv.symm 1) ((pullback.fst bdry corner).app _ z) = y := by
    have glue := pullback_cond_app bdry corner z
    rw [bdry_app, corner_app] at glue
    exact ⟨congrArg Prod.fst glue, congrArg Prod.snd glue⟩
  have single (z z' : (pullback bdry corner) _⦋0⦌) : z = z' := by
    refine pullback_ext' (E.ext₀ thX.sep fun v => ?_) ((eq_pt _).trans (eq_pt _).symm)
    rcases stdSimplex.obj₀Equiv.symm.surjective v with ⟨j, rfl⟩
    fin_cases j
    · exact (ends z).1.trans (ends z').1.symm
    · exact (ends z).2.trans (ends z').2.symm
  let path := edgeMap thX (below y)
  have src : E.ev (stdSimplex.obj₀Equiv.symm 0) (E.vert path) = x := by
    rw [E.ev_vert, edgeMap_zero]
  have tgt : E.ev (stdSimplex.obj₀Equiv.symm 1) (E.vert path) = y := by
    rw [E.ev_vert, edgeMap_one]
  let z₀ : (pullback bdry corner) _⦋0⦌ := pullbackVertex (E.vert path) pt (by
    rw [bdry_app, corner_app, src, tgt])
  have thP : Thin (pullback bdry corner) :=
    thinPullback bdry corner (E.thin thX) thinPoint
      (sep_tensor thX.sep thX.sep)
  have isTerm : IsTerminal (pullback bdry corner) := IsTerminal.ofUniqueHom
    (fun S => thP.lift (fun _ => z₀) fun _ => thP.refl _)
    fun S m => thP.sep _ _ fun v => single _ _
  have isoUnit : IsIso (toUnit (pullback bdry corner)) :=
    ⟨⟨isTerm.from _, isTerm.hom_ext _ _,
      CartesianMonoidalCategory.isTerminalTensorUnit.hom_ext _ _⟩⟩
  refine MorphismProperty.rlp_of_isIso _ _

theorem ExpData.ev_symm_app {X L Z S : SSet.{u}} (E : ExpData X L Z) (q : L ⊗ S ⟶ Z)
    (l : L _⦋0⦌) (s : S _⦋0⦌) :
    E.ev l ((E.Φ.symm q).app _ s) = q.app _ (pair l s) := by
  rw [← E.Φ_app, Equiv.apply_symm_apply]

theorem expIhom_ev_map {L Z Z' : SSet.{u}} (q : Z ⟶ Z') (l : L _⦋0⦌)
    (x : ((ihom L).obj Z) _⦋0⦌) :
    (expIhom L Z').ev l (((ihom L).map q).app _ x) =
      q.app _ ((expIhom L Z).ev l x) := by
  rw [expIhom_ev, expIhom_ev]
  have square := NatTrans.congr_app (ihom.ev_naturality L q) (op ⦋0⦌)
  exact ConcreteCategory.congr_hom square (pair (S := (ihom L).obj Z) l x)

theorem evS_evVertex (Y : SSet.{u}) (j : Fin 2) (x : (sHom Δ[1] Y) _⦋0⦌) :
    (expSHom Δ[0] Y).ev pt ((Y.evVertex j).app _ x) = (expSHom Δ[1] Y).ev
      (stdSimplex.obj₀Equiv.symm j) x := by
  have viaConst : (expSHom Δ[0] Y).ev pt ((Y.evVertex j).app _ x) =
      (expSHom Δ[1] Y).ev
        ((const (stdSimplex.obj₀Equiv.symm j) : Δ[0] ⟶ Δ[1]).app _ pt) x := rfl
  rw [viaConst, const_app_zero]

theorem evS_toE (Y : SSet.{u}) (y : Y _⦋0⦌) :
    (expSHom Δ[0] Y).ev pt (Y.toEHomStdSimplexZero.app _ y) = y := by
  obtain ⟨g, hg⟩ : ∃ g : op ⦋0⦌ ⟶ op ⦋0⦌,
      (expSHom Δ[0] Y).ev pt (Y.toEHomStdSimplexZero.app _ y) = Y.map g y := ⟨_, rfl⟩
  have trivial_g : g = 𝟙 _ := Quiver.Hom.unop_inj (Subsingleton.elim _ _)
  rw [hg, trivial_g, Functor.map_id_apply]

section Cocone

variable {L Y : SSet.{u}} (D : L ⟶ Y)

theorem cocone_leg (z : (coconeSpace D) _⦋0⦌) (l : L _⦋0⦌) :
    (expSHom Δ[1] Y).ev (stdSimplex.obj₀Equiv.symm 0) ((expIhom L _).ev l (coconeLegs z)) =
        D.app _ l ∧
      (expSHom Δ[1] Y).ev (stdSimplex.obj₀Equiv.symm 1) ((expIhom L _).ev l (coconeLegs z)) =
        coconeApex z := by
  have glue := pullback_cond_app _ _ z
  have legs₀ : ((ihom L).map (Y.evVertex 0)).app _ (coconeLegs z) =
      (const (diagramVertex (D ≫ Y.toEHomStdSimplexZero))).app _ (coconeApex z) :=
    congrArg Prod.fst glue
  have legs₁ : ((ihom L).map (Y.evVertex 1)).app _ (coconeLegs z) =
      ((expIhom L (sHom Δ[0] Y)).Φ.symm (snd L Y ≫ Y.toEHomStdSimplexZero)).app _
        (coconeApex z) :=
    congrArg Prod.snd glue
  have diag : diagramVertex (D ≫ Y.toEHomStdSimplexZero) =
      (expIhom L (sHom Δ[0] Y)).vert (D ≫ Y.toEHomStdSimplexZero) := rfl
  have eval₀ := congrArg (fun v => (expSHom Δ[0] Y).ev pt ((expIhom L _).ev l v)) legs₀
  have eval₁ := congrArg (fun v => (expSHom Δ[0] Y).ev pt ((expIhom L _).ev l v)) legs₁
  dsimp only at eval₀ eval₁
  rw [expIhom_ev_map, evS_evVertex, const_app_zero, diag, ExpData.ev_vert,
    comp_app_apply, evS_toE] at eval₀
  rw [expIhom_ev_map, evS_evVertex, ExpData.ev_symm_app, comp_app_apply] at eval₁
  exact ⟨eval₀, eval₁.trans (evS_toE Y _)⟩

def thinCocone (thY : Thin Y) :
    Thin (coconeSpace D) :=
  thinPullback _ _
    ((expIhom L _).thin ((expSHom Δ[1] Y).thin thY))
    thY
    (sep_tensor
      ((expIhom L _).thin ((expSHom Δ[0] Y).thin thY)).sep
      ((expIhom L _).thin ((expSHom Δ[0] Y).thin thY)).sep)

theorem thinCocone_rel (thY : Thin Y) (z z' : (coconeSpace D) _⦋0⦌)
    (apexRel : thY.R (coconeApex z) (coconeApex z')) : (thinCocone D thY).R z z' := by
  refine ⟨fun l v => ?_, apexRel⟩
  rcases stdSimplex.obj₀Equiv.symm.surjective v with ⟨j, rfl⟩
  change thY.R
    ((expSHom Δ[1] Y).ev _ ((expIhom L _).ev l (coconeLegs z)))
    ((expSHom Δ[1] Y).ev _ ((expIhom L _).ev l (coconeLegs z')))
  have two : j = 0 ∨ j = 1 := by fin_cases j <;> simp
  rcases two with rfl | rfl
  · rw [(cocone_leg D z l).1, (cocone_leg D z' l).1]
    exact thY.refl _
  · rw [(cocone_leg D z l).2, (cocone_leg D z' l).2]
    exact apexRel

theorem isColimitCocone_of_thin (thY : Thin Y) (z : (coconeSpace D) _⦋0⦌)
    (least : ∀ z' : (coconeSpace D) _⦋0⦌, thY.R (coconeApex z) (coconeApex z')) :
    IsColimitCocone z :=
  isHomInitial_of_thin (thinCocone D thY) z fun z' =>
    thinCocone_rel D thY z z' (least z')

def legsMap (thY : Thin Y) (y : Y _⦋0⦌)
    (under : ∀ l : L _⦋0⦌, thY.R (D.app _ l) y) : L ⟶ sHom Δ[1] Y :=
  ((expSHom Δ[1] Y).thin thY).lift
    (fun l => (expSHom Δ[1] Y).vert (edgeMap thY (under l)))
    fun edge v => by
      rcases stdSimplex.obj₀Equiv.symm.surjective v with ⟨j, rfl⟩
      have two : j = 0 ∨ j = 1 := by fin_cases j <;> simp
      rcases two with rfl | rfl
      · rw [ExpData.ev_vert, ExpData.ev_vert, edgeMap_zero, edgeMap_zero]
        exact thY.rel_app D edge
      · rw [ExpData.ev_vert, ExpData.ev_vert, edgeMap_one, edgeMap_one]
        exact thY.refl y

theorem legsMap_ev (thY : Thin Y) (y : Y _⦋0⦌)
    (under : ∀ l : L _⦋0⦌, thY.R (D.app _ l) y) (l : L _⦋0⦌) (j : Fin 2) :
    (expSHom Δ[1] Y).ev (stdSimplex.obj₀Equiv.symm j) ((expIhom L _).ev l
      ((expIhom L _).vert (legsMap D thY y under))) = if j = 0 then D.app _ l else y := by
  rw [ExpData.ev_vert, legsMap]
  erw [Thin.lift_app]
  rw [ExpData.ev_vert]
  have two : j = 0 ∨ j = 1 := by fin_cases j <;> simp
  rcases two with rfl | rfl
  · rw [edgeMap_zero]
    rfl
  · rw [edgeMap_one]
    rfl

theorem mkCocone_cond (thY : Thin Y) (y : Y _⦋0⦌)
    (under : ∀ l : L _⦋0⦌, thY.R (D.app _ l) y) :
    (lift
        ((ihom L).map (Y.evVertex 0))
        ((ihom L).map (Y.evVertex 1))).app _ ((expIhom L _).vert (legsMap D thY y under)) =
      (lift
        (const (diagramVertex (D ≫ Y.toEHomStdSimplexZero)))
        (curry (snd L Y ≫ Y.toEHomStdSimplexZero))).app _ y := by
  have detect {s t : ((ihom L).obj (sHom Δ[0] Y)) _⦋0⦌}
      (agree : ∀ l, (expSHom Δ[0] Y).ev pt ((expIhom L (sHom Δ[0] Y)).ev l s) =
        (expSHom Δ[0] Y).ev pt ((expIhom L (sHom Δ[0] Y)).ev l t)) : s = t := by
    refine (expIhom L (sHom Δ[0] Y)).ext₀ ((expSHom Δ[0] Y).thin thY).sep fun l => ?_
    refine (expSHom Δ[0] Y).ext₀ thY.sep fun v => ?_
    rw [eq_pt v]
    exact agree l
  have diag : diagramVertex (D ≫ Y.toEHomStdSimplexZero) =
      (expIhom L (sHom Δ[0] Y)).vert (D ≫ Y.toEHomStdSimplexZero) := rfl
  have side₀ : ((ihom L).map (Y.evVertex 0)).app _
        ((expIhom L _).vert (legsMap D thY y under)) =
      (const (diagramVertex (D ≫ Y.toEHomStdSimplexZero))).app _ y := by
    refine detect fun l => ?_
    rw [expIhom_ev_map, evS_evVertex, legsMap_ev, const_app_zero, diag, ExpData.ev_vert,
      comp_app_apply, evS_toE]
    rfl
  have side₁ : ((ihom L).map (Y.evVertex 1)).app _
        ((expIhom L _).vert (legsMap D thY y under)) =
      ((expIhom L (sHom Δ[0] Y)).Φ.symm
        (snd L Y ≫ Y.toEHomStdSimplexZero)).app _ y := by
    refine detect fun l => ?_
    rw [expIhom_ev_map, evS_evVertex, legsMap_ev, ExpData.ev_symm_app,
      comp_app_apply, evS_toE]
    rfl
  refine Prod.ext ?_ ?_
  · exact side₀
  · exact side₁

def mkCocone (thY : Thin Y) (y : Y _⦋0⦌)
    (under : ∀ l : L _⦋0⦌, thY.R (D.app _ l) y) : (coconeSpace D) _⦋0⦌ :=
  pullbackVertex
    ((expIhom L _).vert (legsMap D thY y under))
    y (mkCocone_cond D thY y under)

theorem coconeApex_mkCocone (thY : Thin Y) (y : Y _⦋0⦌)
    (under : ∀ l : L _⦋0⦌, thY.R (D.app _ l) y) :
    coconeApex (mkCocone D thY y under) = y :=
  pullbackVertex_snd _ y _

end Cocone

theorem vtx_yonedaEquiv {S : SSet.{u}} {d : ℕ} (p : Δ[d] ⟶ S) (j : Fin (d + 1)) :
    vtx (yonedaEquiv p) j = p.app _ (stdSimplex.obj₀Equiv.symm j) := by
  rw [← yonedaEquiv_symm_app_vtx, Equiv.symm_apply_apply]

theorem δ_one_eq_vtx {S : SSet.{u}} (edge : S _⦋1⦌) :
    S.δ 1 edge = vtx edge 0 := by
  change S.map (SimplexCategory.δ 1).op edge = vtx edge 0
  rw [SimplexCategory.δ_one_eq_const]
  rfl

theorem δ_zero_eq_vtx {S : SSet.{u}} (edge : S _⦋1⦌) :
    S.δ 0 edge = vtx edge 1 := by
  change S.map (SimplexCategory.δ 0).op edge = vtx edge 1
  rw [SimplexCategory.δ_zero_eq_const]
  rfl

theorem rel_coconeApex {L Y : SSet.{u}} {D : L ⟶ Y} (thY : Thin Y)
    (z : (coconeSpace D) _⦋0⦌) (l : L _⦋0⦌) : thY.R (D.app _ l) (coconeApex z) := by
  obtain ⟨src, tgt⟩ := cocone_leg D z l
  have key := ExpData.rel_ev (expSHom Δ[1] Y) thY ((expIhom L _).ev l (coconeLegs z))
    (yonedaEquiv (𝟙 Δ[1]))
  rw [vtx_yonedaEquiv, vtx_yonedaEquiv] at key
  erw [src, tgt] at key
  exact key

theorem vtx_op {S : SSet.{u}} {d : ℕ} (s : S.op _⦋d⦌) (j : Fin (d + 1)) :
    vtx s j = opObjEquiv.symm (vtx (opObjEquiv s) j.rev) := by
  rw [vtx, op_map]
  congr 2

instance :
    (opFunctor.{u}).Faithful :=
  opEquivalence.faithful_functor

def thinOp {Y : SSet.{u}} (thY : Thin Y) :
    Thin Y.op where
  R v w := thY.R (opObjEquiv w) (opObjEquiv v)
  sep S p q agree := by
    apply opFunctor.map_injective
    apply Iff.mp (cancel_mono (opFunctorCompOpFunctorIso.hom.app Y))
    exact thY.sep _ _ fun v => agree v
  rel edge := by
    rw [vtx_op, vtx_op]
    exact thY.rel (opObjEquiv edge)
  trans h h' := thY.trans h' h
  lift {S} lab hlab :=
    opFunctorCompOpFunctorIso.inv.app S ≫ opFunctor.map
      (thY.lift (fun v => opObjEquiv (lab (opObjEquiv v))) fun edge => by
        rw [vtx_op, vtx_op]
        exact hlab (opObjEquiv edge))
  lift_app lab hlab v := by
    exact thY.lift_app (fun w => opObjEquiv (lab (opObjEquiv w))) _ v

def thinFull {Y : SSet.{u}} (thY : Thin Y) (P : Y _⦋0⦌ → Prop) :
    Thin (fullSubcomplex Y P : SSet.{u}) where
  R v w := thY.R v.1 w.1
  sep S p q agree :=
    (cancel_mono (fullSubcomplex Y P).ι).1
      (thY.sep _ _ fun v => congrArg Subtype.val (agree v))
  rel edge := thY.rel_app (fullSubcomplex Y P).ι edge
  trans := thY.trans
  lift lab hlab := Subcomplex.lift (thY.lift (fun v => (lab v).1) hlab) (by
    rintro d _ ⟨s, rfl⟩ g
    rw [← NatTrans.naturality_apply]
    rw [thY.lift_app]
    simpa only [id_apply, CategoryTheory.Functor.map_id, op_id] using
      (lab _).2 (𝟙 _))
  lift_app lab hlab v :=
    Subtype.ext (thY.lift_app _ _ v)

theorem Thin.rel_map {S X : SSet.{u}} (thS : Thin S) (thX : Thin X) (p : S ⟶ X)
    {s t : S _⦋0⦌} (st : thS.R s t) : thX.R (p.app _ s) (p.app _ t) := by
  have key := thX.rel_app p (yonedaEquiv (edgeMap thS st))
  rw [vtx_yonedaEquiv, vtx_yonedaEquiv, edgeMap_zero, edgeMap_one] at key
  exact key

theorem exists_edge_of_homSpace {Y : SSet.{u}} {y y' : Y _⦋0⦌}
    (m : (homSpace Y y y') _⦋0⦌) :
    ∃ edge : Y _⦋1⦌, Y.δ 1 edge = y ∧ Y.δ 0 edge = y' := by
  unfold homSpace at m
  let r := yonedaEquiv.symm m
  have isConst : const (yonedaEquiv (r ≫ pullback.fst _ _)) = r ≫ pullback.fst _ _ := by
    rw [← yonedaEquiv_symm_zero]
    exact Equiv.symm_apply_apply _ _
  have slide (v : (Δ[1] : SSet.{u}) _⦋0⦌) :
      const v ≫ lift (𝟙 Δ[1]) (const (yonedaEquiv (r ≫ pullback.fst _ _))) =
        r ≫ pullback.fst _ _ ≫ lift (const v) (𝟙 _) := by
    apply CartesianMonoidalCategory.hom_ext
    · simp only [lift_fst, comp_const, Category.assoc, Category.comp_id]
    · simp only [lift_snd, comp_const, Category.assoc, Category.comp_id]
      exact isConst
  have glue := r ≫= pullback.condition
  have src := glue =≫ fst _ _
  have tgt := glue =≫ snd _ _
  simp only [Category.assoc, lift_fst, lift_snd, comp_const] at src tgt
  refine ⟨yonedaEquiv (lift (𝟙 Δ[1]) (const (yonedaEquiv (r ≫ pullback.fst _ _))) ≫
    (ihom.ev Δ[1]).app Y), ?_, ?_⟩
  · rw [← stdSimplex.yonedaEquiv_δ_comp, stdSimplex.δ_one_eq_const, reassoc_of% (slide _), src,
      yonedaEquiv_const]
  · rw [← stdSimplex.yonedaEquiv_δ_comp, stdSimplex.δ_zero_eq_const, reassoc_of% (slide _), tgt,
      yonedaEquiv_const]

theorem nonempty_of_trivialFibrations {S : SSet.{u}}
    (triv : trivialFibrations (toUnit S)) : Nonempty (S _⦋0⦌) := by
  have lifting := triv (⊥ : (Δ[0] : SSet.{u}).Subcomplex).ι
    (MorphismProperty.monomorphisms.infer_property _)
  have square : CommSq (Subcomplex.isInitialBot.to S)
      (⊥ : (Δ[0] : SSet.{u}).Subcomplex).ι (toUnit S) (toUnit Δ[0]) :=
    ⟨CartesianMonoidalCategory.toUnit_unique _ _⟩
  exact ⟨yonedaEquiv square.lift⟩

theorem exists_edge_coconeApex {L Y : SSet.{u}} {D : L ⟶ Y}
    {z z' : (coconeSpace D) _⦋0⦌} (m : (homSpace (coconeSpace D) z z') _⦋0⦌) :
    ∃ edge : Y _⦋1⦌,
      Y.δ 1 edge = coconeApex z ∧ Y.δ 0 edge = coconeApex z' := by
  obtain ⟨r, src, tgt⟩ := exists_edge_of_homSpace m
  refine ⟨(pullback.snd _ _ : coconeSpace D ⟶ Y).app _ r, ?_, ?_⟩
  · rw [coconeApex, ← src, δ_naturality_apply]
  · rw [coconeApex, ← tgt, δ_naturality_apply]

theorem rel_of_isColimitCocone {L Y : SSet.{u}} {D : L ⟶ Y} (thY : Thin Y)
    {z : (coconeSpace D) _⦋0⦌} (colim : IsColimitCocone z)
    (z' : (coconeSpace D) _⦋0⦌) : thY.R (coconeApex z) (coconeApex z') := by
  obtain ⟨m⟩ := nonempty_of_trivialFibrations (colim z')
  obtain ⟨edge, src, tgt⟩ := exists_edge_coconeApex m
  have key := thY.rel edge
  rw [← δ_one_eq_vtx, ← δ_zero_eq_vtx, src, tgt] at key
  exact key

theorem expSHom_ev_map {L Z Z' : SSet.{u}} (q : Z ⟶ Z') (l : L _⦋0⦌)
    (x : (sHom L Z) _⦋0⦌) :
    (expSHom L Z').ev l (((ihom L).map q).app _ x) =
      q.app _ ((expSHom L Z).ev l x) :=
  expIhom_ev_map q l x

theorem mapsToColimit_of_thin
    {L S Z : SSet.{u}} {D : L ⟶ S} (thS : Thin S) (thZ : Thin Z)
    (q : S ⟶ Z) (z : (coconeSpace D) _⦋0⦌)
    (least : ∀ z' : (coconeSpace (D ≫ q)) _⦋0⦌,
      thZ.R (q.app _ (coconeApex z)) (coconeApex z')) :
    MapsToColimit q z := by
  have under (l : L _⦋0⦌) : thZ.R ((D ≫ q).app _ l) (q.app _ (coconeApex z)) :=
    thS.rel_map thZ q (rel_coconeApex thS z l)
  have legs := cocone_leg (D ≫ q) (mkCocone (D ≫ q) thZ _ under)
  refine ⟨mkCocone (D ≫ q) thZ _ under, coconeApex_mkCocone _ _ _ _, ?_,
    isColimitCocone_of_thin _ thZ _ fun z' => ?_⟩
  · refine (expIhom L _).ext₀ ((expSHom Δ[1] Z).thin thZ).sep fun l =>
      (expSHom Δ[1] Z).ext₀ thZ.sep fun v => ?_
    obtain ⟨j, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective v
    have slide : (expIhom L (sHom Δ[1] Z)).ev l
          (((ihom L).map ((ihom Δ[1]).map q)).app _ (coconeLegs z)) =
        ((ihom Δ[1]).map q).app _
          ((expIhom L (sHom Δ[1] S)).ev l (coconeLegs z)) :=
      expIhom_ev_map _ l _
    rw [slide, expSHom_ev_map]
    have two : j = 0 ∨ j = 1 := by fin_cases j <;> simp
    rcases two with rfl | rfl
    · rw [(legs l).1, (cocone_leg D z l).1]
      rfl
    · rw [(legs l).2, (cocone_leg D z l).2, coconeApex_mkCocone]
  · rw [coconeApex_mkCocone]
    exact least z'

theorem exists_isColimitCocone_op_nerve
    (W : Type u) [CompleteLattice W] {L : SSet.{u}} (D : L ⟶ (nerve W).op) :
    ∃ z : (coconeSpace D) _⦋0⦌, IsColimitCocone z ∧
      nerveEquiv (opObjEquiv (coconeApex z)) =
        ⨅ l : L _⦋0⦌, nerveEquiv (opObjEquiv (D.app _ l)) := by
  obtain ⟨y, val⟩ : ∃ y : (nerve W) _⦋0⦌,
      nerveEquiv y = ⨅ l : L _⦋0⦌, nerveEquiv (opObjEquiv (D.app _ l)) :=
    ⟨nerveEquiv.symm _, Equiv.apply_symm_apply _ _⟩
  have under (l : L _⦋0⦌) :
      (thinOp (thinNerve W)).R (D.app _ l) (opObjEquiv.symm y) := by
    change nerveEquiv y ≤ nerveEquiv (opObjEquiv (D.app _ l))
    rw [val]
    exact iInf_le _ l
  refine ⟨mkCocone D (thinOp (thinNerve W)) _ under,
    isColimitCocone_of_thin D (thinOp (thinNerve W)) _ fun z' => ?_, ?_⟩
  · rw [coconeApex_mkCocone]
    change nerveEquiv (opObjEquiv (coconeApex z')) ≤ nerveEquiv y
    rw [val]
    exact le_iInf fun l => rel_coconeApex (thinOp (thinNerve W)) z' l
  · rw [coconeApex_mkCocone]
    exact val

theorem isProductPower_nerve
    {W : Type u} [CompleteLattice W] (v w : W) (d : ℕ)
    (hinf : ⨅ _ : ULift.{u} (Fin d), v = w) :
    IsProductPower (nerve W) (nerveEquiv.symm v) (nerveEquiv.symm w) d := by
  obtain ⟨z, colim, val⟩ := exists_isColimitCocone_op_nerve W
    (const (X := finDiscrete.{u} d) (opObjEquiv.symm (nerveEquiv.symm v)))
  refine ⟨z, ?_, colim⟩
  apply opObjEquiv.injective
  apply nerveEquiv.injective
  refine val.trans ?_
  change ⨅ _ : ULift.{u} (Fin d), nerveEquiv (nerveEquiv.symm v) = _
  rw [Equiv.apply_symm_apply, hinf]
  rfl

theorem exists_isColimitCocone_nerve
    (W : Type u) [CompleteLattice W] {L : SSet.{u}} (D : L ⟶ nerve W) :
    ∃ z : (coconeSpace D) _⦋0⦌, IsColimitCocone z ∧
      nerveEquiv (coconeApex z) = ⨆ l : L _⦋0⦌, nerveEquiv (D.app _ l) := by
  obtain ⟨y, val⟩ : ∃ y : (nerve W) _⦋0⦌,
      nerveEquiv y = ⨆ l : L _⦋0⦌, nerveEquiv (D.app _ l) :=
    ⟨nerveEquiv.symm _, Equiv.apply_symm_apply _ _⟩
  have under (l : L _⦋0⦌) : (thinNerve W).R (D.app _ l) y := by
    change nerveEquiv (D.app _ l) ≤ nerveEquiv y
    rw [val]
    exact le_iSup (fun l' : L _⦋0⦌ => nerveEquiv (D.app _ l')) l
  refine ⟨mkCocone D (thinNerve W) _ under,
    isColimitCocone_of_thin D (thinNerve W) _ fun z' => ?_, ?_⟩
  · rw [coconeApex_mkCocone]
    change nerveEquiv y ≤ nerveEquiv (coconeApex z')
    rw [val]
    exact iSup_le fun l => rel_coconeApex (thinNerve W) z' l
  · rw [coconeApex_mkCocone]
    exact val

theorem isCoproductPower_nerve
    {W : Type u} [CompleteLattice W] (v w : W) (d : ℕ)
    (hsup : ⨆ _ : ULift.{u} (Fin d), v = w) :
    IsCoproductPower (nerve W) (nerveEquiv.symm v) (nerveEquiv.symm w) d := by
  obtain ⟨z, colim, val⟩ := exists_isColimitCocone_nerve W
    (const (X := finDiscrete.{u} d) (nerveEquiv.symm v))
  refine ⟨z, ?_, colim⟩
  apply nerveEquiv.injective
  refine val.trans ?_
  change ⨆ _ : ULift.{u} (Fin d), nerveEquiv (nerveEquiv.symm v) = _
  rw [Equiv.apply_symm_apply, hsup, Equiv.apply_symm_apply]

theorem homOfVertex_vert {S X : SSet.{u}} (q : S ⟶ X) :
    homOfVertex ((expIhom S X).vert q) = q := by
  simp only [homOfVertex, ExpData.vert, expIhom, Equiv.coe_fn_symm_mk,
    Equiv.symm_apply_apply, Category.id_comp, lift_fst_assoc, uncurry_curry]

theorem mem_models_of {S X : SSet.{u}} (m : ((ihom S).obj X) _⦋0⦌)
    (pres : PreservesFiniteProducts (homOfVertex m)) :
    m ∈ (models S X).obj (op ⦋0⦌) := fun g => by
  have triv : g = 𝟙 _ := SimplexCategory.isTerminalZero.hom_ext _ _
  rw [triv]
  simpa only [id_apply, CategoryTheory.Functor.map_id, op_id] using pres

theorem evalAt_app_vertex {S X : SSet.{u}} (m : ((ihom S).obj X) _⦋0⦌) (s : S _⦋0⦌) :
    (evalAt X s).app (Opposite.op ⦋0⦌) m =
      (homOfVertex m).app (Opposite.op ⦋0⦌) s := by
  have split : homOfVertex m = lift (𝟙 S) (const m) ≫ (ihom.ev S).app X := by
    unfold homOfVertex
    rw [uncurry_eq, lift_whiskerLeft_assoc]
    congr 2
  rw [split]
  change ((ihom.ev S).app X).app _ ((const s).app _ m, m) =
    ((ihom.ev S).app X).app _ (s, (const m).app _ s)
  repeat rw [const_app_zero]

abbrev boolQCat : QCat.{0} :=
  ⟨nerve Bool, inferInstance⟩

def boolIdMonad :
    MonadicFunctor boolQCat where
  modules := boolQCat
  forget := 𝟙 _
  free := 𝟙 _
  adj := Bicategory.Adjunction.id _
  conservative := ⟨fun {_ _} _ inv => by
    change IsIso ((hoFunctor.map (𝟙 (nerve Bool))).toFunctor.map _) at inv
    rwa [CategoryTheory.Functor.map_id] at inv⟩
  createsColimits _ z hz := ⟨z, hz.1, hz.2 _ (𝟙 _)⟩

def boolTop :
    (nerve Bool) _⦋0⦌ :=
  nerveEquiv.symm ⊤

theorem isFiniteFree_bool (v : (nerve Bool) _⦋0⦌) :
    boolIdMonad.IsFiniteFree boolTop v := by
  obtain ⟨b, rfl⟩ := nerveEquiv.symm.surjective v
  cases b with
  | false =>
    have noIndex : IsEmpty (ULift.{0} (Fin 0)) := ⟨fun i => i.down.elim0⟩
    refine ⟨0, _, isCoproductPower_nerve ⊤ ⊥ 0 ?_, ⟨Iso.refl _⟩⟩
    exact iSup_of_empty _
  | true =>
    have someIndex : Nonempty (ULift.{0} (Fin 1)) := ⟨⟨0⟩⟩
    refine ⟨1, _, isCoproductPower_nerve ⊤ ⊤ 1 ?_, ⟨Iso.refl _⟩⟩
    exact iSup_const

def thinTheory :
    Thin (boolIdMonad.theory boolTop) :=
  thinOp (thinFull (thinNerve Bool) _)

def tval (s : (boolIdMonad.theory boolTop) _⦋0⦌) : Bool :=
  nerveEquiv (opObjEquiv s).1

def boolV (v : Bool) : (nerve Bool) _⦋0⦌ :=
  nerveEquiv.symm v

@[simp]
theorem nerveEquiv_boolV (v : Bool) :
    nerveEquiv (boolV v) = v :=
  Equiv.apply_symm_apply _ _

theorem thinNerve_R {I : Type u} [Preorder I] (v w : (nerve I) _⦋0⦌) :
    (thinNerve I).R v w ↔ nerveEquiv v ≤ nerveEquiv w :=
  Iff.rfl

def yonedaMap (b : Bool) :
    boolIdMonad.theory boolTop ⟶ nerve Bool :=
  (thinNerve Bool).lift (fun t => boolV (tval t ⇨ b)) fun edge => by
    have key := thinTheory.rel edge
    rw [thinNerve_R]
    rw [nerveEquiv_boolV, nerveEquiv_boolV]
    exact himp_le_himp_right key

theorem yonedaMap_app (b : Bool) (s : (boolIdMonad.theory boolTop) _⦋0⦌) :
    nerveEquiv ((yonedaMap b).app _ s) = tval s ⇨ b := by
  unfold yonedaMap
  rw [Thin.lift_app, nerveEquiv_boolV]

theorem preservesFiniteProducts_yonedaMap (b : Bool) :
    PreservesFiniteProducts (yonedaMap b) := by
  intro L _ _ D z colim
  let thS : Thin (boolIdMonad.theory boolTop).op := thinOp thinTheory
  let thN : Thin (nerve Bool).op := thinOp (thinNerve Bool)
  refine mapsToColimit_of_thin thS thN _ z fun z' => ?_
  have leg (l : L _⦋0⦌) : nerveEquiv (opObjEquiv (coconeApex z')) ≤
      tval (opObjEquiv (D.app _ l)) ⇨ b := by
    have key := rel_coconeApex thN z' l
    change nerveEquiv (opObjEquiv (coconeApex z')) ≤
      nerveEquiv ((yonedaMap b).app _ (opObjEquiv (D.app _ l))) at key
    rwa [yonedaMap_app] at key
  let sup : Bool := ⨆ l : L _⦋0⦌, tval (opObjEquiv (D.app _ l))
  let supV : (boolIdMonad.theory boolTop).op _⦋0⦌ :=
    opObjEquiv.symm (opObjEquiv.symm ⟨boolV sup, fun _ => isFiniteFree_bool _⟩)
  have under (l : L _⦋0⦌) : thS.R (D.app _ l) supV := by
    change tval (opObjEquiv (D.app _ l)) ≤ nerveEquiv (boolV sup)
    rw [nerveEquiv_boolV]
    exact le_iSup (fun l' : L _⦋0⦌ => tval (opObjEquiv (D.app _ l'))) l
  have apexLe : tval (opObjEquiv (coconeApex z)) ≤ sup := by
    have key := rel_of_isColimitCocone thS colim (mkCocone D thS supV under)
    rw [coconeApex_mkCocone] at key
    exact key
  change nerveEquiv (opObjEquiv (coconeApex z')) ≤
    nerveEquiv ((yonedaMap b).app _ (opObjEquiv (coconeApex z)))
  rw [yonedaMap_app]
  refine le_trans ?_ (himp_le_himp_right apexLe)
  rw [le_himp_iff, inf_iSup_eq]
  exact iSup_le fun l => le_himp_iff.1 (leg l)

def yonedaVertex (b : Bool) :
    (models (boolIdMonad.theory boolTop)
      (nerve Bool) : SSet.{0}) _⦋0⦌ :=
  ⟨(expIhom _ _).vert (yonedaMap b),
    mem_models_of _ (by
      rw [homOfVertex_vert]
      exact preservesFiniteProducts_yonedaMap b)⟩

def thinModels :
    Thin (models (boolIdMonad.theory boolTop) (nerve Bool) : SSet.{0}) :=
  thinFull
    ((expIhom _ _).thin (thinNerve Bool)) _

def yonedaFun :
    nerve Bool ⟶
      (models (boolIdMonad.theory boolTop) (nerve Bool) : SSet.{0}) :=
  thinModels.lift (fun v => yonedaVertex (nerveEquiv v)) fun edge t => by
    have value (b : Bool) : (expIhom (boolIdMonad.theory boolTop) (nerve Bool)).ev t
        (yonedaVertex b).1 = (yonedaMap b).app _ t := ExpData.ev_vert _ _ _
    change (thinNerve Bool).R _ _
    rw [value, value, thinNerve_R, yonedaMap_app, yonedaMap_app]
    exact himp_le_himp_left ((thinNerve Bool).rel edge)

theorem yonedaFun_app (v : (nerve Bool) _⦋0⦌) :
    yonedaFun.app _ v = yonedaVertex (nerveEquiv v) :=
  Thin.lift_app _ _ _ _

def topT :
    (boolIdMonad.theory boolTop) _⦋0⦌ :=
  opObjEquiv.symm
    ⟨boolV ⊤, fun _ => isFiniteFree_bool _⟩

theorem tval_topT :
    tval topT = ⊤ :=
  nerveEquiv_boolV ⊤

theorem eq_topT {s : (boolIdMonad.theory boolTop) _⦋0⦌}
    (hs : tval s = ⊤) : s = topT := by
  have same : tval s = tval topT := hs.trans tval_topT.symm
  apply opObjEquiv.injective
  apply Subtype.ext
  apply nerveEquiv.injective
  exact same

theorem homOfVertex_app_eq_ev {S X : SSet.{u}} (m : ((ihom S).obj X) _⦋0⦌) (s : S _⦋0⦌) :
    (homOfVertex m).app _ s = (expIhom S X).ev s m := by
  refine (evalAt_app_vertex m s).symm.trans ?_
  rw [← lift_const_ev_app]
  rfl

def evalTop :
    (models (boolIdMonad.theory boolTop) (nerve Bool) : SSet.{0}) ⟶
      nerve Bool :=
  (thinNerve Bool).lift (fun m => (expIhom _ _).ev topT m.1)
    fun edge => thinModels.rel edge topT

theorem evalTop_app
    (m : (models (boolIdMonad.theory boolTop) (nerve Bool) : SSet.{0}) _⦋0⦌) :
    evalTop.app _ m = (expIhom _ _).ev topT m.1 :=
  Thin.lift_app _ _ _ _

theorem ev_eq_top_of_tval_eq_bot
    (m : (models (boolIdMonad.theory boolTop) (nerve Bool) : SSet.{0}) _⦋0⦌)
    {s : (boolIdMonad.theory boolTop) _⦋0⦌} (hs : tval s = ⊥) :
    nerveEquiv ((expIhom _ _).ev s m.1) = ⊤ := by
  let B : SSet.{0} := ((⊥ : (Δ[0] : SSet.{0}).Subcomplex) : SSet.{0})
  have empty : IsEmpty (B _⦋0⦌) := ⟨fun e => by
    simpa only [Subfunctor.bot_obj, Set.bot_eq_empty, Set.mem_empty_iff_false] using e.2⟩
  let D : B ⟶ (boolIdMonad.theory boolTop).op := Subcomplex.isInitialBot.to _
  let thS : Thin (boolIdMonad.theory boolTop).op := thinOp thinTheory
  let thN : Thin (nerve Bool).op := thinOp (thinNerve Bool)
  let z := mkCocone D thS (opObjEquiv.symm s) fun l => empty.elim l
  have colim : IsColimitCocone z := isColimitCocone_of_thin D thS z fun z' => by
    rw [coconeApex_mkCocone]
    change tval s ≤ tval (opObjEquiv (coconeApex z'))
    rw [hs]
    exact bot_le
  have pres : PreservesFiniteProducts (homOfVertex m.1) := by
    simpa only [id_apply, CategoryTheory.Functor.map_id, op_id] using m.2 (𝟙 _)
  obtain ⟨y, apex, -, colim'⟩ := pres B D z colim
  let y' := mkCocone (D ≫ opFunctor.map (homOfVertex m.1)) thN (opObjEquiv.symm (boolV ⊤))
    fun l => empty.elim l
  have key := rel_of_isColimitCocone thN colim' y'
  rw [coconeApex_mkCocone, apex, coconeApex_mkCocone] at key
  change nerveEquiv (boolV ⊤) ≤ nerveEquiv ((homOfVertex m.1).app _ s) at key
  rw [nerveEquiv_boolV, homOfVertex_app_eq_ev] at key
  exact top_le_iff.1 key

theorem yonedaFun_evalTop :
    yonedaFun ≫ evalTop = 𝟙 _ :=
  (thinNerve Bool).sep _ _ fun v => by
    have value : evalTop.app _ (yonedaFun.app _ v) =
        (yonedaMap (nerveEquiv v)).app _ topT := by
      rw [yonedaFun_app, evalTop_app]
      exact ExpData.ev_vert _ _ _
    rw [comp_app_apply, value]
    apply nerveEquiv.injective
    rw [yonedaMap_app, tval_topT,
      top_himp]
    rfl

theorem evalTop_yonedaFun :
    evalTop ≫ yonedaFun = 𝟙 _ :=
  thinModels.sep _ _ fun m => by
    rw [comp_app_apply, yonedaFun_app]
    apply Subtype.ext
    refine (expIhom _ _).ext₀ (thinNerve Bool).sep fun t => ?_
    change (expIhom _ _).ev t ((expIhom _ _).vert (yonedaMap _)) = (expIhom _ _).ev t m.1
    rw [ExpData.ev_vert]
    apply nerveEquiv.injective
    rw [yonedaMap_app, evalTop_app]
    have falseBot : (false : Bool) = ⊥ := rfl
    have trueTop : (true : Bool) = ⊤ := rfl
    cases ht : tval t
    · rw [falseBot, bot_himp]
      exact (ev_eq_top_of_tval_eq_bot m ht).symm
    · rw [trueTop, top_himp, eq_topT ht]

theorem isCategoricalEquivalence_of_inverse
    {S Z : SSet.{u}} (p : S ⟶ Z) (q : Z ⟶ S)
    (pq : p ≫ q = 𝟙 S) (qp : q ≫ p = 𝟙 Z) : IsCategoricalEquivalence p := fun B => by
  have back : eHomWhiskerLeft SSet B p ≫ eHomWhiskerLeft SSet B q = 𝟙 _ := by
    rw [← eHomWhiskerLeft_comp, pq, eHomWhiskerLeft_id]
  have forth : eHomWhiskerLeft SSet B q ≫ eHomWhiskerLeft SSet B p = 𝟙 _ := by
    rw [← eHomWhiskerLeft_comp, qp, eHomWhiskerLeft_id]
  exact (Cat.equivOfIso (hoFunctor.mapIso (Iso.mk (eHomWhiskerLeft SSet B p)
    (eHomWhiskerLeft SSet B q) back forth))).isEquivalence_functor

theorem isProductPower_zero_and_isCoproductPower_two_boolTop : IsProductPower
      (nerve Bool) boolTop boolTop 0 ∧ IsCoproductPower (nerve Bool) boolTop boolTop 2 := by
  refine ⟨?_, ?_⟩
  · have noIndex : IsEmpty (ULift.{0} (Fin 0)) := ⟨fun i => i.down.elim0⟩
    exact isProductPower_nerve ⊤ ⊤ 0 (iInf_of_empty _)
  · have someIndex : Nonempty (ULift.{0} (Fin 2)) := ⟨⟨0⟩⟩
    exact isCoproductPower_nerve ⊤ ⊤ 2 iSup_const

end IsAlgebraicWidening
