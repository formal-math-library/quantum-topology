import Canon.AlgebraicTopology.Quasicategory.FibrationCategory.FibrantObjects
import Canon.AlgebraicTopology.Quasicategory.FibrationCategory.FibrantObjects.Sanity
import Mathlib.AlgebraicTopology.Quasicategory.Nerve

noncomputable section

open CategoryTheory Limits Simplicial
  Opposite SSet MonoidalCategory
  CartesianMonoidalCategory MonoidalClosed SimplicialCategory

namespace HT.Witnesses.AlgebraicTopology.Quasicategory.FibrationCategory.FibrantObjects

namespace ThinTools

universe u

/-- Vertex number `j` of a `d`-simplex. -/
def vtx {S : SSet.{u}} {d : ℕ} (s : S _⦋d⦌) (j : Fin (d + 1)) : S _⦋0⦌ :=
  S.map (SimplexCategory.const ⦋0⦌ ⦋d⦌ j).op s

theorem vtx_app {S S' : SSet.{u}} (r : S ⟶ S') {d : ℕ} (s : S _⦋d⦌)
    (j : Fin (d + 1)) : r.app _ (vtx s j) = vtx (r.app _ s) j :=
  NatTrans.naturality_apply r (SimplexCategory.const ⦋0⦌ ⦋d⦌ j).op s

theorem vtx_map {S : SSet.{u}} {c d : ℕ} (r : ⦋c⦌ ⟶ ⦋d⦌) (s : S _⦋d⦌)
    (j : Fin (c + 1)) : vtx (S.map r.op s) j = vtx s (r.toOrderHom j) := by
  unfold vtx
  simp only [← Functor.map_comp_apply, ← op_comp, SimplexCategory.const_comp]

theorem vtx_zero {S : SSet.{u}} (s : S _⦋0⦌) (j : Fin 1) :
    vtx s j = s := by
  obtain rfl : j = 0 := Subsingleton.elim _ _
  rw [vtx, SimplexCategory.const_eq_id, op_id, Functor.map_id_apply]

/-- The degenerate edge on a vertex. -/
def degEdge {S : SSet.{u}} (s : S _⦋0⦌) : S _⦋1⦌ :=
  S.map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op s

theorem vtx_degEdge {S : SSet.{u}} (s : S _⦋0⦌) (j : Fin 2) : vtx (degEdge s) j = s :=
  (vtx_map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0) s j).trans (vtx_zero s _)

theorem yonedaEquiv_symm_app_vtx {S : SSet.{u}} {d : ℕ} (s : S _⦋d⦌)
    (j : Fin (d + 1)) :
    (yonedaEquiv.symm s).app _ (stdSimplex.obj₀Equiv.symm j) = vtx s j :=
  rfl

/-- `W` is separated when a map into `W` is determined by its effect on vertices. -/
def Sep (W : SSet.{u}) : Prop :=
  ∀ ⦃S : SSet.{u}⦄ (r t : S ⟶ W), (∀ s : S _⦋0⦌, r.app _ s = t.app _ s) → r = t

theorem Sep.ext {W : SSet.{u}} (hW : Sep W) {d : ℕ} {s t : W _⦋d⦌}
    (hst : ∀ j, vtx s j = vtx t j) : s = t := by
  have same : yonedaEquiv.symm s = yonedaEquiv.symm t := by
    refine hW _ _ fun c => ?_
    obtain ⟨j, hj⟩ := stdSimplex.obj₀Equiv.symm.surjective c
    subst hj
    exact hst j
  exact yonedaEquiv.symm.injective same

/-- `W` is thin over a transitive relation `R` on its vertices when it is separated, every edge
joins `R`-related vertices, and each vertex function carrying edges to `R`-related pairs extends to
a simplicial map (which is then unique). -/
structure Thin (W : SSet.{u}) where
  /-- The relation on vertices, assumed transitive. -/
  R : W _⦋0⦌ → W _⦋0⦌ → Prop
  sep : Sep W
  rel (d : W _⦋1⦌) : R (vtx d 0) (vtx d 1)
  trans {x y z : W _⦋0⦌} : R x y → R y z → R x z
  /-- Extension of an `R`-compatible vertex function to a simplicial map. -/
  lift {S : SSet.{u}} (v : S _⦋0⦌ → W _⦋0⦌)
    (hv : ∀ d : S _⦋1⦌, R (v (vtx d 0)) (v (vtx d 1))) : S ⟶ W
  lift_app {S : SSet.{u}} (v : S _⦋0⦌ → W _⦋0⦌)
    (hv : ∀ d : S _⦋1⦌, R (v (vtx d 0)) (v (vtx d 1))) (s : S _⦋0⦌) :
    (lift v hv).app _ s = v s

theorem Thin.refl {W : SSet.{u}} (H : Thin W) (w : W _⦋0⦌) :
    H.R w w := by
  have loop := H.rel (degEdge w)
  rw [vtx_degEdge, vtx_degEdge] at loop
  exact loop

theorem Thin.rel_app {S W : SSet.{u}} (H : Thin W) (r : S ⟶ W) (d : S _⦋1⦌) :
    H.R (r.app _ (vtx d 0)) (r.app _ (vtx d 1)) := by
  rw [vtx_app, vtx_app]
  exact H.rel (r.app _ d)

theorem nerve_vtx {O : Type u} [Preorder O] {d : ℕ} (s : (nerve O) _⦋d⦌)
    (j : Fin (d + 1)) : nerveEquiv (vtx s j) = s.obj j :=
  rfl

theorem nerve_ext {O : Type u} [Preorder O] {d : ℕ} {s t : (nerve O) _⦋d⦌}
    (hst : ∀ j, s.obj j = t.obj j) : s = t := by
  refine _root_.CategoryTheory.Functor.ext hst (fun _ _ _ => ?_)
  exact Subsingleton.elim _ _

/-- What the map to the nerve coming from an edgewise monotone vertex function does to a
`d`-simplex. -/
def nerveLiftApp {O : Type u} [Preorder O] {S : SSet.{u}} (v : S _⦋0⦌ → O)
    (hv : ∀ e : S _⦋1⦌, v (vtx e 0) ≤ v (vtx e 1)) (d : ℕ) (s : S _⦋d⦌) :
    (nerve O) _⦋d⦌ :=
  Monotone.functor (f := fun j : Fin (d + 1) => v (vtx s j)) (fun i j hij => by
    have step := hv (S.map (SimplexCategory.mkOfLe i j hij).op s)
    rw [vtx_map, vtx_map] at step
    exact step)

/-- The nerve of a preorder is thin over the order relation. -/
def thinNerve (O : Type u) [Preorder O] : Thin (nerve O) where
  R a b := nerveEquiv a ≤ nerveEquiv b
  sep S r t hrt := by
    refine NatTrans.ext (funext fun i => ConcreteCategory.hom_ext _ _ fun s => ?_)
    refine nerve_ext fun j => ?_
    rw [← nerve_vtx, ← nerve_vtx,
      ← vtx_app, ← vtx_app, hrt]
  rel d := leOfHom (d.map (homOfLE (Fin.zero_le 1)))
  trans := le_trans
  lift {S} v hv :=
    { app i := ↾fun s => nerveLiftApp (fun a => nerveEquiv (v a)) hv i.unop.len s
      naturality := by
        rintro ⟨⟨a⟩⟩ ⟨⟨b⟩⟩ r
        refine ConcreteCategory.hom_ext _ _ fun s => ?_
        refine nerve_ext fun j => ?_
        change nerveEquiv (v (vtx (S.map r.unop.op s) j)) = nerveEquiv (v (vtx s _))
        rw [vtx_map]
        rfl }
  lift_app v hv s := by
    apply nerveEquiv.injective
    change nerveEquiv (v (vtx s 0)) = nerveEquiv (v s)
    rw [vtx_zero]

/-- The only vertex of `Δ[0]`. -/
abbrev pt : (Δ[0] : SSet.{u}) _⦋0⦌ :=
  stdSimplex.obj₀Equiv.symm 0

theorem eq_pt (c : (Δ[0] : SSet.{u}) _⦋0⦌) : c = pt := by
  refine stdSimplex.obj₀Equiv.injective ?_
  exact (Fin.fin_one_eq_zero _).trans (Fin.fin_one_eq_zero _).symm

theorem comp_app_apply {S S' S'' : SSet.{u}} (r : S ⟶ S') (t : S' ⟶ S'')
    {i : SimplexCategoryᵒᵖ} (s : S.obj i) :
    (r ≫ t).app _ s = t.app _ (r.app _ s) :=
  rfl

theorem const_app_zero {L M : SSet.{u}} (b : M _⦋0⦌) (a : L _⦋0⦌) :
    (const b : L ⟶ M).app _ a = b := by
  exact vtx_zero b 0

theorem yonedaEquiv_symm_app_zero {S : SSet.{u}} (s : S _⦋0⦌)
    (c : (Δ[0] : SSet.{u}) _⦋0⦌) : (yonedaEquiv.symm s).app _ c = s := by
  obtain rfl := eq_pt c
  exact (yonedaEquiv_symm_app_vtx s 0).trans (vtx_zero s 0)

theorem yonedaEquiv_symm_comp' {S S' : SSet.{u}} {d : ℕ} (s : S _⦋d⦌) (r : S ⟶ S') :
    yonedaEquiv.symm s ≫ r = yonedaEquiv.symm (r.app _ s) := by
  refine yonedaEquiv.injective ?_
  rw [yonedaEquiv_comp, Equiv.apply_symm_apply, Equiv.apply_symm_apply]

/-- `Δ[0]` is thin over the total relation. -/
def thinPoint :
    Thin (Δ[0] : SSet.{u}) where
  R _ _ := True
  sep _ r t _ := stdSimplex.isTerminalObj₀.hom_ext r t
  rel _ := trivial
  trans _ _ := trivial
  lift {S} _ _ := stdSimplex.isTerminalObj₀.from S
  lift_app v _ s := (eq_pt _).trans (eq_pt (v s)).symm

theorem pullback_cond_app {L M N : SSet.{u}} (p : L ⟶ N) (q : M ⟶ N)
    {i : SimplexCategoryᵒᵖ} (c : (pullback p q).obj i) :
    p.app _ ((pullback.fst p q).app _ c) = q.app _ ((pullback.snd p q).app _ c) := by
  have square := NatTrans.congr_app (pullback.condition (f := p) (g := q)) i
  exact ConcreteCategory.congr_hom square c

theorem pullback_ext' {L M N : SSet.{u}} {p : L ⟶ N} {q : M ⟶ N} {d : ℕ}
    {s t : (pullback p q) _⦋d⦌}
    (hfst : (pullback.fst p q).app _ s = (pullback.fst p q).app _ t)
    (hsnd : (pullback.snd p q).app _ s = (pullback.snd p q).app _ t) : s = t := by
  refine yonedaEquiv.symm.injective (pullback.hom_ext ?_ ?_)
  · rw [yonedaEquiv_symm_comp', yonedaEquiv_symm_comp', hfst]
  · rw [yonedaEquiv_symm_comp', yonedaEquiv_symm_comp', hsnd]

/-- The vertex of the pullback given by two vertices lying over the same vertex of the base. -/
def pullbackVertex {L M N : SSet.{u}} {p : L ⟶ N} {q : M ⟶ N}
    (a : L _⦋0⦌) (b : M _⦋0⦌) (hab : p.app _ a = q.app _ b) :
    (pullback p q) _⦋0⦌ :=
  yonedaEquiv (pullback.lift (yonedaEquiv.symm a) (yonedaEquiv.symm b) (by
    rw [yonedaEquiv_symm_comp', yonedaEquiv_symm_comp', hab]))

theorem pullbackVertex_fst {L M N : SSet.{u}} {p : L ⟶ N} {q : M ⟶ N}
    (a : L _⦋0⦌) (b : M _⦋0⦌) (hab : p.app _ a = q.app _ b) :
    (pullback.fst p q).app _ (pullbackVertex a b hab) = a := by
  unfold pullbackVertex
  rw [← yonedaEquiv_comp, pullback.lift_fst, Equiv.apply_symm_apply]

theorem pullbackVertex_snd {L M N : SSet.{u}} {p : L ⟶ N} {q : M ⟶ N}
    (a : L _⦋0⦌) (b : M _⦋0⦌) (hab : p.app _ a = q.app _ b) :
    (pullback.snd p q).app _ (pullbackVertex a b hab) = b := by
  unfold pullbackVertex
  rw [← yonedaEquiv_comp, pullback.lift_snd, Equiv.apply_symm_apply]

/-- A pullback of thin simplicial sets over a separated base is thin, over the componentwise
relation. -/
def thinPullback {L M N : SSet.{u}} (p : L ⟶ N) (q : M ⟶ N)
    (HL : Thin L) (HM : Thin M) (hN : Sep N) : Thin (pullback p q) where
  R a b := HL.R ((pullback.fst p q).app _ a) ((pullback.fst p q).app _ b) ∧
    HM.R ((pullback.snd p q).app _ a) ((pullback.snd p q).app _ b)
  sep S r t hrt := by
    refine pullback.hom_ext (HL.sep _ _ fun s => ?_) (HM.sep _ _ fun s => ?_)
    · simp only [comp_app_apply, hrt]
    · simp only [comp_app_apply, hrt]
  rel d := ⟨HL.rel_app (pullback.fst p q) d, HM.rel_app (pullback.snd p q) d⟩
  trans hab hbc := ⟨HL.trans hab.1 hbc.1, HM.trans hab.2 hbc.2⟩
  lift v hv := pullback.lift (HL.lift (fun s => (pullback.fst p q).app _ (v s)) fun d => (hv d).1)
    (HM.lift (fun s => (pullback.snd p q).app _ (v s)) fun d => (hv d).2)
    (hN _ _ fun s => by simp only [comp_app_apply, HL.lift_app, HM.lift_app, pullback_cond_app])
  lift_app v hv s := by
    refine pullback_ext' ?_ ?_
    · rw [← comp_app_apply, pullback.lift_fst, HL.lift_app]
    · rw [← comp_app_apply, pullback.lift_snd, HM.lift_app]

theorem sep_tensor {L M : SSet.{u}} (hL : Sep L) (hM : Sep M) : Sep (L ⊗ M) := by
  intro _ r t hrt
  refine CartesianMonoidalCategory.hom_ext _ _ (hL _ _ fun s => ?_) (hM _ _ fun s => ?_)
  · simp only [comp_app_apply, hrt]
  · simp only [comp_app_apply, hrt]

/-- The simplex of `J ⊗ S` whose components are `j` and `s`. -/
abbrev pair {J S : SSet.{u}} {d : ℕ} (j : J _⦋d⦌) (s : S _⦋d⦌) :
    (J ⊗ S) _⦋d⦌ :=
  (j, s)

theorem vtx_pair {J S : SSet.{u}} {d : ℕ} (j : J _⦋d⦌) (s : S _⦋d⦌)
    (i : Fin (d + 1)) : vtx (pair j s) i = pair (vtx j i) (vtx s i) :=
  rfl

theorem whiskerLeft_app_pair {J S S' : SSet.{u}} (r : S ⟶ S') {d : ℕ}
    (j : J _⦋d⦌) (s : S _⦋d⦌) :
    (J ◁ r).app _ (pair j s) = pair j (r.app _ s) :=
  rfl

/-- A presentation of `P` as the exponential `W^J`: a natural bijection between maps into `P` and
maps `J ⊗ - ⟶ W`. -/
structure ExpData (P J W : SSet.{u}) where
  /-- Transposition of maps into `P`. -/
  Φ {S : SSet.{u}} : (S ⟶ P) ≃ (J ⊗ S ⟶ W)
  nat {S S' : SSet.{u}} (r : S ⟶ S') (t : S' ⟶ P) : Φ (r ≫ t) = J ◁ r ≫ Φ t

namespace ExpData

variable {P J W : SSet.{u}} (D : ExpData P J W)

/-- Evaluation of a vertex of the exponential `W^J` at a vertex of `J`. -/
def ev (j : J _⦋0⦌) (a : P _⦋0⦌) : W _⦋0⦌ :=
  (D.Φ (yonedaEquiv.symm a)).app _ (pair j pt)

theorem Φ_app {S : SSet.{u}} (r : S ⟶ P) (j : J _⦋0⦌) (s : S _⦋0⦌) :
    (D.Φ r).app _ (pair j s) = D.ev j (r.app _ s) := by
  rw [ev, ← yonedaEquiv_symm_comp', D.nat]
  rw [comp_app_apply, whiskerLeft_app_pair, yonedaEquiv_symm_app_zero]

theorem ext₀ (hW : Sep W) {a b : P _⦋0⦌}
    (hab : ∀ j, D.ev j a = D.ev j b) : a = b := by
  have same : D.Φ (yonedaEquiv.symm a) = D.Φ (yonedaEquiv.symm b) := hW _ _ fun c => by
    rw [show c = pair c.1 c.2 from rfl, D.Φ_app, D.Φ_app,
      yonedaEquiv_symm_app_zero, yonedaEquiv_symm_app_zero, hab]
  exact yonedaEquiv.symm.injective (D.Φ.injective same)

theorem rel_ev (H : Thin W) (a : P _⦋0⦌) (d : J _⦋1⦌) :
    H.R (D.ev (vtx d 0) a) (D.ev (vtx d 1) a) := by
  have step := H.rel_app (D.Φ (yonedaEquiv.symm a)) (pair d (degEdge pt))
  rw [vtx_pair, vtx_pair, vtx_degEdge, vtx_degEdge] at step
  exact step

/-- Exponentials of thin simplicial sets are thin, over the relation checked pointwise on the
vertices of the exponent. -/
def thin (H : Thin W) : Thin P where
  R a b := ∀ j, H.R (D.ev j a) (D.ev j b)
  sep S r t hrt := by
    refine D.Φ.injective (H.sep _ _ fun c => ?_)
    rw [show c = pair c.1 c.2 from rfl, D.Φ_app, D.Φ_app, hrt]
  rel d j := by
    have step := H.rel_app (D.Φ (𝟙 P)) (pair (degEdge j) d)
    rw [vtx_pair, vtx_pair, vtx_degEdge, vtx_degEdge, D.Φ_app, D.Φ_app] at step
    exact step
  trans hab hbc j := H.trans (hab j) (hbc j)
  lift {S} v hv := D.Φ.symm (H.lift (fun c : (J ⊗ S) _⦋0⦌ => D.ev c.1 (v c.2)) fun d =>
    H.trans (hv d.2 (vtx d.1 0)) (D.rel_ev H (v (vtx d.2 1)) d.1))
  lift_app v hv s := by
    refine D.ext₀ H.sep fun j => ?_
    rw [← D.Φ_app, Equiv.apply_symm_apply, H.lift_app]

/-- The vertex of the exponential `W^J` that corresponds to a map `J ⟶ W`. -/
def vert (r : J ⟶ W) : P _⦋0⦌ :=
  yonedaEquiv (D.Φ.symm (fst J Δ[0] ≫ r))

theorem ev_vert (r : J ⟶ W) (j : J _⦋0⦌) :
    D.ev j (D.vert r) = r.app _ j := by
  unfold ev vert
  rw [Equiv.symm_apply_apply, Equiv.apply_symm_apply]
  rfl

end ExpData

/-- `ihom J W` is an exponential `W^J`. -/
def expIhom (J W : SSet.{u}) : ExpData ((ihom J).obj W) J W where
  Φ :=
    { toFun := uncurry
      invFun := curry
      left_inv := curry_uncurry
      right_inv := uncurry_curry }
  nat r t := uncurry_natural_left r t

/-- `sHom J W` is an exponential `W^J`. -/
def expSHom (J W : SSet.{u}) : ExpData (sHom J W) J W where
  Φ {S} := (Functor.functorHomEquiv J W S).trans (Functor.homObjEquiv J W S)
  nat _ _ := rfl

theorem expIhom_ev {J W : SSet.{u}} (j : J _⦋0⦌) (a : ((ihom J).obj W) _⦋0⦌) :
    (expIhom J W).ev j a = ((ihom.ev J).app W).app _ (pair j a) := by
  unfold ExpData.ev
  change (uncurry (yonedaEquiv.symm a)).app _ (pair j pt) = _
  rw [uncurry_eq, comp_app_apply,
    whiskerLeft_app_pair, yonedaEquiv_symm_app_zero]

theorem lift_const_ev_app {J W : SSet.{u}} (j : J _⦋0⦌) (a : ((ihom J).obj W) _⦋0⦌) :
    (lift (const j) (𝟙 _) ≫ (ihom.ev J).app W).app _ a = (expIhom J W).ev j a := by
  refine Eq.trans ?_ (expIhom_ev j a).symm
  change ((ihom.ev J).app W).app _ (pair ((const j).app _ a) a) = _
  rw [const_app_zero]

/-- The edge from `a` to `b` in a thin simplicial set, given `R a b`. -/
def edgeMap {W : SSet.{u}} (H : Thin W) {a b : W _⦋0⦌} (hab : H.R a b) :
    Δ[1] ⟶ W :=
  H.lift (fun c => if stdSimplex.obj₀Equiv c = 0 then a else b) fun d => by
    have mono : stdSimplex.obj₀Equiv (vtx d 0) ≤ stdSimplex.obj₀Equiv (vtx d 1) :=
      stdSimplex.monotone_apply d (Fin.zero_le 1)
    generalize stdSimplex.obj₀Equiv (vtx d 0) = i at *
    generalize stdSimplex.obj₀Equiv (vtx d 1) = j at *
    fin_cases i <;> fin_cases j <;> simp_all [H.refl]

theorem edgeMap_zero {W : SSet.{u}} (H : Thin W) {a b : W _⦋0⦌} (hab : H.R a b) :
    (edgeMap H hab).app _ (stdSimplex.obj₀Equiv.symm 0) = a := by
  rw [edgeMap, H.lift_app]
  exact if_pos (Equiv.apply_symm_apply _ _)

theorem edgeMap_one {W : SSet.{u}} (H : Thin W) {a b : W _⦋0⦌} (hab : H.R a b) :
    (edgeMap H hab).app _ (stdSimplex.obj₀Equiv.symm 1) = b := by
  rw [edgeMap, H.lift_app]
  simp only [Equiv.apply_symm_apply]
  rfl

/-- In a thin simplicial set, a vertex related to every vertex is initial. -/
theorem isHomInitial_of_thin {W : SSet.{u}} (H : Thin W) (o : W _⦋0⦌)
    (ho : ∀ x, H.R o x) : IsHomInitial W o := fun x => by
  let D := expIhom Δ[1] W
  let ends : (ihom Δ[1]).obj W ⟶ W ⊗ W :=
    lift (lift (const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 _) ≫ (ihom.ev Δ[1]).app W)
      (lift (const (stdSimplex.obj₀Equiv.symm 1)) (𝟙 _) ≫ (ihom.ev Δ[1]).app W)
  let spot : Δ[0] ⟶ W ⊗ W := lift (const o) (const x)
  change trivialFibrations (toUnit (pullback ends spot))
  have ends_app (e : ((ihom Δ[1]).obj W) _⦋0⦌) :
      ends.app _ e = pair (D.ev (stdSimplex.obj₀Equiv.symm 0) e)
        (D.ev (stdSimplex.obj₀Equiv.symm 1) e) :=
    Prod.ext (lift_const_ev_app _ e) (lift_const_ev_app _ e)
  have spot_app (z : (Δ[0] : SSet.{u}) _⦋0⦌) : spot.app _ z = pair o x := by
    have left : (const o : Δ[0] ⟶ W).app _ z = o := const_app_zero _ _
    have right : (const x : Δ[0] ⟶ W).app _ z = x := const_app_zero _ _
    exact Prod.ext left right
  -- a vertex of the fibre is an edge from `o` to `x`
  have legs (a : (pullback ends spot) _⦋0⦌) :
      D.ev (stdSimplex.obj₀Equiv.symm 0) ((pullback.fst ends spot).app _ a) = o ∧
        D.ev (stdSimplex.obj₀Equiv.symm 1) ((pullback.fst ends spot).app _ a) = x := by
    have glued := (ends_app _).symm.trans
      ((pullback_cond_app ends spot a).trans (spot_app _))
    exact ⟨congrArg Prod.fst glued, congrArg Prod.snd glued⟩
  -- such an edge is determined by its endpoints
  have same (a b : (pullback ends spot) _⦋0⦌) : a = b := by
    refine pullback_ext' (D.ext₀ H.sep fun j => ?_) ((eq_pt _).trans (eq_pt _).symm)
    obtain ⟨i, hi⟩ := stdSimplex.obj₀Equiv.symm.surjective j
    subst hi
    fin_cases i
    exacts [(legs a).1.trans (legs b).1.symm, (legs a).2.trans (legs b).2.symm]
  -- and it exists because `o` is related to `x`
  have meet : ends.app _ (D.vert (edgeMap H (ho x))) = spot.app _ pt := by
    rw [ends_app, spot_app, D.ev_vert, D.ev_vert, edgeMap_zero, edgeMap_one]
  let single : (pullback ends spot) _⦋0⦌ :=
    pullbackVertex (D.vert (edgeMap H (ho x))) pt meet
  have fibThin : Thin (pullback ends spot) :=
    thinPullback ends spot (D.thin H) thinPoint (sep_tensor H.sep H.sep)
  have isTerm : IsTerminal (pullback ends spot) :=
    IsTerminal.ofUniqueHom
      (fun S => fibThin.lift (fun _ => single) fun _ => fibThin.refl _)
      fun S m => fibThin.sep _ _ fun s => same _ _
  have : IsIso (toUnit (pullback ends spot)) :=
    ⟨⟨isTerm.from _, isTerm.hom_ext _ _,
      (CartesianMonoidalCategory.isTerminalTensorUnit).hom_ext _ _⟩⟩
  refine MorphismProperty.rlp_of_isIso _ _

theorem ExpData.ev_symm_app {P J W S : SSet.{u}} (D : ExpData P J W) (r : J ⊗ S ⟶ W)
    (j : J _⦋0⦌) (s : S _⦋0⦌) :
    D.ev j ((D.Φ.symm r).app _ s) = r.app _ (pair j s) := by
  rw [← D.Φ_app, Equiv.apply_symm_apply]

theorem expIhom_ev_map {J W W' : SSet.{u}} (r : W ⟶ W') (j : J _⦋0⦌)
    (a : ((ihom J).obj W) _⦋0⦌) :
    (expIhom J W').ev j (((ihom J).map r).app _ a) =
      r.app _ ((expIhom J W).ev j a) := by
  have square := NatTrans.congr_app (ihom.ev_naturality J r) (op ⦋0⦌)
  rw [expIhom_ev j a, expIhom_ev]
  exact ConcreteCategory.congr_hom square (pair (S := (ihom J).obj W) j a)

theorem evS_evVertex (W : SSet.{u}) (j : Fin 2) (a : (sHom Δ[1] W) _⦋0⦌) :
    (expSHom Δ[0] W).ev pt ((W.evVertex j).app _ a) =
      (expSHom Δ[1] W).ev (stdSimplex.obj₀Equiv.symm j) a := by
  change (expSHom Δ[1] W).ev
    ((const (stdSimplex.obj₀Equiv.symm j) : Δ[0] ⟶ Δ[1]).app _ pt) a = _
  rw [const_app_zero]

theorem evS_toE (W : SSet.{u}) (w : W _⦋0⦌) :
    (expSHom Δ[0] W).ev pt (W.toEHomStdSimplexZero.app _ w) = w := by
  obtain ⟨r, hr⟩ : ∃ r : op ⦋0⦌ ⟶ op ⦋0⦌,
      (expSHom Δ[0] W).ev pt (W.toEHomStdSimplexZero.app _ w) = W.map r w := ⟨_, rfl⟩
  have trivialMap : r = 𝟙 _ := Quiver.Hom.unop_inj (Subsingleton.elim _ _)
  rw [hr, trivialMap, Functor.map_id_apply]

section Cocone

variable {J W : SSet.{u}} (g : J ⟶ W)

theorem cocone_leg (s : (coconeSpace g) _⦋0⦌) (j : J _⦋0⦌) :
    (expSHom Δ[1] W).ev (stdSimplex.obj₀Equiv.symm 0)
          ((expIhom J _).ev j (coconeLegs s)) = g.app _ j ∧
      (expSHom Δ[1] W).ev (stdSimplex.obj₀Equiv.symm 1)
          ((expIhom J _).ev j (coconeLegs s)) = coconeApex s := by
  have glued := pullback_cond_app _ _ s
  have diag : diagramVertex (g ≫ W.toEHomStdSimplexZero) =
      (expIhom J (sHom Δ[0] W)).vert (g ≫ W.toEHomStdSimplexZero) := rfl
  refine ⟨?_, ?_⟩
  · have start : ((ihom J).map (W.evVertex 0)).app _ (coconeLegs s) =
        (const (diagramVertex (g ≫ W.toEHomStdSimplexZero))).app _ (coconeApex s) :=
      congrArg Prod.fst glued
    have seen := congrArg (fun a => (expSHom Δ[0] W).ev pt ((expIhom J _).ev j a)) start
    dsimp only at seen
    rw [expIhom_ev_map, evS_evVertex, const_app_zero, diag, ExpData.ev_vert,
      comp_app_apply, evS_toE] at seen
    exact seen
  · have finish : ((ihom J).map (W.evVertex 1)).app _ (coconeLegs s) =
        ((expIhom J (sHom Δ[0] W)).Φ.symm (snd J W ≫ W.toEHomStdSimplexZero)).app _
          (coconeApex s) :=
      congrArg Prod.snd glued
    have seen := congrArg (fun a => (expSHom Δ[0] W).ev pt ((expIhom J _).ev j a)) finish
    dsimp only at seen
    rw [expIhom_ev_map, evS_evVertex, ExpData.ev_symm_app, comp_app_apply] at seen
    exact seen.trans (evS_toE W _)

/-- The cocones under a diagram in a thin simplicial set form a thin simplicial set. -/
def thinCocone (H : Thin W) : Thin (coconeSpace g) :=
  thinPullback _ _ ((expIhom J _).thin ((expSHom Δ[1] W).thin H)) H
    (sep_tensor ((expIhom J _).thin ((expSHom Δ[0] W).thin H)).sep
      ((expIhom J _).thin ((expSHom Δ[0] W).thin H)).sep)

/-- Over a thin simplicial set, cocones are related as soon as their apexes are. -/
theorem thinCocone_rel (H : Thin W) (s t : (coconeSpace g) _⦋0⦌)
    (hst : H.R (coconeApex s) (coconeApex t)) : (thinCocone g H).R s t := by
  refine ⟨fun j e => ?_, hst⟩
  obtain ⟨d, hd⟩ := stdSimplex.obj₀Equiv.symm.surjective e
  subst hd
  change H.R ((expSHom Δ[1] W).ev _ ((expIhom J _).ev j (coconeLegs s)))
    ((expSHom Δ[1] W).ev _ ((expIhom J _).ev j (coconeLegs t)))
  have legS := cocone_leg g s j
  have legT := cocone_leg g t j
  obtain rfl | rfl : d = 0 ∨ d = 1 := by fin_cases d <;> simp
  · rw [legS.1, legT.1]
    exact H.refl _
  · rw [legS.2, legT.2]
    exact hst

/-- Over a thin simplicial set, a cocone whose apex is related to the apex of each cocone is a
colimit. -/
theorem isColimitCocone_of_thin (H : Thin W) (s : (coconeSpace g) _⦋0⦌)
    (hs : ∀ t : (coconeSpace g) _⦋0⦌, H.R (coconeApex s) (coconeApex t)) :
    IsColimitCocone s :=
  isHomInitial_of_thin (thinCocone g H) s fun t => thinCocone_rel g H s t (hs t)

/-- The legs of the cocone with apex `w`: the edge from `g j` to `w` for each vertex `j`. -/
def coconeLegsHom (H : Thin W) (w : W _⦋0⦌)
    (hw : ∀ j : J _⦋0⦌, H.R (g.app _ j) w) : J ⟶ sHom Δ[1] W :=
  ((expSHom Δ[1] W).thin H).lift (fun j => (expSHom Δ[1] W).vert (edgeMap H (hw j)))
    fun e c => by
      obtain ⟨d, hd⟩ := stdSimplex.obj₀Equiv.symm.surjective c
      subst hd
      obtain rfl | rfl : d = 0 ∨ d = 1 := by fin_cases d <;> simp
      · rw [ExpData.ev_vert, ExpData.ev_vert, edgeMap_zero, edgeMap_zero]
        exact H.rel_app g e
      · rw [ExpData.ev_vert, ExpData.ev_vert, edgeMap_one, edgeMap_one]
        exact H.refl w

theorem coconeLegsHom_ev (H : Thin W) (w : W _⦋0⦌)
    (hw : ∀ j : J _⦋0⦌, H.R (g.app _ j) w) (j : J _⦋0⦌) (d : Fin 2) :
    (expSHom Δ[1] W).ev (stdSimplex.obj₀Equiv.symm d)
        ((expIhom J _).ev j ((expIhom J _).vert (coconeLegsHom g H w hw))) =
      if d = 0 then g.app _ j else w := by
  rw [ExpData.ev_vert]
  rw [coconeLegsHom]
  erw [Thin.lift_app]
  rw [ExpData.ev_vert]
  obtain rfl | rfl : d = 0 ∨ d = 1 := by fin_cases d <;> simp
  · rw [edgeMap_zero]
    rfl
  · rw [edgeMap_one]
    rfl

theorem mkCocone_cond (H : Thin W) (w : W _⦋0⦌)
    (hw : ∀ j : J _⦋0⦌, H.R (g.app _ j) w) :
    (lift ((ihom J).map (W.evVertex 0)) ((ihom J).map (W.evVertex 1))).app _
        ((expIhom J _).vert (coconeLegsHom g H w hw)) =
      (lift (const (diagramVertex (g ≫ W.toEHomStdSimplexZero)))
        (curry (snd J W ≫ W.toEHomStdSimplexZero))).app _ w := by
  have sep₀ : Sep (sHom Δ[0] W) := ((expSHom Δ[0] W).thin H).sep
  have diag : diagramVertex (g ≫ W.toEHomStdSimplexZero) =
      (expIhom J (sHom Δ[0] W)).vert (g ≫ W.toEHomStdSimplexZero) := rfl
  refine Prod.ext ?_ ?_
  · change ((ihom J).map (W.evVertex 0)).app _
        ((expIhom J _).vert (coconeLegsHom g H w hw)) =
      (const (diagramVertex (g ≫ W.toEHomStdSimplexZero))).app _ w
    refine (expIhom J _).ext₀ sep₀ fun j => (expSHom Δ[0] W).ext₀ H.sep fun c => ?_
    rw [eq_pt c, expIhom_ev_map, evS_evVertex, coconeLegsHom_ev, const_app_zero, diag,
      ExpData.ev_vert, comp_app_apply,
      evS_toE]
    rfl
  · change ((ihom J).map (W.evVertex 1)).app _
        ((expIhom J _).vert (coconeLegsHom g H w hw)) =
      ((expIhom J (sHom Δ[0] W)).Φ.symm (snd J W ≫ W.toEHomStdSimplexZero)).app _ w
    refine (expIhom J _).ext₀ sep₀ fun j => (expSHom Δ[0] W).ext₀ H.sep fun c => ?_
    rw [eq_pt c, expIhom_ev_map, evS_evVertex, coconeLegsHom_ev,
      ExpData.ev_symm_app, comp_app_apply, evS_toE]
    rfl

/-- The cocone with apex `w` in a thin simplicial set, when every value of the diagram is related
to `w`. -/
def mkCocone (H : Thin W) (w : W _⦋0⦌)
    (hw : ∀ j : J _⦋0⦌, H.R (g.app _ j) w) : (coconeSpace g) _⦋0⦌ :=
  pullbackVertex ((expIhom J _).vert (coconeLegsHom g H w hw)) w (mkCocone_cond g H w hw)

theorem coconeApex_mkCocone (H : Thin W) (w : W _⦋0⦌)
    (hw : ∀ j : J _⦋0⦌, H.R (g.app _ j) w) : coconeApex (mkCocone g H w hw) = w :=
  pullbackVertex_snd _ _ _

end Cocone

theorem vtx_yonedaEquiv {S : SSet.{u}} {d : ℕ} (r : Δ[d] ⟶ S) (j : Fin (d + 1)) :
    vtx (yonedaEquiv r) j = r.app _ (stdSimplex.obj₀Equiv.symm j) := by
  rw [← yonedaEquiv_symm_app_vtx, Equiv.symm_apply_apply]

/-- Omitting vertex `1` of an edge leaves its source. -/
theorem δ_one_eq_vtx {S : SSet.{u}} (d : S _⦋1⦌) : S.δ 1 d = vtx d 0 := by
  change S.map (SimplexCategory.δ 1).op d = _
  rw [SimplexCategory.δ_one_eq_const]
  rfl

/-- Omitting vertex `0` of an edge leaves its target. -/
theorem δ_zero_eq_vtx {S : SSet.{u}} (d : S _⦋1⦌) : S.δ 0 d = vtx d 1 := by
  change S.map (SimplexCategory.δ 0).op d = _
  rw [SimplexCategory.δ_zero_eq_const]
  rfl

/-- Each value of a diagram in a thin simplicial set is related to the apex of any cocone. -/
theorem rel_coconeApex {J W : SSet.{u}} {p : J ⟶ W} (H : Thin W)
    (s : (coconeSpace p) _⦋0⦌) (j : J _⦋0⦌) : H.R (p.app _ j) (coconeApex s) := by
  have leg := cocone_leg p s j
  have step := ExpData.rel_ev (expSHom Δ[1] W) H ((expIhom J _).ev j (coconeLegs s))
    (yonedaEquiv (𝟙 Δ[1]))
  rw [vtx_yonedaEquiv, vtx_yonedaEquiv] at step
  erw [leg.1, leg.2] at step
  exact step

theorem Thin.rel_map {S W : SSet.{u}} (HS : Thin S) (HW : Thin W) (r : S ⟶ W)
    {x y : S _⦋0⦌} (hxy : HS.R x y) : HW.R (r.app _ x) (r.app _ y) := by
  have step := HW.rel_app r (yonedaEquiv (edgeMap HS hxy))
  rwa [vtx_yonedaEquiv, vtx_yonedaEquiv, edgeMap_zero, edgeMap_one] at step

/-- In a thin simplicial set, a vertex to which every vertex is related is final. -/
theorem isHomTerminal_of_thin {W : SSet.{u}} (H : Thin W) (t : W _⦋0⦌)
    (ht : ∀ x, H.R x t) : IsHomTerminal W t := fun x => by
  let D := expIhom Δ[1] W
  let ends : (ihom Δ[1]).obj W ⟶ W ⊗ W :=
    lift (lift (const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 _) ≫ (ihom.ev Δ[1]).app W)
      (lift (const (stdSimplex.obj₀Equiv.symm 1)) (𝟙 _) ≫ (ihom.ev Δ[1]).app W)
  let spot : Δ[0] ⟶ W ⊗ W := lift (const x) (const t)
  change trivialFibrations (toUnit (pullback ends spot))
  have ends_app (e : ((ihom Δ[1]).obj W) _⦋0⦌) :
      ends.app _ e = pair (D.ev (stdSimplex.obj₀Equiv.symm 0) e)
        (D.ev (stdSimplex.obj₀Equiv.symm 1) e) :=
    Prod.ext (lift_const_ev_app _ e) (lift_const_ev_app _ e)
  have spot_app (z : (Δ[0] : SSet.{u}) _⦋0⦌) : spot.app _ z = pair x t := by
    have left : (const x : Δ[0] ⟶ W).app _ z = x := const_app_zero _ _
    have right : (const t : Δ[0] ⟶ W).app _ z = t := const_app_zero _ _
    exact Prod.ext left right
  -- the fibre consists of the edges from `x` to `t`
  have legs (a : (pullback ends spot) _⦋0⦌) :
      D.ev (stdSimplex.obj₀Equiv.symm 0) ((pullback.fst ends spot).app _ a) = x ∧
        D.ev (stdSimplex.obj₀Equiv.symm 1) ((pullback.fst ends spot).app _ a) = t := by
    have glued := (ends_app _).symm.trans
      ((pullback_cond_app ends spot a).trans (spot_app _))
    exact ⟨congrArg Prod.fst glued, congrArg Prod.snd glued⟩
  -- any two of them agree
  have same (a b : (pullback ends spot) _⦋0⦌) : a = b := by
    refine pullback_ext' (D.ext₀ H.sep fun j => ?_) ((eq_pt _).trans (eq_pt _).symm)
    obtain ⟨i, hi⟩ := stdSimplex.obj₀Equiv.symm.surjective j
    subst hi
    fin_cases i
    exacts [(legs a).1.trans (legs b).1.symm, (legs a).2.trans (legs b).2.symm]
  -- and there is one, since `x` is related to `t`
  have meet : ends.app _ (D.vert (edgeMap H (ht x))) = spot.app _ pt := by
    rw [ends_app, spot_app, D.ev_vert, D.ev_vert, edgeMap_zero, edgeMap_one]
  let single : (pullback ends spot) _⦋0⦌ :=
    pullbackVertex (D.vert (edgeMap H (ht x))) pt meet
  have fibThin : Thin (pullback ends spot) :=
    thinPullback ends spot (D.thin H) thinPoint (sep_tensor H.sep H.sep)
  have isTerm : IsTerminal (pullback ends spot) :=
    IsTerminal.ofUniqueHom
      (fun S => fibThin.lift (fun _ => single) fun _ => fibThin.refl _)
      fun S m => fibThin.sep _ _ fun s => same _ _
  have : IsIso (toUnit (pullback ends spot)) :=
    ⟨⟨isTerm.from _, isTerm.hom_ext _ _,
      (CartesianMonoidalCategory.isTerminalTensorUnit).hom_ext _ _⟩⟩
  refine MorphismProperty.rlp_of_isIso _ _

section Cone

variable {K X : SSet.{u}}
variable (p : K ⟶ X)

variable {J W : SSet.{u}} (g : J ⟶ W)

theorem cone_leg (s : (coneSpace g) _⦋0⦌) (j : J _⦋0⦌) :
    (expSHom Δ[1] W).ev (stdSimplex.obj₀Equiv.symm 0) ((expIhom J _).ev j (coneLegs s)) =
        coneApex s ∧
      (expSHom Δ[1] W).ev (stdSimplex.obj₀Equiv.symm 1) ((expIhom J _).ev j (coneLegs s)) =
        g.app _ j := by
  have glued := pullback_cond_app _ _ s
  have diag : diagramVertex (g ≫ W.toEHomStdSimplexZero) =
      (expIhom J (sHom Δ[0] W)).vert (g ≫ W.toEHomStdSimplexZero) := rfl
  refine ⟨?_, ?_⟩
  · have start : ((ihom J).map (W.evVertex 0)).app _ (coneLegs s) =
        ((expIhom J (sHom Δ[0] W)).Φ.symm (snd J W ≫ W.toEHomStdSimplexZero)).app _
          (coneApex s) :=
      congrArg Prod.fst glued
    have seen := congrArg (fun a => (expSHom Δ[0] W).ev pt ((expIhom J _).ev j a)) start
    dsimp only at seen
    rw [expIhom_ev_map, evS_evVertex, ExpData.ev_symm_app, comp_app_apply] at seen
    exact seen.trans (evS_toE W _)
  · have finish : ((ihom J).map (W.evVertex 1)).app _ (coneLegs s) =
        (const (diagramVertex (g ≫ W.toEHomStdSimplexZero))).app _ (coneApex s) :=
      congrArg Prod.snd glued
    have seen := congrArg (fun a => (expSHom Δ[0] W).ev pt ((expIhom J _).ev j a)) finish
    dsimp only at seen
    rw [expIhom_ev_map, evS_evVertex, const_app_zero, diag, ExpData.ev_vert,
      comp_app_apply, evS_toE] at seen
    exact seen

/-- The cones over a diagram in a thin simplicial set form a thin simplicial set. -/
def thinCone (H : Thin W) : Thin (coneSpace g) :=
  thinPullback _ _ ((expIhom J _).thin ((expSHom Δ[1] W).thin H)) H
    (sep_tensor ((expIhom J _).thin ((expSHom Δ[0] W).thin H)).sep
      ((expIhom J _).thin ((expSHom Δ[0] W).thin H)).sep)

/-- Over a thin simplicial set, cones are related as soon as their apexes are. -/
theorem thinCone_rel (H : Thin W) (s t : (coneSpace g) _⦋0⦌)
    (hst : H.R (coneApex s) (coneApex t)) : (thinCone g H).R s t := by
  refine ⟨fun j e => ?_, hst⟩
  obtain ⟨d, hd⟩ := stdSimplex.obj₀Equiv.symm.surjective e
  subst hd
  change H.R ((expSHom Δ[1] W).ev _ ((expIhom J _).ev j (coneLegs s)))
    ((expSHom Δ[1] W).ev _ ((expIhom J _).ev j (coneLegs t)))
  have legS := cone_leg g s j
  have legT := cone_leg g t j
  obtain rfl | rfl : d = 0 ∨ d = 1 := by fin_cases d <;> simp
  · rw [legS.1, legT.1]
    exact hst
  · rw [legS.2, legT.2]
    exact H.refl _

/-- Over a thin simplicial set, a cone to whose apex the apex of each cone is related is a
limit. -/
theorem isLimitCone_of_thin (H : Thin W) (s : (coneSpace g) _⦋0⦌)
    (hs : ∀ t : (coneSpace g) _⦋0⦌, H.R (coneApex t) (coneApex s)) :
    IsLimitCone s :=
  isHomTerminal_of_thin (thinCone g H) s fun t => thinCone_rel g H t s (hs t)

/-- The legs of the cone with apex `w`: the edge from `w` to `g j` for each vertex `j`. -/
def coneLegsHom (H : Thin W) (w : W _⦋0⦌)
    (hw : ∀ j : J _⦋0⦌, H.R w (g.app _ j)) : J ⟶ sHom Δ[1] W :=
  ((expSHom Δ[1] W).thin H).lift (fun j => (expSHom Δ[1] W).vert (edgeMap H (hw j)))
    fun e c => by
      obtain ⟨d, hd⟩ := stdSimplex.obj₀Equiv.symm.surjective c
      subst hd
      obtain rfl | rfl : d = 0 ∨ d = 1 := by fin_cases d <;> simp
      · rw [ExpData.ev_vert, ExpData.ev_vert, edgeMap_zero, edgeMap_zero]
        exact H.refl w
      · rw [ExpData.ev_vert, ExpData.ev_vert, edgeMap_one, edgeMap_one]
        exact H.rel_app g e

theorem coneLegsHom_ev (H : Thin W) (w : W _⦋0⦌)
    (hw : ∀ j : J _⦋0⦌, H.R w (g.app _ j)) (j : J _⦋0⦌) (d : Fin 2) :
    (expSHom Δ[1] W).ev (stdSimplex.obj₀Equiv.symm d)
        ((expIhom J _).ev j ((expIhom J _).vert (coneLegsHom g H w hw))) =
      if d = 0 then w else g.app _ j := by
  rw [ExpData.ev_vert]
  rw [coneLegsHom]
  erw [Thin.lift_app]
  rw [ExpData.ev_vert]
  obtain rfl | rfl : d = 0 ∨ d = 1 := by fin_cases d <;> simp
  · rw [edgeMap_zero]
    rfl
  · rw [edgeMap_one]
    rfl

theorem mkCone_cond (H : Thin W) (w : W _⦋0⦌)
    (hw : ∀ j : J _⦋0⦌, H.R w (g.app _ j)) :
    (lift ((ihom J).map (W.evVertex 0)) ((ihom J).map (W.evVertex 1))).app _
        ((expIhom J _).vert (coneLegsHom g H w hw)) =
      (lift (curry (snd J W ≫ W.toEHomStdSimplexZero))
        (const (diagramVertex (g ≫ W.toEHomStdSimplexZero)))).app _ w := by
  have sep₀ : Sep (sHom Δ[0] W) := ((expSHom Δ[0] W).thin H).sep
  have diag : diagramVertex (g ≫ W.toEHomStdSimplexZero) =
      (expIhom J (sHom Δ[0] W)).vert (g ≫ W.toEHomStdSimplexZero) := rfl
  refine Prod.ext ?_ ?_
  · change ((ihom J).map (W.evVertex 0)).app _
        ((expIhom J _).vert (coneLegsHom g H w hw)) =
      ((expIhom J (sHom Δ[0] W)).Φ.symm (snd J W ≫ W.toEHomStdSimplexZero)).app _ w
    refine (expIhom J _).ext₀ sep₀ fun j => (expSHom Δ[0] W).ext₀ H.sep fun c => ?_
    rw [eq_pt c, expIhom_ev_map, evS_evVertex, coneLegsHom_ev,
      ExpData.ev_symm_app, comp_app_apply, evS_toE]
    rfl
  · change ((ihom J).map (W.evVertex 1)).app _
        ((expIhom J _).vert (coneLegsHom g H w hw)) =
      (const (diagramVertex (g ≫ W.toEHomStdSimplexZero))).app _ w
    refine (expIhom J _).ext₀ sep₀ fun j => (expSHom Δ[0] W).ext₀ H.sep fun c => ?_
    rw [eq_pt c, expIhom_ev_map, evS_evVertex, coneLegsHom_ev, const_app_zero, diag,
      ExpData.ev_vert, comp_app_apply,
      evS_toE]
    rfl

/-- The cone with apex `w` in a thin simplicial set, when `w` is related to every value of the
diagram. -/
def mkCone (H : Thin W) (w : W _⦋0⦌)
    (hw : ∀ j : J _⦋0⦌, H.R w (g.app _ j)) : (coneSpace g) _⦋0⦌ :=
  pullbackVertex ((expIhom J _).vert (coneLegsHom g H w hw)) w (mkCone_cond g H w hw)

theorem coneApex_mkCone (H : Thin W) (w : W _⦋0⦌)
    (hw : ∀ j : J _⦋0⦌, H.R w (g.app _ j)) : coneApex (mkCone g H w hw) = w :=
  pullbackVertex_snd _ _ _

end Cone

/-- The apex of any cone in a thin simplicial set is related to each value of the diagram. -/
theorem rel_coneApex {J W : SSet.{u}} {p : J ⟶ W} (H : Thin W)
    (s : (coneSpace p) _⦋0⦌) (j : J _⦋0⦌) : H.R (coneApex s) (p.app _ j) := by
  have leg := cone_leg p s j
  have step := ExpData.rel_ev (expSHom Δ[1] W) H ((expIhom J _).ev j (coneLegs s))
    (yonedaEquiv (𝟙 Δ[1]))
  rw [vtx_yonedaEquiv, vtx_yonedaEquiv] at step
  erw [leg.1, leg.2] at step
  exact step

end ThinTools

namespace Model

universe u

open ThinTools

theorem uncurry_app_pair {J Y S : SSet.{u}} (r : S ⟶ (ihom J).obj Y)
    (j : J _⦋0⦌) (s : S _⦋0⦌) :
    (uncurry r).app _ (pair j s) = (expIhom J Y).ev j (r.app _ s) :=
  (expIhom J Y).Φ_app r j s

theorem vtx_squareTriangle {W : SSet.{u}} (r : Δ[1] ⊗ Δ[1] ⟶ W)
    (d : Fin 2) (c : Fin 3) :
    vtx (squareTriangle r d) c =
      r.app _ (pair
        (vtx (stdSimplex.triangle 0 (1 - d) 1 (Fin.zero_le _) (Fin.le_last _)) c)
        (vtx (stdSimplex.triangle 0 d 1 (Fin.zero_le _) (Fin.le_last _)) c)) := by
  rw [squareTriangle]
  rw [vtx_yonedaEquiv]
  rfl

/-- The vertices of the `2`-simplex of a `CompStruct` are the three given ones, in order. -/
theorem vtx_compStruct {W : SSet.{u}} {a b c : W _⦋0⦌}
    {r : Edge a b} {s : Edge b c} {t : Edge a c} (h : Edge.CompStruct r s t) :
    vtx h.simplex 0 = a ∧ vtx h.simplex 1 = b ∧ vtx h.simplex 2 = c := by
  refine ⟨?_, ?_, ?_⟩
  · calc
      vtx h.simplex 0 = vtx (W.δ 2 h.simplex) 0 :=
        (vtx_map (SimplexCategory.δ 2) h.simplex 0).symm
      _ = a := by rw [← δ_one_eq_vtx, h.d₂, r.src_eq]
  · calc
      vtx h.simplex 1 = vtx (W.δ 2 h.simplex) 1 :=
        (vtx_map (SimplexCategory.δ 2) h.simplex 1).symm
      _ = b := by rw [← δ_zero_eq_vtx, h.d₂, r.tgt_eq]
  · calc
      vtx h.simplex 2 = vtx (W.δ 0 h.simplex) 1 :=
        (vtx_map (SimplexCategory.δ 0) h.simplex 1).symm
      _ = c := by rw [← δ_zero_eq_vtx, h.d₀, s.tgt_eq]

/-- The vertices of an edge from `a` to `b` are `a` and `b`. -/
theorem vtx_edge {W : SSet.{u}} {a b : W _⦋0⦌} (r : Edge a b) :
    vtx r.edge 0 = a ∧ vtx r.edge 1 = b :=
  ⟨(δ_one_eq_vtx _).symm.trans r.src_eq, (δ_zero_eq_vtx _).symm.trans r.tgt_eq⟩

/-- The naturality square of a cone is constant at the apex on the side `(0, -)`. -/
theorem coneSquare_app_zero {J W : SSet.{u}} {p : J ⟶ W}
    (s : (coneSpace p) _⦋0⦌) (r : Δ[1] ⟶ J) (c : (Δ[1] : SSet.{u}) _⦋0⦌) :
    (coneSquare s r).app _ (pair (stdSimplex.obj₀Equiv.symm 0) c) =
      coneApex s := by
  have leg := cone_leg p s (r.app _ c)
  rw [coneSquare]
  rw [uncurry_app_pair, comp_app_apply]
  change (expIhom Δ[1] W).ev _
    ((uncurry (yonedaEquiv.symm (coneLegs s))).app _ (pair (r.app _ c) _)) = _
  erw [uncurry_app_pair,
    yonedaEquiv_symm_app_zero]
  exact leg.1

/-- The naturality square of a cone along `r` restricts to the diagram along `r` on the side
`(1, -)`. -/
theorem coneSquare_app_one {J W : SSet.{u}} {p : J ⟶ W}
    (s : (coneSpace p) _⦋0⦌) (r : Δ[1] ⟶ J) (c : (Δ[1] : SSet.{u}) _⦋0⦌) :
    (coneSquare s r).app _ (pair (stdSimplex.obj₀Equiv.symm 1) c) =
      p.app _ (r.app _ c) := by
  have leg := cone_leg p s (r.app _ c)
  rw [coneSquare]
  rw [uncurry_app_pair, comp_app_apply]
  change (expIhom Δ[1] W).ev _
    ((uncurry (yonedaEquiv.symm (coneLegs s))).app _ (pair (r.app _ c) _)) = _
  erw [uncurry_app_pair,
    yonedaEquiv_symm_app_zero]
  exact leg.2

/-- Each vertex of the horn `Λ[2, 2]` lies on one of its two edges. -/
theorem horn₂₂_vertex (c : (Λ[2, 2] : SSet.{u}) _⦋0⦌) :
    (∃ d, c = horn₂₂.ι₀₂.app _ (stdSimplex.obj₀Equiv.symm d)) ∨
      ∃ d, c = horn₂₂.ι₁₂.app _ (stdSimplex.obj₀Equiv.symm d) := by
  obtain ⟨v, hv⟩ := c
  obtain ⟨i, hi⟩ := stdSimplex.obj₀Equiv.symm.surjective v
  subst hi
  fin_cases i
  · exact .inl ⟨0, rfl⟩
  · exact .inr ⟨0, rfl⟩
  · exact .inl ⟨1, rfl⟩

/-- The cospan given by `r` and `t` has the vertices of `r` along the edge `ι₀₂` of the horn. -/
theorem hornCospan_ι₀₂ {W : SSet.{u}} {a b c : W _⦋0⦌}
    (r : Edge a c) (t : Edge b c) (d : Fin 2) :
    (hornCospan r t).app _ (horn₂₂.ι₀₂.app _ (stdSimplex.obj₀Equiv.symm d)) =
      vtx r.edge d := by
  rw [hornCospan, ← comp_app_apply, horn₂₂.isPushout.inl_desc,
    yonedaEquiv_symm_app_vtx]

/-- The cospan given by `r` and `t` has the vertices of `t` along the edge `ι₁₂` of the horn. -/
theorem hornCospan_ι₁₂ {W : SSet.{u}} {a b c : W _⦋0⦌}
    (r : Edge a c) (t : Edge b c) (d : Fin 2) :
    (hornCospan r t).app _ (horn₂₂.ι₁₂.app _ (stdSimplex.obj₀Equiv.symm d)) =
      vtx t.edge d := by
  rw [hornCospan, ← comp_app_apply, horn₂₂.isPushout.inr_desc,
    yonedaEquiv_symm_app_vtx]

/-- A simplicial set whose map to the point is a trivial fibration has a vertex, obtained by
lifting against `∅ ⟶ Δ[0]`. -/
theorem nonempty_of_trivialFibrations {S : SSet.{u}}
    (hS : trivialFibrations (toUnit S)) : Nonempty (S _⦋0⦌) := by
  have lifts := hS (⊥ : (Δ[0] : SSet.{u}).Subcomplex).ι
    (MorphismProperty.monomorphisms.infer_property _)
  have sq : CommSq (Subcomplex.isInitialBot.to S)
      (⊥ : (Δ[0] : SSet.{u}).Subcomplex).ι (toUnit S) (toUnit Δ[0]) :=
    { w := CartesianMonoidalCategory.toUnit_unique _ _ }
  exact ⟨yonedaEquiv sq.lift⟩

/-- A vertex of the mapping space from `x` to `y` yields an edge from `x` to `y`. -/
theorem exists_edge_of_homSpace {W : SSet.{u}} {x y : W _⦋0⦌}
    (c : (homSpace W x y) _⦋0⦌) :
    ∃ d : W _⦋1⦌, W.δ 1 d = x ∧ W.δ 0 d = y := by
  unfold homSpace at c
  let m := yonedaEquiv.symm c
  have fixed : const (yonedaEquiv (m ≫ pullback.fst _ _)) =
      m ≫ pullback.fst _ _ := by rw [← yonedaEquiv_symm_zero, Equiv.symm_apply_apply]
  -- evaluating at a vertex is restricting the evaluated edge to it
  have at_vertex (z : (Δ[1] : SSet.{u}) _⦋0⦌) :
      const z ≫ lift (𝟙 Δ[1]) (const (yonedaEquiv (m ≫ pullback.fst _ _))) =
        m ≫ pullback.fst _ _ ≫ lift (const z) (𝟙 _) := by
    refine CartesianMonoidalCategory.hom_ext _ _
      (by simp only [lift_fst, comp_const, Category.assoc, Category.comp_id]) ?_
    simp only [lift_snd, comp_const, Category.assoc, Category.comp_id]
    exact fixed
  have glued := m ≫= pullback.condition
  have source := glued =≫ fst _ _
  have target := glued =≫ snd _ _
  simp only [Category.assoc, lift_fst, lift_snd, comp_const] at source target
  refine ⟨yonedaEquiv (lift (𝟙 Δ[1]) (const (yonedaEquiv (m ≫ pullback.fst _ _))) ≫
    (ihom.ev Δ[1]).app W), ?_, ?_⟩
  · rw [← stdSimplex.yonedaEquiv_δ_comp, stdSimplex.δ_one_eq_const,
      reassoc_of% (at_vertex _), source, yonedaEquiv_const]
  · rw [← stdSimplex.yonedaEquiv_δ_comp, stdSimplex.δ_zero_eq_const,
      reassoc_of% (at_vertex _), target, yonedaEquiv_const]

/-- In a thin simplicial set, the apex of each cone is related to that of a limit cone. -/
theorem rel_apex_of_isLimitCone {J W : SSet.{u}} {p : J ⟶ W} (H : Thin W)
    {s : (coneSpace p) _⦋0⦌} (hs : IsLimitCone s) (t : (coneSpace p) _⦋0⦌) :
    H.R (coneApex t) (coneApex s) := by
  obtain ⟨m⟩ : Nonempty ((homSpace (coneSpace p) t s) _⦋0⦌) :=
    nonempty_of_trivialFibrations (hs t)
  obtain ⟨d, source, target⟩ := exists_edge_of_homSpace m
  have step := H.rel ((pullback.snd _ _ : coneSpace p ⟶ W).app _ d)
  rw [← vtx_app, ← vtx_app, ← δ_one_eq_vtx, ← δ_zero_eq_vtx, source, target] at step
  exact step

/-- An edge of a thin simplicial set joins related vertices. -/
theorem rel_of_edge {W : SSet.{u}} (H : Thin W) {x y : W _⦋0⦌}
    (r : Edge x y) : H.R x y := by
  have ends := vtx_edge r
  have step := H.rel r.edge
  rwa [ends.1, ends.2] at step

variable {P : Type u}
variable [LinearOrder P]

/- Squares in the nerve of `P` have corner `k`, with `k ⟶ a ⟶ e` and `k ⟶ b ⟶ e` as their sides and
`ke` as their diagonal. -/
variable {k a b e : (nerve P) _⦋0⦌}
variable {kb : Edge k b} {be : Edge b e} {ka : Edge k a} {ae : Edge a e} {ke : Edge k e}

/-- For nerves of linear orders: let `k ⟶ a ⟶ e` and `k ⟶ b ⟶ e` form a commutative square. If
every common lower bound of `a` and `b` is at most `k`, then the square is a pullback. -/
theorem isPullbackSquare_of_le
    (α : Edge.CompStruct kb be ke) (β : Edge.CompStruct ka ae ke)
    (greatest : ∀ w : P, w ≤ nerveEquiv a → w ≤ nerveEquiv b → w ≤ nerveEquiv k) :
    IsPullbackSquare α β := by
  let H := thinNerve P
  have hae := vtx_edge ae
  have hbe := vtx_edge be
  have hke := vtx_edge ke
  -- `k` lies below each vertex of the cospan
  have ae₀ : H.R k (vtx ae.edge 0) := by rw [hae.1]; exact rel_of_edge H ka
  have ae₁ : H.R k (vtx ae.edge 1) := by rw [hae.2]; exact rel_of_edge H ke
  have be₀ : H.R k (vtx be.edge 0) := by rw [hbe.1]; exact rel_of_edge H kb
  have be₁ : H.R k (vtx be.edge 1) := by rw [hbe.2]; exact rel_of_edge H ke
  have under (c : (Λ[2, 2] : SSet.{u}) _⦋0⦌) : H.R k ((hornCospan ae be).app _ c) := by
    rcases horn₂₂_vertex c with ⟨i, rfl⟩ | ⟨i, rfl⟩
    · rw [hornCospan_ι₀₂]
      fin_cases i
      exacts [ae₀, ae₁]
    · rw [hornCospan_ι₁₂]
      fin_cases i
      exacts [be₀, be₁]
  -- the cone with apex `k`, which is a limit cone
  let cone := mkCone (hornCospan ae be) H k under
  have tip : coneApex cone = k := coneApex_mkCone _ _ _ _
  have universal : IsLimitCone cone := by
    refine isLimitCone_of_thin _ H cone fun w => ?_
    have wa := rel_coneApex H w (horn₂₂.ι₀₂.app _ (stdSimplex.obj₀Equiv.symm 0))
    have wb := rel_coneApex H w (horn₂₂.ι₁₂.app _ (stdSimplex.obj₀Equiv.symm 0))
    rw [hornCospan_ι₀₂, hae.1] at wa
    rw [hornCospan_ι₁₂, hbe.1] at wb
    rw [tip]
    exact greatest _ wa wb
  -- the two triangles of a naturality square are recognised by their vertices
  have upper (r : Δ[1] ⟶ Λ[2, 2]) (w : (nerve P) _⦋2⦌) (w₀ : k = vtx w 0)
      (w₁ : (hornCospan ae be).app _ (r.app _ (stdSimplex.obj₀Equiv.symm 0)) = vtx w 1)
      (w₂ : (hornCospan ae be).app _ (r.app _ (stdSimplex.obj₀Equiv.symm 1)) = vtx w 2) :
      squareTriangle (coneSquare cone r) 0 = w := by
    refine Sep.ext H.sep fun i => ?_
    rw [vtx_squareTriangle]
    fin_cases i
    · exact (coneSquare_app_zero cone r _).trans (tip.trans w₀)
    · exact (coneSquare_app_one cone r _).trans w₁
    · exact (coneSquare_app_one cone r _).trans w₂
  have lower (r : Δ[1] ⟶ Λ[2, 2]) (w : (nerve P) _⦋2⦌) (w₀ : k = vtx w 0)
      (w₁ : k = vtx w 1)
      (w₂ : (hornCospan ae be).app _ (r.app _ (stdSimplex.obj₀Equiv.symm 1)) = vtx w 2) :
      squareTriangle (coneSquare cone r) 1 = w := by
    refine Sep.ext H.sep fun i => ?_
    rw [vtx_squareTriangle]
    fin_cases i
    · exact (coneSquare_app_zero cone r _).trans (tip.trans w₀)
    · exact (coneSquare_app_zero cone r _).trans (tip.trans w₁)
    · exact (coneSquare_app_one cone r _).trans w₂
  -- vertices of the degenerate triangle on the diagonal
  have deg₀ : vtx ((nerve P).σ 0 ke.edge) 0 = k :=
    (vtx_map (SimplexCategory.σ 0) ke.edge 0).trans hke.1
  have deg₁ : vtx ((nerve P).σ 0 ke.edge) 1 = k :=
    (vtx_map (SimplexCategory.σ 0) ke.edge 1).trans hke.1
  have deg₂ : vtx ((nerve P).σ 0 ke.edge) 2 = e :=
    (vtx_map (SimplexCategory.σ 0) ke.edge 2).trans hke.2
  obtain ⟨α₀, α₁, α₂⟩ := vtx_compStruct α
  obtain ⟨β₀, β₁, β₂⟩ := vtx_compStruct β
  refine ⟨cone, upper _ _ ?_ ?_ ?_, lower _ _ ?_ ?_ ?_, upper _ _ ?_ ?_ ?_,
    lower _ _ ?_ ?_ ?_, universal⟩
  · exact β₀.symm
  · exact ((hornCospan_ι₀₂ ae be 0).trans hae.1).trans β₁.symm
  · exact ((hornCospan_ι₀₂ ae be 1).trans hae.2).trans β₂.symm
  · exact deg₀.symm
  · exact deg₁.symm
  · exact ((hornCospan_ι₀₂ ae be 1).trans hae.2).trans deg₂.symm
  · exact α₀.symm
  · exact ((hornCospan_ι₁₂ ae be 0).trans hbe.1).trans α₁.symm
  · exact ((hornCospan_ι₁₂ ae be 1).trans hbe.2).trans α₂.symm
  · exact deg₀.symm
  · exact deg₁.symm
  · exact ((hornCospan_ι₁₂ ae be 1).trans hbe.2).trans deg₂.symm

/-- Cospans `p ⟶ q ⟵ r` in the nerve of a linear order admit pullbacks; the corner is
`min p r`. -/
theorem exists_isPullbackSquare {p q r : (nerve P) _⦋0⦌}
    (s : Edge p q) (t : Edge r q) :
    ∃ (c : (nerve P) _⦋0⦌) (cr : Edge c r) (cp : Edge c p) (cq : Edge c q)
      (α : Edge.CompStruct cr t cq) (β : Edge.CompStruct cp s cq),
      IsPullbackSquare α β := by
  obtain ⟨i, rfl⟩ := nerveEquiv.symm.surjective p
  obtain ⟨j, rfl⟩ := nerveEquiv.symm.surjective q
  obtain ⟨l, rfl⟩ := nerveEquiv.symm.surjective r
  obtain ⟨ij, rfl⟩ := nerve.edgeMk_surjective s
  obtain ⟨lj, rfl⟩ := nerve.edgeMk_surjective t
  let m := min i l
  let mj : m ⟶ j := homOfLE ((min_le_left i l).trans (leOfHom ij))
  obtain ⟨α⟩ := (nerve.nonempty_compStruct_iff (homOfLE (min_le_right i l : m ≤ l)) lj mj).2
    (Subsingleton.elim _ _)
  obtain ⟨β⟩ := (nerve.nonempty_compStruct_iff (homOfLE (min_le_left i l : m ≤ i)) ij mj).2
    (Subsingleton.elim _ _)
  refine ⟨_, _, _, _, α, β, isPullbackSquare_of_le α β fun w wi wl => ?_⟩
  simp only [Equiv.apply_symm_apply] at wi wl ⊢
  exact le_min wi wl

variable {α : Edge.CompStruct kb be ke} {β : Edge.CompStruct ka ae ke}

/-- The corner `k` of a pullback square in the nerve of a linear order is the minimum of `a` and
`b`: any common lower bound of these two is at most `k`. -/
theorem le_of_isPullbackSquare (cart : IsPullbackSquare α β) (w : P)
    (wa : w ≤ nerveEquiv a) (wb : w ≤ nerveEquiv b) :
    w ≤ nerveEquiv k := by
  let H := thinNerve P
  obtain ⟨z, rfl⟩ : ∃ z : (nerve P) _⦋0⦌, nerveEquiv z = w := nerveEquiv.surjective w
  obtain ⟨cone, tri, -, -, -, universal⟩ := cart
  have tip : coneApex cone = k := by
    have corner := congrArg (fun s => vtx s 0) tri
    simp only [vtx_squareTriangle] at corner
    exact (coneSquare_app_zero cone _ _).symm.trans (corner.trans (vtx_compStruct β).1)
  have za : H.R z a := wa
  have zb : H.R z b := wb
  have ze : H.R z e := H.trans za (rel_of_edge H ae)
  have ae₀ : H.R z (vtx ae.edge 0) := by rw [(vtx_edge ae).1]; exact za
  have ae₁ : H.R z (vtx ae.edge 1) := by rw [(vtx_edge ae).2]; exact ze
  have be₀ : H.R z (vtx be.edge 0) := by rw [(vtx_edge be).1]; exact zb
  have be₁ : H.R z (vtx be.edge 1) := by rw [(vtx_edge be).2]; exact ze
  have under (c : (Λ[2, 2] : SSet.{u}) _⦋0⦌) : H.R z ((hornCospan ae be).app _ c) := by
    rcases horn₂₂_vertex c with ⟨i, rfl⟩ | ⟨i, rfl⟩
    · rw [hornCospan_ι₀₂]
      fin_cases i
      exacts [ae₀, ae₁]
    · rw [hornCospan_ι₁₂]
      fin_cases i
      exacts [be₀, be₁]
  have bound := rel_apex_of_isLimitCone H universal (mkCone (hornCospan ae be) H z under)
  rw [coneApex_mkCone, tip] at bound
  exact bound

/-- Identity edges (the invertible maps) of the nerve of a linear order are stable under
pullback. -/
theorem eq_of_isPullbackSquare (cart : IsPullbackSquare α β)
    (same : nerveEquiv a = nerveEquiv e) :
    nerveEquiv k = nerveEquiv b := by
  have k_le : nerveEquiv k ≤ nerveEquiv b := rel_of_edge (thinNerve P) kb
  have b_le : nerveEquiv b ≤ nerveEquiv e := rel_of_edge (thinNerve P) be
  refine le_antisymm k_le ?_
  exact le_of_isPullbackSquare cart _ (b_le.trans same.symm.le) le_rfl

end Model

open ThinTools Model

/-- The vertex `1` of `N(Fin 2)`, which is its final object. -/
abbrev top2 :
    (nerve (Fin 2)) _⦋0⦌ :=
  nerveEquiv.symm 1

/-- The edges of `N(Fin 2)` whose two endpoints agree. Since `Fin 2` is a poset, these identities
are exactly the invertible maps. -/
def isoEdges2 :
    Set ((nerve (Fin 2)) _⦋1⦌) :=
  {d | ComposableArrows.left (n := 1) d =
    ComposableArrows.right (n := 1) d}

/-- Membership in `isoEdges2` means being an isomorphism of the poset `Fin 2`. -/
theorem mem_isoEdges2_iff (d : (nerve (Fin 2)) _⦋1⦌) :
    d ∈ isoEdges2 ↔ IsIso (d.hom : d.left ⟶ d.right) := by
  constructor
  · intro same
    refine ⟨homOfLE (le_of_eq same.symm), ?_, ?_⟩
    all_goals exact Subsingleton.elim _ _
  · intro invertible
    exact le_antisymm (leOfHom d.hom) (leOfHom (inv d.hom))

theorem mem_isoEdges2 {p q : (nerve (Fin 2)) _⦋0⦌}
    (r : Edge p q) :
    r.edge ∈ isoEdges2 ↔ nerveEquiv p = nerveEquiv q := by
  have source := nerve.left_edge r
  have target := nerve.right_edge r
  constructor
  · intro same
    exact source.symm.trans (same.trans target)
  · intro same
    exact source.trans (same.trans target.symm)

theorem isHomTerminal_top2 : IsHomTerminal (nerve (Fin 2)) top2 := by
  refine isHomTerminal_of_thin (thinNerve (Fin 2)) top2 fun w => ?_
  change nerveEquiv w ≤ nerveEquiv (nerveEquiv.symm (1 : Fin 2))
  rw [Equiv.apply_symm_apply]
  exact Fin.le_last _

/-- The triple `(1, invertible maps, all maps)` on `N(Fin 2)`, an instance of Example 7.5.9.
Original citation: Cisinski, Higher Categories and Homotopical Algebra, Example 7.5.9.
See more: Bunk, An ∞-Categorical Localisation Functor for Diagrams of Simplicial Sets,
arXiv:2207.14608, Definitions A.1, A.2, A.5; Remark 4.5; Rădulescu-Banu, Cofibrations in homotopy
theory, arXiv:math/0610009.
Catalogue: ht-def-fibration-category. -/
def fibrationData2 :
    FibrationData (nerve (Fin 2)) :=
  ⟨top2, isoEdges2, Set.univ⟩

theorem fibrationData2_weakEquivalences :
    fibrationData2.weakEquivalences = isoEdges2 :=
  rfl

/-- The class of all maps of `N(Fin 2)` is a class of fibrations with respect to the final object
`1`. Finite limits exist here: `1` is final and pull-backs are given by minima.
Original citation: Cisinski, Higher Categories and Homotopical Algebra, Example 7.5.9.
See more: Bunk, An ∞-Categorical Localisation Functor for Diagrams of Simplicial Sets,
arXiv:2207.14608, Definitions A.1, A.2, A.5; Remark 4.5; Rădulescu-Banu, Cofibrations in homotopy
theory, arXiv:math/0610009.
Catalogue: ht-def-class-of-fibrations. -/
theorem isClassOfFibrations2 : IsClassOfFibrations top2
    (Set.univ : Set ((nerve (Fin 2)) _⦋1⦌)) where
  quasicategory := inferInstance
  isHomTerminal :=
    isHomTerminal_top2
  id_mem _ := trivial
  comp_mem := by
    intros
    trivial
  exists_isPullbackSquare := by
    intro a e b s t _ _ _ _
    exact exists_isPullbackSquare s t
  mem_of_isPullbackSquare := by
    intros
    trivial

/-- `N(Fin 2)` with `fibrationData2` satisfies `IsFibrationCategory`: it is an ∞-category with weak
equivalences and fibrations, the weak equivalences being the invertible edges as in Example 7.5.9.
Original citation: Cisinski, Higher Categories and Homotopical Algebra, Example 7.5.9.
See more: Bunk, An ∞-Categorical Localisation Functor for Diagrams of Simplicial Sets,
arXiv:2207.14608, Definitions A.1, A.2, A.5; Remark 4.5; Rădulescu-Banu, Cofibrations in homotopy
theory, arXiv:math/0610009.
Catalogue: ht-def-fibration-category. -/
theorem isFibrationCategory2 :
    fibrationData2.IsFibrationCategory where
  toIsClassOfFibrations :=
    isClassOfFibrations2
  id_mem_weakEquivalences w := (mem_isoEdges2 (Edge.id w)).mpr rfl
  twoOutOfThree := by
    intro a b c r s t _
    simp only [mem_isoEdges2, fibrationData2_weakEquivalences]
    refine ⟨fun p q => ?_, fun p q => ?_, fun p q => ?_⟩
    · exact p.trans q
    · exact p.symm.trans q
    · exact q.trans p.symm
  weakEquivalences_of_isPullbackSquare :=
    @fun k a b e kb be ka ae ke α β cart _ same _ _ _ => by
      rw [fibrationData2_weakEquivalences, mem_isoEdges2] at same ⊢
      exact eq_of_isPullbackSquare cart same
  factorization := by
    intro a b r _
    refine ⟨a, Edge.id a, r, ?_, trivial, ⟨Edge.CompStruct.idComp r⟩⟩
    exact (mem_isoEdges2 (Edge.id a)).mpr rfl

/-- The initial vertex `0` of `N(Fin 2)`. -/
abbrev bot2 :
    (nerve (Fin 2)) _⦋0⦌ :=
  nerveEquiv.symm 0

/-- The edge of `N(Fin 2)` from a vertex `w` to the final vertex `1`. -/
def toTop2 (w : (nerve (Fin 2)) _⦋0⦌) :
    Edge w top2 :=
  nerve.homEquiv.symm <| homOfLE <| Fin.le_last _

/-- Parallel edges of `N(Fin 2)` coincide, as `Fin 2` is a poset. -/
theorem edge_eq2 {p q : (nerve (Fin 2)) _⦋0⦌} (r s : Edge p q) : r = s := by
  apply nerve.homEquiv.injective
  exact Subsingleton.elim _ _

/-- All vertices of `N(Fin 2)` are fibrant in Example 7.5.9, because every map is a fibration. -/
theorem isFibrant2 (w : (nerve (Fin 2)) _⦋0⦌) :
    fibrationData2.IsFibrant w :=
  ⟨toTop2 w, trivial⟩

/-- The structure `fibrationData2` of Example 7.5.9 turns `N(Fin 2)` into an ∞-category of fibrant
objects.
Original citation: Cisinski, Higher Categories and Homotopical Algebra, Example 7.5.9.
See more: Bunk, An ∞-Categorical Localisation Functor for Diagrams of Simplicial Sets,
arXiv:2207.14608, Definitions A.1, A.2, A.5; Remark 4.5; Rădulescu-Banu, Cofibrations in homotopy
theory, arXiv:math/0610009.
Catalogue: ht-def-category-of-fibrant-objects. -/
theorem isCategoryOfFibrantObjects2 :
    fibrationData2.IsCategoryOfFibrantObjects :=
  { toIsFibrationCategory := isFibrationCategory2, isFibrant := isFibrant2 }

/-- Identity edges of `N(Fin 2)` are weak equivalences in Example 7.5.9. -/
theorem id_mem_weakEquivalences2 (w : (nerve (Fin 2)) _⦋0⦌) :
    (Edge.id w).edge ∈ fibrationData2.weakEquivalences :=
  (mem_isoEdges2 (Edge.id w)).mpr rfl

/-- The square over `t : 0 ⟶ 1` with identities as projections is Cartesian, so that in `N(Fin 2)`
the product `0 × 0` is `min 0 0 = 0`. -/
theorem isPullbackSquare_bot2 : IsPullbackSquare
    (Edge.CompStruct.idComp (toTop2 bot2)) (Edge.CompStruct.idComp (toTop2 bot2)) :=
  isPullbackSquare_of_le _ _ fun _ _ below => below

/-- A path object for the vertex `0` of `N(Fin 2)`, which is not the final object, in the setting of
Example 7.5.9: it is `0 --1--> 0 --(1,1)--> 0 × 0 = 0`. As 7.5.13 demands, `1_0` is a weak
equivalence and `(1, 1)` is a fibration, the latter because all maps are.
Original citation: Cisinski, Higher Categories and Homotopical Algebra, 7.5.13.
See more: Rădulescu-Banu, Cofibrations in homotopy theory, arXiv:math/0610009, Definition 1.5.1;
Riehl, Homotopical categories: from model categories to (∞,1)-categories, arXiv:1904.00886,
Definition 3.3.4.
Catalogue: ht-def-path-object. -/
def pathObject2 :
    fibrationData2.PathObject bot2 where
  prod := bot2
  fst := Edge.id bot2
  snd := Edge.id bot2
  toFinal := toTop2 bot2
  prodToFinal := toTop2 bot2
  τ₁ := .idComp (toTop2 bot2)
  τ₂ := .idComp (toTop2 bot2)
  isPullbackSquare :=
    isPullbackSquare_bot2
  P := bot2
  ι := Edge.id bot2
  p := Edge.id bot2
  p₀ := Edge.id bot2
  p₁ := Edge.id bot2
  diag := Edge.id bot2
  p_fst := ⟨.idCompId bot2⟩
  p_snd := ⟨.idCompId bot2⟩
  diag_fst := ⟨.idCompId bot2⟩
  diag_snd := ⟨.idCompId bot2⟩
  ι_p := ⟨.idCompId bot2⟩
  ι_mem :=
    id_mem_weakEquivalences2 bot2
  p_mem := trivial

/-- The trivial cleavage for Example 7.5.9 in `N(Fin 2)`. All objects are fibrant and all maps are
fibrations, so one may take `R = 1`, `S(u) = x`, `σ(u) = q(u) = 1_x` and `p(u) = u`.
Original citation: Cisinski, Higher Categories and Homotopical Algebra, Lemma 7.5.15.
See more: Bunk, An ∞-Categorical Localisation Functor for Diagrams of Simplicial Sets,
arXiv:2207.14608.
Catalogue: ht-def-cleavage-of-an-category-with-weak-equivalences-and-fibration. -/
def cleavage2 :
    fibrationData2.Cleavage where
  rep a := a
  toRep a := Edge.id a
  toRep_mem :=
    id_mem_weakEquivalences2
  isFibrant_rep := isFibrant2
  toRep_of_isFibrant _ _ := rfl
  spanObj a _ _ := a
  spanι a _ _ := Edge.id a
  spanFst a _ _ := Edge.id a
  spanSnd _ _ e := e
  spanι_mem a _ _ := id_mem_weakEquivalences2 a
  spanFst_mem _ _ _ := trivial
  spanSnd_mem _ _ _ := trivial
  spanι_spanFst a _ _ := ⟨Edge.CompStruct.idCompId a⟩
  spanι_spanSnd _ _ e := ⟨e, ⟨Edge.CompStruct.idComp e⟩, ⟨Edge.CompStruct.compId e⟩⟩
  spanFst_id _ := rfl
  spanSnd_id _ := rfl

/-- A second structure on `N(Fin 2)`, again with final object `1`: every map is a weak equivalence,
while the fibrations are just the identities. Only `1` is fibrant here. -/
def fibrationDataId2 :
    FibrationData (nerve (Fin 2)) :=
  ⟨top2, Set.univ, isoEdges2⟩

/-- The only vertex that can be fibrant for `fibrationDataId2` is the final one, `1`. -/
theorem eq_top2_of_isFibrant {w : (nerve (Fin 2)) _⦋0⦌}
    (fib : fibrationDataId2.IsFibrant w) :
    w = top2 := by
  obtain ⟨e, he⟩ := fib
  refine nerveEquiv.injective ?_
  exact (mem_isoEdges2 e).1 he

/-- The structure `fibrationDataId2` (all maps weak equivalences, identities as fibrations) makes
`N(Fin 2)` an ∞-category with weak equivalences and fibrations (`IsFibrationCategory`); its
object `0` fails to be fibrant. -/
theorem isFibrationCategoryId2 :
    fibrationDataId2.IsFibrationCategory where
  quasicategory := inferInstance
  isHomTerminal :=
    isHomTerminal_top2
  id_mem a := (mem_isoEdges2 (Edge.id a)).2 rfl
  comp_mem := by
    intro a b c f g k _ hf hg
    have hab := (mem_isoEdges2 f).1 hf
    have hbc := (mem_isoEdges2 g).1 hg
    exact (mem_isoEdges2 k).2 (hab.trans hbc)
  exists_isPullbackSquare := by
    intro a b b' f v _ _ _ _
    exact exists_isPullbackSquare f v
  mem_of_isPullbackSquare := by
    intro a' a b' b f' v u f k σ₁ σ₂ hsq hf _ _ _
    have hab := (mem_isoEdges2 f).1 hf
    exact (mem_isoEdges2 f').2 (eq_of_isPullbackSquare hsq hab)
  id_mem_weakEquivalences := fun _ => trivial
  twoOutOfThree := by
    intros
    refine ⟨?_, ?_, ?_⟩ <;> exact fun _ _ => trivial
  weakEquivalences_of_isPullbackSquare := by
    intros
    trivial
  factorization := by
    intro a b f hb
    have hb' := eq_top2_of_isFibrant hb
    subst hb'
    refine ⟨top2, f, Edge.id top2, trivial, ?_, ?_⟩
    · exact (mem_isoEdges2 (Edge.id top2)).2 rfl
    · exact ⟨Edge.CompStruct.compId f⟩

/-- With respect to `fibrationDataId2`, the vertex `0` of `N(Fin 2)` is not fibrant. -/
theorem not_isFibrant_bot2 : ¬ fibrationDataId2.IsFibrant bot2 := by
  intro h
  have key := congrArg nerveEquiv (eq_top2_of_isFibrant h)
  exact absurd key (by simp)

/-- A cleavage for `fibrationDataId2` that is not the identity. Each `x` is replaced by `R(x) = 1`
along `j_x : x ⟶ 1`, and a map `u : x ⟶ y` is assigned the span `1 ⟵1− 1 −1⟶ 1` together with
`σ(u) = j_x`. In particular the non-fibrant object `0` is moved.
Original citation: Cisinski, Higher Categories and Homotopical Algebra, p. 376.
See more: Bunk, An ∞-Categorical Localisation Functor for Diagrams of Simplicial Sets,
arXiv:2207.14608.
Catalogue: ht-def-cleavage-of-an-category-with-weak-equivalences-and-fibration. -/
def cleavageId2 :
    fibrationDataId2.Cleavage where
  rep _ := top2
  toRep a := toTop2 a
  toRep_mem _ := trivial
  isFibrant_rep _ :=
    ⟨Edge.id top2, (mem_isoEdges2 (Edge.id top2)).mpr rfl⟩
  toRep_of_isFibrant a ha := by
    have ha' := eq_top2_of_isFibrant ha
    subst ha'
    have loop : toTop2 top2 = Edge.id top2 := edge_eq2 _ _
    rw [loop]
  spanObj _ _ _ := top2
  spanι a _ _ := toTop2 a
  spanFst _ _ _ := Edge.id top2
  spanSnd _ _ _ := Edge.id top2
  spanι_mem _ _ _ := trivial
  spanFst_mem _ _ _ :=
    (mem_isoEdges2 (Edge.id top2)).mpr rfl
  spanSnd_mem _ _ _ :=
    (mem_isoEdges2 (Edge.id top2)).mpr rfl
  spanι_spanFst a _ _ := ⟨Edge.CompStruct.compId (toTop2 a)⟩
  spanι_spanSnd a _ _ := ⟨toTop2 a, ⟨Edge.CompStruct.compId (toTop2 a)⟩,
    SSet.FibrantObjectsSanity.nonempty_compStruct_of_comp <|
      Subsingleton.elim _ _⟩
  spanFst_id _ := rfl
  spanSnd_id _ := rfl

/-- The replacement of `0` under `cleavageId2` is `1`, hence differs from `0`. -/
theorem cleavageId2_rep_bot2 : cleavageId2.rep bot2 ≠ bot2 := by
  intro h
  have key := congrArg nerveEquiv h
  exact absurd key (by simp [cleavageId2])

/-- `Bool`, seen as a vertex of `N(Type)`. -/
abbrev vBool :
    (nerve Type) _⦋0⦌ :=
  nerveEquiv.symm Bool

/-- `Bool × Bool`, seen as a vertex of `N(Type)`. -/
abbrev vBool2 :
    (nerve Type) _⦋0⦌ :=
  nerveEquiv.symm (Bool × Bool)

/-- `PUnit`, seen as a vertex of `N(Type)`; it is the final one. -/
abbrev vUnit :
    (nerve Type) _⦋0⦌ :=
  nerveEquiv.symm PUnit

/-- The data of Example 7.5.9 for `N(Type)`: `PUnit` is the final object, the weak equivalences are
the edges given by invertible maps, and every map is a fibration. -/
def fibrationDataType :
    FibrationData (nerve Type) :=
  FibrationData.mk vUnit {e | IsIso e.hom} Set.univ

/-- The unique map from `Bool` to `PUnit`. -/
def boolToUnit :
    Bool ⟶ PUnit :=
  ↾fun _ => PUnit.unit

/-- The unique map from `Bool × Bool` to `PUnit`. -/
def bool2ToUnit :
    Bool × Bool ⟶ PUnit :=
  ↾fun _ => PUnit.unit

/-- Projection of `Bool × Bool` to its first factor. -/
def boolFst :
    Bool × Bool ⟶ Bool :=
  ↾Prod.fst

/-- Projection of `Bool × Bool` to its second factor. -/
def boolSnd :
    Bool × Bool ⟶ Bool :=
  ↾Prod.snd

/-- The diagonal map of `Bool`. -/
def boolDiag : Bool ⟶ Bool × Bool := ↾fun c => (c, c)

/-- In `Type`, the two projections `Bool × Bool ⇉ Bool` form a Cartesian square over `PUnit`. -/
theorem isPullback_prodBool :
    IsPullback boolFst boolSnd boolToUnit boolToUnit := by
  refine (Types.isPullback_iff _ _ _ _).2 ⟨rfl, ?_, ?_⟩
  · intro p q hpq
    exact Prod.ext hpq.1 hpq.2
  · intro a b _
    exact ⟨(a, b), rfl, rfl⟩

/-- The diagonal `Δ : Bool ⟶ Bool × Bool` is not an isomorphism, since it misses
`(true, false)`. -/
theorem not_isIso_boolDiag : ¬ IsIso boolDiag := by
  intro h
  obtain ⟨c, hc⟩ := ((isIso_iff_bijective boolDiag).1 h).2 (true, false)
  have ht : c = true := congrArg Prod.fst hc
  have hf : c = false := congrArg Prod.snd hc
  cases ht.symm.trans hf

/-- The triangle in `N(Type)` exhibiting `Bool × Bool ⟶ PUnit` as `t ∘ snd`. -/
def τ₁Bool :
    Edge.CompStruct
      (nerve.edgeMk boolSnd) (nerve.edgeMk boolToUnit) (nerve.edgeMk bool2ToUnit) :=
  ((nerve.nonempty_compStruct_iff _ _ _).mpr rfl).some

/-- The triangle in `N(Type)` exhibiting `Bool × Bool ⟶ PUnit` as `t ∘ fst`. -/
def τ₂Bool :
    Edge.CompStruct
      (nerve.edgeMk boolFst) (nerve.edgeMk boolToUnit) (nerve.edgeMk bool2ToUnit) :=
  ((nerve.nonempty_compStruct_iff _ _ _).mpr rfl).some

/-- Auxiliary construction, not itself a witness because it assumes a hypothesis: if the product
square of `Bool` is Cartesian in the nerve, then `Bool --1--> Bool --Δ--> Bool × Bool` is a path
object for Example 7.5.9 in `N(Type)`.
Original citation: Cisinski, Higher Categories and Homotopical Algebra, 7.5.13.
See more: Rădulescu-Banu, Cofibrations in homotopy theory, arXiv:math/0610009, Definition 1.5.1;
Riehl, Homotopical categories: from model categories to (∞,1)-categories, arXiv:1904.00886,
Definition 3.3.4.
Catalogue: ht-def-path-object. -/
def pathObjectBoolOf
    (cart : IsPullbackSquare τ₁Bool τ₂Bool) : fibrationDataType.PathObject vBool where
  prod := vBool2
  fst := nerve.edgeMk boolFst
  snd := nerve.edgeMk boolSnd
  toFinal := nerve.edgeMk boolToUnit
  prodToFinal :=
    nerve.edgeMk bool2ToUnit
  τ₁ := τ₁Bool
  τ₂ := τ₂Bool
  isPullbackSquare := cart
  P := vBool
  ι := nerve.edgeMk (𝟙 Bool)
  p := nerve.edgeMk boolDiag
  p₀ := nerve.edgeMk (𝟙 Bool)
  p₁ := nerve.edgeMk (𝟙 Bool)
  diag := nerve.edgeMk boolDiag
  p_fst :=
    (nerve.nonempty_compStruct_iff _ _ _).mpr rfl
  p_snd :=
    (nerve.nonempty_compStruct_iff _ _ _).mpr rfl
  diag_fst := by
    rw [← nerve.edgeMk_id]
    exact (nerve.nonempty_compStruct_iff _ _ _).2 rfl
  diag_snd := by
    rw [← nerve.edgeMk_id]
    exact (nerve.nonempty_compStruct_iff _ _ _).2 rfl
  ι_p :=
    (nerve.nonempty_compStruct_iff _ _ _).mpr (Category.id_comp boolDiag)
  ι_mem :=
    (inferInstance : IsIso (𝟙 Bool))
  p_mem := trivial

/-- The fibration `(d₀, d₁)` of `pathObjectBoolOf` is the diagonal of `Bool`. As this map is not
invertible, the path object is not merely a diagram of identities. -/
theorem pathObjectBoolOf_p
    (cart : IsPullbackSquare τ₁Bool τ₂Bool) :
    (pathObjectBoolOf cart).p = nerve.edgeMk boolDiag ∧ ¬ IsIso boolDiag := by
  constructor
  · rfl
  · exact not_isIso_boolDiag

end FibrationCategory.FibrantObjects
end HT.Witnesses.AlgebraicTopology.Quasicategory
