import Canon.AlgebraicTopology.Quasicategory.Exodromy
import Mathlib.AlgebraicTopology.Quasicategory.Nerve
import Mathlib.Order.Hom.CompleteLattice

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory
  MonoidalClosed Limits Simplicial Opposite SimplicialCategory SSet

noncomputable section

namespace HT.Witnesses.AlgebraicTopology.Quasicategory.Exodromy

/-- The vertex of an `d`-simplex `s` numbered by `j`. -/
def vtx {S : SSet.{u}} {d : ℕ}
    (s : S _⦋d⦌) (j : Fin (d + 1)) : S _⦋0⦌ :=
  S.map (SimplexCategory.const ⦋0⦌ ⦋d⦌ j).op s

theorem vtx_app {S S' : SSet.{u}} (p : S ⟶ S') {d : ℕ}
    (s : S _⦋d⦌) (j : Fin (d + 1)) :
    p.app _ (vtx s j) = vtx (p.app _ s) j := by
  unfold vtx
  exact NatTrans.naturality_apply p _ s

theorem vtx_map {S : SSet.{u}} {c d : ℕ} (θ : ⦋c⦌ ⟶ ⦋d⦌)
    (s : S _⦋d⦌) (j : Fin (c + 1)) :
    vtx (S.map θ.op s) j = vtx s (θ.toOrderHom j) := by
  simp only [vtx, SimplexCategory.const_comp,
    ← op_comp, ← Functor.map_comp_apply]

theorem vtx_zero {S : SSet.{u}} (s : S _⦋0⦌) (j : Fin 1) :
    vtx s j = s := by
  have hj : j = 0 := Subsingleton.elim _ _
  subst hj
  rw [vtx, SimplexCategory.const_eq_id, op_id, Functor.map_id_apply]

/-- The degenerate edge on a vertex. -/
def degEdge {S : SSet.{u}} (v : S _⦋0⦌) : S _⦋1⦌ :=
  S.map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op v

theorem vtx_degEdge {S : SSet.{u}} (v : S _⦋0⦌) (j : Fin 2) :
    vtx (degEdge v) j = v := by
  unfold degEdge
  rw [vtx_map, vtx_zero]

theorem yonedaEquiv_symm_app_vtx {S : SSet.{u}} {d : ℕ}
    (s : S _⦋d⦌) (j : Fin (d + 1)) :
    (yonedaEquiv.symm s).app _ (stdSimplex.obj₀Equiv.symm j) = vtx s j :=
  rfl

/-- Separatedness of `Z`: a map into `Z` is determined by what it does to vertices. -/
def Sep (Z : SSet.{u}) : Prop :=
  ∀ ⦃S : SSet.{u}⦄ (p q : S ⟶ Z),
    (∀ v : S _⦋0⦌, p.app _ v = q.app _ v) → p = q

theorem Sep.ext {Z : SSet.{u}} (hZ : Sep Z) {d : ℕ} {s t : Z _⦋d⦌}
    (hst : ∀ j, vtx s j = vtx t j) : s = t := by
  refine yonedaEquiv.symm.injective (hZ _ _ fun v => ?_)
  rcases stdSimplex.obj₀Equiv.symm.surjective v with ⟨j, rfl⟩
  exact hst j

/-- A thin structure on `Z`: a transitive relation on vertices which holds along every edge, such
that maps into the separated simplicial set `Z` are the same as vertex functions carrying edges to
related pairs. -/
structure Thin
    (Z : SSet.{u}) where
  /-- The relation on vertices. -/
  R : Z _⦋0⦌ → Z _⦋0⦌ → Prop
  sep : Sep Z
  rel (s : Z _⦋1⦌) : R (vtx s 0) (vtx s 1)
  trans {v₀ v₁ v₂ : Z _⦋0⦌} : R v₀ v₁ → R v₁ v₂ → R v₀ v₂
  /-- The simplicial map with a prescribed effect on vertices. -/
  lift {S : SSet.{u}} (ν : S _⦋0⦌ → Z _⦋0⦌)
    (hν : ∀ s : S _⦋1⦌, R (ν (vtx s 0)) (ν (vtx s 1))) : S ⟶ Z
  lift_app {S : SSet.{u}} (ν : S _⦋0⦌ → Z _⦋0⦌)
    (hν : ∀ s : S _⦋1⦌, R (ν (vtx s 0)) (ν (vtx s 1)))
    (v : S _⦋0⦌) : (lift ν hν).app _ v = ν v

theorem Thin.refl {Z : SSet.{u}} (τ : Thin Z) (v : Z _⦋0⦌) :
    τ.R v v := by
  have loop := τ.rel (degEdge v)
  rw [vtx_degEdge, vtx_degEdge] at loop
  exact loop

theorem Thin.rel_app {S Z : SSet.{u}} (τ : Thin Z)
    (p : S ⟶ Z) (s : S _⦋1⦌) :
    τ.R (p.app _ (vtx s 0)) (p.app _ (vtx s 1)) := by
  rw [vtx_app p s 0, vtx_app p s 1]
  exact τ.rel (p.app _ s)

theorem nerve_vtx {J : Type u} [Preorder J] {d : ℕ}
    (s : (nerve J) _⦋d⦌) (j : Fin (d + 1)) :
    nerveEquiv (vtx s j) = s.obj j :=
  rfl

theorem nerve_ext {J : Type u} [Preorder J] {d : ℕ}
    {s t : (nerve J) _⦋d⦌} (hst : ∀ j, s.obj j = t.obj j) : s = t := by
  refine _root_.CategoryTheory.Functor.ext hst fun _ _ _ => ?_
  exact Subsingleton.elim _ _

/-- A vertex function into a preorder that increases along edges turns each `d`-simplex into a
chain of length `d`. -/
def nerveLiftApp {J : Type u} [Preorder J] {S : SSet.{u}}
    (ν : S _⦋0⦌ → J) (hν : ∀ s : S _⦋1⦌, ν (vtx s 0) ≤ ν (vtx s 1))
    (d : ℕ) (s : S _⦋d⦌) : (nerve J) _⦋d⦌ :=
  Monotone.functor (f := fun j : Fin (d + 1) => ν (vtx s j)) (fun i j hij => by
    have step := hν (S.map (SimplexCategory.mkOfLe i j hij).op s)
    rw [vtx_map, vtx_map] at step
    exact step)

/-- The nerve of a preorder is thin, with the order as its relation. -/
def thinNerve (J : Type u) [Preorder J] :
    Thin (nerve J) where
  R v w := nerveEquiv v ≤ nerveEquiv w
  sep S p q hpq := by
    refine NatTrans.ext (funext fun d => ?_)
    refine ConcreteCategory.hom_ext _ _ fun s => ?_
    refine nerve_ext fun j => ?_
    rw [← nerve_vtx, ← nerve_vtx,
      ← vtx_app, ← vtx_app, hpq]
  rel s := leOfHom (s.map (homOfLE (Fin.zero_le 1)))
  trans := le_trans
  lift {S} ν hν :=
    { app d := ↾fun s => nerveLiftApp (fun v => nerveEquiv (ν v)) hν d.unop.len s
      naturality := by
        rintro ⟨⟨c⟩⟩ ⟨⟨d⟩⟩ θ
        refine ConcreteCategory.hom_ext _ _ fun s => ?_
        refine nerve_ext fun j => ?_
        change nerveEquiv (ν (vtx (S.map θ.unop.op s) j)) = nerveEquiv (ν (vtx s _))
        rw [vtx_map]
        rfl }
  lift_app ν hν v := by
    refine nerveEquiv.injective ?_
    change nerveEquiv (ν (vtx v 0)) = _
    rw [vtx_zero]

/-- The vertex of `Δ[0]`. -/
abbrev pt :
    (Δ[0] : SSet.{u}) _⦋0⦌ :=
  stdSimplex.obj₀Equiv.symm 0

theorem eq_pt (v : (Δ[0] : SSet.{u}) _⦋0⦌) : v = pt := by
  refine stdSimplex.obj₀Equiv.injective ?_
  exact (Fin.fin_one_eq_zero _).trans (Fin.fin_one_eq_zero _).symm

theorem comp_app_apply {S₀ S₁ S₂ : SSet.{u}} (p : S₀ ⟶ S₁) (q : S₁ ⟶ S₂)
    {k : SimplexCategoryᵒᵖ} (s : S₀.obj k) :
    (p ≫ q).app _ s = q.app _ (p.app _ s) :=
  rfl

theorem const_app_zero {X Y : SSet.{u}} (z : Y _⦋0⦌) (v : X _⦋0⦌) :
    (const z : X ⟶ Y).app _ v = z := by
  exact vtx_zero z 0

theorem yonedaEquiv_symm_app_zero {S : SSet.{u}} (s : S _⦋0⦌)
    (v : (Δ[0] : SSet.{u}) _⦋0⦌) :
    (yonedaEquiv.symm s).app _ v = s := by
  obtain rfl := eq_pt v
  exact (yonedaEquiv_symm_app_vtx s 0).trans (vtx_zero s 0)

theorem yonedaEquiv_symm_comp' {S S' : SSet.{u}} {d : ℕ}
    (s : S _⦋d⦌) (p : S ⟶ S') :
    yonedaEquiv.symm s ≫ p = yonedaEquiv.symm (p.app _ s) := by
  refine yonedaEquiv.injective ?_
  rw [yonedaEquiv_comp, Equiv.apply_symm_apply, Equiv.apply_symm_apply]

/-- `Δ[0]` is thin: any two of its vertices are related. -/
def thinPoint :
    Thin (Δ[0] : SSet.{u}) where
  R _ _ := True
  sep _ p q _ := stdSimplex.isTerminalObj₀.hom_ext p q
  rel _ := trivial
  trans _ _ := trivial
  lift {S} _ _ := stdSimplex.isTerminalObj₀.from S
  lift_app _ _ _ :=
    Eq.trans (eq_pt _) (Eq.symm (eq_pt _))

theorem pullback_cond_app {X₁ X₂ B : SSet.{u}} (p : X₁ ⟶ B) (q : X₂ ⟶ B)
    {k : SimplexCategoryᵒᵖ} (z : (pullback p q).obj k) :
    p.app _ ((pullback.fst p q).app _ z) = q.app _ ((pullback.snd p q).app _ z) := by
  have square := NatTrans.congr_app (pullback.condition (f := p) (g := q)) k
  exact ConcreteCategory.congr_hom square z

theorem pullback_ext' {X₁ X₂ B : SSet.{u}} {p : X₁ ⟶ B} {q : X₂ ⟶ B}
    {d : ℕ} {z w : (pullback p q) _⦋d⦌}
    (hfst : (pullback.fst p q).app _ z = (pullback.fst p q).app _ w)
    (hsnd : (pullback.snd p q).app _ z = (pullback.snd p q).app _ w) : z = w := by
  refine yonedaEquiv.symm.injective (pullback.hom_ext ?_ ?_)
  · rw [yonedaEquiv_symm_comp', yonedaEquiv_symm_comp', hfst]
  · rw [yonedaEquiv_symm_comp', yonedaEquiv_symm_comp', hsnd]

/-- The vertex of a pullback given by a pair of vertices lying over the same vertex. -/
def pullbackVertex {X₁ X₂ B : SSet.{u}} {p : X₁ ⟶ B} {q : X₂ ⟶ B}
    (a : X₁ _⦋0⦌) (b : X₂ _⦋0⦌) (hab : p.app _ a = q.app _ b) :
    (pullback p q) _⦋0⦌ :=
  yonedaEquiv (pullback.lift
    (yonedaEquiv.symm a) (yonedaEquiv.symm b)
    (by rw [yonedaEquiv_symm_comp', yonedaEquiv_symm_comp', hab]))

theorem pullbackVertex_fst {X₁ X₂ B : SSet.{u}} {p : X₁ ⟶ B} {q : X₂ ⟶ B}
    (a : X₁ _⦋0⦌) (b : X₂ _⦋0⦌) (hab : p.app _ a = q.app _ b) :
    (pullback.fst p q).app _ (pullbackVertex a b hab) = a := by
  unfold pullbackVertex
  rw [← yonedaEquiv_comp, pullback.lift_fst, Equiv.apply_symm_apply]

theorem pullbackVertex_snd {X₁ X₂ B : SSet.{u}} {p : X₁ ⟶ B} {q : X₂ ⟶ B}
    (a : X₁ _⦋0⦌) (b : X₂ _⦋0⦌) (hab : p.app _ a = q.app _ b) :
    (pullback.snd p q).app _ (pullbackVertex a b hab) = b := by
  unfold pullbackVertex
  rw [← yonedaEquiv_comp, pullback.lift_snd, Equiv.apply_symm_apply]

/-- A pullback of thin simplicial sets over a separated one is thin, vertices being compared in
both components. -/
def thinPullback {X₁ X₂ B : SSet.{u}} (p : X₁ ⟶ B) (q : X₂ ⟶ B)
    (τ₁ : Thin X₁) (τ₂ : Thin X₂) (hB : Sep B) :
    Thin (pullback p q) where
  R z w :=
    τ₁.R ((pullback.fst p q).app _ z) ((pullback.fst p q).app _ w) ∧
      τ₂.R ((pullback.snd p q).app _ z) ((pullback.snd p q).app _ w)
  sep S a b hab := by
    refine pullback.hom_ext (τ₁.sep _ _ fun v => ?_) (τ₂.sep _ _ fun v => ?_) <;>
      simp only [comp_app_apply, hab]
  rel s := ⟨τ₁.rel_app (pullback.fst p q) s, τ₂.rel_app (pullback.snd p q) s⟩
  trans hl hr := ⟨τ₁.trans hl.1 hr.1, τ₂.trans hl.2 hr.2⟩
  lift ν hν := pullback.lift
    (τ₁.lift (fun v => (pullback.fst p q).app _ (ν v)) fun s => (hν s).1)
    (τ₂.lift (fun v => (pullback.snd p q).app _ (ν v)) fun s => (hν s).2)
    (hB _ _ fun v => by
      simp only [comp_app_apply, τ₁.lift_app, τ₂.lift_app, pullback_cond_app])
  lift_app ν hν v := by
    refine pullback_ext' ?_ ?_
    · rw [← comp_app_apply, pullback.lift_fst, τ₁.lift_app]
    · rw [← comp_app_apply, pullback.lift_snd, τ₂.lift_app]

theorem sep_tensor {X₁ X₂ : SSet.{u}} (h₁ : Sep X₁) (h₂ : Sep X₂) :
    Sep (X₁ ⊗ X₂) := by
  intro S p q hpq
  refine CartesianMonoidalCategory.hom_ext _ _ (h₁ _ _ fun v => ?_) (h₂ _ _ fun v => ?_) <;>
    simp only [comp_app_apply, hpq]

/-- Two simplices of equal dimension, seen as a simplex of the product. -/
abbrev pair {L S : SSet.{u}} {d : ℕ}
    (l : L _⦋d⦌) (s : S _⦋d⦌) : (L ⊗ S) _⦋d⦌ :=
  (l, s)

theorem vtx_pair {L S : SSet.{u}} {d : ℕ}
    (l : L _⦋d⦌) (s : S _⦋d⦌) (j : Fin (d + 1)) :
    vtx (pair l s) j = pair (vtx l j) (vtx s j) :=
  rfl

theorem whiskerLeft_app_pair {L S S' : SSet.{u}} (p : S ⟶ S') {d : ℕ}
    (l : L _⦋d⦌) (s : S _⦋d⦌) :
    (L ◁ p).app _ (pair l s) = pair l (p.app _ s) :=
  rfl

/-- A presentation of `H` as the exponential `Z^L`, by a natural bijection between maps into `H`
and maps `L ⊗ - ⟶ Z`. -/
structure ExpData
    (H L Z : SSet.{u}) where
  /-- Transposition. -/
  Φ {S : SSet.{u}} : (S ⟶ H) ≃ (L ⊗ S ⟶ Z)
  nat {S S' : SSet.{u}} (p : S ⟶ S') (q : S' ⟶ H) :
    Φ (p ≫ q) = L ◁ p ≫ Φ q

namespace ExpData

variable {H L Z : SSet.{u}} (D : ExpData H L Z)

/-- Evaluation of a vertex of `Z^L` at a vertex of `L`. -/
def ev (l : L _⦋0⦌) (y : H _⦋0⦌) : Z _⦋0⦌ :=
  (D.Φ (yonedaEquiv.symm y)).app _ (pair l pt)

theorem Φ_app {S : SSet.{u}} (p : S ⟶ H)
    (l : L _⦋0⦌) (v : S _⦋0⦌) :
    (D.Φ p).app _ (pair l v) = D.ev l (p.app _ v) := by
  rw [ev, ← yonedaEquiv_symm_comp', D.nat]
  rw [comp_app_apply, whiskerLeft_app_pair, yonedaEquiv_symm_app_zero]

theorem ext₀ (hZ : Sep Z) {y z : H _⦋0⦌}
    (hyz : ∀ l, D.ev l y = D.ev l z) : y = z := by
  have transposes : D.Φ (yonedaEquiv.symm y) = D.Φ (yonedaEquiv.symm z) := by
    refine hZ _ _ fun c => ?_
    rw [show c = pair c.1 c.2 from rfl, D.Φ_app, D.Φ_app,
      yonedaEquiv_symm_app_zero, yonedaEquiv_symm_app_zero, hyz]
  exact yonedaEquiv.symm.injective (D.Φ.injective transposes)

theorem rel_ev (τ : Thin Z) (y : H _⦋0⦌) (s : L _⦋1⦌) :
    τ.R (D.ev (vtx s 0) y) (D.ev (vtx s 1) y) := by
  have along := τ.rel_app (D.Φ (yonedaEquiv.symm y)) (pair s (degEdge pt))
  rw [vtx_pair, vtx_pair, vtx_degEdge, vtx_degEdge] at along
  exact along

/-- Exponentials of a thin simplicial set are thin for the pointwise relation. -/
def thin (τ : Thin Z) : Thin H where
  R y z := ∀ l, τ.R (D.ev l y) (D.ev l z)
  sep S p q hpq := by
    refine D.Φ.injective (τ.sep _ _ fun c => ?_)
    rw [show c = pair c.1 c.2 from rfl, D.Φ_app, D.Φ_app, hpq]
  rel s l := by
    have along := τ.rel_app (D.Φ (𝟙 H)) (pair (degEdge l) s)
    rw [vtx_pair, vtx_pair, vtx_degEdge, vtx_degEdge, D.Φ_app, D.Φ_app] at along
    exact along
  trans hl hr l := τ.trans (hl l) (hr l)
  lift {S} ν hν := D.Φ.symm (τ.lift (fun c : (L ⊗ S) _⦋0⦌ => D.ev c.1 (ν c.2)) fun s =>
    τ.trans (hν s.2 (vtx s.1 0)) (D.rel_ev τ (ν (vtx s.2 1)) s.1))
  lift_app ν hν v := by
    refine D.ext₀ τ.sep fun l => ?_
    rw [← D.Φ_app, Equiv.apply_symm_apply, τ.lift_app]

/-- The vertex of `Z^L` which corresponds to a map `L ⟶ Z`. -/
def vert (p : L ⟶ Z) : H _⦋0⦌ :=
  yonedaEquiv (D.Φ.symm (fst L Δ[0] ≫ p))

theorem ev_vert (p : L ⟶ Z) (l : L _⦋0⦌) :
    D.ev l (D.vert p) = p.app _ l := by
  rw [ev, vert, Equiv.symm_apply_apply, Equiv.apply_symm_apply]
  rfl

end ExpData

/-- The exponential structure on the internal hom. -/
def expIhom (L Z : SSet.{u}) :
    ExpData ((ihom L).obj Z) L Z where
  Φ :=
    ⟨uncurry, curry, curry_uncurry, uncurry_curry⟩
  nat p q := uncurry_natural_left p q

/-- The exponential structure on the simplicial hom. -/
def expSHom (L Z : SSet.{u}) :
    ExpData (sHom L Z) L Z where
  Φ {S} := (Functor.functorHomEquiv L Z S).trans (Functor.homObjEquiv L Z S)
  nat _ _ := rfl

theorem expIhom_ev {L Z : SSet.{u}} (l : L _⦋0⦌)
    (y : ((ihom L).obj Z) _⦋0⦌) :
    (expIhom L Z).ev l y = ((ihom.ev L).app Z).app _ (pair l y) := by
  change (uncurry (yonedaEquiv.symm y)).app _ (pair l pt) = _
  rw [uncurry_eq, comp_app_apply,
    whiskerLeft_app_pair, yonedaEquiv_symm_app_zero]

theorem lift_const_ev_app {L Z : SSet.{u}} (l : L _⦋0⦌)
    (y : ((ihom L).obj Z) _⦋0⦌) :
    (lift (const l) (𝟙 _) ≫ (ihom.ev L).app Z).app _ y = (expIhom L Z).ev l y := by
  rw [expIhom_ev]
  change ((ihom.ev L).app Z).app _ (pair ((const l).app _ y) y) = _
  rw [const_app_zero]

/-- The edge from `a` to `b` in a thin simplicial set whose relation holds between them. -/
def edgeMap {Z : SSet.{u}} (τ : Thin Z) {a b : Z _⦋0⦌}
    (hab : τ.R a b) : Δ[1] ⟶ Z :=
  τ.lift (fun v => if stdSimplex.obj₀Equiv v = 0 then a else b) fun s => by
    have mono : stdSimplex.obj₀Equiv (vtx s 0) ≤ stdSimplex.obj₀Equiv (vtx s 1) :=
      stdSimplex.monotone_apply s (Fin.zero_le 1)
    generalize stdSimplex.obj₀Equiv (vtx s 0) = k at *
    generalize stdSimplex.obj₀Equiv (vtx s 1) = l at *
    fin_cases k <;> fin_cases l <;> simp_all [τ.refl]

theorem edgeMap_zero {Z : SSet.{u}} (τ : Thin Z) {a b : Z _⦋0⦌}
    (hab : τ.R a b) :
    (edgeMap τ hab).app _ (stdSimplex.obj₀Equiv.symm 0) = a := by
  unfold edgeMap
  rw [τ.lift_app]
  simp only [Equiv.apply_symm_apply, if_pos]

theorem edgeMap_one {Z : SSet.{u}} (τ : Thin Z) {a b : Z _⦋0⦌}
    (hab : τ.R a b) :
    (edgeMap τ hab).app _ (stdSimplex.obj₀Equiv.symm 1) = b := by
  unfold edgeMap
  rw [τ.lift_app]
  simp only [Equiv.apply_symm_apply]
  rfl

/-- If a vertex of a thin simplicial set is related to all vertices, then it is initial. -/
theorem isHomInitial_of_thin {Z : SSet.{u}} (τ : Thin Z)
    (a : Z _⦋0⦌) (ha : ∀ b, τ.R a b) :
    IsHomInitial Z a := fun b => by
  let D := expIhom Δ[1] Z
  let bdry : (ihom Δ[1]).obj Z ⟶ Z ⊗ Z :=
    lift
      (lift (const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 _) ≫ (ihom.ev Δ[1]).app Z)
      (lift (const (stdSimplex.obj₀Equiv.symm 1)) (𝟙 _) ≫ (ihom.ev Δ[1]).app Z)
  let corner : Δ[0] ⟶ Z ⊗ Z := lift (const a) (const b)
  change trivialFibrations (toUnit (pullback bdry corner))
  have bdry_app (e : ((ihom Δ[1]).obj Z) _⦋0⦌) : bdry.app _ e =
      pair (D.ev (stdSimplex.obj₀Equiv.symm 0) e)
        (D.ev (stdSimplex.obj₀Equiv.symm 1) e) :=
    Prod.ext (lift_const_ev_app _ e) (lift_const_ev_app _ e)
  have const_pt (z : Z _⦋0⦌) (v : (Δ[0] : SSet.{u}) _⦋0⦌) :
      (const z : Δ[0] ⟶ Z).app _ v = z := by
    rw [const_app_zero]
  have corner_app (v : (Δ[0] : SSet.{u}) _⦋0⦌) : corner.app _ v = pair a b :=
    Prod.ext (const_pt a v) (const_pt b v)
  -- A vertex of the mapping space is an edge which starts at `a` and stops at `b`.
  have values (m : (pullback bdry corner) _⦋0⦌) :
      D.ev (stdSimplex.obj₀Equiv.symm 0) ((pullback.fst bdry corner).app _ m) = a ∧
        D.ev (stdSimplex.obj₀Equiv.symm 1) ((pullback.fst bdry corner).app _ m) = b := by
    have over := pullback_cond_app bdry corner m
    rw [bdry_app, corner_app] at over
    exact ⟨congrArg Prod.fst over, congrArg Prod.snd over⟩
  -- Such an edge is determined by its ends.
  have only (m n : (pullback bdry corner) _⦋0⦌) : m = n := pullback_ext'
    (D.ext₀ τ.sep fun l => by
      rcases stdSimplex.obj₀Equiv.symm.surjective l with ⟨j, rfl⟩
      fin_cases j
      · exact (values m).1.trans (values n).1.symm
      · exact (values m).2.trans (values n).2.symm)
    ((eq_pt _).trans (eq_pt _).symm)
  -- And there is one, as `a` is related to `b`.
  let arrow := edgeMap τ (ha b)
  have arrow₀ : D.ev (stdSimplex.obj₀Equiv.symm 0) (D.vert arrow) = a := by
    rw [D.ev_vert, edgeMap_zero]
  have arrow₁ : D.ev (stdSimplex.obj₀Equiv.symm 1) (D.vert arrow) = b := by
    rw [D.ev_vert, edgeMap_one]
  let centre : (pullback bdry corner) _⦋0⦌ := pullbackVertex (D.vert arrow) pt (by
    rw [bdry_app, corner_app, arrow₀, arrow₁])
  have τP : Thin (pullback bdry corner) :=
    thinPullback _ _ (D.thin τ) thinPoint (sep_tensor τ.sep τ.sep)
  have final : IsTerminal (pullback bdry corner) := IsTerminal.ofUniqueHom
    (fun S => τP.lift (fun _ => centre) fun _ => τP.refl _)
    fun S p => τP.sep _ _ fun v => only _ _
  have : IsIso (toUnit (pullback bdry corner)) :=
    ⟨⟨final.from _, final.hom_ext _ _,
      CartesianMonoidalCategory.isTerminalTensorUnit.hom_ext _ _⟩⟩
  refine MorphismProperty.rlp_of_isIso _ _

theorem ExpData.ev_symm_app {H L Z S : SSet.{u}} (D : ExpData H L Z)
    (q : L ⊗ S ⟶ Z) (l : L _⦋0⦌) (v : S _⦋0⦌) :
    D.ev l ((D.Φ.symm q).app _ v) = q.app _ (pair l v) := by
  rw [← D.Φ_app, Equiv.apply_symm_apply]

theorem expIhom_ev_map {L Z Z' : SSet.{u}} (p : Z ⟶ Z')
    (l : L _⦋0⦌) (y : ((ihom L).obj Z) _⦋0⦌) :
    (expIhom L Z').ev l (((ihom L).map p).app _ y) =
      p.app _ ((expIhom L Z).ev l y) := by
  rw [expIhom_ev, expIhom_ev]
  have square := NatTrans.congr_app (ihom.ev_naturality L p) (op ⦋0⦌)
  exact ConcreteCategory.congr_hom square (@pair L ((ihom L).obj Z) 0 l y)

theorem evS_evVertex (Z : SSet.{u}) (j : Fin 2)
    (y : (sHom Δ[1] Z) _⦋0⦌) :
    (expSHom Δ[0] Z).ev pt ((Z.evVertex j).app _ y) =
      (expSHom Δ[1] Z).ev (stdSimplex.obj₀Equiv.symm j) y := by
  have along : (expSHom Δ[0] Z).ev pt ((Z.evVertex j).app _ y) = (expSHom Δ[1] Z).ev
      ((const (stdSimplex.obj₀Equiv.symm j) : Δ[0] ⟶ Δ[1]).app _ pt) y := rfl
  rw [along, const_app_zero]

theorem evS_toE (Z : SSet.{u}) (v : Z _⦋0⦌) :
    (expSHom Δ[0] Z).ev pt (Z.toEHomStdSimplexZero.app _ v) = v := by
  obtain ⟨θ, hθ⟩ : ∃ θ : op ⦋0⦌ ⟶ op ⦋0⦌,
      (expSHom Δ[0] Z).ev pt (Z.toEHomStdSimplexZero.app _ v) = Z.map θ v := ⟨_, rfl⟩
  have trivial_θ : θ = 𝟙 _ := Quiver.Hom.unop_inj (Subsingleton.elim _ _)
  rw [hθ, trivial_θ, Functor.map_id_apply]

section Cocone

variable {L Z : SSet.{u}} (f : L ⟶ Z)

theorem cocone_leg (c : (coconeSpace f) _⦋0⦌) (l : L _⦋0⦌) :
    (expSHom Δ[1] Z).ev (stdSimplex.obj₀Equiv.symm 0)
        ((expIhom L _).ev l (coconeLegs c)) = f.app _ l ∧
      (expSHom Δ[1] Z).ev (stdSimplex.obj₀Equiv.symm 1)
        ((expIhom L _).ev l (coconeLegs c)) = coconeApex c := by
  have over := pullback_cond_app _ _ c
  constructor
  · have h₀ : ((ihom L).map (Z.evVertex 0)).app _ (coconeLegs c) =
        (const (diagramVertex (f ≫ Z.toEHomStdSimplexZero))).app _ (coconeApex c) :=
      congrArg Prod.fst over
    have e₀ := congrArg (fun y => (expSHom Δ[0] Z).ev pt ((expIhom L _).ev l y)) h₀
    dsimp only at e₀
    rw [expIhom_ev_map, evS_evVertex,
      const_app_zero, show diagramVertex (f ≫ Z.toEHomStdSimplexZero) =
        (expIhom L (sHom Δ[0] Z)).vert (f ≫ Z.toEHomStdSimplexZero) from rfl,
      ExpData.ev_vert, comp_app_apply,
      evS_toE] at e₀
    exact e₀
  · have h₁ : ((ihom L).map (Z.evVertex 1)).app _ (coconeLegs c) =
        ((expIhom L (sHom Δ[0] Z)).Φ.symm (snd L Z ≫ Z.toEHomStdSimplexZero)).app _
          (coconeApex c) :=
      congrArg Prod.snd over
    have e₁ := congrArg (fun y => (expSHom Δ[0] Z).ev pt ((expIhom L _).ev l y)) h₁
    dsimp only at e₁
    rw [expIhom_ev_map, evS_evVertex,
      ExpData.ev_symm_app, comp_app_apply] at e₁
    exact e₁.trans (evS_toE Z _)

/-- The space of cocones under a diagram in a thin simplicial set is thin. -/
def thinCocone (τ : Thin Z) :
    Thin (coconeSpace f) :=
  thinPullback _ _ ((expIhom L _).thin ((expSHom Δ[1] Z).thin τ)) τ
    (sep_tensor
      ((expIhom L _).thin ((expSHom Δ[0] Z).thin τ)).sep
      ((expIhom L _).thin ((expSHom Δ[0] Z).thin τ)).sep)

/-- Two cocones in a thin simplicial set are related once their apexes are. -/
theorem thinCocone_rel (τ : Thin Z) (c d : (coconeSpace f) _⦋0⦌)
    (hcd : τ.R (coconeApex c) (coconeApex d)) :
    (thinCocone f τ).R c d := by
  refine ⟨fun l t => ?_, hcd⟩
  rcases stdSimplex.obj₀Equiv.symm.surjective t with ⟨j, rfl⟩
  change τ.R ((expSHom Δ[1] Z).ev _ ((expIhom L _).ev l (coconeLegs c)))
    ((expSHom Δ[1] Z).ev _ ((expIhom L _).ev l (coconeLegs d)))
  rcases (show j = 0 ∨ j = 1 by fin_cases j <;> simp) with rfl | rfl
  · rw [(cocone_leg f c l).1, (cocone_leg f d l).1]
    exact τ.refl _
  · rw [(cocone_leg f c l).2, (cocone_leg f d l).2]
    exact hcd

/-- In a thin simplicial set, a cocone whose apex is related to the apex of every cocone is a
colimit. -/
theorem isColimitCocone_of_thin (τ : Thin Z) (c : (coconeSpace f) _⦋0⦌)
    (hc : ∀ d : (coconeSpace f) _⦋0⦌, τ.R (coconeApex c) (coconeApex d)) :
    IsColimitCocone c :=
  isHomInitial_of_thin (thinCocone f τ) c fun d => thinCocone_rel f τ c d (hc d)

/-- The family of edges `f l ⟶ x`, for `x` above the diagram `f`. -/
def legsMap (τ : Thin Z) (x : Z _⦋0⦌)
    (hx : ∀ l : L _⦋0⦌, τ.R (f.app _ l) x) :
    L ⟶ sHom Δ[1] Z :=
  ((expSHom Δ[1] Z).thin τ).lift (fun l => (expSHom Δ[1] Z).vert (edgeMap τ (hx l)))
    fun s t => by
      rcases stdSimplex.obj₀Equiv.symm.surjective t with ⟨j, rfl⟩
      iterate 2 rw [ExpData.ev_vert]
      rcases (show j = 0 ∨ j = 1 by fin_cases j <;> simp) with rfl | rfl
      · rw [edgeMap_zero, edgeMap_zero]
        exact τ.rel_app f s
      · rw [edgeMap_one, edgeMap_one]
        exact τ.refl x

theorem legsMap_ev (τ : Thin Z) (x : Z _⦋0⦌)
    (hx : ∀ l : L _⦋0⦌, τ.R (f.app _ l) x) (l : L _⦋0⦌) (j : Fin 2) :
    (expSHom Δ[1] Z).ev (stdSimplex.obj₀Equiv.symm j)
        ((expIhom L _).ev l ((expIhom L _).vert (legsMap f τ x hx))) =
      if j = 0 then f.app _ l else x := by
  rw [ExpData.ev_vert, legsMap]
  erw [Thin.lift_app]
  rw [ExpData.ev_vert]
  rcases (show j = 0 ∨ j = 1 by fin_cases j <;> simp) with rfl | rfl
  · exact (edgeMap_zero τ (hx l)).trans rfl
  · exact (edgeMap_one τ (hx l)).trans rfl

theorem mkCocone_cond (τ : Thin Z) (x : Z _⦋0⦌)
    (hx : ∀ l : L _⦋0⦌, τ.R (f.app _ l) x) :
    (lift ((ihom L).map (Z.evVertex 0)) ((ihom L).map (Z.evVertex 1))).app _
      ((expIhom L _).vert (legsMap f τ x hx)) =
    (lift (const (diagramVertex (f ≫ Z.toEHomStdSimplexZero)))
      (curry (snd L Z ≫ Z.toEHomStdSimplexZero))).app _ x := by
  have sep₀ := ((expSHom Δ[0] Z).thin τ).sep
  refine Prod.ext ?_ ?_
  · change ((ihom L).map (Z.evVertex 0)).app _ ((expIhom L _).vert (legsMap f τ x hx)) =
      (const (diagramVertex (f ≫ Z.toEHomStdSimplexZero))).app _ x
    refine (expIhom L _).ext₀ sep₀ fun l => (expSHom Δ[0] Z).ext₀ τ.sep fun o => ?_
    rw [eq_pt o, expIhom_ev_map, evS_evVertex, legsMap_ev,
      const_app_zero, show diagramVertex (f ≫ Z.toEHomStdSimplexZero) =
        (expIhom L (sHom Δ[0] Z)).vert (f ≫ Z.toEHomStdSimplexZero) from rfl,
      ExpData.ev_vert, comp_app_apply,
      evS_toE]
    rfl
  · change ((ihom L).map (Z.evVertex 1)).app _ ((expIhom L _).vert (legsMap f τ x hx)) =
      ((expIhom L (sHom Δ[0] Z)).Φ.symm (snd L Z ≫ Z.toEHomStdSimplexZero)).app _ x
    refine (expIhom L _).ext₀ sep₀ fun l => (expSHom Δ[0] Z).ext₀ τ.sep fun o => ?_
    rw [eq_pt o, expIhom_ev_map, evS_evVertex, legsMap_ev,
      ExpData.ev_symm_app, comp_app_apply, evS_toE]
    rfl

/-- The cocone with apex `x`, for a vertex `x` of a thin simplicial set above the diagram `f`. -/
def mkCocone (τ : Thin Z) (x : Z _⦋0⦌)
    (hx : ∀ l : L _⦋0⦌, τ.R (f.app _ l) x) :
    (coconeSpace f) _⦋0⦌ :=
  pullbackVertex ((expIhom L _).vert (legsMap f τ x hx)) x
    (mkCocone_cond f τ x hx)

theorem coconeApex_mkCocone (τ : Thin Z) (x : Z _⦋0⦌)
    (hx : ∀ l : L _⦋0⦌, τ.R (f.app _ l) x) :
    coconeApex (mkCocone f τ x hx) = x :=
  pullbackVertex_snd _ _ _

end Cocone

theorem vtx_yonedaEquiv {S : SSet.{u}} {d : ℕ}
    (p : Δ[d] ⟶ S) (j : Fin (d + 1)) :
    vtx (yonedaEquiv p) j = p.app _ (stdSimplex.obj₀Equiv.symm j) := by
  rw [← yonedaEquiv_symm_app_vtx, Equiv.symm_apply_apply]

/-- The source `δ 1` of an edge is its vertex `0`. -/
theorem δ_one_eq_vtx {S : SSet.{u}} (s : S _⦋1⦌) :
    S.δ 1 s = vtx s 0 := by
  change S.map (SimplexCategory.δ 1).op s = _
  rw [SimplexCategory.δ_one_eq_const]
  rfl

/-- The target `δ 0` of an edge is its vertex `1`. -/
theorem δ_zero_eq_vtx {S : SSet.{u}} (s : S _⦋1⦌) :
    S.δ 0 s = vtx s 1 := by
  change S.map (SimplexCategory.δ 0).op s = _
  rw [SimplexCategory.δ_zero_eq_const]
  rfl

/-- The apex of a cocone in a thin simplicial set lies above the diagram. -/
theorem rel_coconeApex {L Z : SSet.{u}} {f : L ⟶ Z} (τ : Thin Z)
    (c : (coconeSpace f) _⦋0⦌) (l : L _⦋0⦌) :
    τ.R (f.app _ l) (coconeApex c) := by
  obtain ⟨h₀, h₁⟩ := cocone_leg f c l
  have along := ExpData.rel_ev (expSHom Δ[1] Z) τ ((expIhom L _).ev l (coconeLegs c))
    (yonedaEquiv (𝟙 Δ[1]))
  rw [vtx_yonedaEquiv, vtx_yonedaEquiv] at along
  erw [h₀, h₁] at along
  exact along

/-- The edge `c ⟶ d` of the cocone space which a relation between the apexes of `c` and `d`
provides when the ambient simplicial set is thin. -/
def coconeEdge {L Z : SSet.{u}} {f : L ⟶ Z} (τ : Thin Z)
    (c d : (coconeSpace f) _⦋0⦌)
    (hcd : τ.R (coconeApex c) (coconeApex d)) :
    (coconeSpace f) _⦋1⦌ :=
  yonedaEquiv
    (edgeMap (thinCocone f τ) (thinCocone_rel f τ c d hcd))

theorem coconeEdge_src {L Z : SSet.{u}} {f : L ⟶ Z} (τ : Thin Z)
    (c d : (coconeSpace f) _⦋0⦌)
    (hcd : τ.R (coconeApex c) (coconeApex d)) :
    (coconeSpace f).δ 1 (coconeEdge τ c d hcd) = c := by
  unfold coconeEdge
  rw [δ_one_eq_vtx, vtx_yonedaEquiv, edgeMap_zero]

theorem coconeEdge_tgt {L Z : SSet.{u}} {f : L ⟶ Z} (τ : Thin Z)
    (c d : (coconeSpace f) _⦋0⦌)
    (hcd : τ.R (coconeApex c) (coconeApex d)) :
    (coconeSpace f).δ 0 (coconeEdge τ c d hcd) = d := by
  unfold coconeEdge
  rw [δ_zero_eq_vtx, vtx_yonedaEquiv, edgeMap_one]

theorem vtx_op {S : SSet.{u}} {d : ℕ}
    (s : S.op _⦋d⦌) (j : Fin (d + 1)) :
    vtx s j = opObjEquiv.symm (vtx (opObjEquiv s) j.rev) := by
  rw [vtx, op_map]
  congr 2

instance :
    (opFunctor.{u}).Faithful :=
  opEquivalence.faithful_functor

/-- The opposite of a thin simplicial set is thin for the reversed relation. -/
def thinOp {Z : SSet.{u}} (τ : Thin Z) :
    Thin Z.op where
  R v w := τ.R (opObjEquiv w) (opObjEquiv v)
  sep S p q hpq := by
    apply opFunctor.map_injective
    apply (cancel_mono (opFunctorCompOpFunctorIso.hom.app Z)).1
    exact τ.sep _ _ fun v => hpq v
  rel s := by
    rw [vtx_op, vtx_op]
    exact τ.rel (opObjEquiv s)
  trans hl hr := τ.trans hr hl
  lift {S} ν hν := opFunctorCompOpFunctorIso.inv.app S ≫ opFunctor.map
    (τ.lift (fun v => opObjEquiv (ν (opObjEquiv v))) fun s => by
      rw [vtx_op, vtx_op]
      exact hν (opObjEquiv s))
  lift_app ν hν v := by exact τ.lift_app (fun w => opObjEquiv (ν (opObjEquiv w))) _ v

/-- A full subcomplex of a thin simplicial set is thin for the restricted relation. -/
def thinFull {Z : SSet.{u}} (τ : Thin Z)
    (P : Z _⦋0⦌ → Prop) :
    Thin (fullSubcomplex Z P : SSet.{u}) where
  R v w := τ.R v.1 w.1
  sep S p q hpq := (cancel_mono (fullSubcomplex Z P).ι).1
    (τ.sep _ _ fun v => congrArg Subtype.val (hpq v))
  rel s := τ.rel_app (fullSubcomplex Z P).ι s
  trans := τ.trans
  lift ν hν := Subcomplex.lift (τ.lift (fun v => (ν v).1) hν) (by
    rintro k _ ⟨s, rfl⟩ θ
    rw [← NatTrans.naturality_apply, τ.lift_app]
    simpa only [op_id, CategoryTheory.Functor.map_id, id_apply] using (ν _).2 (𝟙 _))
  lift_app ν hν v := Subtype.ext (τ.lift_app _ _ v)

theorem nonempty_of_trivialFibrations {S : SSet.{u}}
    (hS : trivialFibrations (toUnit S)) :
    Nonempty (S _⦋0⦌) := by
  -- The empty subcomplex of the point gives a lifting problem whose solution is a vertex.
  have lifts := hS (⊥ : (Δ[0] : SSet.{u}).Subcomplex).ι
    (MorphismProperty.monomorphisms.infer_property _)
  have problem : CommSq (Subcomplex.isInitialBot.to S) (⊥ : (Δ[0] : SSet.{u}).Subcomplex).ι
      (toUnit S) (toUnit Δ[0]) :=
    ⟨CartesianMonoidalCategory.toUnit_unique _ _⟩
  exact ⟨yonedaEquiv problem.lift⟩

/-- Evaluating a vertex of `homSpace S v w` along `Δ¹` produces an edge of `S` from `v` to `w`. -/
theorem exists_edge_of_homSpace {S : SSet.{u}}
    {v w : S _⦋0⦌} (γ : (homSpace S v w) _⦋0⦌) :
    ∃ s : S _⦋1⦌, S.δ 1 s = v ∧ S.δ 0 s = w := by
  unfold homSpace at γ
  let g := yonedaEquiv.symm γ
  have square := g ≫= pullback.condition
  have src := square =≫ fst _ _
  have tgt := square =≫ snd _ _
  simp only [Category.assoc, lift_fst, lift_snd, comp_const] at src tgt
  have isConst : const (yonedaEquiv (g ≫ pullback.fst _ _)) = g ≫ pullback.fst _ _ := by
    rw [← yonedaEquiv_symm_zero,
      Equiv.symm_apply_apply]
  have restrict (o : (Δ[1] : SSet.{u}) _⦋0⦌) :
      const o ≫ lift (𝟙 Δ[1]) (const (yonedaEquiv (g ≫ pullback.fst _ _))) =
        g ≫ pullback.fst _ _ ≫ lift (const o) (𝟙 _) := by
    refine CartesianMonoidalCategory.hom_ext _ _ ?onInterval ?onMap
    case onInterval =>
      simp only [lift_fst, comp_const, Category.comp_id, Category.assoc]
    case onMap =>
      simp only [lift_snd, comp_const, Category.comp_id, Category.assoc]
      exact isConst
  refine ⟨yonedaEquiv (lift (𝟙 Δ[1]) (const (yonedaEquiv (g ≫ pullback.fst _ _))) ≫
    (ihom.ev Δ[1]).app S), ?_, ?_⟩
  · rw [← stdSimplex.yonedaEquiv_δ_comp, stdSimplex.δ_one_eq_const,
      reassoc_of% (restrict _), src, yonedaEquiv_const]
  · rw [← stdSimplex.yonedaEquiv_δ_comp, stdSimplex.δ_zero_eq_const,
      reassoc_of% (restrict _), tgt, yonedaEquiv_const]

/-- Whenever there is a map of cocones `c → d`, the apexes are joined by an edge. -/
theorem exists_edge_coconeApex {L Z : SSet.{u}}
    {f : L ⟶ Z} {c d : (coconeSpace f) _⦋0⦌}
    (γ : (homSpace (coconeSpace f) c d) _⦋0⦌) :
    ∃ s : Z _⦋1⦌,
      Z.δ 1 s = coconeApex c ∧ Z.δ 0 s = coconeApex d := by
  rcases exists_edge_of_homSpace γ with ⟨t, src, tgt⟩
  refine ⟨(pullback.snd _ _ : coconeSpace f ⟶ Z).app _ t, ?_, ?_⟩
  · rw [coconeApex, ← src, δ_naturality_apply]
  · rw [coconeApex, ← tgt, δ_naturality_apply]

/-- Diagrams in the nerve of a complete lattice all have limits, phrased here as colimits in the
opposite simplicial set; the apex is the infimum of the values of the diagram. -/
theorem exists_isColimitCocone_op_nerve
    (J : Type u) [CompleteLattice J]
    {L : SSet.{u}} (f : L ⟶ (nerve J).op) :
    ∃ c : (coconeSpace f) _⦋0⦌,
      IsColimitCocone c ∧ nerveEquiv (opObjEquiv (coconeApex c)) =
        ⨅ l : L _⦋0⦌, nerveEquiv (opObjEquiv (f.app _ l)) := by
  let τ := thinOp (thinNerve J)
  let x : (nerve J).op _⦋0⦌ := opObjEquiv.symm (nerveEquiv.symm
    (⨅ l : L _⦋0⦌, nerveEquiv (opObjEquiv (f.app _ l))))
  have value : nerveEquiv (opObjEquiv x) =
      ⨅ l : L _⦋0⦌, nerveEquiv (opObjEquiv (f.app _ l)) :=
    Equiv.apply_symm_apply _ _
  have hx (l : L _⦋0⦌) : τ.R (f.app _ l) x := by
    change nerveEquiv (opObjEquiv x) ≤ _
    rw [value]
    exact iInf_le _ l
  have apex := coconeApex_mkCocone f τ x hx
  refine ⟨mkCocone f τ x hx, isColimitCocone_of_thin f τ _ fun d => ?_, ?_⟩
  · rw [apex]
    change _ ≤ nerveEquiv (opObjEquiv x)
    rw [value]
    exact le_iInf fun l => rel_coconeApex τ d l
  · rw [apex, value]

theorem Thin.rel_map {S Z : SSet.{u}}
    (σ : Thin S) (τ : Thin Z) (q : S ⟶ Z)
    {v w : S _⦋0⦌} (hvw : σ.R v w) :
    τ.R (q.app _ v) (q.app _ w) := by
  have along := τ.rel_app q (yonedaEquiv (edgeMap σ hvw))
  rw [vtx_yonedaEquiv, edgeMap_zero, vtx_yonedaEquiv, edgeMap_one] at along
  exact along

/-- The apex of a colimit cocone in a thin simplicial set lies below the apex of any other
cocone. -/
theorem rel_of_isColimitCocone {L Z : SSet.{u}}
    {f : L ⟶ Z} (τ : Thin Z) {c : (coconeSpace f) _⦋0⦌}
    (hc : IsColimitCocone c) (d : (coconeSpace f) _⦋0⦌) :
    τ.R (coconeApex c) (coconeApex d) := by
  have γ : (homSpace (coconeSpace f) c d) _⦋0⦌ :=
    Classical.choice (nonempty_of_trivialFibrations (hc d))
  rcases exists_edge_coconeApex γ with ⟨s, src, tgt⟩
  have along := τ.rel s
  rw [← δ_one_eq_vtx, src, ← δ_zero_eq_vtx, tgt] at along
  exact along

theorem expSHom_ev_map {L Z Z' : SSet.{u}}
    (q : Z ⟶ Z') (l : L _⦋0⦌) (m : (sHom L Z) _⦋0⦌) :
    (expSHom L Z').ev l (((ihom L).map q).app _ m) =
      q.app _ ((expSHom L Z).ev l m) :=
  expIhom_ev_map q l m

/-- Criterion for a map `q` of thin simplicial sets to carry a cocone to a colimit: `q` of the apex
should lie below the apex of each cocone under the composite diagram. -/
theorem mapsToColimit_of_thin {L S Z : SSet.{u}}
    {f : L ⟶ S} (σ : Thin S) (τ : Thin Z)
    (q : S ⟶ Z) (c : (coconeSpace f) _⦋0⦌)
    (hq : ∀ d : (coconeSpace (f ≫ q)) _⦋0⦌,
      τ.R (q.app _ (coconeApex c)) (coconeApex d)) :
    MapsToColimit q c := by
  have above (l : L _⦋0⦌) :
      τ.R ((f ≫ q).app _ l) (q.app _ (coconeApex c)) :=
    σ.rel_map τ q (rel_coconeApex σ c l)
  refine ⟨mkCocone (f ≫ q) τ _ above, coconeApex_mkCocone _ _ _ _, ?_,
    isColimitCocone_of_thin _ τ _ fun d => by
      rw [coconeApex_mkCocone]
      exact hq d⟩
  refine (expIhom L _).ext₀ ((expSHom Δ[1] Z).thin τ).sep fun l => ?_
  refine (expSHom Δ[1] Z).ext₀ τ.sep fun t => ?_
  rcases stdSimplex.obj₀Equiv.symm.surjective t with ⟨j, rfl⟩
  have legs : (expIhom L (sHom Δ[1] Z)).ev l
        (((ihom L).map ((ihom Δ[1]).map q)).app _ (coconeLegs c)) =
      ((ihom Δ[1]).map q).app _
        ((expIhom L (sHom Δ[1] S)).ev l (coconeLegs c)) :=
    expIhom_ev_map _ l _
  have legNew := cocone_leg _ (mkCocone (f ≫ q) τ _ above) l
  have legOld := cocone_leg f c l
  rw [legs, expSHom_ev_map]
  rcases (show j = 0 ∨ j = 1 by fin_cases j <;> simp) with rfl | rfl
  · rw [legNew.1, legOld.1]
    rfl
  · rw [legNew.2, legOld.2, coconeApex_mkCocone]

/-- The underlying type of the cograph of `G : P → P`: two copies of `P`, whose elements are pairs
`(r, j)` with `j` equal to `0` or `1`. -/
@[nolint unusedArguments]
def Cograph {P : Type u} [CompleteLattice P]
    (_φ : sInfHom P P) : Type u :=
  P × Fin 2

namespace Cograph

variable {P : Type u} [CompleteLattice P]
variable {G : sInfHom P P}

theorem map_mono {r s : P}
    (hrs : r ≤ s) : G r ≤ G s := by
  have onPair := map_sInf (α := P) (β := P) G {r, s}
  rw [Set.image_pair, sInf_pair, sInf_pair, inf_eq_left.2 hrs] at onPair
  exact onPair.le.trans inf_le_right

/-- The order of the cograph: within a copy of `P` it is that of `P`, and `(r, 0) ≤ (s, 1)` means
`r ≤ G s`. -/
instance :
    Preorder (Cograph G) where
  le v w :=
    (v.2 = w.2 ∧ v.1 ≤ w.1) ∨
      (v.2 = 0 ∧ w.2 = 1 ∧ v.1 ≤ G w.1)
  le_refl v := Or.inl ⟨rfl, le_rfl⟩
  le_trans v₀ v₁ v₂ := by
    rintro (⟨e, h⟩ | ⟨z, o, h⟩) (⟨e', h'⟩ | ⟨z', o', h'⟩)
    · exact Or.inl ⟨e.trans e', h.trans h'⟩
    · exact Or.inr ⟨e.trans z', o', h.trans h'⟩
    · exact Or.inr ⟨z, e'.symm.trans o, h.trans (map_mono h')⟩
    · exact absurd (o.symm.trans z') (by decide)

/-- The element `(r, j)` of the cograph. -/
def mk (r : P) (j : Fin 2) :
    Cograph G :=
  (r, j)

@[simp] theorem mk_fst (r : P) (j : Fin 2) :
    (mk (G := G) r j).1 = r :=
  rfl

@[simp] theorem mk_snd (r : P) (j : Fin 2) :
    (mk (G := G) r j).2 = j :=
  rfl

theorem le_def {v w : Cograph G} :
    v ≤ w ↔
      (v.2 = w.2 ∧ v.1 ≤ w.1) ∨
        (v.2 = 0 ∧ w.2 = 1 ∧ v.1 ≤ G w.1) :=
  Iff.rfl

theorem snd_mono {v w : Cograph G}
    (hvw : v ≤ w) : v.2 ≤ w.2 := by
  rcases le_def.1 hvw with ⟨e, -⟩ | ⟨z, o, -⟩
  · exact e.le
  · rw [z, o]
    decide

end Cograph

variable {P : Type u} [CompleteLattice P]
variable (G : sInfHom P P)

/-- The map `N(Cograph G) ⟶ Δ¹` remembering only the index `j` of a pair `(r, j)`. -/
def proj :
    nerve (Cograph G) ⟶ Δ[1] where
  app d := ↾fun s =>
    stdSimplex.objMk ⟨fun j => (s.obj j).2, fun _ _ hij =>
      Cograph.snd_mono (leOfHom (s.map (homOfLE hij)))⟩

theorem proj_app_zero
    (v : (nerve (Cograph G)) _⦋0⦌) :
    stdSimplex.obj₀Equiv ((proj G).app _ v) =
      (nerveEquiv v).2 :=
  rfl

/-- `Mⱼ`, the fibre of `proj G` over the vertex `j`. -/
abbrev fibre (j : Fin 2) : SSet.{u} :=
  correspondenceFiber (proj G) j

variable {G}

theorem mem_fullSubcomplex_zero {S : SSet.{u}}
    {A : S _⦋0⦌ → Prop} {v : S _⦋0⦌} :
    v ∈ (fullSubcomplex S A).obj (op ⦋0⦌) ↔ A v := by
  have fixed (θ : ⦋0⦌ ⟶ ⦋0⦌) : S.map θ.op v = v := by
    rw [SimplexCategory.isTerminalZero.hom_ext θ (𝟙 _), op_id, Functor.map_id_apply]
  constructor
  · intro hv
    have every : ∀ θ : ⦋0⦌ ⟶ ⦋0⦌, A (S.map θ.op v) := hv
    have atId := every (𝟙 _)
    rwa [fixed] at atId
  · intro hv
    change ∀ θ : ⦋0⦌ ⟶ ⦋0⦌, A (S.map θ.op v)
    intro θ
    rwa [fixed]

/-- The pair `(r, j)`, seen as a vertex of `Mⱼ`. -/
def mkF (r : P) (j : Fin 2) :
    (fibre G j) _⦋0⦌ :=
  ⟨nerveEquiv.symm (Cograph.mk r j),
    mem_fullSubcomplex_zero.2 (by
      change (nerveEquiv (nerveEquiv.symm
        (Cograph.mk (G := G) r j))).2 = j
      rw [Equiv.apply_symm_apply]
      rfl)⟩

/-- The element of `P` underlying a vertex of a fibre. -/
def fib {i : Fin 2}
    (v : (fibre G i) _⦋0⦌) : P :=
  (nerveEquiv v.1 : Cograph G).1

theorem snd_fib {i : Fin 2}
    (v : (fibre G i) _⦋0⦌) :
    (nerveEquiv v.1 : Cograph G).2 = i := by
  refine mem_fullSubcomplex_zero.1 v.2

theorem fib_mkF (r : P) (j : Fin 2) :
    fib (mkF (G := G) r j) = r := by
  rw [fib, mkF,
    Equiv.apply_symm_apply]
  rfl

theorem mkF_fib {i : Fin 2}
    (v : (fibre G i) _⦋0⦌) :
    (mkF (fib v) i).1 = v.1 := by
  refine nerveEquiv.injective ?_
  rw [mkF, Equiv.apply_symm_apply]
  exact Prod.ext rfl (snd_fib v).symm

/-- Thinness of the nerve of the cograph. -/
abbrev TM :
    Thin (nerve (Cograph G)) :=
  thinNerve (Cograph G)

/-- Thinness of the fibres, as full subcomplexes of the nerve of the cograph. -/
abbrev TF (G : sInfHom P P)
    (j : Fin 2) : Thin (fibre G j) :=
  thinFull TM _

theorem TF_R {i : Fin 2}
    {v w : (fibre G i) _⦋0⦌} :
    (TF G i).R v w ↔ fib v ≤ fib w := by
  change (nerveEquiv v.1 : Cograph G) ≤ (nerveEquiv w.1 : Cograph G) ↔ _
  rw [Cograph.le_def, snd_fib v, snd_fib w]
  constructor
  · rintro (⟨-, h⟩ | ⟨z, o, -⟩)
    · exact h
    · exact absurd (z.symm.trans o) (by decide)
  · intro h
    exact Or.inl ⟨rfl, h⟩

/-- In a horn of dimension `≥ 2`, each vertex is the constant simplex on the number it
names. -/
theorem horn_vertex_eq {d : ℕ} {k : Fin (d + 3)}
    (v : (Λ[d + 2, k] : SSet.{u}) _⦋0⦌) :
    v = horn.const d k (v.val 0) (op ⦋0⦌) := by
  refine Subtype.ext (SSet.stdSimplex.ext _ _ fun m => ?_)
  fin_cases m
  rfl

/-- Two maps into a standard simplex agree as soon as they agree on vertices. -/
theorem stdSimplex_hom_ext' {S : SSet.{u}} {d : ℕ}
    {p q : S ⟶ Δ[d]}
    (hpq : ∀ v : S _⦋0⦌, p.app _ v = q.app _ v) :
    p = q := by
  ext ⟨c⟩ s
  induction c using SimplexCategory.rec with
  | _ c =>
    apply SSet.stdSimplex.ext
    intro j
    have value (r : S ⟶ Δ[d]) :
        r.app _ s j = r.app _ (vtx s j) 0 := by
      rw [vtx_app]
      rfl
    change p.app _ s j = q.app _ s j
    rw [value p, value q, hpq]

/-- A sufficient condition for an edge `v ⟶ w` of `N(Cograph G)` to be `proj G`-Cartesian: any
`r ≤ w` whose image in `Δ¹` does not exceed that of `v` satisfies `r ≤ v`. -/
theorem isCartesianEdge_of_le
    (e : (nerve (Cograph G)) _⦋1⦌)
    (he : ∀ r : Cograph G, r ≤ nerveEquiv (vtx e 1) →
      r.2 ≤ (nerveEquiv (vtx e 0)).2 → r ≤ nerveEquiv (vtx e 0)) :
    IsCartesianEdge (proj G) e := by
  intro d α β hα sq
  rcases yonedaEquiv.symm.surjective β with ⟨b, rfl⟩
  -- a vertex of the horn is determined by its number
  have same (v w : (Λ[d + 2, Fin.last (d + 2)] : SSet.{u}) _⦋0⦌)
      (hvw : v.val 0 = w.val 0) : v = w := by
    rw [horn_vertex_eq v, hvw, ← horn_vertex_eq w]
  -- the values of the horn on its vertices
  let ν : Fin (d + 3) → Cograph G := fun j =>
    nerveEquiv (α.app _ (horn.const d (Fin.last (d + 2)) j (op ⦋0⦌)))
  have hb : ∀ j, b j = (ν j).2 := by
    intro j
    have square :
        (α ≫ proj G).app _ (horn.const d (Fin.last (d + 2)) j (op ⦋0⦌)) =
          (Λ[d + 2, Fin.last (d + 2)].ι ≫ yonedaEquiv.symm b).app _
            (horn.const d (Fin.last (d + 2)) j (op ⦋0⦌)) := by
      rw [sq.w]
    exact (congrArg (fun y => y 0) square).symm
  -- the order relations witnessed by edges of the horn
  have chain (j l : Fin (d + 3)) (hjl : j ≤ l)
      (few : ({Fin.last (d + 2), j, l} : Finset (Fin (d + 3))).card ≤ d + 2) :
      ν j ≤ ν l := by
    have src : vtx (horn.edge (d + 2) (Fin.last (d + 2)) j l hjl few) 0 =
        horn.const d (Fin.last (d + 2)) j (op ⦋0⦌) := by
      apply same
      rfl
    have tgt : vtx (horn.edge (d + 2) (Fin.last (d + 2)) j l hjl few) 1 =
        horn.const d (Fin.last (d + 2)) l (op ⦋0⦌) := by
      apply same
      rfl
    have along := (TM (G := G)).rel_app α
      (horn.edge (d + 2) (Fin.last (d + 2)) j l hjl few)
    rw [src, tgt] at along
    exact along
  have mono : Monotone ν := by
    intro j l hjl
    by_cases few : ({Fin.last (d + 2), j, l} : Finset (Fin (d + 3))).card ≤ d + 2
    · exact chain j l hjl few
    · -- only the edge `0 ⟶ 1` of the two-dimensional horn is missing
      have atMost : ({Fin.last (d + 2), j, l} : Finset (Fin (d + 3))).card ≤ 3 :=
        Finset.card_le_three
      obtain rfl : d = 0 := by omega
      have missing : j = 0 ∧ l = 1 := by
        revert few hjl
        revert j l
        decide
      rcases missing with ⟨rfl, rfl⟩
      have src : vtx (horn.edge (0 + 2) (Fin.last (0 + 2))
          (Fin.last (0 + 1)).castSucc (Fin.last (0 + 2))
          (Fin.le_last _) (by decide)) 0 = horn.const 0
            (Fin.last (0 + 2)) 1 (op ⦋0⦌) := by
        apply same
        rfl
      have tgt : vtx (horn.edge (0 + 2) (Fin.last (0 + 2))
          (Fin.last (0 + 1)).castSucc (Fin.last (0 + 2))
          (Fin.le_last _) (by decide)) 1 = horn.const 0
            (Fin.last (0 + 2)) 2 (op ⦋0⦌) := by
        apply same
        rfl
      have one_eq : ν 1 = nerveEquiv (vtx e 0) := by
        rw [← hα, ← vtx_app, src]
      have two_eq : ν 2 = nerveEquiv (vtx e 1) := by
        rw [← hα, ← vtx_app, tgt]
      have below : ν 0 ≤ ν 2 := chain 0 2 (by decide) (by decide)
      rw [two_eq] at below
      have index := stdSimplex.monotone_apply b (show (0 : Fin 3) ≤ 1 by decide)
      change b 0 ≤ b 1 at index
      rw [hb 0, hb 1, one_eq] at index
      rw [one_eq]
      exact he _ below index
  let filler : (nerve (Cograph G)) _⦋d + 2⦌ :=
    mono.functor
  refine ⟨⟨{
    l := yonedaEquiv.symm filler
    fac_left := ?_
    fac_right := ?_ }⟩⟩
  · refine (TM (G := G)).sep _ _ fun x => ?_
    refine nerveEquiv.injective ?_
    conv_rhs => rw [horn_vertex_eq x]
    rfl
  · refine stdSimplex_hom_ext' fun x => ?_
    refine SSet.stdSimplex.ext _ _ fun m => ?_
    fin_cases m
    exact (hb (x 0)).symm

/-- Each fibre `Mⱼ ≅ N(P)` admits all limits, with the infimum of the diagram as apex of the limit
cone. -/
theorem hasFiniteColimits_op_fibre (j : Fin 2) :
    HasFiniteColimits (fibre G j).op := by
  intro L _ f
  let τ := thinOp (TF G j)
  let x : (fibre G j).op _⦋0⦌ := opObjEquiv.symm
    (mkF (⨅ l : L _⦋0⦌, fib (opObjEquiv (f.app _ l))) j)
  have hx (l : L _⦋0⦌) : τ.R (f.app _ l) x := by
    change (TF G j).R (mkF _ j) _
    rw [TF_R, fib_mkF]
    exact iInf_le _ l
  refine ⟨mkCocone f τ x hx, isColimitCocone_of_thin f τ _ fun d => ?_⟩
  rw [coconeApex_mkCocone]
  change (TF G j).R _ (mkF _ j)
  rw [TF_R, fib_mkF]
  exact le_iInf fun l => TF_R.1 (rel_coconeApex τ d l)

/-- Given an edge `e` of `Δ¹` and a vertex `w` over its target, some `proj G`-Cartesian edge over `e`
ends at `w`. -/
theorem isCartesianFibration
    (e : (Δ[1] : SSet.{u}) _⦋1⦌)
    (w : (nerve (Cograph G)) _⦋0⦌)
    (hw : (proj G).app _ w =
      (Δ[1] : SSet.{u}).δ 0 e) :
    ∃ s : (nerve (Cograph G)) _⦋1⦌,
      (proj G).app _ s = e ∧
        (nerve (Cograph G)).δ 0 s = w ∧
          IsCartesianEdge (proj G) s := by
  have over : (nerveEquiv w : Cograph G).2 = e 1 :=
    congr_arg (fun x => x 0) hw
  -- the source of the lift is the greatest element below `w` with index `e 0`
  obtain ⟨v, below, index, greatest⟩ : ∃ v : Cograph G,
      v ≤ nerveEquiv w ∧ v.2 = e 0 ∧
        ∀ r : Cograph G, r ≤ nerveEquiv w → r.2 ≤ v.2 → r ≤ v := by
    have ordered : e 0 ≤ e 1 :=
      stdSimplex.monotone_apply e (Fin.zero_le 1)
    have ends : ∀ i j : Fin 2, i ≤ j → ¬ i = j → i = 0 ∧ j = 1 := by
      decide
    by_cases same : e 0 = e 1
    · exact ⟨nerveEquiv w, le_rfl, over.trans same.symm, fun _ hr _ => hr⟩
    · obtain ⟨low, high⟩ := ends _ _ ordered same
      refine ⟨Cograph.mk (G (nerveEquiv w : Cograph G).1) 0,
        Cograph.le_def.2 (Or.inr ⟨rfl, over.trans high, le_rfl⟩),
        low.symm, fun r hr hr₀ => ?_⟩
      have bottom : r.2 = 0 := Fin.le_zero_iff.1 hr₀
      rcases Cograph.le_def.1 hr with ⟨level, -⟩ | ⟨-, -, under⟩
      · exact absurd (low.trans (bottom.symm.trans (level.trans over))) same
      · exact Cograph.le_def.2 (Or.inl ⟨bottom, under⟩)
  have related : (TM (G := G)).R (nerveEquiv.symm v) w := by
    change nerveEquiv (nerveEquiv.symm v) ≤ nerveEquiv w
    rw [Equiv.apply_symm_apply]
    exact below
  have atZero : nerveEquiv (vtx (yonedaEquiv (edgeMap TM related)) 0) = v := by
    rw [vtx_yonedaEquiv]
    have start := congrArg nerveEquiv (edgeMap_zero TM related)
    exact start.trans (Equiv.apply_symm_apply _ _)
  have atOne : vtx (yonedaEquiv (edgeMap TM related)) 1 = w := by
    rw [vtx_yonedaEquiv]
    exact edgeMap_one TM related
  refine ⟨yonedaEquiv (edgeMap TM related), ?_, ?_, ?_⟩
  · refine SSet.stdSimplex.ext _ _ fun j => ?_
    fin_cases j
    · exact (congr_arg (fun x : Cograph G => x.2) atZero).trans index
    · exact (congr_arg (fun x => (nerveEquiv x : Cograph G).2) atOne).trans over
  · rw [δ_zero_eq_vtx, atOne]
  · refine isCartesianEdge_of_le _ fun r hr hrv => ?_
    rw [atOne] at hr
    rw [atZero] at hrv ⊢
    exact greatest r hr hrv

/-- The functor between the fibres of `proj G`, from `M₁` to `M₀`, sending `(y, 1)` to
`(G y, 0)`. -/
def fibreFunctor :
    fibre G 1 ⟶
      fibre G 0 :=
  (TF G 0).lift (fun v => mkF (G (fib v)) 0) fun s => by
    have under := TF_R.1 ((TF G 1).rel s)
    rw [TF_R, fib_mkF, fib_mkF]
    exact Cograph.map_mono under

theorem fibreFunctor_app
    (v : (fibre G 1) _⦋0⦌) :
    (fibreFunctor (G := G)).app _ v =
      mkF (G (fib v)) 0 :=
  Thin.lift_app _ _ _ v

/-- Where the transport sends the vertex `(v, x)`: to `(G v, 0)` if `x = 0` and to `(v, 1)` if
`x = 1`. -/
def transportVal
    (v : (fibre G 1) _⦋0⦌)
    (x : (Δ[1] : SSet.{u}) _⦋0⦌) :
    Cograph G :=
  if stdSimplex.obj₀Equiv x = 0
    then Cograph.mk (G (fib v)) 0
    else Cograph.mk (fib v) 1

theorem transportVal_zero
    (v : (fibre G 1) _⦋0⦌) :
    transportVal v (stdSimplex.obj₀Equiv.symm 0) =
      Cograph.mk (G (fib v)) 0 := by
  unfold transportVal
  refine if_pos ?_
  exact Equiv.apply_symm_apply _ _

theorem transportVal_one
    (v : (fibre G 1) _⦋0⦌) :
    transportVal v (stdSimplex.obj₀Equiv.symm 1) =
      Cograph.mk (fib v) 1 := by
  unfold transportVal
  refine if_neg ?_
  rw [Equiv.apply_symm_apply]
  decide

/-- The map `M₁ × Δ¹ ⟶ M` whose restriction to `{y} × Δ¹` is the Cartesian edge
`(G y, 0) ⟶ (y, 1)`. -/
def transport :
    fibre G 1 ⊗ Δ[1] ⟶
      nerve (Cograph G) :=
  TM.lift (fun x => nerveEquiv.symm (transportVal x.1 x.2)) fun s => by
    have values (v w : Cograph G) (hvw : v ≤ w) :
        (TM (G := G)).R (nerveEquiv.symm v) (nerveEquiv.symm w) := by
      change nerveEquiv (nerveEquiv.symm v) ≤ nerveEquiv (nerveEquiv.symm w)
      simpa only [Equiv.apply_symm_apply] using hvw
    have up : fib (vtx s.1 0) ≤ fib (vtx s.1 1) :=
      TF_R.1 ((TF G 1).rel s.1)
    have index : stdSimplex.obj₀Equiv (vtx s.2 0) ≤
        stdSimplex.obj₀Equiv (vtx s.2 1) :=
      stdSimplex.monotone_apply s.2 (Fin.zero_le 1)
    refine values _ _ ?_
    change transportVal (vtx s.1 0) (vtx s.2 0) ≤
      transportVal (vtx s.1 1) (vtx s.2 1)
    unfold transportVal
    by_cases lo : stdSimplex.obj₀Equiv (vtx s.2 0) = 0
    · by_cases hi : stdSimplex.obj₀Equiv (vtx s.2 1) = 0
      · rw [if_pos lo, if_pos hi]
        exact Or.inl ⟨rfl, Cograph.map_mono up⟩
      · rw [if_pos lo, if_neg hi]
        exact Or.inr ⟨rfl, rfl, Cograph.map_mono up⟩
    · have hi : ¬ stdSimplex.obj₀Equiv (vtx s.2 1) = 0 := fun z =>
        lo (Fin.le_zero_iff.1 (index.trans (le_of_eq z)))
      rw [if_neg lo, if_neg hi]
      exact Or.inl ⟨rfl, up⟩

theorem transport_app
    (v : (fibre G 1) _⦋0⦌)
    (x : (Δ[1] : SSet.{u}) _⦋0⦌) :
    (transport (G := G)).app _ (pair v x) =
      nerveEquiv.symm (transportVal v x) :=
  Thin.lift_app _ _ _ (pair v x)

theorem transport_zero :
    lift (𝟙 _)
        (const (stdSimplex.obj₀Equiv.symm 0)) ≫
      transport (G := G) =
        fibreFunctor ≫ Subcomplex.ι _ := by
  refine TM.sep _ _ fun v => ?_
  change (transport (G := G)).app _ (pair v ((const _).app _ v)) =
    (fibreFunctor.app _ v).1
  rw [fibreFunctor_app, const_app_zero, transport_app, transportVal_zero]
  rfl

theorem transport_one :
    lift (𝟙 _)
        (const (stdSimplex.obj₀Equiv.symm 1)) ≫
      transport (G := G) =
        Subcomplex.ι _ := by
  refine TM.sep _ _ fun v => ?_
  have value := transport_app (G := G) v (stdSimplex.obj₀Equiv.symm 1)
  rw [transportVal_one] at value
  change (transport (G := G)).app _ (pair v ((const _).app _ v)) = v.1
  rw [const_app_zero]
  exact value.trans (mkF_fib v)

theorem transport_over :
    transport (G := G) ≫ proj G =
      snd _ _ := by
  refine stdSimplex_hom_ext' fun x => ?_
  refine stdSimplex.obj₀Equiv.injective ?_
  change (nerveEquiv ((transport (G := G)).app _
    (pair x.1 x.2)) : Cograph G).2 = stdSimplex.obj₀Equiv x.2
  obtain ⟨j, hj⟩ := stdSimplex.obj₀Equiv.symm.surjective x.2
  rw [← hj, transport_app,
    Equiv.apply_symm_apply, Equiv.apply_symm_apply]
  obtain rfl | rfl : j = 0 ∨ j = 1 := by
    fin_cases j <;> simp
  · rw [transportVal_zero]
    rfl
  · rw [transportVal_one]
    rfl

theorem isCartesianEdge_transport
    (v : (fibre G 1) _⦋0⦌) :
    IsCartesianEdge (proj G)
      (yonedaEquiv
        (lift (const v) (𝟙 Δ[1]) ≫
          transport (G := G))) := by
  have ends (j : Fin 2) :
      nerveEquiv (vtx (yonedaEquiv
        (lift (const v) (𝟙 Δ[1]) ≫ transport (G := G))) j) =
          transportVal v (stdSimplex.obj₀Equiv.symm j) := by
    rw [vtx_yonedaEquiv]
    change
      nerveEquiv
        ((transport (G := G)).app _ (pair
          ((const (X := (Δ[1] : SSet.{u})) v).app _ (stdSimplex.obj₀Equiv.symm j))
          (stdSimplex.obj₀Equiv.symm j))) = _
    rw [const_app_zero,
      transport_app, Equiv.apply_symm_apply]
  refine isCartesianEdge_of_le _ fun r hr index => ?_
  rw [ends, transportVal_one] at hr
  rw [ends, transportVal_zero] at index ⊢
  have bottom : r.2 = 0 := Fin.le_zero_iff.1 index
  rcases Cograph.le_def.1 hr with ⟨level, -⟩ | ⟨-, -, under⟩
  · have clash : (0 : Fin 2) = 1 := bottom.symm.trans level
    exact absurd clash (by decide)
  · exact Cograph.le_def.2 (Or.inl ⟨bottom, under⟩)

theorem isLeftExact_fibreFunctor :
    IsLeftExact
      (fibreFunctor (G := G)) := by
  intro L _ f κ hκ
  -- the infimum of the diagram is below the apex of the limit cone `κ`
  let low := ⨅ l : L _⦋0⦌,
    fib (opObjEquiv (f.app _ l))
  have cone (l : L _⦋0⦌) :
      (thinOp (TF G 1)).R (f.app _ l) (opObjEquiv.symm (mkF low 1)) := by
    change (TF G 1).R (mkF low 1) _
    rw [TF_R, fib_mkF]
    exact iInf_le _ l
  have factor := rel_of_isColimitCocone (thinOp (TF G 1)) hκ
    (mkCocone f _ _ cone)
  rw [coconeApex_mkCocone] at factor
  change (TF G 1).R (mkF low 1) (opObjEquiv (coconeApex κ)) at factor
  rw [TF_R, fib_mkF] at factor
  have image : G low =
      ⨅ l : L _⦋0⦌, G (fib (opObjEquiv (f.app _ l))) :=
    map_iInf G _
  refine mapsToColimit_of_thin
    (thinOp (TF G 1)) (thinOp (TF G 0)) _ κ fun ω => ?_
  change (TF G 0).R (opObjEquiv (coconeApex ω))
    (fibreFunctor.app _ (opObjEquiv (coconeApex κ)))
  rw [TF_R, fibreFunctor_app, fib_mkF]
  refine le_trans ?_ (Cograph.map_mono factor)
  refine le_of_le_of_eq ?_ image.symm
  refine le_iInf fun l => ?_
  have leg := rel_coconeApex (thinOp (TF G 0)) ω l
  change (TF G 0).R _ (fibreFunctor.app _ (opObjEquiv (f.app _ l))) at leg
  rw [TF_R, fibreFunctor_app, fib_mkF] at leg
  exact leg

variable (G) in
/-- For `G : P → P` preserving infima, `proj G : N(Cograph G) ⟶ Δ¹` is a left exact
correspondence. Its two fibres are copies of `N(P)` and so have all limits; the Cartesian lifts are
the edges `(G y, 0) ⟶ (y, 1)`; and the induced functor `M₁ ⟶ M₀` is `G`, which preserves limits.
See more: Lurie, Higher Algebra, Definition A.8.6. -/
def cographCorrespondence :
    LeftExactCorrespondence (proj G) :=
  { hasFiniteLimits₀ := hasFiniteColimits_op_fibre 0,
    hasFiniteLimits₁ := hasFiniteColimits_op_fibre 1,
    isCartesianFibration := isCartesianFibration, functor := fibreFunctor,
    transport := transport, transport_zero := transport_zero,
    transport_one := transport_one, transport_over := transport_over,
    isCartesianEdge_transport := isCartesianEdge_transport,
    isLeftExact := isLeftExact_fibreFunctor }

/-- The identity correspondence `Δ¹ × Δ¹ ⟶ Δ¹` on `Δ¹ = N(Bool)`, where `Bool` is the complete
lattice `⊥ < ⊤`. Here `N(Cograph id) = N(Bool × Δ¹)` is projected to the second factor, both fibres
`M₀` and `M₁` are `N(Bool)` with infima as finite limits, the Cartesian edges are
`(y, 0) ⟶ (y, 1)`, and `M₁ ⟶ M₀` is the identity, which is left exact.
See more: Lurie, Higher Algebra, Definition A.8.6. -/
def boolIdCorrespondence :
    LeftExactCorrespondence
      (proj (sInfHom.id Bool)) :=
  cographCorrespondence _

/-- The map `Bool → Bool` with constant value `⊤`; it preserves every infimum. -/
def topsInfHom :
    sInfHom Bool Bool where
  toFun _ := ⊤
  map_sInf' _ := (sInf_eq_top.2 (by
    rintro _ ⟨_, _, rfl⟩
    rfl)).symm

/-- The correspondence `N(Bool) ⋆ N(Bool) ⟶ Δ¹` given by the join, that is `N(Cograph (const ⊤))`:
each vertex over `0` lies below each vertex over `1`. Both fibres `M₀` and `M₁` are `N(Bool)`, the
Cartesian edges are `(⊤, 0) ⟶ (y, 1)`, and `M₁ ⟶ M₀` is constant at the final object `⊤`, hence
left exact. This is the correspondence of the trivially glued recollement.
See more: Lurie, Higher Algebra, Definition A.8.6. -/
def boolJoinCorrespondence :
    LeftExactCorrespondence
      (proj topsInfHom) :=
  cographCorrespondence _

/-- The preimage map on the complete lattice `Set Bool` for the constant function `Bool → Bool` at
`true`: it takes `S` to `univ` when `true ∈ S` and to `∅` otherwise. Being a homomorphism of complete
lattices, it preserves all infima. -/
def constTruePreimage :
    sInfHom (Set Bool) (Set Bool) :=
  (CompleteLatticeHom.setPreimage (fun _ : Bool => true) :
    CompleteLatticeHom _ _)

/-- The glued correspondence `N(Cograph G) ⟶ Δ¹` for `G = (fun _ => true)⁻¹ : Set Bool → Set Bool`.
Each fibre is the nerve `N(Set Bool)` of the Boolean lattice with four elements, and
`(S, 0) ≤ (T, 1)` holds exactly when `S ⊆ G T`. The Cartesian lifts are the edges
`(G T, 0) ⟶ (T, 1)`, so the functor `M₁ ⟶ M₀` determined by `p` is `G`. It is neither constant nor an
equivalence, and it is left exact because it preserves all infima.
See more: Lurie, Higher Algebra, Definition A.8.6. -/
def setBoolPreimageCorrespondence :
    LeftExactCorrespondence
      (proj constTruePreimage) :=
  cographCorrespondence _

end HT.Witnesses.AlgebraicTopology.Quasicategory.Exodromy
