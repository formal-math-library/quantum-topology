import Canon.AlgebraicTopology.Quasicategory.Calculus.SeveralVariables

universe u

open CategoryTheory MonoidalCategory
  CartesianMonoidalCategory MonoidalClosed
  Limits Simplicial Opposite SimplicialCategory SSet

noncomputable section

namespace
  HT.Witnesses.AlgebraicTopology.Quasicategory.Calculus.SeveralVariables

/-- The vertex number `j` of a `d`-dimensional simplex `s`. -/
def vtx {S : SSet.{u}} {d : ℕ} (s : S _⦋d⦌) (j : Fin (d + 1)) :
    S _⦋0⦌ :=
  S.map (SimplexCategory.const ⦋0⦌ ⦋d⦌ j).op s

theorem vtx_app {S S' : SSet.{u}} (p : S ⟶ S') {d : ℕ} (s : S _⦋d⦌)
    (j : Fin (d + 1)) : p.app _ (vtx s j) = vtx (p.app _ s) j :=
  NatTrans.naturality_apply p (SimplexCategory.const ⦋0⦌ ⦋d⦌ j).op s

theorem vtx_map {S : SSet.{u}} {c d : ℕ} (r : ⦋c⦌ ⟶ ⦋d⦌) (s : S _⦋d⦌)
    (j : Fin (c + 1)) : vtx (S.map r.op s) j = vtx s (r.toOrderHom j) := by
  unfold vtx
  simp only [← Functor.map_comp_apply, ← op_comp, SimplexCategory.const_comp]

theorem vtx_zero {S : SSet.{u}} (s : S _⦋0⦌) (j : Fin 1) :
    vtx s j = s := by
  obtain rfl : j = 0 := Subsingleton.elim j 0
  rw [vtx, SimplexCategory.const_eq_id, op_id, Functor.map_id_apply]

/-- The degenerate edge at the vertex `v`. -/
def degEdge {S : SSet.{u}} (v : S _⦋0⦌) : S _⦋1⦌ :=
  S.map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op v

theorem vtx_degEdge {S : SSet.{u}} (v : S _⦋0⦌) (j : Fin 2) :
    vtx (degEdge v) j = v := by
  unfold degEdge
  rw [vtx_map]
  exact vtx_zero v _

theorem yonedaEquiv_symm_app_vtx {S : SSet.{u}} {d : ℕ} (s : S _⦋d⦌)
    (j : Fin (d + 1)) :
    (yonedaEquiv.symm s).app _ (stdSimplex.obj₀Equiv.symm j) = vtx s j :=
  rfl

/-- We call `Z` *separated* if a map into `Z` is determined by what it does to vertices. -/
def Sep (Z : SSet.{u}) : Prop :=
  ∀ ⦃S : SSet.{u}⦄ (p q : S ⟶ Z),
    (∀ v : S _⦋0⦌, p.app _ v = q.app _ v) → p = q

theorem Sep.ext {Z : SSet.{u}} (hZ : Sep Z) {d : ℕ} {s t : Z _⦋d⦌}
    (same : ∀ j, vtx s j = vtx t j) : s = t := by
  refine yonedaEquiv.symm.injective (hZ _ _ fun v => ?_)
  obtain ⟨j, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective v
  exact same j

/-- *Thinness* of `Z` for a transitive relation `R` on vertices: `Z` is separated, every edge
joins related vertices, and a vertex function sending edges to related pairs extends to a map
into `Z`, which is then unique. -/
structure Thin (Z : SSet.{u}) where
  /-- The relation on the vertices of `Z`. -/
  R : Z _⦋0⦌ → Z _⦋0⦌ → Prop
  sep : Sep Z
  rel (t : Z _⦋1⦌) : R (vtx t 0) (vtx t 1)
  trans {x y z : Z _⦋0⦌} : R x y → R y z → R x z
  /-- The simplicial map that extends a given vertex function. -/
  lift {S : SSet.{u}} (m : S _⦋0⦌ → Z _⦋0⦌)
    (hm : ∀ t : S _⦋1⦌, R (m (vtx t 0)) (m (vtx t 1))) : S ⟶ Z
  lift_app {S : SSet.{u}} (m : S _⦋0⦌ → Z _⦋0⦌)
    (hm : ∀ t : S _⦋1⦌, R (m (vtx t 0)) (m (vtx t 1))) (v : S _⦋0⦌) :
    (lift m hm).app _ v = m v

theorem Thin.refl {Z : SSet.{u}} (H : Thin Z) (v : Z _⦋0⦌) : H.R v v := by
  have loop := H.rel (degEdge v)
  rwa [vtx_degEdge, vtx_degEdge] at loop

theorem Thin.rel_app {S Z : SSet.{u}} (H : Thin Z) (p : S ⟶ Z) (t : S _⦋1⦌) :
    H.R (p.app _ (vtx t 0)) (p.app _ (vtx t 1)) := by
  rw [vtx_app, vtx_app]
  exact H.rel (p.app _ t)

theorem nerve_vtx {α : Type u} [Preorder α] {d : ℕ} (s : (nerve α) _⦋d⦌)
    (j : Fin (d + 1)) : nerveEquiv (vtx s j) = s.obj j :=
  rfl

theorem nerve_ext {α : Type u} [Preorder α] {d : ℕ} {s t : (nerve α) _⦋d⦌}
    (same : ∀ j, s.obj j = t.obj j) : s = t :=
  _root_.CategoryTheory.Functor.ext same fun _ _ _ => Subsingleton.elim _ _

/-- What the map to a nerve induced by a vertex function, increasing along edges, does to
simplices of dimension `d`. -/
def nerveLiftApp {α : Type u} [Preorder α] {S : SSet.{u}} (m : S _⦋0⦌ → α)
    (hm : ∀ t : S _⦋1⦌, m (vtx t 0) ≤ m (vtx t 1)) (d : ℕ) (s : S _⦋d⦌) :
    (nerve α) _⦋d⦌ :=
  Monotone.functor (f := fun i : Fin (d + 1) => m (vtx s i)) (fun i j hij => by
    have along := hm (S.map (SimplexCategory.mkOfLe i j hij).op s)
    rw [vtx_map, vtx_map] at along
    exact along)

/-- The nerve of a preorder is thin for the order relation. -/
def thinNerve (α : Type u) [Preorder α] : Thin (nerve α) where
  R a b := nerveEquiv a ≤ nerveEquiv b
  sep S p q agree := by
    refine NatTrans.ext (funext fun c => ConcreteCategory.hom_ext _ _ fun s => ?_)
    refine nerve_ext fun j => ?_
    rw [← nerve_vtx, ← nerve_vtx, ← vtx_app, ← vtx_app, agree]
  rel t := leOfHom (t.map (homOfLE (Fin.zero_le 1)))
  trans := le_trans
  lift {S} m hm :=
    { app c := ↾fun s => nerveLiftApp (fun w => nerveEquiv (m w)) hm c.unop.len s
      naturality := by
        rintro ⟨⟨a⟩⟩ ⟨⟨b⟩⟩ r
        refine ConcreteCategory.hom_ext _ _ fun s => ?_
        refine nerve_ext fun j => ?_
        change nerveEquiv (m (vtx (S.map r.unop.op s) j)) = nerveEquiv (m (vtx s _))
        rw [vtx_map]
        rfl }
  lift_app m hm v := by
    refine nerveEquiv.injective ?_
    change nerveEquiv (m (vtx v 0)) = nerveEquiv (m v)
    rw [vtx_zero]

/-- The only vertex of `Δ[0]`. -/
abbrev pt : (Δ[0] : SSet.{u}) _⦋0⦌ :=
  stdSimplex.obj₀Equiv.symm 0

theorem eq_pt (v : (Δ[0] : SSet.{u}) _⦋0⦌) : v = pt :=
  stdSimplex.obj₀Equiv.injective
    ((Fin.fin_one_eq_zero _).trans (Fin.fin_one_eq_zero _).symm)

theorem comp_app_apply {S S' S'' : SSet.{u}} (p : S ⟶ S') (q : S' ⟶ S'')
    {c : SimplexCategoryᵒᵖ} (s : S.obj c) :
    (p ≫ q).app _ s = q.app _ (p.app _ s) :=
  rfl

/-- The constant map at `w` sends every vertex to `w`. -/
theorem const_app_zero {S Z : SSet.{u}} (w : Z _⦋0⦌) (v : S _⦋0⦌) :
    (const w : S ⟶ Z).app (op ⦋0⦌) v = w := by
  have still (r : ⦋0⦌ ⟶ ⦋0⦌) : Z.map r.op w = w := by
    obtain rfl : r = 𝟙 _ := Subsingleton.elim _ _
    rw [op_id, Functor.map_id_apply]
  exact still _

theorem yonedaEquiv_symm_app_zero {S : SSet.{u}} (v : S _⦋0⦌)
    (o : (Δ[0] : SSet.{u}) _⦋0⦌) : (yonedaEquiv.symm v).app _ o = v := by
  rw [eq_pt o]
  exact (yonedaEquiv_symm_app_vtx v 0).trans (vtx_zero v 0)

theorem yonedaEquiv_symm_comp' {S S' : SSet.{u}} {d : ℕ} (s : S _⦋d⦌) (p : S ⟶ S') :
    yonedaEquiv.symm s ≫ p = yonedaEquiv.symm (p.app _ s) := by
  refine yonedaEquiv.injective ?_
  rw [yonedaEquiv_comp, Equiv.apply_symm_apply, Equiv.apply_symm_apply]

/-- `Δ[0]` is thin, any two vertices being related. -/
def thinPoint :
    Thin (Δ[0] : SSet.{u}) where
  R _ _ := True
  sep _ p q _ := stdSimplex.isTerminalObj₀.hom_ext p q
  rel _ := trivial
  trans _ _ := trivial
  lift {S} _ _ := stdSimplex.isTerminalObj₀.from S
  lift_app _ _ _ :=
    Eq.trans (eq_pt _) (eq_pt _).symm

theorem pullback_cond_app {U V W : SSet.{u}} (p : U ⟶ W) (q : V ⟶ W)
    {c : SimplexCategoryᵒᵖ} (s : (pullback p q).obj c) :
    p.app _ ((pullback.fst p q).app _ s) = q.app _ ((pullback.snd p q).app _ s) := by
  have commutes := NatTrans.congr_app (pullback.condition (f := p) (g := q)) c
  exact ConcreteCategory.congr_hom commutes s

theorem pullback_ext' {U V W : SSet.{u}} {p : U ⟶ W} {q : V ⟶ W} {d : ℕ}
    {s t : (pullback p q) _⦋d⦌}
    (left : (pullback.fst p q).app _ s = (pullback.fst p q).app _ t)
    (right : (pullback.snd p q).app _ s = (pullback.snd p q).app _ t) : s = t := by
  refine yonedaEquiv.symm.injective (pullback.hom_ext ?_ ?_)
  · rw [yonedaEquiv_symm_comp', yonedaEquiv_symm_comp', left]
  · rw [yonedaEquiv_symm_comp', yonedaEquiv_symm_comp', right]

/-- The vertex of the pullback given by two vertices lying over the same vertex of the base. -/
def pullbackVertex {U V W : SSet.{u}} {p : U ⟶ W} {q : V ⟶ W} (a : U _⦋0⦌) (b : V _⦋0⦌)
    (hab : p.app _ a = q.app _ b) : (pullback p q) _⦋0⦌ :=
  yonedaEquiv (pullback.lift (yonedaEquiv.symm a) (yonedaEquiv.symm b)
    (by rw [yonedaEquiv_symm_comp', hab, yonedaEquiv_symm_comp']))

theorem pullbackVertex_fst {U V W : SSet.{u}} {p : U ⟶ W} {q : V ⟶ W} (a : U _⦋0⦌)
    (b : V _⦋0⦌) (hab : p.app _ a = q.app _ b) :
    (pullback.fst p q).app _ (pullbackVertex a b hab) = a := by
  unfold pullbackVertex
  rw [← yonedaEquiv_comp, pullback.lift_fst, Equiv.apply_symm_apply]

theorem pullbackVertex_snd {U V W : SSet.{u}} {p : U ⟶ W} {q : V ⟶ W} (a : U _⦋0⦌)
    (b : V _⦋0⦌) (hab : p.app _ a = q.app _ b) :
    (pullback.snd p q).app _ (pullbackVertex a b hab) = b := by
  unfold pullbackVertex
  rw [← yonedaEquiv_comp, pullback.lift_snd, Equiv.apply_symm_apply]

/-- A pullback `U ×_W V` of thin simplicial sets over a separated base `W` is thin, with the
relation checked on both components. -/
def thinPullback {U V W : SSet.{u}} (p : U ⟶ W) (q : V ⟶ W) (HU : Thin U) (HV : Thin V)
    (sepW : Sep W) : Thin (pullback p q) where
  R a b := HU.R ((pullback.fst p q).app _ a) ((pullback.fst p q).app _ b) ∧
    HV.R ((pullback.snd p q).app _ a) ((pullback.snd p q).app _ b)
  sep S l r agree := by
    refine pullback.hom_ext (HU.sep _ _ fun w => ?_) (HV.sep _ _ fun w => ?_)
    · simp only [comp_app_apply, agree]
    · simp only [comp_app_apply, agree]
  rel t := ⟨HU.rel_app (pullback.fst p q) t, HV.rel_app (pullback.snd p q) t⟩
  trans r r' := ⟨HU.trans r.1 r'.1, HV.trans r.2 r'.2⟩
  lift m hm := pullback.lift (HU.lift (fun w => (pullback.fst p q).app _ (m w)) fun t => (hm t).1)
    (HV.lift (fun w => (pullback.snd p q).app _ (m w)) fun t => (hm t).2)
    (sepW _ _ fun w => by
      simp only [comp_app_apply, HU.lift_app, HV.lift_app, pullback_cond_app])
  lift_app m hm w := by
    refine pullback_ext' ?_ ?_
    · rw [← comp_app_apply, pullback.lift_fst, HU.lift_app]
    · rw [← comp_app_apply, pullback.lift_snd, HV.lift_app]

theorem sep_tensor {U V : SSet.{u}} (sepU : Sep U) (sepV : Sep V) : Sep (U ⊗ V) := by
  intro S p q agree
  refine CartesianMonoidalCategory.hom_ext _ _ (sepU _ _ fun w => ?_) (sepV _ _ fun w => ?_)
  · simp only [comp_app_apply, agree]
  · simp only [comp_app_apply, agree]

/-- The simplex of `J ⊗ S` whose components are `i` and `s`. -/
abbrev pair {J S : SSet.{u}} {d : ℕ} (i : J _⦋d⦌) (s : S _⦋d⦌) :
    (J ⊗ S) _⦋d⦌ :=
  (i, s)

theorem vtx_pair {J S : SSet.{u}} {d : ℕ} (i : J _⦋d⦌) (s : S _⦋d⦌)
    (j : Fin (d + 1)) : vtx (pair i s) j = pair (vtx i j) (vtx s j) :=
  rfl

theorem whiskerLeft_app_pair {J S S' : SSet.{u}} (p : S ⟶ S') {d : ℕ}
    (i : J _⦋d⦌) (s : S _⦋d⦌) :
    (J ◁ p).app _ (pair i s) = pair i (p.app _ s) :=
  rfl

/-- A presentation of `W` as the exponential `Z^J`: a bijection, natural in `S`, between maps
`S ⟶ W` and maps `J ⊗ S ⟶ Z`. -/
structure ExpData (W J Z : SSet.{u}) where
  /-- Transposition of maps into `W`. -/
  Φ {S : SSet.{u}} : (S ⟶ W) ≃ (J ⊗ S ⟶ Z)
  nat {S S' : SSet.{u}} (p : S ⟶ S') (q : S' ⟶ W) : Φ (p ≫ q) = J ◁ p ≫ Φ q

namespace ExpData

variable {W J Z : SSet.{u}} (D : ExpData W J Z)

/-- Evaluation of a vertex `w` of `Z^J` at a vertex `i` of `J`. -/
def ev (i : J _⦋0⦌) (w : W _⦋0⦌) : Z _⦋0⦌ :=
  (D.Φ (yonedaEquiv.symm w)).app _ (pair i pt)

theorem Φ_app {S : SSet.{u}} (p : S ⟶ W) (i : J _⦋0⦌) (v : S _⦋0⦌) :
    (D.Φ p).app _ (pair i v) = D.ev i (p.app _ v) := by
  symm
  rw [ev, ← yonedaEquiv_symm_comp', D.nat, comp_app_apply,
    whiskerLeft_app_pair, yonedaEquiv_symm_app_zero]

theorem ext₀ (sepZ : Sep Z) {w w' : W _⦋0⦌}
    (same : ∀ i, D.ev i w = D.ev i w') : w = w' := by
  refine yonedaEquiv.symm.injective ?_
  refine D.Φ.injective ?_
  refine sepZ _ _ fun c => ?_
  rw [show c = pair c.1 c.2 from rfl, D.Φ_app, D.Φ_app, yonedaEquiv_symm_app_zero,
    yonedaEquiv_symm_app_zero, same]

theorem rel_ev (H : Thin Z) (w : W _⦋0⦌) (t : J _⦋1⦌) :
    H.R (D.ev (vtx t 0) w) (D.ev (vtx t 1) w) := by
  have along := H.rel_app (D.Φ (yonedaEquiv.symm w)) (pair t (degEdge pt))
  rw [vtx_pair, vtx_pair, vtx_degEdge, vtx_degEdge] at along
  exact along

/-- Thinness of `Z` gives thinness of `Z^J`, with the relation taken at each vertex of `J`. -/
def thin (H : Thin Z) : Thin W where
  R a b := ∀ i, H.R (D.ev i a) (D.ev i b)
  sep S p q agree := by
    refine D.Φ.injective ?_
    refine H.sep _ _ fun c => ?_
    rw [show c = pair c.1 c.2 from rfl, D.Φ_app, D.Φ_app, agree]
  rel t i := by
    have along := H.rel_app (D.Φ (𝟙 W)) (pair (degEdge i) t)
    rw [vtx_pair, vtx_pair, vtx_degEdge, vtx_degEdge, D.Φ_app, D.Φ_app] at along
    exact along
  trans r r' i := H.trans (r i) (r' i)
  lift {S} m hm := D.Φ.symm (H.lift (fun c : (J ⊗ S) _⦋0⦌ => D.ev c.1 (m c.2)) fun t =>
    H.trans (hm t.2 (vtx t.1 0)) (D.rel_ev H (m (vtx t.2 1)) t.1))
  lift_app m hm v := by
    refine D.ext₀ H.sep fun i => ?_
    rw [← D.Φ_app, Equiv.apply_symm_apply, H.lift_app]

/-- The vertex of `Z^J` that corresponds to a map `J ⟶ Z`. -/
def vert (p : J ⟶ Z) : W _⦋0⦌ :=
  yonedaEquiv (D.Φ.symm (fst J Δ[0] ≫ p))

theorem ev_vert (p : J ⟶ Z) (i : J _⦋0⦌) :
    D.ev i (D.vert p) = p.app _ i := by
  rw [ev, vert, Equiv.symm_apply_apply, Equiv.apply_symm_apply]
  rfl

end ExpData

/-- Currying presents the internal hom `ihom J Z` as an exponential. -/
def expIhom (J Z : SSet.{u}) : ExpData ((ihom J).obj Z) J Z where
  Φ := Equiv.mk uncurry curry curry_uncurry uncurry_curry
  nat p q := uncurry_natural_left p q

/-- The simplicial hom `sHom J Z` is an exponential too. -/
def expSHom (J Z : SSet.{u}) : ExpData (sHom J Z) J Z where
  Φ {S} := (Functor.functorHomEquiv J Z S).trans (Functor.homObjEquiv J Z S)
  nat _ _ := rfl

theorem expIhom_ev {J Z : SSet.{u}} (i : J _⦋0⦌) (w : ((ihom J).obj Z) _⦋0⦌) :
    (expIhom J Z).ev i w = ((ihom.ev J).app Z).app _ (pair i w) := by
  unfold ExpData.ev
  change (uncurry (yonedaEquiv.symm w)).app _ (pair i pt) = _
  rw [uncurry_eq, comp_app_apply,
    whiskerLeft_app_pair, yonedaEquiv_symm_app_zero]

theorem lift_const_ev_app {J Z : SSet.{u}} (i : J _⦋0⦌) (w : ((ihom J).obj Z) _⦋0⦌) :
    (lift (const i) (𝟙 _) ≫ (ihom.ev J).app Z).app _ w = (expIhom J Z).ev i w := by
  rw [expIhom_ev]
  change ((ihom.ev J).app Z).app _ (pair ((const i).app _ w) w) = _
  rw [const_app_zero]

/-- The edge joining two related vertices `a` and `b` of a thin simplicial set. -/
def edgeMap {Z : SSet.{u}} (H : Thin Z) {a b : Z _⦋0⦌} (hab : H.R a b) : Δ[1] ⟶ Z :=
  H.lift (fun w => if stdSimplex.obj₀Equiv w = 0 then a else b) fun t => by
    have increasing : stdSimplex.obj₀Equiv (vtx t 0) ≤ stdSimplex.obj₀Equiv (vtx t 1) :=
      stdSimplex.monotone_apply t (Fin.zero_le 1)
    generalize stdSimplex.obj₀Equiv (vtx t 0) = i at *
    generalize stdSimplex.obj₀Equiv (vtx t 1) = j at *
    fin_cases i <;> fin_cases j <;> simp_all [H.refl]

theorem edgeMap_zero {Z : SSet.{u}} (H : Thin Z) {a b : Z _⦋0⦌} (hab : H.R a b) :
    (edgeMap H hab).app _ (stdSimplex.obj₀Equiv.symm 0) = a := by
  unfold edgeMap
  rw [H.lift_app]
  simp only [Equiv.apply_symm_apply, if_pos]

theorem edgeMap_one {Z : SSet.{u}} (H : Thin Z) {a b : Z _⦋0⦌} (hab : H.R a b) :
    (edgeMap H hab).app _ (stdSimplex.obj₀Equiv.symm 1) = b := by
  unfold edgeMap
  rw [H.lift_app]
  simp only [Equiv.apply_symm_apply]
  rfl

/-- In a thin simplicial set, a vertex related to every vertex is initial. -/
theorem isHomInitial_of_thin {Z : SSet.{u}} (H : Thin Z) (a : Z _⦋0⦌)
    (below : ∀ b, H.R a b) : IsHomInitial Z a := fun b => by
  let D := expIhom Δ[1] Z
  let ends : (ihom Δ[1]).obj Z ⟶ Z ⊗ Z :=
    lift (lift (const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 _) ≫ (ihom.ev Δ[1]).app Z)
      (lift (const (stdSimplex.obj₀Equiv.symm 1)) (𝟙 _) ≫ (ihom.ev Δ[1]).app Z)
  let pts : Δ[0] ⟶ Z ⊗ Z := lift (const a) (const b)
  change trivialFibrations (toUnit (pullback ends pts))
  have ends_app (e : ((ihom Δ[1]).obj Z) _⦋0⦌) : ends.app _ e =
      pair (D.ev (stdSimplex.obj₀Equiv.symm 0) e) (D.ev (stdSimplex.obj₀Equiv.symm 1) e) :=
    Prod.ext (lift_const_ev_app _ e) (lift_const_ev_app _ e)
  have pts_app (o : (Δ[0] : SSet.{u}) _⦋0⦌) : pts.app _ o = pair a b := by
    have at_pt (v : Z _⦋0⦌) : (const v : Δ[0] ⟶ Z).app _ o = v := by
      rw [const_app_zero]
    exact Prod.ext (at_pt a) (at_pt b)
  -- The vertices of the mapping space are the edges from `a` to `b`.
  have corners (s : (pullback ends pts) _⦋0⦌) :
      D.ev (stdSimplex.obj₀Equiv.symm 0) ((pullback.fst ends pts).app _ s) = a ∧
        D.ev (stdSimplex.obj₀Equiv.symm 1) ((pullback.fst ends pts).app _ s) = b := by
    have over := (ends_app ((pullback.fst ends pts).app _ s)).symm.trans
      ((pullback_cond_app ends pts s).trans (pts_app _))
    exact ⟨congrArg Prod.fst over, congrArg Prod.snd over⟩
  -- Any two of them agree, since an edge is determined by its endpoints.
  have unique (s t : (pullback ends pts) _⦋0⦌) : s = t := by
    refine pullback_ext' (D.ext₀ H.sep fun i => ?_) ((eq_pt _).trans (eq_pt _).symm)
    rcases stdSimplex.obj₀Equiv.symm.surjective i with ⟨n, rfl⟩
    have two : n = 0 ∨ n = 1 := by fin_cases n <;> simp
    rcases two with rfl | rfl
    · exact (corners s).1.trans (corners t).1.symm
    · exact (corners s).2.trans (corners t).2.symm
  -- The relation between `a` and `b` provides one.
  let edge := D.vert (edgeMap H (below b))
  have edge_zero : D.ev (stdSimplex.obj₀Equiv.symm 0) edge = a :=
    (D.ev_vert _ _).trans (edgeMap_zero H (below b))
  have edge_one : D.ev (stdSimplex.obj₀Equiv.symm 1) edge = b :=
    (D.ev_vert _ _).trans (edgeMap_one H (below b))
  let centre : (pullback ends pts) _⦋0⦌ := pullbackVertex edge pt (by
    rw [ends_app, pts_app, edge_zero, edge_one])
  have thinHom : Thin (pullback ends pts) :=
    thinPullback _ _ (D.thin H) thinPoint (sep_tensor H.sep H.sep)
  have contractible : IsIso (toUnit (pullback ends pts)) := by
    refine ⟨⟨thinHom.lift (fun _ => centre) (fun _ => thinHom.refl centre), ?_, ?_⟩⟩
    · exact thinHom.sep _ _ fun _ => unique _ _
    · exact CartesianMonoidalCategory.isTerminalTensorUnit.hom_ext _ _
  refine MorphismProperty.rlp_of_isIso _ _

theorem ExpData.ev_symm_app {W J Z S : SSet.{u}} (D : ExpData W J Z) (p : J ⊗ S ⟶ Z)
    (i : J _⦋0⦌) (v : S _⦋0⦌) :
    D.ev i ((D.Φ.symm p).app _ v) = p.app _ (pair i v) := by
  rw [← D.Φ_app, Equiv.apply_symm_apply]

theorem expIhom_ev_map {J Z Z' : SSet.{u}} (p : Z ⟶ Z') (i : J _⦋0⦌)
    (w : ((ihom J).obj Z) _⦋0⦌) :
    (expIhom J Z').ev i (((ihom J).map p).app _ w) = p.app _ ((expIhom J Z).ev i w) := by
  have natural := NatTrans.congr_app (ihom.ev_naturality J p) (op ⦋0⦌)
  rw [expIhom_ev i w, expIhom_ev]
  exact ConcreteCategory.congr_hom natural (@pair J ((ihom J).obj Z) 0 i w)

theorem evS_evVertex (Z : SSet.{u}) (n : Fin 2) (w : (sHom Δ[1] Z) _⦋0⦌) :
    (expSHom Δ[0] Z).ev pt ((Z.evVertex n).app _ w) =
      (expSHom Δ[1] Z).ev (stdSimplex.obj₀Equiv.symm n) w := by
  change (expSHom Δ[1] Z).ev
    ((const (stdSimplex.obj₀Equiv.symm n) : Δ[0] ⟶ Δ[1]).app _ pt) w = _
  rw [const_app_zero]

theorem evS_toE (Z : SSet.{u}) (v : Z _⦋0⦌) :
    (expSHom Δ[0] Z).ev pt (Z.toEHomStdSimplexZero.app _ v) = v := by
  have shape : ∃ r : op ⦋0⦌ ⟶ op ⦋0⦌,
      (expSHom Δ[0] Z).ev pt (Z.toEHomStdSimplexZero.app _ v) = Z.map r v := ⟨_, rfl⟩
  obtain ⟨r, value⟩ := shape
  have r_id : r = 𝟙 _ := Quiver.Hom.unop_inj (Subsingleton.elim _ _)
  rw [value, r_id, Functor.map_id_apply]

section Cocone

variable {J Z : SSet.{u}} (d : J ⟶ Z)

theorem cocone_leg (c : (coconeSpace d) _⦋0⦌) (i : J _⦋0⦌) :
    (expSHom Δ[1] Z).ev (stdSimplex.obj₀Equiv.symm 0)
        ((expIhom J _).ev i (coconeLegs c)) = d.app _ i ∧
      (expSHom Δ[1] Z).ev (stdSimplex.obj₀Equiv.symm 1)
        ((expIhom J _).ev i (coconeLegs c)) = coconeApex c := by
  have over := pullback_cond_app _ _ c
  have diagram_eq : diagramVertex (d ≫ Z.toEHomStdSimplexZero) =
    (expIhom J (sHom Δ[0] Z)).vert (d ≫ Z.toEHomStdSimplexZero) := rfl
  constructor
  · have sources : ((ihom J).map (Z.evVertex 0)).app _ (coconeLegs c) =
        (const (diagramVertex (d ≫ Z.toEHomStdSimplexZero))).app _ (coconeApex c) :=
      congrArg Prod.fst over
    have at_i := congrArg (fun w => (expSHom Δ[0] Z).ev pt ((expIhom J _).ev i w)) sources
    dsimp only at at_i
    rw [expIhom_ev_map, evS_evVertex, const_app_zero, diagram_eq, ExpData.ev_vert,
      comp_app_apply, evS_toE] at at_i
    exact at_i
  · have targets : ((ihom J).map (Z.evVertex 1)).app _ (coconeLegs c) =
        ((expIhom J (sHom Δ[0] Z)).Φ.symm (snd J Z ≫ Z.toEHomStdSimplexZero)).app _
          (coconeApex c) :=
      congrArg Prod.snd over
    have at_i := congrArg (fun w => (expSHom Δ[0] Z).ev pt ((expIhom J _).ev i w)) targets
    dsimp only at at_i
    rw [expIhom_ev_map, evS_evVertex, ExpData.ev_symm_app, comp_app_apply] at at_i
    exact at_i.trans (evS_toE Z _)

/-- Thinness of a simplicial set passes to the cocone space of any diagram in it. -/
def thinCocone (H : Thin Z) : Thin (coconeSpace d) :=
  thinPullback _ _ ((expIhom J _).thin ((expSHom Δ[1] Z).thin H)) H
    (sep_tensor ((expIhom J _).thin ((expSHom Δ[0] Z).thin H)).sep
      ((expIhom J _).thin ((expSHom Δ[0] Z).thin H)).sep)

/-- Over a thin simplicial set, a relation between apices gives one between cocones. -/
theorem thinCocone_rel (H : Thin Z) (c c' : (coconeSpace d) _⦋0⦌)
    (apices : H.R (coconeApex c) (coconeApex c')) : (thinCocone d H).R c c' := by
  refine ⟨fun i k => ?_, apices⟩
  rcases stdSimplex.obj₀Equiv.symm.surjective k with ⟨n, rfl⟩
  change H.R ((expSHom Δ[1] Z).ev _ ((expIhom J _).ev i (coconeLegs c)))
    ((expSHom Δ[1] Z).ev _ ((expIhom J _).ev i (coconeLegs c')))
  have leg := cocone_leg d c i
  have leg' := cocone_leg d c' i
  have two : n = 0 ∨ n = 1 := by fin_cases n <;> simp
  rcases two with rfl | rfl
  · rw [leg.1, leg'.1]
    exact H.refl _
  · rw [leg.2, leg'.2]
    exact apices

/-- Over a thin simplicial set, a cocone whose apex is related to all apices of cocones is a
colimit. -/
theorem isColimitCocone_of_thin (H : Thin Z) (c : (coconeSpace d) _⦋0⦌)
    (least : ∀ c' : (coconeSpace d) _⦋0⦌, H.R (coconeApex c) (coconeApex c')) :
    IsColimitCocone c := by
  refine isHomInitial_of_thin (thinCocone d H) c ?_
  intro c'
  exact thinCocone_rel d H c c' (least c')

/-- For a vertex `a` above the whole diagram, the family of edges from its values to `a`. -/
def coconeLegsHom (H : Thin Z) (a : Z _⦋0⦌)
    (above : ∀ i : J _⦋0⦌, H.R (d.app _ i) a) : J ⟶ sHom Δ[1] Z :=
  ((expSHom Δ[1] Z).thin H).lift (fun i => (expSHom Δ[1] Z).vert (edgeMap H (above i)))
    fun t k => by
      rcases stdSimplex.obj₀Equiv.symm.surjective k with ⟨n, rfl⟩
      have two : n = 0 ∨ n = 1 := by fin_cases n <;> simp
      rcases two with rfl | rfl
      · rw [ExpData.ev_vert, ExpData.ev_vert, edgeMap_zero, edgeMap_zero]
        exact H.rel_app d t
      · rw [ExpData.ev_vert, ExpData.ev_vert, edgeMap_one, edgeMap_one]
        exact H.refl a

theorem coconeLegsHom_ev (H : Thin Z) (a : Z _⦋0⦌)
    (above : ∀ i : J _⦋0⦌, H.R (d.app _ i) a) (i : J _⦋0⦌) (n : Fin 2) :
    (expSHom Δ[1] Z).ev (stdSimplex.obj₀Equiv.symm n)
      ((expIhom J _).ev i ((expIhom J _).vert (coconeLegsHom d H a above))) =
        if n = 0 then d.app _ i else a := by
  have value : (expIhom J (sHom Δ[1] Z)).ev i
      ((expIhom J (sHom Δ[1] Z)).vert (coconeLegsHom d H a above)) =
        (expSHom Δ[1] Z).vert (edgeMap H (above i)) := by
    rw [ExpData.ev_vert]
    unfold coconeLegsHom
    exact ((expSHom Δ[1] Z).thin H).lift_app _ _ i
  have two : n = 0 ∨ n = 1 := by fin_cases n <;> simp
  rcases two with rfl | rfl
  · rw [value, ExpData.ev_vert, edgeMap_zero]
    rfl
  · rw [value, ExpData.ev_vert, edgeMap_one]
    rfl

theorem mkCocone_cond (H : Thin Z) (a : Z _⦋0⦌)
    (above : ∀ i : J _⦋0⦌, H.R (d.app _ i) a) :
    (lift ((ihom J).map (Z.evVertex 0)) ((ihom J).map (Z.evVertex 1))).app _
      ((expIhom J _).vert (coconeLegsHom d H a above)) =
    (lift (const (diagramVertex (d ≫ Z.toEHomStdSimplexZero)))
      (curry (snd J Z ≫ Z.toEHomStdSimplexZero))).app _ a := by
  -- To compare vertices of `(Z^Δ[0])^J`, evaluate them at the vertices of `J`.
  have detect (w w' : ((ihom J).obj (sHom Δ[0] Z)) _⦋0⦌)
      (same : ∀ i : J _⦋0⦌, (expSHom Δ[0] Z).ev pt ((expIhom J (sHom Δ[0] Z)).ev i w) =
        (expSHom Δ[0] Z).ev pt ((expIhom J (sHom Δ[0] Z)).ev i w')) : w = w' := by
    refine (expIhom J _).ext₀ ((expSHom Δ[0] Z).thin H).sep fun i => ?_
    refine (expSHom Δ[0] Z).ext₀ H.sep fun o => ?_
    rw [eq_pt o]
    exact same i
  have diagram_eq : diagramVertex (d ≫ Z.toEHomStdSimplexZero) =
    (expIhom J (sHom Δ[0] Z)).vert (d ≫ Z.toEHomStdSimplexZero) := rfl
  refine Prod.ext ?_ ?_
  · change ((ihom J).map (Z.evVertex 0)).app _
        ((expIhom J _).vert (coconeLegsHom d H a above)) =
      (const (diagramVertex (d ≫ Z.toEHomStdSimplexZero))).app _ a
    refine detect _ _ fun i => ?_
    rw [expIhom_ev_map, evS_evVertex, coconeLegsHom_ev, const_app_zero, diagram_eq,
      ExpData.ev_vert, comp_app_apply,
      evS_toE]
    rfl
  · change ((ihom J).map (Z.evVertex 1)).app _
        ((expIhom J _).vert (coconeLegsHom d H a above)) =
      ((expIhom J (sHom Δ[0] Z)).Φ.symm (snd J Z ≫ Z.toEHomStdSimplexZero)).app _ a
    refine detect _ _ fun i => ?_
    rw [expIhom_ev_map, evS_evVertex, coconeLegsHom_ev,
      ExpData.ev_symm_app, comp_app_apply, evS_toE]
    rfl

/-- The cocone with apex `a`, for a vertex `a` above all values of the diagram. -/
def mkCocone (H : Thin Z) (a : Z _⦋0⦌)
    (above : ∀ i : J _⦋0⦌, H.R (d.app _ i) a) : (coconeSpace d) _⦋0⦌ :=
  pullbackVertex ((expIhom J _).vert (coconeLegsHom d H a above)) a
    (mkCocone_cond d H a above)

theorem coconeApex_mkCocone (H : Thin Z) (a : Z _⦋0⦌)
    (above : ∀ i : J _⦋0⦌, H.R (d.app _ i) a) :
    coconeApex (mkCocone d H a above) = a :=
  pullbackVertex_snd _ a _

end Cocone

theorem vtx_yonedaEquiv {S : SSet.{u}} {d : ℕ} (p : Δ[d] ⟶ S) (j : Fin (d + 1)) :
    vtx (yonedaEquiv p) j = p.app _ (stdSimplex.obj₀Equiv.symm j) := by
  rw [← yonedaEquiv_symm_app_vtx, Equiv.symm_apply_apply]

/-- `δ 1` takes an edge to its initial vertex. -/
theorem δ_one_eq_vtx {S : SSet.{u}} (t : S _⦋1⦌) : S.δ 1 t = vtx t 0 := by
  have face := congrArg (fun r : ⦋0⦌ ⟶ ⦋1⦌ => S.map r.op t) SimplexCategory.δ_one_eq_const
  exact face

/-- `δ 0` takes an edge to its final vertex. -/
theorem δ_zero_eq_vtx {S : SSet.{u}} (t : S _⦋1⦌) : S.δ 0 t = vtx t 1 := by
  have face := congrArg (fun r : ⦋0⦌ ⟶ ⦋1⦌ => S.map r.op t) SimplexCategory.δ_zero_eq_const
  exact face

/-- In a thin simplicial set, every value of a diagram is related to the apex of any
cocone under it. -/
theorem rel_coconeApex {J Z : SSet.{u}} {d : J ⟶ Z} (H : Thin Z)
    (c : (coconeSpace d) _⦋0⦌) (i : J _⦋0⦌) : H.R (d.app _ i) (coconeApex c) := by
  obtain ⟨source, apex⟩ := cocone_leg d c i
  have along := (expSHom Δ[1] Z).rel_ev H ((expIhom J _).ev i (coconeLegs c))
    (yonedaEquiv (𝟙 Δ[1]))
  rw [vtx_yonedaEquiv, vtx_yonedaEquiv] at along
  rw [← source, ← apex]
  exact along

/-- A full subcomplex of a thin simplicial set is thin. -/
def thinFull {Z : SSet.{u}} (H : Thin Z) (P : Z _⦋0⦌ → Prop) :
    Thin (fullSubcomplex Z P : SSet.{u}) where
  R a b := H.R a.1 b.1
  sep S p q agree := by
    refine (cancel_mono (fullSubcomplex Z P).ι).1 ?_
    exact H.sep _ _ fun v => congrArg Subtype.val (agree v)
  rel t := H.rel_app (fullSubcomplex Z P).ι t
  trans r r' := H.trans r r'
  lift m hm := Subcomplex.lift (H.lift (fun v => (m v).1) hm) (by
    rintro c _ ⟨s, rfl⟩ r
    rw [← NatTrans.naturality_apply, H.lift_app]
    simpa only [id_apply, op_id, CategoryTheory.Functor.map_id]
      using (m _).2 (𝟙 _))
  lift_app m hm v := Subtype.ext (H.lift_app _ _ v)

theorem Thin.rel_map {S Z : SSet.{u}} (HS : Thin S) (HZ : Thin Z) (p : S ⟶ Z)
    {a b : S _⦋0⦌} (hab : HS.R a b) : HZ.R (p.app _ a) (p.app _ b) := by
  have along := HZ.rel_app p (yonedaEquiv (edgeMap HS hab))
  rwa [vtx_yonedaEquiv, vtx_yonedaEquiv, edgeMap_zero, edgeMap_one] at along

/-- In a thin simplicial set, a vertex to which every vertex is related is final. -/
theorem isHomTerminal_of_thin {Z : SSet.{u}} (H : Thin Z) (b : Z _⦋0⦌)
    (above : ∀ a, H.R a b) : IsHomTerminal Z b := fun a => by
  let D := expIhom Δ[1] Z
  let ends : (ihom Δ[1]).obj Z ⟶ Z ⊗ Z :=
    lift (lift (const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 _) ≫ (ihom.ev Δ[1]).app Z)
      (lift (const (stdSimplex.obj₀Equiv.symm 1)) (𝟙 _) ≫ (ihom.ev Δ[1]).app Z)
  let pts : Δ[0] ⟶ Z ⊗ Z := lift (const a) (const b)
  change trivialFibrations (toUnit (pullback ends pts))
  have ends_app (e : ((ihom Δ[1]).obj Z) _⦋0⦌) : ends.app _ e =
      pair (D.ev (stdSimplex.obj₀Equiv.symm 0) e) (D.ev (stdSimplex.obj₀Equiv.symm 1) e) :=
    Prod.ext (lift_const_ev_app _ e) (lift_const_ev_app _ e)
  have pts_app (o : (Δ[0] : SSet.{u}) _⦋0⦌) : pts.app _ o = pair a b := by
    have at_pt (v : Z _⦋0⦌) : (const v : Δ[0] ⟶ Z).app _ o = v := by
      rw [const_app_zero]
    exact Prod.ext (at_pt a) (at_pt b)
  -- Again the vertices of the mapping space are the edges from `a` to `b`.
  have corners (s : (pullback ends pts) _⦋0⦌) :
      D.ev (stdSimplex.obj₀Equiv.symm 0) ((pullback.fst ends pts).app _ s) = a ∧
        D.ev (stdSimplex.obj₀Equiv.symm 1) ((pullback.fst ends pts).app _ s) = b := by
    have over := (ends_app ((pullback.fst ends pts).app _ s)).symm.trans
      ((pullback_cond_app ends pts s).trans (pts_app _))
    exact ⟨congrArg Prod.fst over, congrArg Prod.snd over⟩
  -- Their endpoints determine them.
  have unique (s t : (pullback ends pts) _⦋0⦌) : s = t := by
    refine pullback_ext' (D.ext₀ H.sep fun i => ?_) ((eq_pt _).trans (eq_pt _).symm)
    rcases stdSimplex.obj₀Equiv.symm.surjective i with ⟨n, rfl⟩
    have two : n = 0 ∨ n = 1 := by fin_cases n <;> simp
    rcases two with rfl | rfl
    · exact (corners s).1.trans (corners t).1.symm
    · exact (corners s).2.trans (corners t).2.symm
  -- One exists because `a` is related to `b`.
  let edge := D.vert (edgeMap H (above a))
  have edge_zero : D.ev (stdSimplex.obj₀Equiv.symm 0) edge = a :=
    (D.ev_vert _ _).trans (edgeMap_zero H (above a))
  have edge_one : D.ev (stdSimplex.obj₀Equiv.symm 1) edge = b :=
    (D.ev_vert _ _).trans (edgeMap_one H (above a))
  let centre : (pullback ends pts) _⦋0⦌ := pullbackVertex edge pt (by
    rw [ends_app, pts_app, edge_zero, edge_one])
  have thinHom : Thin (pullback ends pts) :=
    thinPullback _ _ (D.thin H) thinPoint (sep_tensor H.sep H.sep)
  have contractible : IsIso (toUnit (pullback ends pts)) := by
    refine ⟨⟨thinHom.lift (fun _ => centre) (fun _ => thinHom.refl centre), ?_, ?_⟩⟩
    · exact thinHom.sep _ _ fun _ => unique _ _
    · exact CartesianMonoidalCategory.isTerminalTensorUnit.hom_ext _ _
  refine MorphismProperty.rlp_of_isIso _ _

section Cone

variable {K X : SSet.{u}}
variable (p : K ⟶ X)

variable {J Z : SSet.{u}} (d : J ⟶ Z)

theorem cone_leg (c : (coneSpace d) _⦋0⦌) (i : J _⦋0⦌) :
    (expSHom Δ[1] Z).ev (stdSimplex.obj₀Equiv.symm 0)
        ((expIhom J _).ev i (coneLegs c)) = coneApex c ∧
      (expSHom Δ[1] Z).ev (stdSimplex.obj₀Equiv.symm 1)
        ((expIhom J _).ev i (coneLegs c)) = d.app _ i := by
  have square := pullback_cond_app _ _ c
  have sources : ((ihom J).map (Z.evVertex 0)).app _ (coneLegs c) =
      ((expIhom J (sHom Δ[0] Z)).Φ.symm (snd J Z ≫ Z.toEHomStdSimplexZero)).app _
        (coneApex c) := congrArg Prod.fst square
  have targets : ((ihom J).map (Z.evVertex 1)).app _ (coneLegs c) =
      (const (diagramVertex (d ≫ Z.toEHomStdSimplexZero))).app _ (coneApex c) :=
    congrArg Prod.snd square
  have diagram_eq : diagramVertex (d ≫ Z.toEHomStdSimplexZero) =
    (expIhom J (sHom Δ[0] Z)).vert (d ≫ Z.toEHomStdSimplexZero) := rfl
  constructor
  · have value := congrArg
      (fun w => (expSHom Δ[0] Z).ev pt ((expIhom J _).ev i w)) sources
    dsimp only at value
    rw [expIhom_ev_map, evS_evVertex, ExpData.ev_symm_app, comp_app_apply] at value
    exact value.trans (evS_toE Z _)
  · have value := congrArg
      (fun w => (expSHom Δ[0] Z).ev pt ((expIhom J _).ev i w)) targets
    dsimp only at value
    rw [expIhom_ev_map, evS_evVertex, const_app_zero, diagram_eq,
      ExpData.ev_vert, comp_app_apply, evS_toE] at value
    exact value

/-- The cones over a diagram in a thin simplicial set form a thin simplicial set. -/
def thinCone (H : Thin Z) : Thin (coneSpace d) :=
  thinPullback _ _ ((expIhom J _).thin ((expSHom Δ[1] Z).thin H)) H
    (sep_tensor ((expIhom J _).thin ((expSHom Δ[0] Z).thin H)).sep
      ((expIhom J _).thin ((expSHom Δ[0] Z).thin H)).sep)

/-- Over a thin simplicial set, cones are related as soon as their apexes are. -/
theorem thinCone_rel (H : Thin Z) (c c' : (coneSpace d) _⦋0⦌)
    (apices : H.R (coneApex c) (coneApex c')) : (thinCone d H).R c c' := by
  refine ⟨fun i k => ?_, apices⟩
  rcases stdSimplex.obj₀Equiv.symm.surjective k with ⟨n, rfl⟩
  change H.R ((expSHom Δ[1] Z).ev _ ((expIhom J _).ev i (coneLegs c)))
    ((expSHom Δ[1] Z).ev _ ((expIhom J _).ev i (coneLegs c')))
  have two : n = 0 ∨ n = 1 := by fin_cases n <;> simp
  rcases two with rfl | rfl
  · rw [(cone_leg d c i).1, (cone_leg d c' i).1]
    exact apices
  · rw [(cone_leg d c i).2, (cone_leg d c' i).2]
    exact H.refl _

/-- Over a thin simplicial set, a cone to whose apex all apexes of cones are related is a
limit. -/
theorem isLimitCone_of_thin (H : Thin Z) (c : (coneSpace d) _⦋0⦌)
    (greatest : ∀ c' : (coneSpace d) _⦋0⦌, H.R (coneApex c') (coneApex c)) :
    IsLimitCone c := by
  refine isHomTerminal_of_thin (thinCone d H) c ?_
  intro c'
  exact thinCone_rel d H c' c (greatest c')

/-- For a vertex `a` below the whole diagram, the family of edges from `a` to its values. -/
def coneLegsHom (H : Thin Z) (a : Z _⦋0⦌)
    (below : ∀ i : J _⦋0⦌, H.R a (d.app _ i)) : J ⟶ sHom Δ[1] Z :=
  ((expSHom Δ[1] Z).thin H).lift (fun i => (expSHom Δ[1] Z).vert (edgeMap H (below i)))
    fun t k => by
      rcases stdSimplex.obj₀Equiv.symm.surjective k with ⟨n, rfl⟩
      have two : n = 0 ∨ n = 1 := by fin_cases n <;> simp
      rcases two with rfl | rfl
      · rw [ExpData.ev_vert, ExpData.ev_vert, edgeMap_zero, edgeMap_zero]
        exact H.refl a
      · rw [ExpData.ev_vert, ExpData.ev_vert, edgeMap_one, edgeMap_one]
        exact H.rel_app d t

theorem coneLegsHom_ev (H : Thin Z) (a : Z _⦋0⦌)
    (below : ∀ i : J _⦋0⦌, H.R a (d.app _ i)) (i : J _⦋0⦌) (n : Fin 2) :
    (expSHom Δ[1] Z).ev (stdSimplex.obj₀Equiv.symm n)
      ((expIhom J _).ev i ((expIhom J _).vert (coneLegsHom d H a below))) =
        if n = 0 then a else d.app _ i := by
  have value : (expIhom J (sHom Δ[1] Z)).ev i
      ((expIhom J (sHom Δ[1] Z)).vert (coneLegsHom d H a below)) =
        (expSHom Δ[1] Z).vert (edgeMap H (below i)) := by
    rw [ExpData.ev_vert]
    unfold coneLegsHom
    exact ((expSHom Δ[1] Z).thin H).lift_app _ _ i
  have two : n = 0 ∨ n = 1 := by fin_cases n <;> simp
  rcases two with rfl | rfl
  · rw [value, ExpData.ev_vert, edgeMap_zero]
    rfl
  · rw [value, ExpData.ev_vert, edgeMap_one]
    rfl

theorem mkCone_cond (H : Thin Z) (a : Z _⦋0⦌)
    (below : ∀ i : J _⦋0⦌, H.R a (d.app _ i)) :
    (lift ((ihom J).map (Z.evVertex 0)) ((ihom J).map (Z.evVertex 1))).app _
      ((expIhom J _).vert (coneLegsHom d H a below)) =
    (lift (curry (snd J Z ≫ Z.toEHomStdSimplexZero))
      (const (diagramVertex (d ≫ Z.toEHomStdSimplexZero)))).app _ a := by
  -- As for cocones, vertices of `(Z^Δ[0])^J` are compared at each vertex of `J`.
  have detect (w w' : ((ihom J).obj (sHom Δ[0] Z)) _⦋0⦌)
      (same : ∀ i : J _⦋0⦌, (expSHom Δ[0] Z).ev pt ((expIhom J (sHom Δ[0] Z)).ev i w) =
        (expSHom Δ[0] Z).ev pt ((expIhom J (sHom Δ[0] Z)).ev i w')) : w = w' := by
    refine (expIhom J _).ext₀ ((expSHom Δ[0] Z).thin H).sep fun i => ?_
    refine (expSHom Δ[0] Z).ext₀ H.sep fun o => ?_
    rw [eq_pt o]
    exact same i
  have diagram_eq : diagramVertex (d ≫ Z.toEHomStdSimplexZero) =
    (expIhom J (sHom Δ[0] Z)).vert (d ≫ Z.toEHomStdSimplexZero) := rfl
  refine Prod.ext ?_ ?_
  · change ((ihom J).map (Z.evVertex 0)).app _
        ((expIhom J _).vert (coneLegsHom d H a below)) =
      ((expIhom J (sHom Δ[0] Z)).Φ.symm (snd J Z ≫ Z.toEHomStdSimplexZero)).app _ a
    refine detect _ _ fun i => ?_
    rw [expIhom_ev_map, evS_evVertex, coneLegsHom_ev,
      ExpData.ev_symm_app, comp_app_apply, evS_toE]
    rfl
  · change ((ihom J).map (Z.evVertex 1)).app _
        ((expIhom J _).vert (coneLegsHom d H a below)) =
      (const (diagramVertex (d ≫ Z.toEHomStdSimplexZero))).app _ a
    refine detect _ _ fun i => ?_
    rw [expIhom_ev_map, evS_evVertex, coneLegsHom_ev, const_app_zero, diagram_eq,
      ExpData.ev_vert, comp_app_apply,
      evS_toE]
    rfl

/-- The cone with apex `a`, for a vertex `a` below all values of the diagram. -/
def mkCone (H : Thin Z) (a : Z _⦋0⦌)
    (below : ∀ i : J _⦋0⦌, H.R a (d.app _ i)) : (coneSpace d) _⦋0⦌ :=
  pullbackVertex ((expIhom J _).vert (coneLegsHom d H a below)) a
    (mkCone_cond d H a below)

theorem coneApex_mkCone (H : Thin Z) (a : Z _⦋0⦌)
    (below : ∀ i : J _⦋0⦌, H.R a (d.app _ i)) :
    coneApex (mkCone d H a below) = a :=
  pullbackVertex_snd _ a _

end Cone

/-- In a thin simplicial set, the apex of any cone over a diagram is related to every
value of the diagram. -/
theorem rel_coneApex {J Z : SSet.{u}} {d : J ⟶ Z} (H : Thin Z)
    (c : (coneSpace d) _⦋0⦌) (i : J _⦋0⦌) : H.R (coneApex c) (d.app _ i) := by
  obtain ⟨apex, target⟩ := cone_leg d c i
  have along := (expSHom Δ[1] Z).rel_ev H ((expIhom J _).ev i (coneLegs c))
    (yonedaEquiv (𝟙 Δ[1]))
  rw [vtx_yonedaEquiv, vtx_yonedaEquiv] at along
  rw [← apex, ← target]
  exact along

/-- The vertex of the nerve of a preorder given by an element `x`. -/
def nv {α : Type u} [Preorder α] (x : α) : (nerve α) _⦋0⦌ :=
  nerveEquiv.symm x

@[simp]
theorem nerveEquiv_nv {α : Type u} [Preorder α] (x : α) :
    nerveEquiv (nv x) = x :=
  Equiv.apply_symm_apply _ x

theorem lift_app_zero {S S' S'' : SSet.{u}} (p : S ⟶ S') (q : S ⟶ S'')
    (v : S _⦋0⦌) : (lift p q).app _ v = pair (p.app _ v) (q.app _ v) :=
  rfl

/-- The legs map is given on vertices by evaluating the legs. -/
theorem legsMap_app {J Z : SSet.{u}} (w : ((ihom J).obj (sHom Δ[1] Z)) _⦋0⦌)
    (n : (Δ[1] : SSet.{u}) _⦋0⦌) (i : J _⦋0⦌) :
    (SSet.legsMap w).app _ (pair n i) =
      (expSHom Δ[1] Z).ev n ((expIhom J _).ev i w) := by
  have base : (lift (𝟙 J) (stdSimplex.isTerminalObj₀.from J)).app _ i = pair i pt :=
    Prod.ext rfl (eq_pt _)
  rw [SSet.legsMap, comp_app_apply, whiskerLeft_app_pair, comp_app_apply, base]
  exact (expIhom_ev n _).symm

theorem prodNerveMap_app {α β : Type u} [Preorder α] [Preorder β]
    (g : Fin 2 × β →o α) (n : Fin 2) (v : (nerve β) _⦋0⦌) :
    (prodNerveMap g).app _ (pair (stdSimplex.obj₀Equiv.symm n) v) =
      nv (g (n, nerveEquiv v)) := by
  refine nerveEquiv.injective ?_
  rw [nerveEquiv_nv]
  rfl

theorem nerveIncl_comp_app {α : Type u} [Preorder α] {Z : SSet.{u}}
    (f : nerve α ⟶ Z) (B : Set α) (v : (nerve B) _⦋0⦌) :
    (nerveIncl B ≫ f).app _ v = f.app (op ⦋0⦌) (nv (nerveEquiv v).1) := by
  have same : (nerveIncl B).app (op ⦋0⦌) v = nv (nerveEquiv v).1 := by
    refine nerve_ext fun j => ?_
    fin_cases j
    rfl
  rw [comp_app_apply]
  exact congrArg (fun w => f.app (op ⦋0⦌) w) same

/-- In a thin simplicial set, `f x` is a colimit of `f` over `B` if it is related to every
vertex to which all values of `f` on `B` are related. -/
theorem isColimitOver_of_thin {α : Type u} [PartialOrder α] {Z : SSet.{u}}
    (H : Thin Z) (f : nerve α ⟶ Z) (B : Set α) (x : α) (ub : ∀ b ∈ B, b ≤ x)
    (least : ∀ w : Z _⦋0⦌, (∀ b ∈ B, H.R (f.app (op ⦋0⦌) (nv b)) w) →
      H.R (f.app (op ⦋0⦌) (nv x)) w) :
    IsColimitOver f B x ub := by
  have above (i : (nerve B) _⦋0⦌) :
      H.R ((nerveIncl B ≫ f).app _ i) (f.app (op ⦋0⦌) (nv x)) := by
    rw [nerveIncl_comp_app]
    refine (thinNerve α).rel_map H f ?_
    change nerveEquiv (nv _) ≤ nerveEquiv (nv x)
    rw [nerveEquiv_nv, nerveEquiv_nv]
    exact ub _ (nerveEquiv i).2
  refine ⟨mkCocone _ H _ above, coconeApex_mkCocone _ _ _ _, ?_, ?_⟩
  · refine H.sep _ _ fun z => ?_
    rcases z with ⟨k, i⟩
    rcases stdSimplex.obj₀Equiv.symm.surjective k with ⟨n, rfl⟩
    have ends := cocone_leg (nerveIncl B ≫ f) (mkCocone _ H _ above) i
    rw [coconeApex_mkCocone] at ends
    have as_pair :
        ((stdSimplex.obj₀Equiv.symm n, i) : ((Δ[1] : SSet.{u}) ⊗ nerve B) _⦋0⦌) =
          pair (stdSimplex.obj₀Equiv.symm n) i := rfl
    rw [as_pair, legsMap_app, comp_app_apply, prodNerveMap_app]
    have two : n = 0 ∨ n = 1 := by fin_cases n <;> simp
    rcases two with rfl | rfl
    · rw [ends.1, nerveIncl_comp_app]
      rfl
    · rw [ends.2]
      rfl
  · refine isColimitCocone_of_thin _ H _ fun c' => ?_
    rw [coconeApex_mkCocone]
    refine least (coconeApex c') fun b mem => ?_
    have leg := rel_coconeApex H c' (nv (⟨b, mem⟩ : B))
    rw [nerveIncl_comp_app, nerveEquiv_nv] at leg
    exact leg

/-- In a thin simplicial set, `f x` is a limit of `f` over `B` if every vertex related to all
values of `f` on `B` is related to it. -/
theorem isLimitOver_of_thin {α : Type u} [PartialOrder α] {Z : SSet.{u}}
    (H : Thin Z) (f : nerve α ⟶ Z) (B : Set α) (x : α) (lb : ∀ b ∈ B, x ≤ b)
    (greatest : ∀ w : Z _⦋0⦌, (∀ b ∈ B, H.R w (f.app (op ⦋0⦌) (nv b))) →
      H.R w (f.app (op ⦋0⦌) (nv x))) :
    IsLimitOver f B x lb := by
  have below (i : (nerve B) _⦋0⦌) :
      H.R (f.app (op ⦋0⦌) (nv x)) ((nerveIncl B ≫ f).app _ i) := by
    rw [nerveIncl_comp_app]
    refine (thinNerve α).rel_map H f ?_
    change nerveEquiv (nv x) ≤ nerveEquiv (nv _)
    rw [nerveEquiv_nv, nerveEquiv_nv]
    exact lb _ (nerveEquiv i).2
  refine ⟨mkCone _ H _ below, coneApex_mkCone _ _ _ _, ?_, ?_⟩
  · refine H.sep _ _ fun z => ?_
    rcases z with ⟨k, i⟩
    rcases stdSimplex.obj₀Equiv.symm.surjective k with ⟨n, rfl⟩
    have ends := cone_leg (nerveIncl B ≫ f) (mkCone _ H _ below) i
    rw [coneApex_mkCone] at ends
    have as_pair :
        ((stdSimplex.obj₀Equiv.symm n, i) : ((Δ[1] : SSet.{u}) ⊗ nerve B) _⦋0⦌) =
          pair (stdSimplex.obj₀Equiv.symm n) i := rfl
    rw [as_pair, legsMap_app, comp_app_apply, prodNerveMap_app]
    have two : n = 0 ∨ n = 1 := by fin_cases n <;> simp
    rcases two with rfl | rfl
    · rw [ends.1]
      rfl
    · rw [ends.2, nerveIncl_comp_app]
      rfl
  · refine isLimitCone_of_thin _ H _ fun c' => ?_
    rw [coneApex_mkCone]
    refine greatest (coneApex c') fun b mem => ?_
    have leg := rel_coneApex H c' (nv (⟨b, mem⟩ : B))
    rw [nerveIncl_comp_app, nerveEquiv_nv] at leg
    exact leg

/-- The map that a vertex `g` of the internal hom names is, on vertices, evaluation of `g`. -/
theorem homOfVertex_app {S S' : SSet.{u}} (g : ((ihom S).obj S') _⦋0⦌)
    (v : S _⦋0⦌) : (homOfVertex g).app _ v = (expIhom S S').ev v g := by
  have base : (stdSimplex.isTerminalObj₀.from S).app _ v = pt := eq_pt _
  rw [homOfVertex, comp_app_apply, lift_app_zero, base]
  rfl

theorem homOfVertex_vert {S S' : SSet.{u}} (p : S ⟶ S') :
    homOfVertex ((expIhom S S').vert p) = p := by
  simp only [expIhom, ExpData.vert, homOfVertex, Equiv.coe_fn_symm_mk,
    Equiv.symm_apply_apply, uncurry_curry, lift_fst_assoc,
    Category.id_comp]

section Join

variable (α : Type u) [PartialOrder α] [OrderTop α]

/-- The value `C_S(x)` in `α`, which is `x` for empty `S` and `⊤` otherwise. -/
def joinVal {m : ℕ} (y : ULift.{u} (Finset (Fin m)) × α) : α :=
  if y.1.down = ∅ then y.2 else ⊤

theorem joinVal_mono {m : ℕ} : Monotone (joinVal α (m := m)) := by
  rintro ⟨U, x⟩ ⟨V, y⟩ ⟨sub, xy⟩
  change (if U.down = ∅ then x else ⊤) ≤ (if V.down = ∅ then y else ⊤)
  by_cases void : V.down = ∅
  · have inside : U.down ⊆ V.down := sub
    rw [void, Finset.subset_empty] at inside
    rw [if_pos inside, if_pos void]
    exact xy
  · rw [if_neg void]
    exact le_top

/-- The map `N(P([k])) × N(α) ⟶ N(α)` whose effect on vertices is `(S, x) ↦ C_S(x)`. -/
def joinObj (k : ℕ) : cube.{u} k ⊗ nerve α ⟶ nerve α :=
  (thinNerve α).lift (fun v => nv (joinVal α (nerveEquiv v.1, nerveEquiv v.2)))
    fun t => by
      change nerveEquiv (nv (joinVal α _)) ≤ nerveEquiv (nv (joinVal α _))
      rw [nerveEquiv_nv, nerveEquiv_nv]
      exact joinVal_mono α ⟨(thinNerve _).rel t.1, (thinNerve _).rel t.2⟩

theorem joinObj_app (k : ℕ) (v : (cube.{u} k ⊗ nerve α) _⦋0⦌) :
    (joinObj α k).app _ v = nv (joinVal α (nerveEquiv v.1, nerveEquiv v.2)) :=
  (thinNerve α).lift_app _ _ v

theorem joinCube_app (k : ℕ) (v : (nerve α) _⦋0⦌)
    (S : ULift.{u} (Finset (Fin k))) :
    nerveEquiv ((lift (𝟙 _) (const v) ≫ joinObj α k).app (op ⦋0⦌) (nv S)) =
      joinVal α (S, nerveEquiv v) := by
  rw [comp_app_apply, lift_app_zero, const_app_zero]
  rw [joinObj_app, nerveEquiv_nv]
  rfl

/-- The cube `S ↦ C_S(v)` is strongly cocartesian for every vertex `v`. -/
theorem isStronglyCocartesianCube_join (k : ℕ) (v : (nerve α) _⦋0⦌) :
    IsStronglyCocartesianCube (lift (𝟙 _) (const v) ≫ joinObj α k) :=
  fun S => isColimitOver_of_thin (thinNerve α) _ _ _ _ fun w bounds => by
    change nerveEquiv _ ≤ nerveEquiv w
    rw [joinCube_app]
    rcases Finset.eq_empty_or_nonempty S.down with void | ⟨j, mem⟩
    · have here := bounds S
        ⟨le_rfl, by rw [void, Finset.card_empty]; exact zero_le_one⟩
      change nerveEquiv _ ≤ nerveEquiv w at here
      rw [joinCube_app] at here
      exact here
    · -- The value at the singleton of `j` is `⊤`, so `w` is `⊤` as well.
      have here := bounds ⟨{j}⟩ ⟨Finset.singleton_subset_iff.2 mem, by simp⟩
      change nerveEquiv _ ≤ nerveEquiv w at here
      rw [joinCube_app] at here
      simp only [if_false, Finset.singleton_ne_empty, joinVal] at here
      exact le_top.trans here

/-- The join functor on the nerve of a partial order with a greatest element. -/
def joinFunctor (n : ℕ) : JoinFunctor n (nerve α) where
  obj := joinObj α (n + 1)
  obj_empty := (thinNerve α).sep _ _ fun v => by
    change (joinObj α (n + 1)).app _
      (pair ((const (nv (⟨∅⟩ : ULift.{u} (Finset (Fin (n + 1))))) :
        nerve α ⟶ cube.{u} (n + 1)).app _ v) v) = v
    rw [const_app_zero, joinObj_app, nerveEquiv_nv]
    rw [joinVal, if_pos rfl]
    exact Equiv.symm_apply_apply _ _
  isStronglyCocartesian v := isStronglyCocartesianCube_join α (n + 1) v
  isFinal v j := isHomTerminal_of_thin (thinNerve α) _ fun w => by
    change nerveEquiv w ≤
      nerveEquiv ((lift (𝟙 _) (const v) ≫ joinObj α (n + 1)).app (op ⦋0⦌) (nv ⟨{j}⟩))
    rw [joinCube_app]
    simp only [if_false, Finset.singleton_ne_empty, joinVal]
    exact le_top

end Join

set_option hygiene false in
/-- The nonempty subsets of `[n]`, as a poset, in the form in which the module writes them. -/
local notation "𝒫[" n "]" =>
  Set.Elem (Set.ofPred
    fun S : ULift.{0} (Finset (Fin (n + 1))) ↦ Finset.Nonempty (ULift.down S))

/-- The simplicial set `N([1])`, the nerve of the chain `0 < 1`. -/
abbrev N1 : SSet.{0} :=
  nerve (Fin 2)

/-- The simplicial set `N([1])` is thin, being the nerve of a poset. -/
abbrev TN : Thin N1 :=
  thinNerve (Fin 2)

theorem TN_R_one (v : N1 _⦋0⦌) :
    TN.R v (nv 1) := by
  show nerveEquiv v ≤ nerveEquiv (nv (1 : Fin 2))
  rw [nerveEquiv_nv (1 : Fin 2)]
  exact Fin.le_last (nerveEquiv v)

/-- The simplicial set of endofunctors of `N([1])`, i.e. `Fun(N([1]), N([1]))`. -/
abbrev Y1 : SSet.{0} :=
  (ihom N1).obj N1

/-- The exponential structure on `Fun(N([1]), N([1]))`. -/
abbrev EY : ExpData Y1 N1 N1 :=
  expIhom N1 N1

/-- Thinness of `Fun(N([1]), N([1]))`, for the pointwise order. -/
abbrev TY : Thin Y1 := EY.thin TN

/-- The functor `N([1]) → N([1])` which is constant with value `G(1)`. -/
def topOf (G : Y1 _⦋0⦌) : Y1 _⦋0⦌ :=
  EY.vert (const (EY.ev (nv 1) G))

theorem ev_topOf (G : Y1 _⦋0⦌) (v : N1 _⦋0⦌) :
    EY.ev v (topOf G) = EY.ev (nv 1) G := by
  unfold topOf
  rw [ExpData.ev_vert, const_app_zero]

theorem topOf_congr {G K : Y1 _⦋0⦌}
    (same : EY.ev (nv 1) G = EY.ev (nv 1) K) : topOf G = topOf K := by
  refine EY.ext₀ TN.sep fun v => ?_
  exact (ev_topOf G v).trans (same.trans (ev_topOf K v).symm)

theorem topOf_mono {G K : Y1 _⦋0⦌} (below : TY.R G K) :
    TY.R (topOf G) (topOf K) := fun v => by
  rw [ev_topOf, ev_topOf]
  exact below (nv 1)

/-- The functor `U_I`, sending `G` to the constant functor at `G(1)`. -/
def restrictedObj : Y1 ⟶ Y1 :=
  TY.lift topOf fun t => topOf_mono (TY.rel t)

theorem restrictedObj_app (G : Y1 _⦋0⦌) : restrictedObj.app _ G = topOf G :=
  TY.lift_app topOf (fun t => topOf_mono (TY.rel t)) G

/-- `N([1])` with its join functor: `C_S(x)` is `x` when `S = ∅` and `1` when `S ≠ ∅`. -/
abbrev joinFin2 (d : ℕ) : JoinFunctor d N1 :=
  joinFunctor (Fin 2) d

/-- The set of those subsets of `[d]` that have an element. -/
abbrev nonemptySubsets (d : ℕ) :
    Set (ULift.{0} (Finset (Fin (d + 1)))) :=
  Set.ofPred fun V : ULift.{0} (Finset (Fin (d + 1))) => V.down.Nonempty

/-- Precomposing `G` with `C_S`, for `S` nonempty, gives the constant functor at `G(1)`. -/
theorem precomp_joinFin2 (d : ℕ)
    (q : (Y1 ⊗ nerve (nonemptySubsets d)) _⦋0⦌) :
    ((joinFin2 d).precomp N1).app _ q = topOf q.1 := by
  refine EY.ext₀ TN.sep fun v => ?_
  rw [ev_topOf, ← EY.Φ_app ((joinFin2 d).precomp N1) v q]
  show (uncurry ((joinFin2 d).precomp N1)).app _ (pair v q) = _
  rw [JoinFunctor.precomp]
  rw [uncurry_curry]
  change ((ihom.ev N1).app N1).app _
    (pair ((joinObj (Fin 2) (d + 1)).app _
      (pair ((nerveIncl (nonemptySubsets d)).app _ q.2) v)) q.1) = _
  rw [← expIhom_ev, joinObj_app]
  rw [joinVal, if_neg]
  · rfl
  · have incl : (nerveIncl (nonemptySubsets d)).app _ q.2 = nv (nerveEquiv q.2).1 :=
      (nerveIncl_comp_app (𝟙 _) _ q.2).trans rfl
    rw [incl, nerveEquiv_nv]
    exact Finset.Nonempty.ne_empty (nerveEquiv q.2).2

/-- The recursion for cross effects: `χ_{r+1}(G, S_1, …, S_{r+1})` is the constant functor at the
value of `χ_r(G, S_1, …, S_r)` at `1`. -/
theorem crossEffect_succ_app (d r : ℕ)
    (q : (crossEffectDomain d N1 N1 r ⊗ nerve (nonemptySubsets d)) _⦋0⦌) :
    ((joinFin2 d).crossEffect N1 (r + 1)).app _ q =
      topOf (((joinFin2 d).crossEffect N1 r).app _ q.1) :=
  precomp_joinFin2 d _

/-- Evaluating `χ_r(G, S)` at `1` returns `G(1)`. -/
theorem ev_one_crossEffect (d r : ℕ) {P : Type} [Preorder P]
    (g : P →o (Fin r → 𝒫[d])) (b : (nerve P) _⦋0⦌) (G : Y1 _⦋0⦌) :
    EY.ev (nv 1)
      ((crossEffectDomainOfTuple (C := N1) N1 r g ≫ (joinFin2 d).crossEffect N1 r).app _
        (pair b G)) = EY.ev (nv 1) G := by
  induction r with
  | zero => rfl
  | succ l prev =>
    rw [comp_app_apply]
    refine (congrArg (EY.ev (nv 1)) (crossEffect_succ_app d l _)).trans ?_
    exact (ev_topOf _ _).trans (prev _)

/-- As soon as `r ≥ 1`, the functor `χ_r(G, S)` is constant at `G(1)`. -/
theorem crossEffect_succ (d r : ℕ) {P : Type} [Preorder P]
    (g : P →o (Fin (r + 1) → 𝒫[d])) (b : (nerve P) _⦋0⦌) (G : Y1 _⦋0⦌) :
    (crossEffectDomainOfTuple (C := N1) N1 (r + 1) g ≫
        (joinFin2 d).crossEffect N1 (r + 1)).app _
      (pair b G) = topOf G := by
  rw [comp_app_apply]
  refine (crossEffect_succ_app d r _).trans ?_
  exact topOf_congr (ev_one_crossEffect d r _ b G)

/-- The functor `U_J` attached to the join functor of `N([1])` and a nonempty `J ⊆ P^{r+1}`. The
diagram `S ↦ G ∘ C_{S_1} ∘ ⋯ ∘ C_{S_{r+1}}` on `J` is constant at `const G(1)`, so its limit
`U_J(G)` is `const G(1)`, exhibited by the constant cone. -/
def restrictedLimitFin2 (d r : ℕ) (J : Set (Fin (r + 1) → 𝒫[d]))
    (inh : J.Nonempty) : (joinFin2 d).RestrictedLimit N1 J where
  obj := restrictedObj
  legs :=
    snd _ _ ≫ snd _ _ ≫ restrictedObj
  legs_zero := by
    rw [lift_snd_assoc]
    rw [Category.id_comp]
  legs_one := by
    rw [lift_snd_assoc]
    rw [Category.id_comp]
    refine TY.sep _ _ fun z => ?_
    rcases z with ⟨s, G⟩
    change restrictedObj.app _ G = _
    rw [restrictedObj_app]
    exact (crossEffect_succ d r _ s G).symm
  isLimit G := by
    let D : nerve J ⟶ Y1 :=
      lift (𝟙 _) (const G) ≫
        crossEffectDomainOfTuple N1 (r + 1)
          (OrderHom.Subtype.val (· ∈ J)) ≫ (joinFin2 d).crossEffect N1 (r + 1)
    -- all vertices have the same value under the diagram
    have flat (s : (nerve J) _⦋0⦌) : D.app _ s = topOf G := by
      rw [comp_app_apply]
      rw [lift_app_zero, const_app_zero]
      exact crossEffect_succ d r _ s G
    let K := mkCone D TY (topOf G) fun s => by
      rw [flat]
      exact TY.refl _
    refine ⟨K, ?_, ?_, ?_⟩
    · rw [restrictedObj_app, coneApex_mkCone]
    · refine TY.sep _ _ fun z => ?_
      rcases z with ⟨e, s⟩
      rcases stdSimplex.obj₀Equiv.symm.surjective e with ⟨j, rfl⟩
      have ends := cone_leg D K s
      rw [coneApex_mkCone] at ends
      have as_pair :
          ((stdSimplex.obj₀Equiv.symm j, s) : ((Δ[1] : SSet.{0}) ⊗ nerve J) _⦋0⦌) =
            pair (stdSimplex.obj₀Equiv.symm j) s := rfl
      rw [as_pair, legsMap_app, comp_app_apply, whiskerLeft_app_pair]
      rw [comp_app_apply, comp_app_apply, lift_app_zero, const_app_zero]
      change _ = restrictedObj.app _ G
      rw [restrictedObj_app]
      have two : j = 0 ∨ j = 1 := by fin_cases j <;> simp
      rcases two with rfl | rfl
      · exact ends.1
      · rw [ends.2, flat]
    · -- any leg of a competing cone, at a chosen element of `J`, bounds its apex
      rcases inh with ⟨T, mem⟩
      refine isLimitCone_of_thin D TY K fun other => ?_
      rw [coneApex_mkCone]
      have leg := rel_coneApex TY other (nerveEquiv.symm ⟨T, mem⟩)
      convert leg using 1
      exact (flat _).symm

/-- The singleton `{1}`, as an element of `P_{>0}([1])`. -/
def pOne : 𝒫[1] :=
  ⟨⟨{1}⟩, Finset.singleton_nonempty 1⟩

/-- When `n = 1`, the subset `A_1 ⊆ P^1` has the element `({1})`, so it is nonempty. -/
theorem tuplesContainingLast_one_one_nonempty : (tuplesContainingLast.{0} 1 1).Nonempty := by
  refine ⟨fun _ ↦ pOne, ?_⟩
  show ∃ j : Fin 1, Fin.last 1 ∈ (pOne.1.down : Finset (Fin 2))
  exact ⟨0, by decide⟩

/-- The functor `U_{A_1}` (HA p. 1031, with `n = 1` and `m = 1`) for the join functor of `N([1])`
and target `N([1])`. Here `A_1 = {S | 1 ∈ S_1}`, the diagram `S ↦ F ∘ C_S` on it is constant at
`const F(1)`, and hence `U_{A_1}(F) = const F(1)`.
Catalogue: ht-con-the-functor-u-i-attached-to-a-subset-i-of-p-m. -/
def restrictedLimA1 :
    (joinFin2 1).RestrictedLimit N1
      (tuplesContainingLast.{0} 1 1) :=
  restrictedLimitFin2 1 0 _
    tuplesContainingLast_one_one_nonempty

/-- The example is not degenerate: `U_{A_1}(id)` is `const 1`, whose value at `0` is `1`, so it is
different from `id`. -/
theorem restrictedLimA1_obj_id :
    EY.ev (nv 0)
      (restrictedLimA1.obj.app _ (EY.vert (𝟙 N1))) = nv 1 := by
  change EY.ev (nv 0) (restrictedObj.app (op ⦋0⦌) (EY.vert (𝟙 N1))) = _
  rw [restrictedObj_app, ev_topOf]
  rw [ExpData.ev_vert]
  rfl

end
  HT.Witnesses.AlgebraicTopology.Quasicategory.Calculus.SeveralVariables
