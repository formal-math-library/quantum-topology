import Canon.CategoryTheory.Endofunctor.Coalgebra
import Canon.AlgebraicTopology.Quasicategory.Isomorphism.Sanity

section

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory
open MonoidalClosed Limits Simplicial Opposite SimplicialCategory

noncomputable section

namespace SSet.Endofunctor.CoalgebraSanity

/-- The endofunctor of `N({0 < 1})` sending everything to the vertex `i`. -/
abbrev constAt (i : Fin 2) : nerve (Fin 2) ⟶ nerve (Fin 2) := const (nerveEquiv.symm i)

/-- The arrow `0 ⟶ 1`, seen as a coalgebra for the endofunctor constant at `1`. -/
def zeroToOne : Coalgebra
    (constAt 1) := ⟨nerveEquiv.symm 0,
  nerve.homEquiv.symm (homOfLE (by decide : (0 : Fin 2) ≤ 1))⟩

lemma curry_comp_evalArrow {W : SSet.{u}} (s : W _⦋1⦌) (j : Fin 2) :
    curry (fst Δ[1] Δ[0] ≫ yonedaEquiv.symm s) ≫ evalArrow W j =
      const (X := Δ[0]) (stdSimplex.obj₀Equiv.symm j) ≫ yonedaEquiv.symm s := by
  -- bring the composite into the form `lift _ _ ≫ ev`
  rw [evalArrow, ← Category.assoc, comp_lift, comp_const, Category.comp_id]
  -- split off the whiskered transpose and cancel it against the evaluation
  rw [← Category.id_comp (curry (fst Δ[1] Δ[0] ≫ yonedaEquiv.symm s)), ← lift_whiskerLeft]
  rw [Category.assoc, whiskerLeft_curry_ihom_ev_app]
  rw [lift_fst_assoc]

theorem isEquivalenceEdge_degenerate
    {S : SSet.{u}} (s : S _⦋0⦌) : IsEquivalenceEdge
      (S.map (SimplexCategory.σ 0).op s) := by
  unfold IsEquivalenceEdge
  have move {a b : Arrow (Truncated.HomotopyCategory ((truncation 2).obj S))}
      (hab : a = b) (hb : IsIso b.hom) : IsIso a.hom := by
    subst hab
    exact hb
  refine move (Truncated.HomotopyCategory.congr_arrowMk_homMk
    (Edge.mk'
      (S.map (SimplexCategory.σ 0).op s)).toTruncated
    (Truncated.Edge.id
      (X := (truncation 2).obj S) s)
    rfl) ?_
  dsimp only [Arrow.mk_hom]
  have idEdge := Truncated.HomotopyCategory.homMk_id (V := (truncation 2).obj S) s
  erw [idEdge]
  exact IsIso.id _

/-- Auxiliary: forming `edgeOfArrowVertex` commutes with maps of the target. -/
theorem edgeOfArrowVertex_map {S T : SSet.{u}}
    (p : S ⟶ T) (v : ((ihom Δ[1]).obj S) _⦋0⦌) :
    edgeOfArrowVertex (((ihom Δ[1]).map p).app _ v) =
      p.app _ (edgeOfArrowVertex v) := by
  obtain ⟨q, rfl⟩ := yonedaEquiv.surjective v
  rw [← yonedaEquiv_comp]
  rw [edgeOfArrowVertex, edgeOfArrowVertex]
  rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply, uncurry_natural_right,
    ← yonedaEquiv_comp, Category.assoc]

/-- The `i`-th vertex of a simplex of dimension `n`. -/
def vtx {S : SSet.{u}} {d : ℕ}
    (s : S _⦋d⦌) (j : Fin (d + 1)) : S _⦋0⦌ := S.map
  (SimplexCategory.const ⦋0⦌ ⦋d⦌ j).op s

theorem vtx_app {S T : SSet.{u}} (p : S ⟶ T)
    {d : ℕ} (s : S _⦋d⦌) (j : Fin (d + 1)) :
    p.app _ (vtx s j) =
      vtx (p.app _ s) j :=
  NatTrans.naturality_apply p _ s

theorem vtx_map {S : SSet.{u}} {c d : ℕ}
    (θ : ⦋c⦌ ⟶ ⦋d⦌) (s : S _⦋d⦌) (j : Fin (c + 1)) :
    vtx (S.map θ.op s) j =
      vtx s (θ.toOrderHom j) := by
  unfold vtx
  simp only [← Functor.map_comp_apply, ← op_comp, SimplexCategory.const_comp]

theorem vtx_zero {S : SSet.{u}}
    (s : S _⦋0⦌) (j : Fin 1) :
    vtx s j = s := by
  obtain rfl : j = 0 := Subsingleton.elim j 0
  rw [vtx, SimplexCategory.const_eq_id, op_id, Functor.map_id_apply]

/-- The edge obtained by degenerating a vertex. -/
def degEdge {S : SSet.{u}} (v : S _⦋0⦌) :
    S _⦋1⦌ :=
  S.map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op v

theorem vtx_degEdge {S : SSet.{u}}
    (v : S _⦋0⦌) (j : Fin 2) :
    vtx (degEdge v) j = v := by
  unfold degEdge
  rw [vtx_map, vtx_zero]

theorem yonedaEquiv_symm_app_vtx {S : SSet.{u}}
    {d : ℕ} (s : S _⦋d⦌) (j : Fin (d + 1)) :
    (yonedaEquiv.symm s).app _
      (stdSimplex.obj₀Equiv.symm j) = vtx s j :=
  rfl

/-- We call `Q` *separated* if two maps into `Q` agreeing on all vertices are equal. -/
def Sep (B : SSet.{u}) : Prop :=
  ∀ ⦃S : SSet.{u}⦄ (p q : S ⟶ B), (∀ v : S _⦋0⦌, p.app _ v = q.app _ v) → p = q

theorem Sep.ext {B : SSet.{u}} (hB : Sep B)
    {d : ℕ} {s t : B _⦋d⦌}
    (hst : ∀ j, vtx s j = vtx t j) : s = t := by
  have names : yonedaEquiv.symm s = yonedaEquiv.symm t :=
    hB (yonedaEquiv.symm s) (yonedaEquiv.symm t) (fun v => by
      obtain ⟨j, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective v
      exact hst j)
  exact yonedaEquiv.symm.injective names

/-- *Thinness* of `Q` over a transitive relation `R` on its vertices: `Q` is separated, the
endpoints of each edge are related by `R`, and any function on vertices that carries edges to
`R`-related pairs comes from a (necessarily unique) map into `Q`. -/
structure Thin
    (B : SSet.{u}) where
  /-- The underlying relation between vertices. -/
  R : B _⦋0⦌ → B _⦋0⦌ → Prop
  sep : Sep B
  rel (s : B _⦋1⦌) :
    R (vtx s 0) (vtx s 1)
  trans {p q r : B _⦋0⦌} :
    R p q → R q r → R p r
  /-- The extension of a function on vertices to a map. -/
  lift {A : SSet.{u}}
    (ψ : A _⦋0⦌ → B _⦋0⦌)
    (hψ : ∀ s : A _⦋1⦌, R (ψ (vtx s 0)) (ψ (vtx s 1))) : A ⟶ B
  lift_app {A : SSet.{u}}
    (ψ : A _⦋0⦌ → B _⦋0⦌)
    (hψ : ∀ s : A _⦋1⦌, R (ψ (vtx s 0)) (ψ (vtx s 1)))
    (v : A _⦋0⦌) :
    (lift ψ hψ).app _ v = ψ v

theorem Thin.refl {B : SSet.{u}}
    (U : Thin B) (v : B _⦋0⦌) :
    U.R v v := by
  have loop := U.rel (degEdge v)
  rw [vtx_degEdge, vtx_degEdge] at loop
  exact loop

theorem Thin.rel_app {S B : SSet.{u}}
    (U : Thin B) (p : S ⟶ B) (s : S _⦋1⦌) :
    U.R (p.app _ (vtx s 0))
      (p.app _ (vtx s 1)) := by
  rw [vtx_app, vtx_app]
  exact U.rel (p.app _ s)

theorem nerve_vtx {L : Type u} [Preorder L]
    {d : ℕ} (s : (nerve L) _⦋d⦌) (j : Fin (d + 1)) :
    nerveEquiv (vtx s j) =
      s.obj j :=
  rfl

theorem nerve_ext {L : Type u} [Preorder L]
    {d : ℕ} {s t : (nerve L) _⦋d⦌}
    (hst : ∀ j, s.obj j = t.obj j) :
    s = t :=
  _root_.CategoryTheory.Functor.ext hst
    fun _ _ _ => Subsingleton.elim _ _

/-- The action on `n`-simplices of a function on vertices which is monotone along edges. -/
def nerveLiftApp {L : Type u} [Preorder L]
    {S : SSet.{u}} (ψ : S _⦋0⦌ → L)
    (hψ : ∀ s : S _⦋1⦌, ψ (vtx s 0) ≤ ψ (vtx s 1))
    (d : ℕ) (t : S _⦋d⦌) :
    (nerve L) _⦋d⦌ :=
  Monotone.functor (f := fun i : Fin (d + 1) => ψ (vtx t i)) (fun i j hij => by
    have along := hψ (S.map (SimplexCategory.mkOfLe i j hij).op t)
    rw [vtx_map, vtx_map] at along
    exact along)

/-- Nerves of preorders are thin. -/
def thinNerve (L : Type u)
    [Preorder L] : Thin (nerve L) where
  R v w :=
    nerveEquiv v ≤ nerveEquiv w
  sep S p q hpq := by
    refine NatTrans.ext (funext fun m => ConcreteCategory.hom_ext _ _ fun t => ?_)
    exact nerve_ext fun j => by
      rw [← nerve_vtx, ← nerve_vtx, ← vtx_app, ← vtx_app, hpq]
  rel s :=
    leOfHom <| s.map <| homOfLE <| Fin.zero_le 1
  trans := le_trans
  lift {S} ψ hψ :=
    { app m := ↾fun t => nerveLiftApp (fun v => nerveEquiv (ψ v)) hψ m.unop.len t
      naturality := by
        rintro ⟨⟨c⟩⟩ ⟨⟨d⟩⟩ θ
        refine ConcreteCategory.hom_ext _ _ fun t => ?_
        exact nerve_ext fun j => by
          change nerveEquiv (ψ (vtx (S.map θ.unop.op t) j)) = nerveEquiv (ψ (vtx t _))
          rw [vtx_map]
          rfl }
  lift_app ψ hψ w := by
    apply nerveEquiv.injective
    change nerveEquiv (ψ (vtx w 0)) = _
    rw [vtx_zero]

/-- The unique vertex of `Δ[0]`. -/
abbrev pt :
    (Δ[0] : SSet.{u}) _⦋0⦌ :=
  stdSimplex.obj₀Equiv.symm 0

theorem eq_pt
    (v : (Δ[0] : SSet.{u}) _⦋0⦌) : v = pt := by
  refine stdSimplex.obj₀Equiv.injective ?_
  exact (Fin.fin_one_eq_zero _).trans
    (Fin.fin_one_eq_zero _).symm

theorem comp_app_apply {S T W : SSet.{u}}
    (p : S ⟶ T) (q : T ⟶ W)
    {m : SimplexCategoryᵒᵖ} (s : S.obj m) :
    (p ≫ q).app _ s =
      q.app _ (p.app _ s) :=
  rfl

theorem const_app_zero {X T : SSet.{u}}
    (t : T _⦋0⦌) (s : X _⦋0⦌) :
    (const t : X ⟶ T).app _ s = t :=
  vtx_zero t 0

theorem yonedaEquiv_symm_app_zero {S : SSet.{u}}
    (s : S _⦋0⦌) (v : (Δ[0] : SSet.{u}) _⦋0⦌) :
    (yonedaEquiv.symm s).app _ v =
      s := by
  obtain rfl : v = pt := eq_pt v
  rw [yonedaEquiv_symm_app_vtx, vtx_zero]

theorem yonedaEquiv_symm_comp' {S T : SSet.{u}}
    {d : ℕ} (s : S _⦋d⦌) (p : S ⟶ T) :
    yonedaEquiv.symm s ≫ p = yonedaEquiv.symm (p.app _ s) := by
  refine yonedaEquiv.injective ?_
  rw [yonedaEquiv_comp, Equiv.apply_symm_apply, Equiv.apply_symm_apply]

/-- The point `Δ[0]` is thin. -/
def thinPoint :
    Thin (Δ[0] : SSet.{u}) where
  R _ _ := True
  sep _ _ _ _ :=
    stdSimplex.isTerminalObj₀.hom_ext _ _
  rel _ := trivial
  trans _ _ := trivial
  lift _ _ :=
    stdSimplex.isTerminalObj₀.from _
  lift_app _ _ _ :=
    Eq.trans (eq_pt _) (eq_pt _).symm

theorem pullback_cond_app {S T B : SSet.{u}}
    (p : S ⟶ B) (q : T ⟶ B)
    {m : SimplexCategoryᵒᵖ} (w : (pullback p q).obj m) :
    p.app _ ((pullback.fst p q).app _ w) =
      q.app _ ((pullback.snd p q).app _ w) :=
  ConcreteCategory.congr_hom
    (NatTrans.congr_app (pullback.condition (f := p) (g := q)) m) w

theorem pullback_ext' {S T B : SSet.{u}}
    {p : S ⟶ B} {q : T ⟶ B}
    {d : ℕ} {v w : (pullback p q) _⦋d⦌}
    (hfst : (pullback.fst p q).app _ v = (pullback.fst p q).app _ w)
    (hsnd : (pullback.snd p q).app _ v = (pullback.snd p q).app _ w) :
    v = w := by
  refine yonedaEquiv.symm.injective (pullback.hom_ext ?_ ?_)
  · rw [yonedaEquiv_symm_comp', yonedaEquiv_symm_comp', hfst]
  · rw [yonedaEquiv_symm_comp', yonedaEquiv_symm_comp', hsnd]

/-- A compatible pair of vertices, as a vertex of the pullback. -/
def pullbackVertex {S T B : SSet.{u}}
    {f : S ⟶ B} {g : T ⟶ B}
    (s : S _⦋0⦌) (t : T _⦋0⦌)
    (hst : f.app _ s = g.app _ t) :
    (pullback f g) _⦋0⦌ :=
  yonedaEquiv <| pullback.lift
    (yonedaEquiv.symm s)
    (yonedaEquiv.symm t) (by
      rw [yonedaEquiv_symm_comp', yonedaEquiv_symm_comp', hst])

theorem pullbackVertex_fst {S T B : SSet.{u}}
    {p : S ⟶ B} {q : T ⟶ B}
    (s : S _⦋0⦌) (t : T _⦋0⦌)
    (hst : p.app _ s = q.app _ t) :
    (pullback.fst p q).app _
      (pullbackVertex s t hst) = s := by
  unfold pullbackVertex
  rw [← yonedaEquiv_comp, pullback.lift_fst, Equiv.apply_symm_apply]

theorem pullbackVertex_snd {S T B : SSet.{u}}
    {p : S ⟶ B} {q : T ⟶ B}
    (s : S _⦋0⦌) (t : T _⦋0⦌)
    (hst : p.app _ s = q.app _ t) :
    (pullback.snd p q).app _
      (pullbackVertex s t hst) = t := by
  unfold pullbackVertex
  rw [← yonedaEquiv_comp, pullback.lift_snd, Equiv.apply_symm_apply]

/-- Thinness passes to a pullback of two thin simplicial sets when the base is separated. -/
def thinPullback {S T B : SSet.{u}}
    (p : S ⟶ B) (q : T ⟶ B)
    (U : Thin S) (V : Thin T) (hB : Sep B) :
    Thin (pullback p q) where
  R v w :=
    U.R ((pullback.fst p q).app _ v)
      ((pullback.fst p q).app _ w) ∧
    V.R ((pullback.snd p q).app _ v)
      ((pullback.snd p q).app _ w)
  sep W a b hab := pullback.hom_ext
    (U.sep _ _ fun w => by simp only [comp_app_apply, hab])
    (V.sep _ _ fun w => by simp only [comp_app_apply, hab])
  rel s := ⟨U.rel_app (pullback.fst p q) s, V.rel_app (pullback.snd p q) s⟩
  trans huv hvw := ⟨U.trans huv.1 hvw.1, V.trans huv.2 hvw.2⟩
  lift ψ hψ := pullback.lift
    (U.lift (fun w => (pullback.fst p q).app _ (ψ w)) fun s => (hψ s).1)
    (V.lift (fun w => (pullback.snd p q).app _ (ψ w)) fun s => (hψ s).2)
    (hB _ _ fun w => by simp only [comp_app_apply, U.lift_app, V.lift_app, pullback_cond_app])
  lift_app ψ hψ w := pullback_ext'
    (by rw [← comp_app_apply,
      pullback.lift_fst, U.lift_app])
    (by rw [← comp_app_apply,
      pullback.lift_snd, V.lift_app])

theorem sep_tensor {S T : SSet.{u}} (hS : Sep S) (hT : Sep T) : Sep (S ⊗ T) := by
  intro W p q hpq
  exact CartesianMonoidalCategory.hom_ext _ _
    (hS _ _ fun w => by simp only [comp_app_apply, hpq])
    (hT _ _ fun w => by simp only [comp_app_apply, hpq])

/-- The simplex of a product with the two given components. -/
abbrev pair {L S : SSet.{u}} {d : ℕ}
    (l : L _⦋d⦌) (s : S _⦋d⦌) :
    (L ⊗ S) _⦋d⦌ :=
  (l, s)

theorem vtx_pair {L S : SSet.{u}} {d : ℕ}
    (l : L _⦋d⦌) (s : S _⦋d⦌) (j : Fin (d + 1)) :
    vtx (pair l s) j =
      pair (vtx l j) (vtx s j) :=
  rfl

theorem whiskerLeft_app_pair {L S T : SSet.{u}}
    (p : S ⟶ T) {d : ℕ}
    (l : L _⦋d⦌) (s : S _⦋d⦌) :
    (L ◁ p).app _ (pair l s) =
      pair l (p.app _ s) :=
  rfl

/-- Data exhibiting `Y` as an exponential `Q^K`, that is, as representing the maps
`K ⊗ - ⟶ Q`. -/
structure ExpData
    (Z L B : SSet.{u}) where
  /-- The bijection between maps and their transposes. -/
  Φ {A : SSet.{u}} :
    (A ⟶ Z) ≃ (L ⊗ A ⟶ B)
  nat {S T : SSet.{u}}
    (p : S ⟶ T) (q : T ⟶ Z) :
    Φ (p ≫ q) = L ◁ p ≫ Φ q

namespace ExpData

variable {Z L B : SSet.{u}}
  (D : ExpData Z L B)

/-- The value of a vertex of `Q^K` at a vertex of `K`. -/
def ev (l : L _⦋0⦌) (z : Z _⦋0⦌) :
    B _⦋0⦌ :=
  (D.Φ (yonedaEquiv.symm z)).app _ (pair l pt)

theorem Φ_app {S : SSet.{u}} (p : S ⟶ Z)
    (l : L _⦋0⦌) (s : S _⦋0⦌) :
    (D.Φ p).app _ (pair l s) =
      D.ev l (p.app _ s) := by
  rw [ev, ← yonedaEquiv_symm_comp', D.nat]
  rw [comp_app_apply, whiskerLeft_app_pair, yonedaEquiv_symm_app_zero]

theorem ext₀ (hB : Sep B)
    {z w : Z _⦋0⦌}
    (hzw : ∀ l, D.ev l z = D.ev l w) :
    z = w := by
  have same := hB (D.Φ (yonedaEquiv.symm z)) (D.Φ (yonedaEquiv.symm w)) fun v => by
    rw [show v = pair v.1 v.2 from rfl, D.Φ_app, D.Φ_app, yonedaEquiv_symm_app_zero,
      yonedaEquiv_symm_app_zero, hzw]
  exact yonedaEquiv.symm.injective (D.Φ.injective same)

theorem rel_ev (U : Thin B)
    (z : Z _⦋0⦌) (s : L _⦋1⦌) :
    U.R (D.ev (vtx s 0) z)
      (D.ev (vtx s 1) z) := by
  have step := U.rel_app (D.Φ (yonedaEquiv.symm z)) (pair s (degEdge pt))
  rw [vtx_pair, vtx_pair, vtx_degEdge, vtx_degEdge] at step
  exact step

/-- An exponential of a thin simplicial set is thin; its relation is the pointwise one. -/
def thin
    (U : Thin B) : Thin Z where
  R z w :=
    ∀ l, U.R (D.ev l z) (D.ev l w)
  sep S p q hpq := D.Φ.injective (U.sep _ _ fun v => by
    rw [show v = pair v.1 v.2 from rfl, D.Φ_app, D.Φ_app, hpq])
  rel s l := by
    have step := U.rel_app (D.Φ (𝟙 Z)) (pair (degEdge l) s)
    rw [vtx_pair, vtx_pair, vtx_degEdge, vtx_degEdge, D.Φ_app, D.Φ_app] at step
    exact step
  trans hxy hyz l := U.trans (hxy l) (hyz l)
  lift {S} ψ hψ := D.Φ.symm (U.lift (fun v : (L ⊗ S) _⦋0⦌ => D.ev v.1 (ψ v.2)) fun s =>
    U.trans
      (hψ s.2 (vtx s.1 0))
      (D.rel_ev U (ψ (vtx s.2 1)) s.1))
  lift_app ψ hψ v := D.ext₀ U.sep fun l => by
    rw [← D.Φ_app,
      Equiv.apply_symm_apply, U.lift_app]

/-- A map `K ⟶ Q`, transposed to a vertex of `Q^K`. -/
def vert (p : L ⟶ B) :
    Z _⦋0⦌ :=
  yonedaEquiv (D.Φ.symm (fst L Δ[0] ≫ p))

theorem ev_vert
    (p : L ⟶ B) (l : L _⦋0⦌) :
    D.ev l (D.vert p) =
      p.app _ l := by
  rw [ev, vert, Equiv.symm_apply_apply, Equiv.apply_symm_apply]
  rfl

end ExpData

/-- The internal hom `ihom K Q` as an exponential, through currying. -/
def expIhom (L B : SSet.{u}) :
    ExpData ((ihom L).obj B) L B where
  Φ := ⟨uncurry, curry,
    curry_uncurry, uncurry_curry⟩
  nat p q :=
    uncurry_natural_left p q

/-- The simplicial hom `sHom K Q` as an exponential. -/
def expSHom (L B : SSet.{u}) :
    ExpData (sHom L B) L B where
  Φ {S} :=
    (Functor.functorHomEquiv L B S).trans
      (Functor.homObjEquiv L B S)
  nat _ _ := rfl

theorem expIhom_ev {L B : SSet.{u}}
    (l : L _⦋0⦌) (z : ((ihom L).obj B) _⦋0⦌) :
    (expIhom L B).ev l z =
      ((ihom.ev L).app B).app _ (pair l z) := by
  unfold ExpData.ev
  change (uncurry (yonedaEquiv.symm z)).app _ (pair l pt) = _
  rw [uncurry_eq, comp_app_apply,
    whiskerLeft_app_pair, yonedaEquiv_symm_app_zero]

theorem lift_const_ev_app {L B : SSet.{u}}
    (l : L _⦋0⦌) (z : ((ihom L).obj B) _⦋0⦌) :
    (lift (const l) (𝟙 _) ≫
      (ihom.ev L).app B).app _ z =
    (expIhom L B).ev l z := by
  refine Eq.trans ?_ (expIhom_ev l z).symm
  change ((ihom.ev L).app B).app _ (pair ((const l).app _ z) z) = _
  rw [const_app_zero]

/-- In a thin simplicial set, the edge from `a` to `b` that exists whenever `R a b` holds. -/
def edgeMap {B : SSet.{u}}
    (U : Thin B) {a b : B _⦋0⦌}
    (hab : U.R a b) : Δ[1] ⟶ B :=
  U.lift (fun v => if stdSimplex.obj₀Equiv v = 0 then a else b) fun s => by
    have order : stdSimplex.obj₀Equiv (vtx s 0) ≤ stdSimplex.obj₀Equiv (vtx s 1) :=
      stdSimplex.monotone_apply s (Fin.zero_le 1)
    generalize stdSimplex.obj₀Equiv (vtx s 0) = m at *
    generalize stdSimplex.obj₀Equiv (vtx s 1) = n at *
    fin_cases m <;> fin_cases n <;> simp_all [U.refl]

theorem edgeMap_zero {B : SSet.{u}}
    (U : Thin B) {a b : B _⦋0⦌}
    (hab : U.R a b) :
    (edgeMap U hab).app _
      (stdSimplex.obj₀Equiv.symm 0) = a := by
  rw [edgeMap, U.lift_app]
  exact if_pos (Equiv.apply_symm_apply _ _)

theorem edgeMap_one {B : SSet.{u}}
    (U : Thin B) {a b : B _⦋0⦌}
    (hab : U.R a b) :
    (edgeMap U hab).app _
      (stdSimplex.obj₀Equiv.symm 1) = b := by
  rw [edgeMap, U.lift_app]
  simp only [Equiv.apply_symm_apply]
  rfl

/-- In a thin simplicial set, a vertex related to every vertex is initial. -/
theorem isHomInitial_of_thin {B : SSet.{u}}
    (U : Thin B) (b : B _⦋0⦌)
    (hb : ∀ t, U.R b t) :
    IsHomInitial B b := fun t => by
  let D := expIhom Δ[1] B
  let ends : (ihom Δ[1]).obj B ⟶ B ⊗ B := lift
    (lift (const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 _) ≫
      (ihom.ev Δ[1]).app B)
    (lift (const (stdSimplex.obj₀Equiv.symm 1)) (𝟙 _) ≫
      (ihom.ev Δ[1]).app B)
  let base : Δ[0] ⟶ B ⊗ B := lift (const b) (const t)
  change trivialFibrations (toUnit (pullback ends base))
  have ends_app (z : ((ihom Δ[1]).obj B) _⦋0⦌) : ends.app _ z =
      pair (D.ev (stdSimplex.obj₀Equiv.symm 0) z)
        (D.ev (stdSimplex.obj₀Equiv.symm 1) z) :=
    Prod.ext
      (lift_const_ev_app _ z)
      (lift_const_ev_app _ z)
  have base_app (v : (Δ[0] : SSet.{u}) _⦋0⦌) : base.app _ v = pair b t :=
    Prod.ext
      (const_app_zero (X := Δ[0]) b v)
      (const_app_zero (X := Δ[0]) t v)
  have thinFiber : Thin (pullback ends base) :=
    thinPullback _ _ (D.thin U) thinPoint (sep_tensor U.sep U.sep)
  -- Vertices of the fibre are arrows from `b` to `t`.
  have both (x : (pullback ends base) _⦋0⦌) :
      pair (D.ev (stdSimplex.obj₀Equiv.symm 0) ((pullback.fst ends base).app _ x))
        (D.ev (stdSimplex.obj₀Equiv.symm 1) ((pullback.fst ends base).app _ x)) = pair b t := by
    have agree := pullback_cond_app ends base x
    rw [ends_app, base_app] at agree
    exact agree
  have source (x : (pullback ends base) _⦋0⦌) :
      D.ev (stdSimplex.obj₀Equiv.symm 0) ((pullback.fst ends base).app _ x) = b := by
    have agree := both x
    exact congrArg Prod.fst agree
  have target (x : (pullback ends base) _⦋0⦌) :
      D.ev (stdSimplex.obj₀Equiv.symm 1) ((pullback.fst ends base).app _ x) = t := by
    have agree := both x
    exact congrArg Prod.snd agree
  -- So any two vertices of the fibre coincide.
  have unique (x y : (pullback ends base) _⦋0⦌) : x = y := by
    refine pullback_ext' (D.ext₀ U.sep fun l => ?_) ((eq_pt _).trans (eq_pt _).symm)
    obtain ⟨m, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective l
    fin_cases m
    · exact (source x).trans (source y).symm
    · exact (target x).trans (target y).symm
  -- There is one, namely the edge coming from `R b t`.
  have start : D.ev (stdSimplex.obj₀Equiv.symm 0) (D.vert (edgeMap U (hb t))) = b := by
    rw [D.ev_vert, edgeMap_zero]
  have stop : D.ev (stdSimplex.obj₀Equiv.symm 1) (D.vert (edgeMap U (hb t))) = t := by
    rw [D.ev_vert, edgeMap_one]
  let x₀ : (pullback ends base) _⦋0⦌ := pullbackVertex (D.vert (edgeMap U (hb t))) pt (by
    rw [ends_app, base_app, start, stop])
  have term : IsTerminal (pullback ends base) := IsTerminal.ofUniqueHom
    (fun S => thinFiber.lift (fun _ => x₀) fun _ => thinFiber.refl _)
    fun S q => thinFiber.sep _ _ fun s => unique _ _
  have : IsIso (toUnit (pullback ends base)) :=
    ⟨⟨term.from _, term.hom_ext _ _,
      CartesianMonoidalCategory.isTerminalTensorUnit.hom_ext _ _⟩⟩
  refine MorphismProperty.rlp_of_isIso _ _

theorem ExpData.ev_symm_app {Z L B S : SSet.{u}}
    (D : ExpData Z L B) (p : L ⊗ S ⟶ B)
    (l : L _⦋0⦌) (s : S _⦋0⦌) :
    D.ev l ((D.Φ.symm p).app _ s) =
      p.app _ (pair l s) := by
  have step := D.Φ_app (D.Φ.symm p) l s
  rw [Equiv.apply_symm_apply] at step
  exact step.symm

theorem expIhom_ev_map {L B W : SSet.{u}}
    (p : B ⟶ W) (l : L _⦋0⦌)
    (z : ((ihom L).obj B) _⦋0⦌) :
    (expIhom L W).ev l
      (((ihom L).map p).app _ z) =
    p.app _ ((expIhom L B).ev l z) := by
  rw [expIhom_ev, expIhom_ev]
  have natural := NatTrans.congr_app (ihom.ev_naturality L p) (op ⦋0⦌)
  exact ConcreteCategory.congr_hom natural (pair (S := (ihom L).obj B) l z)

theorem evS_evVertex (S : SSet.{u})
    (j : Fin 2) (a : (sHom Δ[1] S) _⦋0⦌) :
    (expSHom Δ[0] S).ev pt
      ((S.evVertex j).app _ a) =
    (expSHom Δ[1] S).ev
      (stdSimplex.obj₀Equiv.symm j) a := by
  have ha : (expSHom Δ[0] S).ev pt ((S.evVertex j).app _ a) = (expSHom Δ[1] S).ev
    ((const (stdSimplex.obj₀Equiv.symm j) : Δ[0] ⟶ Δ[1]).app _ pt) a := rfl
  rw [ha, const_app_zero]

theorem evS_toE (S : SSet.{u})
    (s : S _⦋0⦌) :
    (expSHom Δ[0] S).ev pt
      (S.toEHomStdSimplexZero.app _ s) = s := by
  obtain ⟨θ, hθ⟩ : ∃ θ : op ⦋0⦌ ⟶ op ⦋0⦌,
      (expSHom Δ[0] S).ev pt (S.toEHomStdSimplexZero.app _ s) = S.map θ s := ⟨_, rfl⟩
  have θ_id : θ = 𝟙 _ := Quiver.Hom.unop_inj (Subsingleton.elim _ _)
  rw [hθ, θ_id, Functor.map_id_apply]

section Cocone

variable {L S : SSet.{u}} (f : L ⟶ S)

theorem cocone_leg
    (w : (coconeSpace f) _⦋0⦌) (l : L _⦋0⦌) :
    (expSHom Δ[1] S).ev
        (stdSimplex.obj₀Equiv.symm 0)
        ((expIhom L _).ev l (coconeLegs w)) =
      f.app _ l ∧
    (expSHom Δ[1] S).ev
        (stdSimplex.obj₀Equiv.symm 1)
        ((expIhom L _).ev l (coconeLegs w)) =
      coconeApex w := by
  have diag : diagramVertex (f ≫ S.toEHomStdSimplexZero) =
      (expIhom L (sHom Δ[0] S)).vert (f ≫ S.toEHomStdSimplexZero) := rfl
  have agree := pullback_cond_app _ _ w
  have src : ((ihom L).map (S.evVertex 0)).app _ (coconeLegs w) =
      (const (diagramVertex
        (f ≫ S.toEHomStdSimplexZero))).app _ (coconeApex w) :=
    congrArg Prod.fst agree
  have tgt : ((ihom L).map (S.evVertex 1)).app _ (coconeLegs w) =
      ((expIhom L (sHom Δ[0] S)).Φ.symm
        (snd L S ≫ S.toEHomStdSimplexZero)).app _ (coconeApex w) :=
    congrArg Prod.snd agree
  have src' := congrArg (fun v => (expSHom Δ[0] S).ev pt ((expIhom L _).ev l v)) src
  have tgt' := congrArg (fun v => (expSHom Δ[0] S).ev pt ((expIhom L _).ev l v)) tgt
  dsimp only at src' tgt'
  rw [expIhom_ev_map, evS_evVertex, const_app_zero, diag,
    ExpData.ev_vert, comp_app_apply, evS_toE] at src'
  rw [expIhom_ev_map, evS_evVertex,
    ExpData.ev_symm_app, comp_app_apply] at tgt'
  exact ⟨src', tgt'.trans (evS_toE S _)⟩

/-- The space of cocones under a diagram in a thin simplicial set is itself thin. -/
def thinCocone (U : Thin S) :
    Thin (coconeSpace f) :=
  thinPullback _ _
    ((expIhom L _).thin ((expSHom Δ[1] S).thin U))
    U
    (sep_tensor
      ((expIhom L _).thin ((expSHom Δ[0] S).thin U)).sep
      ((expIhom L _).thin ((expSHom Δ[0] S).thin U)).sep)

/-- In a thin simplicial set, a cocone whose apex is related to the apexes of all cocones is a
colimit. -/
theorem isColimitCocone_of_thin
    (U : Thin S) (z : (coconeSpace f) _⦋0⦌)
    (hz : ∀ w : (coconeSpace f) _⦋0⦌,
      U.R (coconeApex z) (coconeApex w)) :
    IsColimitCocone z := by
  refine isHomInitial_of_thin (thinCocone f U) z fun w => ⟨fun l v => ?_, hz w⟩
  obtain ⟨m, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective v
  change U.R
    ((expSHom Δ[1] S).ev _ ((expIhom L _).ev l (coconeLegs z)))
    ((expSHom Δ[1] S).ev _ ((expIhom L _).ev l (coconeLegs w)))
  obtain rfl | rfl : m = 0 ∨ m = 1 := by
    fin_cases m <;> simp
  · rw [(cocone_leg f z l).1, (cocone_leg f w l).1]
    exact U.refl _
  · rw [(cocone_leg f z l).2, (cocone_leg f w l).2]
    exact hz w

/-- The edges from the vertices `f l` to a vertex `b` above the diagram, as one map. -/
def legsMap (U : Thin S) (b : S _⦋0⦌)
    (hb : ∀ l : L _⦋0⦌, U.R (f.app _ l) b) :
    L ⟶ sHom Δ[1] S :=
  ((expSHom Δ[1] S).thin U).lift (fun l => (expSHom Δ[1] S).vert (edgeMap U (hb l)))
    fun s v => by
      obtain ⟨m, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective v
      obtain rfl | rfl : m = 0 ∨ m = 1 := by
        fin_cases m <;> simp
      · rw [ExpData.ev_vert, ExpData.ev_vert, edgeMap_zero, edgeMap_zero]
        exact U.rel_app f s
      · rw [ExpData.ev_vert, ExpData.ev_vert, edgeMap_one, edgeMap_one]
        exact U.refl b

theorem legsMap_ev (U : Thin S) (b : S _⦋0⦌)
    (hb : ∀ l : L _⦋0⦌, U.R (f.app _ l) b)
    (l : L _⦋0⦌) (m : Fin 2) :
    (expSHom Δ[1] S).ev
      (stdSimplex.obj₀Equiv.symm m)
      ((expIhom L _).ev l
        ((expIhom L _).vert (legsMap f U b hb))) =
    if m = 0 then f.app _ l else b := by
  rw [ExpData.ev_vert, legsMap]
  erw [Thin.lift_app]
  rw [ExpData.ev_vert]
  obtain rfl | rfl : m = 0 ∨ m = 1 := by
    fin_cases m <;> simp
  · rw [edgeMap_zero]
    rfl
  · rw [edgeMap_one]
    rfl

theorem mkCocone_cond (U : Thin S) (b : S _⦋0⦌)
    (hb : ∀ l : L _⦋0⦌, U.R (f.app _ l) b) :
    (lift
      ((ihom L).map (S.evVertex 0))
      ((ihom L).map (S.evVertex 1))).app _
        ((expIhom L _).vert (legsMap f U b hb)) =
    (lift
      (const (diagramVertex (f ≫ S.toEHomStdSimplexZero)))
      (curry (snd L S ≫ S.toEHomStdSimplexZero))).app _ b := by
  have diag : diagramVertex (f ≫ S.toEHomStdSimplexZero) =
      (expIhom L (sHom Δ[0] S)).vert (f ≫ S.toEHomStdSimplexZero) := rfl
  refine Prod.ext ?_ ?_
  · change
      ((ihom L).map (S.evVertex 0)).app _
        ((expIhom L _).vert (legsMap f U b hb)) =
      (const (diagramVertex
        (f ≫ S.toEHomStdSimplexZero))).app _ b
    refine (expIhom L _).ext₀ ((expSHom Δ[0] S).thin U).sep fun l =>
      (expSHom Δ[0] S).ext₀ U.sep fun v => ?_
    rw [eq_pt v, expIhom_ev_map, evS_evVertex, legsMap_ev,
      const_app_zero, diag, ExpData.ev_vert,
      comp_app_apply, evS_toE]
    rfl
  · change
      ((ihom L).map (S.evVertex 1)).app _
        ((expIhom L _).vert (legsMap f U b hb)) =
      ((expIhom L (sHom Δ[0] S)).Φ.symm
        (snd L S ≫ S.toEHomStdSimplexZero)).app _ b
    refine (expIhom L _).ext₀ ((expSHom Δ[0] S).thin U).sep fun l =>
      (expSHom Δ[0] S).ext₀ U.sep fun v => ?_
    rw [eq_pt v, expIhom_ev_map, evS_evVertex, legsMap_ev,
      ExpData.ev_symm_app, comp_app_apply, evS_toE]
    rfl

/-- The cocone with apex `b`, for a vertex `b` above a diagram in a thin simplicial set. -/
def mkCocone (U : Thin S) (b : S _⦋0⦌)
    (hb : ∀ l : L _⦋0⦌, U.R (f.app _ l) b) :
    (coconeSpace f) _⦋0⦌ :=
  pullbackVertex
    ((expIhom L _).vert (legsMap f U b hb)) b
    (mkCocone_cond f U b hb)

theorem coconeApex_mkCocone (U : Thin S) (b : S _⦋0⦌)
    (hb : ∀ l : L _⦋0⦌, U.R (f.app _ l) b) :
    coconeApex (mkCocone f U b hb) = b :=
  pullbackVertex_snd _ _ _

end Cocone

theorem vtx_yonedaEquiv {S : SSet.{u}}
    {d : ℕ} (p : Δ[d] ⟶ S) (j : Fin (d + 1)) :
    vtx (yonedaEquiv p) j =
      p.app _ (stdSimplex.obj₀Equiv.symm j) := by
  have step := yonedaEquiv_symm_app_vtx (yonedaEquiv p) j
  rw [Equiv.symm_apply_apply] at step
  exact step.symm

theorem expIhom_ev_curry {L B S : SSet.{u}}
    (p : L ⊗ S ⟶ B)
    (l : L _⦋0⦌) (s : S _⦋0⦌) :
    (expIhom L B).ev l
      ((curry p).app _ s) =
    p.app _ (pair l s) :=
  (expIhom L B).ev_symm_app p l s

theorem uncurry_app_pair {L B S : SSet.{u}}
    (p : S ⟶ (ihom L).obj B)
    (l : L _⦋0⦌) (s : S _⦋0⦌) :
    (uncurry p).app _ (pair l s) =
      (expIhom L B).ev l (p.app _ s) :=
  ExpData.Φ_app (expIhom L B) p l s

theorem evalArrow_vert {B : SSet.{u}}
    (j : Fin 2) (p : Δ[1] ⟶ B) :
    (evalArrow B j).app _
      ((expIhom Δ[1] B).vert p) =
    p.app _ (stdSimplex.obj₀Equiv.symm j) := by
  rw [evalArrow, lift_const_ev_app]
  exact ExpData.ev_vert _ p _

/-- The source `δ 1` of an edge is its vertex `0`. -/
theorem δ_one_eq_vtx {S : SSet.{u}}
    (s : S _⦋1⦌) :
    S.δ 1 s = vtx s 0 := by
  change S.map (SimplexCategory.δ 1).op s = _
  rw [SimplexCategory.δ_one_eq_const]
  rfl

/-- The target `δ 0` of an edge is its vertex `1`. -/
theorem δ_zero_eq_vtx {S : SSet.{u}}
    (s : S _⦋1⦌) :
    S.δ 0 s = vtx s 1 := by
  change S.map (SimplexCategory.δ 0).op s = _
  rw [SimplexCategory.δ_zero_eq_const]
  rfl

/-- Vertex `j` of the edge of an arrow is the value of that arrow at `j`. -/
theorem vtx_edgeOfArrowVertex {S : SSet.{u}}
    (z : ((ihom Δ[1]).obj S) _⦋0⦌) (j : Fin 2) :
    vtx (edgeOfArrowVertex z) j =
      (expIhom Δ[1] S).ev
        (stdSimplex.obj₀Equiv.symm j) z := by
  rw [edgeOfArrowVertex,
    vtx_yonedaEquiv, comp_app_apply]
  change (uncurry (yonedaEquiv.symm z)).app _
    (pair (stdSimplex.obj₀Equiv.symm j) _) = _
  erw [uncurry_app_pair,
    yonedaEquiv_symm_app_zero]

/-- A vertex of `Fun(L, B)` names a map `L ⟶ B`, which on vertices is given by
evaluation. -/
theorem homOfVertex_app_ev {L B : SSet.{u}}
    (z : ((ihom L).obj B) _⦋0⦌) (l : L _⦋0⦌) :
    (homOfVertex z).app _ l =
      (expIhom L B).ev l z := by
  rw [homOfVertex, comp_app_apply]
  change (uncurry (yonedaEquiv.symm z)).app _ (pair l _) = _
  erw [uncurry_app_pair,
    yonedaEquiv_symm_app_zero]

/-- The apex of a cocone in a thin simplicial set lies above every object of the
diagram. -/
theorem rel_coconeApex {L S : SSet.{u}}
    {f : L ⟶ S} (U : Thin S)
    (w : (coconeSpace f) _⦋0⦌) (l : L _⦋0⦌) :
    U.R (f.app _ l) (coconeApex w) := by
  obtain ⟨src, tgt⟩ := cocone_leg f w l
  have along := ExpData.rel_ev (expSHom Δ[1] S) U ((expIhom L _).ev l (coconeLegs w))
    (yonedaEquiv (𝟙 Δ[1]))
  rw [vtx_yonedaEquiv, vtx_yonedaEquiv] at along
  erw [src, tgt] at along
  exact along

/-- An edge in the nerve of a preorder is an equivalence if its two vertices are equal. -/
theorem isEquivalenceEdge_nerve {L : Type u}
    [Preorder L] (s : (nerve L) _⦋1⦌)
    (hs : vtx s 0 = vtx s 1) :
    IsEquivalenceEdge s := by
  have degenerate : s = (nerve L).map (SimplexCategory.σ 0).op (vtx s 0) := by
    refine nerve_ext fun m => ?_
    rw [← nerve_vtx, ← nerve_vtx,
      vtx_map, vtx_zero]
    obtain rfl | rfl : m = 0 ∨ m = 1 := by
      fin_cases m <;> simp
    · rfl
    · rw [hs]
  rw [degenerate]
  apply isEquivalenceEdge_degenerate

section

variable {C : SSet.{u}}

/-- The underlying object in `C` of a vertex of `CoAlg_F(C)`. -/
abbrev objOf {F : C ⟶ C}
    (x : (coalgebras F) _⦋0⦌) :
    C _⦋0⦌ :=
  (pullback.fst _ _ :
    coalgebras F ⟶ C).app _ x

/-- The structure arrow in `C` of a vertex of `CoAlg_F(C)`. -/
abbrev arrOf {F : C ⟶ C}
    (x : (coalgebras F) _⦋0⦌) :
    ((ihom Δ[1]).obj C) _⦋0⦌ :=
  (pullback.snd _ _ :
    coalgebras F ⟶ _).app _ x

/-- Evaluating the structure arrow of `(X, φ)` at `0` gives `X`, and at `1` gives `F X`. -/
theorem ev_arrOf {F : C ⟶ C}
    (z : (coalgebras F) _⦋0⦌) :
    (expIhom Δ[1] C).ev
        (stdSimplex.obj₀Equiv.symm 0) (arrOf z) = objOf z ∧
      (expIhom Δ[1] C).ev
        (stdSimplex.obj₀Equiv.symm 1) (arrOf z) =
          F.app _ (objOf z) := by
  have agree := pullback_cond_app _ _ z
  refine ⟨?_, ?_⟩
  · exact ((congrArg Prod.fst agree).trans (lift_const_ev_app _ _)).symm
  · exact ((congrArg Prod.snd agree).trans (lift_const_ev_app _ _)).symm

/-- The endpoints of the structure edge of `(X, φ)` are `X` and `F X`, in this order. -/
theorem vtx_structureEdge {F : C ⟶ C}
    (z : (coalgebras F) _⦋0⦌) :
    vtx (structureEdge F z) 0 = objOf z ∧
      vtx (structureEdge F z) 1 = F.app _ (objOf z) := by
  obtain ⟨src, tgt⟩ := ev_arrOf z
  exact ⟨(vtx_edgeOfArrowVertex _ 0).trans src, (vtx_edgeOfArrowVertex _ 1).trans tgt⟩

end

/-- Non-instance (direction): a coalgebra for the endofunctor of `N({0 < 1})` constant at `0` must
have underlying object `0`, since `1 ⟶ 0` does not exist. (Algebras could also live on `1`.) -/
theorem coalgebra_obj_constAt_zero
    (k : Coalgebra (constAt 0)) :
    nerveEquiv k.obj = 0 := by
  refine le_antisymm ?_ (Fin.zero_le _)
  have below : nerveEquiv k.obj ≤ nerveEquiv ((constAt 0).app _ k.obj) :=
    leOfHom (nerve.homEquiv k.str)
  exact below

/-- For the endofunctor of `N({0 < 1})` constant at `1`, each object underlies a coalgebra: there
is always a morphism `X ⟶ 1`, whereas `1 ⟶ X` is missing when `X = 0`. -/
theorem exists_coalgebra_constAt_one
    (y : (nerve (Fin 2)) _⦋0⦌) :
    ∃ k : Coalgebra (constAt 1), k.obj = y := by
  have below : nerveEquiv y ≤ nerveEquiv ((constAt 1).app _ y) := Fin.le_last _
  exact ⟨⟨y, nerve.homEquiv.symm (homOfLE below)⟩, rfl⟩

/-- Characterisation: each coalgebra `(X, φ)` comes from an object of `CoAlg_F(C) = LEq(id, F)`
lying over `X` and having `φ` as its structure edge. -/
theorem exists_vertex_of_coalgebra
    {C : SSet.{u}} {F : C ⟶ C}
    (k : Coalgebra F) :
    ∃ z : (coalgebras F) _⦋0⦌,
      (inserter.fst _ _).app _ z = k.obj ∧
        structureEdge F z = k.str.edge := by
  have src : const (X := Δ[0]) (stdSimplex.obj₀Equiv.symm 0) ≫ yonedaEquiv.symm k.str.edge =
      const k.obj := by
    rw [← stdSimplex.δ_one_eq_const,
      stdSimplex.δ_comp_yonedaEquiv_symm,
      k.str.src_eq, yonedaEquiv_symm_zero]
  have tgt : const (X := Δ[0]) (stdSimplex.obj₀Equiv.symm 1) ≫ yonedaEquiv.symm k.str.edge =
      const (F.app _ k.obj) := by
    rw [← stdSimplex.δ_zero_eq_const,
      stdSimplex.δ_comp_yonedaEquiv_symm,
      k.str.tgt_eq, yonedaEquiv_symm_zero]
  refine ⟨yonedaEquiv (pullback.lift
    (yonedaEquiv.symm k.obj)
    (curry
      (fst Δ[1] Δ[0] ≫ yonedaEquiv.symm k.str.edge))
    ?_), ?_, ?_⟩
  -- the two legs agree over the pair of endpoints
  · rw [comp_lift, comp_lift,
      curry_comp_evalArrow, curry_comp_evalArrow,
      src, tgt, yonedaEquiv_symm_zero,
      const_comp, const_comp]
    rfl
  -- the underlying object
  · change yonedaEquiv (pullback.lift _ _ _ ≫ pullback.fst _ _) = k.obj
    rw [pullback.lift_fst,
      Equiv.apply_symm_apply]
  -- the structure edge
  · change edgeOfArrowVertex (yonedaEquiv (pullback.lift _ _ _ ≫ pullback.snd _ _)) = k.str.edge
    rw [pullback.lift_snd, edgeOfArrowVertex,
      Equiv.symm_apply_apply, uncurry_curry, lift_fst_assoc,
      Category.id_comp, Equiv.apply_symm_apply]

/-- Characterisation (converse of `exists_vertex_of_coalgebra`): from an object `z` of
`CoAlg_F(C)` one reads off a coalgebra `(X, φ)`, where `X` is the object below `z` and `φ` is the
structure edge of `z`. Hence coalgebras and objects of `CoAlg_F(C)` correspond. -/
theorem exists_coalgebra_of_vertex
    {C : SSet.{u}} {F : C ⟶ C}
    (z : (coalgebras F) _⦋0⦌) :
    ∃ k : Coalgebra F,
      k.obj = (inserter.fst _ _).app _ z ∧
        k.str.edge = structureEdge F z := by
  obtain ⟨src, tgt⟩ := vtx_structureEdge z
  exact ⟨⟨objOf z, Edge.mk (structureEdge F z) ((δ_one_eq_vtx _).trans src)
    ((δ_zero_eq_vtx _).trans tgt)⟩, rfl, rfl⟩

/-- Degenerate case: when `F` is the endofunctor of `N({0 < 1})` constant at `0`, the objects of
`CoAlg_F(C)` all sit over `0`. -/
theorem vertex_obj_constAt_zero
    (z : (coalgebras (constAt 0)) _⦋0⦌) :
    nerveEquiv
      ((inserter.fst _ _).app _ z) = 0 := by
  obtain ⟨k, under, -⟩ := exists_coalgebra_of_vertex z
  have atZero := coalgebra_obj_constAt_zero k
  rw [under] at atZero
  exact atZero

/-- Non-instance: `0 ⟶ 1`, seen as a coalgebra of the constant endofunctor at `1`, fails to be a
fixed point, because `0 ⟶ 1` has no inverse in `N({0 < 1})`. -/
theorem not_isFixedPoint_zeroToOne :
    ¬ zeroToOne.IsFixedPoint := by
  intro fixed
  have invertible := EdgeEquivalenceSanity.isIso_homEquiv_of_isEquivalence
    (e := Edge.mk' zeroToOne.str.edge) fixed
  have back := leOfHom (inv (nerve.homEquiv (Edge.mk' zeroToOne.str.edge)))
  rw [zeroToOne.str.src_eq, zeroToOne.str.tgt_eq] at back
  change (1 : Fin 2) ≤ 0 at back
  have never : ¬ (1 : Fin 2) ≤ 0 := by decide
  exact never back

/-- Degenerate case: for the identity endofunctor, the coalgebra `(X, id_X)` is a fixed point. -/
theorem isFixedPoint_id
    {C : SSet.{u}} (y : C _⦋0⦌) :
    (⟨y, Edge.id y⟩ : Coalgebra (𝟙 C)).IsFixedPoint := by
  exact isEquivalenceEdge_degenerate y

/-- Non-instance: with `F` the endofunctor of `N({0 < 1})` constant at `1`, some object of
`CoAlg_F` is outside `Fix_F`, so the two differ. -/
theorem exists_not_mem_fixedPoints : ∃ z : (coalgebras (constAt 1)) _⦋0⦌,
    z ∉ (fixedPoints (constAt 1)).obj (op ⦋0⦌) := by
  obtain ⟨z, -, edge_eq⟩ := exists_vertex_of_coalgebra zeroToOne
  refine ⟨z, fun inside => ?_⟩
  have equivalence := inside (𝟙 _)
  rw [op_id, Functor.map_id_apply, edge_eq] at equivalence
  exact not_isFixedPoint_zeroToOne equivalence

/-- Degenerate case: `(X, id_X)` exhibits any object `X` as the object under a vertex of
`Fix_{id}(C)`. -/
theorem exists_mem_fixedPoints_id
    {C : SSet.{u}} (y : C _⦋0⦌) :
    ∃ z : (coalgebras (𝟙 C)) _⦋0⦌,
      (inserter.fst _ _).app _ z = y ∧
        z ∈ (fixedPoints (𝟙 C)).obj (op ⦋0⦌) := by
  obtain ⟨z, under, edge_eq⟩ := exists_vertex_of_coalgebra (⟨y, Edge.id y⟩ : Coalgebra (𝟙 C))
  refine ⟨z, under, ?_⟩
  change ∀ θ : ⦋0⦌ ⟶ ⦋0⦌,
    IsEquivalenceEdge (structureEdge (𝟙 C) ((coalgebras (𝟙 C)).map θ.op z))
  intro θ
  have trivial_θ : θ = 𝟙 _ := Subsingleton.elim _ _
  rw [trivial_θ, op_id, Functor.map_id_apply, edge_eq]
  exact isFixedPoint_id y

/-- Characterisation: membership of a simplex of `CoAlg_F(C)` in `Fix_F(C)` is tested on its
vertices, each of which must have an equivalence as structure edge. In other words `Fix_F` is the
full simplicial subset spanned by the fixed points. -/
theorem mem_fixedPoints_iff
    {C : SSet.{u}} (F : C ⟶ C)
    {d : ℕ} (s : (coalgebras F) _⦋d⦌) :
    s ∈ (fixedPoints F).obj (op ⦋d⦌) ↔
      ∀ j : Fin (d + 1),
        IsEquivalenceEdge (structureEdge F
          ((coalgebras F).map (SimplexCategory.const ⦋0⦌ ⦋d⦌ j).op s)) := by
  refine ⟨fun inside j => inside _, fun onVertices θ => ?_⟩
  rw [SimplexCategory.eq_const_of_zero θ]
  exact onVertices _

/-- Characterisation: let `(X, φ)` be the coalgebra of a vertex `z` of `CoAlg_F(C)`, that is, the
object under `z` together with the structure edge of `z`. Then `z` belongs to `Fix_F(C)` exactly
when `(X, φ)` is a fixed point. -/
theorem mem_fixedPoints_iff_isFixedPoint
    {C : SSet.{u}} {F : C ⟶ C}
    (z : (coalgebras F) _⦋0⦌) (k : Coalgebra F)
    (reads : k.obj = (inserter.fst _ _).app _ z ∧
      k.str.edge = structureEdge F z) :
    z ∈ (fixedPoints F).obj (op ⦋0⦌) ↔
      k.IsFixedPoint := by
  have self : (coalgebras F).map (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0).op z = z :=
    vtx_zero z 0
  rw [mem_fixedPoints_iff]
  change _ ↔ IsEquivalenceEdge k.str.edge
  rw [reads.2]
  constructor
  · intro onVertices
    rw [← self]
    exact onVertices 0
  · intro equivalence j
    rw [Fin.fin_one_eq_zero j, self]
    exact equivalence

/-- Each vertex of `CoAlg_F(C)` has an associated coalgebra, and the vertex belongs to `Fix_F(C)`
precisely when that coalgebra is a fixed point. -/
theorem exists_coalgebra_mem_fixedPoints_iff
    {C : SSet.{u}} {F : C ⟶ C}
    (z : (coalgebras F) _⦋0⦌) :
    ∃ k : Coalgebra F,
      k.obj = (inserter.fst _ _).app _ z ∧
        k.str.edge = structureEdge F z ∧
          (z ∈ (fixedPoints F).obj (op ⦋0⦌) ↔
            k.IsFixedPoint) := by
  obtain ⟨k, reads⟩ := exists_coalgebra_of_vertex z
  exact ⟨k, reads.1, reads.2, mem_fixedPoints_iff_isFixedPoint z k reads⟩

/-- Characterisation: on underlying objects `F̄` is `F`, i.e. `(X, φ)` goes to `(F X, -)`. -/
theorem coalgebraEndofunctor_fst
    {C : SSet.{u}} (F : C ⟶ C) :
    coalgebraEndofunctor F ≫
        (inserter.fst _ _ : coalgebras F ⟶ C) =
      inserter.fst _ _ ≫ F := by
  simp only [inserter.fst, coalgebraEndofunctor, coalgebraLift, inserterLift, pullback.lift_fst]
  rfl

/-- Characterisation: applying `F̄` to `(X, φ)` replaces the structure edge `φ` by `F φ`. -/
theorem structureEdge_coalgebraEndofunctor
    {C : SSet.{u}} (F : C ⟶ C)
    (z : (coalgebras F) _⦋0⦌) :
    structureEdge F
        ((coalgebraEndofunctor F).app _ z) =
      F.app _ (structureEdge F z) := by
  have arrows :
      coalgebraEndofunctor F ≫ (inserter.arrow _ _ : coalgebras F ⟶ _) =
        inserter.arrow _ _ ≫
          (ihom Δ[1]).map F := by
    simp only [inserter.arrow, coalgebraEndofunctor, coalgebraLift, inserterLift,
      pullback.lift_snd]
    rfl
  have at_z := ConcreteCategory.congr_hom (NatTrans.congr_app arrows (op ⦋0⦌)) z
  unfold structureEdge
  rw [← edgeOfArrowVertex_map]
  exact congrArg edgeOfArrowVertex at_z

/-- Characterisation: `(X, φ)` is the source of the component `κ_(X, φ)`. -/
theorem unit_source
    {C : SSet.{u}} {F : C ⟶ C}
    (κ : CoalgebraUnit F)
    (z : (coalgebras F) _⦋0⦌) :
    (evalArrow _ 0).app _ (κ.app.app _ z) = z := by
  have src := NatTrans.congr_app κ.app_zero (op ⦋0⦌)
  exact ConcreteCategory.congr_hom src z

/-- Characterisation: forgetting to `C` turns the component `κ_(X, φ)` into the structure map
`φ : X ⟶ F X`. -/
theorem unit_lies_over
    {C : SSet.{u}} {F : C ⟶ C}
    (κ : CoalgebraUnit F)
    (z : (coalgebras F) _⦋0⦌) :
    edgeOfArrowVertex
        (((ihom Δ[1]).map (inserter.fst _ _)).app _
          (κ.app.app _ z)) =
      structureEdge F z := by
  have over := NatTrans.congr_app κ.app_fst (op ⦋0⦌)
  exact congrArg edgeOfArrowVertex (ConcreteCategory.congr_hom over z)

/-- Under the collapse `(s, t) ↦ s + t`, the diagonal of the square `Δ¹ × Δ¹` becomes the
edge `0 ⟶ 2` of `Δ²`. -/
theorem diag_squareCollapse :
    lift (𝟙 Δ[1]) (𝟙 Δ[1]) ≫ squareCollapse.{u} =
      stdSimplex.δ 1 := by
  apply yonedaEquiv.injective
  ext m : 1
  fin_cases m
  · rfl
  · rfl

/-- Characterisation: reading the component `κ_(X, φ)` through the structure arrows gives a square
in `C`, and its diagonal is the long edge `X ⟶ F² X` of the chosen composite of `φ` with `F φ`. -/
theorem unit_diagonal
    {C : SSet.{u}} {F : C ⟶ C}
    (κ : CoalgebraUnit F) :
    (lift (𝟙 Δ[1]) (𝟙 Δ[1]) ▷ coalgebras F ≫
        (α_ _ _ _).hom) ≫
      uncurry (uncurry
        (κ.app ≫ (ihom Δ[1]).map (inserter.arrow _ _))) =
    stdSimplex.δ 1 ▷ coalgebras F ≫
      uncurry κ.comp := by
  rw [κ.app_comp, Category.assoc, Iso.hom_inv_id_assoc]
  rw [← comp_whiskerRight_assoc, diag_squareCollapse]

section ThinCoalgebras

variable {C : SSet.{u}}

/-- The lift of `G` to coalgebras is `G` on underlying objects. -/
theorem objOf_coalgebraLift {F G : C ⟶ C}
    (comm : G ≫ F = F ≫ G)
    (z : (coalgebras F) _⦋0⦌) :
    objOf ((coalgebraLift F G comm).app _ z) =
      G.app _ (objOf z) := by
  rw [objOf, ← comp_app_apply, coalgebraLift, inserterLift, pullback.lift_fst]
  rfl

/-- The lift of `G` to coalgebras applies `G` to structure arrows. -/
theorem arrOf_coalgebraLift {F G : C ⟶ C}
    (comm : G ≫ F = F ≫ G)
    (z : (coalgebras F) _⦋0⦌) :
    arrOf ((coalgebraLift F G comm).app _ z) =
      ((ihom Δ[1]).map G).app _ (arrOf z) := by
  rw [arrOf, ← comp_app_apply, coalgebraLift, inserterLift, pullback.lift_snd]
  rfl

/-- A map of thin simplicial sets is monotone for their relations. -/
theorem Thin.rel_map (U : Thin C)
    {B : SSet.{u}} (V : Thin B)
    (p : C ⟶ B) {a b : C _⦋0⦌}
    (hab : U.R a b) :
    V.R (p.app _ a) (p.app _ b) := by
  have along := V.rel_app p (yonedaEquiv (edgeMap U hab))
  rw [vtx_yonedaEquiv, vtx_yonedaEquiv, edgeMap_zero, edgeMap_one] at along
  exact along

/-- Thinness passes from `C` to `CoAlg_F(C)`. -/
def thinCoalgebras (U : Thin C)
    (F : C ⟶ C) :
    Thin (coalgebras F) :=
  thinPullback _ _ U
    ((expIhom Δ[1] C).thin U)
    (sep_tensor U.sep U.sep)

/-- For thin `C`, two coalgebras are related exactly when their underlying objects are. -/
theorem thinCoalgebras_R_iff (U : Thin C)
    {F : C ⟶ C} {z w : (coalgebras F) _⦋0⦌} :
    (thinCoalgebras U F).R z w ↔
      U.R (objOf z) (objOf w) := by
  refine ⟨fun related => related.1, fun under => ⟨under, fun e => ?_⟩⟩
  have ends_z := ev_arrOf z
  have ends_w := ev_arrOf w
  obtain ⟨m, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective e
  change U.R ((expIhom Δ[1] C).ev _ (arrOf z)) ((expIhom Δ[1] C).ev _ (arrOf w))
  obtain rfl | rfl : m = 0 ∨ m = 1 := by
    fin_cases m <;> simp
  · rw [ends_z.1, ends_w.1]
    exact under
  · rw [ends_z.2, ends_w.2]
    exact U.rel_map U F under

/-- If `X ⟶ G X` exists for every `X`, then the same holds for the lift of `G` to
coalgebras. -/
theorem rel_coalgebraLift (U : Thin C)
    {F G : C ⟶ C} (comm : G ≫ F = F ≫ G)
    (up : ∀ a, U.R a (G.app _ a))
    (z : (coalgebras F) _⦋0⦌) :
    (thinCoalgebras U F).R z
      ((coalgebraLift F G comm).app _ z) := by
  have under : U.R (objOf z) (objOf ((coalgebraLift F G comm).app _ z)) := by
    rw [objOf_coalgebraLift]
    exact up _
  exact (thinCoalgebras_R_iff U).2 under

/-- When `C` is thin and `X ⟶ F X` always exists, this is the family of components
`(X, φ) ⟶ F̄ (X, φ)` of the unit. -/
def thinUnitApp (U : Thin C) {F : C ⟶ C}
    (up : ∀ a, U.R a (F.app _ a)) :
    coalgebras F ⟶
      (ihom Δ[1]).obj (coalgebras F) :=
  ((expIhom Δ[1] _).thin
    (thinCoalgebras U F)).lift
    (fun z => (expIhom Δ[1] _).vert (edgeMap (thinCoalgebras U F)
      (rel_coalgebraLift U (F := F) (G := F) rfl up z)))
    fun s e => by
      obtain ⟨m, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective e
      obtain rfl | rfl : m = 0 ∨ m = 1 := by
        fin_cases m <;> simp
      · rw [ExpData.ev_vert, ExpData.ev_vert, edgeMap_zero, edgeMap_zero]
        exact (thinCoalgebras U F).rel s
      · rw [ExpData.ev_vert, ExpData.ev_vert, edgeMap_one, edgeMap_one]
        exact (thinCoalgebras U F).rel_app (coalgebraLift F F rfl) s

/-- The endpoints of the component at `(X, φ)` are `(X, φ)` and `F̄ (X, φ)`. -/
theorem thinUnitApp_ev (U : Thin C) {F : C ⟶ C}
    (up : ∀ a, U.R a (F.app _ a))
    (z : (coalgebras F) _⦋0⦌) :
    (expIhom Δ[1] _).ev
        (stdSimplex.obj₀Equiv.symm 0)
        ((thinUnitApp U up).app _ z) = z ∧
      (expIhom Δ[1] _).ev
        (stdSimplex.obj₀Equiv.symm 1)
        ((thinUnitApp U up).app _ z) =
          (coalgebraEndofunctor F).app _ z := by
  unfold thinUnitApp
  erw [Thin.lift_app]
  rw [ExpData.ev_vert, ExpData.ev_vert,
    edgeMap_zero, edgeMap_one]
  exact ⟨rfl, rfl⟩

/-- In a thin simplicial set, relations `a ⟶ b` and `b ⟶ c` are the short edges of a
2-simplex. -/
def triMap {B : SSet.{u}} (U : Thin B)
    {a b c : B _⦋0⦌}
    (hab : U.R a b) (hbc : U.R b c) : Δ[2] ⟶ B :=
  U.lift (fun v => ![a, b, c] (stdSimplex.obj₀Equiv v)) fun s => by
    have mono : stdSimplex.obj₀Equiv (vtx s 0) ≤
        stdSimplex.obj₀Equiv (vtx s 1) := stdSimplex.monotone_apply s
      (Fin.zero_le 1)
    generalize stdSimplex.obj₀Equiv (vtx s 0) = k at *
    generalize stdSimplex.obj₀Equiv (vtx s 1) = l at *
    fin_cases k <;> fin_cases l <;>
      simp_all [U.refl, U.trans hab hbc, Fin.le_def]

theorem triMap_app {B : SSet.{u}}
    (U : Thin B) {a b c : B _⦋0⦌}
    (hab : U.R a b) (hbc : U.R b c) (m : Fin 3) :
    (triMap U hab hbc).app _
        (stdSimplex.obj₀Equiv.symm m) =
      ![a, b, c] m := by
  unfold triMap
  rw [U.lift_app,
    Equiv.apply_symm_apply]

/-- Evaluating `m ∘ g` at a vertex `a` of `A'` is evaluating `m` at `g a`. -/
theorem expIhom_ev_pre {A A' B : SSet.{u}}
    (g : A' ⟶ A) (a : A' _⦋0⦌)
    (m : ((ihom A).obj B) _⦋0⦌) :
    (expIhom A' B).ev a
        (((pre g).app B).app _ m) =
      (expIhom A B).ev (g.app _ a) m := by
  rw [ExpData.ev, ExpData.ev,
    ← yonedaEquiv_symm_comp']
  change (uncurry
      (yonedaEquiv.symm m ≫ (pre g).app B)).app _
        (pair a pt) =
    (uncurry (yonedaEquiv.symm m)).app _
      (pair (g.app _ a) pt)
  rw [uncurry_pre_app]
  rfl

/-- The collapse of the square `Δ¹ × Δ¹` onto `Δ²` adds the two coordinates of a vertex,
`(p, q) ↦ p + q`. -/
theorem squareCollapse_app_vertex
    (p q : Fin 2) :
    (squareCollapse.{u}).app _
        (pair
          (stdSimplex.obj₀Equiv.symm p)
          (stdSimplex.obj₀Equiv.symm q)) =
      stdSimplex.obj₀Equiv.symm
        ⟨p.val + q.val, by omega⟩ := by
  refine stdSimplex.obj₀Equiv.injective ?_
  exact rfl

/-- For thin `C` in which `X ⟶ F X` always exists, the 2-simplices `X ⟶ F X ⟶ F² X` form
a choice of composites. -/
def thinUnitComp (U : Thin C) {F : C ⟶ C}
    (up : ∀ a, U.R a (F.app _ a)) :
    coalgebras F ⟶
      (ihom Δ[2]).obj C :=
  ((expIhom Δ[2] C).thin U).lift
    (fun z => (expIhom Δ[2] C).vert
      (triMap U (up (objOf z)) (up (F.app _ (objOf z)))))
    fun s e => by
      obtain ⟨m, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective e
      have under := (thinCoalgebras_R_iff U).1 ((thinCoalgebras U F).rel s)
      rw [ExpData.ev_vert, ExpData.ev_vert,
        triMap_app, triMap_app]
      fin_cases m
      · exact under
      · exact U.rel_map U F under
      · exact U.rel_map U F (U.rel_map U F under)

theorem thinUnitComp_ev (U : Thin C) {F : C ⟶ C}
    (up : ∀ a, U.R a (F.app _ a))
    (z : (coalgebras F) _⦋0⦌) (m : Fin 3) :
    (expIhom Δ[2] C).ev
        (stdSimplex.obj₀Equiv.symm m)
        ((thinUnitComp U up).app _ z) =
      ![objOf z, F.app _ (objOf z),
        F.app _ (F.app _ (objOf z))] m := by
  rw [thinUnitComp]
  erw [Thin.lift_app]
  rw [ExpData.ev_vert,
    triMap_app]

theorem thinUnitComp_δ₂ (U : Thin C) {F : C ⟶ C}
    (up : ∀ a, U.R a (F.app _ a)) :
    thinUnitComp U up ≫
        (pre (stdSimplex.δ 2)).app C =
      (inserter.arrow _ _ : coalgebras F ⟶ _) := by
  refine ((expIhom Δ[1] C).thin U).sep _ _ fun z => ?_
  refine (expIhom Δ[1] C).ext₀ U.sep fun e => ?_
  obtain ⟨m, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective e
  rw [comp_app_apply]
  rw [expIhom_ev_pre]
  obtain rfl | rfl : m = 0 ∨ m = 1 := by
    fin_cases m <;> simp
  · erw [show (stdSimplex.δ 2).app _
          (stdSimplex.obj₀Equiv.symm 0) =
        stdSimplex.obj₀Equiv.symm
          (0 : Fin 3)
      from stdSimplex.obj₀Equiv.injective rfl, thinUnitComp_ev]
    exact (ev_arrOf z).1.symm
  · erw [show (stdSimplex.δ 2).app _
          (stdSimplex.obj₀Equiv.symm 1) =
        stdSimplex.obj₀Equiv.symm
          (1 : Fin 3)
      from stdSimplex.obj₀Equiv.injective rfl, thinUnitComp_ev]
    exact (ev_arrOf z).2.symm

theorem thinUnitComp_δ₀ (U : Thin C) {F : C ⟶ C}
    (up : ∀ a, U.R a (F.app _ a)) :
    thinUnitComp U up ≫
        (pre (stdSimplex.δ 0)).app C =
      (inserter.arrow _ _ : coalgebras F ⟶ _) ≫
        (ihom Δ[1]).map F := by
  refine ((expIhom Δ[1] C).thin U).sep _ _ fun z => ?_
  refine (expIhom Δ[1] C).ext₀ U.sep fun e => ?_
  obtain ⟨m, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective e
  change (expIhom Δ[1] C).ev _
      (((pre (stdSimplex.δ 0)).app C).app _
        ((thinUnitComp U up).app _ z)) =
    (expIhom Δ[1] C).ev _
      (((ihom Δ[1]).map F).app _
        ((inserter.arrow (𝟙 C) F).app _ z))
  rw [expIhom_ev_pre]
  rw [expIhom_ev_map]
  obtain rfl | rfl : m = 0 ∨ m = 1 := by
    fin_cases m <;> simp
  · erw [show (stdSimplex.δ 0).app _
          (stdSimplex.obj₀Equiv.symm 0) =
        stdSimplex.obj₀Equiv.symm
          (1 : Fin 3)
      from stdSimplex.obj₀Equiv.injective rfl, thinUnitComp_ev]
    exact (congrArg (F.app _) (ev_arrOf z).1).symm
  · erw [show (stdSimplex.δ 0).app _
          (stdSimplex.obj₀Equiv.symm 1) =
        stdSimplex.obj₀Equiv.symm
          (2 : Fin 3)
      from stdSimplex.obj₀Equiv.injective rfl, thinUnitComp_ev]
    exact (congrArg (F.app _) (ev_arrOf z).2).symm

/-- For thin `C`, any family of arrows of coalgebras from `id` to `F̄` has as its square in
`C` the chosen composite pulled back along the collapse. -/
theorem thin_app_comp (U : Thin C) {F : C ⟶ C}
    (up : ∀ a, U.R a (F.app _ a))
    (fam : coalgebras F ⟶
      (ihom Δ[1]).obj (coalgebras F))
    (ends : ∀ z,
      (expIhom Δ[1] _).ev
          (stdSimplex.obj₀Equiv.symm 0) (fam.app _ z) = z ∧
        (expIhom Δ[1] _).ev
          (stdSimplex.obj₀Equiv.symm 1) (fam.app _ z) =
            (coalgebraEndofunctor F).app _ z) :
    uncurry (uncurry
        (fam ≫ (ihom Δ[1]).map (inserter.arrow _ _))) =
      (α_ _ _ _).inv ≫ squareCollapse ▷ _ ≫
        uncurry (thinUnitComp U up) := by
  refine U.sep _ _ fun v => ?_
  obtain ⟨e, e', z⟩ := v
  obtain ⟨m, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective e
  obtain ⟨n, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective e'
  change (uncurry (uncurry
      (fam ≫ (ihom Δ[1]).map (inserter.arrow (𝟙 C) F)))).app _
        (pair (stdSimplex.obj₀Equiv.symm m)
          (pair (stdSimplex.obj₀Equiv.symm n) z)) =
    (uncurry (thinUnitComp U up)).app _
      (pair
        (squareCollapse.app _
          (pair (stdSimplex.obj₀Equiv.symm m) (stdSimplex.obj₀Equiv.symm n)))
        z)
  rw [uncurry_app_pair, uncurry_app_pair,
    uncurry_app_pair, comp_app_apply]
  calc
    _ = (expIhom Δ[1] C).ev (stdSimplex.obj₀Equiv.symm m)
          (arrOf ((expIhom Δ[1] _).ev
            (stdSimplex.obj₀Equiv.symm n) (fam.app _ z))) :=
      congrArg _ (expIhom_ev_map _ _ _)
    _ = ![objOf z, F.app _ (objOf z),
          F.app _ (F.app _ (objOf z))] ⟨m.val + n.val, by omega⟩ := ?_
    _ = _ :=
      ((congrArg (fun v => (expIhom Δ[2] C).ev v ((thinUnitComp U up).app _ z))
        (squareCollapse_app_vertex m n)).trans
          (thinUnitComp_ev U up z _)).symm
  obtain rfl | rfl : n = 0 ∨ n = 1 := by
    fin_cases n <;> simp
  · rw [(ends z).1]
    obtain rfl | rfl : m = 0 ∨ m = 1 := by
      fin_cases m <;> simp
    · exact (ev_arrOf z).1
    · exact (ev_arrOf z).2
  · rw [(ends z).2]
    rw [show coalgebraEndofunctor F = coalgebraLift F F rfl from rfl, arrOf_coalgebraLift,
      expIhom_ev_map]
    obtain rfl | rfl : m = 0 ∨ m = 1 := by
      fin_cases m <;> simp
    · exact congrArg (F.app _) (ev_arrOf z).1
    · exact congrArg (F.app _) (ev_arrOf z).2

/-- If `C` is thin and every `X` maps to `F X`, there is a transformation
`μ : id ⟶ F̄`. -/
def thinCoalgebraUnit (U : Thin C) {F : C ⟶ C}
    (up : ∀ a, U.R a (F.app _ a)) :
    CoalgebraUnit F where
  comp := thinUnitComp U up
  comp_δ₂ := thinUnitComp_δ₂ U up
  comp_δ₀ := thinUnitComp_δ₀ U up
  app := thinUnitApp U up
  app_comp := thin_app_comp U up _
    (thinUnitApp_ev U up)
  app_zero := (thinCoalgebras U F).sep _ _ fun z => by
    rw [comp_app_apply, evalArrow, lift_const_ev_app]
    exact (thinUnitApp_ev U up z).1
  app_one := (thinCoalgebras U F).sep _ _ fun z => by
    rw [comp_app_apply, evalArrow, lift_const_ev_app]
    exact (thinUnitApp_ev U up z).2
  app_fst := by
    refine ((expIhom Δ[1] C).thin U).sep _ _ fun z => ?_
    refine (expIhom Δ[1] C).ext₀ U.sep fun e => ?_
    obtain ⟨m, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective e
    rw [comp_app_apply]
    erw [expIhom_ev_map]
    obtain rfl | rfl : m = 0 ∨ m = 1 := by
      fin_cases m <;> simp
    · rw [(thinUnitApp_ev U up z).1]
      exact (ev_arrOf z).1.symm
    · rw [(thinUnitApp_ev U up z).2]
      have under := ConcreteCategory.congr_hom
        (NatTrans.congr_app (coalgebraEndofunctor_fst F) (op ⦋0⦌)) z
      exact under.trans (ev_arrOf z).2.symm

end ThinCoalgebras

/-- Inhabitation: there is a transformation `μ : id ⟶ F̄` for the constant endofunctor at `1` of
`N({0 < 1})`, since every `X` has an arrow `X ⟶ 1`; the target of its component at `(X, X ⟶ 1)` is
`(1, id_1)`. -/
theorem nonempty_coalgebraUnit_constAt_one :
    Nonempty (CoalgebraUnit (constAt 1)) := by
  refine ⟨thinCoalgebraUnit (thinNerve (Fin 2)) ?_⟩
  exact fun _ => Fin.le_last _

/-- Non-instance: no `μ` for the constant endofunctor at `1` of `N({0 < 1})` is an identity. Its
component at the coalgebra `0 ⟶ 1` starts at `(0, 0 ⟶ 1)` and ends at
`F̄ (0, 0 ⟶ 1) = (1, id_1)`. -/
theorem exists_unit_source_ne_target
    (κ : CoalgebraUnit (constAt 1)) :
    ∃ z : (coalgebras (constAt 1)) _⦋0⦌,
      (evalArrow _ 0).app _ (κ.app.app _ z) ≠
        (evalArrow _ 1).app _ (κ.app.app _ z) := by
  obtain ⟨z, reads, -⟩ := exists_vertex_of_coalgebra zeroToOne
  refine ⟨z, fun same => ?_⟩
  rw [← comp_app_apply, ← comp_app_apply,
    κ.app_zero, κ.app_one] at same
  have moved : objOf ((coalgebraEndofunctor (constAt 1)).app _ z) =
      (constAt 1).app _ (objOf z) := objOf_coalgebraLift rfl z
  have objects : nerveEquiv (objOf z) =
      nerveEquiv (objOf ((coalgebraEndofunctor (constAt 1)).app _ z)) :=
    congrArg (fun k => nerveEquiv (objOf k)) same
  rw [moved] at objects
  change nerveEquiv ((inserter.fst _ _).app _ z) = _ at objects
  rw [reads] at objects
  have collapsed : (0 : Fin 2) = 1 := objects
  exact absurd collapsed (by decide)

/-- Characterisation: `F̄∞` is the apex of some colimit cocone on the tower `id → F̄ → ⋯`. -/
theorem functor_eq_colimit_apex
    {C : SSet.{u}} {F : C ⟶ C}
    {κ : CoalgebraUnit F} (loc : FixedPointLocalization κ) :
    ∃ k : (coconeSpace loc.tower) _⦋0⦌,
      IsColimitCocone k ∧
        homOfVertex (coconeApex k) = loc.functor :=
  ⟨loc.cocone, loc.isColimit, rfl⟩

/-- Characterisation: the composite of `Lι` with the inclusion `ι` is `F̄∞`. -/
theorem reflector_ι
    {C : SSet.{u}} {F : C ⟶ C}
    {κ : CoalgebraUnit F} (loc : FixedPointLocalization κ)
    (inside : Subcomplex.range loc.functor ≤ fixedPoints F) :
    loc.reflector inside ≫
        (fixedPoints F).ι =
      loc.functor :=
  Subcomplex.lift_ι _ _

/-- The transpose of `h : A × B ⟶ E`, evaluated at a vertex `b` of `B`, is the map
`h(-, b) : A ⟶ E`. -/
theorem homOfVertex_curry_app
    {A B E : SSet.{u}}
    (h : A ⊗ B ⟶ E) (b : B _⦋0⦌) :
    homOfVertex ((curry h).app _ b) =
      lift (𝟙 A) (const b) ≫ h := by
  rw [homOfVertex, ← yonedaEquiv_symm_comp',
    uncurry_natural_left, uncurry_curry]
  rw [← Category.assoc, lift_whiskerLeft,
    yonedaEquiv_symm_zero, comp_const]

/-- The tower edge `F̄ⁿ μ` has as endpoints those of `μ` followed by `F̄ⁿ`, which are `F̄ⁿ`
and `F̄ⁿ⁺¹`. -/
theorem homOfVertex_vtx_towerEdge
    {C : SSet.{u}} {F : C ⟶ C}
    (κ : CoalgebraUnit F) (d : ℕ) (j : Fin 2) :
    homOfVertex (vtx (κ.towerEdge d) j) =
      κ.app ≫ evalArrow _ j ≫
        @HPow.hPow (End (coalgebras F)) ℕ
          (End (coalgebras F)) _
          (coalgebraEndofunctor F) d := by
  rw [CoalgebraUnit.towerEdge, vtx_yonedaEquiv,
    homOfVertex_curry_app]
  rw [evalArrow, uncurry_eq]
  simp only [← Category.assoc, comp_lift,
    lift_snd, lift_fst, Category.comp_id,
    comp_const, lift_whiskerLeft,
    Category.id_comp]

/-- For every choice of `F̄∞`, the value of its tower at the vertex `n` is `F̄ⁿ`. -/
theorem homOfVertex_tower
    {C : SSet.{u}} {F : C ⟶ C}
    {κ : CoalgebraUnit F} (loc : FixedPointLocalization κ)
    (d : ℕ) :
    homOfVertex
        (loc.tower.app _ (nerveEquiv.symm ⟨d⟩)) =
      @HPow.hPow (End (coalgebras F)) ℕ
        (End (coalgebras F)) _
        (coalgebraEndofunctor F) d := by
  cases d with
  | zero =>
    have first : nerveEquiv.symm (⟨0⟩ : ULift.{u} ℕ) =
        vtx (nerve.edgeMk (homOfLE
          (show (⟨0⟩ : ULift.{u} ℕ) ≤ ⟨0 + 1⟩
            from Nat.le_succ 0))).edge 0 :=
      nerveEquiv.injective rfl
    rw [first, vtx_app, loc.tower_edge 0, homOfVertex_vtx_towerEdge]
    rw [← Category.assoc, κ.app_zero, Category.id_comp]
  | succ c =>
    have last : nerveEquiv.symm (⟨c + 1⟩ : ULift.{u} ℕ) =
        vtx (nerve.edgeMk (homOfLE
          (show (⟨c⟩ : ULift.{u} ℕ) ≤ ⟨c + 1⟩
            from Nat.le_succ c))).edge 1 :=
      nerveEquiv.injective rfl
    rw [last, vtx_app, loc.tower_edge c, homOfVertex_vtx_towerEdge]
    rw [← Category.assoc, κ.app_one, pow_succ, End.mul_def]

/-- Characterisation: the tower `id → F̄ → F̄² → ⋯` of any `F̄∞` starts with the identity: its value
at the vertex `0` of `N(ℤ≥0)` is `id`, not `F̄`. -/
theorem homOfVertex_tower_zero
    {C : SSet.{u}} {F : C ⟶ C}
    {κ : CoalgebraUnit F} (loc : FixedPointLocalization κ) :
    homOfVertex
        (loc.tower.app _ (nerveEquiv.symm ⟨0⟩)) =
      𝟙 (coalgebras F) := by
  refine (homOfVertex_tower loc 0).trans ?_
  exact pow_zero (M := End (coalgebras F)) _

/-- Model: consider the constant endofunctor at `1` of `N({0 < 1})` with any `μ` and any colimit
cocone. Because of the cocone leg `F̄ ⟶ F̄∞`, every coalgebra is sent by `F̄∞` to one over `1`. So the
image of `F̄∞` lies in `Fix_F`, which makes `Lι` available, and `F̄∞` is not the identity, as it moves
`(0, 0 ⟶ 1)`. -/
theorem range_functor_le_fixedPoints_constAt_one
    {κ : CoalgebraUnit (constAt 1)}
    (loc : FixedPointLocalization κ) :
    Subcomplex.range loc.functor ≤
        fixedPoints (constAt 1) ∧
      loc.functor ≠ 𝟙 _ := by
  let thinCo := thinCoalgebras
    (thinNerve (Fin 2)) (constAt 1)
  have lands (z : (coalgebras (constAt 1)) _⦋0⦌) :
      nerveEquiv (objOf (loc.functor.app _ z)) = 1 := by
    have leg := rel_coconeApex ((expIhom _ _).thin thinCo) loc.cocone
      (nerveEquiv.symm ⟨1⟩) z
    rw [← homOfVertex_app_ev, ← homOfVertex_app_ev,
      homOfVertex_tower loc 1, pow_one] at leg
    have under := (thinCoalgebras_R_iff _).1 leg
    rw [show objOf ((coalgebraEndofunctor (constAt 1)).app _ z) =
        (constAt 1).app _ (objOf z)
      from objOf_coalgebraLift rfl z] at under
    exact le_antisymm (Fin.le_last _) under
  constructor
  · intro d s inside
    obtain ⟨t, rfl⟩ := inside
    intro θ
    rw [← NatTrans.naturality_apply]
    apply isEquivalenceEdge_nerve
    rw [(vtx_structureEdge _).1,
      (vtx_structureEdge _).2]
    exact nerveEquiv.injective (lands _)
  · intro trivial_functor
    obtain ⟨z, reads, -⟩ := exists_vertex_of_coalgebra zeroToOne
    have at_z := lands z
    rw [trivial_functor] at at_z
    change nerveEquiv ((inserter.fst _ _).app _ z) = 1 at at_z
    rw [reads] at at_z
    have collapsed : (0 : Fin 2) = 1 := at_z
    exact absurd collapsed (by decide)

section ConstAtOne

/-- `CoAlg_F` is thin when `F` is the constant endofunctor at `1` of `N({0 < 1})`. -/
abbrev thinD₁ :
    Thin (coalgebras (constAt 1)) :=
  thinCoalgebras
    (thinNerve (Fin 2)) (constAt 1)

/-- The exponential data of `Fun(CoAlg_F, CoAlg_F)`. -/
abbrev EX₁ :=
  expIhom (coalgebras (constAt 1))
    (coalgebras (constAt 1))

/-- The `n`-fold iterate `F̄ⁿ`. -/
abbrev pw₁ (k : ℕ) :
    coalgebras (constAt 1) ⟶
      coalgebras (constAt 1) :=
  @HPow.hPow (End (coalgebras (constAt 1)))
    ℕ (End (coalgebras (constAt 1)))
    _ (coalgebraEndofunctor (constAt 1)) k

/-- Every value of `F̄ⁿ⁺¹` has underlying object `1`. -/
theorem objOf_pw₁_succ (k : ℕ)
    (z : (coalgebras (constAt 1)) _⦋0⦌) :
    nerveEquiv
      (objOf ((pw₁ (k + 1)).app _ z)) = 1 := by
  rw [pw₁, pow_succ',
    End.mul_def, comp_app_apply]
  refine (congrArg nerveEquiv (objOf_coalgebraLift (F := constAt 1) rfl _)).trans ?_
  exact rfl

/-- Whenever `a ≤ b`, there is an edge `F̄ᵃ ⟶ F̄ᵇ` at each object. -/
theorem pw₁_rel {c d : ℕ} (below : c ≤ d)
    (z : (coalgebras (constAt 1)) _⦋0⦌) :
    thinD₁.R ((pw₁ c).app _ z)
      ((pw₁ d).app _ z) := by
  cases d with
  | zero =>
    obtain rfl : c = 0 := Nat.le_zero.1 below
    exact Thin.refl _ _
  | succ k =>
    apply (thinCoalgebras_R_iff _).2
    change _ ≤ nerveEquiv _
    rw [objOf_pw₁_succ]
    exact Fin.le_last _

/-- The sequence `id → F̄ → F̄² → ⋯` as a map out of `N(ℤ≥0)`. -/
def tower₁ :
    seqIndex.{0} ⟶
      (ihom (coalgebras (constAt 1))).obj
        (coalgebras (constAt 1)) :=
  (EX₁.thin thinD₁).lift (fun k => EX₁.vert (pw₁ (nerveEquiv k).down)) fun e z => by
    rw [ExpData.ev_vert,
      ExpData.ev_vert]
    exact pw₁_rel ((thinNerve (ULift.{0} ℕ)).rel e) z

/-- The tower takes the vertex `k` to `F̄ᵏ`. -/
theorem tower₁_app
    (i : seqIndex.{0} _⦋0⦌) :
    tower₁.app _ i =
      EX₁.vert (pw₁ (nerveEquiv i).down) := by
  rw [tower₁]
  erw [Thin.lift_app]

/-- Whichever `μ` is chosen, the tower takes the edge `n ⟶ n + 1` to `F̄ⁿ μ`. -/
theorem tower₁_edge
    (κ : CoalgebraUnit (constAt 1)) (d : ℕ) :
    tower₁.app _
        (nerve.edgeMk (homOfLE
          (show (⟨d⟩ : ULift.{0} ℕ) ≤ ⟨d + 1⟩
            from Nat.le_succ d))).edge =
      κ.towerEdge d := by
  refine (EX₁.thin thinD₁).sep.ext fun j => EX₁.ext₀ thinD₁.sep fun z => ?_
  rw [← vtx_app, tower₁_app, ExpData.ev_vert]
  rw [← homOfVertex_app_ev, homOfVertex_vtx_towerEdge]
  obtain rfl | rfl : j = 0 ∨ j = 1 := by
    fin_cases j <;> simp
  · rw [← Category.assoc, κ.app_zero, Category.id_comp]
    rfl
  · rw [← Category.assoc, κ.app_one]
    exact congrArg (fun p : End (coalgebras (constAt 1)) => p.app _ z) (pow_succ _ d)

/-- `F̄` as the apex of a cocone on the tower; the legs `F̄ⁿ ⟶ F̄` exist because `F̄ X`
has underlying object `1`. -/
def cocone₁ :
    (coconeSpace tower₁) _⦋0⦌ :=
  mkCocone tower₁ (EX₁.thin thinD₁) (EX₁.vert (coalgebraEndofunctor (constAt 1))) fun i z => by
    rw [tower₁_app,
      ExpData.ev_vert, ExpData.ev_vert]
    apply (thinCoalgebras_R_iff _).2
    exact le_of_le_of_eq
      (Fin.le_last _) (congrArg nerveEquiv
        (objOf_coalgebraLift (F := constAt 1) rfl z)).symm

/-- `cocone₁` is universal among cocones on the tower. -/
theorem isColimit₁ :
    IsColimitCocone cocone₁ := by
  have once : pw₁ 1 = coalgebraEndofunctor (constAt 1) := pow_one
    (M := End (coalgebras (constAt 1))) _
  have tip : coconeApex cocone₁ = EX₁.vert (coalgebraEndofunctor (constAt 1)) :=
    coconeApex_mkCocone _ _ _ _
  refine isColimitCocone_of_thin tower₁ (EX₁.thin thinD₁) cocone₁ fun k z => ?_
  rw [tip, ExpData.ev_vert]
  -- The leg of `k` at the vertex `1` is the required edge out of `F̄`.
  have leg := rel_coconeApex (EX₁.thin thinD₁) k (nerveEquiv.symm ⟨1⟩) z
  erw [tower₁_app, ExpData.ev_vert] at leg
  change thinD₁.R ((pw₁ 1).app _ z) _ at leg
  rw [once] at leg
  exact leg

end ConstAtOne

/-- Inhabitation: the constant endofunctor at `1` of `N({0 < 1})` admits a `μ` together with an
`F̄∞`, namely the colimit cocone with apex `F̄` on `id → F̄ → F̄² → ⋯`. Hence the model statement
proved earlier is about something that exists. -/
theorem exists_fixedPointLocalization_constAt_one : ∃ κ : CoalgebraUnit (constAt 1),
    Nonempty (FixedPointLocalization κ) := by
  refine ⟨thinCoalgebraUnit (thinNerve (Fin 2)) fun _ => Fin.le_last _, ⟨?_⟩⟩
  exact
    { tower := tower₁
      tower_edge := tower₁_edge _
      cocone := cocone₁
      isColimit := isColimit₁ }

/-- Characterisation: on `CoAlg_{F 0}` the lifted family begins with a functor over `F 1`, so
lifting shifts the family by one instead of starting it again. -/
theorem lift_zero_fst
    {C : SSet.{u}} (fam : CommutingFamily C) :
    fam.lift.F 0 ≫
        (inserter.fst _ _ : coalgebras (fam.F 0) ⟶ C) =
      inserter.fst _ _ ≫ fam.F 1 := by
  simp only [coalgebraLift, CommutingFamily.lift, inserter.fst,
    inserterLift, zero_add, pullback.lift_fst]
  rfl

/-- Characterisation: the projections of the limit `CoAlg_{(Fᵢ)}` are compatible with the maps
forgetting the last structure map. -/
theorem π_forget
    {C : SSet.{u}} (fam : CommutingFamily C) (d : ℕ) :
    limit.π fam.tower (op (d + 1)) ≫ fam.forget d =
      limit.π fam.tower (op d) := by
  have compat := limit.w fam.tower (homOfLE (Nat.le_add_right d 1)).op
  rw [CommutingFamily.tower, Functor.ofOpSequence_map_homOfLE_succ] at compat
  exact compat

/-- Agreement: at stage 1, a fixed point of the family meets the condition defining
`Fix_{F 0}(C)`, that is, the structure edge `X ⟶ F 0 X` is an equivalence. -/
theorem isEquivalenceEdge_stage_one
    {C : SSet.{u}} (fam : CommutingFamily C)
    {z : fam.coalgebras _⦋0⦌}
    (fixed : z ∈ fam.fixedPoints.obj (op ⦋0⦌)) :
    IsEquivalenceEdge
      (structureEdge (fam.F 0)
        ((limit.π fam.tower (op 1)).app _ z)) := by
  have first := fixed (𝟙 _) 0
  rw [op_id, Functor.map_id_apply] at first
  exact first

/-- Characterisation: a fixed point of the family also has an invertible structure map
`X ⟶ F 1 X` for the second functor, once that map is read in `C`. -/
theorem isEquivalenceEdge_stage_two
    {C : SSet.{u}} (fam : CommutingFamily C)
    {z : fam.coalgebras _⦋0⦌}
    (fixed : z ∈ fam.fixedPoints.obj (op ⦋0⦌)) :
    IsEquivalenceEdge
      ((fam.forget 0).app _
        (structureEdge (fam.lift.F 0)
          ((limit.π (fam.tower) (op 2)).app _ z))) := by
  have second := fixed (𝟙 _) 1
  rw [op_id, Functor.map_id_apply] at second
  exact second

namespace CommutingFamily

variable {C : SSet.{u}}

/-- Projecting `CoAlg_{(Fᵢ)}` to any stage and then down to `C` is the same as projecting
to stage `0`. -/
theorem π_toBase (fam : CommutingFamily C) (d : ℕ) :
    limit.π fam.tower (op d) ≫ fam.toBase d =
      limit.π fam.tower (op 0) := by
  induction d with
  | zero => exact Category.comp_id _
  | succ c previous =>
    have step := congrArg (fun p => p ≫ fam.toBase c) (π_forget fam c)
    exact (Category.assoc _ _ _).symm.trans (step.trans previous)

/-- The stage `n + 1` projection of `x` is a coalgebra whose underlying object is the
stage `n` projection of `x`. -/
theorem objOf_π_succ (fam : CommutingFamily C)
    (d : ℕ) (z : fam.coalgebras _⦋0⦌) :
    objOf (F := (fam.stage d).2.F 0)
        ((limit.π fam.tower (op (d + 1))).app _ z) =
      (limit.π fam.tower (op d)).app _ z :=
  ConcreteCategory.congr_hom
    (NatTrans.congr_app (π_forget fam d) _) z

/-- If `C` is thin and `X ⟶ Fᵢ X` exists for all `i` and `X`, then each stage is again
thin, and the same holds for the endofunctors on it. -/
def thinStage (fam : CommutingFamily C) (U : Thin C)
    (up : ∀ i a, U.R a ((fam.F i).app _ a)) (d : ℕ) :
    Subtype fun V : Thin (fam.stage d).1 =>
      ∀ i a, V.R a (((fam.stage d).2.F i).app _ a) :=
  match d with
  | 0 => ⟨U, up⟩
  | c + 1 => ⟨thinCoalgebras (thinStage fam U up c).1 ((fam.stage c).2.F 0), fun i a =>
      rel_coalgebraLift (thinStage fam U up c).1 ((fam.stage c).2.comm _ _)
        (fun b => (thinStage fam U up c).2 (i + 1) b) a⟩

/-- The sequence of objects, one in each stage, that begins with `a` and takes as each
structure map the edge `x ⟶ F x` available in the thin stage. -/
def seqVertex (fam : CommutingFamily C) (U : Thin C)
    (up : ∀ i a, U.R a ((fam.F i).app _ a))
    (start : C _⦋0⦌) : (d : ℕ) → (fam.stage d).1 _⦋0⦌
  | 0 => start
  | c + 1 => pullbackVertex (f := lift (𝟙 _) ((fam.stage c).2.F 0))
      (g := lift (evalArrow _ 0) (evalArrow _ 1)) (seqVertex fam U up start c)
      ((expIhom Δ[1] _).vert (edgeMap (thinStage fam U up c).1
        ((thinStage fam U up c).2 0 (seqVertex fam U up start c))))
      (Prod.ext ((evalArrow_vert _ _).trans
        (edgeMap_zero _ _)).symm ((evalArrow_vert _ _).trans
        (edgeMap_one _ _)).symm)

/-- A sequence of objects of the stages, compatible under the forgetful maps, defines an
object of `CoAlg_{(Fᵢ)}`. -/
def limitVertex (fam : CommutingFamily C)
    (entry : (d : ℕ) → (fam.stage d).1 _⦋0⦌)
    (compat : ∀ d, (fam.forget d).app _ (entry (d + 1)) = entry d) :
    fam.coalgebras _⦋0⦌ :=
  yonedaEquiv (limit.lift fam.tower ⟨Δ[0], NatTrans.ofOpSequence
    (fun c => yonedaEquiv.symm (entry c)) fun c => by
      refine
        (Category.id_comp _).trans ?_
      rw [show fam.tower.map (homOfLE (c.le_add_right 1)).op = fam.forget c from
        Functor.ofOpSequence_map_homOfLE_succ _ c]
      exact ((yonedaEquiv_symm_comp' (entry (c + 1)) (fam.forget c)).trans
        (congrArg yonedaEquiv.symm (compat c))).symm⟩)

/-- Projecting `limitVertex` to stage `n` recovers the `n`-th object of the sequence. -/
theorem π_limitVertex (fam : CommutingFamily C)
    (entry : (d : ℕ) → (fam.stage d).1 _⦋0⦌)
    (compat : ∀ d, (fam.forget d).app _ (entry (d + 1)) = entry d)
    (d : ℕ) :
    (limit.π fam.tower (op d)).app _
      (limitVertex fam entry compat) = entry d := by
  rw [limitVertex,
    ← yonedaEquiv_comp, limit.lift_π]
  exact Equiv.apply_symm_apply _ _

end CommutingFamily

/-- The commuting family on `N({0 < 1})` all of whose members are the constant
endofunctor at `1`. -/
def constFamily :
    CommutingFamily (nerve (Fin 2)) :=
  ⟨fun _ => constAt 1, fun _ _ => rfl⟩

/-- For the constant family, the object of `CoAlg_{(Fᵢ)}` with underlying object `a` and
all structure maps `a ⟶ 1`. -/
def constFamilyVertex (i : Fin 2) :
    constFamily.coalgebras _⦋0⦌ :=
  CommutingFamily.limitVertex constFamily
    (CommutingFamily.seqVertex constFamily (thinNerve (Fin 2))
      (fun _ _ => Fin.le_last _) (nerveEquiv.symm i))
    fun _ => pullbackVertex_fst _ _ _

/-- The stage `0` projection of `constFamilyVertex a` is `a`. -/
theorem π_zero_constFamilyVertex (i : Fin 2) :
    (limit.π constFamily.tower (op 0)).app _
      (constFamilyVertex i) = nerveEquiv.symm i :=
  CommutingFamily.π_limitVertex constFamily _ _ 0

/-- The structure edge of `zeroToOne` is the only edge of `N({0 < 1})` with source `0` and
target `1`. -/
theorem eq_zeroToOne_of_vtx
    (s : (nerve (Fin 2)) _⦋1⦌)
    (start : nerveEquiv (vtx s 0) = 0)
    (finish : nerveEquiv (vtx s 1) = 1) :
    s = zeroToOne.str.edge := by
  refine nerve_ext fun i => ?_
  obtain rfl | rfl : i = 0 ∨ i = 1 := by
    fin_cases i <;> simp
  · rw [← nerve_vtx, ← nerve_vtx, start, ← δ_one_eq_vtx, zeroToOne.str.src_eq]
    rfl
  · rw [← nerve_vtx, ← nerve_vtx, finish, ← δ_zero_eq_vtx, zeroToOne.str.tgt_eq]
    rfl

/-- In the constant family, the first structure edge of any object over `0` is
`0 ⟶ 1`. -/
theorem structureEdge_constFamily_of_zero
    (z : constFamily.coalgebras _⦋0⦌)
    (over : (limit.π constFamily.tower (op 0)).app _ z =
      nerveEquiv.symm 0) :
    structureEdge
        ((constFamily.stage 0).2.F 0)
        ((limit.π constFamily.tower (op 1)).app _ z) =
      zeroToOne.str.edge := by
  refine eq_zeroToOne_of_vtx _ ?_ ?_
  · exact (congrArg nerveEquiv ((vtx_structureEdge _).1.trans
      ((CommutingFamily.objOf_π_succ constFamily 0 z).trans over))).trans
      (Equiv.apply_symm_apply _ _)
  · exact (congrArg nerveEquiv (vtx_structureEdge _).2).trans rfl

/-- Non-emptiness: when every `Fᵢ` is the constant endofunctor at `1` of `N({0 < 1})`, some object
of `CoAlg_{(Fᵢ)}` lies over `0`, and `0 ⟶ 1` is its first structure map. -/
theorem exists_vertex_constFamily : ∃ z : constFamily.coalgebras _⦋0⦌,
    (limit.π constFamily.tower (op 0)).app _ z = nerveEquiv.symm 0 ∧
      structureEdge
          ((constFamily.stage 0).2.F 0)
          ((limit.π constFamily.tower (op 1)).app _ z) =
        zeroToOne.str.edge := by
  have over := π_zero_constFamilyVertex 0
  exact ⟨constFamilyVertex 0, over, structureEdge_constFamily_of_zero _ over⟩

/-- Non-instance: when every `Fᵢ` is the constant endofunctor at `1` of `N({0 < 1})`, the objects
of `CoAlg_{(Fᵢ)}` over `0` are all outside `Fix_{(Fᵢ)}`, since their structure map `0 ⟶ 1` has no
inverse. -/
theorem not_mem_fixedPoints_constFamily
    (z : constFamily.coalgebras _⦋0⦌)
    (over : (limit.π constFamily.tower (op 0)).app _ z =
      nerveEquiv.symm 0) :
    z ∉ constFamily.fixedPoints.obj (op ⦋0⦌) := by
  intro fixed
  have inv := fixed (𝟙 _) 0
  rw [op_id, Functor.map_id_apply] at inv
  change IsEquivalenceEdge
    (structureEdge ((constFamily.stage 0).2.F 0)
      ((limit.π constFamily.tower (op 1)).app _ z)) at inv
  have same := congrArg (IsEquivalenceEdge (X := nerve (Fin 2)))
    (structureEdge_constFamily_of_zero z over)
  exact not_isFixedPoint_zeroToOne (same.mp inv)

/-- In the constant family, lying over `1` is enough to be a fixed point. -/
theorem mem_fixedPoints_constFamily_of_one
    (z : constFamily.coalgebras _⦋0⦌)
    (over : (limit.π constFamily.tower (op 0)).app _ z =
      nerveEquiv.symm 1) :
    z ∈ constFamily.fixedPoints.obj (op ⦋0⦌) := by
  intro θ c
  rw [Subsingleton.elim θ (𝟙 _), op_id, Functor.map_id_apply]
  apply isEquivalenceEdge_nerve
  -- The edge starts at `1`, and nothing lies above `1`, so it also ends there.
  have source : vtx ((constFamily.toBase c).app _ (structureEdge ((constFamily.stage c).2.F 0)
      ((limit.π constFamily.tower (op (c + 1))).app _ z))) 0 = nerveEquiv.symm 1 :=
    ((vtx_app _ _ _).symm.trans (congrArg ((constFamily.toBase c).app _)
      ((vtx_structureEdge _).1.trans (CommutingFamily.objOf_π_succ constFamily c z)))).trans
      ((ConcreteCategory.congr_hom
        (NatTrans.congr_app (CommutingFamily.π_toBase constFamily c) _) z).trans over)
  have above := (thinNerve (Fin 2)).rel ((constFamily.toBase c).app _ (structureEdge
    ((constFamily.stage c).2.F 0) ((limit.π constFamily.tower (op (c + 1))).app _ z)))
  rw [source] at above ⊢
  exact nerveEquiv.injective (le_antisymm above (Fin.le_last _))

/-- Positive case: when every `Fᵢ` is the constant endofunctor at `1` of `N({0 < 1})`, there is an
object of `Fix_{(Fᵢ)}` over `1`, all of its structure maps being `id_1`. -/
theorem exists_mem_fixedPoints_constFamily : ∃ z : constFamily.coalgebras _⦋0⦌,
    (limit.π constFamily.tower (op 0)).app _ z = nerveEquiv.symm 1 ∧
      z ∈ constFamily.fixedPoints.obj (op ⦋0⦌) := by
  have over := π_zero_constFamilyVertex 1
  exact ⟨constFamilyVertex 1, over, mem_fixedPoints_constFamily_of_one _ over⟩

/-- Non-instance (`not_isFixedPoint_zeroToOne`, with its coalgebra spelled out): the coalgebra
`0 ⟶ 1` of the constant endofunctor at `1` of `N({0 < 1})` is not a fixed point. Catches a
definition in which the structure edge need not be invertible. -/
theorem not_isFixedPoint_zero_le_one : ¬ (⟨nerveEquiv.symm 0,
    nerve.homEquiv.symm (homOfLE (show (0 : Fin 2) ≤ 1 by decide))⟩ : Coalgebra
      (constAt 1)).IsFixedPoint :=
  not_isFixedPoint_zeroToOne

/-- Characterisation for the constant endofunctor at `1` of `N({0 < 1})`: since `F̄` lies over `F`,
it sends the object `(0, 0 ⟶ 1)` to one over `1`. Catches a definition with `F̄ = id`. -/
theorem coalgebraEndofunctor_fst_constAt_one : coalgebraEndofunctor (constAt 1) ≫
    (inserter.fst _ _ : coalgebras (constAt 1) ⟶ _) =
      inserter.fst _ _ ≫ constAt 1 := by
  exact coalgebraEndofunctor_fst _

/-- Characterisation for the family of `N({0 < 1})` with `F 0 = const 1` and `F (j + 1) = id`: what
the first lifted functor lies over is `F 1 = id` rather than `F 0`. Catches a definition with the family not
shifted. -/
theorem lift_zero_fst_constAt_one_id : (⟨fun c => if c = 0 then constAt 1 else 𝟙 _,
    fun c d => by
      by_cases hc : c = 0 <;> by_cases hd : d = 0 <;> simp [hc, hd]⟩ :
        CommutingFamily (nerve (Fin 2))).lift.F 0 ≫
      inserter.fst _ _ = inserter.fst _ _ := by
  rw [lift_zero_fst]
  exact Category.comp_id _

/-- The successor capped at `2`, as an endofunctor of `N({0 < 1 < 2})`; it sends `0` to `1`
and both `1` and `2` to `2`. -/
abbrev succCap :
    nerve (Fin 3) ⟶ nerve (Fin 3) := nerveMap
  (Monotone.functor (show Monotone (![1, 2, 2] : Fin 3 → Fin 3) by decide))

/-- Thinness of the coalgebras of `succCap`. -/
abbrev thinD₃ :
    Thin (coalgebras succCap) :=
  thinCoalgebras (thinNerve (Fin 3)) succCap

/-- The exponential data of `Fun(CoAlg_F, CoAlg_F)`, where `F` is `succCap`. -/
abbrev EX₃ :=
  expIhom (coalgebras succCap)
    (coalgebras succCap)

/-- The `n`-fold iterate `F̄ⁿ`, where `F` is `succCap`. -/
abbrev pw₃ (k : ℕ) :
    coalgebras succCap ⟶ coalgebras succCap :=
  @HPow.hPow (End (coalgebras succCap)) ℕ
    (End (coalgebras succCap)) _ (coalgebraEndofunctor succCap) k

theorem le_succCap (a : (nerve (Fin 3)) _⦋0⦌) : (thinNerve (Fin 3)).R a
    (succCap.app _ a) := by
  have grows : ∀ c : Fin 3, c ≤ (![1, 2, 2] : Fin 3 → Fin 3) c := by decide
  exact grows (nerveEquiv a)

/-- The object under `F̄ⁿ⁺¹` is obtained by applying `F` to the object under `F̄ⁿ`. -/
theorem objOf_pw₃_succ (k : ℕ)
    (z : (coalgebras succCap) _⦋0⦌) : nerveEquiv (objOf ((pw₃ (k + 1)).app _ z)) =
      ![1, 2, 2] (nerveEquiv
        (objOf ((pw₃ k).app _ z))) := by
  rw [pw₃, pow_succ',
    End.mul_def, comp_app_apply]
  refine (congrArg nerveEquiv (objOf_coalgebraLift (F := succCap) rfl _)).trans ?_
  exact rfl

/-- Every value of `F̄²` has underlying object `2`. -/
theorem objOf_pw₃_two
    (z : (coalgebras succCap) _⦋0⦌) : nerveEquiv (objOf ((pw₃ 2).app _ z)) = 2 := by
  have capped : ∀ c : Fin 3,
      (![1, 2, 2] : Fin 3 → Fin 3) ((![1, 2, 2] : Fin 3 → Fin 3) c) = 2 := by decide
  rw [objOf_pw₃_succ,
    objOf_pw₃_succ]
  exact capped _

/-- The iterates of `F̄` increase, that is, `F̄ᵃ ⟶ F̄ᵇ` whenever `a ≤ b`. -/
theorem pw₃_rel {c d : ℕ} (hcd : c ≤ d)
    (z : (coalgebras succCap) _⦋0⦌) : thinD₃.R
      ((pw₃ c).app _ z) ((pw₃ d).app _ z) := by
  have grows : ∀ e : Fin 3, e ≤ (![1, 2, 2] : Fin 3 → Fin 3) e := by decide
  have increasing : Monotone fun k => nerveEquiv (objOf ((pw₃ k).app _ z)) := by
    refine monotone_nat_of_le_succ fun k => ?_
    change _ ≤ nerveEquiv (objOf ((pw₃ (k + 1)).app _ z))
    rw [objOf_pw₃_succ]
    exact grows _
  exact (thinCoalgebras_R_iff _).2 (increasing hcd)

/-- The sequence `id → F̄ → F̄² → ⋯` of iterates, where `F` is `succCap`. -/
def tower₃ : seqIndex.{0} ⟶
    (ihom (coalgebras succCap)).obj (coalgebras succCap) :=
  (EX₃.thin thinD₃).lift (fun c => EX₃.vert (pw₃ (nerveEquiv c).down)) fun s z => by
    rw [ExpData.ev_vert,
      ExpData.ev_vert]
    exact pw₃_rel ((thinNerve (ULift.{0} ℕ)).rel s) z

theorem tower₃_app (c : seqIndex.{0} _⦋0⦌) : tower₃.app _ c =
    EX₃.vert (pw₃ (nerveEquiv c).down) := by
  rw [tower₃]
  erw [Thin.lift_app]

theorem tower₃_edge (unit : CoalgebraUnit succCap) (k : ℕ) : tower₃.app _
    (nerve.edgeMk (homOfLE (show (⟨k⟩ : ULift.{0} ℕ) ≤ ⟨k + 1⟩ from
      Nat.le_succ k))).edge = unit.towerEdge k := by
  refine (EX₃.thin thinD₃).sep.ext fun i => ?_
  refine EX₃.ext₀ thinD₃.sep fun z => ?_
  rw [← vtx_app, tower₃_app, ExpData.ev_vert,
    ← homOfVertex_app_ev, homOfVertex_vtx_towerEdge]
  rcases (show i = 0 ∨ i = 1 by fin_cases i <;> simp) with rfl | rfl
  · rw [← Category.assoc, unit.app_zero, Category.id_comp]
    rfl
  · rw [← Category.assoc, unit.app_one]
    exact congrArg (fun t : End (coalgebras succCap) => t.app _ z) (pow_succ _ k)

/-- `F̄²` as the apex of a cocone under the tower, which exists because `2` is the largest
element. -/
def cocone₃ :
    (coconeSpace tower₃) _⦋0⦌ :=
  mkCocone tower₃ (EX₃.thin thinD₃) (EX₃.vert (pw₃ 2)) fun c z => by
    rw [tower₃_app,
      ExpData.ev_vert, ExpData.ev_vert]
    refine (thinCoalgebras_R_iff _).mpr ?_
    change _ ≤ nerveEquiv _
    rw [objOf_pw₃_two]
    exact Fin.le_last _

theorem isColimit₃ :
    IsColimitCocone cocone₃ := by
  have apex : coconeApex cocone₃ = EX₃.vert (pw₃ 2) := coconeApex_mkCocone _ _ _ _
  refine isColimitCocone_of_thin tower₃ (EX₃.thin thinD₃) cocone₃ fun c z => ?_
  rw [apex, ExpData.ev_vert]
  have below := rel_coconeApex (EX₃.thin thinD₃) c (nerveEquiv.symm ⟨2⟩) z
  erw [tower₃_app, ExpData.ev_vert] at below
  exact below

/-- A choice of `F̄∞` for `succCap`, whose colimit cocone has apex `F̄²`. -/
def localization₃ :
    FixedPointLocalization (thinCoalgebraUnit (thinNerve (Fin 3)) le_succCap) where
  tower := tower₃
  tower_edge := tower₃_edge _
  cocone := cocone₃
  isColimit := isColimit₃

/-- Model (`F̄∞ ≠ F̄`): the endofunctor `0 ↦ 1 ↦ 2 ↦ 2` of `N({0 < 1 < 2})` admits an `F̄∞` that
differs from `F̄`. On `(0, 0 ⟶ 1)` the former takes a value over `2`, the latter a value over `1`.
Catches a definition with `F̄∞ = F̄`, a single step of the tower in place of the colimit. -/
theorem exists_functor_ne_coalgebraEndofunctor : ∃ unit : CoalgebraUnit
    (nerveMap (Monotone.functor (show
      Monotone (![1, 2, 2] : Fin 3 → Fin 3) by decide))),
    ∃ loc : FixedPointLocalization unit,
      loc.functor ≠ coalgebraEndofunctor _ := by
  have apex : coconeApex cocone₃ = EX₃.vert (pw₃ 2) := coconeApex_mkCocone _ _ _ _
  have twice : localization₃.functor = pw₃ 2 := thinD₃.sep _ _ fun a => by
    change (homOfVertex (coconeApex cocone₃)).app _ a = _
    rw [homOfVertex_app_ev, apex, ExpData.ev_vert]
  refine ⟨_, localization₃, fun same => ?_⟩
  obtain ⟨z, over, -⟩ := exists_vertex_of_coalgebra
    (⟨nerveEquiv.symm 0, nerve.homEquiv.symm
      (homOfLE (show (0 : Fin 3) ≤ 1 by decide))⟩ : Coalgebra succCap)
  have top := objOf_pw₃_two z
  rw [← twice, same, show objOf ((coalgebraEndofunctor succCap).app _ z) = succCap.app _ (objOf z)
    from objOf_coalgebraLift rfl z] at top
  change ![1, 2, 2] (nerveEquiv ((inserter.fst _ _).app _ z)) = 2 at top
  rw [over] at top
  exact absurd top (by decide)

/-- The commuting family on `N({0 < 1})` that starts with the identity and continues with
the constant endofunctor at `1`. -/
def idConstFamily :
    CommutingFamily (nerve (Fin 2)) :=
  ⟨fun c => if c = 0 then 𝟙 _ else constAt 1, fun c d => by
    by_cases hc : c = 0 <;> by_cases hd : d = 0 <;> simp [hc, hd]⟩

theorem not_mem_fixedPoints_idConstFamily : ∃ z : idConstFamily.coalgebras _⦋0⦌,
    z ∉ idConstFamily.fixedPoints.obj (op ⦋0⦌) := by
  have up : ∀ c a, (thinNerve (Fin 2)).R a ((idConstFamily.F c).app _ a) := by
    intro c a
    change nerveEquiv a ≤ nerveEquiv ((if c = 0 then 𝟙 _ else constAt 1).app _ a)
    split_ifs
    · exact le_rfl
    · exact Fin.le_last _
  let z := CommutingFamily.limitVertex idConstFamily
    (CommutingFamily.seqVertex idConstFamily (thinNerve (Fin 2)) up (nerveEquiv.symm 0))
    fun _ => pullbackVertex_fst _ _ _
  have over : (limit.π idConstFamily.tower (op 0)).app _ z = nerveEquiv.symm 0 :=
    CommutingFamily.π_limitVertex idConstFamily _ _ 0
  -- the source of the second structure edge, read in `N({0 < 1})`
  have source : vtx ((idConstFamily.toBase 1).app _
      (structureEdge ((idConstFamily.stage 1).2.F 0)
        ((limit.π idConstFamily.tower (op (1 + 1))).app _ z))) 0 = nerveEquiv.symm 0 :=
    ((vtx_app _ _ _).symm.trans
      (congrArg ((idConstFamily.toBase 1).app _) ((vtx_structureEdge _).1.trans
        (CommutingFamily.objOf_π_succ idConstFamily 1 z)))).trans
      ((ConcreteCategory.congr_hom
        (NatTrans.congr_app (CommutingFamily.π_toBase idConstFamily 1) _) z).trans over)
  -- and its target
  have target : nerveEquiv (vtx ((idConstFamily.toBase 1).app _
      (structureEdge ((idConstFamily.stage 1).2.F 0)
        ((limit.π idConstFamily.tower (op (1 + 1))).app _ z))) 1) = 1 := by
    rw [← vtx_app]
    erw [(vtx_structureEdge _).2]
    change nerveEquiv (objOf
      ((coalgebraLift (idConstFamily.F 0) (idConstFamily.F 1)
        (idConstFamily.comm _ _)).app _ _)) = 1
    exact (congrArg nerveEquiv
      (objOf_coalgebraLift (idConstFamily.comm _ _) _)).trans rfl
  refine ⟨z, fun fixed => not_isFixedPoint_zeroToOne ?_⟩
  have inv := fixed (𝟙 _) 1
  rw [op_id, Functor.map_id_apply] at inv
  have same := congrArg (IsEquivalenceEdge (X := nerve (Fin 2)))
    (eq_zeroToOne_of_vtx _
      ((congrArg nerveEquiv source).trans (Equiv.apply_symm_apply _ _)) target)
  exact same.mp inv

/-- Non-instance (the first structure map is invertible, yet the object is not in `Fix_{(Fᵢ)}`):
take the family `F 0 = id`, `F (j + 1) = const 1` of `N({0 < 1})`. Its object over `0` with
structure maps `id_0` and `0 ⟶ 1` fails to be a fixed point, whence `Fix ≠ CoAlg`. Catches a definition asking for only one invertible structure map. -/
theorem fixedPoints_id_constAt_one_ne_univ : (⟨fun c => if c = 0 then 𝟙 _ else constAt 1,
    fun c d => by
      by_cases hc : c = 0 <;> by_cases hd : d = 0 <;> simp [hc, hd]⟩ :
        CommutingFamily (nerve (Fin 2))).fixedPoints.obj
      (op ⦋0⦌) ≠ Set.univ := by
  intro everything
  obtain ⟨z, outside⟩ := not_mem_fixedPoints_idConstFamily
  unfold idConstFamily at outside
  exact outside (everything ▸ Set.mem_univ z)

end CoalgebraSanity

end SSet.Endofunctor

