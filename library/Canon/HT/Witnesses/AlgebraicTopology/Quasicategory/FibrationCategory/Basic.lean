import Canon.AlgebraicTopology.Quasicategory.FibrationCategory.Basic
import Canon.AlgebraicTopology.Quasicategory.FibrationCategory.Basic.Sanity
import Mathlib.AlgebraicTopology.Quasicategory.Nerve

noncomputable section

open CategoryTheory
open Limits Simplicial Opposite SSet
open MonoidalCategory CartesianMonoidalCategory MonoidalClosed SimplicialCategory

namespace HT.Witnesses.AlgebraicTopology.Quasicategory.FibrationCategory.Basic

namespace ThinTools

universe u

/-- The `k`-th vertex of a simplex `s` of dimension `d`. -/
def vtx {X : SSet.{u}} {d : ℕ} (s : X _⦋d⦌)
    (k : Fin (d + 1)) : X _⦋0⦌ :=
  X.map (SimplexCategory.const ⦋0⦌ ⦋d⦌ k).op s

theorem vtx_app {X Y : SSet.{u}} (F : X ⟶ Y) {d : ℕ}
    (s : X _⦋d⦌) (k : Fin (d + 1)) :
    F.app _ (vtx s k) = vtx (F.app _ s) k :=
  NatTrans.naturality_apply F (SimplexCategory.const ⦋0⦌ ⦋d⦌ k).op s

theorem vtx_map {X : SSet.{u}} {c d : ℕ} (θ : ⦋c⦌ ⟶ ⦋d⦌)
    (s : X _⦋d⦌) (k : Fin (c + 1)) :
    vtx (X.map θ.op s) k = vtx s (θ.toOrderHom k) := by
  unfold vtx
  simp only [← Functor.map_comp_apply, ← op_comp, SimplexCategory.const_comp]

theorem vtx_zero {X : SSet.{u}} (v : X _⦋0⦌) (k : Fin 1) :
    vtx v k = v := by
  obtain rfl : k = 0 := Subsingleton.elim k 0
  rw [vtx, SimplexCategory.const_eq_id, op_id, Functor.map_id_apply]

/-- The constant edge sitting at the vertex `v`. -/
def degEdge {X : SSet.{u}} (v : X _⦋0⦌) : X _⦋1⦌ :=
  X.map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op v

theorem vtx_degEdge {X : SSet.{u}} (v : X _⦋0⦌) (k : Fin 2) :
    vtx (degEdge v) k = v := by
  unfold degEdge
  rw [vtx_map, vtx_zero]

theorem yonedaEquiv_symm_app_vtx {X : SSet.{u}} {d : ℕ}
    (s : X _⦋d⦌) (k : Fin (d + 1)) :
    (yonedaEquiv.symm s).app _ (stdSimplex.obj₀Equiv.symm k) = vtx s k :=
  rfl

/-- Call `S` *separated* when two maps into `S` that agree on all vertices are equal. -/
def Sep (S : SSet.{u}) : Prop :=
  ∀ ⦃X : SSet.{u}⦄ (F G : X ⟶ S),
    (∀ v : X _⦋0⦌, F.app _ v = G.app _ v) → F = G

theorem Sep.ext {S : SSet.{u}} (hS : Sep S) {d : ℕ} {s t : S _⦋d⦌}
    (hst : ∀ k, vtx s k = vtx t k) : s = t := by
  have same : yonedaEquiv.symm s = yonedaEquiv.symm t := by
    refine hS _ _ fun v => ?_
    obtain ⟨k, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective v
    exact hst k
  exact yonedaEquiv.symm.injective same

/-- Thinness of `S` with respect to a transitive relation `R` on its vertices: `S` is separated,
the endpoints of each edge are related by `R`, and any function on vertices which sends edges to
`R`-related pairs comes from a (necessarily unique) map. -/
structure Thin (S : SSet.{u}) where
  /-- The transitive relation between vertices. -/
  R : S _⦋0⦌ → S _⦋0⦌ → Prop
  sep : Sep S
  rel (s : S _⦋1⦌) : R (vtx s 0) (vtx s 1)
  trans {v w z : S _⦋0⦌} : R v w → R w z → R v z
  /-- Extension of a relation-preserving vertex function to a map. -/
  lift {X : SSet.{u}} (ψ : X _⦋0⦌ → S _⦋0⦌)
    (hψ : ∀ s : X _⦋1⦌, R (ψ (vtx s 0)) (ψ (vtx s 1))) : X ⟶ S
  lift_app {X : SSet.{u}} (ψ : X _⦋0⦌ → S _⦋0⦌)
    (hψ : ∀ s : X _⦋1⦌, R (ψ (vtx s 0)) (ψ (vtx s 1)))
    (v : X _⦋0⦌) : (lift ψ hψ).app _ v = ψ v

theorem Thin.refl {S : SSet.{u}} (H : Thin S) (v : S _⦋0⦌) :
    H.R v v := by
  have loop := H.rel (degEdge v)
  rw [vtx_degEdge, vtx_degEdge] at loop
  exact loop

theorem Thin.rel_app {X S : SSet.{u}} (H : Thin S) (F : X ⟶ S)
    (s : X _⦋1⦌) : H.R (F.app _ (vtx s 0)) (F.app _ (vtx s 1)) := by
  rw [vtx_app, vtx_app]
  exact H.rel (F.app _ s)

theorem nerve_vtx {J : Type u} [Preorder J] {d : ℕ}
    (s : (nerve J) _⦋d⦌) (k : Fin (d + 1)) :
    nerveEquiv (vtx s k) = s.obj k :=
  rfl

theorem nerve_ext {J : Type u} [Preorder J] {d : ℕ}
    {s t : (nerve J) _⦋d⦌} (hst : ∀ k, s.obj k = t.obj k) : s = t := by
  refine _root_.CategoryTheory.Functor.ext hst ?_
  intro _ _ _
  exact Subsingleton.elim _ _

/-- The `d`-simplex of the nerve obtained by applying an edgewise monotone vertex function to the
vertices of `s`. -/
def nerveLiftApp {J : Type u} [Preorder J] {X : SSet.{u}}
    (ψ : X _⦋0⦌ → J) (hψ : ∀ s : X _⦋1⦌, ψ (vtx s 0) ≤ ψ (vtx s 1))
    (d : ℕ) (s : X _⦋d⦌) : (nerve J) _⦋d⦌ :=
  Monotone.functor (f := fun i : Fin (d + 1) => ψ (vtx s i)) (fun i j hij => by
    have step := hψ (X.map (SimplexCategory.mkOfLe i j hij).op s)
    rw [vtx_map, vtx_map] at step
    exact step)

/-- Nerves of preorders are thin, the relation being the order itself. -/
def thinNerve (J : Type u) [Preorder J] :
    Thin (nerve J) where
  R v w := nerveEquiv v ≤ nerveEquiv w
  sep X F G hFG := by
    apply NatTrans.ext
    funext m
    refine ConcreteCategory.hom_ext _ _ fun s => ?_
    exact nerve_ext fun i => by
      rw [← nerve_vtx, ← nerve_vtx,
        ← vtx_app, ← vtx_app, hFG]
  rel s := leOfHom (s.map (homOfLE (Fin.zero_le 1)))
  trans hvw hwz := le_trans hvw hwz
  lift {X} ψ hψ :=
    { app m := ↾fun s => nerveLiftApp (fun v => nerveEquiv (ψ v)) hψ m.unop.len s
      naturality := by
        rintro ⟨⟨c⟩⟩ ⟨⟨d⟩⟩ θ
        refine ConcreteCategory.hom_ext _ _ fun s => ?_
        exact nerve_ext fun i => by
          change nerveEquiv (ψ (vtx (X.map θ.unop.op s) i)) = nerveEquiv (ψ (vtx s _))
          rw [vtx_map]
          rfl }
  lift_app ψ hψ v := by
    refine nerveEquiv.injective ?_
    change nerveEquiv (ψ (vtx v 0)) = _
    rw [vtx_zero]

/-- The unique vertex of the point `Δ[0]`. -/
abbrev pt :
    (Δ[0] : SSet.{u}) _⦋0⦌ :=
  stdSimplex.obj₀Equiv.symm 0

theorem eq_pt (v : (Δ[0] : SSet.{u}) _⦋0⦌) : v = pt :=
  stdSimplex.obj₀Equiv.injective (Subsingleton.elim (α := Fin 1) _ _)

theorem comp_app_apply {X Y Z : SSet.{u}} (F : X ⟶ Y) (G : Y ⟶ Z)
    {m : SimplexCategoryᵒᵖ} (s : X.obj m) :
    (F ≫ G).app _ s = G.app _ (F.app _ s) :=
  rfl

theorem const_app_zero {A B : SSet.{u}} (w : B _⦋0⦌) (v : A _⦋0⦌) :
    (const w : A ⟶ B).app _ v = w :=
  vtx_zero w 0

theorem yonedaEquiv_symm_app_zero {X : SSet.{u}} (v : X _⦋0⦌)
    (o : (Δ[0] : SSet.{u}) _⦋0⦌) : (yonedaEquiv.symm v).app _ o = v := by
  obtain rfl := eq_pt o
  exact (yonedaEquiv_symm_app_vtx v 0).trans (vtx_zero v 0)

theorem yonedaEquiv_symm_comp' {X Y : SSet.{u}} {d : ℕ}
    (s : X _⦋d⦌) (F : X ⟶ Y) :
    yonedaEquiv.symm s ≫ F = yonedaEquiv.symm (F.app _ s) := by
  refine yonedaEquiv.injective ?_
  rw [yonedaEquiv_comp, Equiv.apply_symm_apply, Equiv.apply_symm_apply]

/-- The point `Δ[0]` is thin for the total relation. -/
def thinPoint :
    Thin (Δ[0] : SSet.{u}) where
  R _ _ := True
  sep _ F G _ := stdSimplex.isTerminalObj₀.hom_ext F G
  rel _ := trivial
  trans _ _ := trivial
  lift {X} _ _ := stdSimplex.isTerminalObj₀.from X
  lift_app _ _ _ := Eq.trans (eq_pt _) (Eq.symm (eq_pt _))

theorem pullback_cond_app {A B C : SSet.{u}} (F : A ⟶ C) (G : B ⟶ C)
    {m : SimplexCategoryᵒᵖ} (s : (pullback F G).obj m) :
    F.app _ ((pullback.fst F G).app _ s) = G.app _ ((pullback.snd F G).app _ s) := by
  have square := NatTrans.congr_app (pullback.condition (f := F) (g := G)) m
  exact ConcreteCategory.congr_hom square s

theorem pullback_ext' {A B C : SSet.{u}} {F : A ⟶ C} {G : B ⟶ C}
    {d : ℕ} {s t : (pullback F G) _⦋d⦌}
    (hl : (pullback.fst F G).app _ s = (pullback.fst F G).app _ t)
    (hr : (pullback.snd F G).app _ s = (pullback.snd F G).app _ t) : s = t := by
  refine yonedaEquiv.symm.injective (pullback.hom_ext ?_ ?_)
  · rw [yonedaEquiv_symm_comp', yonedaEquiv_symm_comp', hl]
  · rw [yonedaEquiv_symm_comp', yonedaEquiv_symm_comp', hr]

/-- Two vertices with the same image in the base give a vertex of the pullback. -/
def pullbackVertex {A B C : SSet.{u}} {F : A ⟶ C} {G : B ⟶ C}
    (v : A _⦋0⦌) (w : B _⦋0⦌) (hvw : F.app _ v = G.app _ w) :
    (pullback F G) _⦋0⦌ :=
  yonedaEquiv
    (pullback.lift (yonedaEquiv.symm v) (yonedaEquiv.symm w)
      (by rw [yonedaEquiv_symm_comp', yonedaEquiv_symm_comp', hvw]))

theorem pullbackVertex_fst {A B C : SSet.{u}} {F : A ⟶ C} {G : B ⟶ C}
    (v : A _⦋0⦌) (w : B _⦋0⦌) (hvw : F.app _ v = G.app _ w) :
    (pullback.fst F G).app _ (pullbackVertex v w hvw) = v := by
  unfold pullbackVertex
  rw [← yonedaEquiv_comp, pullback.lift_fst, Equiv.apply_symm_apply]

theorem pullbackVertex_snd {A B C : SSet.{u}} {F : A ⟶ C} {G : B ⟶ C}
    (v : A _⦋0⦌) (w : B _⦋0⦌) (hvw : F.app _ v = G.app _ w) :
    (pullback.snd F G).app _ (pullbackVertex v w hvw) = w := by
  unfold pullbackVertex
  rw [← yonedaEquiv_comp, pullback.lift_snd, Equiv.apply_symm_apply]

/-- Thinness passes to a pullback of two thin simplicial sets as soon as the base is separated;
the relation is the componentwise one. -/
def thinPullback {A B C : SSet.{u}} (F : A ⟶ C) (G : B ⟶ C)
    (HA : Thin A) (HB : Thin B) (hC : Sep C) :
    Thin (pullback F G) where
  R s t :=
    HA.R ((pullback.fst F G).app _ s) ((pullback.fst F G).app _ t) ∧
      HB.R ((pullback.snd F G).app _ s) ((pullback.snd F G).app _ t)
  sep X a b hab := by
    refine pullback.hom_ext (HA.sep _ _ fun v => ?_) (HB.sep _ _ fun v => ?_)
    · simp only [comp_app_apply, hab]
    · simp only [comp_app_apply, hab]
  rel s := ⟨HA.rel_app (pullback.fst F G) s, HB.rel_app (pullback.snd F G) s⟩
  trans hst htr := ⟨HA.trans hst.1 htr.1, HB.trans hst.2 htr.2⟩
  lift ψ hψ := pullback.lift (HA.lift (fun v => (pullback.fst F G).app _ (ψ v)) fun s => (hψ s).1)
    (HB.lift (fun v => (pullback.snd F G).app _ (ψ v)) fun s => (hψ s).2)
    (hC _ _ fun v => by simp only [comp_app_apply, HA.lift_app, HB.lift_app, pullback_cond_app])
  lift_app ψ hψ v := by
    refine pullback_ext' ?_ ?_
    · rw [← comp_app_apply, pullback.lift_fst, HA.lift_app]
    · rw [← comp_app_apply, pullback.lift_snd, HB.lift_app]

theorem sep_tensor {A B : SSet.{u}} (hA : Sep A) (hB : Sep B) : Sep (A ⊗ B) := by
  intro X F G hFG
  refine CartesianMonoidalCategory.hom_ext _ _ (hA _ _ fun v => ?_) (hB _ _ fun v => ?_)
  · simp only [comp_app_apply, hFG]
  · simp only [comp_app_apply, hFG]

/-- The simplex of `L ⊗ X` with components `l` and `s`. -/
abbrev pair {L X : SSet.{u}} {d : ℕ} (l : L _⦋d⦌) (s : X _⦋d⦌) :
    (L ⊗ X) _⦋d⦌ :=
  (l, s)

theorem vtx_pair {L X : SSet.{u}} {d : ℕ} (l : L _⦋d⦌) (s : X _⦋d⦌)
    (i : Fin (d + 1)) : vtx (pair l s) i = pair (vtx l i) (vtx s i) :=
  rfl

theorem whiskerLeft_app_pair {L X Y : SSet.{u}} (G : X ⟶ Y) {d : ℕ}
    (l : L _⦋d⦌) (s : X _⦋d⦌) :
    (L ◁ G).app _ (pair l s) = pair l (G.app _ s) :=
  rfl

/-- Data exhibiting `W` as an exponential `S^L`: maps into `W` correspond naturally to maps
`L ⊗ - ⟶ S`. -/
structure ExpData (W L S : SSet.{u}) where
  /-- The bijection between maps and their transposes. -/
  Φ {X : SSet.{u}} : (X ⟶ W) ≃ (L ⊗ X ⟶ S)
  nat {X Z : SSet.{u}} (G : X ⟶ Z) (F : Z ⟶ W) :
    Φ (G ≫ F) = L ◁ G ≫ Φ F

namespace ExpData

variable {W L S : SSet.{u}} (D : ExpData W L S)

/-- The value at a vertex `l` of `L` of a vertex `w` of `S^L`. -/
def ev (l : L _⦋0⦌) (w : W _⦋0⦌) : S _⦋0⦌ :=
  (D.Φ (yonedaEquiv.symm w)).app _ (pair l pt)

theorem Φ_app {X : SSet.{u}} (F : X ⟶ W) (l : L _⦋0⦌) (v : X _⦋0⦌) :
    (D.Φ F).app _ (pair l v) = D.ev l (F.app _ v) := by
  have hv := yonedaEquiv_symm_comp' v F
  rw [ev, ← hv, D.nat, comp_app_apply, whiskerLeft_app_pair, yonedaEquiv_symm_app_zero]

theorem ext₀ (hS : Sep S) {w z : W _⦋0⦌}
    (hwz : ∀ l, D.ev l w = D.ev l z) : w = z := by
  have same : D.Φ (yonedaEquiv.symm w) = D.Φ (yonedaEquiv.symm z) := by
    refine hS _ _ fun s => ?_
    rw [show s = pair s.1 s.2 from rfl, D.Φ_app, D.Φ_app,
      yonedaEquiv_symm_app_zero, yonedaEquiv_symm_app_zero, hwz]
  exact yonedaEquiv.symm.injective (D.Φ.injective same)

theorem rel_ev (H : Thin S) (w : W _⦋0⦌) (s : L _⦋1⦌) :
    H.R (D.ev (vtx s 0) w) (D.ev (vtx s 1) w) := by
  have step := H.rel_app (D.Φ (yonedaEquiv.symm w)) (pair s (degEdge pt))
  rw [vtx_pair, vtx_pair, vtx_degEdge, vtx_degEdge] at step
  exact step

/-- If `S` is thin then so is `S^L`, two vertices being related when all their values are. -/
def thin (H : Thin S) :
    Thin W where
  R w z := ∀ l, H.R (D.ev l w) (D.ev l z)
  sep X F G hFG := by
    refine D.Φ.injective (H.sep _ _ fun s => ?_)
    rw [show s = pair s.1 s.2 from rfl, D.Φ_app, D.Φ_app, hFG]
  rel s l := by
    have step := H.rel_app (D.Φ (𝟙 W)) (pair (degEdge l) s)
    rw [vtx_pair, vtx_pair, vtx_degEdge, vtx_degEdge, D.Φ_app, D.Φ_app] at step
    exact step
  trans hvw hwz l := H.trans (hvw l) (hwz l)
  lift {X} ψ hψ := D.Φ.symm (H.lift (fun r : (L ⊗ X) _⦋0⦌ => D.ev r.1 (ψ r.2)) fun s =>
    H.trans (hψ s.2 (vtx s.1 0)) (D.rel_ev H (ψ (vtx s.2 1)) s.1))
  lift_app ψ hψ v := by
    refine D.ext₀ H.sep fun l => ?_
    rw [← D.Φ_app, Equiv.apply_symm_apply, H.lift_app]

/-- A map `L ⟶ S`, regarded as a vertex of `S^L`. -/
def vert (G : L ⟶ S) : W _⦋0⦌ :=
  yonedaEquiv (D.Φ.symm (fst L Δ[0] ≫ G))

theorem ev_vert (G : L ⟶ S) (l : L _⦋0⦌) :
    D.ev l (D.vert G) = G.app _ l := by
  unfold ev vert
  rw [Equiv.symm_apply_apply, Equiv.apply_symm_apply]
  rfl

end ExpData

/-- The internal hom `ihom L S` has the universal property of `S^L`. -/
def expIhom (L S : SSet.{u}) :
    ExpData ((ihom L).obj S) L S where
  Φ := Equiv.mk uncurry curry curry_uncurry uncurry_curry
  nat G F := uncurry_natural_left G F

/-- The simplicial hom `sHom L S` has the universal property of `S^L`. -/
def expSHom (L S : SSet.{u}) :
    ExpData (sHom L S) L S where
  Φ {X} := (Functor.functorHomEquiv L S X).trans (Functor.homObjEquiv L S X)
  nat _ _ := rfl

theorem expIhom_ev {L S : SSet.{u}} (l : L _⦋0⦌)
    (w : ((ihom L).obj S) _⦋0⦌) :
    (expIhom L S).ev l w = ((ihom.ev L).app S).app _ (pair l w) := by
  unfold ExpData.ev
  change (uncurry (yonedaEquiv.symm w)).app _ (pair l pt) = _
  rw [uncurry_eq, comp_app_apply,
    whiskerLeft_app_pair, yonedaEquiv_symm_app_zero]

theorem lift_const_ev_app {L S : SSet.{u}} (l : L _⦋0⦌)
    (w : ((ihom L).obj S) _⦋0⦌) :
    (lift (const l) (𝟙 _) ≫ (ihom.ev L).app S).app _ w = (expIhom L S).ev l w := by
  rw [expIhom_ev]
  change ((ihom.ev L).app S).app _ (pair ((const l).app _ w) w) = _
  rw [const_app_zero]

/-- For related vertices `v` and `w` of a thin simplicial set, the edge from `v` to `w`. -/
def edgeMap {S : SSet.{u}} (H : Thin S) {v w : S _⦋0⦌}
    (hvw : H.R v w) : Δ[1] ⟶ S :=
  H.lift (fun o => if stdSimplex.obj₀Equiv o = 0 then v else w) fun s => by
    have mono : stdSimplex.obj₀Equiv (vtx s 0) ≤ stdSimplex.obj₀Equiv (vtx s 1) :=
      stdSimplex.monotone_apply s (Fin.zero_le 1)
    generalize stdSimplex.obj₀Equiv (vtx s 0) = i at *
    generalize stdSimplex.obj₀Equiv (vtx s 1) = j at *
    fin_cases i <;> fin_cases j <;> simp_all [H.refl]

theorem edgeMap_zero {S : SSet.{u}} (H : Thin S) {v w : S _⦋0⦌}
    (hvw : H.R v w) :
    (edgeMap H hvw).app _ (stdSimplex.obj₀Equiv.symm 0) = v := by
  rw [edgeMap, H.lift_app]
  exact if_pos (Equiv.apply_symm_apply _ _)

theorem edgeMap_one {S : SSet.{u}} (H : Thin S) {v w : S _⦋0⦌}
    (hvw : H.R v w) :
    (edgeMap H hvw).app _ (stdSimplex.obj₀Equiv.symm 1) = w := by
  unfold edgeMap
  rw [H.lift_app]
  simp only [Equiv.apply_symm_apply]
  rfl

/-- In a thin simplicial set, a vertex that is related to every vertex is initial. -/
theorem isHomInitial_of_thin {S : SSet.{u}} (H : Thin S) (v : S _⦋0⦌)
    (hv : ∀ w, H.R v w) : IsHomInitial S v := fun w => by
  let D := expIhom Δ[1] S
  let bdry : (ihom Δ[1]).obj S ⟶ S ⊗ S :=
    lift
      (lift (const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 _) ≫
        (ihom.ev Δ[1]).app S)
      (lift (const (stdSimplex.obj₀Equiv.symm 1)) (𝟙 _) ≫
        (ihom.ev Δ[1]).app S)
  let vw : Δ[0] ⟶ S ⊗ S := lift (const v) (const w)
  change trivialFibrations (toUnit (pullback bdry vw))
  -- The two legs of the cospan on vertices.
  have bdry_app (g : ((ihom Δ[1]).obj S) _⦋0⦌) :
      bdry.app _ g = pair (D.ev (stdSimplex.obj₀Equiv.symm 0) g)
        (D.ev (stdSimplex.obj₀Equiv.symm 1) g) :=
    Prod.ext (lift_const_ev_app _ g)
      (lift_const_ev_app _ g)
  have vw_app (o : (Δ[0] : SSet.{u}) _⦋0⦌) : vw.app _ o = pair v w := by
    have value (r : S _⦋0⦌) : (const r : Δ[0] ⟶ S).app _ o = r := const_app_zero _ _
    exact Prod.ext (value v) (value w)
  -- Vertices of the fibre are edges from `v` to `w`.
  have fibre (s : (pullback bdry vw) _⦋0⦌) :
      D.ev (stdSimplex.obj₀Equiv.symm 0) ((pullback.fst bdry vw).app _ s) = v ∧
        D.ev (stdSimplex.obj₀Equiv.symm 1) ((pullback.fst bdry vw).app _ s) = w := by
    have square := pullback_cond_app bdry vw s
    rw [bdry_app, vw_app] at square
    exact ⟨congrArg Prod.fst square, congrArg Prod.snd square⟩
  have atMostOne (s t : (pullback bdry vw) _⦋0⦌) : s = t := by
    refine pullback_ext' (D.ext₀ H.sep fun l => ?_) ((eq_pt _).trans (eq_pt _).symm)
    obtain ⟨j, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective l
    fin_cases j
    · exact (fibre s).1.trans (fibre t).1.symm
    · exact (fibre s).2.trans (fibre t).2.symm
  -- The relation between `v` and `w` provides one.
  let edge : (pullback bdry vw) _⦋0⦌ :=
    pullbackVertex (D.vert (edgeMap H (hv w))) pt (by
      rw [bdry_app, vw_app, D.ev_vert, D.ev_vert, edgeMap_zero, edgeMap_one])
  have HP : Thin (pullback bdry vw) :=
    thinPullback _ _ (D.thin H) thinPoint (sep_tensor H.sep H.sep)
  have iso : IsIso (toUnit (pullback bdry vw)) := by
    refine ⟨⟨HP.lift (fun _ => edge) fun _ => HP.refl _, ?_, ?_⟩⟩
    · exact HP.sep _ _ fun _ => atMostOne _ _
    · exact CartesianMonoidalCategory.isTerminalTensorUnit.hom_ext _ _
  refine MorphismProperty.rlp_of_isIso _ _

theorem ExpData.ev_symm_app {W L S X : SSet.{u}} (D : ExpData W L S)
    (F : L ⊗ X ⟶ S) (l : L _⦋0⦌) (v : X _⦋0⦌) :
    D.ev l ((D.Φ.symm F).app _ v) = F.app _ (pair l v) := by
  rw [← D.Φ_app, Equiv.apply_symm_apply]

theorem expIhom_ev_map {L S S' : SSet.{u}} (F : S ⟶ S') (l : L _⦋0⦌)
    (w : ((ihom L).obj S) _⦋0⦌) :
    (expIhom L S').ev l (((ihom L).map F).app _ w) = F.app _ ((expIhom L S).ev l w) := by
  rw [expIhom_ev, expIhom_ev]
  refine ConcreteCategory.congr_hom
    (NatTrans.congr_app (ihom.ev_naturality L F) _) (@pair L ((ihom L).obj S) 0 l w)

theorem evS_evVertex (S : SSet.{u}) (i : Fin 2) (s : (sHom Δ[1] S) _⦋0⦌) :
    (expSHom Δ[0] S).ev pt ((S.evVertex i).app _ s) =
      (expSHom Δ[1] S).ev (stdSimplex.obj₀Equiv.symm i) s := by
  have reduce : (expSHom Δ[0] S).ev pt ((S.evVertex i).app _ s) =
      (expSHom Δ[1] S).ev
        ((const (stdSimplex.obj₀Equiv.symm i) : Δ[0] ⟶ Δ[1]).app _ pt) s := rfl
  rw [reduce, const_app_zero]

theorem evS_toE (S : SSet.{u}) (v : S _⦋0⦌) :
    (expSHom Δ[0] S).ev pt (S.toEHomStdSimplexZero.app _ v) = v := by
  obtain ⟨θ, hθ⟩ : ∃ θ : op ⦋0⦌ ⟶ op ⦋0⦌,
      (expSHom Δ[0] S).ev pt (S.toEHomStdSimplexZero.app _ v) = S.map θ v := ⟨_, rfl⟩
  have θ_id : θ = 𝟙 _ := Quiver.Hom.unop_inj (Subsingleton.elim _ _)
  rw [hθ, θ_id, Functor.map_id_apply]

section Cocone

variable {L S : SSet.{u}} (φ : L ⟶ S)

theorem cocone_leg (c : (coconeSpace φ) _⦋0⦌) (l : L _⦋0⦌) :
    (expSHom Δ[1] S).ev (stdSimplex.obj₀Equiv.symm 0) ((expIhom L _).ev l (coconeLegs c)) =
        φ.app _ l ∧
      (expSHom Δ[1] S).ev (stdSimplex.obj₀Equiv.symm 1) ((expIhom L _).ev l (coconeLegs c)) =
        coconeApex c := by
  have square := pullback_cond_app _ _ c
  constructor
  · have start : ((ihom L).map (S.evVertex 0)).app _ (coconeLegs c) =
        (const (diagramVertex (φ ≫ S.toEHomStdSimplexZero))).app _ (coconeApex c) :=
      congrArg Prod.fst square
    have dgm : diagramVertex (φ ≫ S.toEHomStdSimplexZero) =
        (expIhom L (sHom Δ[0] S)).vert (φ ≫ S.toEHomStdSimplexZero) := rfl
    have start_l := congrArg (fun w => (expSHom Δ[0] S).ev pt ((expIhom L _).ev l w)) start
    dsimp only at start_l
    rw [expIhom_ev_map, evS_evVertex, const_app_zero, dgm, ExpData.ev_vert,
      comp_app_apply, evS_toE] at start_l
    exact start_l
  · have stop : ((ihom L).map (S.evVertex 1)).app _ (coconeLegs c) =
        ((expIhom L (sHom Δ[0] S)).Φ.symm (snd L S ≫ S.toEHomStdSimplexZero)).app _
          (coconeApex c) :=
      congrArg Prod.snd square
    have stop_l := congrArg (fun w => (expSHom Δ[0] S).ev pt ((expIhom L _).ev l w)) stop
    dsimp only at stop_l
    rw [expIhom_ev_map, evS_evVertex, ExpData.ev_symm_app, comp_app_apply] at stop_l
    exact stop_l.trans (evS_toE S _)

/-- The space of cocones under a diagram in a thin simplicial set is thin. -/
def thinCocone (H : Thin S) :
    Thin (coconeSpace φ) :=
  thinPullback _ _
    ((expIhom L _).thin ((expSHom Δ[1] S).thin H)) H
    (sep_tensor
      ((expIhom L _).thin ((expSHom Δ[0] S).thin H)).sep
      ((expIhom L _).thin ((expSHom Δ[0] S).thin H)).sep)

/-- Over a thin simplicial set, a relation between apexes gives one between the cocones. -/
theorem thinCocone_rel (H : Thin S) (c d : (coconeSpace φ) _⦋0⦌)
    (hcd : H.R (coconeApex c) (coconeApex d)) : (thinCocone φ H).R c d := by
  refine ⟨fun l o => ?_, hcd⟩
  obtain ⟨j, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective o
  change H.R ((expSHom Δ[1] S).ev _ ((expIhom L _).ev l (coconeLegs c)))
    ((expSHom Δ[1] S).ev _ ((expIhom L _).ev l (coconeLegs d)))
  have hc := cocone_leg φ c l
  have hd := cocone_leg φ d l
  have two : j = 0 ∨ j = 1 := by fin_cases j <;> simp
  rcases two with rfl | rfl
  · rw [hc.1, hd.1]
    exact H.refl _
  · rw [hc.2, hd.2]
    exact hcd

/-- Over a thin simplicial set, a cocone whose apex is related to all other apexes is a
colimit. -/
theorem isColimitCocone_of_thin (H : Thin S) (c : (coconeSpace φ) _⦋0⦌)
    (hc : ∀ d : (coconeSpace φ) _⦋0⦌, H.R (coconeApex c) (coconeApex d)) :
    IsColimitCocone c := by
  refine isHomInitial_of_thin (thinCocone φ H) c ?_
  intro d
  exact thinCocone_rel φ H c d (hc d)

/-- The map out of `L` whose value at `l` is the edge from `φ l` to `w`. -/
def coconeLegsHom (H : Thin S) (w : S _⦋0⦌)
    (hw : ∀ l : L _⦋0⦌, H.R (φ.app _ l) w) : L ⟶ sHom Δ[1] S :=
  ((expSHom Δ[1] S).thin H).lift (fun l => (expSHom Δ[1] S).vert (edgeMap H (hw l)))
    fun s o => by
      obtain ⟨j, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective o
      have two : j = 0 ∨ j = 1 := by fin_cases j <;> simp
      rcases two with rfl | rfl
      · rw [ExpData.ev_vert, ExpData.ev_vert, edgeMap_zero, edgeMap_zero]
        exact H.rel_app φ s
      · rw [ExpData.ev_vert, ExpData.ev_vert, edgeMap_one, edgeMap_one]
        exact H.refl w

theorem coconeLegsHom_ev (H : Thin S) (w : S _⦋0⦌)
    (hw : ∀ l : L _⦋0⦌, H.R (φ.app _ l) w) (l : L _⦋0⦌) (j : Fin 2) :
    (expSHom Δ[1] S).ev (stdSimplex.obj₀Equiv.symm j)
        ((expIhom L _).ev l ((expIhom L _).vert (coconeLegsHom φ H w hw))) =
      if j = 0 then φ.app _ l else w := by
  rw [ExpData.ev_vert]
  rw [coconeLegsHom]
  erw [Thin.lift_app]
  rw [ExpData.ev_vert]
  have two : j = 0 ∨ j = 1 := by fin_cases j <;> simp
  rcases two with rfl | rfl
  · rw [edgeMap_zero]
    rfl
  · rw [edgeMap_one]
    rfl

theorem mkCocone_cond (H : Thin S) (w : S _⦋0⦌)
    (hw : ∀ l : L _⦋0⦌, H.R (φ.app _ l) w) :
    (lift ((ihom L).map (S.evVertex 0)) ((ihom L).map (S.evVertex 1))).app _
        ((expIhom L _).vert (coconeLegsHom φ H w hw)) =
      (lift (const (diagramVertex (φ ≫ S.toEHomStdSimplexZero)))
        (curry (snd L S ≫ S.toEHomStdSimplexZero))).app _ w := by
  have dgm : diagramVertex (φ ≫ S.toEHomStdSimplexZero) =
      (expIhom L (sHom Δ[0] S)).vert (φ ≫ S.toEHomStdSimplexZero) := rfl
  refine Prod.ext ?_ ?_
  -- Restricting the legs to their sources gives back the diagram.
  · change ((ihom L).map (S.evVertex 0)).app _
        ((expIhom L _).vert (coconeLegsHom φ H w hw)) =
      (const (diagramVertex (φ ≫ S.toEHomStdSimplexZero))).app _ w
    refine (expIhom L _).ext₀ ((expSHom Δ[0] S).thin H).sep fun l =>
      (expSHom Δ[0] S).ext₀ H.sep fun o => ?_
    rw [eq_pt o, expIhom_ev_map, evS_evVertex, coconeLegsHom_ev,
      const_app_zero, dgm, ExpData.ev_vert, comp_app_apply, evS_toE]
    rfl
  -- Restricting them to their targets gives the constant family at `w`.
  · change ((ihom L).map (S.evVertex 1)).app _
        ((expIhom L _).vert (coconeLegsHom φ H w hw)) =
      ((expIhom L (sHom Δ[0] S)).Φ.symm (snd L S ≫ S.toEHomStdSimplexZero)).app _ w
    refine (expIhom L _).ext₀ ((expSHom Δ[0] S).thin H).sep fun l =>
      (expSHom Δ[0] S).ext₀ H.sep fun o => ?_
    rw [eq_pt o, expIhom_ev_map, evS_evVertex, coconeLegsHom_ev,
      ExpData.ev_symm_app, comp_app_apply, evS_toE]
    rfl

/-- The cocone with apex `w` under a diagram in a thin simplicial set, where every `φ l` is
related to `w`. -/
def mkCocone (H : Thin S) (w : S _⦋0⦌)
    (hw : ∀ l : L _⦋0⦌, H.R (φ.app _ l) w) : (coconeSpace φ) _⦋0⦌ :=
  pullbackVertex ((expIhom L _).vert (coconeLegsHom φ H w hw)) w
    (mkCocone_cond φ H w hw)

theorem coconeApex_mkCocone (H : Thin S) (w : S _⦋0⦌)
    (hw : ∀ l : L _⦋0⦌, H.R (φ.app _ l) w) : coconeApex (mkCocone φ H w hw) = w :=
  pullbackVertex_snd _ _ _

end Cocone

theorem vtx_yonedaEquiv {X : SSet.{u}} {d : ℕ} (F : Δ[d] ⟶ X)
    (k : Fin (d + 1)) :
    vtx (yonedaEquiv F) k = F.app _ (stdSimplex.obj₀Equiv.symm k) := by
  rw [← yonedaEquiv_symm_app_vtx, Equiv.symm_apply_apply]

/-- Vertex `0` of an edge is its source, that is, its face `δ 1`. -/
theorem δ_one_eq_vtx {X : SSet.{u}} (s : X _⦋1⦌) :
    X.δ 1 s = vtx s 0 := by
  change X.map (SimplexCategory.δ 1).op s = _
  rw [SimplexCategory.δ_one_eq_const]
  rfl

/-- Vertex `1` of an edge is its target, that is, its face `δ 0`. -/
theorem δ_zero_eq_vtx {X : SSet.{u}} (s : X _⦋1⦌) :
    X.δ 0 s = vtx s 1 := by
  change X.map (SimplexCategory.δ 0).op s = _
  rw [SimplexCategory.δ_zero_eq_const]
  rfl

/-- The apex of a cocone in a thin simplicial set has every vertex of the diagram
related to it. -/
theorem rel_coconeApex {L S : SSet.{u}} {p : L ⟶ S} (H : Thin S)
    (c : (coconeSpace p) _⦋0⦌) (l : L _⦋0⦌) :
    H.R (p.app _ l) (coconeApex c) := by
  obtain ⟨start, stop⟩ := cocone_leg p c l
  have step := ExpData.rel_ev (expSHom Δ[1] S) H ((expIhom L _).ev l (coconeLegs c))
    (yonedaEquiv (𝟙 Δ[1]))
  rw [vtx_yonedaEquiv, vtx_yonedaEquiv] at step
  erw [start, stop] at step
  exact step

theorem Thin.rel_map {A B : SSet.{u}} (HA : Thin A) (HB : Thin B)
    (F : A ⟶ B) {v w : A _⦋0⦌} (hvw : HA.R v w) :
    HB.R (F.app _ v) (F.app _ w) := by
  have step := HB.rel_app F (yonedaEquiv (edgeMap HA hvw))
  rw [vtx_yonedaEquiv, vtx_yonedaEquiv, edgeMap_zero, edgeMap_one] at step
  exact step

/-- In a thin simplicial set, a vertex to which every vertex is related is final. -/
theorem isHomTerminal_of_thin {S : SSet.{u}} (H : Thin S) (w : S _⦋0⦌)
    (hw : ∀ v, H.R v w) : IsHomTerminal S w := fun v => by
  let D := expIhom Δ[1] S
  let bdry : (ihom Δ[1]).obj S ⟶ S ⊗ S :=
    lift
      (lift (const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 _) ≫
        (ihom.ev Δ[1]).app S)
      (lift (const (stdSimplex.obj₀Equiv.symm 1)) (𝟙 _) ≫
        (ihom.ev Δ[1]).app S)
  let vw : Δ[0] ⟶ S ⊗ S := lift (const v) (const w)
  change trivialFibrations (toUnit (pullback bdry vw))
  -- The two legs of the cospan on vertices.
  have bdry_app (g : ((ihom Δ[1]).obj S) _⦋0⦌) :
      bdry.app _ g = pair (D.ev (stdSimplex.obj₀Equiv.symm 0) g)
        (D.ev (stdSimplex.obj₀Equiv.symm 1) g) :=
    Prod.ext (lift_const_ev_app _ g)
      (lift_const_ev_app _ g)
  have vw_app (o : (Δ[0] : SSet.{u}) _⦋0⦌) : vw.app _ o = pair v w := by
    have value (r : S _⦋0⦌) : (const r : Δ[0] ⟶ S).app _ o = r := const_app_zero _ _
    exact Prod.ext (value v) (value w)
  -- A vertex of the fibre is determined by its endpoints `v` and `w`.
  have fibre (s : (pullback bdry vw) _⦋0⦌) :
      D.ev (stdSimplex.obj₀Equiv.symm 0) ((pullback.fst bdry vw).app _ s) = v ∧
        D.ev (stdSimplex.obj₀Equiv.symm 1) ((pullback.fst bdry vw).app _ s) = w := by
    have square := pullback_cond_app bdry vw s
    rw [bdry_app, vw_app] at square
    exact ⟨congrArg Prod.fst square, congrArg Prod.snd square⟩
  have atMostOne (s t : (pullback bdry vw) _⦋0⦌) : s = t := by
    refine pullback_ext' (D.ext₀ H.sep fun l => ?_) ((eq_pt _).trans (eq_pt _).symm)
    obtain ⟨j, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective l
    fin_cases j
    · exact (fibre s).1.trans (fibre t).1.symm
    · exact (fibre s).2.trans (fibre t).2.symm
  -- The relation between `v` and `w` provides one.
  let edge : (pullback bdry vw) _⦋0⦌ :=
    pullbackVertex (D.vert (edgeMap H (hw v))) pt (by
      rw [bdry_app, vw_app, D.ev_vert, D.ev_vert, edgeMap_zero, edgeMap_one])
  have HP : Thin (pullback bdry vw) :=
    thinPullback _ _ (D.thin H) thinPoint (sep_tensor H.sep H.sep)
  have iso : IsIso (toUnit (pullback bdry vw)) := by
    refine ⟨⟨HP.lift (fun _ => edge) fun _ => HP.refl _, ?_, ?_⟩⟩
    · exact HP.sep _ _ fun _ => atMostOne _ _
    · exact CartesianMonoidalCategory.isTerminalTensorUnit.hom_ext _ _
  refine MorphismProperty.rlp_of_isIso _ _

section Cone

variable {K X : SSet.{u}}
variable (p : K ⟶ X)

variable {L S : SSet.{u}} (φ : L ⟶ S)

theorem cone_leg (c : (coneSpace φ) _⦋0⦌) (l : L _⦋0⦌) :
    (expSHom Δ[1] S).ev (stdSimplex.obj₀Equiv.symm 0)
        ((expIhom L _).ev l (coneLegs c)) = coneApex c ∧
      (expSHom Δ[1] S).ev (stdSimplex.obj₀Equiv.symm 1)
        ((expIhom L _).ev l (coneLegs c)) = φ.app _ l := by
  have square := pullback_cond_app _ _ c
  have dgm : diagramVertex (φ ≫ S.toEHomStdSimplexZero) =
      (expIhom L (sHom Δ[0] S)).vert (φ ≫ S.toEHomStdSimplexZero) := rfl
  refine ⟨?_, ?_⟩
  -- Every leg starts at the apex.
  · have start : ((ihom L).map (S.evVertex 0)).app _ (coneLegs c) =
        ((expIhom L (sHom Δ[0] S)).Φ.symm (snd L S ≫ S.toEHomStdSimplexZero)).app _
          (coneApex c) :=
      congrArg Prod.fst square
    have start_l := congrArg (fun w => (expSHom Δ[0] S).ev pt ((expIhom L _).ev l w)) start
    dsimp only at start_l
    rw [expIhom_ev_map, evS_evVertex, ExpData.ev_symm_app, comp_app_apply] at start_l
    exact start_l.trans (evS_toE S _)
  -- The leg at `l` stops at the value of the diagram there.
  · have stop : ((ihom L).map (S.evVertex 1)).app _ (coneLegs c) =
        (const (diagramVertex (φ ≫ S.toEHomStdSimplexZero))).app _ (coneApex c) :=
      congrArg Prod.snd square
    have stop_l := congrArg (fun w => (expSHom Δ[0] S).ev pt ((expIhom L _).ev l w)) stop
    dsimp only at stop_l
    rw [expIhom_ev_map, evS_evVertex, const_app_zero, dgm, ExpData.ev_vert,
      comp_app_apply, evS_toE] at stop_l
    exact stop_l

/-- The space of cones over a diagram in a thin simplicial set is thin. -/
def thinCone (H : Thin S) :
    Thin (coneSpace φ) :=
  thinPullback _ _
    ((expIhom L _).thin ((expSHom Δ[1] S).thin H)) H
    (sep_tensor
      ((expIhom L _).thin ((expSHom Δ[0] S).thin H)).sep
      ((expIhom L _).thin ((expSHom Δ[0] S).thin H)).sep)

/-- In the thin case, cones are related as soon as their apexes are. -/
theorem thinCone_rel (H : Thin S) (c d : (coneSpace φ) _⦋0⦌)
    (hcd : H.R (coneApex c) (coneApex d)) : (thinCone φ H).R c d := by
  refine ⟨fun l o => ?_, hcd⟩
  obtain ⟨j, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective o
  change H.R ((expSHom Δ[1] S).ev _ ((expIhom L _).ev l (coneLegs c)))
    ((expSHom Δ[1] S).ev _ ((expIhom L _).ev l (coneLegs d)))
  have hc := cone_leg φ c l
  have hd := cone_leg φ d l
  have two : j = 0 ∨ j = 1 := by fin_cases j <;> simp
  rcases two with rfl | rfl
  · rw [hc.1, hd.1]
    exact hcd
  · rw [hc.2, hd.2]
    exact H.refl _

/-- Over a thin simplicial set, a cone is a limit if the apex of every other cone is related to
its apex. -/
theorem isLimitCone_of_thin (H : Thin S) (c : (coneSpace φ) _⦋0⦌)
    (hc : ∀ d : (coneSpace φ) _⦋0⦌, H.R (coneApex d) (coneApex c)) :
    IsLimitCone c :=
  isHomTerminal_of_thin (thinCone φ H) c fun d => thinCone_rel φ H d c (hc d)

/-- The map out of `L` whose value at `l` is the edge from `w` to `φ l`. -/
def coneLegsHom (H : Thin S) (w : S _⦋0⦌)
    (hw : ∀ l : L _⦋0⦌, H.R w (φ.app _ l)) : L ⟶ sHom Δ[1] S :=
  ((expSHom Δ[1] S).thin H).lift (fun l => (expSHom Δ[1] S).vert (edgeMap H (hw l)))
    fun s o => by
      obtain ⟨j, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective o
      have two : j = 0 ∨ j = 1 := by fin_cases j <;> simp
      rcases two with rfl | rfl
      · rw [ExpData.ev_vert, ExpData.ev_vert, edgeMap_zero, edgeMap_zero]
        exact H.refl w
      · rw [ExpData.ev_vert, ExpData.ev_vert, edgeMap_one, edgeMap_one]
        exact H.rel_app φ s

theorem coneLegsHom_ev (H : Thin S) (w : S _⦋0⦌)
    (hw : ∀ l : L _⦋0⦌, H.R w (φ.app _ l)) (l : L _⦋0⦌) (j : Fin 2) :
    (expSHom Δ[1] S).ev (stdSimplex.obj₀Equiv.symm j)
        ((expIhom L _).ev l ((expIhom L _).vert (coneLegsHom φ H w hw))) =
      if j = 0 then w else φ.app _ l := by
  rw [ExpData.ev_vert]
  rw [coneLegsHom]
  erw [Thin.lift_app]
  rw [ExpData.ev_vert]
  have two : j = 0 ∨ j = 1 := by fin_cases j <;> simp
  rcases two with rfl | rfl
  · rw [edgeMap_zero]
    rfl
  · rw [edgeMap_one]
    rfl

theorem mkCone_cond (H : Thin S) (w : S _⦋0⦌)
    (hw : ∀ l : L _⦋0⦌, H.R w (φ.app _ l)) :
    (lift ((ihom L).map (S.evVertex 0)) ((ihom L).map (S.evVertex 1))).app _
        ((expIhom L _).vert (coneLegsHom φ H w hw)) =
      (lift (curry (snd L S ≫ S.toEHomStdSimplexZero))
        (const (diagramVertex (φ ≫ S.toEHomStdSimplexZero)))).app _ w := by
  have dgm : diagramVertex (φ ≫ S.toEHomStdSimplexZero) =
      (expIhom L (sHom Δ[0] S)).vert (φ ≫ S.toEHomStdSimplexZero) := rfl
  refine Prod.ext ?_ ?_
  -- Restricting the legs to their sources gives the constant family at `w`.
  · change ((ihom L).map (S.evVertex 0)).app _
        ((expIhom L _).vert (coneLegsHom φ H w hw)) =
      ((expIhom L (sHom Δ[0] S)).Φ.symm (snd L S ≫ S.toEHomStdSimplexZero)).app _ w
    refine (expIhom L _).ext₀ ((expSHom Δ[0] S).thin H).sep fun l =>
      (expSHom Δ[0] S).ext₀ H.sep fun o => ?_
    rw [eq_pt o, expIhom_ev_map, evS_evVertex, coneLegsHom_ev,
      ExpData.ev_symm_app, comp_app_apply, evS_toE]
    rfl
  -- Restricting them to their targets gives back the diagram.
  · change ((ihom L).map (S.evVertex 1)).app _
        ((expIhom L _).vert (coneLegsHom φ H w hw)) =
      (const (diagramVertex (φ ≫ S.toEHomStdSimplexZero))).app _ w
    refine (expIhom L _).ext₀ ((expSHom Δ[0] S).thin H).sep fun l =>
      (expSHom Δ[0] S).ext₀ H.sep fun o => ?_
    rw [eq_pt o, expIhom_ev_map, evS_evVertex, coneLegsHom_ev,
      const_app_zero, dgm, ExpData.ev_vert, comp_app_apply, evS_toE]
    rfl

/-- The cone with apex `w` over a diagram in a thin simplicial set, where `w` is related to every
`φ l`. -/
def mkCone (H : Thin S) (w : S _⦋0⦌)
    (hw : ∀ l : L _⦋0⦌, H.R w (φ.app _ l)) : (coneSpace φ) _⦋0⦌ :=
  pullbackVertex ((expIhom L _).vert (coneLegsHom φ H w hw)) w
    (mkCone_cond φ H w hw)

theorem coneApex_mkCone (H : Thin S) (w : S _⦋0⦌)
    (hw : ∀ l : L _⦋0⦌, H.R w (φ.app _ l)) : coneApex (mkCone φ H w hw) = w :=
  pullbackVertex_snd _ _ _

end Cone

/-- In a thin simplicial set, a cone has its apex related to all vertices of the
diagram. -/
theorem rel_coneApex {L S : SSet.{u}} {φ : L ⟶ S} (H : Thin S)
    (c : (coneSpace φ) _⦋0⦌) (l : L _⦋0⦌) :
    H.R (coneApex c) (φ.app _ l) := by
  obtain ⟨start, stop⟩ := cone_leg φ c l
  have step := ExpData.rel_ev (expSHom Δ[1] S) H ((expIhom L _).ev l (coneLegs c))
    (yonedaEquiv (𝟙 Δ[1]))
  rw [vtx_yonedaEquiv, vtx_yonedaEquiv] at step
  erw [start, stop] at step
  exact step

end ThinTools

namespace Model

universe u

open ThinTools

theorem uncurry_app_pair {L M B : SSet.{u}} (F : B ⟶ (ihom L).obj M)
    (l : L _⦋0⦌) (b : B _⦋0⦌) :
    (uncurry F).app _ (pair l b) = (expIhom L M).ev l (F.app _ b) :=
  (expIhom L M).Φ_app F l b

theorem vtx_squareTriangle {S : SSet.{u}} (F : Δ[1] ⊗ Δ[1] ⟶ S)
    (a : Fin 2) (k : Fin 3) :
    vtx (squareTriangle F a) k =
      F.app _ (pair
        (vtx (stdSimplex.triangle 0 (1 - a) 1 (Fin.zero_le _) (Fin.le_last _)) k)
        (vtx (stdSimplex.triangle 0 a 1 (Fin.zero_le _) (Fin.le_last _)) k)) := by
  rw [squareTriangle]
  rw [vtx_yonedaEquiv]
  rfl

/-- The vertices of the `2`-simplex of a `CompStruct` are the endpoints of its edges, in order. -/
theorem vtx_compStruct {S : SSet.{u}} {a b c : S _⦋0⦌}
    {f : Edge a b} {g : Edge b c} {h : Edge a c} (t : Edge.CompStruct f g h) :
    vtx t.simplex 0 = a ∧ vtx t.simplex 1 = b ∧ vtx t.simplex 2 = c := by
  have first : vtx (S.δ 2 t.simplex) 0 = a := by
    rw [t.d₂, ← δ_one_eq_vtx, f.src_eq]
  have middle : vtx (S.δ 2 t.simplex) 1 = b := by
    rw [t.d₂, ← δ_zero_eq_vtx, f.tgt_eq]
  have last : vtx (S.δ 0 t.simplex) 1 = c := by
    rw [t.d₀, ← δ_zero_eq_vtx, g.tgt_eq]
  exact ⟨(vtx_map (SimplexCategory.δ 2) t.simplex 0).symm.trans first,
    (vtx_map (SimplexCategory.δ 2) t.simplex 1).symm.trans middle,
    (vtx_map (SimplexCategory.δ 0) t.simplex 1).symm.trans last⟩

/-- The vertices of an edge from `v` to `w` are `v` and `w`. -/
theorem vtx_edge {S : SSet.{u}} {v w : S _⦋0⦌} (f : Edge v w) :
    vtx f.edge 0 = v ∧ vtx f.edge 1 = w :=
  ⟨(δ_one_eq_vtx _).symm.trans f.src_eq, (δ_zero_eq_vtx _).symm.trans f.tgt_eq⟩

/-- At the corners `(0, -)`, the naturality square of a cone is the apex. -/
theorem coneSquare_app_zero {L S : SSet.{u}} {φ : L ⟶ S}
    (c : (coneSpace φ) _⦋0⦌) (F : Δ[1] ⟶ L) (o : (Δ[1] : SSet.{u}) _⦋0⦌) :
    (coneSquare c F).app _ (pair (stdSimplex.obj₀Equiv.symm 0) o) =
      coneApex c := by
  have start := (cone_leg φ c (F.app _ o)).1
  rw [coneSquare]
  rw [uncurry_app_pair, comp_app_apply]
  change (expIhom Δ[1] S).ev _
    ((uncurry (yonedaEquiv.symm (coneLegs c))).app _ (pair (F.app _ o) _)) = _
  erw [uncurry_app_pair]
  erw [yonedaEquiv_symm_app_zero]
  exact start

/-- At the corners `(1, -)`, the naturality square of a cone along `F` is the diagram restricted
along `F`. -/
theorem coneSquare_app_one {L S : SSet.{u}} {φ : L ⟶ S}
    (c : (coneSpace φ) _⦋0⦌) (F : Δ[1] ⟶ L) (o : (Δ[1] : SSet.{u}) _⦋0⦌) :
    (coneSquare c F).app _ (pair (stdSimplex.obj₀Equiv.symm 1) o) =
      φ.app _ (F.app _ o) := by
  have stop := (cone_leg φ c (F.app _ o)).2
  rw [coneSquare]
  rw [uncurry_app_pair, comp_app_apply]
  change (expIhom Δ[1] S).ev _
    ((uncurry (yonedaEquiv.symm (coneLegs c))).app _ (pair (F.app _ o) _)) = _
  erw [uncurry_app_pair]
  erw [yonedaEquiv_symm_app_zero]
  exact stop

/-- Each vertex of the horn `Λ[2, 2]` lies on one of its two edges. -/
theorem horn₂₂_vertex (v : (Λ[2, 2] : SSet.{u}) _⦋0⦌) :
    (∃ i, v = horn₂₂.ι₀₂.app _ (stdSimplex.obj₀Equiv.symm i)) ∨
      ∃ i, v = horn₂₂.ι₁₂.app _ (stdSimplex.obj₀Equiv.symm i) := by
  obtain ⟨o, ho⟩ := v
  obtain ⟨j, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective o
  fin_cases j
  · exact Or.inl ⟨0, rfl⟩
  · exact Or.inr ⟨0, rfl⟩
  · exact Or.inl ⟨1, rfl⟩

/-- The cospan `a ⟶ c ⟵ b` restricts along `ι₀₂` to its first edge, on vertices. -/
theorem hornCospan_ι₀₂ {S : SSet.{u}} {a b c : S _⦋0⦌}
    (f : Edge a c) (g : Edge b c) (i : Fin 2) :
    (hornCospan f g).app _ (horn₂₂.ι₀₂.app _ (stdSimplex.obj₀Equiv.symm i)) =
      vtx f.edge i := by
  rw [← comp_app_apply, hornCospan]
  rw [horn₂₂.isPushout.inl_desc, yonedaEquiv_symm_app_vtx]

/-- The cospan `a ⟶ c ⟵ b` restricts along `ι₁₂` to its second edge, on vertices. -/
theorem hornCospan_ι₁₂ {S : SSet.{u}} {a b c : S _⦋0⦌}
    (f : Edge a c) (g : Edge b c) (i : Fin 2) :
    (hornCospan f g).app _ (horn₂₂.ι₁₂.app _ (stdSimplex.obj₀Equiv.symm i)) =
      vtx g.edge i := by
  rw [← comp_app_apply, hornCospan]
  rw [horn₂₂.isPushout.inr_desc, yonedaEquiv_symm_app_vtx]

/-- A simplicial set whose map to the point is a trivial fibration has a vertex, since
`∅ ⟶ Δ[0]` lifts against that map. -/
theorem nonempty_of_trivialFibrations {Z : SSet.{u}}
    (hZ : trivialFibrations (toUnit Z)) : Nonempty (Z _⦋0⦌) := by
  have lifts := hZ (⊥ : (Δ[0] : SSet.{u}).Subcomplex).ι
    (MorphismProperty.monomorphisms.infer_property _)
  have sq : CommSq (Subcomplex.isInitialBot.to Z)
      (⊥ : (Δ[0] : SSet.{u}).Subcomplex).ι (toUnit Z) (toUnit Δ[0]) :=
    CommSq.mk (CartesianMonoidalCategory.toUnit_unique _ _)
  exact ⟨yonedaEquiv sq.lift⟩

/-- A vertex of the mapping space from `v` to `w` gives an edge with these endpoints. -/
theorem exists_edge_of_homSpace {S : SSet.{u}} {v w : S _⦋0⦌}
    (m : (homSpace S v w) _⦋0⦌) :
    ∃ s : S _⦋1⦌, S.δ 1 s = v ∧ S.δ 0 s = w := by
  unfold homSpace at m
  let g := yonedaEquiv.symm m
  have recover : const (yonedaEquiv (g ≫ pullback.fst _ _)) = g ≫ pullback.fst _ _ := by
    rw [← yonedaEquiv_symm_zero]
    exact Equiv.symm_apply_apply _ _
  -- Evaluating at a vertex of `Δ[1]` is the same as restricting the edge to it.
  have restrict (o : (Δ[1] : SSet.{u}) _⦋0⦌) :
      const o ≫ lift (𝟙 Δ[1]) (const (yonedaEquiv (g ≫ pullback.fst _ _))) =
        g ≫ pullback.fst _ _ ≫ lift (const o) (𝟙 _) := by
    apply CartesianMonoidalCategory.hom_ext
    · simp only [comp_const, Category.comp_id, Category.assoc, lift_fst]
    · simp only [comp_const, Category.comp_id, Category.assoc, lift_snd]
      exact recover
  have square := g ≫= pullback.condition
  have start := square =≫ fst _ _
  have stop := square =≫ snd _ _
  simp only [Category.assoc, lift_fst, lift_snd, comp_const] at start stop
  refine ⟨yonedaEquiv (lift (𝟙 Δ[1]) (const (yonedaEquiv (g ≫ pullback.fst _ _))) ≫
    (ihom.ev Δ[1]).app S), ?_, ?_⟩
  · rw [← stdSimplex.yonedaEquiv_δ_comp, stdSimplex.δ_one_eq_const,
      reassoc_of% (restrict _), start, yonedaEquiv_const]
  · rw [← stdSimplex.yonedaEquiv_δ_comp, stdSimplex.δ_zero_eq_const,
      reassoc_of% (restrict _), stop, yonedaEquiv_const]

/-- In a thin simplicial set, the apex of any cone is related to the apex of a limit cone. -/
theorem rel_apex_of_isLimitCone {L S : SSet.{u}} {φ : L ⟶ S} (H : Thin S)
    {c : (coneSpace φ) _⦋0⦌} (hc : IsLimitCone c) (d : (coneSpace φ) _⦋0⦌) :
    H.R (coneApex d) (coneApex c) := by
  have inhabited : Nonempty ((homSpace (coneSpace φ) d c) _⦋0⦌) :=
    nonempty_of_trivialFibrations (hc d)
  obtain ⟨m⟩ := inhabited
  obtain ⟨s, start, stop⟩ := exists_edge_of_homSpace m
  have step := H.rel ((pullback.snd _ _ : coneSpace φ ⟶ S).app _ s)
  rw [← vtx_app, ← vtx_app, ← δ_one_eq_vtx, ← δ_zero_eq_vtx, start, stop] at step
  exact step

/-- An edge of a thin simplicial set relates its source to its target. -/
theorem rel_of_edge {S : SSet.{u}} (H : Thin S) {v w : S _⦋0⦌}
    (f : Edge v w) : H.R v w := by
  have step := H.rel f.edge
  rw [(vtx_edge f).1, (vtx_edge f).2] at step
  exact step

variable {P : Type u}
variable [LinearOrder P]

/-- Consider a commutative square `a ⟶ b ⟶ d`, `a ⟶ c ⟶ d` in the nerve of a linear order. If
every common lower bound of `b` and `c` is at most `a`, then the square is a pullback. -/
theorem isPullbackSquare_of_le
    {a b c d : (nerve P) _⦋0⦌}
    {ac : Edge a c} {cd : Edge c d} {ab : Edge a b} {bd : Edge b d} {ad : Edge a d}
    (lo : Edge.CompStruct ac cd ad) (up : Edge.CompStruct ab bd ad)
    (greatest : ∀ t : P,
      t ≤ nerveEquiv b → t ≤ nerveEquiv c → t ≤ nerveEquiv a) :
    IsPullbackSquare lo up := by
  let T := thinNerve P
  obtain ⟨b0, b1⟩ := vtx_edge bd
  obtain ⟨c0, c1⟩ := vtx_edge cd
  obtain ⟨a0, a1⟩ := vtx_edge ad
  -- `a` lies below the whole cospan, hence is the apex of a cone
  have below (k : (Λ[2, 2] : SSet.{u}) _⦋0⦌) : T.R a ((hornCospan bd cd).app _ k) := by
    rcases horn₂₂_vertex k with ⟨j, rfl⟩ | ⟨j, rfl⟩
    · rw [hornCospan_ι₀₂]
      fin_cases j
      · exact (congrArg (T.R a) b0).mpr (rel_of_edge T ab)
      · exact (congrArg (T.R a) b1).mpr (rel_of_edge T ad)
    · rw [hornCospan_ι₁₂]
      fin_cases j
      · exact (congrArg (T.R a) c0).mpr (rel_of_edge T ac)
      · exact (congrArg (T.R a) c1).mpr (rel_of_edge T ad)
  let cone := mkCone (hornCospan bd cd) T a below
  have apex : coneApex cone = a := coneApex_mkCone _ _ _ _
  -- the apex dominates that of any other cone
  have lim : IsLimitCone cone := by
    refine isLimitCone_of_thin _ T cone fun w => ?_
    have wb := rel_coneApex T w (horn₂₂.ι₀₂.app _ (stdSimplex.obj₀Equiv.symm 0))
    have wc := rel_coneApex T w (horn₂₂.ι₁₂.app _ (stdSimplex.obj₀Equiv.symm 0))
    rw [hornCospan_ι₀₂, b0] at wb
    rw [hornCospan_ι₁₂, c0] at wc
    rw [apex]
    exact greatest _ wb wc
  -- the vertices of the degenerate triangle on the diagonal
  have degen (j : Fin 3) : vtx ((nerve P).σ 0 ad.edge) j = if j = 2 then d else a := by
    refine (vtx_map (SimplexCategory.σ 0) ad.edge j).trans ?_
    fin_cases j
    exacts [a0, a0, a1]
  -- triangles of the naturality squares are recognised by their vertices
  have tri (e : Δ[1] ⟶ Λ[2, 2]) (i : Fin 2) (t : (nerve P) _⦋2⦌) (t₀ : vtx t 0 = a)
      (t₁ : vtx t 1 =
        if i = 0 then (hornCospan bd cd).app _ (e.app _ (stdSimplex.obj₀Equiv.symm 0))
        else a)
      (t₂ : vtx t 2 =
        (hornCospan bd cd).app _ (e.app _ (stdSimplex.obj₀Equiv.symm 1))) :
      squareTriangle (coneSquare cone e) i = t := by
    refine Sep.ext T.sep fun j => ?_
    rw [vtx_squareTriangle]
    fin_cases j
    · exact (coneSquare_app_zero cone e _).trans (apex.trans t₀.symm)
    · fin_cases i
      · exact (coneSquare_app_one cone e _).trans t₁.symm
      · exact (coneSquare_app_zero cone e _).trans (apex.trans t₁.symm)
    · exact (coneSquare_app_one cone e _).trans t₂.symm
  obtain ⟨p0, p1, p2⟩ := vtx_compStruct lo
  obtain ⟨q0, q1, q2⟩ := vtx_compStruct up
  refine ⟨cone, tri _ 0 _ ?_ ?_ ?_, tri _ 1 _ ?_ ?_ ?_, tri _ 0 _ ?_ ?_ ?_,
    tri _ 1 _ ?_ ?_ ?_, lim⟩
  · exact q0
  · exact q1.trans ((hornCospan_ι₀₂ bd cd 0).trans b0).symm
  · exact q2.trans ((hornCospan_ι₀₂ bd cd 1).trans b1).symm
  · exact degen 0
  · exact degen 1
  · exact (degen 2).trans ((hornCospan_ι₀₂ bd cd 1).trans b1).symm
  · exact p0
  · exact p1.trans ((hornCospan_ι₁₂ bd cd 0).trans c0).symm
  · exact p2.trans ((hornCospan_ι₁₂ bd cd 1).trans c1).symm
  · exact degen 0
  · exact degen 1
  · exact (degen 2).trans ((hornCospan_ι₁₂ bd cd 1).trans c1).symm

/-- Cospans `b ⟶ d ⟵ c` in the nerve of a linear order admit pullbacks: the corner is
`min b c`. -/
theorem exists_isPullbackSquare
    {b d c : (nerve P) _⦋0⦌} (bd : Edge b d) (cd : Edge c d) :
    ∃ (a : (nerve P) _⦋0⦌) (ac : Edge a c) (ab : Edge a b) (ad : Edge a d)
      (lo : Edge.CompStruct ac cd ad) (up : Edge.CompStruct ab bd ad),
      IsPullbackSquare lo up := by
  obtain ⟨p, rfl⟩ := nerveEquiv.symm.surjective b
  obtain ⟨q, rfl⟩ := nerveEquiv.symm.surjective d
  obtain ⟨r, rfl⟩ := nerveEquiv.symm.surjective c
  obtain ⟨pq, rfl⟩ := nerve.edgeMk_surjective bd
  obtain ⟨rq, rfl⟩ := nerve.edgeMk_surjective cd
  let toP : min p r ⟶ p := homOfLE (min_le_left p r)
  let toR : min p r ⟶ r := homOfLE (min_le_right p r)
  let diag : min p r ⟶ q := homOfLE ((min_le_left p r).trans (leOfHom pq))
  obtain ⟨lo⟩ := (nerve.nonempty_compStruct_iff toR rq diag).2 (Subsingleton.elim _ _)
  obtain ⟨up⟩ := (nerve.nonempty_compStruct_iff toP pq diag).2 (Subsingleton.elim _ _)
  refine ⟨_, _, _, _, lo, up, isPullbackSquare_of_le lo up fun t tp tr => ?_⟩
  simp only [Equiv.apply_symm_apply] at tp tr ⊢
  exact le_min tp tr

/-- Identity edges (the invertible maps) in the nerve of a linear order are stable under
pullback. -/
theorem eq_of_isPullbackSquare
    {a b c d : (nerve P) _⦋0⦌}
    {ac : Edge a c} {cd : Edge c d} {ab : Edge a b} {bd : Edge b d} {ad : Edge a d}
    {lo : Edge.CompStruct ac cd ad} {up : Edge.CompStruct ab bd ad}
    (sq : IsPullbackSquare lo up) (same : nerveEquiv b = nerveEquiv d) :
    nerveEquiv a = nerveEquiv c := by
  let T := thinNerve P
  obtain ⟨cone, tri, -, -, -, lim⟩ := sq
  have apex : coneApex cone = a := by
    have key := congrArg (fun t => vtx t 0) tri
    simp only [vtx_squareTriangle] at key
    exact (coneSquare_app_zero cone _ _).symm.trans (key.trans (vtx_compStruct up).1)
  have toD : T.R c d := rel_of_edge T cd
  have toB : T.R c b := by
    change nerveEquiv c ≤ nerveEquiv b
    rw [same]
    exact toD
  -- so `c` itself is the apex of a cone over the cospan
  have below (k : (Λ[2, 2] : SSet.{u}) _⦋0⦌) : T.R c ((hornCospan bd cd).app _ k) := by
    rcases horn₂₂_vertex k with ⟨j, rfl⟩ | ⟨j, rfl⟩
    · rw [hornCospan_ι₀₂]
      fin_cases j
      · exact (congrArg (T.R c) (vtx_edge bd).1).mpr toB
      · exact (congrArg (T.R c) (vtx_edge bd).2).mpr toD
    · rw [hornCospan_ι₁₂]
      fin_cases j
      · exact (congrArg (T.R c) (vtx_edge cd).1).mpr (T.refl c)
      · exact (congrArg (T.R c) (vtx_edge cd).2).mpr toD
  have ge := rel_apex_of_isLimitCone T lim (mkCone (hornCospan bd cd) T c below)
  rw [coneApex_mkCone, apex] at ge
  have le : T.R a c := rel_of_edge T ac
  exact le_antisymm le ge

/-- The corner `a` of a pullback square in the nerve of a linear order is the minimum of `b` and
`c`: any common lower bound of these two is at most `a`. -/
theorem le_of_isPullbackSquare
    {a b c d : (nerve P) _⦋0⦌}
    {ac : Edge a c} {cd : Edge c d} {ab : Edge a b} {bd : Edge b d} {ad : Edge a d}
    {lo : Edge.CompStruct ac cd ad} {up : Edge.CompStruct ab bd ad}
    (sq : IsPullbackSquare lo up)
    (t : P) (tb : t ≤ nerveEquiv b) (tc : t ≤ nerveEquiv c) :
    t ≤ nerveEquiv a := by
  let T := thinNerve P
  obtain ⟨w, rfl⟩ : ∃ w : (nerve P) _⦋0⦌, nerveEquiv w = t :=
    ⟨nerveEquiv.symm t, Equiv.apply_symm_apply _ _⟩
  obtain ⟨cone, tri, -, -, -, lim⟩ := sq
  have apex : coneApex cone = a := by
    have key := congrArg (fun r => vtx r 0) tri
    simp only [vtx_squareTriangle] at key
    exact (coneSquare_app_zero cone _ _).symm.trans (key.trans (vtx_compStruct up).1)
  have toB : T.R w b := tb
  have toC : T.R w c := tc
  have toD : T.R w d := T.trans toB (rel_of_edge T bd)
  have below (k : (Λ[2, 2] : SSet.{u}) _⦋0⦌) : T.R w ((hornCospan bd cd).app _ k) := by
    rcases horn₂₂_vertex k with ⟨j, rfl⟩ | ⟨j, rfl⟩
    · rw [hornCospan_ι₀₂]
      fin_cases j
      · exact (congrArg (T.R w) (vtx_edge bd).1).mpr toB
      · exact (congrArg (T.R w) (vtx_edge bd).2).mpr toD
    · rw [hornCospan_ι₁₂]
      fin_cases j
      · exact (congrArg (T.R w) (vtx_edge cd).1).mpr toC
      · exact (congrArg (T.R w) (vtx_edge cd).2).mpr toD
  have le := rel_apex_of_isLimitCone T lim (mkCone (hornCospan bd cd) T w below)
  rw [coneApex_mkCone, apex] at le
  exact le

end Model

open ThinTools Model

/-- The vertex `1`, which is final in `N(Fin 2)`. -/
abbrev top2 :
    (nerve (Fin 2)) _⦋0⦌ :=
  nerveEquiv.symm 1

/-- The edges of `N(Fin 2)` whose endpoints agree. Since `Fin 2` is a poset, these identities are
precisely the invertible maps. -/
def isoEdges2 :
    Set ((nerve (Fin 2)) _⦋1⦌) :=
  {e | ComposableArrows.left (n := 1) e = ComposableArrows.right (n := 1) e}

/-- Membership in `isoEdges2` means being an isomorphism of the poset `Fin 2`, viewed as a
category. -/
theorem mem_isoEdges2_iff
    (e : (nerve (Fin 2)) _⦋1⦌) :
    e ∈ isoEdges2 ↔ IsIso (e.hom : e.left ⟶ e.right) := by
  constructor
  · intro he
    exact ⟨homOfLE (le_of_eq he.symm), Subsingleton.elim _ _, Subsingleton.elim _ _⟩
  · intro he
    exact le_antisymm (leOfHom e.hom) (leOfHom (inv e.hom))

theorem mem_isoEdges2
    {v w : (nerve (Fin 2)) _⦋0⦌} (s : Edge v w) :
    s.edge ∈ isoEdges2 ↔ nerveEquiv v = nerveEquiv w := by
  have start := nerve.left_edge s
  have stop := nerve.right_edge s
  constructor
  · intro hs
    exact start.symm.trans (hs.trans stop)
  · intro hvw
    exact (start.trans hvw).trans stop.symm

theorem isHomTerminal_top2 : IsHomTerminal (nerve (Fin 2)) top2 := by
  refine isHomTerminal_of_thin (thinNerve (Fin 2)) top2 fun w => ?_
  change nerveEquiv w ≤ nerveEquiv (nerveEquiv.symm (1 : Fin 2))
  rw [Equiv.apply_symm_apply]
  exact Fin.le_last _

/-- The triple `(1, invertible maps, all maps)` on `N(Fin 2)`, an instance of Example 7.5.9.
Original citation: Cisinski, Higher Categories and Homotopical Algebra, Example 7.5.9.
See more: Bunk, An ∞-Categorical Localisation Functor for Diagrams of Simplicial Sets,
arXiv:2207.14608, Definitions A.1, A.2; Remark 4.5; Shulman, Univalence for inverse diagrams and
homotopy canonicity, arXiv:1203.3253; Rădulescu-Banu, Cofibrations in homotopy theory,
arXiv:math/0610009.
Catalogue: ht-def-fibration-category. -/
def fibrationData2 :
    FibrationData (nerve (Fin 2)) :=
  ⟨top2, isoEdges2, Set.univ⟩

theorem fibrationData2_weakEquivalences :
    fibrationData2.weakEquivalences = isoEdges2 :=
  rfl

/-- The class of all maps of `N(Fin 2)` is a class of fibrations with respect to the final object
`1`; finite limits exist here, pull-backs being minima.
Original citation: Cisinski, Higher Categories and Homotopical Algebra, Example 7.5.9.
See more: Bunk, An ∞-Categorical Localisation Functor for Diagrams of Simplicial Sets,
arXiv:2207.14608, Definitions A.1, A.2; Remark 4.5; Shulman, Univalence for inverse diagrams and
homotopy canonicity, arXiv:1203.3253; Rădulescu-Banu, Cofibrations in homotopy theory,
arXiv:math/0610009.
Catalogue: ht-def-class-of-fibrations. -/
theorem isClassOfFibrations2 :
    IsClassOfFibrations top2
      (Set.univ : Set ((nerve (Fin 2)) _⦋1⦌)) where
  quasicategory := inferInstance
  isHomTerminal :=
    isHomTerminal_top2
  id_mem _ := trivial
  comp_mem := by
    intros
    exact trivial
  exists_isPullbackSquare := by
    intro _ _ _ p q _ _ _ _
    exact exists_isPullbackSquare p q
  mem_of_isPullbackSquare := by
    intros
    exact trivial

/-- `N(Fin 2)` with `fibrationData2`, where the weak equivalences are the invertible edges,
satisfies `IsFibrationCategory`: it is an ∞-category with weak equivalences and fibrations, as in
Example 7.5.9.
Original citation: Cisinski, Higher Categories and Homotopical Algebra, Example 7.5.9.
See more: Bunk, An ∞-Categorical Localisation Functor for Diagrams of Simplicial Sets,
arXiv:2207.14608, Definitions A.1, A.2; Remark 4.5; Shulman, Univalence for inverse diagrams and
homotopy canonicity, arXiv:1203.3253; Rădulescu-Banu, Cofibrations in homotopy theory,
arXiv:math/0610009.
Catalogue: ht-def-fibration-category. -/
theorem isFibrationCategory2 :
    fibrationData2.IsFibrationCategory where
  toIsClassOfFibrations :=
    isClassOfFibrations2
  id_mem_weakEquivalences a := (mem_isoEdges2 (Edge.id a)).2 rfl
  twoOutOfThree := by
    intro _ _ _ _ _ _ _
    simp only [mem_isoEdges2, fibrationData2_weakEquivalences]
    exact ⟨fun p q => p.trans q, fun p q => (q.symm.trans p).symm,
      fun p q => (p.trans q.symm).symm⟩
  weakEquivalences_of_isPullbackSquare :=
    by intro _ _ _ _ _ _ _ _ _ _ _ sq _ we _ _ _
       rw [fibrationData2_weakEquivalences, mem_isoEdges2] at we ⊢
       exact eq_of_isPullbackSquare sq we
  factorization := by
    intro a _ g _
    exact ⟨a, Edge.id a, g, (mem_isoEdges2 (Edge.id a)).2 rfl, trivial,
      ⟨Edge.CompStruct.idComp g⟩⟩

/-- Left exactness of the identity functor on `N(Fin 2)`, for the structure of Example 7.5.9.
Original citation: Cisinski, Higher Categories and Homotopical Algebra, Definition 7.5.2.
See more: Bunk, An ∞-Categorical Localisation Functor for Diagrams of Simplicial Sets,
arXiv:2207.14608, Definition A.7.
Catalogue: ht-def-left-exact-functor. -/
theorem isLeftExact_id2 : fibrationData2.IsLeftExact fibrationData2 (𝟙 (nerve (Fin 2))) := by
  exact SSet.FibrationCategorySanity.isLeftExact_id isFibrationCategory2

/-- The vertex `2`, which is final in `N(Fin 3)`. -/
abbrev top3 :
    (nerve (Fin 3)) _⦋0⦌ :=
  nerveEquiv.symm 2

/-- The edges of `N(Fin 3)` whose endpoints agree, that is, the identities; these are its
invertible maps. -/
def isoEdges3 :
    Set ((nerve (Fin 3)) _⦋1⦌) :=
  {e | ComposableArrows.left (n := 1) e = ComposableArrows.right (n := 1) e}

theorem mem_isoEdges3
    {v w : (nerve (Fin 3)) _⦋0⦌} (s : Edge v w) :
    s.edge ∈ isoEdges3 ↔ nerveEquiv v = nerveEquiv w := by
  have start := nerve.left_edge s
  have stop := nerve.right_edge s
  constructor
  · intro hs
    exact start.symm.trans (hs.trans stop)
  · intro hvw
    exact (start.trans hvw).trans stop.symm

theorem isHomTerminal_top3 : IsHomTerminal (nerve (Fin 3)) top3 := by
  refine isHomTerminal_of_thin (thinNerve (Fin 3)) top3 fun w => ?_
  change nerveEquiv w ≤ nerveEquiv (nerveEquiv.symm (2 : Fin 3))
  rw [Equiv.apply_symm_apply]
  exact Fin.le_last _

/-- The triple `(2, invertible maps, all maps)` on `N(Fin 3)`, an instance of Example 7.5.9.
Original citation: Cisinski, Higher Categories and Homotopical Algebra, Example 7.5.9.
See more: Bunk, An ∞-Categorical Localisation Functor for Diagrams of Simplicial Sets,
arXiv:2207.14608, Definitions A.1, A.2; Remark 4.5; Shulman, Univalence for inverse diagrams and
homotopy canonicity, arXiv:1203.3253; Rădulescu-Banu, Cofibrations in homotopy theory,
arXiv:math/0610009.
Catalogue: ht-def-fibration-category. -/
def fibrationData3 :
    FibrationData (nerve (Fin 3)) :=
  ⟨top3, isoEdges3, Set.univ⟩

theorem fibrationData3_weakEquivalences :
    fibrationData3.weakEquivalences = isoEdges3 :=
  rfl

/-- `N(Fin 3)` with `fibrationData3` is an ∞-category with weak equivalences and fibrations, as in
Example 7.5.9. The final object is `2` and pull-backs are minima; as all edges are fibrations,
the conditions asking for a fibration are automatic.
Original citation: Cisinski, Higher Categories and Homotopical Algebra, Example 7.5.9.
See more: Bunk, An ∞-Categorical Localisation Functor for Diagrams of Simplicial Sets,
arXiv:2207.14608, Definitions A.1, A.2; Remark 4.5; Shulman, Univalence for inverse diagrams and
homotopy canonicity, arXiv:1203.3253; Rădulescu-Banu, Cofibrations in homotopy theory,
arXiv:math/0610009.
Catalogue: ht-def-fibration-category. -/
theorem isFibrationCategory3 :
    fibrationData3.IsFibrationCategory where
  quasicategory := inferInstance
  isHomTerminal :=
    isHomTerminal_top3
  id_mem _ := trivial
  comp_mem := by
    intros
    exact trivial
  exists_isPullbackSquare := by
    intro _ _ _ p q _ _ _ _
    exact exists_isPullbackSquare p q
  mem_of_isPullbackSquare := by
    intros
    exact trivial
  id_mem_weakEquivalences a := (mem_isoEdges3 (Edge.id a)).2 rfl
  twoOutOfThree := by
    intro _ _ _ _ _ _ _
    simp only [mem_isoEdges3, fibrationData3_weakEquivalences]
    exact ⟨fun p q => p.trans q, fun p q => (q.symm.trans p).symm,
      fun p q => (p.trans q.symm).symm⟩
  weakEquivalences_of_isPullbackSquare :=
    by intro _ _ _ _ _ _ _ _ _ _ _ sq _ we _ _ _
       rw [fibrationData3_weakEquivalences, mem_isoEdges3] at we ⊢
       exact eq_of_isPullbackSquare sq we
  factorization := by
    intro a _ g _
    exact ⟨a, Edge.id a, g, (mem_isoEdges3 (Edge.id a)).2 rfl, trivial,
      ⟨Edge.CompStruct.idComp g⟩⟩

/-- The order-preserving map `Fin 3 → Fin 2` given by truncation at `1`: `k ↦ min(k, 1)`. -/
def clamp : Fin 3 →o Fin 2 :=
  ⟨fun k => ⟨min k.val 1, by omega⟩, fun j k hjk => by
    have hval : j.val ≤ k.val := hjk
    change min j.val 1 ≤ min k.val 1
    omega⟩

/-- The map of nerves `N(Fin 3) ⟶ N(Fin 2)` induced by `clamp`; it collapses the edge `1 ⟶ 2`. -/
def clampNerve :
    nerve (Fin 3) ⟶ nerve (Fin 2) :=
  nerveMap clamp.monotone.functor

theorem nerveEquiv_clampNerve (a : (nerve (Fin 3)) _⦋0⦌) :
    (nerveEquiv (clampNerve.app _ a)).val = min (nerveEquiv a).val 1 := rfl

/-- Truncation `k ↦ min(k, 1)` induces a left exact functor from `N(Fin 3)` to `N(Fin 2)`, both
with their Example 7.5.9 structures. Indeed the final object `2` goes to the final object `1`,
identities go to identities, and pull-backs, being minima, are preserved because `min(-, 1)`
commutes with binary minima. This functor identifies `1` with `2`, so it is neither the identity nor
an isomorphism.
Original citation: Cisinski, Higher Categories and Homotopical Algebra, Definition 7.5.2.
See more: Bunk, An ∞-Categorical Localisation Functor for Diagrams of Simplicial Sets,
arXiv:2207.14608, Definition A.7.
Catalogue: ht-def-left-exact-functor. -/
theorem isLeftExact_clamp :
    fibrationData3.IsLeftExact fibrationData2 clampNerve where
  isHomTerminal_map := by
    refine isHomTerminal_of_thin (thinNerve (Fin 2)) _ ?_
    intro w
    have image : (nerveEquiv (clampNerve.app _ top3)).val = min 2 1 := nerveEquiv_clampNerve top3
    have small : (nerveEquiv w).val < 2 := (nerveEquiv w).isLt
    have bound : (nerveEquiv w).val ≤ min 2 1 := by omega
    have le := bound.trans image.symm.le
    exact le
  map_mem_fibrations := by
    intros
    exact trivial
  map_mem_weakEquivalences := by
    intro a b s _ _ _ hs
    have same : nerveEquiv a = nerveEquiv b := (mem_isoEdges3 s).mp hs
    have image : nerveEquiv (clampNerve.app _ a) = nerveEquiv (clampNerve.app _ b) := by
      apply Fin.ext
      rw [nerveEquiv_clampNerve a, nerveEquiv_clampNerve b, same]
    have mapped := mem_isoEdges2 (s.map clampNerve)
    exact mapped.mpr image
  isPullbackSquare_map := by
    intro a b c d ac cd ab bd ad lo up sq _ _ _
    -- one of `b` and `c`, namely the smaller, lies below the corner `a`
    have corner : nerveEquiv b ≤ nerveEquiv a ∨ nerveEquiv c ≤ nerveEquiv a :=
      (le_total (nerveEquiv b) (nerveEquiv c)).imp
        (fun bc => le_of_isPullbackSquare sq (nerveEquiv b) le_rfl bc)
        (fun cb => le_of_isPullbackSquare sq (nerveEquiv c) cb le_rfl)
    refine isPullbackSquare_of_le (lo.map clampNerve) (up.map clampNerve) ?_
    intro t tb tc
    have leB : t.val ≤ min (nerveEquiv b).val 1 :=
      (Fin.le_def.mp tb).trans (nerveEquiv_clampNerve b).le
    have leC : t.val ≤ min (nerveEquiv c).val 1 :=
      (Fin.le_def.mp tc).trans (nerveEquiv_clampNerve c).le
    have bound : t.val ≤ min (nerveEquiv a).val 1 := by
      rcases corner with ba | ca
      · have below : (nerveEquiv b).val ≤ (nerveEquiv a).val := Fin.le_def.mp ba
        omega
      · have below : (nerveEquiv c).val ≤ (nerveEquiv a).val := Fin.le_def.mp ca
        omega
    have le := bound.trans (nerveEquiv_clampNerve a).symm.le
    exact le

/-- The vertices `1` and `2` of `N(Fin 3)`, though distinct, have the same image under
`clampNerve`; so this map is far from being an identity. -/
theorem clampNerve_app_one_eq_app_two : clampNerve.app (op ⦋0⦌)
      (nerveEquiv.symm (1 : Fin 3) : (nerve (Fin 3)) _⦋0⦌) =
    clampNerve.app (op ⦋0⦌)
      (nerveEquiv.symm (2 : Fin 3) : (nerve (Fin 3)) _⦋0⦌) := by
  refine nerveEquiv.injective (Fin.ext ?_)
  exact rfl

end HT.Witnesses.AlgebraicTopology.Quasicategory.FibrationCategory.Basic
