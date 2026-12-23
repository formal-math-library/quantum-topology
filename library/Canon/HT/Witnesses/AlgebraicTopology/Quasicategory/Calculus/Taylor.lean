import Canon.AlgebraicTopology.Quasicategory.Calculus.Taylor
import Canon.AlgebraicTopology.Quasicategory.Calculus.Taylor.Sanity

universe u

open CategoryTheory
open MonoidalCategory CartesianMonoidalCategory MonoidalClosed
open Limits Simplicial Opposite
open SimplicialCategory SSet SSet.TaylorSanity

noncomputable section

namespace HT.Witnesses.AlgebraicTopology.Quasicategory.Calculus.Taylor

/-- The vertex with index `j` of a `d`-dimensional simplex. -/
def vtx {S : SSet.{u}} {d : ℕ} (z : S _⦋d⦌) (j : Fin (d + 1)) : S _⦋0⦌ :=
  S.map (SimplexCategory.const ⦋0⦌ ⦋d⦌ j).op z

theorem vtx_app {S M : SSet.{u}} (p : S ⟶ M) {d : ℕ} (z : S _⦋d⦌) (j : Fin (d + 1)) :
    p.app _ (vtx z j) = vtx (p.app _ z) j := by
  unfold vtx
  refine NatTrans.naturality_apply p _ z

theorem vtx_map {S : SSet.{u}} {c d : ℕ} (r : ⦋c⦌ ⟶ ⦋d⦌) (z : S _⦋d⦌) (j : Fin (c + 1)) :
    vtx (S.map r.op z) j = vtx z (r.toOrderHom j) := by
  unfold vtx
  simp only [← Functor.map_comp_apply, ← op_comp, SimplexCategory.const_comp]

theorem vtx_zero {S : SSet.{u}} (z : S _⦋0⦌) (j : Fin 1) : vtx z j = z := by
  obtain rfl : j = 0 := Subsingleton.elim _ _
  rw [vtx, SimplexCategory.const_eq_id, op_id, Functor.map_id_apply]

/-- The degenerate edge at a vertex. -/
def degEdge {S : SSet.{u}} (v : S _⦋0⦌) : S _⦋1⦌ :=
  S.map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op v

theorem vtx_degEdge {S : SSet.{u}} (v : S _⦋0⦌) (j : Fin 2) : vtx (degEdge v) j = v :=
  (vtx_map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0) v j).trans (vtx_zero v _)

theorem yonedaEquiv_symm_app_vtx {S : SSet.{u}} {d : ℕ} (z : S _⦋d⦌) (j : Fin (d + 1)) :
    (yonedaEquiv.symm z).app _ (stdSimplex.obj₀Equiv.symm j) = vtx z j := rfl

/-- `M` is *separated* if a map into `M` is determined by its values on vertices. -/
def Sep (M : SSet.{u}) : Prop :=
  ∀ ⦃S : SSet.{u}⦄ (p q : S ⟶ M), (∀ v : S _⦋0⦌, p.app _ v = q.app _ v) → p = q

theorem Sep.ext {M : SSet.{u}} (hM : Sep M) {d : ℕ} {z w : M _⦋d⦌}
    (same : ∀ j, vtx z j = vtx w j) : z = w := by
  refine yonedaEquiv.symm.injective (hM _ _ fun v => ?_)
  obtain ⟨j, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective v
  exact same j

/-- Thinness of `M` with respect to a transitive relation `R` on its vertices: `M` is separated,
every edge has `R`-related endpoints, and any function on vertices taking edges to related pairs
extends to a (necessarily unique) map into `M`. -/
structure Thin (M : SSet.{u}) where
  /-- The relation on vertices. -/
  R : M _⦋0⦌ → M _⦋0⦌ → Prop
  sep : Sep M
  rel (t : M _⦋1⦌) : R (vtx t 0) (vtx t 1)
  trans {v₀ v₁ v₂ : M _⦋0⦌} : R v₀ v₁ → R v₁ v₂ → R v₀ v₂
  /-- The map extending a relation-preserving function on vertices. -/
  lift {A : SSet.{u}} (m : A _⦋0⦌ → M _⦋0⦌)
    (hm : ∀ t : A _⦋1⦌, R (m (vtx t 0)) (m (vtx t 1))) : A ⟶ M
  lift_app {A : SSet.{u}} (m : A _⦋0⦌ → M _⦋0⦌)
    (hm : ∀ t : A _⦋1⦌, R (m (vtx t 0)) (m (vtx t 1))) (v : A _⦋0⦌) :
    (lift m hm).app _ v = m v

theorem Thin.refl {M : SSet.{u}} (H : Thin M) (v : M _⦋0⦌) : H.R v v := by
  have loop := H.rel (degEdge v)
  rwa [vtx_degEdge, vtx_degEdge] at loop

theorem Thin.rel_app {S M : SSet.{u}} (H : Thin M) (p : S ⟶ M) (t : S _⦋1⦌) :
    H.R (p.app _ (vtx t 0)) (p.app _ (vtx t 1)) := by
  rw [vtx_app, vtx_app]
  exact H.rel (p.app _ t)

theorem nerve_vtx {L : Type u} [Preorder L] {d : ℕ} (z : (nerve L) _⦋d⦌) (j : Fin (d + 1)) :
    nerveEquiv (vtx z j) = z.obj j := rfl

theorem nerve_ext {L : Type u} [Preorder L] {d : ℕ} {z w : (nerve L) _⦋d⦌}
    (same : ∀ j, z.obj j = w.obj j) : z = w := by
  refine _root_.CategoryTheory.Functor.ext same ?_
  intro _ _ _
  exact Subsingleton.elim _ _

/-- What a function on vertices, monotone along edges, does to `d`-simplices. -/
def nerveLiftApp {L : Type u} [Preorder L] {S : SSet.{u}} (m : S _⦋0⦌ → L)
    (hm : ∀ t : S _⦋1⦌, m (vtx t 0) ≤ m (vtx t 1)) (d : ℕ) (z : S _⦋d⦌) : (nerve L) _⦋d⦌ :=
  Monotone.functor (f := fun j : Fin (d + 1) => m (vtx z j)) (fun i j hij => by
    have step := hm (S.map (SimplexCategory.mkOfLe i j hij).op z)
    rw [vtx_map, vtx_map] at step
    exact step)

/-- The nerve of a preorder is thin for the order relation. -/
def thinNerve (L : Type u) [Preorder L] : Thin (nerve L) where
  R v w := nerveEquiv v ≤ nerveEquiv w
  sep S p q agree := by
    refine NatTrans.ext (funext fun c => ConcreteCategory.hom_ext _ _ fun z => ?_)
    exact nerve_ext fun j => by
      rw [← nerve_vtx, ← nerve_vtx, ← vtx_app, ← vtx_app, agree]
  rel t := leOfHom (t.map (homOfLE (Fin.zero_le 1)))
  trans h₀₁ h₁₂ := le_trans h₀₁ h₁₂
  lift {S} m hm :=
    { app c := ↾fun z => nerveLiftApp (fun v => nerveEquiv (m v)) hm c.unop.len z
      naturality := by
        rintro ⟨⟨c⟩⟩ ⟨⟨d⟩⟩ r
        refine ConcreteCategory.hom_ext _ _ fun z => ?_
        exact nerve_ext fun j => by
          change nerveEquiv (m (vtx (S.map r.unop.op z) j)) = nerveEquiv (m (vtx z _))
          rw [vtx_map]
          rfl }
  lift_app m hm v := by
    refine nerveEquiv.injective ?_
    change nerveEquiv (m (vtx v 0)) = _
    rw [vtx_zero]

/-- The only vertex of `Δ[0]`. -/
abbrev pt : (Δ[0] : SSet.{u}) _⦋0⦌ :=
  stdSimplex.obj₀Equiv.symm 0

theorem eq_pt (v : (Δ[0] : SSet.{u}) _⦋0⦌) : v = pt :=
  stdSimplex.obj₀Equiv.injective (Subsingleton.elim (α := Fin 1) _ _)

theorem comp_app_apply {S M N : SSet.{u}} (p : S ⟶ M) (q : M ⟶ N) {c : SimplexCategoryᵒᵖ}
    (z : S.obj c) : (p ≫ q).app _ z = q.app _ (p.app _ z) := rfl

theorem yonedaEquiv_symm_app_zero {S : SSet.{u}} (v : S _⦋0⦌)
    (o : (Δ[0] : SSet.{u}) _⦋0⦌) : (yonedaEquiv.symm v).app _ o = v := by
  obtain rfl := eq_pt o
  exact (yonedaEquiv_symm_app_vtx v 0).trans (vtx_zero v 0)

theorem yonedaEquiv_symm_comp' {S M : SSet.{u}} {d : ℕ} (z : S _⦋d⦌) (p : S ⟶ M) :
    yonedaEquiv.symm z ≫ p = yonedaEquiv.symm (p.app _ z) := by
  refine yonedaEquiv.injective ?_
  rw [yonedaEquiv_comp, Equiv.apply_symm_apply, Equiv.apply_symm_apply]

/-- `Δ[0]` is thin, any two vertices being related. -/
def thinPoint : Thin (Δ[0] : SSet.{u}) where
  R := fun _ _ => True
  sep _ _ _ _ := stdSimplex.isTerminalObj₀.hom_ext _ _
  rel _ := trivial
  trans _ _ := trivial
  lift {S} _ _ := stdSimplex.isTerminalObj₀.from S
  lift_app _ _ _ := Eq.trans (eq_pt _) (Eq.symm (eq_pt _))

theorem pullback_cond_app {S M B : SSet.{u}} (p : S ⟶ B) (q : M ⟶ B) {c : SimplexCategoryᵒᵖ}
    (w : (pullback p q).obj c) :
    p.app _ ((pullback.fst p q).app _ w) = q.app _ ((pullback.snd p q).app _ w) := by
  have sq := NatTrans.congr_app (pullback.condition (f := p) (g := q)) c
  exact ConcreteCategory.congr_hom sq w

theorem pullback_ext' {S M B : SSet.{u}} {f : S ⟶ B} {g : M ⟶ B} {d : ℕ}
    {z w : (pullback f g) _⦋d⦌}
    (hfst : (pullback.fst f g).app _ z = (pullback.fst f g).app _ w)
    (hsnd : (pullback.snd f g).app _ z = (pullback.snd f g).app _ w) : z = w := by
  refine yonedaEquiv.symm.injective (pullback.hom_ext ?_ ?_)
  · rw [yonedaEquiv_symm_comp', yonedaEquiv_symm_comp', hfst]
  · rw [yonedaEquiv_symm_comp', yonedaEquiv_symm_comp', hsnd]

/-- The vertex of a pullback given by two vertices lying over the same vertex of the base. -/
def pullbackVertex {S M B : SSet.{u}} {f : S ⟶ B} {g : M ⟶ B} (v : S _⦋0⦌) (w : M _⦋0⦌)
    (over : f.app _ v = g.app _ w) : (pullback f g) _⦋0⦌ :=
  yonedaEquiv (pullback.lift (yonedaEquiv.symm v) (yonedaEquiv.symm w)
    (by rw [yonedaEquiv_symm_comp', yonedaEquiv_symm_comp', over]))

theorem pullbackVertex_fst {S M B : SSet.{u}} {f : S ⟶ B} {g : M ⟶ B} (v : S _⦋0⦌)
    (w : M _⦋0⦌) (over : f.app _ v = g.app _ w) :
    (pullback.fst f g).app _ (pullbackVertex v w over) = v := by
  unfold pullbackVertex
  rw [← yonedaEquiv_comp, pullback.lift_fst, Equiv.apply_symm_apply]

theorem pullbackVertex_snd {S M B : SSet.{u}} {f : S ⟶ B} {g : M ⟶ B} (v : S _⦋0⦌)
    (w : M _⦋0⦌) (over : f.app _ v = g.app _ w) :
    (pullback.snd f g).app _ (pullbackVertex v w over) = w := by
  unfold pullbackVertex
  rw [← yonedaEquiv_comp, pullback.lift_snd, Equiv.apply_symm_apply]

/-- A pullback of thin simplicial sets over a separated base is thin, with vertices related
when both of their components are. -/
def thinPullback {S M B : SSet.{u}} (p : S ⟶ B) (q : M ⟶ B) (HS : Thin S) (HM : Thin M)
    (hB : Sep B) : Thin (pullback p q) where
  R v w := HS.R ((pullback.fst p q).app _ v) ((pullback.fst p q).app _ w) ∧
    HM.R ((pullback.snd p q).app _ v) ((pullback.snd p q).app _ w)
  sep N r s agree := by
    refine pullback.hom_ext (HS.sep _ _ fun v => ?_) (HM.sep _ _ fun v => ?_)
    · simp only [comp_app_apply, agree]
    · simp only [comp_app_apply, agree]
  rel t := ⟨HS.rel_app (pullback.fst p q) t, HM.rel_app (pullback.snd p q) t⟩
  trans h₀₁ h₁₂ := ⟨HS.trans h₀₁.1 h₁₂.1, HM.trans h₀₁.2 h₁₂.2⟩
  lift m hm := pullback.lift
    (HS.lift (fun v => (pullback.fst p q).app _ (m v)) fun t => (hm t).1)
    (HM.lift (fun v => (pullback.snd p q).app _ (m v)) fun t => (hm t).2)
    (hB _ _ fun v => by simp only [comp_app_apply, HS.lift_app, HM.lift_app, pullback_cond_app])
  lift_app m hm v := by
    refine pullback_ext' ?_ ?_
    · rw [← comp_app_apply, pullback.lift_fst, HS.lift_app]
    · rw [← comp_app_apply, pullback.lift_snd, HM.lift_app]

theorem sep_tensor {S M : SSet.{u}} (hS : Sep S) (hM : Sep M) : Sep (S ⊗ M) := by
  intro N p q agree
  refine CartesianMonoidalCategory.hom_ext _ _ (hS _ _ fun v => ?_) (hM _ _ fun v => ?_)
  · simp only [comp_app_apply, agree]
  · simp only [comp_app_apply, agree]

/-- A simplex of a product, given by its two coordinates. -/
abbrev pair {J S : SSet.{u}} {d : ℕ} (x : J _⦋d⦌) (z : S _⦋d⦌) : (J ⊗ S) _⦋d⦌ :=
  (x, z)

theorem vtx_pair {J S : SSet.{u}} {d : ℕ} (x : J _⦋d⦌) (z : S _⦋d⦌) (j : Fin (d + 1)) :
    vtx (pair x z) j = pair (vtx x j) (vtx z j) := rfl

theorem whiskerLeft_app_pair {J S M : SSet.{u}} (p : S ⟶ M) {d : ℕ} (x : J _⦋d⦌)
    (z : S _⦋d⦌) : (J ◁ p).app _ (pair x z) = pair x (p.app _ z) := rfl

/-- Data making `W` an exponential `M^J`: an object which represents the maps
`J ⊗ - ⟶ M`. -/
structure ExpData (W J M : SSet.{u}) where
  /-- Transposition, as a bijection. -/
  Φ {A : SSet.{u}} : (A ⟶ W) ≃ (J ⊗ A ⟶ M)
  nat {S N : SSet.{u}} (p : S ⟶ N) (q : N ⟶ W) : Φ (p ≫ q) = J ◁ p ≫ Φ q

namespace ExpData

variable {W J M : SSet.{u}} (D : ExpData W J M)

/-- Evaluates a vertex of `M^J` at a vertex of `J`. -/
def ev (x : J _⦋0⦌) (w : W _⦋0⦌) : M _⦋0⦌ :=
  (D.Φ (yonedaEquiv.symm w)).app _ (pair x pt)

theorem Φ_app {S : SSet.{u}} (p : S ⟶ W) (x : J _⦋0⦌) (v : S _⦋0⦌) :
    (D.Φ p).app _ (pair x v) = D.ev x (p.app _ v) := by
  rw [ev, ← yonedaEquiv_symm_comp', D.nat]
  rw [comp_app_apply, whiskerLeft_app_pair, yonedaEquiv_symm_app_zero]

theorem ext₀ (hM : Sep M) {w w' : W _⦋0⦌} (same : ∀ x, D.ev x w = D.ev x w') : w = w' := by
  refine yonedaEquiv.symm.injective ?_
  refine D.Φ.injective (hM _ _ fun c => ?_)
  rw [show c = pair c.1 c.2 from rfl, D.Φ_app, D.Φ_app, yonedaEquiv_symm_app_zero,
    yonedaEquiv_symm_app_zero, same]

theorem rel_ev (H : Thin M) (w : W _⦋0⦌) (t : J _⦋1⦌) :
    H.R (D.ev (vtx t 0) w) (D.ev (vtx t 1) w) := by
  have step := H.rel_app (D.Φ (yonedaEquiv.symm w)) (pair t (degEdge pt))
  rw [vtx_pair, vtx_pair, vtx_degEdge, vtx_degEdge] at step
  exact step

/-- Exponentials of thin simplicial sets are thin, for the pointwise relation. -/
def thin (H : Thin M) : Thin W where
  R w w' := ∀ x, H.R (D.ev x w) (D.ev x w')
  sep S p q agree := by
    refine D.Φ.injective (H.sep _ _ fun c => ?_)
    rw [show c = pair c.1 c.2 from rfl, D.Φ_app, D.Φ_app, agree]
  rel t x := by
    have step := H.rel_app (D.Φ (𝟙 W)) (pair (degEdge x) t)
    rw [vtx_pair, vtx_pair, vtx_degEdge, vtx_degEdge, D.Φ_app, D.Φ_app] at step
    exact step
  trans h₀₁ h₁₂ x := H.trans (h₀₁ x) (h₁₂ x)
  lift {S} m hm := D.Φ.symm (H.lift (fun c : (J ⊗ S) _⦋0⦌ => D.ev c.1 (m c.2)) fun t =>
    H.trans (hm t.2 (vtx t.1 0)) (D.rel_ev H (m (vtx t.2 1)) t.1))
  lift_app m hm v := by
    refine D.ext₀ H.sep fun x => ?_
    rw [← D.Φ_app, Equiv.apply_symm_apply, H.lift_app]

/-- The vertex of `M^J` which corresponds to a map `J ⟶ M`. -/
def vert (p : J ⟶ M) : W _⦋0⦌ :=
  yonedaEquiv (D.Φ.symm (fst J Δ[0] ≫ p))

theorem ev_vert (p : J ⟶ M) (x : J _⦋0⦌) : D.ev x (D.vert p) = p.app _ x := by
  rw [ev, vert, Equiv.symm_apply_apply, Equiv.apply_symm_apply]
  rfl

end ExpData

/-- Currying makes the internal hom `ihom J M` an exponential. -/
def expIhom (J M : SSet.{u}) : ExpData ((ihom J).obj M) J M where
  Φ := Equiv.mk uncurry curry curry_uncurry uncurry_curry
  nat p q := uncurry_natural_left p q

/-- So is the simplicial hom `sHom J M`. -/
def expSHom (J M : SSet.{u}) : ExpData (sHom J M) J M where
  Φ {S} := (Functor.functorHomEquiv J M S).trans (Functor.homObjEquiv J M S)
  nat _ _ := rfl

theorem expIhom_ev {J M : SSet.{u}} (x : J _⦋0⦌) (w : ((ihom J).obj M) _⦋0⦌) :
    (expIhom J M).ev x w = ((ihom.ev J).app M).app _ (pair x w) := by
  rw [ExpData.ev]
  change (uncurry (yonedaEquiv.symm w)).app _ (pair x pt) = _
  rw [uncurry_eq, comp_app_apply]
  rw [whiskerLeft_app_pair, yonedaEquiv_symm_app_zero]

theorem lift_const_ev_app {J M : SSet.{u}} (x : J _⦋0⦌) (w : ((ihom J).obj M) _⦋0⦌) :
    (lift (const x) (𝟙 _) ≫ (ihom.ev J).app M).app _ w = (expIhom J M).ev x w := by
  rw [expIhom_ev]
  change ((ihom.ev J).app M).app _ (pair ((const x).app _ w) w) = _
  rw [const_app_zero]

/-- The edge `v ⟶ w` of a thin simplicial set given by a relation `R v w`. -/
def edgeMap {M : SSet.{u}} (H : Thin M) {v w : M _⦋0⦌} (hvw : H.R v w) : Δ[1] ⟶ M :=
  H.lift (fun o => if stdSimplex.obj₀Equiv o = 0 then v else w) fun t => by
    have mono : stdSimplex.obj₀Equiv (vtx t 0) ≤ stdSimplex.obj₀Equiv (vtx t 1) :=
      stdSimplex.monotone_apply t (Fin.zero_le 1)
    generalize stdSimplex.obj₀Equiv (vtx t 0) = a at *
    generalize stdSimplex.obj₀Equiv (vtx t 1) = b at *
    fin_cases a <;> fin_cases b <;> simp_all [H.refl]

theorem edgeMap_zero {M : SSet.{u}} (H : Thin M) {v w : M _⦋0⦌} (hvw : H.R v w) :
    (edgeMap H hvw).app _ (stdSimplex.obj₀Equiv.symm 0) = v := by
  rw [edgeMap, H.lift_app]
  exact if_pos (Equiv.apply_symm_apply _ _)

theorem edgeMap_one {M : SSet.{u}} (H : Thin M) {v w : M _⦋0⦌} (hvw : H.R v w) :
    (edgeMap H hvw).app _ (stdSimplex.obj₀Equiv.symm 1) = w := by
  rw [edgeMap, H.lift_app]
  simp only [Equiv.apply_symm_apply]
  rfl

/-- A vertex of a thin simplicial set that lies below all vertices is initial. -/
theorem isHomInitial_of_thin {M : SSet.{u}} (H : Thin M) (v : M _⦋0⦌)
    (least : ∀ w, H.R v w) : IsHomInitial M v := by
  intro w
  let D := expIhom Δ[1] M
  let endAt (j : Fin 2) : (ihom Δ[1]).obj M ⟶ M :=
    lift (const (stdSimplex.obj₀Equiv.symm j)) (𝟙 _) ≫ (ihom.ev Δ[1]).app M
  let ends : (ihom Δ[1]).obj M ⟶ M ⊗ M := lift (endAt 0) (endAt 1)
  let base : Δ[0] ⟶ M ⊗ M := lift (const v) (const w)
  change trivialFibrations (toUnit (pullback ends base))
  have endAt_app (j : Fin 2) (z : ((ihom Δ[1]).obj M) _⦋0⦌) :
      (endAt j).app _ z = D.ev (stdSimplex.obj₀Equiv.symm j) z :=
    lift_const_ev_app _ z
  have ends_app (z : ((ihom Δ[1]).obj M) _⦋0⦌) : ends.app _ z =
      pair (D.ev (stdSimplex.obj₀Equiv.symm 0) z) (D.ev (stdSimplex.obj₀Equiv.symm 1) z) :=
    Prod.ext (endAt_app 0 z) (endAt_app 1 z)
  have point_app (a : M _⦋0⦌) (o : (Δ[0] : SSet.{u}) _⦋0⦌) :
      (const a : Δ[0] ⟶ M).app _ o = a := by
    rw [const_app_zero]
  have base_app (o : (Δ[0] : SSet.{u}) _⦋0⦌) : base.app _ o = pair v w :=
    Prod.ext (point_app v o) (point_app w o)
  -- The endpoints of a vertex of the mapping space are `v` and `w`.
  have endpoints (m : (pullback ends base) _⦋0⦌) :
      pair (D.ev (stdSimplex.obj₀Equiv.symm 0) ((pullback.fst ends base).app _ m))
        (D.ev (stdSimplex.obj₀Equiv.symm 1) ((pullback.fst ends base).app _ m)) = pair v w :=
    (ends_app ((pullback.fst ends base).app _ m)).symm.trans
      ((pullback_cond_app ends base m).trans (base_app _))
  have start (m : (pullback ends base) _⦋0⦌) :
      D.ev (stdSimplex.obj₀Equiv.symm 0) ((pullback.fst ends base).app _ m) = v := by
    have both := endpoints m
    exact congrArg Prod.fst both
  have finish (m : (pullback ends base) _⦋0⦌) :
      D.ev (stdSimplex.obj₀Equiv.symm 1) ((pullback.fst ends base).app _ m) = w := by
    have both := endpoints m
    exact congrArg Prod.snd both
  -- So any two vertices of the mapping space agree.
  have single (m m' : (pullback ends base) _⦋0⦌) : m = m' := by
    refine pullback_ext' (D.ext₀ H.sep fun o => ?_) ((eq_pt _).trans (eq_pt _).symm)
    rcases stdSimplex.obj₀Equiv.symm.surjective o with ⟨e, rfl⟩
    have split : e = 0 ∨ e = 1 := by fin_cases e <;> simp
    rcases split with rfl | rfl
    · exact (start m).trans (start m').symm
    · exact (finish m).trans (finish m').symm
  -- There is a vertex, since `v` is related to `w`.
  let m₀ : (pullback ends base) _⦋0⦌ := pullbackVertex (D.vert (edgeMap H (least w))) pt (by
    rw [ends_app, base_app, D.ev_vert, D.ev_vert, edgeMap_zero, edgeMap_one])
  have HP : Thin (pullback ends base) :=
    thinPullback _ _ (D.thin H) thinPoint (sep_tensor H.sep H.sep)
  have final : IsTerminal (pullback ends base) := IsTerminal.ofUniqueHom
    (fun S => HP.lift (fun _ => m₀) fun _ => HP.refl _)
    fun S r => HP.sep _ _ fun a => single _ _
  have iso : IsIso (toUnit (pullback ends base)) :=
    ⟨⟨final.from _, final.hom_ext _ _,
      CartesianMonoidalCategory.isTerminalTensorUnit.hom_ext _ _⟩⟩
  refine MorphismProperty.rlp_of_isIso _ _

theorem ExpData.ev_symm_app {W J M S : SSet.{u}} (D : ExpData W J M) (r : J ⊗ S ⟶ M)
    (x : J _⦋0⦌) (v : S _⦋0⦌) :
    D.ev x ((D.Φ.symm r).app _ v) = r.app _ (pair x v) := by
  rw [← D.Φ_app, Equiv.apply_symm_apply]

theorem expIhom_ev_map {J M N : SSet.{u}} (q : M ⟶ N) (x : J _⦋0⦌)
    (w : ((ihom J).obj M) _⦋0⦌) :
    (expIhom J N).ev x (((ihom J).map q).app _ w) =
      q.app _ ((expIhom J M).ev x w) := by
  refine (expIhom_ev x _).trans ?_
  rw [expIhom_ev]
  have sq := NatTrans.congr_app (ihom.ev_naturality J q) (op ⦋0⦌)
  exact ConcreteCategory.congr_hom sq (@pair J ((ihom J).obj M) 0 x w)

theorem evS_evVertex (M : SSet.{u}) (j : Fin 2) (w : (sHom Δ[1] M) _⦋0⦌) :
    (expSHom Δ[0] M).ev pt ((M.evVertex j).app _ w) =
      (expSHom Δ[1] M).ev (stdSimplex.obj₀Equiv.symm j) w := by
  change (expSHom Δ[1] M).ev
    ((const (stdSimplex.obj₀Equiv.symm j) : Δ[0] ⟶ Δ[1]).app _ pt) w = _
  rw [const_app_zero]

theorem evS_toE (M : SSet.{u}) (v : M _⦋0⦌) :
    (expSHom Δ[0] M).ev pt (M.toEHomStdSimplexZero.app _ v) = v := by
  obtain ⟨s, hs⟩ : ∃ s : op ⦋0⦌ ⟶ op ⦋0⦌,
      (expSHom Δ[0] M).ev pt (M.toEHomStdSimplexZero.app _ v) = M.map s v := ⟨_, rfl⟩
  have trivial_s : s = 𝟙 _ := Quiver.Hom.unop_inj (Subsingleton.elim _ _)
  rw [hs, trivial_s, Functor.map_id_apply]

section Cocone

variable {J M : SSet.{u}} (f : J ⟶ M)

theorem cocone_leg (c : (coconeSpace f) _⦋0⦌) (x : J _⦋0⦌) :
    (expSHom Δ[1] M).ev (stdSimplex.obj₀Equiv.symm 0) ((expIhom J _).ev x (coconeLegs c)) =
        f.app _ x ∧
      (expSHom Δ[1] M).ev (stdSimplex.obj₀Equiv.symm 1) ((expIhom J _).ev x (coconeLegs c)) =
        coconeApex c := by
  have over := pullback_cond_app _ _ c
  have diag : diagramVertex (f ≫ M.toEHomStdSimplexZero) =
      (expIhom J (sHom Δ[0] M)).vert (f ≫ M.toEHomStdSimplexZero) := rfl
  refine ⟨?_, ?_⟩
  · have start : ((ihom J).map (M.evVertex 0)).app _ (coconeLegs c) =
        (const (diagramVertex (f ≫ M.toEHomStdSimplexZero))).app _
          (coconeApex c) :=
      congrArg Prod.fst over
    have at_x := congrArg (fun z => (expSHom Δ[0] M).ev pt ((expIhom J _).ev x z)) start
    dsimp only at at_x
    rw [expIhom_ev_map, evS_evVertex] at at_x
    rw [const_app_zero, diag, ExpData.ev_vert, comp_app_apply, evS_toE] at at_x
    exact at_x
  · have finish : ((ihom J).map (M.evVertex 1)).app _ (coconeLegs c) =
        ((expIhom J (sHom Δ[0] M)).Φ.symm
          (snd J M ≫ M.toEHomStdSimplexZero)).app _ (coconeApex c) :=
      congrArg Prod.snd over
    have at_x := congrArg (fun z => (expSHom Δ[0] M).ev pt ((expIhom J _).ev x z)) finish
    dsimp only at at_x
    rw [expIhom_ev_map, evS_evVertex, ExpData.ev_symm_app, comp_app_apply] at at_x
    exact at_x.trans (evS_toE M _)

variable (H : Thin M)

/-- The cocone space of a diagram in a thin simplicial set is again thin. -/
def thinCocone : Thin (coconeSpace f) :=
  thinPullback _ _
    ((expIhom J _).thin <| (expSHom Δ[1] M).thin H) H <|
    sep_tensor ((expIhom J _).thin <| (expSHom Δ[0] M).thin H).sep
      ((expIhom J _).thin <| (expSHom Δ[0] M).thin H).sep

/-- Over a thin simplicial set, cocones are related as soon as their apexes are. -/
theorem thinCocone_rel (c c' : (coconeSpace f) _⦋0⦌)
    (apex : H.R (coconeApex c) (coconeApex c')) : (thinCocone f H).R c c' := by
  refine ⟨fun x o => ?_, apex⟩
  rcases stdSimplex.obj₀Equiv.symm.surjective o with ⟨e, rfl⟩
  change H.R
    ((expSHom Δ[1] M).ev _ ((expIhom J _).ev x (coconeLegs c)))
    ((expSHom Δ[1] M).ev _ ((expIhom J _).ev x (coconeLegs c')))
  have leg := cocone_leg f c x
  have leg' := cocone_leg f c' x
  have split : e = 0 ∨ e = 1 := by fin_cases e <;> simp
  rcases split with rfl | rfl
  · rw [leg.1, leg'.1]
    exact H.refl _
  · rw [leg.2, leg'.2]
    exact apex

/-- Over a thin simplicial set, a cocone is a colimit if its apex lies below the apex of every
cocone. -/
theorem isColimitCocone_of_thin (c : (coconeSpace f) _⦋0⦌)
    (least : ∀ c' : (coconeSpace f) _⦋0⦌, H.R (coconeApex c) (coconeApex c')) :
    IsColimitCocone c := by
  refine isHomInitial_of_thin (thinCocone f H) c fun c' => ?_
  exact thinCocone_rel f H c c' (least c')

variable (b : M _⦋0⦌) (above : ∀ x : J _⦋0⦌, H.R (f.app _ x) b)

/-- The family of edges `f x ⟶ b` that forms the legs of the cocone with apex `b`. -/
def coconeLegsHom : J ⟶ sHom Δ[1] M :=
  ((expSHom Δ[1] M).thin H).lift (fun x => (expSHom Δ[1] M).vert (edgeMap H (above x)))
    fun t o => by
      rcases stdSimplex.obj₀Equiv.symm.surjective o with ⟨e, rfl⟩
      have split : e = 0 ∨ e = 1 := by fin_cases e <;> simp
      rcases split with rfl | rfl
      · rw [ExpData.ev_vert, ExpData.ev_vert, edgeMap_zero, edgeMap_zero]
        exact H.rel_app f t
      · rw [ExpData.ev_vert, ExpData.ev_vert, edgeMap_one, edgeMap_one]
        exact H.refl b

theorem coconeLegsHom_ev (x : J _⦋0⦌) (j : Fin 2) :
    (expSHom Δ[1] M).ev (stdSimplex.obj₀Equiv.symm j)
        ((expIhom J _).ev x ((expIhom J _).vert (coconeLegsHom f H b above))) =
      if j = 0 then f.app _ x else b := by
  rw [ExpData.ev_vert]
  rw [coconeLegsHom]
  erw [Thin.lift_app]
  rw [ExpData.ev_vert]
  have split : j = 0 ∨ j = 1 := by fin_cases j <;> simp
  rcases split with rfl | rfl
  · rw [edgeMap_zero]
    rfl
  · rw [edgeMap_one]
    rfl

theorem mkCocone_cond :
    (lift ((ihom J).map (M.evVertex 0)) ((ihom J).map (M.evVertex 1))).app _
        ((expIhom J _).vert (coconeLegsHom f H b above)) =
      (lift (const (diagramVertex (f ≫ M.toEHomStdSimplexZero)))
        (curry (snd J M ≫ M.toEHomStdSimplexZero))).app _ b := by
  have diag : diagramVertex (f ≫ M.toEHomStdSimplexZero) =
      (expIhom J (sHom Δ[0] M)).vert (f ≫ M.toEHomStdSimplexZero) := rfl
  have sepPt := ((expSHom Δ[0] M).thin H).sep
  refine Prod.ext ?_ ?_
  · change ((ihom J).map (M.evVertex 0)).app _
        ((expIhom J _).vert (coconeLegsHom f H b above)) =
      (const (diagramVertex (f ≫ M.toEHomStdSimplexZero))).app _ b
    refine (expIhom J _).ext₀ sepPt fun x => (expSHom Δ[0] M).ext₀ H.sep fun o => ?_
    rw [eq_pt o, expIhom_ev_map, evS_evVertex, coconeLegsHom_ev]
    rw [const_app_zero, diag, ExpData.ev_vert, comp_app_apply, evS_toE]
    rfl
  · change ((ihom J).map (M.evVertex 1)).app _
        ((expIhom J _).vert (coconeLegsHom f H b above)) =
      ((expIhom J (sHom Δ[0] M)).Φ.symm (snd J M ≫ M.toEHomStdSimplexZero)).app _ b
    refine (expIhom J _).ext₀ sepPt fun x => (expSHom Δ[0] M).ext₀ H.sep fun o => ?_
    rw [eq_pt o, expIhom_ev_map, evS_evVertex, coconeLegsHom_ev]
    rw [ExpData.ev_symm_app, comp_app_apply, evS_toE]
    rfl

/-- For a vertex `b` above all values of a diagram in a thin simplicial set, the cocone with
apex `b`. -/
def mkCocone : (coconeSpace f) _⦋0⦌ :=
  pullbackVertex
    ((expIhom J _).vert (coconeLegsHom f H b above)) b
    (mkCocone_cond f H b above)

theorem coconeApex_mkCocone : coconeApex (mkCocone f H b above) = b := by
  refine pullbackVertex_snd _ _ _

end Cocone

theorem vtx_yonedaEquiv {S : SSet.{u}} {d : ℕ} (p : Δ[d] ⟶ S) (j : Fin (d + 1)) :
    vtx (yonedaEquiv p) j = p.app _ (stdSimplex.obj₀Equiv.symm j) := by
  have value := yonedaEquiv_symm_app_vtx (yonedaEquiv p) j
  rw [Equiv.symm_apply_apply] at value
  exact value.symm

/-- The face `δ 1` of an edge, its source, is vertex `0`. -/
theorem δ_one_eq_vtx {S : SSet.{u}} (t : S _⦋1⦌) : S.δ 1 t = vtx t 0 := by
  have face := congrArg (fun r : ⦋0⦌ ⟶ ⦋1⦌ => S.map r.op t) SimplexCategory.δ_one_eq_const
  exact face

/-- The face `δ 0` of an edge, its target, is vertex `1`. -/
theorem δ_zero_eq_vtx {S : SSet.{u}} (t : S _⦋1⦌) : S.δ 0 t = vtx t 1 := by
  have face := congrArg (fun r : ⦋0⦌ ⟶ ⦋1⦌ => S.map r.op t) SimplexCategory.δ_zero_eq_const
  exact face

/-- The apex of a cocone in a thin simplicial set is above each value of the diagram. -/
theorem rel_coconeApex {J M : SSet.{u}} {f : J ⟶ M} (H : Thin M)
    (c : (coconeSpace f) _⦋0⦌) (x : J _⦋0⦌) :
    H.R (f.app _ x) (coconeApex c) := by
  obtain ⟨start, finish⟩ := cocone_leg f c x
  have step := ExpData.rel_ev (expSHom Δ[1] M) H ((expIhom J _).ev x (coconeLegs c))
    (yonedaEquiv (𝟙 Δ[1]))
  rw [vtx_yonedaEquiv, vtx_yonedaEquiv] at step
  erw [start, finish] at step
  exact step

/-- Thinness passes to full subcomplexes. -/
def thinFull {M : SSet.{u}} (H : Thin M) (P : M _⦋0⦌ → Prop) :
    Thin (fullSubcomplex M P : SSet.{u}) where
  R v w := H.R v.1 w.1
  sep S p q agree := by
    refine (cancel_mono (fullSubcomplex M P).ι).1 (H.sep _ _ ?_)
    intro v
    exact congrArg Subtype.val (agree v)
  rel t := H.rel_app (fullSubcomplex M P).ι t
  trans := H.trans
  lift m hm := Subcomplex.lift (H.lift (fun v => (m v).1) hm) (by
    rintro c _ ⟨z, rfl⟩ r
    rw [← NatTrans.naturality_apply, H.lift_app]
    simpa only [id_apply, CategoryTheory.Functor.map_id, op_id]
      using (m _).2 (𝟙 _))
  lift_app m hm v := Subtype.ext (H.lift_app _ _ v)

theorem Thin.rel_map {S M : SSet.{u}} (HS : Thin S) (HM : Thin M) (p : S ⟶ M)
    {v w : S _⦋0⦌} (hvw : HS.R v w) : HM.R (p.app _ v) (p.app _ w) := by
  have step := HM.rel_app p (yonedaEquiv (edgeMap HS hvw))
  rw [vtx_yonedaEquiv, vtx_yonedaEquiv, edgeMap_zero, edgeMap_one] at step
  exact step

/-- A vertex of a thin simplicial set that lies above all vertices is final. -/
theorem isHomTerminal_of_thin {M : SSet.{u}} (H : Thin M) (v : M _⦋0⦌)
    (greatest : ∀ w, H.R w v) : IsHomTerminal M v := by
  intro w
  let D := expIhom Δ[1] M
  let endAt (j : Fin 2) : (ihom Δ[1]).obj M ⟶ M :=
    lift (const (stdSimplex.obj₀Equiv.symm j)) (𝟙 _) ≫ (ihom.ev Δ[1]).app M
  let ends : (ihom Δ[1]).obj M ⟶ M ⊗ M := lift (endAt 0) (endAt 1)
  let base : Δ[0] ⟶ M ⊗ M := lift (const w) (const v)
  change trivialFibrations (toUnit (pullback ends base))
  have endAt_app (j : Fin 2) (z : ((ihom Δ[1]).obj M) _⦋0⦌) :
      (endAt j).app _ z = D.ev (stdSimplex.obj₀Equiv.symm j) z :=
    lift_const_ev_app _ z
  have ends_app (z : ((ihom Δ[1]).obj M) _⦋0⦌) : ends.app _ z =
      pair (D.ev (stdSimplex.obj₀Equiv.symm 0) z) (D.ev (stdSimplex.obj₀Equiv.symm 1) z) :=
    Prod.ext (endAt_app 0 z) (endAt_app 1 z)
  have point_app (a : M _⦋0⦌) (o : (Δ[0] : SSet.{u}) _⦋0⦌) :
      (const a : Δ[0] ⟶ M).app _ o = a := by
    rw [const_app_zero]
  have base_app (o : (Δ[0] : SSet.{u}) _⦋0⦌) : base.app _ o = pair w v :=
    Prod.ext (point_app w o) (point_app v o)
  -- Vertices of the mapping space are edges from `w` to `v`.
  have endpoints (m : (pullback ends base) _⦋0⦌) :
      pair (D.ev (stdSimplex.obj₀Equiv.symm 0) ((pullback.fst ends base).app _ m))
        (D.ev (stdSimplex.obj₀Equiv.symm 1) ((pullback.fst ends base).app _ m)) = pair w v :=
    (ends_app ((pullback.fst ends base).app _ m)).symm.trans
      ((pullback_cond_app ends base m).trans (base_app _))
  have start (m : (pullback ends base) _⦋0⦌) :
      D.ev (stdSimplex.obj₀Equiv.symm 0) ((pullback.fst ends base).app _ m) = w := by
    have both := endpoints m
    exact congrArg Prod.fst both
  have finish (m : (pullback ends base) _⦋0⦌) :
      D.ev (stdSimplex.obj₀Equiv.symm 1) ((pullback.fst ends base).app _ m) = v := by
    have both := endpoints m
    exact congrArg Prod.snd both
  -- Thinness leaves room for only one of them.
  have single (m m' : (pullback ends base) _⦋0⦌) : m = m' := by
    refine pullback_ext' (D.ext₀ H.sep fun o => ?_) ((eq_pt _).trans (eq_pt _).symm)
    rcases stdSimplex.obj₀Equiv.symm.surjective o with ⟨e, rfl⟩
    have split : e = 0 ∨ e = 1 := by fin_cases e <;> simp
    rcases split with rfl | rfl
    · exact (start m).trans (start m').symm
    · exact (finish m).trans (finish m').symm
  -- One exists, since `w` is related to `v`.
  let m₀ : (pullback ends base) _⦋0⦌ := pullbackVertex (D.vert (edgeMap H (greatest w))) pt (by
    rw [ends_app, base_app, D.ev_vert, D.ev_vert, edgeMap_zero, edgeMap_one])
  have HP : Thin (pullback ends base) :=
    thinPullback _ _ (D.thin H) thinPoint (sep_tensor H.sep H.sep)
  have final : IsTerminal (pullback ends base) := IsTerminal.ofUniqueHom
    (fun S => HP.lift (fun _ => m₀) fun _ => HP.refl _)
    fun S r => HP.sep _ _ fun a => single _ _
  have iso : IsIso (toUnit (pullback ends base)) :=
    ⟨⟨final.from _, final.hom_ext _ _,
      CartesianMonoidalCategory.isTerminalTensorUnit.hom_ext _ _⟩⟩
  refine MorphismProperty.rlp_of_isIso _ _

section Cone

variable {K : SSet.{u}} {X : SSet.{u}}
  (p : K ⟶ X)

theorem cone_leg (c : (coneSpace p) _⦋0⦌) (x : K _⦋0⦌) :
    (expSHom Δ[1] X).ev (stdSimplex.obj₀Equiv.symm 0) ((expIhom K _).ev x (coneLegs c)) =
        coneApex c ∧
      (expSHom Δ[1] X).ev (stdSimplex.obj₀Equiv.symm 1) ((expIhom K _).ev x (coneLegs c)) =
        p.app _ x := by
  have square := pullback_cond_app _ _ c
  have source : ((ihom K).map (X.evVertex 0)).app _ (coneLegs c) =
      ((expIhom K (sHom Δ[0] X)).Φ.symm
        (snd K X ≫ X.toEHomStdSimplexZero)).app _ (coneApex c) := congrArg Prod.fst square
  have target : ((ihom K).map (X.evVertex 1)).app _ (coneLegs c) =
      (const (diagramVertex
        (p ≫ X.toEHomStdSimplexZero))).app _ (coneApex c) := congrArg Prod.snd square
  have diag : diagramVertex (p ≫ X.toEHomStdSimplexZero) =
      (expIhom K (sHom Δ[0] X)).vert (p ≫ X.toEHomStdSimplexZero) := rfl
  refine ⟨?_, ?_⟩
  · have value := congrArg (fun l => (expSHom Δ[0] X).ev pt ((expIhom K _).ev x l)) source
    dsimp only at value
    rw [expIhom_ev_map, evS_evVertex, ExpData.ev_symm_app, comp_app_apply] at value
    exact value.trans (evS_toE X _)
  · have value := congrArg (fun l => (expSHom Δ[0] X).ev pt ((expIhom K _).ev x l)) target
    dsimp only at value
    rw [expIhom_ev_map, evS_evVertex] at value
    rw [const_app_zero, diag, ExpData.ev_vert, comp_app_apply, evS_toE] at value
    exact value

variable (H : Thin X)

/-- If `X` is thin, then so is the space of cones over any diagram in `X`. -/
def thinCone :
    Thin (coneSpace p) :=
  thinPullback _ _ ((expIhom K _).thin ((expSHom Δ[1] X).thin H)) H <|
    sep_tensor ((expIhom K _).thin ((expSHom Δ[0] X).thin H)).sep
      ((expIhom K _).thin ((expSHom Δ[0] X).thin H)).sep

/-- For thin `X`, the relation between two cones follows from the relation between their
apexes. -/
theorem thinCone_rel (c c' : (coneSpace p) _⦋0⦌)
    (apex : H.R (coneApex c) (coneApex c')) : (thinCone p H).R c c' := by
  refine ⟨fun x o => ?_, apex⟩
  rcases stdSimplex.obj₀Equiv.symm.surjective o with ⟨e, rfl⟩
  change H.R
    ((expSHom Δ[1] X).ev _ ((expIhom K _).ev x (coneLegs c)))
    ((expSHom Δ[1] X).ev _ ((expIhom K _).ev x (coneLegs c')))
  have leg := cone_leg p c x
  have leg' := cone_leg p c' x
  have split : e = 0 ∨ e = 1 := by fin_cases e <;> simp
  rcases split with rfl | rfl
  · rw [leg.1, leg'.1]
    exact apex
  · rw [leg.2, leg'.2]
    exact H.refl _

/-- For thin `X`, a cone is a limit as soon as every apex of a cone lies below its apex. -/
theorem isLimitCone_of_thin (c : (coneSpace p) _⦋0⦌)
    (greatest : ∀ c' : (coneSpace p) _⦋0⦌, H.R (coneApex c') (coneApex c)) :
    IsLimitCone c := by
  refine isHomTerminal_of_thin (thinCone p H) c fun c' => ?_
  exact thinCone_rel p H c' c (greatest c')

variable (a : X _⦋0⦌) (below : ∀ x : K _⦋0⦌, H.R a (p.app _ x))

/-- The family of edges `a ⟶ p k`, assembled into the legs of a cone with apex `a`. -/
def coneLegsHom : K ⟶ sHom Δ[1] X :=
  ((expSHom Δ[1] X).thin H).lift (fun x => (expSHom Δ[1] X).vert (edgeMap H (below x)))
    fun t o => by
      rcases stdSimplex.obj₀Equiv.symm.surjective o with ⟨e, rfl⟩
      have split : e = 0 ∨ e = 1 := by fin_cases e <;> simp
      rcases split with rfl | rfl
      · rw [ExpData.ev_vert, ExpData.ev_vert, edgeMap_zero, edgeMap_zero]
        exact H.refl a
      · rw [ExpData.ev_vert, ExpData.ev_vert, edgeMap_one, edgeMap_one]
        exact H.rel_app p t

theorem coneLegsHom_ev (x : K _⦋0⦌) (j : Fin 2) :
    (expSHom Δ[1] X).ev (stdSimplex.obj₀Equiv.symm j)
        ((expIhom K _).ev x ((expIhom K _).vert (coneLegsHom p H a below))) =
      if j = 0 then a else p.app _ x := by
  rw [ExpData.ev_vert]
  rw [coneLegsHom]
  erw [Thin.lift_app]
  rw [ExpData.ev_vert]
  have split : j = 0 ∨ j = 1 := by fin_cases j <;> simp
  rcases split with rfl | rfl
  · rw [edgeMap_zero]
    rfl
  · rw [edgeMap_one]
    rfl

theorem mkCone_cond :
    (lift ((ihom K).map (X.evVertex 0))
        ((ihom K).map (X.evVertex 1))).app _ ((expIhom K _).vert (coneLegsHom p H a below)) =
      (lift (curry (snd K X ≫ X.toEHomStdSimplexZero)) (const (diagramVertex
        (p ≫ X.toEHomStdSimplexZero)))).app _ a := by
  have diag : diagramVertex (p ≫ X.toEHomStdSimplexZero) =
      (expIhom K (sHom Δ[0] X)).vert (p ≫ X.toEHomStdSimplexZero) := rfl
  have sepPt := ((expSHom Δ[0] X).thin H).sep
  refine Prod.ext ?_ ?_
  · change ((ihom K).map (X.evVertex 0)).app _
        ((expIhom K _).vert (coneLegsHom p H a below)) =
      ((expIhom K (sHom Δ[0] X)).Φ.symm
        (snd K X ≫ X.toEHomStdSimplexZero)).app _ a
    refine (expIhom K _).ext₀ sepPt fun x => (expSHom Δ[0] X).ext₀ H.sep fun o => ?_
    rw [eq_pt o, expIhom_ev_map, evS_evVertex, coneLegsHom_ev]
    rw [ExpData.ev_symm_app, comp_app_apply, evS_toE]
    rfl
  · change ((ihom K).map (X.evVertex 1)).app _
        ((expIhom K _).vert (coneLegsHom p H a below)) =
      (const (diagramVertex
        (p ≫ X.toEHomStdSimplexZero))).app _ a
    refine (expIhom K _).ext₀ sepPt fun x => (expSHom Δ[0] X).ext₀ H.sep fun o => ?_
    rw [eq_pt o, expIhom_ev_map, evS_evVertex, coneLegsHom_ev]
    rw [const_app_zero, diag, ExpData.ev_vert, comp_app_apply, evS_toE]
    rfl

/-- A vertex `a` below all values of the diagram is the apex of a cone, when `X` is thin. -/
def mkCone :
    (coneSpace p) _⦋0⦌ :=
  pullbackVertex
    ((expIhom K _).vert (coneLegsHom p H a below)) a
    (mkCone_cond p H a below)

theorem coneApex_mkCone : coneApex (mkCone p H a below) = a := by
  refine pullbackVertex_snd _ _ _

end Cone

/-- The apex of a cone in a thin simplicial set is related to each value of the
diagram. -/
theorem rel_coneApex {J M : SSet.{u}} {f : J ⟶ M} (H : Thin M)
    (c : (coneSpace f) _⦋0⦌) (x : J _⦋0⦌) :
    H.R (coneApex c) (f.app _ x) := by
  obtain ⟨start, finish⟩ := cone_leg f c x
  have step := ExpData.rel_ev (expSHom Δ[1] M) H ((expIhom J _).ev x (coneLegs c))
    (yonedaEquiv (𝟙 Δ[1]))
  rw [vtx_yonedaEquiv, vtx_yonedaEquiv] at step
  erw [start, finish] at step
  exact step

/-- An element `a` of a preorder, seen as a vertex of the nerve. -/
def nv {L : Type u} [Preorder L] (i : L) : (nerve L) _⦋0⦌ :=
  nerveEquiv.symm i

@[simp]
theorem nerveEquiv_nv {L : Type u} [Preorder L] (i : L) :
    nerveEquiv (nv i) = i :=
  Equiv.apply_symm_apply _ i

theorem lift_app_zero {S M N : SSet.{u}} (p : S ⟶ M) (q : S ⟶ N) (v : S _⦋0⦌) :
    (lift p q).app _ v = pair (p.app _ v) (q.app _ v) :=
  rfl

/-- On vertices, the legs map evaluates the legs. -/
theorem legsMap_app {J M : SSet.{u}} (l : ((ihom J).obj (sHom Δ[1] M)) _⦋0⦌)
    (o : (Δ[1] : SSet.{u}) _⦋0⦌) (x : J _⦋0⦌) :
    (SSet.legsMap l).app _ (pair o x) =
      (expSHom Δ[1] M).ev o ((expIhom J _).ev x l) := by
  have toPt : (lift (𝟙 J) (stdSimplex.isTerminalObj₀.from J)).app _ x = pair x pt :=
    Prod.ext rfl (eq_pt _)
  rw [SSet.legsMap, comp_app_apply, whiskerLeft_app_pair, comp_app_apply, toPt]
  exact (expIhom_ev o _).symm

theorem prodNerveMap_app {L B : Type u} [Preorder L] [Preorder B] (m : Fin 2 × B →o L)
    (j : Fin 2) (x : (nerve B) _⦋0⦌) :
    (prodNerveMap m).app _ (pair (stdSimplex.obj₀Equiv.symm j) x) =
      nv (m (j, nerveEquiv x)) := by
  apply nerveEquiv.injective
  rw [nerveEquiv_nv]
  rfl

theorem nerveIncl_comp_app {L : Type u} [Preorder L] {M : SSet.{u}} (d : nerve L ⟶ M)
    (U : Set L) (x : (nerve U) _⦋0⦌) :
    (nerveIncl U ≫ d).app _ x = d.app (op ⦋0⦌) (nv (nerveEquiv x).1) := by
  rw [comp_app_apply]
  congr 1
  refine nerve_ext fun j => ?_
  fin_cases j
  rfl

/-- Let `X` be thin. If `q t` lies below each vertex that is above all of `q(A)`, then `q` is a
colimit diagram under `A`. -/
theorem isColimitOver_of_thin {L : Type u} [PartialOrder L] {M : SSet.{u}} (H : Thin M)
    (d : nerve L ⟶ M) (U : Set L) (top : L) (upper : ∀ i ∈ U, i ≤ top)
    (least : ∀ v : M _⦋0⦌, (∀ i ∈ U, H.R (d.app (op ⦋0⦌) (nv i)) v) →
      H.R (d.app (op ⦋0⦌) (nv top)) v) :
    IsColimitOver d U top upper := by
  have above (x : (nerve U) _⦋0⦌) :
      H.R ((nerveIncl U ≫ d).app _ x) (d.app (op ⦋0⦌) (nv top)) := by
    rw [nerveIncl_comp_app]
    refine (thinNerve L).rel_map H d ?_
    change nerveEquiv (nv _) ≤ nerveEquiv (nv top)
    rw [nerveEquiv_nv, nerveEquiv_nv]
    exact upper _ (nerveEquiv x).2
  refine ⟨mkCocone _ H _ above, coconeApex_mkCocone _ _ _ _,
    H.sep _ _ fun z => ?_, isColimitCocone_of_thin _ H _ fun c' => ?_⟩
  · obtain ⟨o, x⟩ := z
    rcases stdSimplex.obj₀Equiv.symm.surjective o with ⟨e, rfl⟩
    have split : e = 0 ∨ e = 1 := by fin_cases e <;> simp
    have leg := cocone_leg (nerveIncl U ≫ d) (mkCocone _ H _ above) x
    rw [coconeApex_mkCocone] at leg
    have asPair : ((stdSimplex.obj₀Equiv.symm e, x) :
        ((Δ[1] : SSet.{u}) ⊗ nerve U) _⦋0⦌) = pair (stdSimplex.obj₀Equiv.symm e) x := rfl
    rw [asPair, legsMap_app, comp_app_apply, prodNerveMap_app]
    rcases split with rfl | rfl
    · rw [leg.1, nerveIncl_comp_app]
      rfl
    · rw [leg.2]
      rfl
  · rw [coconeApex_mkCocone]
    refine least (coconeApex c') fun i hi => ?_
    have step := rel_coconeApex H c' (nv (⟨i, hi⟩ : U))
    rwa [nerveIncl_comp_app, nerveEquiv_nv] at step

/-- Let `X` be thin. If `q b` lies above each vertex that is below all of `q(A)`, then `q` is a
limit diagram over `A`. -/
theorem isLimitOver_of_thin {L : Type u} [PartialOrder L] {M : SSet.{u}} (H : Thin M)
    (d : nerve L ⟶ M) (U : Set L) (bot : L) (lower : ∀ i ∈ U, bot ≤ i)
    (greatest : ∀ v : M _⦋0⦌, (∀ i ∈ U, H.R v (d.app (op ⦋0⦌) (nv i))) →
      H.R v (d.app (op ⦋0⦌) (nv bot))) :
    IsLimitOver d U bot lower := by
  have below (x : (nerve U) _⦋0⦌) :
      H.R (d.app (op ⦋0⦌) (nv bot)) ((nerveIncl U ≫ d).app _ x) := by
    rw [nerveIncl_comp_app]
    refine (thinNerve L).rel_map H d ?_
    change nerveEquiv (nv bot) ≤ nerveEquiv (nv _)
    rw [nerveEquiv_nv, nerveEquiv_nv]
    exact lower _ (nerveEquiv x).2
  refine ⟨mkCone _ H _ below, coneApex_mkCone _ _ _ _,
    H.sep _ _ fun z => ?_, isLimitCone_of_thin _ H _ fun c' => ?_⟩
  · obtain ⟨o, x⟩ := z
    rcases stdSimplex.obj₀Equiv.symm.surjective o with ⟨e, rfl⟩
    have split : e = 0 ∨ e = 1 := by fin_cases e <;> simp
    have leg := cone_leg (nerveIncl U ≫ d) (mkCone _ H _ below) x
    rw [coneApex_mkCone] at leg
    have asPair : ((stdSimplex.obj₀Equiv.symm e, x) :
        ((Δ[1] : SSet.{u}) ⊗ nerve U) _⦋0⦌) = pair (stdSimplex.obj₀Equiv.symm e) x := rfl
    rw [asPair, legsMap_app, comp_app_apply, prodNerveMap_app]
    rcases split with rfl | rfl
    · rw [leg.1]
      rfl
    · rw [leg.2, nerveIncl_comp_app]
      rfl
  · rw [coneApex_mkCone]
    refine greatest (coneApex c') fun i hi => ?_
    have step := rel_coneApex H c' (nv (⟨i, hi⟩ : U))
    rwa [nerveIncl_comp_app, nerveEquiv_nv] at step

/-- On vertices, the map `homOfVertex G` is evaluation of `G`. -/
theorem homOfVertex_app {S M : SSet.{u}} (g : ((ihom S).obj M) _⦋0⦌) (v : S _⦋0⦌) :
    (homOfVertex g).app _ v = (expIhom S M).ev v g := by
  have toPt := eq_pt ((stdSimplex.isTerminalObj₀.from S).app _ v)
  rw [homOfVertex, comp_app_apply, lift_app_zero, toPt]
  rfl

theorem homOfVertex_vert {S M : SSet.{u}} (p : S ⟶ M) :
    homOfVertex ((expIhom S M).vert p) = p := by
  simp only [expIhom, ExpData.vert, homOfVertex, uncurry_curry, Equiv.symm_apply_apply,
    Equiv.coe_fn_symm_mk, Category.id_comp, lift_fst_assoc]

/-- Which of the two elements of `{0 < 1}` a vertex of `Δ¹` is. -/
def tc (o : (Δ[1] : SSet.{u}) _⦋0⦌) : Fin 2 :=
  (nerveEquiv ((stdSimplex.isoNerve 1).hom.app _ o)).down

theorem tc_mono (t : (Δ[1] : SSet.{u}) _⦋1⦌) :
    tc (vtx t 0) ≤ tc (vtx t 1) := by
  have step := (thinNerve (ULift.{u} (Fin 2))).rel_app (stdSimplex.isoNerve 1).hom t
  exact step

@[simp]
theorem tc_obj₀ (j : Fin 2) :
    tc (stdSimplex.obj₀Equiv.{u}.symm j) = j :=
  rfl

/-- The nerve `N([1])` of the two-element chain `0 < 1`. -/
abbrev N1 : SSet.{0} :=
  nerve (Fin 2)

/-- The thin structure on `N([1])`. -/
abbrev TN : Thin N1 :=
  thinNerve (Fin 2)

theorem TN_R {v w : N1 _⦋0⦌} :
    TN.R v w ↔ nerveEquiv v ≤ nerveEquiv w :=
  Iff.rfl

theorem TN_R_one (v : N1 _⦋0⦌) :
    TN.R v (nv 1) := by
  rw [TN_R, nerveEquiv_nv]
  exact Fin.le_last _

/-- The value of `C_S(x)` in `[1]`: it is `x` when `S` is empty, and the final object `1`
otherwise. -/
def coneVal (j : Fin 2) (U : SSet.FinInj.{0}) : Fin 2 :=
  if U.set = ∅ then j else 1

theorem coneVal_mono {i j : Fin 2} {U V : SSet.FinInj.{0}} (hij : i ≤ j) (r : U ⟶ V) :
    coneVal i U ≤ coneVal j V := by
  unfold coneVal
  by_cases emptyV : V.set = ∅
  · have emptyU : U.set = ∅ := by
      refine Finset.eq_empty_iff_forall_notMem.2 fun a ha => ?_
      exact absurd emptyV (Finset.ne_empty_of_mem (r.down.1 ⟨a, ha⟩).2)
    rwa [if_pos emptyU, if_pos emptyV]
  · rw [if_neg emptyV]
    exact Fin.le_last _

/-- The functor `N([1]) × N(Fin^i) ⟶ N([1])` sending `(x, S)` to `C_S(x)`. -/
def coneObj :
    N1 ⊗ nerve SSet.FinInj.{0} ⟶ N1 :=
  TN.lift (fun v => nv (coneVal (nerveEquiv v.1) (nerveEquiv v.2))) fun t => by
    rw [TN_R]
    rw [nerveEquiv_nv, nerveEquiv_nv]
    exact coneVal_mono (TN.rel t.1)
      (t.2.map (homOfLE (Fin.zero_le 1)))

theorem coneObj_app (v : N1 _⦋0⦌) (w : (nerve SSet.FinInj.{0}) _⦋0⦌) :
    coneObj.app _ (pair v w) = nv (coneVal (nerveEquiv v) (nerveEquiv w)) :=
  TN.lift_app _ _ _

theorem coneObj_app' (v : N1 _⦋0⦌) (U : SSet.FinInj.{0}) :
    coneObj.app (op ⦋0⦌) (v, nerveEquiv.symm U) = nv (coneVal (nerveEquiv v) U) := by
  refine (coneObj_app v (nerveEquiv.symm U)).trans ?_
  rw [Equiv.apply_symm_apply]

theorem coneObj_cube (n : ℕ) (v : N1 _⦋0⦌) (s : ULift.{0} (Finset (Fin n))) :
    coneObj.app _ (pair v ((SSet.FinInj.cubeIncl.{0} n).app _ (nv s))) =
      if s.down = ∅ then v else nv 1 := by
  rw [nv, cubeIncl_app_zero]
  refine (coneObj_app' v _).trans ?_
  unfold coneVal
  simp only [Finset.map_eq_empty]
  split_ifs
  · exact Equiv.symm_apply_apply _ _
  · rfl

theorem coneCube_app (n : ℕ) (v : N1 _⦋0⦌) (s : ULift.{0} (Finset (Fin n))) :
    (lift (const v) (SSet.FinInj.cubeIncl.{0} n) ≫ coneObj).app _ (nv s) =
      if s.down = ∅ then v else nv 1 := by
  rw [comp_app_apply, lift_app_zero]
  rw [const_app_zero]
  exact coneObj_cube n v s

/-- The cubes `U ↦ C_U(v)` are strongly cocartesian. The value at `U = ∅` is `v = C_∅(v)`; when `U`
has an element `a`, the value is `1 = C_{a}(v)`. -/
theorem coneCube_isStronglyCocartesian (d : ℕ) (v : N1 _⦋0⦌) :
    IsStronglyCocartesianCube
      (lift (const v) (SSet.FinInj.cubeIncl.{0} d) ≫ coneObj) := fun U => by
  refine isColimitOver_of_thin TN _ _ _ _ fun w above => ?_
  rw [coneCube_app]
  split_ifs with emptyU
  · have bottom := above ⟨∅⟩ ⟨Finset.empty_subset _, by simp⟩
    rw [coneCube_app, if_pos rfl] at bottom
    exact bottom
  · obtain ⟨a, memU⟩ := Finset.nonempty_iff_ne_empty.2 emptyU
    have single := above ⟨{a}⟩ ⟨Finset.singleton_subset_iff.2 memU, by simp⟩
    rw [coneCube_app, if_neg (Finset.singleton_ne_empty a)] at single
    exact single

/-- The `S`-pointed cone of Goodwillie for `N([1])` (HA 6.1.1.18 with `C = Δ¹`, whose final object
is `1`). Here `C_∅(x) = x`, while for `S ≠ ∅` the colimit of copies of the final object under `x`
is `C_S(x) = 1`.
Catalogue: ht-con-goodwillie-s-s-pointed-cone-construction. -/
def pointedConeFin2 :
    PointedConeFunctor N1 where
  obj := coneObj
  obj_empty := TN.sep _ _ fun v => by
    rw [comp_app_apply, lift_app_zero]
    erw [const_app_zero]
    refine (coneObj_app' _ _).trans ?_
    rw [coneVal, if_pos rfl]
    exact Equiv.symm_apply_apply _ _
  isFinal v U inhabited := isHomTerminal_of_thin TN _ fun w => by
    rw [coneObj_app', coneVal, if_neg (fun emptyU => by simp [emptyU] at inhabited)]
    exact TN_R_one w
  isStronglyCocartesian d v := coneCube_isStronglyCocartesian d v

/-- The simplicial set of functors `N([1]) ⟶ N([1])`. -/
abbrev Y1 : SSet.{0} :=
  (ihom N1).obj N1

/-- The exponential structure on `Fun(N([1]), N([1]))`. -/
abbrev EY :
    ExpData Y1 N1 N1 :=
  expIhom N1 N1

/-- Thinness of `Fun(N([1]), N([1]))`, for the pointwise order. -/
abbrev TY : Thin Y1 :=
  EY.thin TN

/-- The functor with constant value `P(1)`. -/
def topOf (P : Y1 _⦋0⦌) : Y1 _⦋0⦌ :=
  EY.vert (const (EY.ev (nv 1) P))

theorem ev_topOf (P : Y1 _⦋0⦌) (v : N1 _⦋0⦌) :
    EY.ev v (topOf P) = EY.ev (nv 1) P := by
  unfold topOf
  rw [ExpData.ev_vert, const_app_zero]

theorem le_topOf (P : Y1 _⦋0⦌) :
    TY.R P (topOf P) := fun v => by
  have step := TN_R_one v
  rw [ev_topOf]
  rw [← homOfVertex_app, ← homOfVertex_app]
  exact Thin.rel_map TN TN _ step

theorem topOf_topOf (P : Y1 _⦋0⦌) :
    topOf (topOf P) = topOf P :=
  EY.ext₀ TN.sep fun v =>
    (ev_topOf (topOf P) v).trans ((ev_topOf P (nv 1)).trans (ev_topOf P v).symm)

theorem topOf_mono {P Q : Y1 _⦋0⦌} (step : TY.R P Q) :
    TY.R (topOf P) (topOf Q) := fun v => by
  have atOne := step (nv 1)
  rw [ev_topOf, ev_topOf]
  exact atOne

/-- The operator `T_n`, sending `P` to the constant functor at `P(1)`. -/
def tnObj : Y1 ⟶ Y1 :=
  TY.lift topOf fun t => topOf_mono (TY.rel t)

theorem tnObj_app (P : Y1 _⦋0⦌) :
    tnObj.app _ P = topOf P :=
  TY.lift_app topOf _ P

/-- The composite `P ∘ C_S` equals `P` when `S = ∅`, and is constant at `P(1)` for all other `S`. -/
theorem precomp_fin2 (d : ℕ) (s : ULift.{0} (Finset (Fin (d + 1)))) (P : Y1 _⦋0⦌) :
    (pointedConeFin2.precomp d N1).app _ (pair (nv s) P) =
      if s.down = ∅ then P else topOf P := by
  refine EY.ext₀ TN.sep fun v => ?_
  rw [← homOfVertex_app, precomp_app]
  rw [homOfVertex_app]
  erw [coneObj_cube]
  split_ifs
  · rfl
  · exact (ev_topOf P v).symm

/-- The transformation `θ : P ⟶ T_n P`, with components `P(x) ⟶ P(1)`. -/
def thetaHom : Δ[1] ⊗ Y1 ⟶ Y1 :=
  TY.lift (fun w => if tc w.1 = 0 then w.2 else topOf w.2) fun t => by
    have clock := tc_mono t.1
    have step := TY.rel t.2
    change TY.R (if tc (vtx t.1 0) = 0 then vtx t.2 0 else topOf (vtx t.2 0))
      (if tc (vtx t.1 1) = 0 then vtx t.2 1 else topOf (vtx t.2 1))
    split_ifs with start finish finish
    · exact step
    · exact TY.trans step (le_topOf _)
    · exact absurd (le_antisymm (clock.trans finish.le) (Fin.zero_le _)) start
    · exact topOf_mono step

theorem thetaHom_app (e : Fin 2) (P : Y1 _⦋0⦌) :
    thetaHom.app _ (pair (stdSimplex.obj₀Equiv.symm e) P) =
      if e = 0 then P else topOf P := by
  unfold thetaHom
  rw [TY.lift_app, tc_obj₀]

/-- The set of those subsets of `[d]` that have an element. -/
abbrev nonemptySubsets (d : ℕ) :
    Set (ULift.{0} (Finset (Fin (d + 1)))) :=
  Set.ofPred fun s : ULift.{0} (Finset (Fin (d + 1))) => s.down.Nonempty

/-- Restricted to `∅ ≠ S ⊆ [d]`, the diagram `S ↦ P ∘ C_S` takes the single value `const P(1)`. -/
theorem precomp_nonempty (d : ℕ) (P : Y1 _⦋0⦌) (s : (nerve (nonemptySubsets d)) _⦋0⦌) :
    (nerveIncl (nonemptySubsets d) ≫ lift (𝟙 _) (const P) ≫
      pointedConeFin2.precomp d N1).app _ s = topOf P := by
  rw [nerveIncl_comp_app, comp_app_apply]
  rw [lift_app_zero, const_app_zero]
  refine (precomp_fin2 d _ P).trans ?_
  exact if_neg (Finset.nonempty_iff_ne_empty.1 (nerveEquiv s).2)

/-- The operator `T_n` of Goodwillie on `Fun(N([1]), N([1]))`, formed with `pointedConeFin2`. It is
given by `(T_n P)(x) = lim_{∅ ≠ S ⊆ [n]} P(C_S(x)) = P(1)`, and `θ_P` is `P(x) ⟶ P(1)`.
Catalogue: ht-con-goodwillie-s-t-n-operator. -/
def tnOperatorFin2 (d : ℕ) :
    TnOperator pointedConeFin2 d N1 where
  obj := tnObj
  legs := snd _ _ ≫ snd _ _ ≫ tnObj
  θ := thetaHom
  legs_zero := by
    rw [lift_snd_assoc]
    exact Category.id_comp _
  legs_one := by
    rw [lift_snd_assoc]
    rw [Category.id_comp]
    refine TY.sep _ _ fun w => ?_
    rcases w with ⟨s, Q⟩
    change tnObj.app _ Q =
      (pointedConeFin2.precomp d N1).app _ (pair ((nerveIncl (nonemptySubsets d)).app _ s) Q)
    have incl : (nerveIncl (nonemptySubsets d)).app _ s = nv (nerveEquiv s).1 := by
      exact (nerveIncl_comp_app (𝟙 _) (nonemptySubsets d) s).trans rfl
    rw [tnObj_app, incl, precomp_fin2,
      if_neg (Finset.nonempty_iff_ne_empty.1 (nerveEquiv s).2)]
  θ_zero := TY.sep _ _ fun Q => by
    rw [comp_app_apply, lift_app_zero]
    rw [const_app_zero]
    exact (thetaHom_app 0 Q).trans (if_pos rfl)
  θ_one := TY.sep _ _ fun Q => by
    rw [comp_app_apply, lift_app_zero]
    rw [const_app_zero]
    exact (thetaHom_app 1 Q).trans ((if_neg (by decide)).trans (tnObj_app Q).symm)
  isLimit P := by
    intro U dia
    have value (s : (nerve U) _⦋0⦌) : dia.app _ s = topOf P := precomp_nonempty d P s
    -- the cones with apex `P` and `const P(1)`, and the edge joining them
    let low := mkCone dia TY P fun s => by rw [value]; exact le_topOf P
    let high := mkCone dia TY (topOf P) fun s => by rw [value]; exact TY.refl _
    have lowHigh : (thinCone dia TY).R low high := by
      refine thinCone_rel dia TY low high ?_
      rw [coneApex_mkCone, coneApex_mkCone]
      exact le_topOf P
    let edge := edgeMap (thinCone dia TY) lowHigh
    have start : (coneSpace dia).δ 1 (yonedaEquiv edge) = low := by
      rw [δ_one_eq_vtx]
      rw [vtx_yonedaEquiv, edgeMap_zero]
    have finish : (coneSpace dia).δ 0 (yonedaEquiv edge) = high := by
      rw [δ_zero_eq_vtx]
      rw [vtx_yonedaEquiv, edgeMap_one]
    have point : (nerve U) _⦋0⦌ := nerveEquiv.symm ⟨⟨{0}⟩, Finset.singleton_nonempty _⟩
    refine ⟨yonedaEquiv edge, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [start]
      exact coneApex_mkCone _ _ _ _
    · rw [start]
      refine TY.sep _ _ fun w => ?_
      rcases w with ⟨o, s⟩
      rcases stdSimplex.obj₀Equiv.symm.surjective o with ⟨e, rfl⟩
      have leg := cone_leg dia low s
      rw [coneApex_mkCone] at leg
      have asPair : ((stdSimplex.obj₀Equiv.symm e, s) :
          ((Δ[1] : SSet.{0}) ⊗ nerve U) _⦋0⦌) = pair (stdSimplex.obj₀Equiv.symm e) s := rfl
      rw [asPair, legsMap_app, comp_app_apply, prodNerveMap_app, comp_app_apply,
        lift_app_zero, const_app_zero]
      have split : e = 0 ∨ e = 1 := by fin_cases e <;> simp
      rcases split with rfl | rfl
      · rw [leg.1]
        exact ((precomp_fin2 d _ P).trans (if_pos rfl)).symm
      · rw [leg.2, value]
        refine ((precomp_fin2 d _ P).trans
          (if_neg (Finset.nonempty_iff_ne_empty.1 (nerveEquiv s).2))).symm
    · rw [finish, coneApex_mkCone, tnObj_app]
    · rw [finish]
      refine TY.sep _ _ fun w => ?_
      rcases w with ⟨o, s⟩
      rcases stdSimplex.obj₀Equiv.symm.surjective o with ⟨e, rfl⟩
      have leg := cone_leg dia high s
      rw [coneApex_mkCone] at leg
      have asPair : ((stdSimplex.obj₀Equiv.symm e, s) :
          ((Δ[1] : SSet.{0}) ⊗ nerve U) _⦋0⦌) = pair (stdSimplex.obj₀Equiv.symm e) s := rfl
      rw [asPair, legsMap_app, comp_app_apply, whiskerLeft_app_pair,
        comp_app_apply, comp_app_apply]
      rw [lift_app_zero, const_app_zero]
      change _ = tnObj.app _ P
      rw [tnObj_app]
      have split : e = 0 ∨ e = 1 := by fin_cases e <;> simp
      rcases split with rfl | rfl
      · exact leg.1
      · rw [leg.2, value]
    · rw [finish]
      refine isLimitCone_of_thin dia TY high fun c' => ?_
      rw [coneApex_mkCone]
      have step := rel_coneApex TY c' point
      rwa [value] at step
    · refine Sep.ext TY.sep fun e => ?_
      rw [← vtx_app, vtx_yonedaEquiv, vtx_yonedaEquiv,
        comp_app_apply, lift_app_zero, const_app_zero]
      change _ = thetaHom.app _ (pair (stdSimplex.obj₀Equiv.symm e) P)
      rw [thetaHom_app]
      have split : e = 0 ∨ e = 1 := by fin_cases e <;> simp
      rcases split with rfl | rfl
      · rw [edgeMap_zero, if_pos rfl]
        exact coneApex_mkCone _ _ _ _
      · rw [edgeMap_one, if_neg (by decide)]
        exact coneApex_mkCone _ _ _ _

/-- The iterate `T_n^m P`, which is `P` at `m = 0` and `const P(1)` from `m = 1` on. -/
def seqVal (P : Y1 _⦋0⦌) (m : ℕ) : Y1 _⦋0⦌ :=
  if m = 0 then P else topOf P

theorem seqVal_le_topOf (P : Y1 _⦋0⦌) (m : ℕ) :
    TY.R (seqVal P m) (topOf P) := by
  by_cases atStart : m = 0
  · rw [seqVal, if_pos atStart]
    exact le_topOf P
  · rw [seqVal, if_neg atStart]
    exact TY.refl _

theorem seqVal_mono (P : Y1 _⦋0⦌) {i j : ℕ} (hij : i ≤ j) :
    TY.R (seqVal P i) (seqVal P j) := by
  rcases Nat.eq_zero_or_pos j with rfl | pos
  · obtain rfl : i = 0 := Nat.eq_zero_of_le_zero hij
    exact TY.refl _
  · have stable : seqVal P j = topOf P := by rw [seqVal, if_neg pos.ne']
    rw [stable]
    exact seqVal_le_topOf P i

/-- The iterates `T_n^m P`, assembled into a sequence in `m`. -/
def seqHom (P : Y1 _⦋0⦌) :
    seqIndex.{0} ⟶ Y1 :=
  TY.lift (fun v => seqVal P (nerveEquiv v).down) fun t =>
    seqVal_mono P ((thinNerve _).rel t)

theorem seqHom_app (P : Y1 _⦋0⦌) (v : seqIndex.{0} _⦋0⦌) :
    (seqHom P).app _ v = seqVal P (nerveEquiv v).down :=
  TY.lift_app _ _ _

theorem iterate_tnObj_app (m : ℕ) (P : Y1 _⦋0⦌) :
    ((fun T : Y1 ⟶ Y1 => T ≫ tnObj)^[m] (𝟙 _)).app _ P = seqVal P m := by
  induction m with
  | zero => rfl
  | succ i previous =>
    rw [Function.iterate_succ_apply', comp_app_apply, previous, tnObj_app, seqVal, seqVal,
      if_neg (Nat.succ_ne_zero i)]
    split_ifs
    · rfl
    · exact topOf_topOf P

/-- On `Fun(N([1]), N([1]))`, the colimit `P_n F = colim (F ⟶ T_n F ⟶ T_n² F ⟶ ⋯)` is `const F(1)`.
Catalogue: ht-con-goodwillie-s-n-excisive-approximation. -/
def tnApproximationFin2 (d : ℕ) (P : Y1 _⦋0⦌) :
    (tnOperatorFin2 d).Approximation P where
  seq := seqHom P
  seq_edge i := by
    refine Sep.ext TY.sep fun e => ?_
    erw [← vtx_app, ← vtx_app]
    rw [vtx_yonedaEquiv, comp_app_apply, lift_app_zero,
      const_app_zero,
      show (fun T : Y1 ⟶ Y1 => T ≫ (tnOperatorFin2 d).obj) = fun T => T ≫ tnObj from rfl,
      iterate_tnObj_app]
    erw [seqHom_app]
    change _ = seqVal (thetaHom.app _ (pair (stdSimplex.obj₀Equiv.symm e) P)) i
    rw [thetaHom_app]
    have split : e = 0 ∨ e = 1 := by fin_cases e <;> simp
    rcases split with rfl | rfl
    · rw [if_pos rfl]; rfl
    · rw [if_neg (by decide)]
      change seqVal P (i + 1) = _
      rw [seqVal, if_neg (Nat.succ_ne_zero i), seqVal]
      split_ifs
      · rfl
      · exact (topOf_topOf P).symm
  cocone := mkCocone (seqHom P) TY (topOf P) fun v => by
    rw [seqHom_app]
    exact seqVal_le_topOf P _
  isColimit := isColimitCocone_of_thin _ TY _ fun c' => by
    rw [coconeApex_mkCocone]
    have step := rel_coconeApex TY c' (nv (⟨1⟩ : ULift.{0} ℕ))
    rwa [seqHom_app, nerveEquiv_nv, seqVal, if_neg one_ne_zero] at step

/-- Constant functors `N([1]) ⟶ N([1])` are `d`-excisive. -/
theorem isNExcisive_const (d : ℕ) (a : N1 _⦋0⦌) :
    IsNExcisive d (const a : N1 ⟶ N1) :=
  fun cube _ => by
    rw [comp_const]
    refine isLimitOver_of_thin TN _ _ _ _ fun w below => ?_
    have single := below ⟨{0}⟩ (Finset.singleton_nonempty _)
    rwa [const_app_zero] at single ⊢

/-- If `P : N([1]) ⟶ N([1])` is `d`-excisive then it is constant at `P(1)`. Indeed the cube with
`∅ ↦ 0` and `U ↦ 1` otherwise is strongly cocartesian, so its image under `P` is cartesian, which
forces `P(1) ≤ P(0)`. -/
theorem topOf_le_of_isNExcisive (d : ℕ) (P : Y1 _⦋0⦌)
    (exc : IsNExcisive d (homOfVertex P)) :
    TY.R (topOf P) P := fun v => by
  let cube := lift (const (nv 0)) (SSet.FinInj.cubeIncl.{0} (d + 1)) ≫ coneObj
  obtain ⟨c, apexC, -, universal⟩ :=
    exc cube (coneCube_isStronglyCocartesian (d + 1) (nv 0))
  let U : Set (ULift.{0} (Finset (Fin (d + 1)))) := {s | s.down.Nonempty}
  have value (s : (nerve U) _⦋0⦌) :
      (nerveIncl U ≫ cube ≫ homOfVertex P).app _ s = (homOfVertex P).app _ (nv 1) := by
    rw [nerveIncl_comp_app, comp_app_apply,
      coneCube_app, if_neg (Finset.nonempty_iff_ne_empty.1 (nerveEquiv s).2)]
  -- the competing cone, with apex `P(1)`
  let rival := mkCone (nerveIncl U ≫ cube ≫ homOfVertex P) TN
    ((homOfVertex P).app _ (nv 1)) fun s => by rw [value]; exact TN.refl _
  have bottom : (cube ≫ homOfVertex P).app (op ⦋0⦌)
      (nerveEquiv.symm (⟨∅⟩ : ULift.{0} (Finset (Fin (d + 1))))) =
        (homOfVertex P).app _ (nv 0) :=
    (comp_app_apply cube (homOfVertex P) _).trans
      (congrArg _ ((coneCube_app (d + 1) (nv 0) ⟨∅⟩).trans (if_pos rfl)))
  obtain ⟨arrow⟩ := nonempty_of_trivialFibrations (universal rival)
  have apexLe := le_of_homSpace (pullback.snd _ _) arrow
  change TN.R (coneApex rival) (coneApex c) at apexLe
  rw [coneApex_mkCone, apexC] at apexLe
  have oneZero : TN.R ((homOfVertex P).app _ (nv 1)) ((homOfVertex P).app _ (nv 0)) :=
    bottom ▸ apexLe
  have zeroLe : TN.R (nv 0) v := by
    rw [TN_R, nerveEquiv_nv]
    exact Fin.zero_le _
  rw [ev_topOf]
  rw [← homOfVertex_app, ← homOfVertex_app]
  exact TN.trans oneZero (Thin.rel_map TN TN _ zeroLe)

/-- The map `P ⟶ const P(1)`, as a cocone under `P`. -/
def approxCocone (P : Y1 _⦋0⦌) :
    (coconeSpace (SSet.yonedaEquiv.symm P)) _⦋0⦌ :=
  mkCocone (SSet.yonedaEquiv.symm P) TY (topOf P) fun o => by
    rw [yonedaEquiv_symm_app_zero]
    exact le_topOf P

theorem coconeApex_approxCocone (P : Y1 _⦋0⦌) :
    coconeApex (approxCocone P) = topOf P :=
  coconeApex_mkCocone _ _ _ _

/-- For each `d`, the map `P ⟶ const P(1)` exhibits the `d`-excisive approximation of `P`. -/
theorem isExcisiveApproximation_approxCocone (d : ℕ) (P : Y1 _⦋0⦌) :
    IsExcisiveApproximation d (approxCocone P) := by
  have member : approxCocone P ∈ (fullSubcomplex (coconeSpace (SSet.yonedaEquiv.symm P)) fun c =>
      IsNExcisive d (homOfVertex (coconeApex c))).obj _ := by
    refine mem_fullSubcomplex_zero.mpr ?_
    change IsNExcisive d (homOfVertex (coconeApex (approxCocone P)))
    rw [coconeApex_approxCocone]
    rw [topOf, homOfVertex_vert]
    exact isNExcisive_const d _
  refine ⟨member, isHomInitial_of_thin (thinFull (thinCocone _ TY) _) _ fun c' => ?_⟩
  refine thinCocone_rel _ TY _ _ ?_
  rw [coconeApex_approxCocone]
  have step := rel_coconeApex TY c'.1 pt
  rw [yonedaEquiv_symm_app_zero] at step
  have back := topOf_le_of_isNExcisive d _ (mem_fullSubcomplex_zero.1 c'.2)
  exact TY.trans (topOf_mono step) back

/-- The tower with every stage `P_k G` equal to `const G(1)`. -/
def towerHom (G : Y1 _⦋0⦌) : nerve (ULift.{0} ℕᵒᵈ) ⟶ Y1 := const (topOf G)

/-- The cone over the tower with apex `G` and legs `G ⟶ P_k G`. -/
def towerCone (G : Y1 _⦋0⦌) : (coneSpace (towerHom G)) _⦋0⦌ :=
  mkCone (towerHom G) TY G fun a ↦ by
    have hG := le_topOf G
    rwa [towerHom, const_app_zero]

theorem coneApex_towerCone (G : Y1 _⦋0⦌) : coneApex (towerCone G) = G :=
  coneApex_mkCone _ _ _ _

/-- For `G : N([1]) ⟶ N([1])`, the Taylor tower: each stage `P_k G` is `const G(1)`, and each leg
is the map `G ⟶ const G(1)`.
Catalogue: ht-con-goodwillie-taylor-tower. -/
def taylorTowerFin2 (G : Y1 _⦋0⦌) : TaylorTower G where
  tower := towerHom G
  cone := towerCone G
  apex_eq := coneApex_mkCone _ _ _ _
  isApprox m := by
    refine ⟨approxCocone G, isExcisiveApproximation_approxCocone m G, Sep.ext TY.sep fun j ↦ ?_⟩
    -- Both edges are compared at the vertex `j`, where they are values of the two leg maps.
    rw [coconeEdge, vtx_yonedaEquiv, vtx_yonedaEquiv,
      comp_app_apply, comp_app_apply, lift_app_zero, lift_app_zero]
    erw [const_app_zero]
    change (legsMap (coconeLegs (approxCocone G))).app _ (pair (stdSimplex.obj₀Equiv.symm j)
      ((stdSimplex.isTerminalObj₀.from Δ[1]).app _ (stdSimplex.obj₀Equiv.symm j))) =
        (legsMap (coneLegs (towerCone G))).app _ (pair (stdSimplex.obj₀Equiv.symm j)
          (nerveEquiv.symm (⟨OrderDual.toDual m⟩ : ULift.{0} ℕᵒᵈ)))
    rw [eq_pt ((stdSimplex.isTerminalObj₀.from Δ[1]).app _ _)]
    erw [legsMap_app, legsMap_app]
    obtain ⟨src, tgt⟩ := cocone_leg (SSet.yonedaEquiv.symm G) (approxCocone G) pt
    obtain ⟨src', tgt'⟩ :=
      cone_leg (towerHom G) (towerCone G) (nerveEquiv.symm ⟨OrderDual.toDual m⟩)
    have hj : j = 0 ∨ j = 1 := by fin_cases j <;> simp
    rcases hj with rfl | rfl
    · rw [src, src', coneApex_towerCone, yonedaEquiv_symm_app_zero]
    · rw [tgt, tgt', coconeApex_approxCocone, towerHom]
      erw [const_app_zero]

/-- The cone with apex `const G(1)`, which is the limit of the constant tower. -/
def towerLimit (G : Y1 _⦋0⦌) : (coneSpace (towerHom G)) _⦋0⦌ :=
  mkCone (towerHom G) TY (topOf G) fun a ↦ by
    have hG := TY.refl (topOf G)
    rwa [towerHom, const_app_zero]

theorem coneApex_towerLimit (G : Y1 _⦋0⦌) : coneApex (towerLimit G) = topOf G :=
  coneApex_mkCone _ _ _ _

/-- The comparison of `G` with the limit of its tower, `G ⟶ lim_k P_k G = const G(1)`.
Catalogue: ht-con-canonical-map-from-a-functor-to-the-limit-of-its-taylor-towe. -/
def taylorTowerLimitMapFin2 (G : Y1 _⦋0⦌) : (taylorTowerFin2 G).LimitMap where
  limit := towerLimit G
  isLimit := isLimitCone_of_thin _ TY _ fun c ↦ by
    erw [coneApex_towerLimit]
    -- The leg of `c` at stage `0` already bounds its apex by `const G(1)`.
    have hc := rel_coneApex TY c (nerveEquiv.symm ⟨OrderDual.toDual 0⟩)
    change TY.R _ ((const (topOf G) : nerve (ULift.{0} ℕᵒᵈ) ⟶ Y1).app _ _) at hc
    erw [const_app_zero] at hc
    exact hc
  map := yonedaEquiv (edgeMap (thinCone (towerHom G) TY)
    (thinCone_rel _ TY (towerCone G) (towerLimit G) (by
      have hG := le_topOf G
      rwa [coneApex_towerCone, coneApex_towerLimit])))
  map_src := by
    rw [δ_one_eq_vtx, vtx_yonedaEquiv]
    exact edgeMap_zero _ _
  map_tgt := by
    rw [δ_zero_eq_vtx, vtx_yonedaEquiv]
    exact edgeMap_one _ _

/-- The vertex of `Fun(N([1]), N([1]))` given by the identity of `N([1])`. -/
def idFin2 : Y1 _⦋0⦌ :=
  EY.vert (𝟙 N1)

/-- The case `n = 1` of the operator `T_n` on `Fun(N([1]), N([1]))`, built from Goodwillie's cone
on `N([1])`.
Catalogue: ht-con-goodwillie-s-t-n-operator. -/
def tnOperatorFin2One : TnOperator pointedConeFin2 1 N1 :=
  tnOperatorFin2 1

/-- The colimit of `id ⟶ T_1 id ⟶ T_1² id ⟶ ⋯` on `N([1])`, that is `P_1(id) = const 1`.
Catalogue: ht-con-goodwillie-s-n-excisive-approximation. -/
def tnApproximationFin2Id : tnOperatorFin2One.Approximation idFin2 :=
  tnApproximationFin2 1 idFin2

/-- The Taylor tower of the identity of `N([1])`; all its stages `P_k(id)` are `const 1`.
Catalogue: ht-con-goodwillie-taylor-tower. -/
def taylorTowerFin2Id : TaylorTower idFin2 :=
  taylorTowerFin2 idFin2

/-- The comparison `id ⟶ lim_k P_k(id) = const 1` for the identity of `N([1])`.
Catalogue: ht-con-canonical-map-from-a-functor-to-the-limit-of-its-taylor-towe. -/
def taylorTowerLimitMapFin2Id : taylorTowerFin2Id.LimitMap :=
  taylorTowerLimitMapFin2 idFin2

/-- The example is nondegenerate: `P_1(id)` differs from `id`, since the former is `const 1` while
`id(0) = 0`. -/
theorem apex_tnApproximationFin2Id_ne : coconeApex tnApproximationFin2Id.cocone ≠ idFin2 := by
  intro heq
  have htop : coconeApex tnApproximationFin2Id.cocone = topOf idFin2 :=
    coconeApex_mkCocone (seqHom idFin2) TY (topOf idFin2) _
  -- Evaluate the resulting equality `const 1 = id` at the vertex `0`.
  have hev := congrArg (EY.ev (nv 0)) (htop.symm.trans heq)
  rw [ev_topOf, idFin2, ExpData.ev_vert, ExpData.ev_vert] at hev
  exact absurd (congrArg nerveEquiv hev) (by simp)

/-- The cone is nondegenerate too: Goodwillie's cone does not fix `0`, as `C_{0}(0) = 1`. -/
theorem pointedConeFin2_obj_singleton : pointedConeFin2.obj.app (op ⦋0⦌)
    (nv 0, nerveEquiv.symm ⟨{0}⟩) = nv 1 := by
  refine (coneObj_app' _ _).trans ?_
  unfold coneVal
  rw [if_neg <| Finset.singleton_ne_empty 0]

end Calculus.Taylor

end HT.Witnesses.AlgebraicTopology.Quasicategory
