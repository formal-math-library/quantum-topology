import Canon.AlgebraicTopology.Quasicategory.Presentable.Categories
import Mathlib.AlgebraicTopology.Quasicategory.Nerve

universe u

open CategoryTheory
open MonoidalCategory CartesianMonoidalCategory MonoidalClosed
open Limits Simplicial Opposite SSet

noncomputable section

namespace HT.Witnesses.AlgebraicTopology.Quasicategory.Presentable.Categories

/-- The vertex numbered `i` of a simplex of dimension `n`. -/
def vtx {A : SSet.{u}} {n : ℕ} (σ : A _⦋n⦌) (i : Fin (n + 1)) : A _⦋0⦌ :=
  A.map (SimplexCategory.const ⦋0⦌ ⦋n⦌ i).op σ

theorem vtx_app {A B : SSet.{u}} (f : A ⟶ B) {n : ℕ} (σ : A _⦋n⦌) (i : Fin (n + 1)) :
    f.app _ (vtx σ i) = vtx (f.app _ σ) i :=
  NatTrans.naturality_apply f (SimplexCategory.const ⦋0⦌ ⦋n⦌ i).op σ

theorem vtx_map {A : SSet.{u}} {m n : ℕ} (g : ⦋m⦌ ⟶ ⦋n⦌) (σ : A _⦋n⦌) (i : Fin (m + 1)) :
    vtx (A.map g.op σ) i = vtx σ (g.toOrderHom i) := by
  simp only [vtx]
  rw [← Functor.map_comp_apply]
  rw [← op_comp, SimplexCategory.const_comp]

theorem vtx_zero {A : SSet.{u}} (a : A _⦋0⦌) (i : Fin 1) : vtx a i = a := by
  obtain rfl : i = 0 := Subsingleton.elim i 0
  rw [vtx, SimplexCategory.const_eq_id, op_id, Functor.map_id_apply]

/-- The constant edge sitting at a given vertex. -/
def degEdge {A : SSet.{u}} (a : A _⦋0⦌) : A _⦋1⦌ :=
  A.map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op a

theorem vtx_degEdge {A : SSet.{u}} (a : A _⦋0⦌) (i : Fin 2) : vtx (degEdge a) i = a :=
  (vtx_map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0) a i).trans (vtx_zero a _)

theorem yonedaEquiv_symm_app_vtx {A : SSet.{u}} {n : ℕ} (σ : A _⦋n⦌) (i : Fin (n + 1)) :
    (yonedaEquiv.symm σ).app _ (stdSimplex.obj₀Equiv.symm i) = vtx σ i := rfl

/-- A simplicial set `Q` is *separated* when two maps into it that agree on vertices are equal. -/
def Sep (Q : SSet.{u}) : Prop :=
  ∀ ⦃A : SSet.{u}⦄ (p q : A ⟶ Q), (∀ v : A _⦋0⦌, p.app _ v = q.app _ v) → p = q

theorem Sep.ext {S : SSet.{u}} (hS : Sep S) {d : ℕ} {s t : S _⦋d⦌}
    (agree : ∀ j, vtx s j = vtx t j) : s = t := by
  refine yonedaEquiv.symm.injective (hS (yonedaEquiv.symm s) (yonedaEquiv.symm t) fun w => ?_)
  obtain ⟨j, hj⟩ := stdSimplex.obj₀Equiv.symm.surjective w
  subst hj
  exact agree j

/-- Thinness of `S` over a transitive relation `R` on its vertices: `S` is separated, the endpoints
of each edge are related by `R`, and a function on vertices that sends edges to `R`-related pairs
is induced by a (necessarily unique) map. -/
structure Thin (S : SSet.{u}) where
  /-- The underlying relation between vertices. -/
  R : S _⦋0⦌ → S _⦋0⦌ → Prop
  sep : Sep S
  rel (ed : S _⦋1⦌) : R (vtx ed 0) (vtx ed 1)
  trans {x y z : S _⦋0⦌} : R x y → R y z → R x z
  /-- Extension of a compatible vertex function to a map. -/
  lift {A : SSet.{u}} (φ : A _⦋0⦌ → S _⦋0⦌)
    (hφ : ∀ ed : A _⦋1⦌, R (φ (vtx ed 0)) (φ (vtx ed 1))) : A ⟶ S
  lift_app {A : SSet.{u}} (φ : A _⦋0⦌ → S _⦋0⦌)
    (hφ : ∀ ed : A _⦋1⦌, R (φ (vtx ed 0)) (φ (vtx ed 1))) (x : A _⦋0⦌) :
    (lift φ hφ).app _ x = φ x

theorem Thin.refl {S : SSet.{u}} (T : Thin S) (x : S _⦋0⦌) : T.R x x := by
  have loop := T.rel (degEdge x)
  rwa [vtx_degEdge, vtx_degEdge] at loop

theorem Thin.rel_app {K S : SSet.{u}} (T : Thin S) (φ : K ⟶ S) (ed : K _⦋1⦌) :
    T.R (φ.app _ (vtx ed 0)) (φ.app _ (vtx ed 1)) := by
  rw [vtx_app, vtx_app]
  exact T.rel (φ.app _ ed)

theorem nerve_vtx {P : Type u} [Preorder P] {n : ℕ} (σ : (nerve P) _⦋n⦌) (i : Fin (n + 1)) :
    nerveEquiv (vtx σ i) = σ.obj i := rfl

theorem nerve_ext {L : Type u} [Preorder L] {d : ℕ} {s t : (nerve L) _⦋d⦌}
    (agree : ∀ j, s.obj j = t.obj j) : s = t := by
  refine _root_.CategoryTheory.Functor.ext agree ?_
  intro _ _ _
  exact Subsingleton.elim _ _

/-- The effect on `d`-simplices of a vertex function that is monotone along edges: a simplex goes
to the chain of values at its vertices. -/
def nerveLiftApp {L : Type u} [Preorder L] {K : SSet.{u}} (v : K _⦋0⦌ → L)
    (hv : ∀ ed : K _⦋1⦌, v (vtx ed 0) ≤ v (vtx ed 1)) (d : ℕ) (s : K _⦋d⦌) :
    (nerve L) _⦋d⦌ :=
  Monotone.functor (f := fun j : Fin (d + 1) => v (vtx s j)) (fun i j hij => by
    have step := hv (K.map (SimplexCategory.mkOfLe i j hij).op s)
    rw [vtx_map, vtx_map] at step
    exact step)

/-- Nerves of preorders are thin, over the order itself. -/
def thinNerve (L : Type u) [Preorder L] : Thin (nerve L) where
  R p q := nerveEquiv p ≤ nerveEquiv q
  sep A f g h := by
    refine NatTrans.ext (funext fun m => ConcreteCategory.hom_ext _ _ fun σ => ?_)
    exact nerve_ext fun k => by
      rw [← nerve_vtx, ← nerve_vtx]
      rw [← vtx_app, ← vtx_app, h]
  rel ed := leOfHom (ed.map (homOfLE (Fin.zero_le 1)))
  trans hab hbc := le_trans hab hbc
  lift {A} φ hφ :=
    { app m := ↾fun σ => nerveLiftApp (fun v => nerveEquiv (φ v)) hφ m.unop.len σ
      naturality := by
        rintro ⟨⟨k⟩⟩ ⟨⟨l⟩⟩ θ
        refine ConcreteCategory.hom_ext _ _ fun σ => ?_
        exact nerve_ext fun i => by
          change nerveEquiv (φ (vtx (A.map θ.unop.op σ) i)) = nerveEquiv (φ (vtx σ _))
          rw [vtx_map]
          rfl }
  lift_app φ hφ a := by
    apply nerveEquiv.injective
    change nerveEquiv (φ (vtx a 0)) = _
    rw [vtx_zero]

/-- The unique vertex of the standard `0`-simplex. -/
abbrev pt : (Δ[0] : SSet.{u}) _⦋0⦌ :=
  stdSimplex.obj₀Equiv.symm 0

theorem eq_pt (a : (Δ[0] : SSet.{u}) _⦋0⦌) : a = pt := by
  refine stdSimplex.obj₀Equiv.injective ?_
  exact (Fin.fin_one_eq_zero _).trans (Fin.fin_one_eq_zero _).symm

theorem comp_app_apply {K L M : SSet.{u}} (φ : K ⟶ L) (ψ : L ⟶ M) {d : SimplexCategoryᵒᵖ}
    (s : K.obj d) : (φ ≫ ψ).app _ s = ψ.app _ (φ.app _ s) := rfl

theorem const_app_zero {K L : SSet.{u}} (b : L _⦋0⦌) (a : K _⦋0⦌) :
    (const b : K ⟶ L).app _ a = b := by
  exact vtx_zero b 0

theorem yonedaEquiv_symm_app_zero {K : SSet.{u}} (b : K _⦋0⦌)
    (p : (Δ[0] : SSet.{u}) _⦋0⦌) : (yonedaEquiv.symm b).app _ p = b := by
  obtain rfl : p = pt := eq_pt p
  exact (yonedaEquiv_symm_app_vtx b 0).trans (vtx_zero b 0)

theorem yonedaEquiv_symm_comp' {K L : SSet.{u}} {d : ℕ} (s : K _⦋d⦌) (φ : K ⟶ L) :
    yonedaEquiv.symm s ≫ φ = yonedaEquiv.symm (φ.app _ s) := by
  refine yonedaEquiv.injective ?_
  rw [yonedaEquiv_comp, Equiv.apply_symm_apply, Equiv.apply_symm_apply]

/-- The point `Δ[0]` is thin, over the relation that always holds. -/
def thinPoint :
    Thin (Δ[0] : SSet.{u}) where
  R _ _ := True
  sep _ p q _ := stdSimplex.isTerminalObj₀.hom_ext p q
  rel _ := trivial
  trans _ _ := trivial
  lift {K} _ _ := stdSimplex.isTerminalObj₀.from K
  lift_app _ _ _ := Eq.trans (eq_pt _) (Eq.symm (eq_pt _))

theorem pullback_cond_app {K L M : SSet.{u}} (φ : K ⟶ M) (ψ : L ⟶ M)
    {d : SimplexCategoryᵒᵖ} (p : (pullback φ ψ).obj d) :
    φ.app _ ((pullback.fst φ ψ).app _ p) = ψ.app _ ((pullback.snd φ ψ).app _ p) := by
  have square := NatTrans.congr_app (pullback.condition (f := φ) (g := ψ)) d
  exact ConcreteCategory.congr_hom square p

theorem pullback_ext' {K L M : SSet.{u}} {f : K ⟶ M} {g : L ⟶ M} {d : ℕ}
    {s t : (pullback f g) _⦋d⦌}
    (hfst : (pullback.fst f g).app _ s = (pullback.fst f g).app _ t)
    (hsnd : (pullback.snd f g).app _ s = (pullback.snd f g).app _ t) : s = t := by
  refine yonedaEquiv.symm.injective (pullback.hom_ext ?_ ?_)
  · rw [yonedaEquiv_symm_comp', yonedaEquiv_symm_comp', hfst]
  · rw [yonedaEquiv_symm_comp', yonedaEquiv_symm_comp', hsnd]

/-- A compatible pair of vertices, regarded as a vertex of the pullback. -/
def pullbackVertex {K L M : SSet.{u}} {f : K ⟶ M} {g : L ⟶ M} (a : K _⦋0⦌) (b : L _⦋0⦌)
    (hab : f.app _ a = g.app _ b) : (pullback f g) _⦋0⦌ :=
  yonedaEquiv
    (pullback.lift (yonedaEquiv.symm a) (yonedaEquiv.symm b)
      (by rw [yonedaEquiv_symm_comp', yonedaEquiv_symm_comp', hab]))

theorem pullbackVertex_fst {K L M : SSet.{u}} {f : K ⟶ M} {g : L ⟶ M} (a : K _⦋0⦌)
    (b : L _⦋0⦌) (hab : f.app _ a = g.app _ b) :
    (pullback.fst f g).app _ (pullbackVertex a b hab) = a := by
  unfold pullbackVertex
  rw [← yonedaEquiv_comp, pullback.lift_fst, Equiv.apply_symm_apply]

theorem pullbackVertex_snd {K L M : SSet.{u}} {f : K ⟶ M} {g : L ⟶ M} (a : K _⦋0⦌)
    (b : L _⦋0⦌) (hab : f.app _ a = g.app _ b) :
    (pullback.snd f g).app _ (pullbackVertex a b hab) = b := by
  unfold pullbackVertex
  rw [← yonedaEquiv_comp, pullback.lift_snd, Equiv.apply_symm_apply]

/-- If `K` and `L` are thin and `M` is separated, then the pullback of `K` and `L` over `M` is
thin, with the componentwise relation. -/
def thinPullback {K L M : SSet.{u}} (f : K ⟶ M) (g : L ⟶ M) (TK : Thin K) (TL : Thin L)
    (hM : Sep M) : Thin (pullback f g) where
  R s t := TK.R ((pullback.fst f g).app _ s) ((pullback.fst f g).app _ t) ∧
    TL.R ((pullback.snd f g).app _ s) ((pullback.snd f g).app _ t)
  sep A s t h := pullback.hom_ext
    (TK.sep _ _ fun v => by simp only [comp_app_apply, h])
    (TL.sep _ _ fun v => by simp only [comp_app_apply, h])
  rel ed := ⟨TK.rel_app (pullback.fst f g) ed, TL.rel_app (pullback.snd f g) ed⟩
  trans hab hbc := ⟨TK.trans hab.1 hbc.1, TL.trans hab.2 hbc.2⟩
  lift φ hφ := pullback.lift
    (TK.lift (fun v => (pullback.fst f g).app _ (φ v)) fun ed => (hφ ed).1)
    (TL.lift (fun v => (pullback.snd f g).app _ (φ v)) fun ed => (hφ ed).2)
    (hM _ _ fun v => by simp only [comp_app_apply, TK.lift_app, TL.lift_app, pullback_cond_app])
  lift_app φ hφ v := pullback_ext'
    (by rw [← comp_app_apply, pullback.lift_fst, TK.lift_app])
    (by rw [← comp_app_apply, pullback.lift_snd, TL.lift_app])

theorem sep_tensor {X Y : SSet.{u}} (hX : Sep X) (hY : Sep Y) : Sep (X ⊗ Y) := by
  intro A f g h
  refine CartesianMonoidalCategory.hom_ext _ _ (hX _ _ fun a => ?_) (hY _ _ fun a => ?_)
  · simp only [comp_app_apply, h]
  · simp only [comp_app_apply, h]

/-- The simplex of a product with the two given components. -/
abbrev pair {K L : SSet.{u}} {d : ℕ} (a : K _⦋d⦌) (b : L _⦋d⦌) : (K ⊗ L) _⦋d⦌ :=
  (a, b)

theorem vtx_pair {K L : SSet.{u}} {d : ℕ} (a : K _⦋d⦌) (b : L _⦋d⦌) (j : Fin (d + 1)) :
    vtx (pair a b) j = pair (vtx a j) (vtx b j) := rfl

theorem whiskerLeft_app_pair {K L M : SSet.{u}} (φ : L ⟶ M) {d : ℕ} (a : K _⦋d⦌)
    (b : L _⦋d⦌) : (K ◁ φ).app _ (pair a b) = pair a (φ.app _ b) := rfl

/-- Data exhibiting `W` as an exponential `S^K`, that is, as a representing object for the maps
`K ⊗ - ⟶ S`. -/
structure ExpData (W K S : SSet.{u}) where
  /-- The bijection between maps into `W` and their transposes. -/
  Φ {A : SSet.{u}} : (A ⟶ W) ≃ (K ⊗ A ⟶ S)
  nat {A B : SSet.{u}} (φ : A ⟶ B) (ψ : B ⟶ W) : Φ (φ ≫ ψ) = K ◁ φ ≫ Φ ψ

namespace ExpData

variable {W K S : SSet.{u}} (D : ExpData W K S)

/-- The value at a vertex of `K` of a vertex of `S^K`. -/
def ev (k : K _⦋0⦌) (w : W _⦋0⦌) : S _⦋0⦌ :=
  (D.Φ (yonedaEquiv.symm w)).app _ (pair k pt)

theorem Φ_app {A : SSet.{u}} (φ : A ⟶ W) (k : K _⦋0⦌) (a : A _⦋0⦌) :
    (D.Φ φ).app _ (pair k a) = D.ev k (φ.app _ a) := by
  rw [ev, ← yonedaEquiv_symm_comp', D.nat]
  rw [comp_app_apply, whiskerLeft_app_pair, yonedaEquiv_symm_app_zero]

theorem ext₀ (hS : Sep S) {w w' : W _⦋0⦌} (agree : ∀ k, D.ev k w = D.ev k w') : w = w' := by
  refine yonedaEquiv.symm.injective (D.Φ.injective
    (hS (D.Φ (yonedaEquiv.symm w)) (D.Φ (yonedaEquiv.symm w')) fun p => ?_))
  have hp : p = pair p.1 p.2 := rfl
  rw [hp, D.Φ_app, D.Φ_app]
  rw [yonedaEquiv_symm_app_zero, yonedaEquiv_symm_app_zero, agree]

theorem rel_ev (T : Thin S) (w : W _⦋0⦌) (ed : K _⦋1⦌) :
    T.R (D.ev (vtx ed 0) w) (D.ev (vtx ed 1) w) := by
  have key := T.rel_app (D.Φ (yonedaEquiv.symm w)) (pair ed (degEdge pt))
  rw [vtx_pair, vtx_pair, vtx_degEdge, vtx_degEdge] at key
  exact key

/-- An exponential of a thin simplicial set is again thin; its relation is tested at each vertex
of the exponent. -/
def thin (T : Thin S) : Thin W where
  R y z := ∀ k, T.R (D.ev k y) (D.ev k z)
  sep A s t h := D.Φ.injective (T.sep _ _ fun p => by
    have hp : p = pair p.1 p.2 := rfl
    rw [hp, D.Φ_app, D.Φ_app, h])
  rel ed k := by
    have key := T.rel_app (D.Φ (𝟙 W)) (pair (degEdge k) ed)
    rw [vtx_pair, vtx_pair, vtx_degEdge, vtx_degEdge, D.Φ_app, D.Φ_app] at key
    exact key
  trans hab hbc k := T.trans (hab k) (hbc k)
  lift {A} φ hφ := D.Φ.symm (T.lift (fun q : (K ⊗ A) _⦋0⦌ => D.ev q.1 (φ q.2)) fun ed =>
    T.trans (hφ ed.2 (vtx ed.1 0)) (D.rel_ev T (φ (vtx ed.2 1)) ed.1))
  lift_app φ hφ v := D.ext₀ T.sep fun k => by
    rw [← D.Φ_app, Equiv.apply_symm_apply, T.lift_app]

/-- A map `K ⟶ S`, seen as a vertex of `S^K` by transposition. -/
def vert (φ : K ⟶ S) : W _⦋0⦌ :=
  yonedaEquiv (D.Φ.symm (fst K Δ[0] ≫ φ))

theorem ev_vert (φ : K ⟶ S) (k : K _⦋0⦌) : D.ev k (D.vert φ) = φ.app _ k := by
  rw [ev, vert, Equiv.symm_apply_apply, Equiv.apply_symm_apply]
  rfl

end ExpData

/-- The internal hom `ihom K S` is an exponential `S^K`, by currying. -/
def expIhom (K S : SSet.{u}) : ExpData ((ihom K).obj S) K S where
  Φ :=
    { toFun := uncurry
      invFun := curry
      left_inv := curry_uncurry
      right_inv := uncurry_curry }
  nat s t := uncurry_natural_left s t

namespace Pos

/-- Vertex number `j` of a simplex of `L`, with the simplicial set explicit. -/
def vtx (L : SSet.{u}) {n : ℕ} (j : Fin (n + 1)) (s : L _⦋n⦌) : L _⦋0⦌ :=
  L.map (SimplexCategory.const ⦋0⦌ ⦋n⦌ j).op s

/-- The vertex at which an edge starts. -/
def src (L : SSet.{u}) (ed : L _⦋1⦌) : L _⦋0⦌ :=
  L.map (SimplexCategory.δ (1 : Fin 2)).op ed

/-- The vertex at which an edge ends. -/
def tgt (L : SSet.{u}) (ed : L _⦋1⦌) : L _⦋0⦌ :=
  L.map (SimplexCategory.δ (0 : Fin 2)).op ed

theorem δ_one_eq_const :
    SimplexCategory.δ (1 : Fin 2) = SimplexCategory.const ⦋0⦌ ⦋1⦌ 0 := by
  ext i
  fin_cases i
  rfl

theorem δ_zero_eq_const :
    SimplexCategory.δ (0 : Fin 2) = SimplexCategory.const ⦋0⦌ ⦋1⦌ 1 := by
  ext i
  fin_cases i
  rfl

theorem src_eq_vtx (L : SSet.{u}) (ed : L _⦋1⦌) : src L ed = vtx L 0 ed := by
  unfold src vtx
  rw [δ_one_eq_const]

theorem tgt_eq_vtx (L : SSet.{u}) (ed : L _⦋1⦌) : tgt L ed = vtx L 1 ed := by
  unfold tgt vtx
  rw [δ_zero_eq_const]

theorem vtx_map (L : SSet.{u}) {m n : ℕ} (φ : ⦋m⦌ ⟶ ⦋n⦌) (j : Fin (m + 1)) (s : L _⦋n⦌) :
    vtx L j (L.map φ.op s) = vtx L (φ.toOrderHom j) s := by
  have h := Categories.vtx_map φ s j
  exact h

theorem vtx_zero (L : SSet.{u}) (b : L _⦋0⦌) : vtx L 0 b = b := by
  have h := Categories.vtx_zero b 0
  exact h

theorem vtx_app {L M : SSet.{u}} (φ : L ⟶ M) {n : ℕ} (j : Fin (n + 1)) (s : L _⦋n⦌) :
    vtx M j (φ.app _ s) = φ.app _ (vtx L j s) := by
  have h := Categories.vtx_app φ s j
  exact h.symm

/-- The data of a preorder on the vertices of `C` whose chains are exactly the simplices of `C`. -/
structure Posetal (C : SSet.{u}) where
  le : C _⦋0⦌ → C _⦋0⦌ → Prop
  le_refl : ∀ a, le a a
  le_trans : ∀ a b c, le a b → le b c → le a c
  edge_le : ∀ ed : C _⦋1⦌, le (src C ed) (tgt C ed)
  simplex_ext : ∀ {n : ℕ} (s t : C _⦋n⦌), (∀ j, vtx C j s = vtx C j t) → s = t
  lift : ∀ {K : SSet.{u}} (φ : K _⦋0⦌ → C _⦋0⦌),
    (∀ ed : K _⦋1⦌, le (φ (src K ed)) (φ (tgt K ed))) → (K ⟶ C)
  lift_app : ∀ {K : SSet.{u}} (φ : K _⦋0⦌ → C _⦋0⦌) (hφ) (a : K _⦋0⦌),
    (lift φ hφ).app _ a = φ a

namespace Posetal

variable {B : SSet.{u}}
variable (hB : Posetal B)
include hB

theorem hom_ext {L : SSet.{u}} (φ ψ : L ⟶ B)
    (agree : ∀ w : L _⦋0⦌, φ.app _ w = ψ.app _ w) : φ = ψ := by
  ext m s
  obtain ⟨m⟩ := m
  induction m using SimplexCategory.rec with | _ m => ?_
  change φ.app _ s = ψ.app _ s
  refine hB.simplex_ext _ _ fun j => ?_
  rw [vtx_app, vtx_app]
  exact agree _

theorem app_le {L : SSet.{u}} (φ : L ⟶ B) (ed : L _⦋1⦌) :
    hB.le (φ.app _ (src L ed)) (φ.app _ (tgt L ed)) := by
  simpa only [src_eq_vtx, tgt_eq_vtx, vtx_app] using hB.edge_le (φ.app _ ed)

end Posetal

theorem arrows_ext {L : Type u} [Preorder L] {d : ℕ} (s t : ComposableArrows L d)
    (agree : ∀ j, s.obj j = t.obj j) : s = t := by
  refine CategoryTheory.Functor.ext agree ?_
  intro _ _ _
  exact Subsingleton.elim _ _

/-- Nerves of preorders are posetal simplicial sets. -/
def nervePosetal (L : Type u) [Preorder L] : Posetal (nerve L) where
  le p q := p.obj 0 ≤ q.obj 0
  le_refl _ := le_rfl
  le_trans _ _ _ := le_trans
  edge_le ed := leOfHom (ed.map (homOfLE (Fin.zero_le 1)))
  simplex_ext s t agree := arrows_ext _ _ fun j =>
    congrArg (fun z : ComposableArrows L 0 => z.obj 0) (agree j)
  lift {M} φ hφ :=
    { app d := ↾fun s => (Monotone.functor (f := fun i => (φ (vtx M i s)).obj 0) (by
        intro i j hij
        have step := hφ (M.map (SimplexCategory.mkOfLe i j hij).op s)
        rw [src_eq_vtx, tgt_eq_vtx, vtx_map, vtx_map] at step
        exact step) : Fin (d.unop.len + 1) ⥤ L)
      naturality d d' g := by
        ext s
        rename_i i
        change (φ (vtx M i (M.map g s))).obj 0 = (φ (vtx M _ s)).obj 0
        rw [show g = g.unop.op from rfl, vtx_map]
        rfl }
  lift_app {M} φ hφ a := ComposableArrows.ext₀ (by
      change (φ (vtx M 0 a)).obj 0 = (φ a).obj 0
      rw [vtx_zero])

theorem hom_zero_eq {d : SimplexCategoryᵒᵖ} (θ θ' : op ⦋0⦌ ⟶ d) : θ = θ' := by
  apply Quiver.Hom.unop_inj
  exact (SimplexCategory.eq_const_to_zero _).trans (SimplexCategory.eq_const_to_zero _).symm

section IHom

variable {K L : SSet.{u}}

/-- Given a simplex of `ihom K L`, its component indexed by the operator `g`. -/
def happ {m : SimplexCategoryᵒᵖ} (s : ((ihom K).obj L).obj m)
    (d : SimplexCategoryᵒᵖ) (g : m ⟶ d) (a : K.obj d) : L.obj d :=
  Functor.HomObj.app (A := coyoneda.obj (op m)) s d g a

theorem happ_map {m m' : SimplexCategoryᵒᵖ} (f : m ⟶ m') (s : ((ihom K).obj L).obj m)
    (d : SimplexCategoryᵒᵖ) (g : m' ⟶ d) (a : K.obj d) :
    happ (((ihom K).obj L).map f s) d g a = happ s d (f ≫ g) a := rfl

theorem happ_nat {m : SimplexCategoryᵒᵖ} (s : ((ihom K).obj L).obj m)
    {d d' : SimplexCategoryᵒᵖ} (f : d ⟶ d') (g : m ⟶ d) (a : K.obj d) :
    L.map f (happ s d g a) = happ s d' (g ≫ f) (K.map f a) := by
  have key := ConcreteCategory.congr_hom
    (Functor.HomObj.naturality (A := coyoneda.obj (op m)) s f g) a
  exact key.symm

theorem happ_ext {m : SimplexCategoryᵒᵖ} {s t : ((ihom K).obj L).obj m}
    (agree : ∀ (p : ℕ) (g : m ⟶ op ⦋p⦌) (a : K _⦋p⦌),
      happ s _ g a = happ t _ g a) : s = t := by
  apply Functor.functorHom_ext
  rintro ⟨d⟩ g
  induction d using SimplexCategory.rec with | _ p => ?_
  ext a
  exact agree p g a

/-- A vertex of `ihom K L`, regarded as a map of simplicial sets `K ⟶ L`. -/
def evV (s : ((ihom K).obj L) _⦋0⦌) : K ⟶ L where
  app d := ↾fun a => happ s d (SimplexCategory.const d.unop ⦋0⦌ 0).op a
  naturality d d' f := by
    ext a
    change happ s d' _ (K.map f a) = L.map f (happ s d _ a)
    rw [happ_nat, hom_zero_eq (_ ≫ f)]

theorem evV_app_zero (s : ((ihom K).obj L) _⦋0⦌) (a : K _⦋0⦌) :
    (evV s).app _ a = happ s _ (𝟙 _) a := by
  exact congrArg (fun g => happ s _ g a) (hom_zero_eq _ _)

theorem vtx_happ {m : SimplexCategoryᵒᵖ} (s : ((ihom K).obj L).obj m) {p : ℕ}
    (g : m ⟶ op ⦋p⦌) (a : K _⦋p⦌) (j : Fin (p + 1)) :
    vtx L j (happ s _ g a) =
      happ s _ (g ≫ (SimplexCategory.const ⦋0⦌ ⦋p⦌ j).op) (vtx K j a) :=
  happ_nat s _ g a

variable (hL : Posetal L)

/-- Vertices of `ihom K L` compared value by value on the vertices of `K`. -/
def ihomLe (s t : ((ihom K).obj L) _⦋0⦌) : Prop :=
  ∀ a : K _⦋0⦌, hL.le (happ s _ (𝟙 _) a) (happ t _ (𝟙 _) a)

/-- A family of vertices of `ihom K L` that is monotone along the edges of `M` yields a map
`K ⊗ M ⟶ L`. -/
def ihomUncurried {M : SSet.{u}} (φ : M _⦋0⦌ → ((ihom K).obj L) _⦋0⦌)
    (hφ : ∀ ed : M _⦋1⦌, ihomLe hL (φ (src M ed)) (φ (tgt M ed))) : K ⊗ M ⟶ L :=
  hL.lift (K := K ⊗ M) (fun q => happ (φ q.2) _ (𝟙 _) q.1) (by
      rintro ⟨ed, ed'⟩
      refine hL.le_trans _ _ _ ?_ (hφ ed' _)
      have step := hL.app_le (evV (φ (src M ed'))) ed
      rw [evV_app_zero, evV_app_zero] at step
      exact step)

/-- The internal hom `ihom K L` into a posetal `L` is posetal for the pointwise order. -/
def ihomPosetal (K : SSet.{u}) : Posetal ((ihom K).obj L) where
  le := ihomLe hL
  le_refl _ _ := hL.le_refl _
  le_trans _ _ _ hab hbc a := hL.le_trans _ _ _ (hab a) (hbc a)
  edge_le ed a := by
    have step := hL.edge_le
      (happ ed (op ⦋1⦌) (𝟙 _) (K.map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op a))
    rw [src, tgt, happ_nat, happ_nat] at step
    rw [← Functor.map_comp_apply, ← Functor.map_comp_apply] at step
    rw [hom_zero_eq (_ ≫ (SimplexCategory.δ 1).op) (𝟙 _)] at step
    rw [hom_zero_eq (_ ≫ (SimplexCategory.δ 0).op) (𝟙 _)] at step
    rw [Functor.map_id_apply, Category.id_comp, Category.id_comp] at step
    rw [src, tgt, happ_map, happ_map]
    rw [Category.comp_id, Category.comp_id]
    exact step
  simplex_ext {m} s t agree := by
    apply happ_ext
    intro p g a
    refine hL.simplex_ext _ _ fun j => ?_
    have hg : g ≫ (SimplexCategory.const ⦋0⦌ ⦋p⦌ j).op =
        (SimplexCategory.const ⦋0⦌ ⦋m⦌ (g.unop.toOrderHom j)).op ≫ 𝟙 _ := by
      rw [Category.comp_id, ← SimplexCategory.const_comp]
      rfl
    rw [vtx_happ, vtx_happ, hg, ← happ_map, ← happ_map]
    change happ (vtx _ _ s) _ _ _ = happ (vtx _ _ t) _ _ _
    rw [agree]
  lift {M} φ hφ :=
    (FunctorToTypes.functorHomEquiv K M L).symm (ihomUncurried hL φ hφ)
  lift_app {M} φ hφ w := by
    apply happ_ext
    intro p g a
    apply hL.simplex_ext
    intro j
    change vtx L j ((ihomUncurried hL φ hφ).app _ (a, M.map g w)) = vtx L j (happ (φ w) _ g a)
    refine (vtx_app (ihomUncurried hL φ hφ) j
      (show (K ⊗ M) _⦋p⦌ from (a, M.map g w))).trans ?_
    rw [vtx_happ (φ w), hom_zero_eq (g ≫ _) (𝟙 _)]
    change (hL.lift _ _).app _ (show (K ⊗ M) _⦋0⦌ from (vtx K j a, vtx M j (M.map g w))) = _
    rw [hL.lift_app]
    change happ (φ (vtx M j (M.map g w))) _ (𝟙 _) (vtx K j a) = _
    rw [vtx, ← Functor.map_comp_apply, hom_zero_eq (g ≫ _) (𝟙 _),
      Functor.map_id_apply]

end IHom

namespace Posetal

variable {L : SSet.{u}}
variable (hL : Posetal L)
include hL

/-- A monotone chain of vertices in a posetal simplicial set spans a simplex. -/
def simplexOf {d : ℕ} (c : Fin (d + 1) → L _⦋0⦌)
    (hc : ∀ i j, i ≤ j → hL.le (c i) (c j)) : L _⦋d⦌ :=
  (hL.lift (K := Δ[d]) (fun z => c (z 0))
    (fun ed => hc _ _ (stdSimplex.monotone_apply ed (Fin.zero_le 1)))).app _
    (stdSimplex.objEquiv.symm (𝟙 _))

theorem vtx_simplexOf {d : ℕ} (c : Fin (d + 1) → L _⦋0⦌) (hc) (j : Fin (d + 1)) :
    vtx L j (hL.simplexOf c hc) = c j := by
  unfold simplexOf
  rw [vtx_app, hL.lift_app]
  rfl

theorem edge_eq (p q : L _⦋1⦌) (hsrc : src L p = src L q) (htgt : tgt L p = tgt L q) :
    p = q := by
  refine hL.simplex_ext _ _ fun i => ?_
  fin_cases i
  · simpa [src_eq_vtx] using hsrc
  · simpa [tgt_eq_vtx] using htgt

theorem face_eq (s : L _⦋2⦌) (g : ⦋1⦌ ⟶ ⦋2⦌) (ed : L _⦋1⦌)
    (hsrc : vtx L (g.toOrderHom 0) s = src L ed)
    (htgt : vtx L (g.toOrderHom 1) s = tgt L ed) :
    L.map g.op s = ed := by
  apply hL.edge_eq
  · rw [src_eq_vtx, vtx_map, hsrc]
  · rw [tgt_eq_vtx, vtx_map, htgt]

theorem le_of_edge {a b : L _⦋0⦌} (ed : Truncated.Edge (X := (truncation 2).obj L) a b) :
    hL.le a b := by
  obtain ⟨s, rfl, rfl⟩ := ed
  exact hL.edge_le s

/-- Comparable vertices of a posetal simplicial set are joined by this edge. -/
def edgeOf {x y : L _⦋0⦌} (hxy : hL.le x y) :
    Truncated.Edge (X := (truncation 2).obj L) x y where
  edge := hL.simplexOf ![x, y] (by
    intro i j hij
    fin_cases i <;> fin_cases j <;>
      simp at hij ⊢ <;>
      first | (exact hxy) | (exact hL.le_refl _))
  src_eq := by
    change src L _ = x
    rw [src_eq_vtx, hL.vtx_simplexOf]
    rfl
  tgt_eq := by
    change tgt L _ = y
    rw [tgt_eq_vtx, hL.vtx_simplexOf]
    rfl

open Truncated in
/-- Any two parallel morphisms in the homotopy category of a posetal simplicial set agree. -/
theorem hoHom_subsingleton (x y : ((truncation 2).obj L).HomotopyCategory) :
    Subsingleton (x ⟶ y) := by
  -- The morphisms represented by a single edge; we show that these are all morphisms.
  let E : MorphismProperty ((truncation 2).obj L).HomotopyCategory := fun v w φ =>
    ∃ ed : Truncated.Edge v.as.as w.as.as, φ = HomotopyCategory.homMk ed
  have : E.ContainsIdentities :=
    ⟨fun v => ⟨Truncated.Edge.id _, (HomotopyCategory.homMk_id _).symm⟩⟩
  have : E.IsStableUnderComposition := ⟨by
    rintro x₀ x₁ x₂ _ _ ⟨e₁, rfl⟩ ⟨e₂, rfl⟩
    have h₁ : hL.le x₀.as.as x₁.as.as := by
      exact hL.le_of_edge e₁
    have h₂ : hL.le x₁.as.as x₂.as.as := by
      exact hL.le_of_edge e₂
    let c : Fin 3 → L _⦋0⦌ := ![x₀.as.as, x₁.as.as, x₂.as.as]
    have hc : ∀ i j, i ≤ j → hL.le (c i) (c j) := by
      intro i j hij
      fin_cases i <;> fin_cases j <;> simp [c] at hij ⊢ <;>
        first | (exact hL.le_refl _) | (exact h₁) | (exact h₂) |
          (exact hL.le_trans _ _ _ h₁ h₂)
    -- The triangle on the three vertices, and its long edge.
    let tri := hL.simplexOf c hc
    let long : Truncated.Edge x₀.as.as x₂.as.as :=
      { edge := L.map (SimplexCategory.δ 1).op tri
        src_eq := by
          change src L (L.map (SimplexCategory.δ 1).op tri) = c 0
          rw [src_eq_vtx, vtx_map]
          exact hL.vtx_simplexOf c hc 0
        tgt_eq := by
          change tgt L (L.map (SimplexCategory.δ 1).op tri) = c 2
          rw [tgt_eq_vtx, vtx_map]
          exact hL.vtx_simplexOf c hc 2 }
    exact ⟨long, HomotopyCategory.homMk_comp_homMk
      { simplex := tri
        d₂ := hL.face_eq tri (SimplexCategory.δ 2) e₁.edge
          ((hL.vtx_simplexOf c hc 0).trans e₁.src_eq.symm)
          ((hL.vtx_simplexOf c hc 1).trans e₁.tgt_eq.symm)
        d₀ := hL.face_eq tri (SimplexCategory.δ 0) e₂.edge
          ((hL.vtx_simplexOf c hc 1).trans e₂.src_eq.symm)
          ((hL.vtx_simplexOf c hc 2).trans e₂.tgt_eq.symm)
        d₁ := rfl }⟩⟩
  have : E.IsMultiplicative := {}
  have htop := HomotopyCategory.morphismProperty_eq_top (W := E) (fun ed => ⟨ed, rfl⟩)
  refine ⟨fun φ ψ => ?_⟩
  obtain ⟨e₁, rfl⟩ : E φ := by rw [htop]; trivial
  obtain ⟨e₂, rfl⟩ : E ψ := by rw [htop]; trivial
  congr 1
  ext
  exact hL.edge_eq _ _ (e₁.src_eq.trans e₂.src_eq.symm) (e₁.tgt_eq.trans e₂.tgt_eq.symm)

end Posetal

section QCat

/-- The category structure on 1-morphisms `X ⟶ Y` of `QCat`. -/
local instance homCategoryQCat (X Y : QCat.{u}) : Category (X ⟶ Y) :=
  Bicategory.homCategory X Y

theorem twoCell_subsingleton {X Y : QCat.{u}} (hY : Posetal Y.obj) (φ ψ : X ⟶ Y) :
    Subsingleton (φ ⟶ ψ) := by
  refine ⟨fun s t => ?_⟩
  exact CatEnrichedOrdinary.Hom.ext s t
    (@Subsingleton.elim _ ((ihomPosetal hY X.obj).hoHom_subsingleton _ _) _ _)

/-- When `φ ≤ ψ` holds on vertices and the target is posetal, this is the resulting 2-cell
`φ ⟶ ψ`. -/
def twoCell {X Y : QCat.{u}} (hY : Posetal Y.obj) (φ ψ : X ⟶ Y)
    (hle : ∀ x : X.obj _⦋0⦌, hY.le (φ.hom.app _ x) (ψ.hom.app _ x)) : φ ⟶ ψ :=
  CatEnrichedOrdinary.Hom.mk <| Truncated.HomotopyCategory.homMk <|
    (ihomPosetal hY X.obj).edgeOf (x := (CatEnrichedOrdinary.homEquiv φ).as.as)
      (y := (CatEnrichedOrdinary.homEquiv ψ).as.as) hle

/-- For posetal quasi-categories, the inequalities `x ≤ ψ (φ x)` and `φ (ψ y) ≤ y` on vertices
suffice to make `φ` left adjoint to `ψ`. -/
def adjOfLe {X Y : QCat.{u}} (hX : Posetal X.obj) (hY : Posetal Y.obj) (φ : X ⟶ Y) (ψ : Y ⟶ X)
    (hη : ∀ x : X.obj _⦋0⦌, hX.le x (ψ.hom.app _ (φ.hom.app _ x)))
    (hε : ∀ y : Y.obj _⦋0⦌, hY.le (φ.hom.app _ (ψ.hom.app _ y)) y) :
    Bicategory.Adjunction φ ψ where
  unit := twoCell hX (𝟙 X) (φ ≫ ψ) hη
  counit := twoCell hY (ψ ≫ φ) (𝟙 Y) hε
  left_triangle := @Subsingleton.elim _ (twoCell_subsingleton hY _ _) _ _
  right_triangle := @Subsingleton.elim _ (twoCell_subsingleton hX _ _) _ _

end QCat

end Pos

/-- The vertex of `Δ[d]` numbered `j`. -/
abbrev vx {d : ℕ} (j : Fin (d + 1)) : (Δ[d] : SSet.{u}) _⦋0⦌ :=
  stdSimplex.obj₀Equiv.symm j

theorem stdSimplex_δ_app_vx {d : ℕ} (k : Fin (d + 2)) (j : Fin (d + 1)) :
    (stdSimplex.δ k).app _ (vx.{u} j) = vx.{u} (k.succAbove j) := by
  rfl

theorem ev_pre {K L S : SSet.{u}} (φ : K ⟶ L) (a : K _⦋0⦌) (w : ((ihom L).obj S) _⦋0⦌) :
    (expIhom K S).ev a (((pre φ).app S).app _ w) = (expIhom L S).ev (φ.app _ a) w := by
  change (uncurry (yonedaEquiv.symm (((pre φ).app S).app _ w))).app _ (pair a pt) =
    (uncurry (yonedaEquiv.symm w)).app _ (pair (φ.app _ a) pt)
  rw [← yonedaEquiv_symm_comp']
  rw [uncurry_pre_app]
  rfl

theorem ev_diagramVertex {L S : SSet.{u}} (φ : L ⟶ S) (a : L _⦋0⦌) :
    (expIhom L S).ev a (diagramVertex φ) = φ.app _ a :=
  (expIhom L S).ev_vert φ a

section Filler

variable {P : Type u} [Preorder P]
variable (τ₁ τ₂ : (nerve P) _⦋2⦌)

/-- The map sending a 3-simplex diagram in `Q` to its faces on `{0,1,3}` and `{0,2,3}`. -/
abbrev faceRestr (Q : SSet.{u}) :
    (ihom Δ[3]).obj Q ⟶ (ihom Δ[2]).obj Q ⊗ (ihom Δ[2]).obj Q :=
  lift ((pre (stdSimplex.δ 2)).app Q) ((pre (stdSimplex.δ 1)).app Q)

/-- Two triangles `s`, `t`, viewed together as a point of
`Fun(Δ², Q) × Fun(Δ², Q)`. -/
abbrev squarePt {Q : SSet.{u}} (s t : Q _⦋2⦌) :
    Δ[0] ⟶ (ihom Δ[2]).obj Q ⊗ (ihom Δ[2]).obj Q :=
  lift (const (X := Δ[0]) (diagramVertex (yonedaEquiv.symm s)))
    (const (diagramVertex (yonedaEquiv.symm t)))

/-- Thinness of the space of fillers for a square in the nerve of a preorder. -/
def thinFiller :
    Thin (fillerSpace (nerve P) τ₁ τ₂) :=
  thinPullback _ _
    ((expIhom Δ[3] (nerve P)).thin (thinNerve P))
    thinPoint
    (sep_tensor
      ((expIhom Δ[2] (nerve P)).thin
        (thinNerve P)).sep
      ((expIhom Δ[2] (nerve P)).thin
        (thinNerve P)).sep)

theorem ev_fst_fillerSpace (c : (fillerSpace (nerve P) τ₁ τ₂) _⦋0⦌) (i : Fin 3) :
    (expIhom Δ[3] (nerve P)).ev
        ((stdSimplex.δ 2).app _ (vx i))
        ((pullback.fst (faceRestr (nerve P))
          (squarePt τ₁ τ₂)).app _ c) =
      vtx τ₁ i ∧
    (expIhom Δ[3] (nerve P)).ev
        ((stdSimplex.δ 1).app _ (vx i))
        ((pullback.fst (faceRestr (nerve P))
          (squarePt τ₁ τ₂)).app _ c) =
      vtx τ₂ i := by
  set u := (pullback.fst (faceRestr (nerve P)) (squarePt τ₁ τ₂)).app _ c
  set v := (pullback.snd (faceRestr (nerve P)) (squarePt τ₁ τ₂)).app _ c
  have hsq := pullback_cond_app _ _ c
  constructor
  · have hfst := congrArg Prod.fst hsq
    change ((pre (stdSimplex.δ 2)).app (nerve P)).app _ u =
      (const (diagramVertex (yonedaEquiv.symm τ₁))).app _ v at hfst
    rw [const_app_zero] at hfst
    rw [← ev_pre, hfst, ev_diagramVertex, yonedaEquiv_symm_app_vtx]
  · have hsnd := congrArg Prod.snd hsq
    change ((pre (stdSimplex.δ 1)).app (nerve P)).app _ u =
      (const (diagramVertex (yonedaEquiv.symm τ₂))).app _ v at hsnd
    rw [const_app_zero] at hsnd
    rw [← ev_pre, hsnd, ev_diagramVertex, yonedaEquiv_symm_app_vtx]

theorem fillerSpace_vertex_eq (c c' : (fillerSpace (nerve P) τ₁ τ₂) _⦋0⦌) :
    c = c' := by
  have side₁ := fun j : Fin 3 =>
    (ev_fst_fillerSpace τ₁ τ₂ c j).1.trans (ev_fst_fillerSpace τ₁ τ₂ c' j).1.symm
  have side₂ := fun j : Fin 3 =>
    (ev_fst_fillerSpace τ₁ τ₂ c j).2.trans (ev_fst_fillerSpace τ₁ τ₂ c' j).2.symm
  refine pullback_ext' ?_ (Eq.trans (eq_pt _) (Eq.symm (eq_pt _)))
  refine (expIhom Δ[3] (nerve P)).ext₀ (thinNerve P).sep fun w => ?_
  obtain ⟨l, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective w
  fin_cases l
  · exact (side₁ 0 :)
  · exact (side₁ 1 :)
  · exact (side₂ 1 :)
  · exact (side₁ 2 :)

variable {τ₁ τ₂}

/-- The vertex values, in order, of the 3-simplex filling a square in the nerve of a
preorder. -/
def fillerVal (k : Fin 4) : P :=
  ![τ₁.obj 0, τ₁.obj 1, τ₂.obj 1, τ₁.obj 2] k

theorem fillerVal_mono
    (hδ : (nerve P).δ 1 τ₁ = (nerve P).δ 1 τ₂)
    (hmid : τ₁.obj 1 ≤ τ₂.obj 1) : Monotone (fillerVal (τ₁ := τ₁) (τ₂ := τ₂)) := by
  have s01 : τ₁.obj 0 ≤ τ₁.obj 1 := leOfHom (τ₁.map (homOfLE (by decide)))
  have s13 : τ₁.obj 1 ≤ τ₁.obj 2 := leOfHom (τ₁.map (homOfLE (by decide)))
  have s23 : τ₂.obj 1 ≤ τ₂.obj 2 := leOfHom (τ₂.map (homOfLE (by decide)))
  have last : τ₂.obj 2 = τ₁.obj 2 :=
    (congrArg (fun s : ComposableArrows P 1 => s.obj 1) hδ).symm
  rw [last] at s23
  intro k l hkl
  fin_cases k <;> fin_cases l <;> simp [fillerVal] at hkl ⊢ <;>
    first | (exact le_rfl) | (exact s01) | (exact hmid) | (exact s23) | (exact s13) |
      (exact s01.trans s13) | (exact s01.trans hmid)

/-- The map `Δ[3] ⟶ N(P)` that fills the square. -/
def fillerMap
    (hδ : (nerve P).δ 1 τ₁ = (nerve P).δ 1 τ₂)
    (hmid : τ₁.obj 1 ≤ τ₂.obj 1) :
    Δ[3] ⟶ nerve P :=
  (thinNerve P).lift
    (fun w => nerveEquiv.symm (fillerVal (τ₁ := τ₁) (τ₂ := τ₂) (stdSimplex.obj₀Equiv w)))
    fun ε => by
      change nerveEquiv (nerveEquiv.symm _) ≤ nerveEquiv (nerveEquiv.symm _)
      iterate 2 rw [Equiv.apply_symm_apply]
      exact fillerVal_mono hδ hmid (stdSimplex.monotone_apply ε (Fin.zero_le 1))

theorem nonempty_fillerSpace
    (hδ : (nerve P).δ 1 τ₁ = (nerve P).δ 1 τ₂)
    (hmid : τ₁.obj 1 ≤ τ₂.obj 1) :
    Nonempty ((fillerSpace (nerve P) τ₁ τ₂) _⦋0⦌) := by
  let z := (expIhom Δ[3] (nerve P)).vert (fillerMap hδ hmid)
  have face_val : ∀ (k : Fin 4) (l : Fin 3),
      (expIhom Δ[2] (nerve P)).ev (vx l)
          (((pre (stdSimplex.δ (n := 2) k)).app (nerve P)).app _ z) =
        nerveEquiv.symm (fillerVal (τ₁ := τ₁) (τ₂ := τ₂) (k.succAbove l)) := by
    intro k l
    rw [ev_pre, ExpData.ev_vert]
    rw [stdSimplex_δ_app_vx]
    refine (Thin.lift_app (thinNerve P) _ _ _).trans ?_
    simp only [Equiv.apply_symm_apply]
    rfl
  refine ⟨pullbackVertex z pt ?_⟩
  refine Prod.ext ?_ ?_
  all_goals
    refine (expIhom Δ[2] (nerve P)).ext₀ (thinNerve P).sep fun w => ?_
    obtain ⟨j, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective w
    show _ = (expIhom Δ[2] (nerve P)).ev _ ((const _).app _ pt)
    rw [const_app_zero, ev_diagramVertex]
    rw [yonedaEquiv_symm_app_vtx]
  · refine (face_val 2 j).trans (nerveEquiv.injective ?_)
    rw [Equiv.apply_symm_apply]
    rw [nerve_vtx]
    fin_cases j <;> rfl
  · have first : τ₂.obj 0 = τ₁.obj 0 :=
      (congrArg (fun s : ComposableArrows P 1 => s.obj 0) hδ).symm
    have last : τ₂.obj 2 = τ₁.obj 2 :=
      (congrArg (fun s : ComposableArrows P 1 => s.obj 1) hδ).symm
    refine (face_val 1 j).trans (nerveEquiv.injective ?_)
    rw [Equiv.apply_symm_apply]
    rw [nerve_vtx]
    fin_cases j
    · exact first.symm
    · rfl
    · exact last.symm

/-- If a thin simplicial set has a single vertex, its map to the point is a trivial
fibration. -/
theorem trivialFibrations_toUnit_of_thin {Q : SSet.{u}} (TQ : Thin Q) (b : Q _⦋0⦌)
    (hb : ∀ x : Q _⦋0⦌, x = b) :
    trivialFibrations (toUnit Q) := by
  intro A B i _
  refine ⟨fun {top bot} sq => ⟨⟨⟨TQ.lift (fun _ => b) (fun _ => TQ.refl _), ?_,
    toUnit_unique _ _⟩⟩⟩⟩
  refine TQ.sep _ _ fun a => ?_
  rw [comp_app_apply, TQ.lift_app, hb (top.app _ a)]

/-- For a square in the nerve of a preorder whose middle vertices satisfy `x₁ ≤ x₂`, the space of
fillers is contractible; in fact it is a point. -/
theorem trivialFibrations_fillerSpace
    (hδ : (nerve P).δ 1 τ₁ = (nerve P).δ 1 τ₂)
    (hmid : τ₁.obj 1 ≤ τ₂.obj 1) :
    trivialFibrations (toUnit (fillerSpace (nerve P) τ₁ τ₂)) :=
  (nonempty_fillerSpace hδ hmid).elim fun c =>
    trivialFibrations_toUnit_of_thin (thinFiller τ₁ τ₂) c fun c' =>
      fillerSpace_vertex_eq τ₁ τ₂ c' c

end Filler

/-- The poset `[1] × [1]` of pairs of booleans with the coordinatewise order. It is a
separate structure so that its category comes from the preorder, not from the product of
categories. -/
structure Sq where
  /-- The horizontal coordinate. -/
  fst : Bool
  /-- The vertical coordinate. -/
  snd : Bool

instance : Preorder Sq where
  le p q := p.fst ≤ q.fst ∧ p.snd ≤ q.snd
  le_refl _ := ⟨le_rfl, le_rfl⟩
  le_trans _ _ _ hpq hqr := ⟨hpq.1.trans hqr.1, hpq.2.trans hqr.2⟩

theorem Sq.le_iff {p q : Sq} :
    p ≤ q ↔ p.fst ≤ q.fst ∧ p.snd ≤ q.snd :=
  Iff.rfl

/-- The left class `L`: morphisms of `[1] × [1]` along which the second coordinate is constant. -/
def movesFirst (m : (nerve Sq) _⦋1⦌) : Prop :=
  (m.obj 0).snd = (m.obj 1).snd

/-- The right class `R`: morphisms of `[1] × [1]` along which the first coordinate is constant. -/
def movesSecond (m : (nerve Sq) _⦋1⦌) : Prop :=
  (m.obj 0).fst = (m.obj 1).fst

/-- The 2-simplex `(a, b) ⟶ (a', b) ⟶ (a', b')` factoring a morphism
`m : (a, b) ⟶ (a', b')`. -/
def productFactor (m : (nerve Sq) _⦋1⦌) : (nerve Sq) _⦋2⦌ :=
  Monotone.functor (f := ![m.obj 0, ⟨(m.obj 1).fst, (m.obj 0).snd⟩, m.obj 1]) (by
    have hc : m.obj 0 ≤ m.obj 1 := leOfHom (m.map (homOfLE (show (0 : Fin 2) ≤ 1 by decide)))
    rw [Sq.le_iff] at hc
    intro k l hkl
    fin_cases k <;> fin_cases l <;> simp [Sq.le_iff] at hkl ⊢ <;> simp [hc])

/-- A square in `[1] × [1]` with an `L`-morphism on the left and an `R`-morphism on the right
admits a diagonal. -/
theorem le_of_square (s t : (nerve Sq) _⦋2⦌)
    (hδ : (nerve Sq).δ 1 s = (nerve Sq).δ 1 t)
    (hs : movesFirst ((nerve Sq).δ 2 s))
    (ht : movesSecond ((nerve Sq).δ 0 t)) :
    s.obj 1 ≤ t.obj 1 := by
  have left : (s.obj 0).snd = (s.obj 1).snd := hs
  have right : (t.obj 1).fst = (t.obj 2).fst := ht
  have start : t.obj 0 = s.obj 0 :=
    (congrArg (fun m : ComposableArrows Sq 1 => m.obj 0) hδ).symm
  have stop : t.obj 2 = s.obj 2 :=
    (congrArg (fun m : ComposableArrows Sq 1 => m.obj 1) hδ).symm
  have up₁ : s.obj 1 ≤ s.obj 2 := leOfHom (s.map (homOfLE (show (1 : Fin 3) ≤ 2 by decide)))
  have up₂ : t.obj 0 ≤ t.obj 1 := leOfHom (t.map (homOfLE (show (0 : Fin 3) ≤ 1 by decide)))
  refine Sq.le_iff.mpr ?_
  rw [right, stop, ← left, ← start]
  exact ⟨up₁.1, up₂.2⟩

theorem Sq.eq_of_le {p q : Sq} (hpq : p ≤ q) (hqp : q ≤ p) :
    p = q := by
  obtain ⟨a, b⟩ := p
  obtain ⟨c, d⟩ := q
  have hac : a = c := le_antisymm hpq.1 hqp.1
  have hbd : b = d := le_antisymm hpq.2 hqp.2
  subst hac hbd
  rfl

open Truncated in
/-- Morphisms in the homotopy category of a posetal simplicial set respect the order: the
source lies below the target. -/
theorem le_of_hoHom {M : SSet.{u}} (hM : Pos.Posetal M)
    {v w : ((truncation 2).obj M).HomotopyCategory} (m : v ⟶ w) :
    hM.le v.as.as w.as.as := by
  let V : MorphismProperty ((truncation 2).obj M).HomotopyCategory :=
    fun x y _ => hM.le x.as.as y.as.as
  have : V.ContainsIdentities := ⟨fun x => hM.le_refl _⟩
  have : V.IsStableUnderComposition := ⟨fun _ _ hxy hyz => hM.le_trans _ _ _ hxy hyz⟩
  have : V.IsMultiplicative := {}
  have hV := HomotopyCategory.morphismProperty_eq_top (W := V) (fun ε => hM.le_of_edge ε)
  have hm : V m := by
    rw [hV]
    trivial
  exact hm

/-- An isomorphism between two arrows of `h N([1] × [1])` forces their sources to agree,
and likewise their targets. -/
theorem obj_eq_of_hoArrow_iso {m m' : (nerve Sq) _⦋1⦌}
    (i : hoArrow m ≅ hoArrow m') :
    m.obj 0 = m'.obj 0 ∧ m.obj 1 = m'.obj 1 := by
  refine ⟨Sq.eq_of_le ?_ ?_, Sq.eq_of_le ?_ ?_⟩
  · exact le_of_hoHom (Pos.nervePosetal Sq) i.hom.left
  · exact le_of_hoHom (Pos.nervePosetal Sq) i.inv.left
  · exact le_of_hoHom (Pos.nervePosetal Sq) i.hom.right
  · exact le_of_hoHom (Pos.nervePosetal Sq) i.inv.right

/-- Witness: `N([1] × [1])` carries the product factorization system `(L, R)`, where `L` consists
of the morphisms changing only the first coordinate and `R` of those changing only the second.
The unique factorization of `(a, b) ⟶ (a', b')` is `(a, b) ⟶ (a', b) ⟶ (a', b')`. -/
theorem isFactorizationSystem_productSquare : IsFactorizationSystem
    (nerve Sq) movesFirst movesSecond where
  quasicategory := inferInstance
  replete_left m m' i hm := by
    obtain ⟨hs, ht⟩ := obj_eq_of_hoArrow_iso i.some
    have hm₀ : (m.obj 0).snd = (m.obj 1).snd := hm
    change (m'.obj 0).snd = (m'.obj 1).snd
    exact (congrArg Sq.snd hs).symm.trans (hm₀.trans (congrArg Sq.snd ht))
  replete_right m m' i hm := by
    obtain ⟨hs, ht⟩ := obj_eq_of_hoArrow_iso i.some
    have hm₀ : (m.obj 0).fst = (m.obj 1).fst := hm
    change (m'.obj 0).fst = (m'.obj 1).fst
    exact (congrArg Sq.fst hs).symm.trans (hm₀.trans (congrArg Sq.fst ht))
  orthogonal l r hl hr s t h1 h2 hdiag := by
    subst h1 h2
    have hmid := le_of_square s t hdiag hl hr
    exact trivialFibrations_fillerSpace hdiag hmid
  factor m := ⟨productFactor m,
    ComposableArrows.ext (fun k => by fin_cases k <;> rfl) (fun _ _ => Subsingleton.elim _ _),
    rfl, rfl⟩

set_option quotPrecheck false in
local notation:10 X " ⟶ᵇ " Y =>
  @Quiver.Hom SSet.QCat
    (Bicategory.toCategoryStruct (B := SSet.QCat)).toQuiver X Y

/-- The category structure on the 1-cells between two objects of `QCat`. -/
local instance homCategoryQCat' (S T : QCat.{u}) : Category (S ⟶ T) :=
  Bicategory.homCategory S T

/-- A 2-cell `p ⟶ q` into a posetal quasi-category is invertible as soon as `q ≤ p` on
vertices. -/
theorem isIso_of_le {S T : QCat.{u}} (hT : Pos.Posetal T.obj)
    {p q : S ⟶ T} (α : p ⟶ q)
    (hqp : ∀ x : S.obj _⦋0⦌, hT.le (q.hom.app _ x) (p.hom.app _ x)) : IsIso α := by
  refine ⟨⟨Pos.twoCell hT q p hqp, ?_, ?_⟩⟩
  · exact @Subsingleton.elim _ (Pos.twoCell_subsingleton hT _ _) _ _
  · exact @Subsingleton.elim _ (Pos.twoCell_subsingleton hT _ _) _ _

/-- The quasi-category `N([2])`. -/
abbrev fin3QCat : QCat.{0} :=
  ⟨nerve (Fin 3), inferInstance⟩

/-- The quasi-category `N([1])`. -/
abbrev boolQCat : QCat.{0} :=
  ⟨nerve Bool, inferInstance⟩

/-- The map `[2] ⟶ [1]` sending `0` to `0` and both `1` and `2` to `1`. -/
def collapseFun (k : Fin 3) : Bool :=
  decide (1 ≤ k)

/-- The map `[1] ⟶ [2]` sending `0` to `0` and `1` to `2`; it splits the collapse. -/
def sectionFun (t : Bool) : Fin 3 :=
  if t then 2 else 0

theorem collapseFun_mono :
    Monotone collapseFun := by
  intro k l hkl
  fin_cases k <;> fin_cases l <;> simp_all [collapseFun]

theorem sectionFun_mono :
    Monotone sectionFun := by
  intro s t hst
  revert hst
  cases s <;> cases t <;> decide

/-- The functor `N([2]) ⟶ N([1])` induced by the collapse, which is the localization. -/
def collapse :
    fin3QCat ⟶ boolQCat := ObjectProperty.homMk (nerveMap collapseFun_mono.functor)

/-- The functor `N([1]) ⟶ N([2])` induced by the section, the fully faithful right adjoint
of the localization. -/
def sectionMap :
    boolQCat ⟶ fin3QCat := ObjectProperty.homMk (nerveMap sectionFun_mono.functor)

/-- The adjunction `collapse ⊣ sectionMap`. -/
def collapseAdj :
    Bicategory.Adjunction collapse sectionMap :=
  Pos.adjOfLe
    (Pos.nervePosetal (Fin 3))
    (Pos.nervePosetal Bool)
    collapse sectionMap
    (fun x => by
      show x.obj 0 ≤ sectionFun (collapseFun (x.obj 0))
      generalize x.obj 0 = k
      fin_cases k <;> decide)
    (fun y => by
      show collapseFun (sectionFun (y.obj 0)) ≤ y.obj 0
      generalize y.obj 0 = t
      cases t <;> decide)

theorem isIso_collapseAdj_counit : IsIso collapseAdj.counit := by
  refine isIso_of_le (Pos.nervePosetal Bool) _ fun y => ?_
  show y.obj 0 ≤ collapseFun (sectionFun (y.obj 0))
  generalize y.obj 0 = t
  cases t <;> decide

/-- On `N([1])`, the identity is adjoint to itself. -/
def idAdj :
    Bicategory.Adjunction (𝟙 boolQCat) (𝟙 boolQCat) :=
  Pos.adjOfLe
    (Pos.nervePosetal Bool)
    (Pos.nervePosetal Bool)
    _ _ (fun x => le_refl (x.obj 0)) (fun y => le_refl (y.obj 0))

theorem isIso_idAdj_counit : IsIso idAdj.counit := by
  refine isIso_of_le (Pos.nervePosetal Bool) _ fun y => ?_
  exact le_refl (y.obj 0)

/-- Witness: an object of `Loc(Cat∞)`, namely the reflective localization `N([2]) ⟶ N([1])` given
by `0 ↦ 0` and `1, 2 ↦ 1`. It inverts `1 ⟶ 2`, and its fully faithful right adjoint is
`0 ↦ 0`, `1 ↦ 2`. -/
def collapseLoc :
    SSet.QCat.LocCat.Obj.{0} where
  src := fin3QCat
  tgt := boolQCat
  loc := collapse
  isReflectiveLocalization :=
    ⟨sectionMap, collapseAdj, isIso_collapseAdj_counit⟩

/-- The object of `Loc(Cat∞)` given by the identity functor of `N([1])`. -/
def idLoc :
    SSet.QCat.LocCat.Obj.{0} where
  src := boolQCat
  tgt := boolQCat
  loc := 𝟙 boolQCat
  isReflectiveLocalization :=
    ⟨𝟙 boolQCat, idAdj, isIso_idAdj_counit⟩

/-- Witness: a morphism of `Loc(Cat∞)` going from the localization `N([2]) ⟶ N([1])` to the
identity localization of `N([1])`. Its top functor is the localization functor `g` and its bottom
functor is the identity, so that the square is `𝟙 ∘ g = 𝟙 ∘ g`. The mate `g ∘ j ⟶ 𝟙` of this
square is invertible because `j` is a section of `g`. -/
def collapseToIdLoc :
    SSet.QCat.LocCat.Hom collapseLoc idLoc where
  top := collapse
  bot := 𝟙 boolQCat
  comm := Iso.refl _
  isRightAdjointable :=
    ⟨sectionMap, 𝟙 boolQCat, collapseAdj, idAdj,
      isIso_of_le (Pos.nervePosetal Bool) _ fun v => by
        have below : ∀ t : Bool, t ≤ collapseFun (sectionFun t) := fun t => by
          cases t <;> decide
        show v.obj 0 ≤ collapseFun (sectionFun (v.obj 0))
        exact below _⟩

end
  HT.Witnesses.AlgebraicTopology.Quasicategory.Presentable.Categories
