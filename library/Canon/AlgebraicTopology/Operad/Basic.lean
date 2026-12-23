import Canon.Topology.Homotopy.Basic
import Canon.Topology.Homotopy.NDRPair
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Group.Subgroup.Defs
import Mathlib.Topology.CompactOpen

universe u v w
open CategoryTheory unitInterval
open ContinuousMap

structure Operad.Data :
    Type (u + 1) where
  ops : ℕ → Type u
  [top : ∀ n : ℕ, TopologicalSpace (ops n)]
  [uniqueZero : Unique (ops 0)]
  one : ops 1
  relabel {m n : ℕ} : (Fin m ≃ Fin n) → ops m → ops n
  comp {k : ℕ} (js : Fin k → ℕ) : ops k → (∀ i, ops (js i)) → ops (∑ i, js i)
  continuous_relabel {m n : ℕ} (e : Fin m ≃ Fin n) : Continuous (relabel e)
  continuous_comp {k : ℕ} (js : Fin k → ℕ) :
    Continuous fun q : ops k × (∀ i, ops (js i)) ↦ comp js q.1 q.2

attribute [instance] Operad.Data.top
attribute [instance] Operad.Data.uniqueZero

structure Operad : Type (u + 1)
    extends Operad.Data.{u} where
  relabel_refl {n : ℕ} (a : ops n) : relabel (.refl _) a = a
  relabel_trans {l m n : ℕ} (e : Fin l ≃ Fin m) (τ : Fin m ≃ Fin n) (a : ops l) :
    relabel (e.trans τ) a = relabel τ (relabel e a)
  one_comp {j : ℕ} (a : ops j) :
    comp (fun _ : Fin 1 ↦ j) one (fun _ ↦ a) =
      relabel ((Equiv.uniqueSigma fun _ : Fin 1 ↦ Fin j).symm.trans finSigmaFinEquiv) a
  comp_one {k : ℕ} (a : ops k) :
    comp (fun _ ↦ 1) a (fun _ ↦ one) =
      relabel ((Equiv.sigmaUnique (Fin k) fun _ ↦ Fin 1).symm.trans finSigmaFinEquiv) a
  comp_assoc {k : ℕ} (js : Fin k → ℕ) (ls : Fin (∑ i, js i) → ℕ) (a : ops k)
      (b : ∀ i, ops (js i)) (z : ∀ s, ops (ls s)) :
    comp ls (comp js a b) z =
      relabel
        ((finSigmaFinEquiv (n := fun i ↦ ∑ r, ls (finSigmaFinEquiv ⟨i, r⟩))).symm.trans
          ((Equiv.sigmaCongrRight fun i ↦
            (finSigmaFinEquiv (n := fun r ↦ ls (finSigmaFinEquiv ⟨i, r⟩))).symm).trans
          ((Equiv.sigmaAssoc fun i r ↦ Fin (ls (finSigmaFinEquiv ⟨i, r⟩))).symm.trans
          ((Equiv.sigmaCongrLeft (β := fun s ↦ Fin (ls s)) finSigmaFinEquiv).trans
            finSigmaFinEquiv))))
        (comp (fun i ↦ ∑ r, ls (finSigmaFinEquiv ⟨i, r⟩)) a fun i ↦
          comp (fun r ↦ ls (finSigmaFinEquiv ⟨i, r⟩)) (b i) fun r ↦
            z (finSigmaFinEquiv ⟨i, r⟩))
  comp_relabel_left {k k' : ℕ} (e : Fin k ≃ Fin k') (js : Fin k' → ℕ) (a : ops k)
      (b : ∀ i, ops (js i)) :
    comp js (relabel e a) b =
      relabel
        (finSigmaFinEquiv.symm.trans
          ((Equiv.sigmaCongrLeft (β := fun t ↦ Fin (js t)) e).trans
            finSigmaFinEquiv))
        (comp (fun i ↦ js (e i)) a fun i ↦ b (e i))
  comp_relabel_right {k : ℕ} (js js' : Fin k → ℕ) (τ : ∀ i, Fin (js i) ≃ Fin (js' i))
      (a : ops k) (b : ∀ i, ops (js i)) :
    comp js' a (fun i ↦ relabel (τ i) (b i)) =
      relabel
        (finSigmaFinEquiv.symm.trans ((Equiv.sigmaCongrRight τ).trans finSigmaFinEquiv))
        (comp js a b)

structure GOperad (H : Type v) [Group H] [TopologicalSpace H]
    extends Operad.{u} where
  [action : ∀ arity, MulAction H (ops arity)]
  continuous_smul (n : ℕ) : Continuous fun q : H × ops n ↦ q.1 • q.2
  smul_one (h : H) : h • one = one
  smul_relabel (h : H) {m n : ℕ} (e : Fin m ≃ Fin n) (a : ops m) :
    h • relabel e a = relabel e (h • a)
  smul_comp (h : H) {k : ℕ} (js : Fin k → ℕ) (a : ops k) (b : ∀ i, ops (js i)) :
    h • comp js a b = comp js (h • a) fun i ↦ h • b i

attribute [instance]
  GOperad.action

namespace Operad

structure Hom
    (C : Operad.{u}) (D : Operad.{v}) where
  app : ∀ n : ℕ, C(C.ops n, D.ops n)
  map_one :
    app 1 C.one = D.one
  map_relabel {m n : ℕ} (e : Fin m ≃ Fin n)
      (a : C.ops m) :
    app n (C.relabel e a) =
      D.relabel e (app m a)
  map_comp {k : ℕ} (js : Fin k → ℕ) (a : C.ops k)
      (b : ∀ i, C.ops (js i)) :
    app _ (C.comp js a b) =
      D.comp js (app k a) fun i ↦ app (js i) (b i)

def IsSigmaFree (P : Operad.{u}) : Prop :=
  ∀ (n : ℕ) (e : Equiv.Perm (Fin n)) (a : P.ops n), P.relabel e a = a → e = 1

structure Algebra (P : Operad.{u}) (X : Type w) [TopologicalSpace X] (y₀ : X) where
  act {n : ℕ} : P.ops n → (Fin n → X) → X
  continuous_act (n : ℕ) : Continuous fun q : P.ops n × (Fin n → X) ↦ act q.1 q.2
  act_zero : act (default : P.ops 0) Fin.elim0 = y₀
  act_one (y : Fin 1 → X) : act P.one y = y 0
  act_comp {k : ℕ} (js : Fin k → ℕ) (a : P.ops k) (b : ∀ i, P.ops (js i))
      (y : Fin (∑ i, js i) → X) :
    act (P.comp js a b) y = act a fun i ↦ act (b i) fun r ↦ y (finSigmaFinEquiv ⟨i, r⟩)
  act_relabel {m n : ℕ} (e : Fin m ≃ Fin n) (a : P.ops m) (y : Fin n → X) :
    act (P.relabel e a) y = act a (y ∘ e)

def End (Y : Type u) [TopologicalSpace Y] [LocallyCompactSpace Y] (y₀ : Y) :
    Operad.{u} where
  ops m := BasedMap (fun _ : Fin m ↦ y₀) y₀
  uniqueZero :=
    { default := ⟨.const _ y₀, rfl⟩
      uniq := fun f ↦ by
        refine Subtype.ext (ContinuousMap.ext fun z ↦ ?_)
        obtain rfl : z = fun _ ↦ y₀ := Subsingleton.elim _ _
        exact f.2 }
  one := ⟨⟨fun y ↦ y 0, continuous_apply 0⟩, rfl⟩
  relabel e f := ⟨⟨fun y ↦ f.1 (y ∘ e), by fun_prop⟩, f.2⟩
  comp js f g :=
    ⟨⟨fun y ↦ f.1 fun i ↦ (g i).1 fun r ↦ y (finSigmaFinEquiv ⟨i, r⟩), by fun_prop⟩, by
      simp only [ContinuousMap.coe_mk, (g _).2]
      exact f.2⟩
  continuous_relabel τ :=
    (continuous_of_continuous_uncurry _ <| by
      change Continuous fun p : BasedMap (fun _ ↦ y₀) y₀ × _ ↦ p.1.1 (p.2 ∘ τ)
      fun_prop).subtype_mk _
  continuous_comp ms :=
    (continuous_of_continuous_uncurry _ <| by
      change Continuous fun p : (BasedMap (fun _ ↦ y₀) y₀ × ∀ i, BasedMap (fun _ ↦ y₀) y₀) ×
          (Fin (∑ i, ms i) → Y) ↦
        p.1.1.1 fun i ↦ (p.1.2 i).1 fun r ↦ p.2 (finSigmaFinEquiv ⟨i, r⟩)
      fun_prop).subtype_mk _
  relabel_refl _ := rfl
  relabel_trans _ _ _ := rfl
  one_comp _ := rfl
  comp_one _ := by
    refine Subtype.ext (ContinuousMap.ext fun y ↦ ?_)
    simp only [ContinuousMap.coe_mk]
    congr 2
  comp_assoc _ _ _ _ _ := by
    refine Subtype.ext (ContinuousMap.ext fun y ↦ ?_)
    simp only [coe_mk, Function.comp_apply, Equiv.coe_trans, Equiv.sigmaCongrLeft_apply,
      Equiv.sigmaCongrRight_apply, Equiv.symm_apply_apply]
    rfl
  comp_relabel_left _ _ _ _ := by
    refine Subtype.ext (ContinuousMap.ext fun y ↦ ?_)
    simp only [coe_mk, Function.comp_apply, Equiv.coe_trans, Equiv.sigmaCongrLeft_apply,
      Equiv.symm_apply_apply]
    rfl
  comp_relabel_right _ _ _ _ _ := by
    refine Subtype.ext (ContinuousMap.ext fun y ↦ ?_)
    simp only [coe_mk, Function.comp_apply, Equiv.coe_trans, Equiv.sigmaCongrRight_apply,
      Equiv.symm_apply_apply]
    rfl

abbrev _root_.EquivariantHalfSmash {k : ℕ} (H : Subgroup (Equiv.Perm (Fin k)))
    (E : Type v) [TopologicalSpace E] [MulAction Hᵐᵒᵖ E]
    {Y : Type u} [TopologicalSpace Y] (y₀ : Y) :
    Type (max u v) :=
  Quot fun p q : (E × (Fin k → Y)) ⊕ PUnit.{1} ↦
    (∃ a y, p = .inl (a, y) ∧ q = .inr () ∧ ∃ i, y i = y₀) ∨
    ∃ (s : H) (a : E) (y : Fin k → Y),
      p = .inl (MulOpposite.op s • a, y) ∧ q = .inl (a, y ∘ (s : Equiv.Perm (Fin k)).symm)

def _root_.EquivariantHalfSmash.map {j : ℕ}
    {π : Subgroup (Equiv.Perm (Fin j))}
    {W : Type v} {W' : Type w}
    [TopologicalSpace W] [TopologicalSpace W']
    [MulAction πᵐᵒᵖ W] [MulAction πᵐᵒᵖ W']
    {X : Type u} [TopologicalSpace X] (x₀ : X) (f : C(W, W'))
    (hf : ∀ (s : πᵐᵒᵖ) (a : W), f (s • a) = s • f a) :
    C(EquivariantHalfSmash π W x₀,
      EquivariantHalfSmash π W' x₀) where
  toFun := Quot.map (Sum.map (Prod.map f id) id) (by
    rintro _ _ (⟨a, y, rfl, rfl, i, hy⟩ | ⟨s, a, y, rfl, rfl⟩)
    · exact Or.inl ⟨f a, y, rfl, rfl, i, hy⟩
    · refine Or.inr ⟨s, f a, y, ?_, rfl⟩
      simp only [Sum.map_inl, Prod.map_apply, id_eq, hf])
  continuous_toFun := continuous_quot_lift _ <| continuous_quot_mk.comp <|
    (f.continuous.prodMap continuous_id).sumMap continuous_id

instance permAction (P : Operad.{u}) {k : ℕ} (H : Subgroup (Equiv.Perm (Fin k))) :
    MulAction Hᵐᵒᵖ (P.ops k) where
  smul s a := P.relabel (s.unop : Equiv.Perm (Fin k)).symm a
  one_smul a := P.relabel_refl a
  mul_smul _ _ a := P.relabel_trans _ _ a

structure Whiskering
    (C : Operad.{u}) where
  op : Operad.{u}
  ρ :
    op.Hom C
  isHomeomorph_app (n : ℕ) : n ≠ 1 → IsHomeomorph (ρ.app n)
  e :
    op.ops 1 ≃ₜ Whiskered C.one
  app_one (a : op.ops 1) :
    ρ.app 1 a = Whiskered.retraction C.one (e a)
  whisker_comp_one (a b : op.ops 1) :
    (@Whiskered.toProd (C.ops 1) _ ⟨C.one⟩ (e (op.relabel
      (finCongr (by
        simp only [Finset.univ_unique, Fin.default_eq_zero,
          Fin.isValue, Finset.sum_const, Finset.card_singleton,
          smul_eq_mul, mul_one]))
      (op.comp (fun _ : Fin 1 ↦ 1) a fun _ ↦ b)))).2 =
    (@Whiskered.toProd (C.ops 1) _ ⟨C.one⟩
        (e a)).2 *
      (@Whiskered.toProd (C.ops 1) _ ⟨C.one⟩
        (e b)).2
  whisker_comp_of_ne {k : ℕ} (js : Fin k → ℕ) (h : ∑ i, js i = 1) : k ≠ 1 →
    ∀ (a : op.ops k) (b : ∀ i, op.ops (js i)),
      (@Whiskered.toProd (C.ops 1) _ ⟨C.one⟩ (e
        (op.relabel (finCongr h) (op.comp js a b)))).2 = 0

end Operad

namespace PointedTopCat

def ndrStage {B Y : PointedTopCat.{u}} (j : B ⟶ Y) (N : NDRPair (Set.range j.right.hom))
    (t : I) : Y ⟶ Y :=
  Under.homMk (TopCat.ofHom ⟨fun z ↦ N.h (t, z), by fun_prop⟩) (by
    ext ⟨⟩
    exact N.h_of_mem t _ ⟨_, congrArg (fun φ ↦ φ.hom PUnit.unit) (Under.w j)⟩)

structure Admissible (T : PointedTopCat.{u} ⥤ PointedTopCat.{u}) where
  isClosedEmbedding_map {B Y : PointedTopCat.{u}} (j : B ⟶ Y) :
    Topology.IsClosedEmbedding j.right.hom → NDRPair (Set.range j.right.hom) →
      Topology.IsClosedEmbedding (T.map j).right.hom
  rep {B X : PointedTopCat.{u}} (j : B ⟶ X) :
    Topology.IsClosedEmbedding j.right.hom → NDRPair (Set.range j.right.hom) →
      NDRPair (Set.range (T.map j).right.hom)
  rep_h {B Y : PointedTopCat.{u}} (j : B ⟶ Y) (hj : Topology.IsClosedEmbedding j.right.hom)
      (N : NDRPair (Set.range j.right.hom)) (t : I) (z : (T.obj Y).right) :
    (rep j hj N).h (t, z) = (T.map (ndrStage j N t)).right.hom z
  rep_u {B Y : PointedTopCat.{u}} (j : B ⟶ Y) (hj : Topology.IsClosedEmbedding j.right.hom)
      (N : NDRPair (Set.range j.right.hom)) (g : Y ⟶ Y) :
    (∀ y : Y.right, N.u y < 1 → N.u (g.right.hom y) < 1) →
      ∀ z : (T.obj Y).right,
        (rep j hj N).u z < 1 → (rep j hj N).u ((T.map g).right.hom z) < 1

end PointedTopCat
