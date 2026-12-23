import Canon.AlgebraicTopology.Spectrum.EInfinityRing.Adic
import Mathlib.Topology.CompactOpen

/-!
# Subspaces of products and mapping spaces of `E∞` ring spaces

## Main definitions

* `ComplementaryLemmas.EInfinityRing.embedded`: the `E∞` ring space on a set that embeds in a product of
  `E∞` ring spaces and is closed under the operations, with the subspace topology.
* `ComplementaryLemmas.EInfinityRing.functions`: the `E∞` ring space of maps from a locally compact space
  to an `E∞` ring space.
* `ComplementaryLemmas.EInfinityRing.Subproduct.ring`: the `E∞` ring space on a subset of a product of two
  that is closed under the operations.
-/

universe u w

open scoped Topology

namespace ComplementaryLemmas.EInfinityRing

variable {P : Operad.EInfinityPair.{u}}

/-- The `E∞` ring space on a type embedded in a product. -/
def embedded {ι : Type w} (E : ι → EInfinityRingSpace P) {T : Type u}
    (φ : ∀ i, T → (E i).carrier) (hφ : ∀ x y, (∀ i, φ i x = φ i y) → x = y)
    (add : ∀ {k : ℕ}, P.add.ops k → (Fin k → T) → T)
    (hadd : ∀ {k : ℕ} (c : P.add.ops k) (y : Fin k → T) (i : ι),
      φ i (add c y) = (E i).addAct.act c fun l => φ i (y l))
    (mul : ∀ {k : ℕ}, P.mul.ops k → (Fin k → T) → T)
    (hmul : ∀ {k : ℕ} (c : P.mul.ops k) (y : Fin k → T) (i : ι),
      φ i (mul c y) = (E i).mulAct.act c fun l => φ i (y l)) : EInfinityRingSpace P :=
  letI : TopologicalSpace T := ⨅ i, .induced (φ i) inferInstance
  { carrier := T
    addAct :=
      { base := add default Fin.elim0
        toAlgebra :=
          { act := add
            continuous_act := fun n => continuous_iInf_rng.2 fun i => continuous_induced_rng.2 <| by
              have : (φ i ∘ fun p : P.add.ops n × (Fin n → T) => add p.1 p.2) =
                  fun p => (E i).addAct.act p.1 fun l => φ i (p.2 l) :=
                funext fun p => hadd p.1 p.2 i
              rw [this]
              exact ((E i).addAct.continuous_act n).comp (continuous_fst.prodMk
                (continuous_pi fun l => (continuous_iInf_dom (i := i) continuous_induced_dom).comp
                  ((continuous_apply l).comp continuous_snd)))
            act_zero := rfl
            act_one := fun y => hφ _ _ fun i => by rw [hadd, (E i).addAct.act_one]
            act_comp := fun js c d y => hφ _ _ fun i => by
              rw [hadd, (E i).addAct.act_comp, hadd]
              congr 1
              funext l
              rw [hadd]
            act_relabel := fun e c y => hφ _ _ fun i => by
              rw [hadd, (E i).addAct.act_relabel, hadd]
              rfl } }
    mulAct :=
      { base := mul default Fin.elim0
        toAlgebra :=
          { act := mul
            continuous_act := fun n => continuous_iInf_rng.2 fun i => continuous_induced_rng.2 <| by
              have : (φ i ∘ fun p : P.mul.ops n × (Fin n → T) => mul p.1 p.2) =
                  fun p => (E i).mulAct.act p.1 fun l => φ i (p.2 l) :=
                funext fun p => hmul p.1 p.2 i
              rw [this]
              exact ((E i).mulAct.continuous_act n).comp (continuous_fst.prodMk
                (continuous_pi fun l => (continuous_iInf_dom (i := i) continuous_induced_dom).comp
                  ((continuous_apply l).comp continuous_snd)))
            act_zero := rfl
            act_one := fun y => hφ _ _ fun i => by rw [hmul, (E i).mulAct.act_one]
            act_comp := fun js c d y => hφ _ _ fun i => by
              rw [hmul, (E i).mulAct.act_comp, hmul]
              congr 1
              funext l
              rw [hmul]
            act_relabel := fun e c y => hφ _ _ fun i => by
              rw [hmul, (E i).mulAct.act_relabel, hmul]
              rfl } }
    act_distrib := fun {k j} i g c x y => hφ _ _ fun a => by
      have hu : ∀ z : T, (fun l => φ a (Function.update x i z l)) =
          Function.update (fun l => φ a (x l)) i (φ a z) := fun z => by
        funext l
        rcases eq_or_ne l i with rfl | h
        · simp
        · simp [h]
      change φ a (mul g (Function.update x i (add c y))) =
        φ a (add (P.distrib i g c) fun l => mul g (Function.update x i (y l)))
      rw [hmul, hadd, hu, hadd, (E a).act_distrib]
      congr 1
      funext l
      rw [hmul, hu] }

/-- The `E∞` ring space of maps from a locally compact space `K` to `B`, with pointwise operations
and the compact-open topology. -/
def functions (K : Type) [TopologicalSpace K] [LocallyCompactSpace K] (B : EInfinityRingSpace P) :
    EInfinityRingSpace P where
  carrier := C(K, B.carrier)
  addAct :=
    { base := .const K B.addAct.base
      toAlgebra :=
        { act := fun {k} c y => ⟨fun t => B.addAct.act c fun i => y i t,
            (B.addAct.continuous_act k).comp (f := fun t => (c, fun i => y i t)) (by fun_prop)⟩
          continuous_act := fun n => ContinuousMap.continuous_of_continuous_uncurry _
            ((B.addAct.continuous_act n).comp
              (f := fun q : (P.add.ops n × (Fin n → C(K, B.carrier))) × K =>
                (q.1.1, fun i => q.1.2 i q.2)) (by fun_prop))
          act_zero := ContinuousMap.ext fun _ =>
            (congrArg (B.addAct.act default) (Subsingleton.elim _ _)).trans B.addAct.act_zero
          act_one := fun y => ContinuousMap.ext fun _ => B.addAct.act_one _
          act_comp := fun js c d y => ContinuousMap.ext fun _ => B.addAct.act_comp js c d _
          act_relabel := fun e c y => ContinuousMap.ext fun _ => B.addAct.act_relabel e c _ } }
  mulAct :=
    { base := .const K B.mulAct.base
      toAlgebra :=
        { act := fun {k} c y => ⟨fun t => B.mulAct.act c fun i => y i t,
            (B.mulAct.continuous_act k).comp (f := fun t => (c, fun i => y i t)) (by fun_prop)⟩
          continuous_act := fun n => ContinuousMap.continuous_of_continuous_uncurry _
            ((B.mulAct.continuous_act n).comp
              (f := fun q : (P.mul.ops n × (Fin n → C(K, B.carrier))) × K =>
                (q.1.1, fun i => q.1.2 i q.2)) (by fun_prop))
          act_zero := ContinuousMap.ext fun _ =>
            (congrArg (B.mulAct.act default) (Subsingleton.elim _ _)).trans B.mulAct.act_zero
          act_one := fun y => ContinuousMap.ext fun _ => B.mulAct.act_one _
          act_comp := fun js c d y => ContinuousMap.ext fun _ => B.mulAct.act_comp js c d _
          act_relabel := fun e c y => ContinuousMap.ext fun _ => B.mulAct.act_relabel e c _ } }
  act_distrib i g c x y := ContinuousMap.ext fun t => by
    have hu : ∀ z : C(K, B.carrier), (fun l => Function.update x i z l t) =
        Function.update (fun l => x l t) i (z t) := fun z => by
      funext l
      rcases eq_or_ne l i with rfl | h
      · simp
      · simp [h]
    change B.mulAct.act g (fun l => Function.update x i _ l t) =
      B.addAct.act _ fun l => B.mulAct.act g fun m => Function.update x i (y l) m t
    simp_rw [hu]
    exact B.act_distrib i g c _ _

/-- The value of a map `K → B` at a point of `K`. -/
def evalAt {K : Type} [TopologicalSpace K] [LocallyCompactSpace K] {B : EInfinityRingSpace P}
    (t : K) : EInfinityRingSpace.Hom (functions K B) B where
  toContinuousMap := ⟨fun y : C(K, B.carrier) => y t, by fun_prop⟩
  isHom_add _ _ := rfl
  isHom_mul _ _ := rfl

/-- The value of a map at a point depends continuously on both. -/
theorem continuous_evalAt {K : Type} [TopologicalSpace K] [LocallyCompactSpace K]
    {B : EInfinityRingSpace P} :
    Continuous fun q : (functions K B).carrier × K => (evalAt q.2).toContinuousMap q.1 :=
  (continuous_eval : Continuous fun q : C(K, B.carrier) × K => q.1 q.2)

/-- A subset of a product of two `E∞` ring spaces that is closed under the operations. -/
structure Subproduct (A B : EInfinityRingSpace P) where
  /-- The subset. -/
  set : Set (A.carrier × B.carrier)
  add_mem {k : ℕ} (c : P.add.ops k) (y : Fin k → set) :
    (A.addAct.act c fun i => (y i).1.1, B.addAct.act c fun i => (y i).1.2) ∈ set
  mul_mem {k : ℕ} (c : P.mul.ops k) (y : Fin k → set) :
    (A.mulAct.act c fun i => (y i).1.1, B.mulAct.act c fun i => (y i).1.2) ∈ set

namespace Subproduct

variable {A B : EInfinityRingSpace P} (S : Subproduct A B)

/-- The `E∞` ring space on the subset, with the subspace topology. -/
def ring : EInfinityRingSpace P :=
  embedded (ι := Bool) (fun i => match i with | false => A | true => B) (T := S.set)
    (fun i => match i with | false => fun x => x.1.1 | true => fun x => x.1.2)
    (fun _ _ h => Subtype.ext (Prod.ext (h false) (h true)))
    (fun c y => ⟨_, S.add_mem c y⟩) (fun _ _ i => match i with | false => rfl | true => rfl)
    (fun c y => ⟨_, S.mul_mem c y⟩) (fun _ _ i => match i with | false => rfl | true => rfl)

/-- The first projection. -/
def fst : EInfinityRingSpace.Hom S.ring A where
  toContinuousMap := ⟨fun x : S.set => x.1.1,
    continuous_iInf_dom (i := false) continuous_induced_dom⟩
  isHom_add _ _ := rfl
  isHom_mul _ _ := rfl

/-- The second projection. -/
def snd : EInfinityRingSpace.Hom S.ring B where
  toContinuousMap := ⟨fun x : S.set => x.1.2,
    continuous_iInf_dom (i := true) continuous_induced_dom⟩
  isHom_add _ _ := rfl
  isHom_mul _ _ := rfl

variable {S}

/-- A map into the subset is continuous if its two coordinates are. -/
theorem continuous_of_coordinates {X : Type*} [TopologicalSpace X] {f : X → S.ring.carrier}
    (h₁ : Continuous fun x => S.fst.toContinuousMap (f x))
    (h₂ : Continuous fun x => S.snd.toContinuousMap (f x)) : Continuous f :=
  continuous_iInf_rng.2 fun i => match i with
    | false => continuous_induced_rng.2 h₁
    | true => continuous_induced_rng.2 h₂

end Subproduct

end ComplementaryLemmas.EInfinityRing
