/-
One disc in a region and in the components of the region; several discs in disjoint regions.
-/
import Canon.Bridge.Proofs.FactorizationHomology.Cover.DiscRegions
import Canon.Other.Proofs.FactorizationHomology.PushOffDisc

/-!
# Discs in components and in disjoint regions

A disc in a region lies in one of its components, so a map of systems is an equivalence over the
discs in a region when it is one over the discs in each component. Families of discs in disjoint
regions are tuples of single discs in them.

## Main definitions

* `FactorizationHomology.Bridge.discsInHomeomorph`.

## Main results

* `FactorizationHomology.Bridge.overFunctor_of_components`.
-/

open Set Function Canon CategoryTheory Topology

noncomputable section

namespace FactorizationHomology.Bridge

universe u

/-- Over a set inside another, a map and its part over the larger set are equivalences at the
same time. -/
theorem overFunctor_restrict {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y] (f : C(X, Y))
    {S S' : Set Y} (h : S' ⊆ S) :
    (overFunctor (f.restrictPreimage S) (Subtype.val ⁻¹' S')).IsEquivalence ↔
      (overFunctor f S').IsEquivalence :=
  isEquivalence_map_iff_of_square
    (⟨fun x => ⟨x.1.1, x.2⟩, (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _⟩ :
      C(f.restrictPreimage S ⁻¹' (Subtype.val ⁻¹' S'), f ⁻¹' S'))
    (⟨fun y => ⟨y.1.1, y.2⟩, (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _⟩ :
      C((Subtype.val ⁻¹' S' : Set S), S')) rfl
    (isEquivalence_map_homeomorph
      ({ toFun := fun x => ⟨x.1.1, x.2⟩
         invFun := fun x => ⟨⟨x.1, h x.2⟩, x.2⟩
         left_inv := fun _ => rfl
         right_inv := fun _ => rfl
         continuous_toFun := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
         continuous_invFun := (continuous_subtype_val.subtype_mk _).subtype_mk _ } :
        ↥(f.restrictPreimage S ⁻¹' (Subtype.val ⁻¹' S')) ≃ₜ ↥(f ⁻¹' S')))
    (isEquivalence_map_homeomorph
      ({ toFun := fun y => ⟨y.1.1, y.2⟩
         invFun := fun y => ⟨⟨y.1, h y.2⟩, y.2⟩
         left_inv := fun _ => rfl
         right_inv := fun _ => rfl
         continuous_toFun := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
         continuous_invFun := (continuous_subtype_val.subtype_mk _).subtype_mk _ } :
        ↥(Subtype.val ⁻¹' S' : Set S) ≃ₜ ↥S'))

variable {M : Type u} [TopologicalSpace M] {o : SurfaceOrientation M}

theorem preconnectedSpace_planeDisc : PreconnectedSpace PlaneDisc :=
  Subtype.preconnectedSpace (convex_ball (0 : ℂ) 1).isPreconnected

/-- A disc lies in the component of its centre. -/
theorem mem_connectedComponentIn {V : Set M} {e : DiscEmbeddings o 1}
    (he : e ∈ discsIn o fun _ => V) (z : PlaneDisc) :
    e.1 (0, z) ∈ connectedComponentIn V (e.1 (0, planeDiscCentre)) := by
  have := preconnectedSpace_planeDisc
  exact (isPreconnected_range (e.1.continuous.comp (Continuous.prodMk_right 0))
    ).subset_connectedComponentIn (mem_range_self planeDiscCentre)
      (range_subset_iff.2 fun w => he 0 w) (mem_range_self z)

/-- A map of systems is an equivalence over the discs in a region when it is one over the discs in
each component. -/
theorem overFunctor_of_components [LocallyConnectedSpace M] {Z : DiscSystem.{u}}
    (φ : DiscSystem.Map Z (DiscSystem.disc o)) {V : Set M} (hV : IsOpen V)
    (h : ∀ C : Set M, IsOpen C → IsConnected C → C ⊆ V →
      (overFunctor (φ.toMap 1) (discsIn o fun _ => C)).IsEquivalence) :
    (overFunctor (φ.toMap 1) (discsIn o fun _ => V)).IsEquivalence := by
  let C : V → Set M := fun x => connectedComponentIn V x.1
  refine isEquivalence_map_of_cover
    (W := fun x : V => Subtype.val ⁻¹' discsIn o fun _ : Fin 1 => C x) (fun a b c d => ?_)
    (fun x => ?_) fun e => ⟨⟨e.1.1 (0, planeDiscCentre), e.2 0 _⟩, fun i z => ?_⟩
  · let C' : Set M := C a ∩ C b ∩ (C c ∩ C d)
    have hS : (Subtype.val ⁻¹' discsIn o fun _ : Fin 1 => C a) ∩
        Subtype.val ⁻¹' (discsIn o fun _ => C b) ∩ (Subtype.val ⁻¹' (discsIn o fun _ => C c) ∩
          Subtype.val ⁻¹' discsIn o fun _ => C d) =
        (Subtype.val ⁻¹' discsIn o fun _ => C' : Set (discsIn o fun _ : Fin 1 => V)) := by
      ext e
      exact ⟨fun h i z => ⟨⟨h.1.1 i z, h.1.2 i z⟩, h.2.1 i z, h.2.2 i z⟩,
        fun h => ⟨⟨fun i z => (h i z).1.1, fun i z => (h i z).1.2⟩,
          fun i z => (h i z).2.1, fun i z => (h i z).2.2⟩⟩
    rw [hS, overFunctor_restrict (φ.toMap 1) (S := discsIn o fun _ : Fin 1 => V)
      (S' := discsIn o fun _ : Fin 1 => C')
      fun e he i z => connectedComponentIn_subset V _ (he i z).1.1]
    rcases eq_empty_or_nonempty C' with hC | ⟨x, hx⟩
    · have : IsEmpty (discsIn o fun _ : Fin 1 => C') := ⟨fun e => by
        have := e.2 0 planeDiscCentre
        simp only [hC, mem_empty_iff_false] at this⟩
      exact isEquivalence_map_of_isEmpty _
    · have hx' : ∀ y : V, x ∈ C y → C y = connectedComponentIn V x := fun y hy =>
        connectedComponentIn_eq hy
      rw [show C' = connectedComponentIn V x by
        simp only [C', hx' a hx.1.1, hx' b hx.1.2, hx' c hx.2.1, hx' d hx.2.2, inter_self]]
      have hxV : x ∈ V := connectedComponentIn_subset V _ hx.1.1
      exact h _ hV.connectedComponentIn (isConnected_connectedComponentIn_iff.2 hxV)
        (connectedComponentIn_subset V x)
  · have e : (Subtype.val ⁻¹' discsIn o fun _ : Fin 1 => C x) =
        (fun e : (discsIn o fun _ : Fin 1 => V) => e.1.1 (0, planeDiscCentre)) ⁻¹' C x := by
      ext e
      refine ⟨fun h => h 0 _, fun h i z => ?_⟩
      rw [Subsingleton.elim i 0, show C x = _ from connectedComponentIn_eq h]
      exact mem_connectedComponentIn e.2 z
    rw [e]
    exact hV.connectedComponentIn.preimage (((continuous_eval_const _).comp
      continuous_subtype_val).comp continuous_subtype_val)
  · rw [Subsingleton.elim i 0]
    exact mem_connectedComponentIn e.2 z

variable {r : ℕ}

/-- The configuration which picks one disc. -/
def pickConfig (i : Fin r) : Canon.DiscConfiguration 1 r where
  target _ := i
  centre := 0
  scale _ := 1
  scale_ne_zero _ := one_ne_zero
  inside _ := by simp
  separated j k hjk := absurd (Subsingleton.elim j k) hjk

theorem pickConfig_toFun (i : Fin r) (z : PlaneDisc) : (pickConfig i).toFun (0, z) = (i, z) :=
  Prod.ext rfl (Subtype.ext ((zero_add _).trans (one_mul _)))

theorem pickConfig_precomp_mem {U : Fin r → Set M} {e : DiscEmbeddings o r}
    (he : e ∈ discsIn o U) (i : Fin r) :
    (pickConfig i).precomp e ∈ discsIn o fun _ : Fin 1 => U i := fun _ _ => he i _

section Gather

variable {U : Fin r → Set M} (hU : Pairwise (onFun Disjoint U))

include hU in
theorem isPositiveEmbedding_gather (e : ∀ i, (discsIn o fun _ : Fin 1 => U i))
    (f : C(Fin r × PlaneDisc, M)) (hf : ∀ i z, f (i, z) = (e i).1.1 (0, z)) :
    IsPositiveEmbedding o f := by
  refine isPositiveEmbedding_of_slices (fun i => ?_) ?_ fun i z hz => ?_
  · rw [funext (hf i)]
    exact (e i).1.2.1.comp (.of_continuous_injective_isOpenMap (Continuous.prodMk_right 0)
      (Prod.mk_right_injective 0) fun W hW => by
        rw [← singleton_prod]
        exact (isOpen_discrete _).prod hW)
  · rintro ⟨i, z⟩ ⟨j, w⟩ h
    rw [hf, hf] at h
    rcases eq_or_ne i j with rfl | hij
    · exact Prod.ext rfl (congrArg Prod.snd ((e i).1.2.1.injective h) :)
    · exact absurd h ((hU hij).ne_of_mem ((e i).2 0 z) ((e j).2 0 w))
  · exact ((e i).1.2.2 0 z hz).congr (.of_forall fun v => by simp only [discToPlane, hf])

include hU in
/-- Single discs in disjoint regions as one family. -/
def gatherDiscs (e : ∀ i, (discsIn o fun _ : Fin 1 => U i)) : DiscEmbeddings o r :=
  ⟨⟨fun q => (e q.1).1.1 (0, q.2), continuous_prod_of_discrete_left.2 fun i =>
    (e i).1.1.continuous.comp (Continuous.prodMk_right 0)⟩,
    isPositiveEmbedding_gather hU e _ fun _ _ => rfl⟩

/-- Families of discs in disjoint regions are tuples of single discs in them. -/
def discsInHomeomorph : discsIn o U ≃ₜ ∀ i, (discsIn o fun _ : Fin 1 => U i) where
  toFun e i := ⟨(pickConfig i).precomp e, pickConfig_precomp_mem e.2 i⟩
  invFun e := ⟨gatherDiscs hU e, fun i z => (e i).2 0 z⟩
  left_inv e := Subtype.ext (DiscEmbeddings.ext fun i z => congrArg e.1.1 (pickConfig_toFun i z))
  right_inv e := funext fun i => Subtype.ext (DiscEmbeddings.ext fun j z => by
    obtain rfl := Subsingleton.elim j 0
    show (gatherDiscs hU e).1 ((pickConfig i).toFun (0, z)) = _
    rw [pickConfig_toFun]
    rfl)
  continuous_toFun := continuous_pi fun i =>
    ((pickConfig i).precomp.continuous.comp continuous_subtype_val).subtype_mk _
  continuous_invFun := by
    have : LocallyCompactSpace PlaneDisc := Metric.isOpen_ball.locallyCompactSpace
    refine ((ContinuousMap.continuous_of_continuous_uncurry _ ?_).subtype_mk _).subtype_mk _
    let F : Fin r × ((∀ i, (discsIn o fun _ : Fin 1 => U i)) × PlaneDisc) → M :=
      fun q => (q.2.1 q.1).1.1 (0, q.2.2)
    have hF : Continuous F := continuous_prod_of_discrete_left.2 fun i => by
      have he : Continuous fun q : (∀ i, (discsIn o fun _ : Fin 1 => U i)) × PlaneDisc =>
          (q.1 i).1.1 :=
        continuous_subtype_val.comp (continuous_subtype_val.comp
          ((continuous_apply i).comp continuous_fst))
      exact continuous_eval.comp (he.prodMk
        ((continuous_const (y := (0 : Fin 1))).prodMk continuous_snd))
    exact hF.comp ((continuous_fst.comp continuous_snd).prodMk
      (continuous_fst.prodMk (continuous_snd.comp continuous_snd)))

end Gather

end FactorizationHomology.Bridge

end
