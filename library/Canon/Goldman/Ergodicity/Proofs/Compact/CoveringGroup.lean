/-
Simply connected coverings of topological groups.
-/
import Canon.Lemmas.FundamentalGroup.Product
import Mathlib.Algebra.Group.Commutator
import Mathlib.GroupTheory.Subgroup.Center
import Mathlib.Topology.Algebra.Group.Basic
import Mathlib.Topology.Homotopy.Lifting

/-!
# The covering group

A simply connected, locally path-connected covering space of a topological group carries the
structure of a topological group for which the covering is a homomorphism with central kernel;
the commutator of two of its elements depends only on their images, continuously.

## Main results

* `IsCoveringMap.exists_isTopologicalGroup`: the group structure.
* `IsCoveringMap.exists_commutator_lift`: the lift of the commutator.
-/

open Function Topology
open scoped commutatorElement

namespace IsCoveringMap

variable {X : Type*} [Group X] [TopologicalSpace X] [IsTopologicalGroup X]
  {P : Type*} [TopologicalSpace P] [SimplyConnectedSpace P] [LocallyPathConnectedSpace P]
  {p : P → X}

/-- **The covering group.** A surjective simply connected covering of a topological group is a
homomorphism of topological groups, with central kernel, for a suitable multiplication. -/
theorem exists_isTopologicalGroup (hp : IsCoveringMap p) (hs : Surjective p) :
    ∃ (_ : Group P), IsTopologicalGroup P ∧ (∀ a b, p (a * b) = p a * p b) ∧
      ∀ z, p z = 1 → z ∈ Subgroup.center P := by
  obtain ⟨e, he⟩ := hs 1
  have : SimplyConnectedSpace (P × P) := SimplyConnectedSpace.prod
  have hc := hp.continuous
  obtain ⟨m, ⟨hm0, hm⟩, -⟩ := hp.existsUnique_continuousMap_lifts
    ⟨fun x : P × P => p x.1 * p x.2, by fun_prop⟩ (e, e) e (by simp [he])
  obtain ⟨i, ⟨hi0, hi⟩, -⟩ := hp.existsUnique_continuousMap_lifts
    ⟨fun x : P => (p x)⁻¹, by fun_prop⟩ e e (by simp [he])
  have hm' : ∀ a b, p (m (a, b)) = p a * p b := fun a b => congrFun hm (a, b)
  have hi' : ∀ a, p (i a) = (p a)⁻¹ := fun a => congrFun hi a
  have one_mul : ∀ a, m (e, a) = a := congrFun <| hp.eq_of_comp_eq (g₂ := id) (by fun_prop)
    continuous_id (funext fun a => by simp [hm', he]) e hm0
  have mul_one : ∀ a, m (a, e) = a := congrFun <| hp.eq_of_comp_eq (g₂ := id) (by fun_prop)
    continuous_id (funext fun a => by simp [hm', he]) e hm0
  have mul_assoc : ∀ a b c, m (m (a, b), c) = m (a, m (b, c)) := fun a b c => congrFun
    (hp.eq_of_comp_eq (g₁ := fun x : P × P × P => m (m (x.1, x.2.1), x.2.2))
      (g₂ := fun x : P × P × P => m (x.1, m (x.2.1, x.2.2))) (by fun_prop) (by fun_prop)
      (funext fun x => by simp [hm', _root_.mul_assoc]) (e, e, e) (by simp [hm0])) (a, b, c)
  have inv_mul : ∀ a, m (i a, a) = e := congrFun <| hp.eq_of_comp_eq
    (g₁ := fun a : P => m (i a, a)) (g₂ := fun _ => e) (by fun_prop) continuous_const
    (funext fun a => by simp [hm', hi', he]) e (by simp [hi0, hm0])
  let gP : Group P :=
    { mul := fun a b => m (a, b), one := e, inv := fun a => i a
      mul_assoc := mul_assoc, one_mul := one_mul, mul_one := mul_one
      inv_mul_cancel := inv_mul }
  have hgrp : IsTopologicalGroup P :=
    { continuous_mul := show Continuous fun x : P × P => m (x.1, x.2) from m.continuous
      continuous_inv := show Continuous fun a : P => i a from i.continuous }
  refine ⟨gP, hgrp, hm', fun z hz => Subgroup.mem_center_iff.2 fun b => ?_⟩
  exact congrFun (hp.eq_of_comp_eq (g₁ := fun b => b * z) (g₂ := fun b => z * b)
    (by fun_prop) (by fun_prop)
    (funext fun b => by
      show p (b * z) = p (z * b)
      rw [show p (b * z) = p b * p z from hm' b z, show p (z * b) = p z * p b from hm' z b, hz]
      simp)
    e (show e * z = z * e by
      rw [show e = (1 : P) from rfl, _root_.one_mul, _root_.mul_one])) b

omit [SimplyConnectedSpace P] [LocallyPathConnectedSpace P] [IsTopologicalGroup X] in
/-- **The lift of the commutator** through a covering homomorphism with central kernel. -/
theorem exists_commutator_lift [Group P] [IsTopologicalGroup P] (hp : IsCoveringMap p)
    (hs : Surjective p) (hmul : ∀ a b, p (a * b) = p a * p b)
    (hker : ∀ z, p z = 1 → z ∈ Subgroup.center P) :
    ∃ c : X × X → P, Continuous c ∧ (∀ a b, c (p a, p b) = ⁅a, b⁆) ∧
      ∀ u v, p (c (u, v)) = ⁅u, v⁆ := by
  let φ : P →* X := MonoidHom.mk' p hmul
  choose σ hσ using hs
  have key : ∀ a b, ⁅σ (p a), σ (p b)⁆ = ⁅a, b⁆ := fun a b => by
    have hz : ∀ x, ∃ z ∈ Subgroup.center P, σ (p x) = x * z := fun x => by
      refine ⟨x⁻¹ * σ (p x), hker _ ?_, (mul_inv_cancel_left x _).symm⟩
      show φ (x⁻¹ * σ (p x)) = 1
      rw [map_mul, map_inv]
      exact inv_mul_eq_one.2 (hσ (p x)).symm
    obtain ⟨z, hzc, hz'⟩ := hz a
    obtain ⟨w, hwc, hw'⟩ := hz b
    have hz1 : ∀ x, x * z = z * x := Subgroup.mem_center_iff.1 hzc
    have hw1 : ∀ x, x * w = w * x := Subgroup.mem_center_iff.1 hwc
    rw [hz', hw', commutatorElement_def, commutatorElement_def, mul_inv_rev, mul_inv_rev]
    calc a * z * (b * w) * (z⁻¹ * a⁻¹) * (w⁻¹ * b⁻¹)
        = a * (b * w) * z * z⁻¹ * a⁻¹ * (w⁻¹ * b⁻¹) := by
          rw [mul_assoc a z, ← hz1 (b * w)]; simp only [mul_assoc]
      _ = a * b * (a⁻¹ * w) * (w⁻¹ * b⁻¹) := by
          rw [mul_inv_cancel_right, hw1 a⁻¹]; simp only [mul_assoc]
      _ = a * b * a⁻¹ * b⁻¹ := by simp only [mul_assoc, mul_inv_cancel_left]
  refine ⟨fun x => ⁅σ x.1, σ x.2⁆, ?_, key, fun u v => ?_⟩
  · have hq : IsOpenQuotientMap p :=
      ⟨fun x => ⟨σ x, hσ x⟩, hp.continuous, hp.isLocalHomeomorph.isOpenMap⟩
    rw [← (hq.prodMap hq).continuous_comp_iff]
    convert (by fun_prop : Continuous fun x : P × P => x.1 * x.2 * x.1⁻¹ * x.2⁻¹) using 1
    funext x
    exact key x.1 x.2
  · show φ ⁅σ u, σ v⁆ = ⁅u, v⁆
    rw [map_commutatorElement]
    simp [φ, hσ]

end IsCoveringMap
