/-
p₁-structures on disjoint unions.
-/
import Canon.Lemmas.Bordism.P1.Pullback
import Canon.Lemmas.Manifold.FramingSum

/-!
# p₁-structures on disjoint unions

Two manifolds with p₁-structure have exactly one p₁-structure on their disjoint union that pulls
back to both along the inclusions.

* `Manifold.P1Lift.sum`, `Manifold.P1Lift.existsUnique_sum`.
-/

open scoped Manifold Topology
open Module

noncomputable section

namespace Manifold.P1Lift

variable {n : ℕ} {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin n)) H}
  {M M' : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  [TopologicalSpace M'] [ChartedSpace H M'] [IsManifold I 1 M']
  {o : Orientation I M} {o' : Orientation I M'} {k : ℕ}

/-- The p₁-structure of a disjoint union that is `α` on the left and `β` on the right. -/
def sum (α : P1Lift o k) (β : P1Lift o' k) : P1Lift (o.sum o') k where
  toFun
    | Sum.inl x => α.toFun x
    | Sum.inr y => β.toFun y
  continuous_toFun := by
    refine continuous_iff_continuousAt.2 ?_
    rintro ⟨a, x | y, w⟩
    · have hG := α.continuous_toFun.comp ((continuous_fst (Y := TangentBundle I (M ⊕ M'))).prodMk
        ((continuous_tangentMap_sumElim_id_const x).comp continuous_snd))
      refine hG.continuousAt.congr ?_
      filter_upwards [(isOpen_range_inl.preimage ((FiberBundle.continuous_proj _ _).comp
        continuous_snd)).mem_nhds ⟨x, rfl⟩] with q hq
      obtain ⟨b, p, v⟩ := q
      obtain ⟨z, rfl⟩ := hq
      simp only [Function.comp_apply]
      rw [tangentMap_sumElim_id_const_inl]
      rfl
    · have hG := β.continuous_toFun.comp ((continuous_fst (Y := TangentBundle I (M ⊕ M'))).prodMk
        ((continuous_tangentMap_sumElim_const_id y).comp continuous_snd))
      refine hG.continuousAt.congr ?_
      filter_upwards [(isOpen_range_inr.preimage ((FiberBundle.continuous_proj _ _).comp
        continuous_snd)).mem_nhds ⟨y, rfl⟩] with q hq
      obtain ⟨b, p, v⟩ := q
      obtain ⟨z, rfl⟩ := hq
      simp only [Function.comp_apply]
      rw [tangentMap_sumElim_const_id_inr]
      rfl
  add_finrank := α.add_finrank
  det_sign
    | Sum.inl x => α.det_sign x
    | Sum.inr y => β.det_sign y

/-- On a disjoint union there is exactly one p₁-structure that pulls back to given ones along the
two inclusions. -/
theorem existsUnique_sum (α : P1Lift o k) (β : P1Lift o' k) :
    ∃! γ : P1Lift (o.sum o') k,
      (∀ (x : M) (u : (Fin k → ℝ) × TangentSpace I x),
        α.toFun x u = γ.toFun (Sum.inl x) (u.1, mfderiv I I (Sum.inl : M → M ⊕ M') x u.2)) ∧
      ∀ (y : M') (u : (Fin k → ℝ) × TangentSpace I y),
        β.toFun y u = γ.toFun (Sum.inr y) (u.1, mfderiv I I (Sum.inr : M' → M ⊕ M') y u.2) := by
  have hl : ∀ (x : M) (v : TangentSpace I x),
      mfderiv I I (Sum.inl : M → M ⊕ M') x v = (v : EuclideanSpace ℝ (Fin n)) := fun x v => by
    rw [mfderiv_sumInl (p := (Sum.inl x : M ⊕ M'))]
    rfl
  have hr : ∀ (y : M') (v : TangentSpace I y),
      mfderiv I I (Sum.inr : M' → M ⊕ M') y v = (v : EuclideanSpace ℝ (Fin n)) := fun y v => by
    rw [mfderiv_sumInr]
    rfl
  refine ⟨α.sum β, ⟨fun x u => by rw [hl]; rfl, fun y u => by rw [hr]; rfl⟩,
    fun γ hγ => ext_toFun (funext fun p => LinearMap.ext fun u => ?_)⟩
  rcases p with x | y
  · exact Eq.trans (by rw [hl]) (hγ.1 x u).symm
  · exact Eq.trans (by rw [hr]) (hγ.2 y u).symm

end Manifold.P1Lift
