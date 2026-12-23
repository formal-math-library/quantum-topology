/-
Turns of lifts to spinors on the two sides of a splitting.
-/
import Canon.Lemmas.EulerStructure.DifferenceClass.LoopClass

/-!
# Turns and maps to the circle

The factor of two lifts of length one over a set is a map of the set to the circle, and on a loop
the turns of the lifts differ by its winding.  A cochain that is closed on a piece homeomorphic to a
handlebody has on loops the windings of a map of the piece to the circle.

## Main results

* `SpinorCocycle.liftCochain_sub_ofPath`: the turns of two lifts on a loop.
* `SpinorCocycle.exists_circleMap_of_cocycle_on`: cochains closed on a handlebody.
-/

open scoped Topology Simplicial
open Set Bruschlinsky PoleDegree EulerVect AlgebraicTopology SingularSimplex FloerAnalysis.SpinClass

noncomputable section

namespace SpinorCocycle

variable {N : Type} [TopologicalSpace N]

/-- The turns of a function only depend on its values on the simplex. -/
theorem factorCochain_congr {Y : Type} [TopologicalSpace Y] {c : N → ℂ} {c' : Y → ℂ}
    {σ : (TopCat.toSSet.obj (TopCat.of N)) _⦋1⦌} {σ' : (TopCat.toSSet.obj (TopCat.of Y)) _⦋1⦌}
    (h : c ∘ toMap σ = c' ∘ toMap σ') : factorCochain c σ = factorCochain c' σ' := by
  simp only [factorCochain, h, show ∀ t, c (toMap σ t) = c' (toMap σ' t) from congrFun h]

/-- The factor of two unit lifts as a map to the circle. -/
theorem exists_factor_circleMap {G : C(N, ℝ × ℂ)} {A : Set N} {s s' : N → ℂ × ℂ}
    (hs : IsLift G s A) (hs' : IsLift G s' A)
    (h1 : ∀ x ∈ A, Complex.normSq (s x).1 + Complex.normSq (s x).2 = 1)
    (h1' : ∀ x ∈ A, Complex.normSq (s' x).1 + Complex.normSq (s' x).2 = 1) :
    ∃ c : C(A, Circle), ∀ x : A, (c x : ℂ) = spinorFactor (s x) (s' x) := by
  have hc : ContinuousOn (fun x => spinorFactor (s x) (s' x)) A :=
    continuousOn_spinorFactor hs.continuousOn hs'.continuousOn fun x hx => (hs.lifts x hx).2.2
  have hn : ∀ x ∈ A, spinorFactor (s x) (s' x) ∈ Submonoid.unitSphere ℂ := fun x hx => by
    obtain ⟨g0, h, h0⟩ := hs.lifts x hx
    have e := eq_spinorFactor g0 h h0 (hs'.lifts x hx).2.1
    set c := spinorFactor (s x) (s' x)
    have e1 := h1' x hx
    rw [e, map_mul, map_mul, ← mul_add, h1 x hx, mul_one] at e1
    refine mem_sphere_zero_iff_norm.2 ?_
    rwa [Complex.norm_def, Real.sqrt_eq_one]
  exact ⟨⟨fun x => ⟨spinorFactor (s x) (s' x), hn x x.2⟩, hc.domRestrict.subtype_mk _⟩,
    fun _ => rfl⟩

/-- The turns of the changes of lifts on a loop in the common part. -/
theorem liftCochain_sub_ofPath {G : C(N, ℝ × ℂ)} {A : Set N} {s s' : N → ℂ × ℂ}
    (hs : IsLift G s A) (hs' : IsLift G s' A) {c : C(A, Circle)}
    (hc : ∀ x : A, (c x : ℂ) = spinorFactor (s x) (s' x)) {x₀ : A} (γ : Path x₀ x₀) :
    liftCochain G s' (ofPath (γ.map continuous_subtype_val)) -
        liftCochain G s (ofPath (γ.map continuous_subtype_val)) =
      loopPairing x₀ (cls c) (loopAb γ) := by
  set σ := ofPath (γ.map continuous_subtype_val) with hσ
  have hmap : ∀ t, toMap σ t = (toMap (ofPath γ) t : N) := fun t => by
    rw [hσ, toMap_ofPath, toMap_ofPath]
    rfl
  have hmem : ∀ t, toMap σ t ∈ A := fun t => hmap t ▸ (toMap (ofPath γ) t).2
  obtain ⟨k, hk⟩ := exists_liftCochain_sub hs hs'
  rw [hk σ hmem, ← factorCochain_ofPath c γ, show toMap σ (stdSimplex.vertex 1) =
    toMap σ (stdSimplex.vertex 0) by simp [hσ, toMap_ofPath, stdSimplex.vertex], sub_self, add_zero]
  refine factorCochain_congr (funext fun t => ?_)
  simp only [Function.comp_apply, hmap, hc]

/-- A cochain which is closed on the simplices in a piece homeomorphic to a handlebody has, on
loops there, the windings of a map of the piece to the circle. -/
theorem exists_circleMap_of_cocycle_on {H A : Set N} (hAH : A ⊆ H) {g : ℕ}
    (f : H ≃ₜ Manifold3.handlebody g) {a : singularCochain N ℤ 1}
    (ha : ∀ σ, (∀ t, toMap σ t ∈ H) → singularCoboundary ℤ N ℤ 1 a σ = 0) (x₀ : A) :
    ∃ b : C(H, Circle), ∀ γ : Path x₀ x₀, a (ofPath (γ.map continuous_subtype_val)) =
      loopPairing x₀ (pullback (ContinuousMap.inclusion hAH) (cls b)) (loopAb γ) := by
  let i : C(H, N) := ⟨Subtype.val, continuous_subtype_val⟩
  have hz : singularCoboundary ℤ H ℤ 1 (singularCochainMap ℤ ℤ 1 i a) = 0 := by
    rw [← singularCochainMap_singularCoboundary]
    funext σ
    rw [singularCochainMap_apply]
    exact ha _ fun t => (toMap σ t).2
  have : PathConnectedSpace ↥(Manifold3.handlebody g) :=
    isPathConnected_iff_pathConnectedSpace.1 (Manifold3.isPathConnected_handlebody g)
  have : PathConnectedSpace H := f.symm.surjective.pathConnectedSpace f.symm.continuous
  obtain ⟨b, hb⟩ := exists_circleMap_of_cocycle f (ContinuousMap.inclusion hAH x₀) hz
  refine ⟨b, fun γ => ?_⟩
  have h := hb (γ.map (ContinuousMap.inclusion hAH).continuous)
  rw [singularCochainMap_apply] at h
  rw [pullback_cls]
  refine Eq.trans (Eq.trans (congrArg a (SingularSimplex.ext_toMap fun t => ?_)) h) ?_
  · show toMap (ofPath (γ.map continuous_subtype_val)) t =
      i (toMap (ofPath (γ.map (ContinuousMap.inclusion hAH).continuous)) t)
    rw [toMap_ofPath, toMap_ofPath]
    rfl
  · rfl

end SpinorCocycle
