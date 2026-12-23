/-
Generic paths of a diagram of genus zero.
-/
import Canon.FloerAnalysis.Naturality.Vertex
import Canon.Lemmas.HeegaardFloer.PointTransverse
import Canon.Lemmas.SymmetricProduct.Basic
import Mathlib.Tactic

/-!
# Generic paths in genus zero

The symmetric product of a diagram of genus zero is a point, so there every nearly symmetric path
is generic.

## Main results

* `FloerAnalysis.GenericPaths.eq_of_genus_eq_zero`: the generic paths are the nearly symmetric
  ones.
* `FloerAnalysis.GenericPaths.nonempty_of_genus_eq_zero`: there is one.
-/

open scoped Manifold ContDiff

open HeegaardFloer

namespace FloerAnalysis.GenericPaths

variable {M : Type*} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
  {o : Manifold.Orientation (𝓡 3) M}

/-- On a diagram of genus zero the generic paths are all the nearly symmetric paths. -/
theorem eq_of_genus_eq_zero (D : AnalyticDiagram o) (h0 : D.genus = 0) :
    GenericPaths D = {J | IsNearlySymmetricPathFor SymmetricProductSpace.mk
      D.nearDiagonal D.metric J} := by
  have hd : D.genus + 1 - 1 = 0 := by omega
  have : Subsingleton D.SymProduct := by
    refine ⟨fun x y => ?_⟩
    obtain ⟨p, rfl⟩ := SymmetricProductSpace.mk_surjective x
    obtain ⟨q, rfl⟩ := SymmetricProductSpace.mk_surjective y
    exact congrArg _ (funext fun k => (Fin.cast hd k).elim0)
  have : Subsingleton (Fin (D.genus + 1 - 1) → ℂ) :=
    ⟨fun a b => funext fun k => (Fin.cast hd k).elim0⟩
  have hF : ∀ F G : EndomorphismField 𝓘(ℝ, Fin (D.genus + 1 - 1) → ℂ) D.SymProduct, F = G :=
    fun F G => funext fun x => ContinuousLinearMap.ext fun v =>
      Subsingleton.elim (α := Fin (D.genus + 1 - 1) → ℂ) _ _
  refine Set.ext fun J => ⟨fun h => h.1, fun h => ⟨h, ?_,
    fun _ _ φ => PointModel.isTransverseClass (d := D.genus + 1 - 1) _ _ _ hd J φ⟩⟩
  obtain ⟨F, hF'⟩ := D.exists_isNearlySymmetric
  refine ⟨_, ⟨⟨Set.univ, isOpen_univ, (Set.inter_univ _).symm⟩, ?_, ?_,
    ?_⟩, fun r _ => ?_⟩
  · exact hF F (complexStructure _) ▸ hF'
  · have : Nonempty ↥{F' : EndomorphismField 𝓘(ℝ, Fin (D.genus + 1 - 1) → ℂ) D.SymProduct |
        IsNearlySymmetric (Set.range ∘ D.lower) (Set.range ∘ D.upper) D.marked D.nearDiagonal
          D.metric F'} := ⟨⟨F, hF'⟩⟩
    have : Subsingleton ↥{F' : EndomorphismField 𝓘(ℝ, Fin (D.genus + 1 - 1) → ℂ) D.SymProduct |
        IsNearlySymmetric (Set.range ∘ D.lower) (Set.range ∘ D.upper) D.marked D.nearDiagonal
          D.metric F'} := ⟨fun A B => Subtype.ext (hF _ _)⟩
    infer_instance
  · rintro F' - u v h
    obtain ⟨-, -, U, V, -, -, -, -, Z, ε, hZ, hcross, hn⟩ := h
    refine absurd hn ?_
    rw [show Z = ∅ from Finset.eq_empty_of_forall_notMem fun c hc => ?_]
    · simp
    · obtain ⟨p, -, k, -⟩ := (hZ c (Metric.mem_closedBall.2 (by simpa using (hcross c hc).1.le))).2 hc
      exact (Fin.cast hd k).elim0
  · show IsNearlySymmetric _ _ _ _ _ _
    exact hF F (J r) ▸ hF'

/-- A diagram of genus zero has a generic path. -/
theorem nonempty_of_genus_eq_zero (D : AnalyticDiagram o) (h0 : D.genus = 0) :
    (GenericPaths D).Nonempty := by
  rw [eq_of_genus_eq_zero D h0]
  obtain ⟨F, hF⟩ := D.exists_isNearlySymmetric
  exact ⟨fun _ => F, hF.2⟩

end FloerAnalysis.GenericPaths
