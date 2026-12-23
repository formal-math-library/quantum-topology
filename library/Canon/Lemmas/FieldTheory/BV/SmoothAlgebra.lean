/-
The prefactorization algebra of the observables with smooth first derivative.
-/
import Canon.Lemmas.FieldTheory.BV.FirstDerivative.Product
import Canon.Lemmas.FieldTheory.BV.SmoothDescent

/-!
# The algebra of the observables with smooth first derivative

The unit has smooth first derivative.  If a differential keeps smooth first derivatives, then
the observables that have them are a dg subalgebra on each open, and a prefactorization algebra in
which extensions preserve the bracket, as they are inclusions.

## Main results

* `BVTheory.LInfinityTheory.smoothObservables_isCommDGAlgebraOn`
* `BVTheory.LInfinityTheory.exists_isAlgebraOfElements_smoothObservables`
-/

open scoped Manifold ContDiff
open MeasureTheory TopologicalSpace

noncomputable section

universe u

namespace BVTheory

variable {n : ℕ} {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [T2Space M] [IsManifold (𝓡 n) ∞ M] [MeasurableSpace M] [BorelSpace M]

namespace LInfinityTheory

variable (T : LInfinityTheory n M)

/-- The unit has smooth first derivative, namely zero. -/
theorem observableOne_mem_smoothObservables (U : Opens M) :
    observableOne T.bundle ∈ T.smoothObservables U 0 :=
  T.mem_smoothObservables_iff.2 fun m => match m with
    | 0 => ⟨(observableOne_mem _).coeff 0, fun k h => absurd h (by omega)⟩
    | m + 1 => Submodule.zero_mem _

variable {d : Jet T.bundle → Jet T.bundle}
  (hA : ∀ U : Opens M, IsCommDGAlgebraOn ℝ (T.observables U) (observableOne T.bundle)
    observableMul d)
  (hd : ∀ (U : Opens M) q, ∀ O ∈ T.smoothObservables U q, d O ∈ T.smoothObservables U (q + 1))
include hA hd

/-- **The observables with smooth first derivative form a dg subalgebra** on each open. -/
theorem smoothObservables_isCommDGAlgebraOn (U : Opens M) :
    IsCommDGAlgebraOn ℝ (T.smoothObservables U) (observableOne T.bundle) observableMul d :=
  have h := hA U
  { zero_mem := fun _ => T.mem_smoothObservables_iff.2 fun _ => zero_mem _
    add_mem := fun _ _ ha _ hb => T.mem_smoothObservables_iff.2 fun m =>
      add_mem (T.mem_smoothObservables_iff.1 ha m) (T.mem_smoothObservables_iff.1 hb m)
    smul_mem := fun _ c _ ha => T.mem_smoothObservables_iff.2 fun m =>
      Submodule.smul_mem _ c (T.mem_smoothObservables_iff.1 ha m)
    one_mem := T.observableOne_mem_smoothObservables U
    mul_mem := fun p q _ ha _ hb => T.observableMul_mem_smoothObservables U p q ha hb
    d_mem := hd U
    add_mul := fun p q a ha a' ha' b hb => h.add_mul p q a ha.1 a' ha'.1 b hb.1
    smul_mul := fun p q c a ha b hb => h.smul_mul p q c a ha.1 b hb.1
    one_mul := fun p a ha => h.one_mul p a ha.1
    mul_assoc := fun p q r a ha b hb c hc => h.mul_assoc p q r a ha.1 b hb.1 c hc.1
    mul_comm := fun p q a ha b hb => h.mul_comm p q a ha.1 b hb.1
    d_add := fun p a ha b hb => h.d_add p a ha.1 b hb.1
    d_smul := fun p c a ha => h.d_smul p c a ha.1
    d_d := fun p a ha => h.d_d p a ha.1
    d_mul := fun p q a ha b hb => h.d_mul p q a ha.1 b hb.1 }

/-- **The prefactorization algebra of the observables with smooth first derivative**, in which
extensions preserve the bracket. -/
theorem exists_isAlgebraOfElements_smoothObservables :
    ∃ (F : PrefactorizationAlgebra.{u} ℝ M) (e : ∀ U p, (F.obj U).X p →ₗ[ℝ] Jet T.bundle),
      F.IsAlgebraOfElements e T.smoothObservables (observableOne T.bundle) observableMul d ∧
        ∀ {U V : Opens M} (h : U ≤ V) (p q : ℤ) (a : (F.obj U).X p) (b : (F.obj U).X q)
          (c : (F.obj U).X (p + q + 1)),
          e U (p + q + 1) c = T.poissonBracket (e U p a) (e U q b) →
            e V (p + q + 1) ((F.extend h).f _ c) =
              T.poissonBracket (e V p ((F.extend h).f p a)) (e V q ((F.extend h).f q b)) := by
  obtain ⟨F, e, hF, -⟩ := IsCommDGAlgebraOn.exists_isAlgebraOfElements
    (T.smoothObservables_isCommDGAlgebraOn hA hd) fun h q => T.smoothObservables_mono h q
  exact ⟨F, e, hF, fun h p q a b c hc => by
    rw [hF.map_extend, hF.map_extend, hF.map_extend, hc]⟩

end LInfinityTheory

end BVTheory
