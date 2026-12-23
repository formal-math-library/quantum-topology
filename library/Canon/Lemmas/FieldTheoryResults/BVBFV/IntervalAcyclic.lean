/-
The acyclic space of residual fields on the mixed interval.
-/
import Canon.FieldTheoryResults.BVBFV.ResidualSpace
import Canon.Lemmas.FieldTheoryResults.BVBFV.IntervalResidual
import Canon.Lemmas.FieldTheory.BVBFV.IntervalClasses
import Canon.FieldTheory.BVBFV.TorsionHalfDensity

/-!
# The mixed interval as an acyclic test space

The residual fields `t`, `dt` of the mixed interval, the empty bases of its cohomology and the
torsion one in them.

## Main definitions

* `FieldTheoryResults.BVBFV.IntervalWitness.residual`: the space of residual fields with differential one.
* `FieldTheoryResults.BVBFV.IntervalWitness.acyclicBases`: the empty dual bases.
-/

noncomputable section

namespace FieldTheoryResults.BVBFV.IntervalWitness

open scoped Manifold ContDiff Matrix
open Module Manifold

set_option maxSynthPendingDepth 3

open _root_.BVBFV IntervalModel IntervalPropagator

/-- The mixed interval with the residual fields `t` and `dt`. -/
def residual : ResidualSpace (interval leftEnd) where
  Res := Fin 2
  deg r := (r : ℕ)
  deg_le r := Nat.lt_succ_iff.1 r.2
  chi := residualChi
  chiDual := residualChiDual
  duality := residual_duality
  differential := residualDifferential
  differential_eq_zero := residualDifferential_eq_zero
  extDeriv_chi := extDeriv_residualChi
  extDeriv_chiDual := extDeriv_residualChiDual
  exists_cycle q α := by
    have := (subsingleton_left q).1
    exact ⟨0, fun _ _ => rfl, fun _ => by simp, 0, Subsingleton.elim _ _, fun x w => by simp; rfl⟩
  exists_primitive q a β ha hβ _ := residual_exists_primitive q a β ha hβ
  propagator := residualPropagator
  smooth_propagator := isSmoothOnTwoPoints_residualPropagator
  propagator_aPart z hz y _ _ _ := residualPropagator_aPart z hz y _
  propagator_bPart z hz x _ _ _ := residualPropagator_bPart z hz x _
  extDeriv_propagator := extDeriv_residualPropagator
  propagator_sphere := residualPropagator_sphere

/-- The empty bases of the cohomology of the mixed interval. -/
def acyclicBases : ResidualBases mixedGauge where
  rank _ := 0
  basisA p := IntervalEdge.emptyBasis (subsingleton_left (p : ℕ)).1
  basisB p := IntervalEdge.emptyBasis (subsingleton_left (0 + 1 - (p : ℕ))).2
  duality _ i := i.elim0

/-- They have no coordinates. -/
instance : IsEmpty acyclicBases.gaugeData.Res :=
  ⟨fun r => (show Fin 0 from r.2).elim0⟩

/-- The empty bases of all degrees. -/
def acyclicClasses (p : ℕ) :
    Basis (Fin (IntervalEdge.bettiOne p)) ℝ ((interval leftEnd).cohomologyA p) :=
  IntervalEdge.emptyBasis (subsingleton_left p).1

/-- They are those of `acyclicBases`. -/
theorem acyclicClasses_match (p : Fin (0 + 2)) :
    ∃ e : IntervalEdge.bettiOne p = acyclicBases.rank p,
      ∀ j, acyclicClasses p j = acyclicBases.basisA p (Fin.cast e j) :=
  ⟨rfl, fun j => j.elim0⟩

/-- The torsion of the mixed interval is one. -/
theorem isRelativeTorsion_acyclic : IsRelativeTorsion (interval leftEnd) acyclicClasses 1 := by
  have faces : relativeFaces (interval leftEnd) IntervalEdge.edge =
      ({{1}, Finset.univ} : Finset (Finset (Fin 2))) := by
    classical
    ext s
    refine (IntervalEdge.mem_filter_faces_iff leftEnd s).trans ?_
    simp [leftEnd, Fin.exists_fin_two, or_comm]
  obtain ⟨hz, hd, hv⟩ := IntervalEdge.torsion_one (v := (1 : Fin 2)) faces
    (Z := fun p => Matrix.of fun _ j => (0 : ℝ))
  exact ⟨IntervalEdge.edge, _, IntervalEdge.isOfClass_edge, IntervalEdge.exists_simplex_subset _,
    fun p => ⟨fun m => hz p m, fun j => j.elim0⟩, hd, hv.symm⟩

/-- The matrices of the empty space inside the space of `t` and `dt`. -/
def acyclicMatrix :
    Bool → (ResidualSpace.ofBases acyclicBases).Res → residual.Res → ℝ :=
  fun _ t => isEmptyElim (α := acyclicBases.gaugeData.Res) t

end FieldTheoryResults.BVBFV.IntervalWitness

end
