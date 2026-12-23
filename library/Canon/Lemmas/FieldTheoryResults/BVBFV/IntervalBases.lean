/-
The interval without an end in the `A`-representation, with scaled dual bases.
-/
import Canon.FieldTheory.BVBFV.FeynmanData
import Canon.FieldTheory.BVBFV.TorsionHalfDensity
import Canon.Lemmas.FieldTheory.BVBFV.IntervalGaugeFixing
import Canon.Lemmas.FieldTheory.BVBFV.IntervalClasses
import Canon.Lemmas.FieldTheory.BVBFV.CohomologyPairing
import Canon.Lemmas.FieldTheory.BVBFV.IntervalPropagator

/-!
# The interval as a test manifold

The interval whose two ends carry the `B`-representation has one residual coordinate of each
kind.  The bases `a` and `a⁻¹ dt` of its cohomologies are dual, and in the first the torsion is
`|a|⁻¹`.

## Main definitions

* `FieldTheoryResults.BVBFV.IntervalWitness.bases`: these bases.
* `FieldTheoryResults.BVBFV.IntervalWitness.basesTwo`: the bases `dt` and `1` for two `A`-ends, of torsion
  one.
-/

open scoped Manifold ContDiff Matrix
open Module Manifold MeasureTheory Gauge.IsReidemeisterTorsion

set_option maxSynthPendingDepth 3

noncomputable section

namespace FieldTheoryResults.BVBFV.IntervalWitness

open _root_.BVBFV IntervalModel IntervalEdge

/-- The bases `a` and `a⁻¹ dt`. -/
def bases (a : ℝˣ) : ResidualBases gauge where
  rank := rankA
  basisA p := (IntervalModel.basisA p).unitsSMul fun _ => a
  basisB p := (IntervalModel.basisB p).unitsSMul fun _ => a⁻¹
  duality p i j := by
    obtain ⟨Φ, hΦ⟩ := free.exists_cohomologyPairing p (0 + 1 - p)
    have e : ∀ (x : free.cohomologyA p) (y : free.cohomologyB (0 + 1 - p)),
        free.wedgeIntegral (gauge.repB _ y).1.1 (gauge.repA _ x).1.1 = Φ y x := fun x y => by
      rw [← hΦ, gauge.classA_repA, gauge.classB_repB]
    have h : Φ (IntervalModel.basisB p i) (IntervalModel.basisA p j) = if i = j then 1 else 0 :=
      (e _ _).symm.trans (duality_basis p i j)
    simp only [e, Basis.unitsSMul_apply, Units.smul_def]
    simp only [map_smul, LinearMap.smul_apply, smul_eq_mul]
    rw [h, ← mul_assoc, ← Units.val_mul, mul_inv_cancel, Units.val_one, one_mul]

/-- The class of the unscaled basis is that of the constant one. -/
theorem basisA_eq (j : Fin (rankA 0)) : IntervalModel.basisA 0 j = oneClass :=
  ((gauge.classA_repA 0 _).symm.trans
    (congrArg (free.classA 0) (repA_basisA_zero j))).trans
      (congrArg (free.classA 0) (Subtype.ext (Subtype.ext (funext fun _ => rfl))))

/-- The basis of `bases a` is `basesNone` of `a`. -/
theorem bases_match (a : ℝˣ) (p : Fin (0 + 2)) :
    ∃ e : bettiNone p = (bases a).rank p,
      ∀ j, basesNone a.ne_zero p j = (bases a).basisA p (Fin.cast e j) := by
  fin_cases p
  · refine ⟨rfl, fun j => ?_⟩
    exact ((basesNone_apply a.ne_zero j).trans
      (congrArg ((a : ℝ) • ·) (basisA_eq j).symm)).trans
        (Basis.unitsSMul_apply (v := IntervalModel.basisA 0) (w := fun _ => a) j).symm
  · exact ⟨rfl, fun j => (show Fin 0 from j).elim0⟩

/-- Relative to no end the torsion in the basis `c` is `|c|⁻¹`. -/
theorem isRelativeTorsion {c : ℝ} (hc : c ≠ 0) :
    IsRelativeTorsion IntervalEdge.none (basesNone hc) |c|⁻¹ := by
  have faces : relativeFaces IntervalEdge.none edge =
      ({{0}, {1}, Finset.univ} : Finset (Finset (Fin 2))) := by
    classical
    ext s
    refine (mem_filter_faces_iff ∅ s).trans ?_
    simp [Fin.exists_fin_two, or_comm, or_left_comm]
  have period : ∀ (b : ℝ) (s : Finset (Fin 2)), s.card = 0 + 1 →
      facePeriod (P := IntervalEdge.none) (q := 0) edge (b • IntervalForms.ofFun fun _ => 1) s =
        b := by
    intro b s hs
    have hmem : s ∈ edge.faces ∧ s.card = 0 + 1 := ⟨Finset.card_pos.1 (by omega), hs⟩
    unfold facePeriod
    erw [dif_pos hmem]
    refine Eq.trans ?_ (setIntegral_point b)
    exact setIntegral_congr_fun (Set.toFinite (affineSimplex 0)).measurableSet fun x _ => mul_one b
  obtain ⟨hz, hd, hv⟩ := torsion_none faces hc
    (Z := fun p => Matrix.of fun _ _ => c) fun _ _ => rfl
  refine ⟨edge, fun p => Matrix.of fun _ _ => c, isOfClass_edge,
    exists_simplex_subset ∅, fun p => ⟨fun m => hz p m, fun j => ?_⟩, hd, hv.symm⟩
  rcases p with _ | p
  · refine ⟨c • IntervalForms.closedOne rfl, ((IntervalEdge.none.classA 0).map_smul c
      (IntervalForms.closedOne rfl)).trans (basesNone_apply hc j).symm, 0, fun a => ?_⟩
    rw [Matrix.mulVec_zero]
    exact ((add_zero _).trans (period c a.1.1 a.1.2.2)).symm
  · rcases p with _ | p <;> exact j.elim0

/-- The bases `dt` and `1` of the interval with two `A`-ends. -/
def basesTwo : ResidualBases IntervalPropagator.gaugeA where
  rank := ![0, 1]
  basisA
    | ⟨0, _⟩ =>
      have : Subsingleton ((interval Set.univ).cohomologyA 0) :=
        IntervalForms.subsingleton_cohomology_zero Set.univ_nonempty
      (Basis.empty _ : Basis (Fin 0) ℝ ((interval Set.univ).cohomologyA 0))
    | ⟨1, _⟩ => IntervalPropagator.lineBasis _ IntervalPropagator.bijective_classDt_univ
  basisB
    | ⟨0, _⟩ =>
      have : Subsingleton ((interval Set.univ).cohomologyB 1) :=
        IntervalForms.subsingleton_cohomology_one
          (Set.compl_ne_univ.2 (Set.univ_nonempty (α := Ends)))
      (Basis.empty _ : Basis (Fin 0) ℝ ((interval Set.univ).cohomologyB 1))
    | ⟨1, _⟩ => IntervalPropagator.lineBasis _ IntervalPropagator.bijective_classOne_compl
  duality := fun p => match p with
    | ⟨0, _⟩ => fun i => i.elim0
    | ⟨1, _⟩ => fun i j => by
      refine Eq.trans ?_ (if_pos (@Subsingleton.elim (Fin 1) _ i j)).symm
      refine Eq.trans (congrArg₂ (fun u v => (interval Set.univ).wedgeIntegral u v)
        (congrArg (fun u => u.1.1) (IntervalPropagator.lineRep_lineBasis _ IntervalPropagator.bijective_classOne_compl i))
        (congrArg (fun u => u.1.1) (IntervalPropagator.lineRep_lineBasis _ IntervalPropagator.bijective_classDt_univ j))) ?_
      exact (IntervalPropagator.wedgeIntegral_ofFun_one Set.univ IntervalForms.dt).trans IntervalForms.integral_dt

/-- The basis of `basesTwo` is `basesBoth` of one. -/
theorem basesTwo_match (p : Fin (0 + 2)) :
    ∃ e : bettiBoth p = basesTwo.rank p,
      ∀ j, basesBoth (one_ne_zero (α := ℝ)) p j = basesTwo.basisA p (Fin.cast e j) := by
  fin_cases p
  · exact ⟨rfl, fun j => (show Fin 0 from j).elim0⟩
  · refine ⟨rfl, fun j => ?_⟩
    refine ((basesBoth_apply one_ne_zero j).trans (one_smul ℝ _)).trans ?_
    exact ((IntervalPropagator.gaugeA.classA_repA 1 _).symm.trans
      (congrArg ((interval Set.univ).classA 1)
        (IntervalPropagator.lineRep_lineBasis _ IntervalPropagator.bijective_classDt_univ j))).symm

/-- Relative to both ends the torsion in the basis `dt` is one. -/
theorem isRelativeTorsion_two :
    IsRelativeTorsion IntervalEdge.both (basesBoth (one_ne_zero (α := ℝ))) 1 := by
  have faces : relativeFaces IntervalEdge.both edge =
      ({Finset.univ} : Finset (Finset (Fin 2))) := by
    classical
    ext s
    refine (mem_filter_faces_iff Set.univ s).trans ?_
    simp only [Set.mem_univ, not_true_eq_false, and_false, exists_false, or_false,
      Finset.mem_singleton]
  have period : ∀ (b : ℝ) (s : Finset (Fin 2)), s.card = 1 + 1 →
      facePeriod (P := IntervalEdge.both) (q := 1) edge (b • IntervalForms.dt) s = b := by
    intro b s hs
    have hmem : s ∈ edge.faces ∧ s.card = 1 + 1 := ⟨Finset.card_pos.1 (by omega), hs⟩
    obtain rfl : s = Finset.univ := Finset.eq_univ_of_card s (by rw [hs, Fintype.card_fin])
    unfold facePeriod
    erw [dif_pos hmem]
    refine (integral_const_mul b _).trans
      ((congrArg (b * ·) (setIntegral_dt ?_)).trans (mul_one b))
    intro x hx
    show (facePoint (Finset.univ : Finset (Fin 2)) hs _) 1 = x 0
    have he : ∀ i, ((Finset.univ : Finset (Fin 2)).orderIsoOfFin hs i : Fin 2) = i := by
      intro i
      rw [Finset.coe_orderIsoOfFin_apply]
      exact congrFun (Finset.orderEmbOfFin_unique hs (f := id) (fun _ => Finset.mem_univ _)
        strictMono_id).symm i
    simp only [facePoint, he, dif_pos hx, affineSimplex.toStdSimplex]
    simp
  obtain ⟨hz, hd, hv⟩ := torsion_both faces (one_ne_zero (α := ℝ))
    (Z := fun p => Matrix.of fun _ _ => (1 : ℝ)) fun _ _ => rfl
  refine ⟨edge, fun p => Matrix.of fun _ _ => 1, isOfClass_edge,
    exists_simplex_subset Set.univ, fun p => ⟨fun m => hz p m, fun j => ?_⟩, hd,
    Eq.trans abs_one.symm hv.symm⟩
  rcases p with _ | _ | p
  · exact j.elim0
  · refine ⟨(1 : ℝ) • IntervalForms.closedDt Set.univ, ((both.classA 1).map_smul (1 : ℝ)
      (IntervalForms.closedDt Set.univ)).trans (basesBoth_apply one_ne_zero j).symm, 0,
      fun a => ?_⟩
    rw [Matrix.mulVec_zero]
    exact ((add_zero _).trans (period 1 a.1.1 a.1.2.2)).symm
  · exact j.elim0

end FieldTheoryResults.BVBFV.IntervalWitness
