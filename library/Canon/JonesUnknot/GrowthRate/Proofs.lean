/-
Detection of the unknot by the coloured Jones polynomials, under the growth rate conjecture:
proof.
-/
import Canon.JonesUnknot.GrowthRate.Statements
import Canon.Lemmas.Covering.FiniteGeneration
import Canon.Lemmas.Diagram.ExistsCode
import Canon.Lemmas.Diagram.KinkedUnlink
import Canon.Lemmas.FundamentalGroup.Sphere
import Canon.Lemmas.LinkPoly.ColoredJonesInvariance
import Canon.Lemmas.Manifold3.SurgeryHomologySphere
import Canon.Lemmas.SU2Rep.GenericValues
import Canon.Lemmas.SingularHomology.HurewiczCovering
import Canon.Lemmas.WRT.KnotSurgeryValue

/-!
# The growth rate conjecture and the detection of the unknot: proof

The two directions of Andersen's observation are of different kinds.

* If the knot is the unknot, its coloured Jones polynomials are those of the unknot because the
  coloured Jones polynomial of a diagram depends only on the knot
  (`LinkPoly.coloredJones_eq_of_isDiagramOfSphere`).  This rests on three facts: the bracket of a
  cable of a diagram depends only on the knot and on the writhe, a curl multiplies the bracket
  cabled by the Chebyshev polynomial `S_N` by `(-1) ^ N A ^ (±(N ^ 2 + 2 N))`, and a knot has a
  diagram of every writhe, a closed braid diagram obtained from one of them by stabilisations.
* If the knot is not the unknot, `+1` surgery on it gives an integral homology sphere whose
  group has a non-trivial homomorphism to `SU(2)`, so the exponent `d` is non-negative.  If
  the coloured Jones polynomials of the knot were those of the unknot, the surgery formula would
  give this manifold the quantum invariants of the 3-sphere, which tend to `0`: this contradicts
  the sharp growth rate.
-/

open scoped Manifold ContDiff Topology

namespace JonesUnknot

/-- For a finitely generated perfect group with a non-trivial representation in `SU(2)`, half of
the largest generic value of `h¹ - h⁰` on the set of all representations is non-negative. -/
theorem halfGenericMax_univ_nonneg_of_commutator_eq_top {Γ : Type*} [Group Γ] [Group.FG Γ]
    (hΓ : commutator Γ = ⊤) {ρ : Γ →* Matrix.specialUnitaryGroup (Fin 2) ℂ} (hρ : ρ ≠ 1) :
    0 ≤ SU2Rep.halfGenericMax (Set.univ : Set (Γ →* Matrix.specialUnitaryGroup (Fin 2) ℂ)) := by
  have h := SU2Rep.neg_h0_div_two_le_halfGenericMax (S := Set.univ) (Set.mem_univ ρ)
  rw [SU2Rep.h0_eq_zero_of_commutator_eq_top hΓ hρ] at h
  simpa using h

/-- For the fundamental group of an integral homology 3-sphere with a non-trivial representation
in `SU(2)`, half of the largest generic value of `h¹ - h⁰` on the set of all representations is
non-negative. -/
theorem halfGenericMax_univ_nonneg_of_isIntegralHomologySphere {Y : Type}
    [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
    (hY : Manifold3.IsIntegralHomologySphere (𝓡 3) Y) (y : Y)
    {ρ : FundamentalGroup Y y →* Matrix.specialUnitaryGroup (Fin 2) ℂ} (hρ : ρ ≠ 1) :
    0 ≤ SU2Rep.halfGenericMax
      (Set.univ : Set (FundamentalGroup Y y →* Matrix.specialUnitaryGroup (Fin 2) ℂ)) := by
  obtain ⟨-, hT2, hcomp, -, hconn, hH⟩ := hY
  have : LocallyPathConnectedSpace Y :=
    ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin 3)) Y
  have : PathConnectedSpace Y := pathConnectedSpace_iff_connectedSpace.mpr inferInstance
  have hperf : commutator (FundamentalGroup Y y) = ⊤ :=
    (Hurewicz.subsingleton_homology_one_iff_commutator ULift.moduleEquiv y).mp hH
  have : Group.FG (FundamentalGroup Y y) :=
    ChartedSpace.fundamentalGroup_fg (EuclideanSpace ℝ (Fin 3)) Y y
  exact halfGenericMax_univ_nonneg_of_commutator_eq_top hperf hρ

/-- A sequence of complex numbers whose absolute values are `√(2/r) sin(π/r)` from `r = 3` on
tends to `0` after division by `r ^ d`, for every `d ≥ 0`. -/
theorem tendsto_norm_div_rpow_of_norm_eq {Z : ℕ → ℂ} {d : ℝ} (hd : 0 ≤ d)
    (hZ : ∀ r : ℕ, 3 ≤ r → ‖Z r‖ = √(2 / r) * Real.sin (Real.pi / r)) :
    Filter.Tendsto (fun r : ℕ => ‖Z r‖ / (r : ℝ) ^ d) Filter.atTop (𝓝 0) := by
  have h0 : Filter.Tendsto (fun r : ℕ => √(2 / (r : ℝ))) Filter.atTop (𝓝 0) := by
    have h1 : Filter.Tendsto (fun r : ℕ => (2 : ℝ) / (r : ℝ)) Filter.atTop (𝓝 0) :=
      tendsto_const_div_atTop_nhds_zero_nat 2
    have h2 := (Real.continuous_sqrt.tendsto 0).comp h1
    rw [Real.sqrt_zero] at h2
    exact h2
  refine squeeze_zero' (Filter.Eventually.of_forall fun r => by positivity) ?_ h0
  filter_upwards [Filter.eventually_ge_atTop 3] with r hr
  rw [hZ r hr]
  have hr1 : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast (by omega : 1 ≤ r)
  have hpow : (1 : ℝ) ≤ (r : ℝ) ^ d := Real.one_le_rpow hr1 hd
  have hs : Real.sin (Real.pi / r) ≤ 1 := Real.sin_le_one _
  have hsq : 0 ≤ √(2 / (r : ℝ)) := Real.sqrt_nonneg _
  have hpi : 0 ≤ Real.sin (Real.pi / r) := by
    apply Real.sin_nonneg_of_nonneg_of_le_pi
    · positivity
    · exact div_le_self Real.pi_pos.le hr1
  calc √(2 / (r : ℝ)) * Real.sin (Real.pi / r) / (r : ℝ) ^ d
      ≤ √(2 / (r : ℝ)) * 1 / 1 := by gcongr
    _ = √(2 / (r : ℝ)) := by ring


/-- The round circle is a diagram of the unknot of the 3-sphere. -/
theorem isDiagramOfSphere_roundCircle (o : LinkPoly.roundCircle.Orientation) :
    LinkPoly.roundCircle.IsDiagramOfSphere o Knot.unknot.toSphere := by
  have hD := Diagram.PD.isDiagramOfSphere_unlink_of_numCrossings_eq_zero LinkPoly.roundCircle o rfl
  have h1 : Knot.unlink 1 = Knot.unknot := by
    refine Knot.Link.ext fun i t => ?_
    have hi : i = 0 := Subsingleton.elim i 0
    subst hi
    show Knot.unlinkCurve ((0 : Fin 1) : ℕ) t = Knot.unknotCurve t
    rw [Fin.val_zero, Knot.unlinkCurve_zero]
  have h2 : LinkPoly.roundCircle.loops = 1 := rfl
  rw [h2, h1] at hD
  exact hD

/-- The converse half of the detection of the unknot, under the two hypotheses. -/
theorem isotopic_unknot_of_coloredJones_eq
    (hsurgery : ∀ K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1,
      ¬ K.IsotopicB Knot.unknot.toSphere →
      ∀ T : Knot.Tube K, T.IsZeroFramed →
      ∀ (M : Type) [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
        [IsManifold (𝓡 3) ∞ M] (oM : Manifold.Orientation (𝓡 3) M),
        Manifold3.IsOrientedDehnSurgery (Manifold.sphereOrientation 3) T (fun _ => 1)
          (fun _ => 1) oM →
        ∀ x : M, ∃ ρ : FundamentalGroup M x →* Matrix.specialUnitaryGroup (Fin 2) ℂ, ρ ≠ 1)
    (hgrowth : ∀ (Y : Type) [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
        [IsManifold (𝓡 3) ∞ Y] (o : Manifold.Orientation (𝓡 3) Y),
        Manifold3.IsIntegralHomologySphere (𝓡 3) Y →
        ∀ (y : Y) (Z : ℕ → ℂ), (∀ r : ℕ, 3 ≤ r → WRT.IsWittenValue r Y o (Z r)) →
          Filter.IsBoundedUnder (· ≤ ·) Filter.atTop
              (fun r : ℕ => ‖Z r‖ / (r : ℝ) ^ SU2Rep.halfGenericMax
                (Set.univ : Set (FundamentalGroup Y y →* Matrix.specialUnitaryGroup (Fin 2) ℂ))) ∧
            ¬ Filter.Tendsto
              (fun r : ℕ => ‖Z r‖ / (r : ℝ) ^ SU2Rep.halfGenericMax
                (Set.univ : Set (FundamentalGroup Y y →* Matrix.specialUnitaryGroup (Fin 2) ℂ)))
              Filter.atTop (nhds 0))
    (K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1)
    (hJ : ∀ N : ℕ, 1 ≤ N → ∀ (P : Diagram.PD) (o : P.Orientation), P.IsDiagramOfSphere o K →
      ∀ (P' : Diagram.PD) (o' : P'.Orientation),
        P'.IsDiagramOfSphere o' Knot.unknot.toSphere →
          LinkPoly.coloredJones P o N = LinkPoly.coloredJones P' o' N) :
    K.IsotopicB Knot.unknot.toSphere := by
  by_contra hK
  have : SimplyConnectedSpace (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :=
    EuclideanSpace.simplyConnectedSpace_sphere (n := 3) (by norm_num)
  obtain ⟨T, hT, hTo, -⟩ :=
    Knot.Tube.exists_isZeroFramed_preservesOrientation_sphere K isOpen_univ (Set.subset_univ _)
  obtain ⟨M, _, _, _, _, oM, hM, hZ⟩ :=
    Manifold3.exists_isOrientedDehnSurgery_and_isIntegralHomologySphere
      (Manifold.sphereOrientation 3) T hT hTo 1
  obtain ⟨P, o, hP⟩ := Diagram.PD.exists_isDiagramOfSphere_link K
  have hne : Nonempty M := by
    obtain ⟨-, -, -, -, hconn, -⟩ := hZ
    exact hconn.toNonempty
  obtain ⟨x⟩ := hne
  obtain ⟨ρ, hρ⟩ := hsurgery K hK T hT M oM hM x
  have hd := halfGenericMax_univ_nonneg_of_isIntegralHomologySphere hZ x hρ
  have hW : ∀ r : ℕ, 3 ≤ r → WRT.IsWittenValue r M oM
      (((√(2 / r) * Real.sin (Real.pi / r) : ℝ) : ℂ)) := fun r hr =>
    WRT.isWittenValue_of_coloredJones_eq_roundCircle hP LinkPoly.roundCircleOrientation
      (fun n hn => hJ n hn P o hP _ _ (isDiagramOfSphere_roundCircle _)) hT hTo hM (by omega)
  refine (hgrowth M oM hZ x _ hW).2 (tendsto_norm_div_rpow_of_norm_eq hd fun r hr => ?_)
  rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg]
  have hr1 : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast (by omega : 1 ≤ r)
  exact mul_nonneg (Real.sqrt_nonneg _) (Real.sin_nonneg_of_nonneg_of_le_pi (by positivity)
    (div_le_self Real.pi_pos.le hr1))
/-- Conditional detection of the unknot by the coloured Jones polynomials (Andersen).  Suppose
two things.

First, whenever `K` is a non-trivial knot in the 3-sphere and `(M, oM)` is obtained from the
3-sphere, with its standard orientation, by Dehn surgery along `K` with coefficient `+1`, the
coefficient being read in a zero-framed tube `T` around `K`, the fundamental group of `M`, at
any base point, has a non-trivial homomorphism to `SU(2)`.

Second, the growth rate conjecture holds in its sharp form for integral homology spheres: for
every closed oriented integral homology 3-sphere `(Y, o)`, with `d` half of the largest generic
value of `h¹ - h⁰` on the irreducible components of the set of all homomorphisms from its
fundamental group to `SU(2)`, and for every sequence `Z` whose terms `Z r`, `r ≥ 3`, are the
values of the quantum `SU(2)` invariant of `(Y, o)` in Witten's normalisation, the sequence
`|Z r| / r ^ d` is bounded and does not tend to `0` as `r` tends to infinity.

Then the coloured Jones polynomials detect the unknot.  Let `K` be a knot in the 3-sphere.  Both
`K` and the unknot have diagrams.  If `K` is isotopic to the standard unknotted circle of the
3-sphere, then for every `N ≥ 1` the `N`-th coloured Jones polynomial computed from any diagram
of `K` is the polynomial computed from any diagram of the unknot.  Conversely, if for every
`N ≥ 1` the `N`-th coloured Jones polynomial computed from some diagram of `K` is the one computed
from some diagram of the unknot, then `K` is isotopic to the standard unknotted circle.

Route: the source gives the argument in two remarks. It names only the two hypotheses, and tacitly
uses that the coloured Jones polynomials are invariants of the knot and determine the invariants of
the surgered manifold.

The diagrams exist by `Diagram.PD.exists_isDiagramOfSphere_link`.

If `K` is trivial, the source uses that the coloured Jones polynomial is an invariant of the
knot.  This is `LinkPoly.coloredJones_eq_of_isDiagramOfSphere`, proved for all knots of the
3-sphere in `Canon.Lemmas.LinkPoly.ColoredJonesInvariance`: the bracket of a cable of a diagram
depends only on the knot and the writhe (`LinkPoly.bracketAt_cable_eq_of_isDiagramOfSphere`); a
curl multiplies the bracket cabled by `S_N` by the twist factor
(`LinkPoly.multiBracketAt_chebyshevS_of_addsCurl`, from
`LinkPoly.multiBracket_chebyshevS_mul_eval_of_addsCurl`, `LinkPoly.multiBracket_eq_kink_of_addsCurl`
and `LinkPoly.multiBracket_kinkCode_chebyshevS`, with the product formula
`LinkPoly.multiBracket_kinkCode_mul_kinkCode`), so the coloured Jones polynomial is unchanged by
a curl (`LinkPoly.coloredJones_eq_of_isOrientedMove_curl`); and a knot is isotopic to a closed
braid by Alexander's theorem (`Knot.Link.exists_isotopic_braided`,
`Braid.IsBraided.exists_isClosure`) and has closed braid diagrams of every writhe, stabilisations
of one of them (`Braid.IsClosedBraid.exists_isClosedBraid_writhe_add`, from
`Braid.IsClosedBraid.exists_isotopic_stabilised` and `Braid.Stabilise.isOrientedMove`).

For the converse, the hypothesis gives for every `N ≥ 1` one diagram of `K` and one diagram of
the unknot with the same `N`-th polynomial; by the same invariance, applied to `K` and to the
unknot, every diagram of `K` and every diagram of the unknot then have the same `N`-th
polynomial, which is the hypothesis of `JonesUnknot.isotopic_unknot_of_coloredJones_eq`.

If `K` is not trivial, the manifold `M` of `+1` surgery on `K` exists and is an integral homology
sphere (`Knot.Tube.exists_isZeroFramed_preservesOrientation_sphere`,
`Manifold3.exists_isOrientedDehnSurgery_and_isIntegralHomologySphere`), and by the first
hypothesis, the programme of Kronheimer and Mrowka, its group has a non-trivial homomorphism to
`SU(2)`.  The source's first remark, that a manifold with the quantum invariants of the 3-sphere
has no non-central representation if the growth rate conjecture holds, is
`JonesUnknot.halfGenericMax_univ_nonneg_of_isIntegralHomologySphere` together with
`JonesUnknot.tendsto_norm_div_rpow_of_norm_eq`: the group of `M` is perfect
(`Hurewicz.subsingleton_homology_one_iff_commutator`) and finitely generated
(`ChartedSpace.fundamentalGroup_fg`), a non-trivial homomorphism of a perfect group has
`h⁰ = 0` (`SU2Rep.h0_eq_zero_of_commutator_eq_top`), so the exponent `d` is at least `0`
(`SU2Rep.neg_h0_div_two_le_halfGenericMax`), while the invariants
`√(2/r) sin(π/r)` of the 3-sphere tend to `0`. By the surgery formula the coloured Jones polynomials
of `K` determine the quantum invariants of `M`
(`WRT.IsKirbyMelvinValue.diagramValue_eq_of_coloredJones_eq`), and trivial ones give those of the
3-sphere (`WRT.isWittenValue_of_coloredJones_eq_roundCircle`).

Departures: the exponent `-3/2` of the 3-sphere is not computed, the decay of its
invariants being used directly; the growth rate hypothesis is the sharp one of the statement,
not the upper bound of the source's conjecture, which alone does not give the implication; and
the invariance of the coloured Jones polynomials of diagrams, which the source takes as known,
is proved for every knot. -/
theorem isotopic_unknot_iff_coloredJones_eq_of_growthRate_proved
    (hsurgery : ∀ K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1,
      ¬ K.IsotopicB Knot.unknot.toSphere →
      ∀ T : Knot.Tube K, T.IsZeroFramed →
      ∀ (M : Type) [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
        [IsManifold (𝓡 3) ∞ M] (oM : Manifold.Orientation (𝓡 3) M),
        Manifold3.IsOrientedDehnSurgery (Manifold.sphereOrientation 3) T (fun _ => 1)
          (fun _ => 1) oM →
        ∀ x : M, ∃ ρ : FundamentalGroup M x →* Matrix.specialUnitaryGroup (Fin 2) ℂ, ρ ≠ 1)
    (hgrowth : ∀ (Y : Type) [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
        [IsManifold (𝓡 3) ∞ Y] (o : Manifold.Orientation (𝓡 3) Y),
        Manifold3.IsIntegralHomologySphere (𝓡 3) Y →
        ∀ (y : Y) (Z : ℕ → ℂ), (∀ r : ℕ, 3 ≤ r → WRT.IsWittenValue r Y o (Z r)) →
          Filter.IsBoundedUnder (· ≤ ·) Filter.atTop
              (fun r : ℕ => ‖Z r‖ / (r : ℝ) ^ SU2Rep.halfGenericMax
                (Set.univ : Set (FundamentalGroup Y y →* Matrix.specialUnitaryGroup (Fin 2) ℂ))) ∧
            ¬ Filter.Tendsto
              (fun r : ℕ => ‖Z r‖ / (r : ℝ) ^ SU2Rep.halfGenericMax
                (Set.univ : Set (FundamentalGroup Y y →* Matrix.specialUnitaryGroup (Fin 2) ℂ)))
              Filter.atTop (nhds 0))
    (K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1) :
    (∃ (P : Diagram.PD) (o : P.Orientation), P.IsDiagramOfSphere o K) ∧
      (∃ (P' : Diagram.PD) (o' : P'.Orientation),
        P'.IsDiagramOfSphere o' Knot.unknot.toSphere) ∧
      (K.IsotopicB Knot.unknot.toSphere →
        ∀ N : ℕ, 1 ≤ N → ∀ (P : Diagram.PD) (o : P.Orientation), P.IsDiagramOfSphere o K →
          ∀ (P' : Diagram.PD) (o' : P'.Orientation),
            P'.IsDiagramOfSphere o' Knot.unknot.toSphere →
              LinkPoly.coloredJones P o N = LinkPoly.coloredJones P' o' N) ∧
      ((∀ N : ℕ, 1 ≤ N → ∃ (P : Diagram.PD) (o : P.Orientation) (P' : Diagram.PD)
          (o' : P'.Orientation), P.IsDiagramOfSphere o K ∧
            P'.IsDiagramOfSphere o' Knot.unknot.toSphere ∧
              LinkPoly.coloredJones P o N = LinkPoly.coloredJones P' o' N) →
        K.IsotopicB Knot.unknot.toSphere) := by
  refine ⟨Diagram.PD.exists_isDiagramOfSphere_link K,
    Diagram.PD.exists_isDiagramOfSphere_link _,
    fun hK N _ P o hP P' o' hP' => LinkPoly.coloredJones_eq_of_isDiagramOfSphere hK hP hP' N,
    fun hJ => isotopic_unknot_of_coloredJones_eq hsurgery hgrowth K
      fun N hN Q q hQ Q' q' hQ' => ?_⟩
  obtain ⟨P, o, P', o', hP, hP', h⟩ := hJ N hN
  rw [LinkPoly.coloredJones_eq_of_isDiagramOfSphere (Knot.Link.IsotopicB.refl K) hQ hP N, h,
    LinkPoly.coloredJones_eq_of_isDiagramOfSphere (Knot.Link.IsotopicB.refl _) hP' hQ' N]

end JonesUnknot
