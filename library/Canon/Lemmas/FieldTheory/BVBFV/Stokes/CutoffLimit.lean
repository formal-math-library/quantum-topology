/-
The limit of the differential of a cutoff against a product, from the limits near single points.
-/
import Canon.Lemmas.FieldTheory.BVBFV.Stokes.CutoffScaling
import Canon.Lemmas.FieldTheory.BVBFV.Stokes.FaceInduction
import Mathlib.Topology.PartitionOfUnity

/-!
# The cutoff limit at a stratum

Where a stratum is away the differential of its cutoff vanishes at small scales, and at the
collapsed configurations the stratum meets.  So for a weight vanishing near the points where the
cluster is not alone, the limit of the differential of the cutoff against the product is minus the
face as soon as this holds for weights supported near single points of the generic locus: the
weight is divided by a partition of unity.

* `BVBFV.tendsto_cutoff_stratum`: the limit.

This file contains lemmas and auxiliary definitions only.
-/

open Filter Function Module Set
open scoped Manifold ContDiff Topology

set_option maxSynthPendingDepth 3

noncomputable section

namespace BVBFV

variable {n k m : ℕ} {P : PolarisedManifold n} {G : GaugeData n P.M P.N}
  {S : List (PointFactor n k m P.M P.N)} {T : Stratum k m}

/-- The face of a stratum is additive in the weight. -/
theorem stratumFace_finsetSum (hface : IsStratumFaceIntegrable G S T) {J : Type*} (s : Finset J)
    {g : J → (Fin k → P.M) × (Fin m → P.N) → ℝ} (hg : ∀ i ∈ s, Continuous (g i)) :
    stratumFace G S T (fun z => ∑ i ∈ s, g i z) = ∑ i ∈ s, stratumFace G S T (g i) := by
  rcases T with T | T
  · simp only [stratumFace, Complex.ofReal_sum, Finset.sum_mul]
    exact (configurationIntegral_finsetSum (oM := P.orientation) (oN := P.boundaryOrientation) s _
      fun i hi => IsConfigurationIntegrable.mul_continuous hface
        (χ := fun z => g i (boundaryCollapse P T.bulk T.side z.1 z.2))
        ((hg i hi).comp (continuous_boundaryCollapse P T.bulk T.side))).2
  · simp only [stratumFace, Complex.ofReal_sum, Finset.sum_mul]
    exact (configurationIntegral_finsetSum (oM := P.orientation) (oN := P.boundaryOrientation) s _
      fun i hi => IsConfigurationIntegrable.mul_continuous hface
        (χ := fun z => g i (interiorCollapse P T.points z.1 z.2))
        ((hg i hi).comp (continuous_interiorCollapse P T.points))).2

/-- The face of a stratum does not see weights vanishing on the stratum. -/
theorem stratumFace_eq_zero {g : (Fin k → P.M) × (Fin m → P.N) → ℝ}
    (hg : ∀ z ∈ Stratum.locus P T, g z = 0) : stratumFace G S T g = 0 := by
  rcases T with T | T
  · have h : ∀ x' y', boundaryCollapse P T.bulk T.side x' y' ∈
        Stratum.locus P (Sum.inl T : Stratum k m) := fun x' y' =>
      ⟨by simpa [boundaryCollapse] using isBoundaryPoint_incl P (y' 0),
        fun i => by simp [boundaryCollapse], fun b => by simp [boundaryCollapse]⟩
    simp [stratumFace, configurationIntegral, configurationIntegrand, hg _ (h _ _)]
  · have h : ∀ x' y, interiorCollapse P T.points x' y ∈
        Stratum.locus P (Sum.inr T : Stratum k m) := fun x' y i => by simp [interiorCollapse]
    simp [stratumFace, configurationIntegral, configurationIntegrand, hg _ (h _ _)]

/-- A weight supported where the weight of the stratum is positive sees the differential of the
cutoff only at large scales. -/
theorem eventually_mul_covectorProduct_eq_zero {Q : PointFunction k m P.M P.N}
    (hincl : Continuous G.incl) (hQ : Q.IsSmooth (n := n))
    {g : (Fin k → P.M) × (Fin m → P.N) → ℝ} (hpos : ∀ z ∈ tsupport g, 0 < Q.eval G.incl z.1 z.2) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ x y w,
      (g (x, y) : ℂ) * covectorProduct G S (Q.comp (faceCutoff ε)) x y w = 0 := by
  obtain ⟨a, ha, hle⟩ : ∃ a, 0 < a ∧ ∀ z ∈ tsupport g, a ≤ Q.eval G.incl z.1 z.2 := by
    rcases (tsupport g).eq_empty_or_nonempty with h | h
    · exact ⟨1, one_pos, by simp [h]⟩
    · obtain ⟨z₁, hz₁, hmin⟩ := (isClosed_tsupport g).isCompact.exists_isMinOn h
        (PointFunction.continuous_eval (n := n) hincl hQ).continuousOn
      exact ⟨_, hpos z₁ hz₁, hmin⟩
  have hsmall : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ε ^ 2 < a / 2 := nhdsWithin_le_nhds
    (((continuous_pow 2).tendsto' 0 0 (by simp)).eventually_lt_const (half_pos ha))
  filter_upwards [hsmall, self_mem_nhdsWithin] with ε h1 (h2 : 0 < ε) x y w
  by_cases hz : (x, y) ∈ tsupport g
  · have h3 : 2 < Q.eval G.incl x y / ε ^ 2 := by
      rw [lt_div_iff₀ (by positivity)]
      linarith [hle _ hz]
    rw [covectorProduct, PointFunction.covector_comp G hQ
      ((contDiff_faceCutoff ε).differentiable (by simp)), deriv_faceCutoff,
      cutoffSlope_eq_zero h3]
    simp [wedgeValue_eq_zero_of_mem (q := 1) (List.mem_cons_self ..)]
  · simp [image_eq_zero_of_notMem_tsupport hz]

/-- **The cutoff limit at a stratum.** If the differential of the cutoff of a stratum tends to
minus the face against weights supported near single points of the generic locus, it does against
every weight vanishing near the other points of the stratum. -/
theorem tendsto_cutoff_stratum (hincl : G.incl = P.incl) (heta : IsSmoothOnTwoPoints P G.eta)
    (hS : ∀ j ∈ S, j.IsRegular) {Q : PointFunction k m P.M P.N} (hQ : Q.IsSmooth (n := n))
    (hQ0 : ∀ x y, 0 ≤ Q.eval G.incl x y ∧
      (Q.eval G.incl x y = 0 ↔ (x, y) ∈ Stratum.locus P T))
    (hface : IsStratumFaceIntegrable G S T)
    (hlocal : ∀ z ∈ Stratum.genericLocus P T, ∃ U, IsOpen U ∧ z ∈ U ∧
      ∀ f : (Fin k → P.M) × (Fin m → P.N) → ℝ, Continuous f → tsupport f ⊆ U →
        Tendsto (fun ε => configurationIntegral P.orientation P.boundaryOrientation fun x y w =>
            (f (x, y) : ℂ) * covectorProduct G S (Q.comp (faceCutoff ε)) x y w)
          (𝓝[>] 0) (𝓝 (-stratumFace G S T f)))
    {f : (Fin k → P.M) × (Fin m → P.N) → ℝ} (hf : Continuous f)
    (hvan : ∀ z ∈ Stratum.locus P T, z ∉ Stratum.genericLocus P T → f =ᶠ[𝓝 z] 0) :
    Tendsto (fun ε => configurationIntegral P.orientation P.boundaryOrientation fun x y w =>
        (f (x, y) : ℂ) * covectorProduct G S (Q.comp (faceCutoff ε)) x y w)
      (𝓝[>] 0) (𝓝 (-stratumFace G S T f)) := by
  classical
  choose U hUo hUz hU using hlocal
  have hK : tsupport f ∩ Stratum.locus P T ⊆
      ⋃ z : Stratum.genericLocus P T, U z.1 z.2 := fun z hz => by
    have hg : z ∈ Stratum.genericLocus P T :=
      by_contra fun h => notMem_tsupport_iff_eventuallyEq.2 (hvan z hz.2 h) hz.1
    exact mem_iUnion.2 ⟨⟨z, hg⟩, hUz z hg⟩
  obtain ⟨t, ht⟩ :=
    ((isClosed_tsupport f).inter (T.isClosed_locus P)).isCompact.elim_finite_subcover
      (fun z : Stratum.genericLocus P T => U z.1 z.2) (fun z => hUo _ _) hK
  let V : Option t → Set ((Fin k → P.M) × (Fin m → P.N)) :=
    fun o => o.elim (Stratum.locus P T)ᶜ fun z => U z.1.1 z.1.2
  obtain ⟨ρ, hρ⟩ := PartitionOfUnity.exists_isSubordinate (isClosed_tsupport f) V
    (fun o => o.rec (T.isClosed_locus P).isOpen_compl fun z => hUo _ _)
    fun z hz => by
      by_cases hzl : z ∈ Stratum.locus P T
      · obtain ⟨z', hz', hmem⟩ := mem_iUnion₂.1 (ht ⟨hz, hzl⟩)
        exact mem_iUnion.2 ⟨some ⟨z', hz'⟩, hmem⟩
      · exact mem_iUnion.2 ⟨none, hzl⟩
  let g : Option t → (Fin k → P.M) × (Fin m → P.N) → ℝ := fun o z => ρ o z * f z
  have hg : ∀ o, Continuous (g o) := fun o => (ρ o).continuous.mul hf
  have hgV : ∀ o, tsupport (g o) ⊆ V o := fun o => (tsupport_mul_subset_left).trans (hρ o)
  have hsum : f = fun z => ∑ o, g o z := funext fun z => by
    rw [← Finset.sum_mul]
    by_cases hz : z ∈ tsupport f
    · rw [← finsum_eq_sum_of_fintype, ρ.sum_eq_one hz, one_mul]
    · rw [image_eq_zero_of_notMem_tsupport hz, mul_zero]
  have hint : ∀ o ε, IsConfigurationIntegrable P.orientation P.boundaryOrientation fun x y w =>
      (g o (x, y) : ℂ) * covectorProduct G S (Q.comp (faceCutoff ε)) x y w := fun o ε => by
    refine IsConfigurationIntegrable.mul_continuous ?_ (hg o)
    simpa using PointFunction.isConfigurationIntegrable_covector hincl heta
      (hQ.comp (contDiff_faceCutoff ε)) S hS 1
  have hlim : ∀ o, Tendsto (fun ε => configurationIntegral P.orientation P.boundaryOrientation
      fun x y w => (g o (x, y) : ℂ) * covectorProduct G S (Q.comp (faceCutoff ε)) x y w)
      (𝓝[>] 0) (𝓝 (-stratumFace G S T (g o))) := by
    rintro (_ | z)
    · have hoff : ∀ z ∈ tsupport (g none), z ∉ Stratum.locus P T := fun z hz => hgV none hz
      rw [stratumFace_eq_zero fun z hz => image_eq_zero_of_notMem_tsupport fun h => hoff z h hz,
        neg_zero]
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_mul_covectorProduct_eq_zero (S := S)
        (hincl ▸ P.smooth_incl.continuous) hQ (g := g none) fun z hz =>
          (hQ0 z.1 z.2).1.lt_of_ne fun h => hoff z hz ((hQ0 z.1 z.2).2.1 h.symm)] with ε hε
      simp only [hε]
      simp [configurationIntegral, configurationIntegrand]
    · exact hU _ _ (g (some z)) (hg _) (hgV (some z))
  rw [hsum, stratumFace_finsetSum hface _ fun o _ => hg o, ← Finset.sum_neg_distrib]
  simp only [Complex.ofReal_sum, Finset.sum_mul]
  refine (tendsto_finsetSum _ fun o _ => hlim o).congr fun ε => ?_
  exact (configurationIntegral_finsetSum (oM := P.orientation) (oN := P.boundaryOrientation)
    Finset.univ _ fun o _ => hint o ε).2.symm

end BVBFV
