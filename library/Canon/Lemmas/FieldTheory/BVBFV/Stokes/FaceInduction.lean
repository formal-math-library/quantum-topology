/-
Stokes' formula with faces from the limits at the single strata.
-/
import Canon.Lemmas.FieldTheory.BVBFV.Stokes.ClusterFace
import Canon.Lemmas.FieldTheory.BVBFV.Stokes.ClusterStrata
import Canon.Lemmas.FieldTheory.BVBFV.Stokes.ConfigurationLimit
import Canon.Lemmas.FieldTheory.BVBFV.Stokes.WedgeList
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# Adding the faces one stratum at a time

A product of factors has a differential for which integration by parts against weights vanishing
near the faces holds.  Each stratum has a cutoff function, and the differential of its cutoff
against the product tends to minus the face.  Adding the strata by increasing depth gives Stokes'
formula for every weight which vanishes near the strata left out.

* `BVBFV.faceCutoff`: the cutoff at a scale.
* `BVBFV.stratumFace`: the integral of a weighted face.
* `BVBFV.stokes_strata`: the formula.

This file contains lemmas and auxiliary definitions only.
-/

open Filter Function Module Set
open scoped Manifold ContDiff Topology

set_option maxSynthPendingDepth 3

noncomputable section

namespace BVBFV

variable {n k m : ℕ} {P : PolarisedManifold n} (G : GaugeData n P.M P.N)
  (S : List (PointFactor n k m P.M P.N))

/-- The product of factors as a list of forms. -/
abbrev valueList (x : Fin k → P.M) (y : Fin m → P.N) :
    List (HomForm (ConfigurationVector n k m)) :=
  S.map fun j => ⟨j.degree, j.value G x y⟩

/-- The cutoff at scale `ε`: zero up to `ε ^ 2`, one from twice that on. -/
def faceCutoff (ε a : ℝ) : ℝ :=
  Real.smoothTransition (a / ε ^ 2 - 1)

theorem contDiff_faceCutoff (ε : ℝ) : ContDiff ℝ ∞ (faceCutoff ε) :=
  Real.smoothTransition.contDiff.comp ((contDiff_id.div_const _).sub contDiff_const)

theorem faceCutoff_eq_zero {ε a : ℝ} (h : a / ε ^ 2 ≤ 1) : faceCutoff ε a = 0 :=
  Real.smoothTransition.zero_of_nonpos (by linarith)

theorem abs_faceCutoff_le (ε a : ℝ) : |faceCutoff ε a| ≤ 1 := by
  rw [faceCutoff, abs_of_nonneg (Real.smoothTransition.nonneg _)]
  exact Real.smoothTransition.le_one _

theorem tendsto_faceCutoff {a : ℝ} (ha : 0 < a) :
    Tendsto (fun ε => faceCutoff ε a) (𝓝[>] 0) (𝓝 1) := by
  refine tendsto_const_nhds.congr' ?_
  have h : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ε ^ 2 < a / 2 := nhdsWithin_le_nhds
    (((continuous_pow 2).tendsto' 0 0 (by simp)).eventually_lt_const (by linarith))
  filter_upwards [h, self_mem_nhdsWithin] with ε h1 (h2 : 0 < ε)
  refine (Real.smoothTransition.one_of_one_le ?_).symm
  rw [le_sub_iff_add_le, le_div_iff₀ (by positivity)]
  linarith

/-- The integral of the face of a stratum against a weight. -/
def stratumFace : Stratum k m → ((Fin k → P.M) × (Fin m → P.N) → ℝ) → ℂ
  | Sum.inl T, f => configurationIntegral P.orientation P.boundaryOrientation fun x' y' w =>
      (f (boundaryCollapse P T.bulk T.side x' y') : ℂ) *
        (boundaryClusterFace G T.bulk T.side P.boundaryOrientation (valueList G S) x' y' w : ℂ)
  | Sum.inr T, f => configurationIntegral P.orientation P.boundaryOrientation fun x' y w =>
      (f (interiorCollapse P T.points x' y) : ℂ) *
        (interiorClusterFace T.points P.orientation (valueList G S) x' y w : ℂ)

/-- The face of a stratum is absolutely integrable. -/
def IsStratumFaceIntegrable : Stratum k m → Prop
  | Sum.inl T => IsConfigurationIntegrable P.orientation P.boundaryOrientation fun x' y' w =>
      (boundaryClusterFace G T.bulk T.side P.boundaryOrientation (valueList G S) x' y' w : ℂ)
  | Sum.inr T => IsConfigurationIntegrable P.orientation P.boundaryOrientation fun x' y w =>
      (interiorClusterFace T.points P.orientation (valueList G S) x' y w : ℂ)

/-- The product of a covector with the factors, as a function of configurations. -/
abbrev covectorProduct (φ : PointFunction k m P.M P.N) (x : Fin k → P.M) (y : Fin m → P.N)
    (w : Fin (k * (n + 1) + m * n) → ConfigurationVector n k m) : ℂ :=
  (wedgeValue (⟨1, φ.covector G x y⟩ :: valueList G S x y) w : ℂ)

variable {G S}

/-- A weight in front of a covector. -/
theorem covectorProduct_mul_comp {φ Q : PointFunction k m P.M P.N} (hφ : φ.IsSmooth (n := n))
    (hQ : Q.IsSmooth (n := n)) (ε : ℝ) (x : Fin k → P.M) (y : Fin m → P.N)
    (w : Fin (k * (n + 1) + m * n) → ConfigurationVector n k m) :
    covectorProduct G S (φ.mul (Q.comp (faceCutoff ε))) x y w =
      (φ.eval G.incl x y : ℂ) * covectorProduct G S (Q.comp (faceCutoff ε)) x y w +
        (faceCutoff ε (Q.eval G.incl x y) : ℂ) * covectorProduct G S φ x y w := by
  simp only [covectorProduct]
  rw [PointFunction.covector_mul G hφ (hQ.comp (contDiff_faceCutoff ε)), PointFunction.eval_comp]
  have h := wedgeValue_add [] (valueList G S x y)
    (φ.eval G.incl x y • (Q.comp (faceCutoff ε)).covector G x y)
    (faceCutoff ε (Q.eval G.incl x y) • φ.covector G x y) w
  simp only [List.nil_append] at h
  have h1 := wedgeValue_smul [] (valueList G S x y) (φ.eval G.incl x y)
    ((Q.comp (faceCutoff ε)).covector G x y) w
  have h2 := wedgeValue_smul [] (valueList G S x y) (faceCutoff ε (Q.eval G.incl x y))
    (φ.covector G x y) w
  simp only [List.nil_append] at h1 h2
  rw [h, h1, h2]
  push_cast
  ring

section Weights

variable {T : Stratum k m}
  {f : (Fin k → P.M) × (Fin m → P.N) → ℝ} {θ : ℝ → (Fin k → P.M) × (Fin m → P.N) → ℝ}

/-- Continuous weights tending to one off a stratum as deep may be passed to the limit in the face
of another. -/
theorem tendsto_stratumFace {T' : Stratum k m} (hface : IsStratumFaceIntegrable G S T')
    (hf : Continuous f) (hθc : ∀ ε, Continuous (θ ε)) (hθle : ∀ ε z, |θ ε z| ≤ 1)
    (hne : T ≠ T') (hdepth : T'.depth ≤ T.depth)
    (hθlim : ∀ z, z ∉ T.locus P → Tendsto (fun ε => θ ε z) (𝓝[>] 0) (𝓝 1)) :
    Tendsto (fun ε => stratumFace G S T' fun z => f z * θ ε z) (𝓝[>] 0)
      (𝓝 (stratumFace G S T' f)) := by
  obtain ⟨R, hR⟩ := (isCompact_range hf).exists_bound_of_continuousOn continuousOn_id
  have hbound : ∀ ε z, |f z * θ ε z| ≤ R := fun ε z => by
    rw [abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) (hθle ε z)).trans (hR _ (mem_range_self z))
  have key : ∀ z, z ∉ T.locus P →
      Tendsto (fun ε => f z * θ ε z) (𝓝[>] 0) (𝓝 (f z)) := fun z hz => by
    simpa using (hθlim z hz).const_mul (f z)
  rcases T' with T' | T'
  · refine tendsto_configurationIntegral_mul
      (χ := fun ε z => f (boundaryCollapse P T'.bulk T'.side z.1 z.2) *
        θ ε (boundaryCollapse P T'.bulk T'.side z.1 z.2))
      (χ₀ := fun z => f (boundaryCollapse P T'.bulk T'.side z.1 z.2)) hface
      (Eventually.of_forall fun ε => (hf.mul (hθc ε)).comp
        (continuous_boundaryCollapse P T'.bulk T'.side))
      (Eventually.of_forall fun ε z => hbound ε _)
      fun x y hx hy hxi => key _ (boundaryCollapse_notMem_locus hx hy hxi hne hdepth)
  · refine tendsto_configurationIntegral_mul
      (χ := fun ε z => f (interiorCollapse P T'.points z.1 z.2) *
        θ ε (interiorCollapse P T'.points z.1 z.2))
      (χ₀ := fun z => f (interiorCollapse P T'.points z.1 z.2)) hface
      (Eventually.of_forall fun ε => (hf.mul (hθc ε)).comp
        (continuous_interiorCollapse P T'.points))
      (Eventually.of_forall fun ε z => hbound ε _)
      fun x y hx _ hxi => key _ (interiorCollapse_notMem_locus hx hxi hne hdepth)

end Weights

variable (hincl : G.incl = P.incl) (heta : IsSmoothOnTwoPoints P G.eta)
  (hS : ∀ j ∈ S, j.IsRegular)
  {dW : (Fin k → P.M) → (Fin m → P.N) →
    (Fin (k * (n + 1) + m * n) → ConfigurationVector n k m) → ℂ}
  (hdW : IsConfigurationIntegrable P.orientation P.boundaryOrientation dW)
  (hstokes : ∀ φ : PointFunction k m P.M P.N, φ.IsSmooth (n := n) →
    (∀ z ∈ tsupport fun z : (Fin k → P.M) × (Fin m → P.N) => φ.eval G.incl z.1 z.2,
      Injective z.1 ∧ (n = 0 → Injective z.2) ∧ ∀ v, (𝓡∂ (n + 1)).IsInteriorPoint (z.1 v)) →
    configurationIntegral P.orientation P.boundaryOrientation (fun x y w =>
        (φ.eval G.incl x y : ℂ) * dW x y w) +
      configurationIntegral P.orientation P.boundaryOrientation (covectorProduct G S φ) = 0)
  {Q : Stratum k m → PointFunction k m P.M P.N}
  (hQ : ∀ T, (Q T).IsSmooth (n := n))
  (hQ0 : ∀ T x y, 0 ≤ (Q T).eval G.incl x y ∧
    ((Q T).eval G.incl x y = 0 ↔ (x, y) ∈ Stratum.locus P T))
  (hlim : ∀ T (f : (Fin k → P.M) × (Fin m → P.N) → ℝ), Continuous f →
    (∀ z ∈ Stratum.locus P T, z ∉ Stratum.genericLocus P T → f =ᶠ[𝓝 z] 0) →
    Tendsto (fun ε => configurationIntegral P.orientation P.boundaryOrientation fun x y w =>
        (f (x, y) : ℂ) * covectorProduct G S ((Q T).comp (faceCutoff ε)) x y w)
      (𝓝[>] 0) (𝓝 (-stratumFace G S T f)))
  (hface : ∀ T, IsStratumFaceIntegrable G S T)

include hincl heta hS hdW hstokes hQ hQ0 hlim hface

/-- **Stokes' formula with the faces of a set of strata**, for a weight vanishing near the
others. -/
theorem stokes_strata (s : Finset (Stratum k m)) :
    ∀ χ : PointFunction k m P.M P.N, χ.IsSmooth (n := n) →
      (∀ T ∉ s, ∀ z ∈ Stratum.locus P T,
        (fun z : (Fin k → P.M) × (Fin m → P.N) => χ.eval G.incl z.1 z.2) =ᶠ[𝓝 z] 0) →
      (n = 0 → ∀ z, ¬Injective z.2 →
        (fun z : (Fin k → P.M) × (Fin m → P.N) => χ.eval G.incl z.1 z.2) =ᶠ[𝓝 z] 0) →
      configurationIntegral P.orientation P.boundaryOrientation (fun x y w =>
          (χ.eval G.incl x y : ℂ) * dW x y w) +
        configurationIntegral P.orientation P.boundaryOrientation (covectorProduct G S χ) =
        ∑ T ∈ s, stratumFace G S T fun z => χ.eval G.incl z.1 z.2 := by
  classical
  have hc : Continuous G.incl := hincl ▸ P.smooth_incl.continuous
  induction s using Finset.induction_on_max_value Stratum.depth with
  | empty =>
    intro χ hχ hvan hvan0
    rw [Finset.sum_empty]
    refine hstokes χ hχ fun z hz => ?_
    have hnot : ¬(fun z : (Fin k → P.M) × (Fin m → P.N) => χ.eval G.incl z.1 z.2) =ᶠ[𝓝 z] 0 :=
      fun h => (notMem_tsupport_iff_eventuallyEq.2 h) hz
    obtain ⟨h1, h2⟩ := injective_and_isInteriorPoint_of_notMem_locus fun T hT =>
      hnot (hvan T (Finset.notMem_empty T) z hT)
    exact ⟨h1, fun hn => by_contra fun h => hnot (hvan0 hn z h), h2⟩
  | insert T s hT hmax ih =>
    intro χ hχ hvan hvan0
    set f : (Fin k → P.M) × (Fin m → P.N) → ℝ := fun z => χ.eval G.incl z.1 z.2
    have hf : Continuous f := PointFunction.continuous_eval (n := n) hc hχ
    have hQc : Continuous fun z : (Fin k → P.M) × (Fin m → P.N) => (Q T).eval G.incl z.1 z.2 :=
      PointFunction.continuous_eval (n := n) hc (hQ T)
    let θ : ℝ → (Fin k → P.M) × (Fin m → P.N) → ℝ := fun ε z =>
      faceCutoff ε ((Q T).eval G.incl z.1 z.2)
    have hθc : ∀ ε, Continuous (θ ε) := fun ε => (contDiff_faceCutoff ε).continuous.comp hQc
    -- the identity at a positive scale
    let χ' : ℝ → PointFunction k m P.M P.N := fun ε => χ.mul ((Q T).comp (faceCutoff ε))
    have heval : ∀ ε x y, (χ' ε).eval G.incl x y = f (x, y) * θ ε (x, y) := fun ε x y => by
      simp only [χ', PointFunction.eval_mul, PointFunction.eval_comp, f, θ]
    have hid : ∀ ε, 0 < ε →
        configurationIntegral P.orientation P.boundaryOrientation (fun x y w =>
            (θ ε (x, y) : ℂ) * ((f (x, y) : ℂ) * dW x y w)) +
          (configurationIntegral P.orientation P.boundaryOrientation (fun x y w =>
              (f (x, y) : ℂ) * covectorProduct G S ((Q T).comp (faceCutoff ε)) x y w) +
            configurationIntegral P.orientation P.boundaryOrientation (fun x y w =>
              (θ ε (x, y) : ℂ) * covectorProduct G S χ x y w)) =
          ∑ T' ∈ s, stratumFace G S T' fun z => f z * θ ε z := by
      intro ε hε
      have hχ' : (χ' ε).IsSmooth (n := n) :=
        hχ.mul ((hQ T).comp (contDiff_faceCutoff ε))
      have h := ih (χ' ε) hχ' (fun T' hT' z hz => ?_) fun hn z hz => ?_
      · simp only [heval] at h
        rw [← h]
        congr 1
        · refine congrArg _ (funext fun x => funext fun y => funext fun w => ?_)
          push_cast
          ring
        · rw [show covectorProduct G S (χ' ε) = fun x y w =>
              (f (x, y) : ℂ) * covectorProduct G S ((Q T).comp (faceCutoff ε)) x y w +
                (θ ε (x, y) : ℂ) * covectorProduct G S χ x y w from
            funext fun x => funext fun y => funext fun w => covectorProduct_mul_comp hχ (hQ T) ε x y w]
          refine (configurationIntegral_add (oM := P.orientation) (oN := P.boundaryOrientation)
            (IsConfigurationIntegrable.mul_continuous ?_ hf)
            (IsConfigurationIntegrable.mul_continuous ?_ (hθc ε))).symm
          · simpa using PointFunction.isConfigurationIntegrable_covector hincl heta
              ((hQ T).comp (contDiff_faceCutoff ε)) S hS 1
          · simpa using PointFunction.isConfigurationIntegrable_covector hincl heta hχ S hS 1
      · rcases eq_or_ne T' T with rfl | hne
        · have h0 := (hQ0 T' z.1 z.2).2.2 hz
          have hlt : ∀ᶠ z' in 𝓝 z, (Q T').eval G.incl z'.1 z'.2 / ε ^ 2 < 1 :=
            ((hQc.div_const (ε ^ 2)).tendsto z).eventually_lt_const (by rw [h0]; simp)
          filter_upwards [hlt] with z' hz'
          simp [heval, θ, faceCutoff_eq_zero hz'.le]
        · filter_upwards [hvan T' (by simp [hne, hT']) z hz] with z' hz'
          simp only [Pi.zero_apply] at hz' ⊢
          rw [heval]
          simp [f, hz']
      · filter_upwards [hvan0 hn z hz] with z' hz'
        simp only [Pi.zero_apply] at hz' ⊢
        rw [heval]
        simp [f, hz']
    -- the limit
    have hθle : ∀ ε z, |θ ε z| ≤ 1 := fun ε z => abs_faceCutoff_le _ _
    have hθlim : ∀ z, z ∉ Stratum.locus P T → Tendsto (fun ε => θ ε z) (𝓝[>] 0) (𝓝 1) :=
      fun z hz => tendsto_faceCutoff ((hQ0 T z.1 z.2).1.lt_of_ne fun h => hz
        ((hQ0 T z.1 z.2).2.1 h.symm))
    have hnice : ∀ x y, Injective x → (∀ v, (𝓡∂ (n + 1)).IsInteriorPoint (x v)) →
        (x, y) ∉ Stratum.locus P T := by
      intro x y hx hxi hmem
      rcases T with T | T
      · obtain ⟨q, hq, hv, -⟩ := (mem_locus_inl_iff T).1 hmem
        obtain ⟨v, hv'⟩ := T.2
        have e : x v = q := hv v hv'
        exact ((𝓡∂ (n + 1)).isInteriorPoint_iff_not_isBoundaryPoint _).mp (hxi v) (e.symm ▸ hq)
      · obtain ⟨v, hv, w, hw, hne⟩ := Finset.one_lt_card.1 T.2
        exact hne (hx ((mem_locus_inr_iff T).1 hmem v hv w hw))
    have hA : Tendsto (fun ε => configurationIntegral P.orientation P.boundaryOrientation
        fun x y w => (θ ε (x, y) : ℂ) * ((f (x, y) : ℂ) * dW x y w)) (𝓝[>] 0)
        (𝓝 (configurationIntegral P.orientation P.boundaryOrientation fun x y w =>
          (f (x, y) : ℂ) * dW x y w)) := by
      simpa using tendsto_configurationIntegral_mul (χ₀ := fun _ => 1)
        (IsConfigurationIntegrable.mul_continuous hdW hf) (Eventually.of_forall hθc)
        (Eventually.of_forall hθle) fun x y hx _ hxi => hθlim _ (hnice x y hx hxi)
    have hC : Tendsto (fun ε => configurationIntegral P.orientation P.boundaryOrientation
        fun x y w => (θ ε (x, y) : ℂ) * covectorProduct G S χ x y w) (𝓝[>] 0)
        (𝓝 (configurationIntegral P.orientation P.boundaryOrientation
          (covectorProduct G S χ))) := by
      simpa using tendsto_configurationIntegral_mul (χ₀ := fun _ => 1)
        (by simpa using PointFunction.isConfigurationIntegrable_covector hincl heta hχ S hS 1)
        (Eventually.of_forall hθc) (Eventually.of_forall hθle)
        fun x y hx _ hxi => hθlim _ (hnice x y hx hxi)
    have hB := hlim T f hf fun z hz hzg => by
      obtain ⟨T', hlt, hz'⟩ := Stratum.exists_deeper hz hzg
      refine hvan T' ?_ z hz'
      rw [Finset.mem_insert, not_or]
      exact ⟨fun h => (h ▸ hlt).false, fun h => (hmax T' h).not_gt hlt⟩
    have hR : ∀ T' ∈ s, Tendsto (fun ε => stratumFace G S T' fun z => f z * θ ε z) (𝓝[>] 0)
        (𝓝 (stratumFace G S T' f)) := fun T' hT' =>
      tendsto_stratumFace (hface T') hf hθc hθle
        (T := T) (fun h => hT (h.symm ▸ hT')) (hmax T' hT') hθlim
    have hlhs := hA.add (hB.add hC)
    have hrhs : Tendsto (fun ε => ∑ T' ∈ s, stratumFace G S T' fun z => f z * θ ε z) (𝓝[>] 0)
        (𝓝 (∑ T' ∈ s, stratumFace G S T' f)) := tendsto_finsetSum s hR
    have heq := tendsto_nhds_unique
      (hlhs.congr' (by filter_upwards [self_mem_nhdsWithin] with ε hε using hid ε hε)) hrhs
    rw [Finset.sum_insert hT, ← heq]
    ring

end BVBFV
