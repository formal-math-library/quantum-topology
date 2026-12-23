/-
Stokes' formula with all faces, for the weight one.
-/
import Canon.Lemmas.FieldTheory.BVBFV.Stokes.ConfigurationStokes
import Canon.Lemmas.FieldTheory.BVBFV.Stokes.FaceInduction

/-!
# The sum over all strata

Without a weight Stokes' formula takes all strata.  In dimension one the boundary points of a
configuration are distinct, and the weight one becomes the indicator of distinct boundary points:
it differs from one only where neither the integrals nor the faces see it.

* `BVBFV.exists_unitWeight`: the weight one.
* `BVBFV.configurationIntegral_eq_sum_stratumFace`: the formula.

This file contains lemmas and auxiliary definitions only.
-/

open Filter Function Module Set
open scoped Manifold ContDiff Topology

set_option maxSynthPendingDepth 3

noncomputable section

namespace BVBFV

variable {n k m : ℕ} {P : PolarisedManifold n}

/-- Every form of degree one on a space of dimension zero vanishes, so the differential of a
function of boundary points does in dimension one. -/
theorem covector_boundary_eq_zero (hn : n = 0) (G : GaugeData n P.M P.N) (b : Fin m)
    (h : P.N → ℝ) (x : Fin k → P.M) (y : Fin m → P.N) :
    (PointArgument.boundary b h : PointArgument k m P.M P.N).covector G x y = 0 := by
  subst hn
  refine ContinuousAlternatingMap.ext fun w => ?_
  refine (ContinuousAlternatingMap.compContinuousLinearMap_apply _ _ _).trans ?_
  exact ContinuousAlternatingMap.map_coord_zero _ (0 : Fin 1)
    (Subsingleton.elim (α := EuclideanSpace ℝ (Fin 0)) _ _)

/-- **The weight one**: a smooth function of the points, one on distinct boundary points,
locally constant, and zero where boundary points meet in dimension one. -/
theorem exists_unitWeight (G : GaugeData n P.M P.N) :
    ∃ χ : PointFunction k m P.M P.N, χ.IsSmooth (n := n) ∧
      (∀ x y, χ.covector G x y = 0) ∧
      (∀ x y, (n = 0 → Injective y) → χ.eval G.incl x y = 1) ∧
      (n = 0 → ∀ z : (Fin k → P.M) × (Fin m → P.N), ¬Injective z.2 →
        (fun z : (Fin k → P.M) × (Fin m → P.N) => χ.eval G.incl z.1 z.2) =ᶠ[𝓝 z] 0) := by
  classical
  by_cases hn : n = 0
  · subst hn
    have hsingle : ∀ z : P.N, IsOpen ({z} : Set P.N) := fun z => by
      refine (Set.Subset.antisymm (fun z' hz' => ?_) (by simp [mem_chart_source]) :
        (chartAt (EuclideanSpace ℝ (Fin 0)) z).source = {z}) ▸
          (chartAt (EuclideanSpace ℝ (Fin 0)) z).open_source
      exact (chartAt (EuclideanSpace ℝ (Fin 0)) z).injOn hz' (mem_chart_source _ z)
        (Subsingleton.elim (α := EuclideanSpace ℝ (Fin 0)) _ _)
    have : DiscreteTopology P.N := discreteTopology_iff_isOpen_singleton.2 hsingle
    have : Finite P.N := finite_of_compact_of_discrete
    have : Fintype P.N := Fintype.ofFinite P.N
    let q : ℕ := Fintype.card (Fin m × P.N)
    let e : Fin q ≃ Fin m × P.N := (Fintype.equivFin _).symm
    let pairs := (Finset.univ : Finset (Fin m × Fin m)).filter fun p => p.1 ≠ p.2
    let out : (Fin q → ℝ) → ℝ := fun v =>
      ∏ p ∈ pairs, (1 - ∑ z : P.N, v (e.symm (p.1, z)) * v (e.symm (p.2, z)))
    let arg : Fin q → PointArgument k m P.M P.N := fun i =>
      PointArgument.boundary (e i).1 fun z => if z = (e i).2 then 1 else 0
    let χ : PointFunction k m P.M P.N := ⟨q, arg, out⟩
    have hout : ∀ (y : Fin m → P.N) (v : Fin q → ℝ),
        (∀ b z, v (e.symm (b, z)) = if y b = z then 1 else 0) →
        out v = if Injective y then 1 else 0 := by
      intro y v hv
      simp only [out, hv, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true]
      split_ifs with hy
      · refine Finset.prod_eq_one fun p hp => ?_
        rw [if_neg fun h => (Finset.mem_filter.1 hp).2 (hy h).symm, sub_zero]
      · obtain ⟨a, b, hab, hne⟩ := Function.not_injective_iff.1 hy
        refine Finset.prod_eq_zero (i := (a, b)) (by simp [pairs, hne]) ?_
        rw [if_pos hab.symm, sub_self]
    have hval : ∀ x (y : Fin m → P.N) (b : Fin m) (z : P.N),
        (arg (e.symm (b, z))).eval G.incl x y = if y b = z then 1 else 0 := by
      intro x y b z
      simp only [arg, e.apply_symm_apply, PointArgument.eval]
    have heval : ∀ x y, χ.eval G.incl x y = if Injective y then 1 else 0 := fun x y =>
      hout y (fun i => (arg i).eval G.incl x y) (hval x y)
    refine ⟨χ, ⟨fun i => contMDiff_of_discreteTopology, contDiff_prod fun p _ =>
        contDiff_const.sub (ContDiff.sum fun z _ =>
          (contDiff_apply ℝ ℝ _).mul (contDiff_apply ℝ ℝ _))⟩, fun x y => ?_,
      fun x y hy => by rw [heval, if_pos (hy rfl)], fun _ z hz => ?_⟩
    · exact Finset.sum_eq_zero fun i _ =>
        (congrArg (_ • ·) (covector_boundary_eq_zero rfl G _ _ x y)).trans (smul_zero _)
    · have hopen : IsOpen {z' : (Fin k → P.M) × (Fin m → P.N) | z'.2 = z.2} :=
        (isOpen_discrete {z.2}).preimage continuous_snd
      filter_upwards [hopen.mem_nhds rfl] with z' (hz' : z'.2 = z.2)
      simp [heval, hz', hz]
  · let χ : PointFunction k m P.M P.N := ⟨0, fun i => i.elim0, fun _ => 1⟩
    refine ⟨χ, ⟨fun i => i.elim0, contDiff_const⟩, fun x y => ?_, fun x y _ => rfl,
      fun h => absurd h hn⟩
    exact Finset.sum_eq_zero fun i _ => i.elim0

variable {G : GaugeData n P.M P.N} {S : List (PointFactor n k m P.M P.N)}

/-- A weight of one on configurations of distinct boundary points does not change a face. -/
theorem stratumFace_unitWeight {f : (Fin k → P.M) × (Fin m → P.N) → ℝ}
    (hf : ∀ x y, (n = 0 → Injective y) → f (x, y) = 1) (T : Stratum k m) :
    stratumFace G S T f = stratumFace G S T fun _ => 1 := by
  rcases T with T | T
  · refine (configurationIntegral_congr fun x' y' hx hy _ w => ?_).2
    by_cases hT : n = 0 ∧ 2 ≤ T.1.2.card
    · have hzero : boundaryClusterFace G T.bulk T.side P.boundaryOrientation (valueList G S)
          x' y' w = 0 := by
        obtain ⟨rfl, h2⟩ := hT
        rw [boundaryClusterFace, show relativeDomain (n := 0) (k' := T.1.1.card - 1) T.1.2.card = ∅
          from Set.eq_empty_of_forall_notMem fun u hu => absurd
            (hu.2.2 (Subsingleton.elim (u.2 ⟨0, by omega⟩) (u.2 ⟨1, by omega⟩)))
            (by simp [Fin.ext_iff])]
        simp
      simp [hzero]
    · refine congrArg (fun r : ℝ => (r : ℂ) * _) (hf _ _ fun hn => ?_)
      have hc : T.1.2.card ≤ 1 := by
        rw [not_and, not_le] at hT
        have := hT hn
        omega
      intro a b hab
      obtain ⟨i | i, rfl⟩ := T.side.surjective a <;> obtain ⟨i' | i', rfl⟩ := T.side.surjective b
      · exact congrArg _ (congrArg Sum.inl (Fin.ext (by omega)))
      · exact absurd (hy (by simpa [boundaryCollapse, Fin.tail] using hab))
          (Fin.succ_ne_zero _).symm
      · exact absurd (hy (by simpa [boundaryCollapse, Fin.tail] using hab)) (Fin.succ_ne_zero _)
      · exact congrArg _ (congrArg Sum.inr
          (Fin.succ_injective _ (hy (by simpa [boundaryCollapse, Fin.tail] using hab))))
  · exact (configurationIntegral_congr fun x' y _ hy _ w =>
      congrArg (fun r : ℝ => (r : ℂ) * _) (hf _ _ fun _ => by simpa [interiorCollapse] using hy)).2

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

/-- **Stokes' formula with all faces.** -/
theorem configurationIntegral_eq_sum_stratumFace :
    configurationIntegral P.orientation P.boundaryOrientation dW =
      ∑ T : Stratum k m, stratumFace G S T fun _ => 1 := by
  obtain ⟨χ, hχ, hd, h1, h0⟩ := exists_unitWeight (k := k) (m := m) G
  have h := stokes_strata hincl heta hS hdW hstokes hQ hQ0 hlim hface Finset.univ χ hχ
    (fun T hT => absurd (Finset.mem_univ T) hT) h0
  have hzero : configurationIntegral P.orientation P.boundaryOrientation
      (covectorProduct G S χ) = 0 := by
    have hF : covectorProduct G S χ = fun x y w => (0 : ℂ) :=
      funext fun x => funext fun y => funext fun w => by
        rw [covectorProduct, hd, wedgeValue_eq_zero_of_mem (q := 1) (List.mem_cons_self ..),
          Complex.ofReal_zero]
    rw [hF]
    simp [configurationIntegral, configurationIntegrand]
  have hone : configurationIntegral P.orientation P.boundaryOrientation (fun x y w =>
      (χ.eval G.incl x y : ℂ) * dW x y w) =
        configurationIntegral P.orientation P.boundaryOrientation dW :=
    (configurationIntegral_congr fun x y _ hy _ w => by
      rw [h1 x y fun _ => hy, Complex.ofReal_one, one_mul]).2
  rw [hzero, add_zero, hone] at h
  exact h.trans (Finset.sum_congr rfl fun T _ => stratumFace_unitWeight h1 T)

end BVBFV
