/-
The cores of a completed flow meet transversely.
-/
import Canon.Bridge.Proofs.Sutured.IsolatedFlow.Closing.Orbits
import Canon.Other.Proofs.Lemmas.Manifold.MorseFlow.CutSystems
import Canon.Other.Proofs.Lemmas.Manifold.MorseFlow.SelfIndexing
import Canon.Other.Proofs.Lemmas.Skein.Transverse

/-!
# Transverse cores of a completed flow

An orbit from a saddle of index one to one of index two never enters the tube, so it lies on the
two discs of the side flow, which are coordinate planes of a chart with vertical orbits.  Hence
the two families of cores on a middle surface are transverse, with no isotopy.

## Main results

* `Canon.Sutured.FilledFlow.isTransverse_core`
-/

noncomputable section

open Set Filter Function Module
open scoped Manifold ContDiff Topology

namespace Canon.Sutured.FilledFlow

variable {M : ClosedOrientedManifold 3} {K : Knot.Link (𝓡 3) M.carrier 1} {h s : M.carrier → ℝ}
  {F : SideFlow (Manifold.Orientation.ofOther M.orientation) h s} (G : FilledFlow K F)
  (hh : Continuous h)
include hh

/-- The cores of saddle bands of the two kinds meet transversely. -/
theorem isTransverse_core (B : G.middle.SaddleBands) (B' : G.middle.reverse.SaddleBands)
    (q : G.flow.zeros 1) (q' : G.flow.reverse.zeros 1) :
    (B.core q).IsTransverse (B'.core q') := by
  obtain ⟨i, hi⟩ : (q : M.carrier) ∈ range F.low :=
    G.zeros_one ▸ (Finset.mem_coe.2 q.2)
  obtain ⟨j, hj⟩ : (q' : M.carrier) ∈ range F.high := by
    rw [← G.zeros_two, Finset.mem_coe]
    exact (congrArg (fun S => (q' : M.carrier) ∈ S)
      (G.flow.toLinearZeroFlow.reverse_zeros (show 1 ≤ 3 by omega))).mp q'.2
  set γ : SimpleClosedCurve (𝓡 2) G.middle.surface.carrier := B.core q
  set δ : SimpleClosedCurve (𝓡 2) G.middle.surface.carrier := B'.core q'
  have hb : ∀ a, Tendsto (fun t => G.flow.flow t (G.middle.collar (γ a, 0))) atBot (𝓝 (F.low i)) :=
    fun a => by
      have hm : γ a ∈ G.middle.comingFrom q.1 := (B.range_core q).subset ⟨a, rfl⟩
      have hm' : Tendsto (fun t => G.middle.collar (γ a, t)) atBot (𝓝 (F.low i)) := hi ▸ hm
      rwa [funext (G.middle.collar_eq_flow (γ a))] at hm'
  have ht : ∀ b, Tendsto (fun t => G.flow.flow t (G.middle.collar (δ b, 0))) atTop (𝓝 (F.high j)) :=
    fun b => by
      have hm : δ b ∈ G.middle.reverse.comingFrom q'.1 := (B'.range_core q').subset ⟨b, rfl⟩
      have hm' : Tendsto (fun t => G.middle.reverse.collar (δ b, t)) atBot (𝓝 (F.high j)) := hj ▸ hm
      have e : (fun t => G.middle.reverse.collar (δ b, t)) =
          fun t => G.flow.flow (-t) (G.middle.collar (δ b, 0)) := funext fun t =>
        (G.middle.reverse_collar (δ b) t).trans (G.middle.collar_eq_flow (δ b) (-t))
      rw [e] at hm'
      simpa [Function.comp_def] using hm'.comp tendsto_neg_atTop_atBot
  refine (SimpleClosedCurve.isTransverse_iff_linearIndependent (by simp)
    (γ := γ) (δ := δ)).2 fun a b hab => ?_
  set p := G.middle.collar (γ a, 0) with hp
  have hpq : p = G.middle.collar (δ b, 0) := by rw [hp, hab]
  obtain ⟨e, he, hpe, -, ⟨bas, hbas, -⟩, hvert, hplanes⟩ :=
    F.transverse i j p ((G.mem_connection_iff hh).2 ⟨hb a, hpq ▸ ht b⟩)
  -- the differential of the collar followed by the chart
  set L : EuclideanSpace ℝ (Fin 2) × ℝ →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
    (mfderiv (𝓡 3) (𝓡 3) e p).comp (mfderiv ((𝓡 2).prod 𝓘(ℝ)) (𝓡 3) G.middle.collar (γ a, 0))
  have hed : MDifferentiableAt (𝓡 3) (𝓡 3) e p :=
    ((contMDiffOn_of_mem_maximalAtlas he).contMDiffAt
      (e.open_source.mem_nhds hpe)).mdifferentiableAt
      (by simp)
  set De : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) := mfderiv (𝓡 3) (𝓡 3) e p
  have hL : Injective L := by
    refine Injective.comp (g := De) ?_
      ((G.middle.isLocalDiffeomorph (γ a, 0)).mfderivToContinuousLinearEquiv (by simp)).injective
    refine (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl
      (f := De.toLinearMap)).2 fun v => ?_
    refine ⟨∑ k, v (Fin.cast finrank_euclideanSpace_fin k) • bas k, ?_⟩
    refine (map_sum De (fun k => v (Fin.cast finrank_euclideanSpace_fin k) •
      (bas k : EuclideanSpace ℝ (Fin 3))) Finset.univ).trans ?_
    refine (Finset.sum_congr rfl fun k _ => (De.map_smul _ _).trans
      (congrArg (v (Fin.cast finrank_euclideanSpace_fin k) • ·) (hbas k))).trans ?_
    refine (Fintype.sum_equiv (finCongr finrank_euclideanSpace_fin) _
      (fun l => v l • EuclideanSpace.single l (1 : ℝ)) fun k => rfl).trans ?_
    ext l
    simp [Pi.single_apply]
  have hLv : L (0, 1) = EuclideanSpace.single 2 (1 : ℝ) := by
    show mfderiv (𝓡 3) (𝓡 3) e p (differential ((𝓡 2).prod 𝓘(ℝ)) (𝓡 3) G.middle.collar (γ a, 0)
      ((0 : EuclideanSpace ℝ (Fin 2)), (1 : ℝ))) = _
    rw [G.middle.differential_collar_vertical]
    have h1 := (hvert p hpe).2
    rwa [← G.field_eq p (hvert p hpe).1.le] at h1
  -- a velocity on a core lies in its plane, and only there
  have key : ∀ (η : SimpleClosedCurve (𝓡 2) G.middle.surface.carrier) (c : ℝ) (l : Fin 3),
      η c = γ a → (∀ᶠ u in 𝓝 c, e (G.middle.collar (η u, 0)) l = 0) →
      L (η.velocity c, 0) l = 0 := fun η c l hη hl => by
    have hd : HasMFDerivAt 𝓘(ℝ, ℝ) (𝓡 3) (fun u => e (G.middle.collar (η u, 0))) c
        (L.comp ((mfderiv 𝓘(ℝ, ℝ) (𝓡 2) η.toFun c).prod 0)) := by
      have h1 := ((η.contMDiff_toFun.mdifferentiableAt (by simp)).hasMFDerivAt).prodMk
        (hasMFDerivAt_const (I := 𝓘(ℝ, ℝ)) (I' := 𝓘(ℝ)) (0 : ℝ) c)
      have hη' : (η.toFun c, (0 : ℝ)) = (γ a, 0) := by rw [show η.toFun c = γ a from hη]
      have h2 := (G.middle.isLocalDiffeomorph.contMDiff.mdifferentiableAt (by simp)
        (x := (η.toFun c, (0 : ℝ)))).hasMFDerivAt.comp c h1
      have h3 := HasMFDerivAt.comp (g := e) c (by
        show HasMFDerivAt (𝓡 3) (𝓡 3) e (G.middle.collar (η.toFun c, 0)) (mfderiv (𝓡 3) (𝓡 3) e p)
        rw [hη']
        exact hed.hasMFDerivAt) h2
      rw [hη'] at h3
      exact h3
    have h4 := ((EuclideanSpace.proj l : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).hasMFDerivAt.comp c hd)
    have h5 : HasMFDerivAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun u => e (G.middle.collar (η u, 0)) l) c
        (0 : ℝ →L[ℝ] ℝ) :=
      (hasMFDerivAt_const (I := 𝓘(ℝ, ℝ)) (I' := 𝓘(ℝ, ℝ)) (0 : ℝ) c).congr_of_eventuallyEq hl
    exact DFunLike.congr_fun (hasMFDerivAt_unique h4 h5) (1 : ℝ)
  have hnhds : ∀ (η : SimpleClosedCurve (𝓡 2) G.middle.surface.carrier) (c : ℝ), η c = γ a →
      ∀ᶠ u in 𝓝 c, G.middle.collar (η u, 0) ∈ e.source := fun η c hη => by
    have hc : Continuous fun u => G.middle.collar (η u, 0) :=
      G.middle.isLocalDiffeomorph.contMDiff.continuous.comp
        (η.contMDiff_toFun.continuous.prodMk continuous_const)
    refine hc.continuousAt.preimage_mem_nhds (e.open_source.mem_nhds ?_)
    show G.middle.collar (η c, 0) ∈ e.source
    rwa [hη]
  have h1 : L (γ.velocity a, 0) 1 = 0 := key γ a 1 rfl <| by
    filter_upwards [hnhds γ a rfl] with u hu
    exact ((hplanes _ hu).1).1 ((G.mem_unstableIn_iff hh (F.low_zero i).1).2
      ⟨(hvert _ hu).1, hb u⟩)
  have h0 : L (δ.velocity b, 0) 0 = 0 := key δ b 0 hab.symm <| by
    filter_upwards [hnhds δ b hab.symm] with u hu
    exact ((hplanes _ hu).2.1).1 ((G.mem_stableIn_iff hh (F.high_zero j).1).2
      ⟨(hvert _ hu).1, ht u⟩)
  have hoff : ∀ v : EuclideanSpace ℝ (Fin 2), v ≠ 0 →
      ¬ (L (v, 0) 0 = 0 ∧ L (v, 0) 1 = 0) := by
    rintro v hv ⟨e0, e1⟩
    have : L (v, 0) = L (0, L (v, 0) 2) := by
      rw [show ((0 : EuclideanSpace ℝ (Fin 2)), L (v, 0) 2) = L (v, 0) 2 • ((0 : EuclideanSpace ℝ
        (Fin 2)), (1 : ℝ)) by simp, L.map_smul, hLv]
      ext l
      fin_cases l <;> simp [e0, e1]
    exact hv (congrArg Prod.fst (hL this))
  refine LinearIndependent.pair_iff.2 fun α β hαβ => ?_
  have hsum : L (α • γ.velocity a + β • δ.velocity b, 0) =
      α • L (γ.velocity a, 0) + β • L (δ.velocity b, 0) := by
    rw [← L.map_smul, ← L.map_smul, ← L.map_add]
    simp
  rw [hαβ, show ((0 : EuclideanSpace ℝ (Fin 2)), (0 : ℝ)) = 0 from rfl, map_zero] at hsum
  have e0 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 0) hsum
  have e1 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 1) hsum
  simp [h0, h1] at e0 e1
  exact ⟨e0.resolve_right fun h' => hoff _ (γ.immersion a) ⟨h', h1⟩,
    e1.resolve_right fun h' => hoff _ (δ.immersion b) ⟨h0, h'⟩⟩

end Canon.Sutured.FilledFlow

end
