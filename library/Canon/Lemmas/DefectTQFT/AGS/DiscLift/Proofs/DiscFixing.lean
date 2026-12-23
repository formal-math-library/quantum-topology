import Canon.Lemmas.FundamentalGroup.FreeLoopValue
import Canon.Lemmas.FundamentalGroup.MapOfEqHomotopy
import Canon.Lemmas.FundamentalGroup.PathClassCancel
import Canon.Lemmas.StableMappingClass.Bridge.Proofs.CentredStraightening
import Canon.Lemmas.StableMappingClass.SeparatingCurve.SplitAction

/-!
# Diffeomorphisms that fix a disc

A diffeomorphism of a surface and a path that closes its action on the fundamental group are given.
Then the diffeomorphism is isotopic to one that is the identity on a given disc and acts on the
fundamental group at a point of the disc as the former does along the path.

## Main results

* `DefectTQFT.AGS.exists_fixing_disc`
-/

open Set Metric Topology FundamentalGroup
open scoped Manifold ContDiff unitInterval

noncomputable section

namespace DefectTQFT.AGS

/-- The maps at the two ends of a homotopy differ by the change of base point along the track. -/
theorem mapOfEq_eq_mulEquivOfPath_track {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {f f' : C(X, Y)} (H : f.Homotopy f') {x : X} {y z : Y} (hy : f x = y) (hz : f' x = z)
    (δ : Path y z) (hδ : ∀ t, δ t = H (t, x)) (a : FundamentalGroup X x) :
    mapOfEq f' hz a = fundamentalGroupMulEquivOfPath δ (mapOfEq f hy a) := by
  subst hy hz
  obtain rfl : δ = H.evalAt x := Path.ext (funext hδ)
  rw [mapOfEq_rfl_apply, mapOfEq_rfl_apply]
  exact map_eq_mulEquivOfPath_evalAt H x a

variable {S : Type} [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]
  [IsManifold (𝓡 2) ∞ S] [T2Space S] {o : Manifold.Orientation (𝓡 2) S}

/-- **A diffeomorphism is isotopic to one that fixes a disc**, with a prescribed action on the
fundamental group at a point `φ u` of the disc. -/
theorem exists_fixing_disc {φ : EuclideanSpace ℝ (Fin 2) → S} (hφ : IsOpenEmbedding φ)
    (hφd : IsLocalDiffeomorph (𝓡 2) (𝓡 2) ∞ φ) {f : S ≃ₜ S}
    (hf : f ∈ Surface.diffeoGroup o (∅ : Set S)) {v : S} (γ : Path (f v) v)
    {u : EuclideanSpace ℝ (Fin 2)} (hu : ‖u‖ ≤ 1) (c : Path v (φ u)) :
    ∃ F ∈ Surface.diffeoGroup o (∅ : Set S), EqOn F id (φ '' closedBall 0 1) ∧
      Homeomorph.IsotopicThrough ⊤ F f ∧ ∃ hF : F (φ u) = φ u, ∀ a : FundamentalGroup S v,
        mapOfEq (F : C(S, S)) hF (fundamentalGroupMulEquivOfPath c a) =
          fundamentalGroupMulEquivOfPath c (fundamentalGroupMulEquivOfPath γ
            (map (f : C(S, S)) v a)) := by
  -- the path to the centre of the disc
  let r : Path (φ u) (φ 0) :=
    { toFun := fun t => φ ((1 - (t : ℝ)) • u)
      continuous_toFun := hφ.continuous.comp (by fun_prop)
      source' := by simp
      target' := by simp }
  have hr : ∀ t, r t ∈ φ '' closedBall 0 1 := fun t => ⟨(1 - (t : ℝ)) • u, by
    rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg (by linarith [t.2.2])]
    nlinarith [t.2.1, norm_nonneg u], rfl⟩
  let c' : Path v (φ 0) := c.trans r
  let δ : Path (f (φ 0)) (φ 0) := (c'.map f.continuous).symm.trans (γ.trans c')
  obtain ⟨L, hL, -, hLG, hL0, hLδ⟩ := Surface.exists_tracking o δ.continuous
    fun _ => BoundarylessManifold.isInteriorPoint
  rw [δ.source] at hLδ
  let f' : S ≃ₜ S := L 1 * f
  have hf' : f' ∈ Surface.diffeoGroup o (∅ : Set S) := mul_mem (hLG 1) hf
  have hf'0 : f' (φ 0) = φ 0 := (hLδ 1).trans δ.target
  let H : (f : C(S, S)).Homotopy (f' : C(S, S)) :=
    { toFun := fun q => L q.1 (f q.2)
      continuous_toFun := hL.comp (continuous_fst.prodMk (f.continuous.comp continuous_snd))
      map_zero_left := fun y => by rw [hL0]; rfl
      map_one_left := fun y => rfl }
  have hact : ∀ a : FundamentalGroup S v,
      mapOfEq (f' : C(S, S)) hf'0 (fundamentalGroupMulEquivOfPath c' a) =
        fundamentalGroupMulEquivOfPath c' (fundamentalGroupMulEquivOfPath γ
          (map (f : C(S, S)) v a)) := fun a => by
    rw [mapOfEq_eq_mulEquivOfPath_track H rfl hf'0 δ fun t => (hLδ t).symm,
      StableMappingClass.mapOfEq_mulEquivOfPath _ rfl rfl, mapOfEq_rfl_apply,
      ← fundamentalGroupMulEquivOfPath_trans, ← fundamentalGroupMulEquivOfPath_trans]
    refine DFunLike.congr_fun (fundamentalGroupMulEquivOfPath_congr
      (Path.Homotopic.Quotient.eq.1 ?_)) _
    simp only [δ, Path.cast_rfl_rfl, Path.Homotopic.Quotient.mk_trans,
      Path.Homotopic.Quotient.mk_symm, Path.Homotopic.Quotient.trans_symm_trans]
  obtain ⟨F, hF, U, -, hU, hFU, hFf⟩ :=
    StableMappingClass.exists_diffeoGroup_eqOn_disc_isotopicThrough_fixing o hφd.contMDiff
      hφ.injective (fun z => ((hφd z).mfderivToContinuousLinearEquiv (by simp)).bijective) hf' hf'0
  have hFd : EqOn F id (φ '' closedBall 0 1) := hFU.mono hU
  have hFu : F (φ u) = φ u := hFd ⟨u, by simpa using hu, rfl⟩
  have hF0 : F (φ 0) = φ 0 := hFd ⟨0, by simp, rfl⟩
  obtain ⟨K, hK0, hK1, hK⟩ := Homeomorph.isotopicThrough_iff.1 hFf
  refine ⟨F, hF, hFd, (Homeomorph.isotopicThrough_iff.2 ⟨K, hK0, hK1, fun t => ?_⟩).trans
    (Homeomorph.isotopicThrough_iff.2 ⟨⟨_, H.continuous⟩, H.apply_zero, H.apply_one, fun t =>
      ⟨L t * f, Subgroup.mem_top _, fun x => rfl⟩⟩).symm, hFu, fun a => ?_⟩
  · obtain ⟨k, -, hk⟩ := hK t
    exact ⟨k, Subgroup.mem_top _, hk⟩
  have hKr : ∀ t, K (t, φ 0) = φ 0 := fun t => by
    obtain ⟨k, hk, hkK⟩ := hK t
    rw [← hkK]
    exact hk _ rfl
  have hFf' : mapOfEq (F : C(S, S)) hF0 = mapOfEq (f' : C(S, S)) hf'0 :=
    mapOfEq_eq_of_homotopicRel ⟨{
      toContinuousMap := K
      map_zero_left := hK0
      map_one_left := hK1
      prop' := fun t x hx => by
        obtain rfl := mem_singleton_iff.1 hx
        exact (hKr t).trans hF0.symm }⟩ _ _
  refine (fundamentalGroupMulEquivOfPath r).injective ?_
  rw [← StableMappingClass.mapOfEq_mulEquivOfPath_self _ hFu hF0 r fun t => hFd (hr t),
    ← fundamentalGroupMulEquivOfPath_trans, ← fundamentalGroupMulEquivOfPath_trans, hFf']
  exact hact a

end DefectTQFT.AGS
