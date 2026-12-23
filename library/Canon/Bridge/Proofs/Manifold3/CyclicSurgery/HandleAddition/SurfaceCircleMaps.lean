/-
Circle maps of a closed surface and separating curves.
-/
import Canon.Other.Proofs.Lemmas.Manifold.Surface.CurveSideHomology
import Canon.Other.Proofs.Lemmas.TQFT.StandardSurface.Classification
import Canon.Other.Proofs.Lemmas.Topology.CircleMaps
import Canon.Other.Proofs.Lemmas.Topology.CircleValuedDegree

/-!
# Circle maps of closed surfaces

The first homology of a closed connected oriented surface is free, so maps to the circle see each
loop with a class that is not zero; and none sees a curve that separates the surface.

## Main results

* `CyclicSurgery.exists_circleMap_map_ne_one`;
* `CyclicSurgery.nullhomotopic_comp_of_areSides`.
-/

open Set Function Topology Canon
open scoped Manifold ContDiff Real unitInterval

noncomputable section

namespace CyclicSurgery

variable {S : ClosedOrientedManifold 2}

/-- A loop of a closed connected oriented surface with nonzero class is seen by a map to the
circle. -/
theorem exists_circleMap_map_ne_one [ConnectedSpace S.carrier] {x : S.carrier}
    {g : FundamentalGroup S.carrier x} (hg : abelianizedClass g ≠ 0) :
    ∃ ρ : C(S.carrier, Circle), FundamentalGroup.map ρ x g ≠ 1 := by
  obtain ⟨n, e, -⟩ := StandardSurface.exists_diffeomorph_standardSurface S
  obtain ⟨i⟩ := ((StandardSurface.isSurfaceOfType n).of_homeomorph
    e.toHomeomorph.symm).firstHomology x
  obtain ⟨k, hk⟩ : ∃ k, i (abelianizedClass g) k ≠ 0 := by
    by_contra! h
    exact hg (i.injective (by rw [map_zero]; exact funext h))
  have : LocallyPathConnectedSpace S.carrier :=
    ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin 2)) _
  have : PathConnectedSpace S.carrier := pathConnectedSpace_iff_connectedSpace.2 inferInstance
  have hloc : ∀ y : S.carrier, ∃ U : Set S.carrier, IsOpen U ∧ y ∈ U ∧ SimplyConnectedSpace U :=
    fun y => by
      obtain ⟨U, -, hU, hy, hs⟩ :=
        exists_isOpen_isSimplyConnected_subset (𝓡 2) y univ Filter.univ_mem
      exact ⟨U, hU, hy, hs.simplyConnectedSpace⟩
  obtain ⟨f, a, ha, hf⟩ := CircleMaps.exists_circleMap hloc x
    ((Pi.evalAddMonoidHom (fun _ => ℤ) k).comp i.toAddMonoidHom)
  refine ⟨f, fun h => hk ?_⟩
  have h0 : circleTurns f x a ha (abelianizedClass g) = 0 := by
    have h' : Circle.isAddQuotientCoveringMap_exp.fundamentalGroupToMulOpposite ⟨a, ha⟩
        (FundamentalGroup.map f x g) = 1 := by rw [h, map_one]
    simp [circleTurns, abelianizedClass]
    exact h'
  have h1 := (hf _).symm.trans h0
  simpa [Real.pi_ne_zero] using h1

/-- A curve that separates a closed connected oriented surface is seen by no map to the circle. -/
theorem nullhomotopic_comp_of_areSides [ConnectedSpace S.carrier]
    {γ : SimpleClosedCurve (𝓡 2) S.carrier} {e : ℝ × ℝ → S.carrier} {U V : Set S.carrier}
    (h : γ.AreSides e U V) (ρ : C(S.carrier, Circle)) (c : C(Circle, S.carrier))
    (hc : ∀ t : ℝ, c (Circle.exp (2 * π * t)) = γ t) : (ρ.comp c).Nullhomotopic := by
  obtain ⟨b, hb, hbe⟩ := h.isAnnularBand.exists_isOpenEmbedding_circle
  let c₁ : C(Circle, S.carrier) :=
    ⟨fun u => b (u, 1), hb.continuous.comp (continuous_id.prodMk continuous_const)⟩
  have hfree : c.Homotopic c₁ := by
    refine ⟨⟨⟨fun q => b (q.2, (q.1 : ℝ)), hb.continuous.comp (by fun_prop)⟩, fun u => ?_,
      fun u => rfl⟩⟩
    obtain ⟨t, rfl⟩ := surjective_exp_two_pi u
    show b (Circle.exp (2 * π * t), 0) = c (Circle.exp (2 * π * t))
    rw [hbe, h.core, hc]
  -- the pushed loop lies in both sides, so its class is zero
  have hU : ∀ t : ℝ, e (t, 1) ∈ U := fun t =>
    h.pos_subset ⟨(t, 1), ⟨trivial, show (0 : ℝ) < 1 from one_pos⟩, rfl⟩
  have hV : ∀ t : ℝ, e (t, -1) ∈ V := fun t =>
    h.neg_subset ⟨(t, -1), ⟨trivial, by simp⟩, rfl⟩
  have hper : ∀ s : ℝ, e (1, s) = e (0, s) := fun s => by
    simpa using h.isAnnularBand.periodic 0 s
  have hce : Continuous e := h.isAnnularBand.contMDiff.continuous
  let p : U := ⟨e (0, 1), hU 0⟩
  let q : V := ⟨e (0, -1), hV 0⟩
  let lU : Path p p :=
    ⟨⟨fun t => ⟨e ((t : ℝ), 1), hU _⟩, by fun_prop⟩, Subtype.ext (by simp [p]),
      Subtype.ext (by simp [p, hper])⟩
  let lV : Path q q :=
    ⟨⟨fun t => ⟨e ((t : ℝ), -1), hV _⟩, by fun_prop⟩, Subtype.ext (by simp [q]),
      Subtype.ext (by simp [q, hper])⟩
  let δ : Path (q : S.carrier) p := (Path.segment ((0 : ℝ), (-1 : ℝ)) (0, 1)).map hce
  let lM : Path (p : S.carrier) p := lU.map continuous_subtype_val
  have hconj : FundamentalGroup.fundamentalGroupMulEquivOfPath δ
      (FundamentalGroup.fromPath (.mk (lV.map continuous_subtype_val))) =
        FundamentalGroup.fromPath (.mk lM) := by
    let v₀ := Path.segment ((0 : ℝ), (-1 : ℝ)) (0, 1)
    let v₁ := Path.segment ((1 : ℝ), (-1 : ℝ)) (1, 1)
    let low := Path.segment ((0 : ℝ), (-1 : ℝ)) (1, -1)
    let high := Path.segment ((0 : ℝ), (1 : ℝ)) (1, 1)
    have hhom := ((SimplyConnectedSpace.paths_homotopic (v₀.symm.trans (low.trans v₁)) high).map
      ⟨e, hce⟩).pathCast (show (p : S.carrier) = e (0, 1) from rfl)
        (show (p : S.carrier) = e (1, 1) by rw [hper])
    refine congrArg FundamentalGroup.fromPath ?_
    show Path.Homotopic.Quotient.trans (Path.Homotopic.Quotient.symm (.mk δ))
      (Path.Homotopic.Quotient.trans (.mk (lV.map continuous_subtype_val)) (.mk δ)) = _
    rw [← Path.Homotopic.Quotient.mk_symm, ← Path.Homotopic.Quotient.mk_trans,
      ← Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.eq]
    convert hhom using 1
    · ext t
      simp only [δ, lV, v₀, v₁, low, Path.trans_apply, Path.symm_apply, Path.cast_coe,
        Path.map_coe, comp_apply, ContinuousMap.coe_mk]
      split_ifs <;> simp [Path.segment_apply, AffineMap.lineMap_apply_module, hper]
      ring_nf
    · ext t
      simp [lM, lU, high, Path.segment_apply, AffineMap.lineMap_apply_module]
  have h0 : abelianizedClass (FundamentalGroup.fromPath (.mk lM)) = 0 := by
    refine (AddSubgroup.disjoint_def.1 (h.isCompl_range S.orientation δ).disjoint)
      ⟨abelianizedClass (FundamentalGroup.fromPath (.mk lU)), rfl⟩
      ⟨abelianizedClass (FundamentalGroup.fromPath (.mk lV)), ?_⟩
    show AbelianizedFundamentalGroup.conj δ (abelianizedClass
      (FundamentalGroup.fromPath (.mk (lV.map continuous_subtype_val)))) = _
    rw [AbelianizedFundamentalGroup.conj_homologyClass, hconj]
  have : PathConnectedSpace Circle :=
    Circle.exp_surjective.pathConnectedSpace Circle.exp.continuous
  let i := (FundamentalGroup.fundamentalGroupMulEquivOfPath
    (PathConnectedSpace.somePath (ρ (p : S.carrier)) 1)).trans Circle.degreeEquiv
  have hmap : FundamentalGroup.map ρ (p : S.carrier) (FundamentalGroup.fromPath (.mk lM)) = 1 := by
    refine i.injective (((Abelianization.lift_apply_of
      (i.toMonoidHom.comp (FundamentalGroup.map ρ (p : S.carrier))) _).symm.trans ?_).trans
        (map_one i).symm)
    rw [show Abelianization.of (FundamentalGroup.fromPath (.mk lM)) = 1 from
      congrArg Additive.toMul h0, map_one]
  have h2 := homotopic_circleCurve (Path.Homotopic.Quotient.eq.1
    (show Path.Homotopic.Quotient.mk (lM.map ρ.continuous) =
      Path.Homotopic.Quotient.mk (Path.refl (ρ p)) from hmap))
  refine ⟨ρ p, ((ContinuousMap.Homotopic.refl ρ).comp hfree).trans ?_⟩
  convert h2 using 1 <;> refine ContinuousMap.ext fun z => ?_ <;>
    obtain ⟨t, rfl⟩ := surjective_exp_two_pi z <;>
    simp [c₁, lM, lU, Path.circleCurve_exp, hbe]

end CyclicSurgery

end
