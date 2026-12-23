/-
A graph of dual shape is traced in the charts of its triangulation.
-/
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Rigidity.FaceCoordinates.FreeTrace
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Rigidity.FaceCoordinates.ModelChart
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Rigidity.FaceCoordinates.Traced

/-!
# A graph of dual shape is traced in the charts of its triangulation

The coupons are upright squares and the ribbons traces to the faces: to a common face up to the
crossing with the parameter of the ribbon, to a free face by the depth.

## Main results

* `FieldTheoryResults.Orbifold.Rigidity.exists_isTracedBy`: the traces.
-/

open Set Filter Function CategoryTheory MonoidalCategory
open scoped Manifold ContDiff Topology
open DGGPR DefectTQFT DefectTQFT.TetraSystem DefectTQFT.DualModel RibbonGraphB BordismB
open DefectTQFT.SpecialOrbifoldDatum FieldTheoryResults.Orbifold.Germs

noncomputable section

universe w v u

namespace FieldTheoryResults.Orbifold.Rigidity

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]
  [RightRigidCategory C] {k : Type w} [Field k] [Preadditive C] [Linear k C]
  [MonoidalPreadditive C] [MonoidalLinear k C] {θ : 𝟭 C ≅ 𝟭 C} {D : SpecialOrbifoldDatum k θ}
  {S S' : BordismB.ExtendedSurface} {W : BordismB S.surface S'.surface}
  {τ : OrderedTriangulation S.surface} {τ' : OrderedTriangulation S'.surface}
  {t : BordismTriangulation W τ τ'}
  {G : CobordismGraph (S := D.dualSurface S τ) (S' := D.dualSurface S' τ') W}
  {ribbonAt : Fin G.diagram.graph.ribbons ≃ t.toTriangulation.Simplex 2}
  {couponAt : Fin G.diagram.graph.coupons ≃ t.toTriangulation.Simplex 3}

/-- **A graph of dual shape is traced** by squares and framed curves in the charts of the system of
its triangulation. -/
theorem exists_isTracedBy (hG : IsDualShape t G ribbonAt couponAt) :
    ∃ κ z n v μ,
      IsTracedBy G ribbonAt couponAt (orbifoldSystem t).chart κ z n v μ ∧
      (∀ a m, 0 < DualModel.bary (z a (v a)) (a.2.succAbove m)) ∧
      ∀ a, (orbifoldSystem t).mate a = none → z a (v a) = faceDiffeo a.2 0 := by
  by_cases hne : G.nhd.Nonempty
  swap
  · have he : ∀ k : Fin (orbifoldSystem t).card, False := fun k =>
      hne ⟨_, plaque_mem_nhd G (couponAt.symm (orbifoldTet t k)) (q := (0, 0))
        ⟨left_mem_Icc.2 zero_le_one, left_mem_Icc.2 zero_le_one⟩⟩
    exact ⟨fun _ _ => 0, fun _ _ => 0, fun _ _ => 0, fun _ => 1, fun _ l => l,
      { contDiffOn := fun a => (he a).elim
        mem := fun a => (he a).elim
        upright := fun a => (he a).elim
        coupon := fun h' => absurd h' hne
        isLegTrace := fun a => (he a.1).elim
        crossing := fun a => (he a.1).elim
        free := fun a => (he a.1).elim
        parameter := fun a => (he a.1).elim
        parameter_eq := fun a => (he a.1).elim
        point := fun h' => absurd h' hne
        velocity := fun h' => absurd h' hne
        framing := fun h' => absurd h' hne }, fun a => (he a.1).elim, fun a => (he a.1).elim⟩
  set h := hne
  -- one ribbon
  have hone : ∀ a : Fin (orbifoldSystem t).card × Fin 4, ∃ (z n : ℝ → ℝ × ℝ × ℝ) (v : ℝ)
      (μ : ℝ → ℝ),
      IsLegTrace (originalSquare G couponAt h a.1 '' unitSquare) a.2 v z n ∧
      v ≤ 1 ∧ ((orbifoldSystem t).mate a = none → v = 1) ∧
      (ContinuousOn μ (Icc 0 v) ∧ StrictMonoOn μ (Icc 0 v) ∧ μ 0 = 0 ∧ μ v = v) ∧
      (∀ b, (orbifoldSystem t).mate a = some b → v < 1 ∧ (∀ l ∈ Icc 0 v, μ l = l) ∧
        ∀ l ∈ Icc (0 : ℝ) 1,
          (G.chart h (G.diagram.strand (legRibbon G ribbonAt a) (legParam G ribbonAt a l)) ∈
              t.toTriangulation.simplex (orbifoldTet t a.1).1 ↔ l ≤ v) ∧
          (G.chart h (G.diagram.strand (legRibbon G ribbonAt a) (legParam G ribbonAt a l)) ∈
              t.toTriangulation.simplex (orbifoldTet t b.1).1 ↔ v ≤ l)) ∧
      ((∀ m, 0 < DualModel.bary (z v) (a.2.succAbove m)) ∧
        ((orbifoldSystem t).mate a = none → z v = faceDiffeo a.2 0)) ∧
      (∀ l ∈ Icc 0 v, μ l < 1 →
        G.chart h (G.diagram.strand (legRibbon G ribbonAt a) (legParam G ribbonAt a (μ l))) ∈
            t.toTriangulation.simplex (orbifoldTet t a.1).1 ∧
          z l = originalTrace G ribbonAt h a (μ l)) ∧
      ∀ l ∈ Ico 0 v, μ l < 1 ∧ n l = originalFraming G ribbonAt h a (μ l) ∧
        ∃ c > (0 : ℝ), derivWithin z (Icc 0 v) l =
          c • modelVector (Dual.cellVelocity t.toTriangulation (orbifoldTet t a.1)
            ⟨G.chart h (G.diagram.strand (legRibbon G ribbonAt a) (legParam G ribbonAt a (μ l))),
              mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) (G.chart h)
                (G.diagram.strand (legRibbon G ribbonAt a) (legParam G ribbonAt a (μ l)))
                (deriv (fun v => G.diagram.strand (legRibbon G ribbonAt a)
                  (legParam G ribbonAt a v)) (μ l))⟩) := by
    intro a
    cases ha : (orbifoldSystem t).mate a with
    | none =>
      obtain ⟨z, n, μ, htr, hz1, hc, hm, h0, h1, hall⟩ := exists_freeTrace hG h ha
      refine ⟨z, n, 1, μ, htr, le_rfl, fun _ => rfl, ⟨hc, hm, h0, h1⟩, fun b hb => (by cases hb),
        ⟨fun m => hz1 ▸ bary_faceDiffeo_succAbove_pos _ (Metric.mem_ball_self (by norm_num)) m,
          fun _ => hz1⟩,
        fun l hl hlt => ?_, fun l hl => ⟨(hall l hl).1.2, (hall l hl).2.2.1, (hall l hl).2.2.2⟩⟩
      have hl1 : l < 1 := hl.2.lt_of_ne fun e => hlt.ne (e ▸ h1)
      obtain ⟨hμ, hz, -⟩ := hall l ⟨hl.1, hl1⟩
      have := (freeLeg_mem hG h ha (couponAt.apply_symm_apply (orbifoldTet t a.1)) (μ l) hμ).2.1
      simp only [legPos] at this
      rw [legParam_eq_before (G := G)]
      exact ⟨this, by rw [hz, originalTrace, legParam_eq_before (G := G)]⟩
    | some b =>
      obtain ⟨v, hv, hmem, htr⟩ := exists_isLegTrace h hG ha
      refine ⟨_, _, v, id, htr, hv.2.le, fun e => (by cases e),
        ⟨continuousOn_id, strictMono_id.strictMonoOn _, rfl, rfl⟩, fun b' hb' => ?_,
        ⟨fun m => ?_, fun e => (by cases e)⟩,
        fun l hl _ => ⟨(hmem l ⟨hl.1, hl.2.trans hv.2.le⟩).2.1.2 hl.2, rfl⟩, fun l hl =>
          ⟨hl.2.trans hv.2, rfl, 1, one_pos, ?_⟩⟩
      · obtain rfl : b = b' := Option.some.inj hb'
        exact ⟨hv.2, fun _ _ => rfl, fun l hl => (hmem l hl).2⟩
      · obtain ⟨-, -, -, hcl⟩ := originalTrace_clauses h hG a ⟨hv.1, hv.2.le⟩ fun l' hl' =>
          ⟨(hmem l' ⟨hl'.1, hl'.2.trans hv.2.le⟩).1,
            (hmem l' ⟨hl'.1, hl'.2.trans hv.2.le⟩).2.1.2 hl'.2⟩
        exact (hcl v ⟨hv.1.le, le_rfl⟩).2.2.1 _ (Fin.succAbove_ne _ _)
      · rw [one_smul]
        exact (hasDerivWithinAt_originalTrace h a hv.2.le (fun l' hl' =>
          ⟨(hmem l' ⟨hl'.1, hl'.2.trans hv.2.le⟩).1,
            (hmem l' ⟨hl'.1, hl'.2.trans hv.2.le⟩).2.1.2 hl'.2⟩)
          (Ico_subset_Icc_self hl)).derivWithin (uniqueDiffOn_Icc hv.1 l (Ico_subset_Icc_self hl))
  choose z n v μ htr hv1 hfree hpar hmate hend hpoint hvel using hone
  have hud : UniqueDiffOn ℝ unitSquare :=
    (uniqueDiffOn_Icc zero_lt_one).prod (uniqueDiffOn_Icc zero_lt_one)
  refine ⟨fun a => originalSquare G couponAt h a, z, n, v, μ,
    { contDiffOn := fun a q hq => (originalSquare_spec h hG a hq).2.2.1.contDiffWithinAt
      mem := fun a q hq => (originalSquare_spec h hG a hq).1
      upright := fun a q hq w hw => ?_
      coupon := fun _ a q hq => ?_
      isLegTrace := htr
      crossing := fun a => ⟨hv1 a, fun b hb => ?_⟩
      free := hfree
      parameter := hpar
      parameter_eq := fun a b hb => (hmate a b hb).2.1
      point := fun _ a l hl hlt => ?_
      velocity := fun _ a l hl => ?_
      framing := fun _ a l hl => ?_ }, fun a => (hend a).1, fun a => (hend a).2⟩
  · obtain ⟨-, -, hC, hup⟩ := originalSquare_spec h hG a hq
    rw [(hC.differentiableAt one_ne_zero).fderivWithin (hud q hq)]
    exact hup w hw
  · have hq' : (q.1, if (orbifoldSystem t).positive a then q.2 else 1 - q.2) ∈ unitSquare := by
      split
      · exact hq
      · exact ⟨hq.1, by linarith [hq.2.2], by linarith [hq.2.1]⟩
    rw [(originalSquare_spec h hG a hq').2.1]
    cases (orbifoldSystem t).positive a <;> simp
  · obtain ⟨hlt, -, hmema⟩ := hmate a b hb
    obtain ⟨hltb, -, hmemb⟩ := hmate b a ((orbifoldSystem t).mate_symm a b hb)
    refine ⟨?_, hlt⟩
    have key : ∀ l ∈ Icc (0 : ℝ) 1, v a ≤ 1 - l ↔ l ≤ v b := fun l hl => by
      obtain ⟨hr, hp⟩ := legParam_mate hG.hasDualLegs hb l
      rw [← ((hmema (1 - l) ⟨by linarith [hl.2], by linarith [hl.1]⟩).2),
        ← (hmemb l hl).1, hr, hp]
    have h1 := (key (1 - v a) ⟨by linarith [hv1 a], by linarith [(htr a).pos]⟩).1 (by simp)
    have h2 := (key (v b) ⟨(htr b).pos.le, hv1 b⟩).2 le_rfl
    linarith
  · obtain ⟨hx, hz⟩ := hpoint a l hl hlt
    rw [hz]
    exact chart_modelPoint a.1 hx
  · obtain ⟨hlt, -, c, hc, hd⟩ := hvel a l hl
    obtain ⟨hx, hz⟩ := hpoint a l (Ico_subset_Icc_self hl) hlt
    refine ⟨c, hc, ?_⟩
    have hp := (htr a).mem l hl
    rw [hz] at hp
    refine (congrArg (mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) ((orbifoldSystem t).chart a.1)
      (z a l)) hd).trans ((map_smul _ c _).trans (congrArg (c • ·) ?_))
    rw [hz]
    exact mfderiv_orbifoldChart_modelVector a.1 hx hp _
  · obtain ⟨hlt, hn, -⟩ := hvel a l hl
    obtain ⟨hx, hz⟩ := hpoint a l (Ico_subset_Icc_self hl) hlt
    rw [hn, hz]
    have hp := (htr a).mem l hl
    rw [hz] at hp
    exact mfderiv_orbifoldChart_modelVector a.1 hx hp _

end FieldTheoryResults.Orbifold.Rigidity

end
