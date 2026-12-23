/-
The directions of the ribbons at the sewn faces.
-/
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Rigidity.Assembly.PartlyPieced
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Rigidity.FaceCoordinates.CommonFace
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Rigidity.FaceCoordinates.Lift

/-!
# Ribbons at smooth sewn faces

Where two sewn tetrahedra are smooth at their common face and the trace to it is at last the
axis, framed by the first sheet direction up to the axis, the ribbon has at the crossing the
directions of the axis with that framing.

Route: read the sewing in the chart of the graph; it carries the axis to the ribbon on one side,
so its differential carries the axis to the velocity and the first direction to the framing up to
a multiple of the velocity, by continuity from that side.

## Main results

* `FieldTheoryResults.Orbifold.Rigidity.IsTracedBy.crossingRays`
-/

open Set Filter Function Metric CategoryTheory MonoidalCategory
open scoped Manifold ContDiff Topology
open DGGPR DefectTQFT DefectTQFT.TetraSystem DefectTQFT.DualModel RibbonGraphB BordismB
open DefectTQFT.SpecialOrbifoldDatum
open FieldTheoryResults.Orbifold.Rigidity.FaceCoordinates

noncomputable section

universe w v u

namespace FieldTheoryResults.Orbifold.Rigidity

/-- Fields that are dependent on one side of a point are so at it, if the second is not zero. -/
theorem exists_eq_smul_of_eventually_left {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {A B : ℝ → E} {a : ℝ} (hA : ContinuousAt A a) (hB : ContinuousAt B a) (hB0 : B a ≠ 0)
    (h : ∀ᶠ t in 𝓝[<] a, ∃ q : ℝ, A t = q • B t) : ∃ q : ℝ, A a = q • B a := by
  obtain ⟨g, -, hg⟩ := exists_dual_vector ℝ (B a) (norm_ne_zero_iff.2 hB0)
  have hc : ContinuousAt (fun t => g (B t) • A t - g (A t) • B t) a :=
    ((g.continuous.continuousAt.comp hB).smul hA).sub ((g.continuous.continuousAt.comp hA).smul hB)
  have hz : g (B a) • A a - g (A a) • B a = 0 :=
    tendsto_nhds_unique (hc.mono_left nhdsWithin_le_nhds) (tendsto_const_nhds.congr'
      (h.mono fun t ⟨q, hq⟩ => by simp [hq, smul_smul, mul_comm]))
  have hne : g (B a) ≠ 0 := by simp [hg, hB0]
  refine ⟨(g (B a))⁻¹ * g (A a), ?_⟩
  rw [mul_smul, ← sub_eq_zero.1 hz, inv_smul_smul₀ hne]

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]
  [RightRigidCategory C] {k : Type w} [Field k] [Preadditive C] [Linear k C]
  [MonoidalPreadditive C] [MonoidalLinear k C] {θ : 𝟭 C ≅ 𝟭 C} {D : SpecialOrbifoldDatum k θ}
  {S S' : BordismB.ExtendedSurface} {W : BordismB S.surface S'.surface}
  {τ : OrderedTriangulation S.surface} {τ' : OrderedTriangulation S'.surface}
  {t : BordismTriangulation W τ τ'}
  {G : CobordismGraph (S := D.dualSurface S τ) (S' := D.dualSurface S' τ') W}
  {ribbonAt : Fin G.diagram.graph.ribbons ≃ t.toTriangulation.Simplex 2}
  {couponAt : Fin G.diagram.graph.coupons ≃ t.toTriangulation.Simplex 3}
  {κ : Fin (orbifoldSystem t).card → ℝ × ℝ → ℝ × ℝ × ℝ}
  {z n : Fin (orbifoldSystem t).card × Fin 4 → ℝ → ℝ × ℝ × ℝ}
  {v : Fin (orbifoldSystem t).card × Fin 4 → ℝ}
  {μ : Fin (orbifoldSystem t).card × Fin 4 → ℝ → ℝ}
  {e : W.carrier ≃ₜ W.carrier}
  {hB : e '' (𝓡∂ (2 + 1)).boundary W.carrier = (𝓡∂ (2 + 1)).boundary W.carrier}

/-- **The directions at a crossing.**  Where the sewing is smooth and the trace ends as the axis,
the ribbon runs at the crossing as the two tetrahedra are sewn. -/
theorem IsTracedBy.crossingRays (hG : IsDualShape t G ribbonAt couponAt)
    (hT : IsTracedBy G ribbonAt couponAt ((orbifoldSystem t).map e hB).chart κ z n v μ)
    (hn : G.nhd.Nonempty) {a b : Fin (orbifoldSystem t).card × Fin 4}
    (hab : (orbifoldSystem t).mate a = some b) (hout : (orbifoldSystem t).outgoing a = true)
    (hfin : ∀ᶠ u in 𝓝[<] v a, z a u = faceDiffeo a.2 (0, 0, v a - u) ∧
      ∃ q : ℝ, n a u = faceVector a.2 (1, 0, q))
    (hend : z a (v a) = faceDiffeo a.2 0)
    (hsew : IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) ∞
      (((orbifoldSystem t).map e hB).sew a b) 0) :
    pointRays (G.chart hn) (G.diagram.strand (legRibbon G ribbonAt a)
          (legParam G ribbonAt a (v a)))
        (outward (G.diagram.graph.dir (legRibbon G ribbonAt a)) •
          deriv (G.diagram.strand (legRibbon G ribbonAt a)) (legParam G ribbonAt a (v a)))
        (G.diagram.framing (legRibbon G ribbonAt a) (legParam G ribbonAt a (v a))) () =
      pointRays (((orbifoldSystem t).map e hB).sew a b) 0 (0, 0, 1) (1, 0, 0) () := by
  set T := (orbifoldSystem t).map e hB with hTdef
  set Γ := G.chart hn with hΓdef
  set S := crossStrand G ribbonAt a (v a) with hSdef
  set Fr := crossFraming G ribbonAt a (v a) with hFrdef
  set E := ((0 : ℝ), (0 : ℝ), (1 : ℝ))
  obtain ⟨hva1, -, hva⟩ : v a ≤ 1 ∧ v a + v b = 1 ∧ v a < 1 :=
    ⟨(hT.crossing a).1, (hT.crossing a).2 b hab⟩
  have hva0 := (hT.isLegTrace a).pos
  have hSmem : ∀ s ∈ Icc (-v a) 0, S s ∈ G.nhd := fun s hs =>
    have hl : v a + s ∈ Icc (0 : ℝ) 1 := ⟨by linarith [hs.1], by linarith [hs.2]⟩
    G.support_subset_nhd ⟨Or.inl (mem_iUnion.2 ⟨_, mem_image_of_mem _ (legParam_mem a hl)⟩),
      strand_legParam_mem hG.hasDualLegs a hl fun h => by simp [h] at hab⟩
  have hΓ : ∀ s ∈ Icc (-v a) 0,
      IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) ∞ Γ (S s) := fun s hs =>
    (isLocalDiffeomorphAt_chart G.isOpen_nhd (G.contMDiffOn_chart hn) (G.preservesAt_chart hn)
      (hSmem s hs)).1
  -- the side of the face
  have hpoint : ∀ u ∈ Icc 0 (v a), T.chart a.1 (z a u) = Γ (S (u - v a)) := fun u hu => by
    have hμ := hT.parameter_eq a b hab u hu
    have h := hT.point hn a u hu (by rw [hμ]; exact hu.2.trans_lt hva)
    rw [hμ] at h
    simp only [hSdef, crossStrand, add_sub_cancel]
    exact h
  have hside : ∀ w : ℝ × ℝ × ℝ, w.2.2 ≤ 0 →
      T.sew a b w = T.chart a.1 (faceDiffeo a.2 (reflectEquiv w)) := fun w hw => by
    rw [reflectEquiv_apply]
    exact T.sew_of_le a b hw
  have h0 : T.sew a b 0 = Γ (S 0) := by
    rw [hside 0 le_rfl, map_zero, ← hend]
    simpa using hpoint (v a) ⟨hva0.le, le_rfl⟩
  -- the sewing read in the chart of the graph
  have hsews : ∀ᶠ y in 𝓝 (0 : ℝ × ℝ × ℝ),
      ContMDiffAt 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) ∞ (T.sew a b) y := by
    obtain ⟨Φ, h, hΦ⟩ := hsew
    filter_upwards [Φ.open_source.mem_nhds h] with y hy
    exact (Φ.contMDiffOn.contMDiffAt (Φ.open_source.mem_nhds hy)).congr_of_eventuallyEq
      (eventually_of_mem (Φ.open_source.mem_nhds hy) hΦ)
  obtain ⟨hM0, hMs, hMb, hMd⟩ := contDiffAt_invFunOn_comp G.isOpen_nhd (G.injOn_chart hn)
    (hSmem 0 ⟨by linarith, le_rfl⟩) (hΓ 0 ⟨by linarith, le_rfl⟩) hsews h0
  set M := fun y => invFunOn Γ G.nhd (T.sew a b y) with hMdef
  have hcurve : ∀ s ∈ Icc (-v a) 0, z a (v a + s) = faceDiffeo a.2 (0, 0, -s) →
      M (0, 0, s) = S s := fun s hs he => by
    have h : T.sew a b (0, 0, s) = Γ (S s) := by
      rw [hside _ hs.2, reflectEquiv_apply, ← he, hpoint _ ⟨by linarith [hs.1], by linarith [hs.2]⟩]
      simp
    simp only [hMdef, h]
    exact (G.injOn_chart hn).leftInvOn_invFunOn (hSmem s hs)
  have hlt : Tendsto (fun s => v a + s) (𝓝[<] (0 : ℝ)) (𝓝[<] v a) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, eventually_nhdsWithin_of_forall fun s hs => ?_⟩
    · have : Tendsto (fun s => v a + s) (𝓝 (0 : ℝ)) (𝓝 (v a)) :=
        Continuous.tendsto' (by fun_prop) _ _ (add_zero _)
      exact this.mono_left nhdsWithin_le_nhds
    · simpa using hs
  have hnear : ∀ᶠ s in 𝓝[<] (0 : ℝ), s ∈ Ico (-v a) 0 ∧ z a (v a + s) = faceDiffeo a.2 (0, 0, -s) ∧
      ∃ q : ℝ, n a (v a + s) = faceVector a.2 (1, 0, q) := by
    filter_upwards [Ico_mem_nhdsLT (show -v a < 0 by linarith), hlt.eventually hfin]
      with s hs ⟨hz, hq⟩
    exact ⟨hs, by simpa using hz, hq⟩
  -- velocity
  have hline : ∀ s, HasDerivAt (fun s : ℝ => ((0 : ℝ), (0 : ℝ), s)) E s := fun s =>
    (hasDerivAt_const s (0 : ℝ)).prodMk ((hasDerivAt_const s (0 : ℝ)).prodMk (hasDerivAt_id s))
  have hSd : Differentiable ℝ S :=
    ((contDiff_crossStrand a (v a)).1).differentiable (by simp)
  have hvel : fderiv ℝ M 0 E = deriv S 0 := by
    have h1 : HasDerivAt (fun s : ℝ => M (0, 0, s)) (fderiv ℝ M 0 E) 0 :=
      (hMs.self_of_nhds.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt_of_eq 0
        (hline 0) rfl
    have h2 : (fun s : ℝ => M (0, 0, s)) =ᶠ[𝓝[Iio (0 : ℝ)] 0] S :=
      hnear.mono fun s hs => hcurve s ⟨hs.1.1, hs.1.2.le⟩ hs.2.1
    exact (uniqueDiffWithinAt_Iio 0).eq_deriv _ h1.hasDerivWithinAt
      ((hSd 0).hasDerivAt.hasDerivWithinAt.congr_of_eventuallyEq h2
        (show M (0, 0, 0) = S 0 from hM0))
  have hout' : outward (G.diagram.graph.dir (legRibbon G ribbonAt a)) •
      deriv (G.diagram.strand (legRibbon G ribbonAt a)) (legParam G ribbonAt a (v a)) =
        deriv S 0 := by
    rw [← deriv_strand_legParam (G := G) a
        ((G.diagram.strand_contDiff _).differentiable (by simp)), hout,
      show S = fun s => G.diagram.strand (legRibbon G ribbonAt a)
        (legParam G ribbonAt a (v a + s)) from rfl,
      deriv_comp_const_add (f := fun l => G.diagram.strand (legRibbon G ribbonAt a)
        (legParam G ribbonAt a l)) (v a) 0, add_zero]
    simp [outward]
  -- framing
  have hframe : ∀ᶠ s in 𝓝[<] (0 : ℝ), ∃ q : ℝ,
      fderiv ℝ M (0, 0, s) (1, 0, 0) - Fr s = q • fderiv ℝ M (0, 0, s) E := by
    have hcont : Tendsto (fun s : ℝ => ((0 : ℝ), (0 : ℝ), s)) (𝓝[<] (0 : ℝ)) (𝓝 0) :=
      ((by fun_prop : Continuous fun s : ℝ => ((0 : ℝ), (0 : ℝ), s)).tendsto' 0 0 rfl).mono_left
        nhdsWithin_le_nhds
    filter_upwards [hnear, hcont.eventually (hMs.and (hMb.eventually_nhds.and hsews)),
      hcont.eventually_mem (ball_mem_nhds (0 : ℝ × ℝ × ℝ) (show (0 : ℝ) < 1 / 12 by norm_num))]
      with s ⟨hs, hz, q, hq⟩ ⟨hMds, hMbs, hsd⟩ hball
    refine ⟨q, ?_⟩
    set w := ((0 : ℝ), (0 : ℝ), s)
    set p := z a (v a + s) with hpdef
    have hp : p = faceDiffeo a.2 (reflectEquiv w) := by simpa [reflectEquiv_apply, w] using hz
    set A : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ := fun x => reflectEquiv ((faceDiffeo a.2).symm x)
    have hAp : A p = w := by simp [A, hp, reflectEquiv_apply]
    have hev : T.chart a.1 =ᶠ[𝓝 p] fun x => T.sew a b (A x) := by
      filter_upwards [((faceDiffeo a.2).symm.continuous.snd.snd).continuousAt.eventually_mem
        (isOpen_Ioi.mem_nhds (show (0 : ℝ) < ((faceDiffeo a.2).symm p).2.2 by
          simp [hp, reflectEquiv_apply, w, hs.2]))]
        with x (hx : (0 : ℝ) < ((faceDiffeo a.2).symm x).2.2)
      rw [hside _ (show (A x).2.2 ≤ 0 by simp [A, reflectEquiv_apply, hx.le])]
      simp [A, reflectEquiv_apply]
    have hAd : HasFDerivAt A
        ((reflectEquiv : (ℝ × ℝ × ℝ) →L[ℝ] ℝ × ℝ × ℝ).comp (faceInverse a.2)) p :=
      reflectEquiv.hasFDerivAt.comp p (hasFDerivAt_faceDiffeo_symm _ p)
    have hMw : M w = S s := hcurve s ⟨hs.1, hs.2.le⟩ hz
    have hΓd : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) Γ (M w) := by
      rw [hMw]
      exact (hΓ s ⟨hs.1, hs.2.le⟩).mdifferentiableAt (by simp)
    have hchain : ∀ y, (mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) (T.sew a b) w y :
        EuclideanSpace ℝ (Fin (2 + 1))) =
          mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) Γ (S s) (fderiv ℝ M w y) := fun y => by
      have h1 := hΓd.hasMFDerivAt.comp w
        (hMds.differentiableAt (by simp)).hasFDerivAt.hasMFDerivAt
      have h2 : T.sew a b =ᶠ[𝓝 w] Γ ∘ M := hMbs.mono fun y hy => hy.2.symm
      rw [(h1.congr_of_eventuallyEq h2).mfderiv, ← hMw]
      rfl
    have hchart : ∀ y, (mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) (T.chart a.1) p y :
        EuclideanSpace ℝ (Fin (2 + 1))) =
          mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) (T.sew a b) w
            (reflectEquiv (faceInverse a.2 y)) := fun y => by
      have hd : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) (T.sew a b) (A p) := by
        rw [hAp]
        exact hsd.mdifferentiableAt (by simp)
      have h1 := hd.hasMFDerivAt.comp p hAd.hasMFDerivAt
      rw [(h1.congr_of_eventuallyEq hev).mfderiv, ← hAp]
      rfl
    have hμ := hT.parameter_eq a b hab (v a + s) ⟨by linarith [hs.1], by linarith [hs.2]⟩
    have h := hT.framing hn a (v a + s) ⟨by linarith [hs.1], by linarith [hs.2]⟩
    rw [hμ] at h
    erw [hchart, hq, faceInverse_faceVector, hchain] at h
    have h' : fderiv ℝ M w (reflectEquiv ((1 : ℝ), (0 : ℝ), q)) = Fr s :=
      ((hΓ s ⟨hs.1, hs.2.le⟩).mfderivToContinuousLinearEquiv (by simp)).injective h
    rw [show reflectEquiv ((1 : ℝ), (0 : ℝ), q) = ((1 : ℝ), (0 : ℝ), (0 : ℝ)) - q • E by
      simp [reflectEquiv_apply, E], map_sub, map_smul] at h'
    rw [← h', sub_sub_cancel]
  have hind := LinearIndependent.pair_iff.1 (G.diagram.framing_independent (legRibbon G ribbonAt a)
    (legParam G ribbonAt a (v a)) (legParam_mem a ⟨hva0.le, hva1⟩))
  have hne : deriv S 0 ≠ 0 := fun h => by
    have h' := hind (outward (G.diagram.graph.dir (legRibbon G ribbonAt a))) 0
      (by rw [zero_smul, add_zero, hout', h])
    cases hd : G.diagram.graph.dir (legRibbon G ribbonAt a) <;> simp [outward, hd] at h'
  have hcM : ContinuousAt (fun s : ℝ => fderiv ℝ M (0, 0, s)) 0 :=
    ContinuousAt.comp_of_eq ((hMs.self_of_nhds.of_le
      (by simp : (1 : WithTop ℕ∞) ≤ ∞)).continuousAt_fderiv one_ne_zero) (by fun_prop) rfl
  obtain ⟨c, hc⟩ := exists_eq_smul_of_eventually_left
    (A := fun s => fderiv ℝ M (0, 0, s) (1, 0, 0) - Fr s) (B := fun s => fderiv ℝ M (0, 0, s) E)
    ((hcM.clm_apply continuousAt_const).sub
      (contDiff_crossStrand a (v a)).2.continuous.continuousAt)
    (hcM.clm_apply continuousAt_const) (hvel.symm ▸ hne : fderiv ℝ M 0 E ≠ 0) hframe
  have hFr : G.diagram.framing (legRibbon G ribbonAt a) (legParam G ribbonAt a (v a)) =
      fderiv ℝ M 0 (1, 0, 0) - c • fderiv ℝ M 0 E := by
    rw [show (0 : ℝ × ℝ × ℝ) = ((0 : ℝ), (0 : ℝ), (0 : ℝ)) from rfl, ← hc, sub_sub_cancel]
    simp [Fr, crossFraming]
  have hS0 : S 0 = G.diagram.strand (legRibbon G ribbonAt a) (legParam G ribbonAt a (v a)) := by
    simp [S, crossStrand]
  rw [hS0] at hMd h0
  refine pointRays_eq () one_pos one_pos (c := -c) h0.symm ?_ ?_
  · rw [hout', ← hvel, ← hMd E]
    exact (one_smul ℝ _).symm
  · erw [hFr, map_sub, map_smul, ← hMd, ← hMd]
    exact (by intro x y; module :
      ∀ x y : EuclideanSpace ℝ (Fin (2 + 1)), x - c • y = (1 : ℝ) • x + (-c) • y) _ _

end FieldTheoryResults.Orbifold.Rigidity

end
