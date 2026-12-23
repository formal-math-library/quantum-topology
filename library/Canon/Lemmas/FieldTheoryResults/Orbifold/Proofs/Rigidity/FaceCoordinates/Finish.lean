/-
A traced graph in smooth coordinates is shown.
-/
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Rigidity.Assembly.PartlyPieced
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Rigidity.FaceCoordinates.FinishedLeg
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Rigidity.FaceCoordinates.PushStep

/-!
# Traced graphs are shown

Let a graph be traced in charts that are injective on the open tetrahedra and smooth local
diffeomorphisms along the squares and traces, the traces ending straight at the barycentres.  The
squares are then restrictions of smooth maps and the ribbons, read back, are smooth curves; run
anew they show the graph.

Route: read the plaques and, with their framings as second variable, the strands back in the
charts; the strands end as the legs of the model after `IsLegTrace.exists_finishedLeg`.

## Main results

* `FieldTheoryResults.Orbifold.Rigidity.exists_isShownBy`: the graph is shown.
-/

open Set Filter Function CategoryTheory MonoidalCategory
open scoped Manifold ContDiff Topology
open DGGPR DefectTQFT DefectTQFT.TetraSystem DefectTQFT.DualModel RibbonGraphB BordismB
open DefectTQFT.SpecialOrbifoldDatum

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
  {T : Fin (orbifoldSystem t).card → ℝ × ℝ × ℝ → W.carrier}
  {κ : Fin (orbifoldSystem t).card → ℝ × ℝ → ℝ × ℝ × ℝ}
  {z n : Fin (orbifoldSystem t).card × Fin 4 → ℝ → ℝ × ℝ × ℝ}
  {v : Fin (orbifoldSystem t).card × Fin 4 → ℝ}
  {μ : Fin (orbifoldSystem t).card × Fin 4 → ℝ → ℝ}

/-- **A traced square is smooth** in smooth coordinates. -/
theorem IsTracedBy.exists_smoothSquare (hT : IsTracedBy G ribbonAt couponAt T κ z n v μ)
    (hinj : ∀ a, InjOn (T a) openTetrahedron) (hn : G.nhd.Nonempty)
    (a : Fin (orbifoldSystem t).card)
    (hloc : ∀ p ∈ κ a '' unitSquare,
      IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) ∞ (T a) p) :
    ∃ κ' : ℝ × ℝ → ℝ × ℝ × ℝ, IsUprightSquare κ' ∧ EqOn κ' (κ a) unitSquare := by
  set σ : ℝ × ℝ → ℝ × ℝ := fun q =>
    (q.1, if (orbifoldSystem t).positive a then q.2 else 1 - q.2) with hσdef
  set c := couponAt.symm (orbifoldTet t a)
  set g : ℝ × ℝ → W.carrier := fun q => G.chart hn (G.diagram.plaque c (σ q))
  have hσ : ContDiff ℝ ∞ σ := by
    simp only [hσdef]
    split <;> fun_prop
  have hσm : MapsTo σ unitSquare unitSquare := fun q hq => by
    refine ⟨hq.1, ?_⟩
    simp only [hσdef]
    split
    · exact hq.2
    · exact ⟨by linarith [hq.2.2], by linarith [hq.2.1]⟩
  have hgq : ∀ q ∈ unitSquare, g q = T a (κ a q) := fun q hq => by
    rw [show g q = _ from hT.coupon hn a (σ q) (hσm hq)]
    refine congrArg (fun r => T a (κ a r)) (Prod.ext rfl ?_)
    simp only [hσdef]
    cases (orbifoldSystem t).positive a <;> simp
  have hg : ∀ q ∈ unitSquare, ∀ᶠ r in 𝓝 q, ContMDiffAt 𝓘(ℝ, ℝ × ℝ) (𝓡∂ (2 + 1)) ∞ g r := by
    intro q hq
    have hin : G.diagram.plaque c (σ q) ∈ G.nhd := plaque_mem_nhd G c (hσm hq)
    have hc : Continuous fun r => G.diagram.plaque c (σ r) :=
      (G.diagram.plaque_contDiff c).continuous.comp hσ.continuous
    filter_upwards [(G.isOpen_nhd.preimage hc).mem_nhds hin] with r hr
    exact ((G.contMDiffOn_chart hn).contMDiffAt (G.isOpen_nhd.mem_nhds hr)).comp r
      ((G.diagram.plaque_contDiff c).comp hσ).contMDiff.contMDiffAt
  have hlift := fun q (hq : q ∈ unitSquare) => contDiffAt_invFunOn_comp isOpen_openTetrahedron
    (hinj a) (hT.mem a q hq) (hloc _ (mem_image_of_mem _ hq)) (hg q hq) (hgq q hq)
  set F : ℝ × ℝ → ℝ × ℝ × ℝ := fun r => invFunOn (T a) openTetrahedron (g r)
  obtain ⟨κ', hκ', hκe⟩ := exists_contDiff_eventuallyEq (f := F)
    ((isCompact_Icc.prod isCompact_Icc).isClosed : IsClosed unitSquare)
    (isOpen_interior (s := {r | ContDiffAt ℝ ∞ F r}))
    (fun q hq => mem_interior_iff_mem_nhds.2 (hlift q hq).2.1)
    fun r hr => (show ContDiffAt ℝ ∞ F r from
      interior_subset (s := {r | ContDiffAt ℝ ∞ F r}) hr).contDiffWithinAt
  have heq : EqOn κ' (κ a) unitSquare := fun q hq =>
    (hκe q hq).self_of_nhds.trans (hlift q hq).1
  refine ⟨κ', ⟨hκ', fun q hq => by rw [heq hq]; exact hT.mem a q hq, fun q hq w hw => ?_⟩, heq⟩
  have hud : UniqueDiffWithinAt ℝ unitSquare q :=
    ((uniqueDiffOn_Icc zero_lt_one).prod (uniqueDiffOn_Icc zero_lt_one)) q hq
  have h := hT.upright a q hq w hw
  rwa [← fderivWithin_congr heq (heq hq), fderivWithin_eq_fderiv hud
    (hκ'.differentiable (by simp) q)] at h

/-- **The ribbon to a face read back** in smooth coordinates: a smooth curve with a smooth field
that has the velocities and framings of the ribbon and runs as the trace. -/
theorem IsTracedBy.exists_smoothRibbon (hG : IsDualShape t G ribbonAt couponAt)
    (hT : IsTracedBy G ribbonAt couponAt T κ z n v μ)
    (hinj : ∀ a, InjOn (T a) openTetrahedron) (hn : G.nhd.Nonempty)
    (a : Fin (orbifoldSystem t).card × Fin 4)
    (hloc : ∀ u ∈ Ico 0 (v a),
      IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) ∞ (T a.1) (z a u)) :
    ∃ (y N : ℝ → ℝ × ℝ × ℝ) (U : Set ℝ), IsOpen U ∧ Ico 0 (v a) ⊆ U ∧ ContDiffOn ℝ ∞ y U ∧
      ContDiffOn ℝ ∞ N U ∧
      (∀ u ∈ Ico 0 (v a), z a u = y (μ a u) ∧ n a u = N (μ a u) ∧
        ∃ c > (0 : ℝ), derivWithin (z a) (Icc 0 (v a)) u = c • deriv y (μ a u)) ∧
      ∀ m ∈ Ico 0 (v a),
        T a.1 (y m) =
          G.chart hn (G.diagram.strand (legRibbon G ribbonAt a) (legParam G ribbonAt a m)) ∧
        (mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) (T a.1) (y m) (deriv y m) :
            EuclideanSpace ℝ (Fin (2 + 1))) =
          mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) (G.chart hn)
            (G.diagram.strand (legRibbon G ribbonAt a) (legParam G ribbonAt a m))
            (deriv (fun l => G.diagram.strand (legRibbon G ribbonAt a) (legParam G ribbonAt a l))
              m) ∧
        (mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) (T a.1) (y m) (N m) :
            EuclideanSpace ℝ (Fin (2 + 1))) =
          mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) (G.chart hn)
            (G.diagram.strand (legRibbon G ribbonAt a) (legParam G ribbonAt a m))
            (G.diagram.framing (legRibbon G ribbonAt a) (legParam G ribbonAt a m)) := by
  set ρ := legRibbon G ribbonAt a
  obtain ⟨hμc, hμm, hμ0, hμv⟩ := hT.parameter a
  set S : ℝ → ℝ × ℝ × ℝ := fun m => G.diagram.strand ρ (legParam G ribbonAt a m)
  set Fr : ℝ → ℝ × ℝ × ℝ := fun m => G.diagram.framing ρ (legParam G ribbonAt a m)
  have hpar : ContDiff ℝ ∞ (legParam G ribbonAt a) := by unfold legParam; fun_prop
  have hS : ContDiff ℝ ∞ S := (G.diagram.strand_contDiff ρ).comp hpar
  have hFr : ContDiff ℝ ∞ Fr := (G.diagram.framing_contDiff ρ).comp hpar
  set P : ℝ × ℝ → ℝ × ℝ × ℝ := fun x => S x.1 + x.2 • Fr x.1
  have hP : ContDiff ℝ ∞ P := (hS.comp contDiff_fst).add (contDiff_snd.smul (hFr.comp contDiff_fst))
  have hμI : ∀ u ∈ Ico 0 (v a), μ a u ∈ Ico 0 (v a) := fun u hu =>
    ⟨hμ0.symm.le.trans (hμm.monotoneOn (left_mem_Icc.2 (hT.isLegTrace a).pos.le)
      (Ico_subset_Icc_self hu) hu.1), (hμm (Ico_subset_Icc_self hu)
      (right_mem_Icc.2 (hT.isLegTrace a).pos.le) hu.2).trans_le hμv.le⟩
  have hmap : ∀ m ∈ Ico 0 (v a), ∃ u ∈ Ico 0 (v a), μ a u = m := fun m hm => by
    obtain ⟨u, hu, rfl⟩ := intermediate_value_Icc (hT.isLegTrace a).pos.le hμc
      ⟨hμ0.le.trans hm.1, hm.2.le.trans hμv.ge⟩
    refine ⟨u, ⟨hu.1, lt_of_le_of_ne hu.2 fun e => ?_⟩, rfl⟩
    rw [e, hμv] at hm
    exact lt_irrefl _ hm.2
  have hnhd : ∀ m ∈ Ico 0 (v a), S m ∈ G.nhd := fun m hm =>
    strand_mem_nhd G ρ (legParam_mem a ⟨hm.1, hm.2.le.trans (hT.crossing a).1⟩)
      (strand_legParam_mem hG.hasDualLegs a ⟨hm.1, hm.2.le.trans (hT.crossing a).1⟩
        fun _ => hm.2.trans_le (hT.crossing a).1)
  have hd : ∀ m ∈ Ico 0 (v a), MDifferentiableAt 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) (G.chart hn)
      (P (m, 0)) := fun m hm => by
    rw [show P (m, 0) = S m by simp [P]]
    exact G.mdifferentiableAt_chart hn (hnhd m hm)
  have hlift : ∀ u ∈ Ico 0 (v a), _ := fun u (hu : u ∈ Ico 0 (v a)) => contDiffAt_invFunOn_comp
    isOpen_openTetrahedron (hinj a.1) ((hT.isLegTrace a).mem u hu) (hloc u hu)
    (g := fun x => G.chart hn (P x)) (x := (μ a u, (0 : ℝ)))
    (by
      have hin : P (μ a u, 0) ∈ G.nhd := by
        rw [show P (μ a u, 0) = S (μ a u) by simp [P]]
        exact hnhd _ (hμI u hu)
      filter_upwards [(G.isOpen_nhd.preimage hP.continuous).mem_nhds hin] with r hr
      exact ((G.contMDiffOn_chart hn).contMDiffAt (G.isOpen_nhd.mem_nhds hr)).comp r
        hP.contMDiff.contMDiffAt)
    (by
      refine (congrArg (G.chart hn) (by simp [P, S, ρ])).trans
        (hT.point hn a u (Ico_subset_Icc_self hu)
        ((hμI u hu).2.trans_le (hT.crossing a).1)).symm)
  set F : ℝ × ℝ → ℝ × ℝ × ℝ := fun x => invFunOn (T a.1) openTetrahedron (G.chart hn (P x))
  set U : Set ℝ := (fun m : ℝ => ((m, 0) : ℝ × ℝ)) ⁻¹' interior {x | ContDiffAt ℝ ∞ F x}
  have hFs : ContDiffOn ℝ ∞ F (interior {x | ContDiffAt ℝ ∞ F x}) := fun x hx =>
    (show ContDiffAt ℝ ∞ F x from
      interior_subset (s := {x | ContDiffAt ℝ ∞ F x}) hx).contDiffWithinAt
  have hι : ContDiff ℝ ∞ fun m : ℝ => ((m, 0) : ℝ × ℝ) := contDiff_id.prodMk contDiff_const
  have hUsub : Ico 0 (v a) ⊆ U := fun m hm => by
    obtain ⟨u, hu, rfl⟩ := hmap m hm
    exact mem_interior_iff_mem_nhds.2 (hlift u hu).2.1
  set y : ℝ → ℝ × ℝ × ℝ := fun m => F (m, 0)
  set N : ℝ → ℝ × ℝ × ℝ := fun m => fderiv ℝ F (m, 0) (0, 1)
  have hy : ContDiffOn ℝ ∞ y U := hFs.comp hι.contDiffOn fun m hm => hm
  have hN : ContDiffOn ℝ ∞ N U :=
    ((hFs.fderiv_of_isOpen isOpen_interior (by simp)).comp hι.contDiffOn fun m hm => hm).clm_apply
      contDiffOn_const
  have hdir : ∀ m ∈ Ico 0 (v a), T a.1 (y m) = G.chart hn (S m) ∧
      (mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) (T a.1) (y m) (deriv y m) :
          EuclideanSpace ℝ (Fin (2 + 1))) =
        mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) (G.chart hn) (S m) (deriv S m) ∧
      (mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) (T a.1) (y m) (N m) :
          EuclideanSpace ℝ (Fin (2 + 1))) =
        mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) (G.chart hn) (S m) (Fr m) := fun m hm => by
    obtain ⟨u, hu, rfl⟩ := hmap m hm
    obtain ⟨h1, h2, h3, h4⟩ := hlift u hu
    have hm0 : P (μ a u, 0) = S (μ a u) := by simp [P]
    have hFd := h2.self_of_nhds.differentiableAt (by simp)
    have hPd : ∀ w : ℝ × ℝ, fderiv ℝ P (μ a u, 0) w = w.1 • deriv S (μ a u) + w.2 • Fr (μ a u) :=
      fun w => by
        have hf : HasFDerivAt (Prod.fst : ℝ × ℝ → ℝ) (ContinuousLinearMap.fst ℝ ℝ ℝ)
            (μ a u, (0 : ℝ)) := hasFDerivAt_fst
        have hS' := HasFDerivAt.comp (f := Prod.fst) (μ a u, (0 : ℝ))
          (hS.differentiable (by simp) (μ a u)).hasDerivAt.hasFDerivAt hf
        have hFr' := HasFDerivAt.comp (f := Prod.fst) (μ a u, (0 : ℝ))
          (hFr.differentiable (by simp) (μ a u)).hasFDerivAt hf
        have h5 : HasFDerivAt P _ (μ a u, 0) := hS'.add (hasFDerivAt_snd.smul hFr')
        rw [h5.fderiv]
        simp
    have hG' : ∀ w, (mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) (T a.1) (y (μ a u))
          (fderiv ℝ F (μ a u, 0) w) : EuclideanSpace ℝ (Fin (2 + 1))) =
        mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) (G.chart hn) (P (μ a u, 0))
          (fderiv ℝ P (μ a u, 0) w) := fun w => by
      have e : y (μ a u) = z a u := h1
      rw [e]
      refine (h4 w).trans ?_
      rw [show (fun x => G.chart hn (P x)) = G.chart hn ∘ P from rfl,
        mfderiv_comp (μ a u, 0) (hd _ hm) (hP.differentiable (by simp) _).mdifferentiableAt,
        mfderiv_eq_fderiv]
      rfl
    refine ⟨?_, ?_, ?_⟩
    · refine h3.self_of_nhds.2.trans ?_
      simp only [hm0]
    · have h6 : HasDerivAt (fun m => F (m, 0)) (fderiv ℝ F (μ a u, 0) (1, 0)) (μ a u) :=
        HasFDerivAt.comp_hasDerivAt (f := fun m : ℝ => ((m, 0) : ℝ × ℝ)) (μ a u) hFd.hasFDerivAt
          ((hasDerivAt_id (μ a u)).prodMk (hasDerivAt_const (μ a u) (0 : ℝ)))
      refine (congrArg _ h6.deriv).trans ((hG' (1, 0)).trans ?_)
      rw [hPd, one_smul, zero_smul, add_zero, hm0]
      rfl
    · refine (hG' (0, 1)).trans ?_
      rw [hPd, one_smul, zero_smul, zero_add, hm0]
  refine ⟨y, N, U, isOpen_interior.preimage hι.continuous, hUsub, hy, hN, fun u hu => ?_, hdir⟩
  have hzy : z a u = y (μ a u) := (hlift u hu).1.symm
  obtain ⟨hpt, hvel, hfr⟩ := hdir _ (hμI u hu)
  have hinjT : Injective (mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) (T a.1) (z a u)) :=
    ((hloc u hu).mfderivToContinuousLinearEquiv (by simp)).injective
  refine ⟨hzy, hinjT ?_, ?_⟩
  · refine (hT.framing hn a u hu).trans ?_
    rw [hzy]
    exact hfr.symm
  · obtain ⟨c, hc, hv⟩ := hT.velocity hn a u hu
    refine ⟨c, hc, hinjT (hv.trans ?_)⟩
    refine Eq.trans ?_ (map_smul (mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) (T a.1) (z a u)) c _).symm
    refine congrArg (c • ·) ?_
    rw [hzy]
    exact hvel.symm

/-- **A traced graph is shown** in charts that are injective and, along squares and traces, smooth
local diffeomorphisms, when the traces end straight at the barycentres. -/
theorem exists_isShownBy (hG : IsDualShape t G ribbonAt couponAt)
    (hT : IsTracedBy G ribbonAt couponAt T κ z n v μ)
    (hinj : ∀ a, InjOn (T a) openTetrahedron)
    (hloc : ∀ a, ∀ p ∈ κ a '' unitSquare ∪ ⋃ j, z (a, j) '' Ico (0 : ℝ) (v (a, j)),
      IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) ∞ (T a) p)
    (hstraight : ∀ a, ∀ᶠ u in 𝓝[<] (v a),
      z a u = faceDiffeo a.2 (0, 0, ((faceDiffeo a.2).symm (z a u)).2.2) ∧
      ∃ b > (0 : ℝ), ∃ c : ℝ, n a u =
        b • FaceCoordinates.faceVector a.2 (1, 0, 0) +
          c • derivWithin (z a) (Icc 0 (v a)) u) :
    ∃ (κ' : Fin (orbifoldSystem t).card → ℝ × ℝ → ℝ × ℝ × ℝ)
      (γ f : Fin (orbifoldSystem t).card → Fin 4 → ℝ → ℝ × ℝ × ℝ),
      IsShownBy G ribbonAt couponAt T κ' γ f v ∧
        ∀ a, κ' a '' unitSquare ∪ ⋃ j, γ a j '' Ico (0 : ℝ) 1 ⊆
          κ a '' unitSquare ∪ ⋃ j, z (a, j) '' Ico (0 : ℝ) (v (a, j)) := by
  choose κ' hκ' hκe using fun a => hT.exists_smoothSquare hinj (hT.nonempty_nhd (a, 0)) a
    fun p hp => hloc a p (Or.inl hp)
  choose y N U hU hUsub hy hN hrun hdir using fun a => hT.exists_smoothRibbon hG hinj
    (hT.nonempty_nhd a) a fun u hu =>
      hloc a.1 _ (Or.inr (mem_iUnion.2 ⟨a.2, mem_image_of_mem _ hu⟩))
  choose γ f θ' hγ hf htr hfin hθc hθm hθ0 hθ1 hin using fun a =>
    (hT.isLegTrace a).exists_finishedLeg (hT.parameter a).1 (hT.parameter a).2.1
      (hT.parameter a).2.2.1 (hT.parameter a).2.2.2 (hU a) (hUsub a) (hy a) (hN a) (hrun a)
      (hstraight a)
  have himg : ∀ a, κ' a '' unitSquare = κ a '' unitSquare := fun a => (hκe a).image_eq
  refine ⟨κ', fun a j => γ (a, j), fun a j => f (a, j),
    { upright := hκ'
      coupon := fun h a q hq => ?_
      contDiff := fun a j => ⟨hγ _, hf _⟩
      isLegTrace := fun a j => by rw [himg]; exact htr (a, j)
      finish := fun a j => hfin (a, j)
      crossing := fun a => ⟨⟨(hT.isLegTrace a).pos, (hT.crossing a).1⟩,
        fun b hb => ((hT.crossing a).2 b hb).1⟩
      free := hT.free
      shown := fun h a j => ⟨θ' (a, j), hθc _, hθm _, hθ0 _, hθ1 _, fun u hu => ?_⟩ }, fun a => ?_⟩
  · rw [hT.coupon h a q hq]
    refine congrArg (T a) (hκe a ?_).symm
    refine ⟨hq.1, ?_⟩
    show (if _ then q.2 else 1 - q.2) ∈ Icc (0 : ℝ) 1
    split
    · exact hq.2
    · exact ⟨by linarith [hq.2.2], by linarith [hq.2.1]⟩
  · set b : Fin (orbifoldSystem t).card × Fin 4 := (a, j)
    obtain ⟨hθu, hγu, ⟨r, hr, hd⟩, s, hs, c, hfu⟩ := hin b u hu
    obtain ⟨hpt, hvel, hfr⟩ := hdir b (θ' b u) hθu
    have hS : Differentiable ℝ (G.diagram.strand (legRibbon G ribbonAt b)) :=
      (G.diagram.strand_contDiff _).differentiable (by simp)
    set o := outward ((orbifoldSystem t).positive a == isUpper j) with ho
    have ho2 : o * o = 1 := by
      cases h : ((orbifoldSystem t).positive a == isUpper j) <;> simp [ho, h, outward]
    refine (pointRays_eq () (μ := r) (b := s) (c := o * c) hr hs ?_ ?_ ?_).symm
    · rw [hγu]
      exact hpt
    · rw [hγu, hd]
      refine (map_smul (mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) (T a) (y b (θ' b u))) o _).trans ?_
      refine (congrArg (o • ·) (map_smul (mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) (T a)
        (y b (θ' b u))) r _)).trans ?_
      refine (congrArg (fun w : EuclideanSpace ℝ (Fin (2 + 1)) => o • (r • w)) hvel).trans ?_
      refine (smul_comm o r _).trans ?_
      exact congrArg (r • ·) ((map_smul (mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1))
        (G.chart h) _) o _).symm.trans (congrArg _ (deriv_strand_legParam b hS (θ' b u))))
    · rw [hγu, hfu]
      refine (map_add (mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) (T a) (y b (θ' b u))) _ _).trans ?_
      refine congrArg₂ (· + ·) ((map_smul (mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) (T a)
        (y b (θ' b u))) s _).trans (congrArg (s • ·) hfr)) ?_
      refine (map_smul (mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) (T a) (y b (θ' b u))) c _).trans ?_
      refine (congrArg (c • ·) hvel).trans ?_
      refine Eq.trans ?_ (congrArg ((o * c) • ·) ((map_smul (mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ)
        (𝓡∂ (2 + 1)) (G.chart h) _) o _).symm.trans
          (congrArg _ (deriv_strand_legParam b hS (θ' b u)))))
      have key : ∀ w : EuclideanSpace ℝ (Fin (2 + 1)), c • w = (o * c) • o • w := fun w => by
        rw [smul_smul, mul_comm (o * c) o, ← mul_assoc, ho2, one_mul]
      exact key _
  · rw [himg]
    refine union_subset_union_right _ (iUnion_mono fun j => ?_)
    rintro _ ⟨u, hu, rfl⟩
    obtain ⟨hθu, hγu, -⟩ := hin (a, j) u hu
    obtain ⟨hμc, -, hμ0, hμv⟩ := hT.parameter (a, j)
    obtain ⟨u', hu', e⟩ := intermediate_value_Ico (hT.isLegTrace (a, j)).pos.le hμc
      (by rw [hμ0, hμv]; exact hθu)
    exact ⟨u', hu', by
      show z (a, j) u' = γ (a, j) u
      rw [hγu, ← e]
      exact (hrun (a, j) u' hu').1⟩

end FieldTheoryResults.Orbifold.Rigidity

end
