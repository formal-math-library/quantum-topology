/-
The framings of arc balls at their marked points.
-/
import Canon.DefectTQFT.FRS.TwoPointSheets
import Canon.DGGPR.Proofs.Operations.Basic
import Canon.Lemmas.CGP.GluingExists.EndGerm
import Canon.Lemmas.RibbonGraph.NearFace
import Mathlib.Geometry.Manifold.ContMDiffMFDeriv

/-!
# The framings of arc balls at the marked points

Arbitrarily near a marked point of the outgoing end the graph of a decorated cobordism has, on the
line of the collar, the framing of the collar.  In arc balls these framings are the ones of the
straight bands, so at a marked point the coordinates carry the framing into the half plane of
vectors without first component and with non-negative second one.

## Main results

* `DefectTQFT.ArcBall.exists_mem_figure_near_top`: the figure near a marked point.
* `DefectTQFT.ArcBall.coord_mark_and_vec`: the point and the framing in coordinates.
-/

open CategoryTheory DGGPR RibbonGraphB RibbonGraphB.Diagram Set Filter
open Bundle
open DefectTQFT.FRS Manifold
open scoped ContDiff Topology

noncomputable section

universe v u

namespace DefectTQFT.ArcBall

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

/-- Arbitrarily near a marked point of the outgoing end the figure has a point on the line of the
collar whose framing is that of the marked point, carried by the collar. -/
theorem exists_mem_figure_near_top {R S : DecoratedSurface C} (B : DecoratedCobordism R S)
    {p : MarkedPoint C S.surface} (hp : p ∈ S.marks) {ε : ℝ} (hε : 0 < ε) :
    ∃ u ∈ Ioo (0 : ℝ) ε, ∃ τ : EuclideanSpace ℝ (Fin (2 + 1)),
      (⟨B.toBordismB.outCollar (halfLineMk u, p.pt), τ,
        mfderiv (𝓡 2) (𝓡∂ (2 + 1)) (fun y => B.toBordismB.outCollar (halfLineMk u, y)) p.pt p.vec,
        p.colour⟩ : Σ x : B.toBordismB.carrier,
          TangentSpace (𝓡∂ (2 + 1)) x × TangentSpace (𝓡∂ (2 + 1)) x × C) ∈ B.graph.figure.1 := by
  obtain ⟨a, ha, hn, hcol, -, g, k, U, δ, hU, haU, hδ, hk, hk01, hlim, hg, hdg, hprod⟩ :=
    B.graph.marks_top p hp
  obtain ⟨η', hη', hvert, -, hex⟩ := B.graph.diagram.exists_nearFace true
  have hbij : ∀ x ∈ B.graph.nhd, Function.Injective
      (mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) (B.graph.chart hn) x) := fun x hx => by
    obtain ⟨A, hA, -⟩ := B.graph.preservesAt_chart hn x hx
    exact (funext hA : ⇑A = _) ▸ A.injective
  obtain ⟨η, κ, -, hηle, hgs, -, -, -, hκpos, -, hsmall, hval⟩ :=
    CGP.exists_height_of_product hU haU hδ hk hk01 hlim hprod
      B.toBordismB.isLocalDiffeomorph_outCollar B.toBordismB.injective_outCollar
      B.graph.isOpen_nhd (B.graph.contMDiffOn_chart hn) hbij (B.graph.injOn_chart hn) hη'.1
  obtain ⟨z, hz, hzε⟩ := hsmall ε hε
  have hz' : 1 - η < z ∧ z < 1 := by
    rw [CGP.mem_nearLevel_iff, if_pos rfl] at hz
    exact ⟨hz.2.2, hz.2.1⟩
  refine ⟨κ z, ⟨hκpos z hz, hzε⟩, ?_⟩
  obtain ⟨ρ, σ, hσ, hρσ⟩ := hex a ha (1 - z) ⟨by linarith, by linarith⟩
  have hpos : B.graph.diagram.strand ρ σ = (a.1.1, a.1.2, z) := by
    rw [hρσ]
    simp [RibbonGraphB.level, RibbonGraphB.outward]
  have hcube : B.graph.diagram.strand ρ σ ∈ openCube :=
    B.graph.diagram.strand_mem_openCube ρ σ (Ioo_subset_Icc_self hσ) fun e _ he => by
      cases e <;> simp [RibbonGraphB.level] at he <;> linarith [hσ.1, hσ.2]
  obtain ⟨a', ha', h1, h2, hfr, hcolρ, κ', hder, -⟩ :=
    hvert ρ σ (Ioo_subset_Icc_self hσ) hcube (by
      rw [hpos]
      simp [depth, RibbonGraphB.level, RibbonGraphB.outward]
      linarith)
  obtain rfl : a' = a := B.graph.top.position_injective a' ha' a ha
    (Prod.ext (h1.symm.trans (congrArg Prod.fst hpos))
      (h2.symm.trans (congrArg (fun z : ℝ × ℝ × ℝ => z.2.1) hpos)))
  set φ := B.graph.chart hn
  set x : ℝ × ℝ × ℝ := (a'.1.1, a'.1.2, z) with hx
  obtain ⟨hxn, hxv⟩ := hval a'.1 haU z hz
  rw [hg] at hxv
  refine ⟨mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) φ x
    ((0 : ℝ), (0 : ℝ), outward (B.graph.diagram.graph.dir ρ) * κ'), ?_⟩
  refine (CobordismGraph.mem_figure_fst_iff _ _).2 ⟨hn, (x,
    ((0 : ℝ), (0 : ℝ), outward (B.graph.diagram.graph.dir ρ) * κ'),
    (a'.2.1.1, a'.2.1.2, (0 : ℝ)), p.colour),
    ⟨ρ, σ, Ioo_subset_Icc_self hσ, 1, one_pos, 1, one_pos, 0, ?_⟩, hpos ▸ hcube, ?_⟩
  · rw [hder, hfr, hcolρ, hpos, hcol]
    simp [hx]
  -- the framing
  refine DGGPR.figurePoint_ext hxv rfl ?_ p.colour
  let ι : ℝ × ℝ → ℝ × ℝ × ℝ := fun q => (q.1, q.2, z)
  have hι : HasFDerivAt ι ((ContinuousLinearMap.fst ℝ ℝ ℝ).prod
      ((ContinuousLinearMap.snd ℝ ℝ ℝ).prod 0)) a'.1 :=
    hasFDerivAt_fst.prodMk (hasFDerivAt_snd.prodMk (hasFDerivAt_const _ _))
  set c : S.surface.carrier → B.toBordismB.carrier :=
    fun y => B.toBordismB.outCollar (halfLineMk (κ z), y)
  have hφd : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) φ (ι a'.1) :=
    ((B.graph.contMDiffOn_chart hn).contMDiffAt
      (B.graph.isOpen_nhd.mem_nhds hxn)).mdifferentiableAt (by simp)
  have hgd : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) (𝓡 2) g a'.1 :=
    (hgs.contMDiffAt (hU.mem_nhds haU)).mdifferentiableAt (by simp)
  have hcd : MDifferentiableAt (𝓡 2) (𝓡∂ (2 + 1)) c (g a'.1) :=
    (B.toBordismB.isLocalDiffeomorph_outCollar.contMDiff.comp
      (contMDiff_const.prodMk contMDiff_id)).mdifferentiableAt (by simp)
  have heq : φ ∘ ι =ᶠ[𝓝 a'.1] c ∘ g := by
    filter_upwards [hU.mem_nhds haU] with q hq
    exact (hval q hq z hz).2
  have h3 := (mfderiv_comp_apply a'.1 hφd hι.differentiableAt.mdifferentiableAt a'.2.1).symm.trans
    ((congrArg (fun L => L a'.2.1) (heq.mfderiv_eq (I := 𝓘(ℝ, ℝ × ℝ)) (I' := 𝓡∂ (2 + 1)))).trans
      (mfderiv_comp_apply a'.1 hcd hgd a'.2.1))
  rw [hdg, hg, mfderiv_eq_fderiv (f := ι), hι.fderiv] at h3
  exact h3

variable {S : DecoratedSurface C} {ι : Type} {coord : S.surface.carrier → ι × (ℝ × ℝ × ℝ)}
  {colour : ι → Bool → C} {coupon : ∀ i, colour i true ⟶ (colour i false)ᘁ}
  {B : DecoratedCobordism DecoratedSurface.empty S}

/-- At a marked point of arc balls the coordinates are on the axis and carry the framing to a
vector without first component and with non-negative second one. -/
theorem coord_mark_and_vec (hB : IsArcBalls coord colour coupon B) {p : MarkedPoint C S.surface}
    (hp : p ∈ S.marks) :
    ((coord p.pt).2.1 = 0 ∧ (coord p.pt).2.2.1 = 0) ∧
      (mfderiv (𝓡 2) 𝓘(ℝ, ℝ × ℝ × ℝ) (fun s => (coord s).2) p.pt p.vec : ℝ × ℝ × ℝ).1 = 0 ∧
      0 ≤ (mfderiv (𝓡 2) 𝓘(ℝ, ℝ × ℝ × ℝ) (fun s => (coord s).2) p.pt p.vec :
        ℝ × ℝ × ℝ).2.1 := by
  obtain ⟨-, Ψ, -, -, -, hs, -, hout, hfig, -⟩ := hB
  set Φ : EuclideanHalfSpace 1 × S.surface.carrier → ℝ × ℝ × ℝ :=
    fun q => (Ψ (B.toBordismB.outCollar q)).2 with hΦ
  have hΦs : ContMDiff ((𝓡∂ 1).prod (𝓡 2)) 𝓘(ℝ, ℝ × ℝ × ℝ) ∞ Φ :=
    hs.comp B.toBordismB.isLocalDiffeomorph_outCollar.contMDiff
  let w : ℝ → ℝ × ℝ × ℝ := fun u =>
    mfderiv (𝓡 2) 𝓘(ℝ, ℝ × ℝ × ℝ) (fun y => Φ (halfLineMk u, y)) p.pt p.vec
  have hw : ∀ u, w u = (tangentMap ((𝓡∂ 1).prod (𝓡 2)) 𝓘(ℝ, ℝ × ℝ × ℝ) Φ
      ((equivTangentBundleProd (𝓡∂ 1) (EuclideanHalfSpace 1) (𝓡 2) S.surface.carrier).symm
        (⟨halfLineMk u, 0⟩, ⟨p.pt, p.vec⟩))).2 := fun u => by
    refine (mfderiv_comp_apply (g := Φ) p.pt (hΦs.mdifferentiableAt (by simp))
      (mdifferentiableAt_const.prodMk mdifferentiableAt_id) p.vec).trans ?_
    rw [mfderiv_prodMk mdifferentiableAt_const mdifferentiableAt_id, mfderiv_const, mfderiv_id]
    rfl
  have hwc : Continuous w := by
    rw [show w = _ from funext hw]
    refine ((tangentBundleModelSpaceHomeomorph 𝓘(ℝ, ℝ × ℝ × ℝ)).continuous.comp
      ((hΦs.continuous_tangentMap (by simp)).comp
        ((contMDiff_equivTangentBundleProd_symm (n := ∞)).continuous.comp
          ((((contMDiff_zeroSection ℝ (IB := 𝓡∂ 1) (n := ∞)
            (TangentSpace (𝓡∂ 1) : EuclideanHalfSpace 1 → Type _)).continuous).comp
              continuous_halfLineMk).prodMk continuous_const)))).snd
  -- the figure near the end
  have hfreq : ∃ᶠ u in 𝓝[>] (0 : ℝ), (Φ (halfLineMk u, p.pt)).1 = 0 ∧
      (Φ (halfLineMk u, p.pt)).2.1 = 0 ∧ (w u).1 = 0 ∧ 0 ≤ (w u).2.1 := by
    rw [(nhdsGT_basis (0 : ℝ)).frequently_iff]
    intro ε hε
    obtain ⟨u, hu, τ, hmem⟩ := exists_mem_figure_near_top B hp hε
    rw [hfig] at hmem
    obtain ⟨i, b, r, -, a, -, d, hd, e, hpt, -, -, hν⟩ := hmem
    refine ⟨u, hu, congrArg (fun x => x.2.1) hpt, congrArg (fun x => x.2.2.1) hpt, ?_⟩
    have hwu : w u = ((0 : ℝ), d, e) :=
      (mfderiv_comp_apply p.pt (hs.mdifferentiableAt (by simp))
        ((B.toBordismB.isLocalDiffeomorph_outCollar.contMDiff.comp
          (contMDiff_const.prodMk contMDiff_id)).mdifferentiableAt (by simp)) p.vec).trans hν
    rw [hwu]
    exact ⟨rfl, hd.le⟩
  have hclosed : IsClosed {u : ℝ | (Φ (halfLineMk u, p.pt)).1 = 0 ∧
      (Φ (halfLineMk u, p.pt)).2.1 = 0 ∧ (w u).1 = 0 ∧ 0 ≤ (w u).2.1} := by
    have hΦc : Continuous fun u => Φ (halfLineMk u, p.pt) :=
      hΦs.continuous.comp (continuous_halfLineMk.prodMk continuous_const)
    simp only [ofPred_and]
    exact (isClosed_eq hΦc.fst continuous_const).inter
      ((isClosed_eq hΦc.snd.fst continuous_const).inter
        ((isClosed_eq hwc.fst continuous_const).inter (isClosed_le continuous_const hwc.snd.fst)))
  obtain ⟨h1, h2, h3, h4⟩ := hclosed.mem_of_frequently_of_tendsto hfreq
    (tendsto_id.mono_left nhdsWithin_le_nhds)
  have hend : (fun y => Φ (halfLineMk 0, y)) = fun s => (coord s).2 :=
    funext fun y => congrArg Prod.snd (hout y)
  exact ⟨⟨congrFun hend p.pt ▸ h1, congrFun hend p.pt ▸ h2⟩, hend ▸ ⟨h3, h4⟩⟩

end DefectTQFT.ArcBall

end
