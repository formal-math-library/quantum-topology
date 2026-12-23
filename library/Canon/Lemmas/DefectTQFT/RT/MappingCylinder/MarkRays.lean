/-
A diffeomorphism with a mapping cylinder carries the marked points and their rays.
-/
import Canon.DGGPR.CobordismOperations
import Canon.DefectTQFT.RT.Theory
import Canon.Lemmas.CGP.CylinderNecessary
import Canon.Lemmas.CGP.CylinderUnique
import Canon.Lemmas.CGP.GluingExists.CoreFigure
import Canon.Lemmas.CGP.GraphCollar
import Canon.Lemmas.CGP.Union.Figure
import Canon.Lemmas.DGGPR.EmptyUnion
import Canon.Lemmas.DGGPR.LawsHold.CylinderUnique
import Canon.Lemmas.DGGPR.LawsHold.Ribbons
import Canon.Lemmas.DGGPR.LawsHold.Support
import Canon.Lemmas.DGGPR.LawsHold.SupportClosed
import Canon.Lemmas.DGGPR.Operations.Basic
import Canon.Lemmas.DGGPR.Operations.CoreFigure
import Canon.Lemmas.DefectTQFT.RT.MappingCylinder.Operator
import Canon.Lemmas.DefectTQFT.RT.Rays
import Canon.Lemmas.DefectTQFT.RT.Reframe
import Canon.Lemmas.RibbonGraph.InManifold

/-!
# The marked points at the two ends of a mapping cylinder

The incoming end of a mapping cylinder of `g` is read through `g`, and near it the graph runs
along the collar over each marked point.  So `g` carries the marked points onto the marked points,
with colours, signs and rays of framings.

## Main results

* `DefectTQFT.MappingCylinder.sameRays_of_isMappingCylinder`: `g` carries the rays.
-/

open scoped Manifold ContDiff Topology
open BordismB CategoryTheory MonoidalCategory DGGPR RibbonGraphB RibbonGraphB.Diagram Set Filter
  Manifold

noncomputable section

universe v u

namespace DefectTQFT.MappingCylinder

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {S T : DecoratedSurface C} {g : S.surface.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ T.surface.carrier}
  {M : DecoratedCobordism S T}
  {ψ : M.toBordismB.carrier ≃ₘ^∞⟮𝓡∂ (2 + 1), (𝓡∂ 1).prod (𝓡 2)⟯
    (Icc (0 : ℝ) 1 × T.surface.carrier)}

/-- A point of the vertical ribbons, read in the cylinder: the tangent vector has the sign of its
marked point along the height and the framing is a positive multiple of that of the point. -/
theorem exists_of_mem_verticalFigure {z : Σ x : M.toBordismB.carrier,
      TangentSpace (𝓡∂ (2 + 1)) x × TangentSpace (𝓡∂ (2 + 1)) x × C}
    (hz : z ∈ (verticalFigure T fun t x => ψ.symm (projIcc (0 : ℝ) 1 zero_le_one t, x)).1) :
    ∃ q ∈ T.marks, (ψ z.1).2 = q.pt ∧ z.2.2.2 = q.colour ∧
      (∃ a > (0 : ℝ), (show ℝ from mfderiv (𝓡∂ (2 + 1)) 𝓘(ℝ, ℝ)
        (fun w => ((ψ w).1 : ℝ)) z.1 z.2.1) = a * if q.positive then 1 else -1) ∧
      ∃ b > (0 : ℝ), (mfderiv (𝓡∂ (2 + 1)) (𝓡 2) (fun w => (ψ w).2) z.1 z.2.2.1 :
        EuclideanSpace ℝ (Fin 2)) = b • (q.vec : EuclideanSpace ℝ (Fin 2)) := by
  obtain ⟨q, hq, t, ht, a, ha, b, hb, c, rfl⟩ := hz
  dsimp only
  set j : ℝ → T.surface.carrier → M.toBordismB.carrier :=
    fun t x => ψ.symm (projIcc (0 : ℝ) 1 zero_le_one t, x) with hj
  have hψ1 : ContMDiff (𝓡∂ (2 + 1)) 𝓘(ℝ, ℝ) ∞ fun w => ((ψ w).1 : ℝ) :=
    contMDiff_subtypeVal_Icc.comp (contMDiff_fst.comp ψ.contMDiff)
  have hψ2 : ContMDiff (𝓡∂ (2 + 1)) (𝓡 2) ∞ fun w => (ψ w).2 :=
    contMDiff_snd.comp ψ.contMDiff
  have hjt : MDifferentiableAt 𝓘(ℝ, ℝ) (𝓡∂ (2 + 1)) (fun s => j s q.pt) t :=
    ((ψ.symm.contMDiff.contMDiffAt.comp (t, q.pt)
      (CGP.contMDiffAt_projIcc_prodMk ht q.pt)).comp t
        (contMDiffAt_id.prodMk contMDiffAt_const)).mdifferentiableAt (by simp)
  have hjx : MDifferentiableAt (𝓡 2) (𝓡∂ (2 + 1)) (j t) q.pt :=
    (ψ.symm.contMDiff.comp (contMDiff_const.prodMk contMDiff_id)).mdifferentiableAt (by simp)
  have hheight : (fun s => ((ψ (j s q.pt)).1 : ℝ)) =ᶠ[𝓝 t] id := by
    filter_upwards [isOpen_Ioo.mem_nhds ht] with s hs
    show ((ψ (ψ.symm _)).1 : ℝ) = s
    rw [Diffeomorph.apply_symm_apply, projIcc_of_mem _ (Ioo_subset_Icc_self hs)]
  have hF : (show ℝ from mfderiv (𝓡∂ (2 + 1)) 𝓘(ℝ, ℝ) (fun w => ((ψ w).1 : ℝ)) (j t q.pt)
      (mfderiv 𝓘(ℝ, ℝ) (𝓡∂ (2 + 1)) (fun s => j s q.pt) t (1 : ℝ))) = 1 := by
    refine (mfderiv_comp_apply t (hψ1.mdifferentiableAt (by simp)) hjt _).symm.trans ?_
    exact congrArg (fun L : ℝ →L[ℝ] ℝ => L 1)
      ((hheight.mfderiv_eq (I := 𝓘(ℝ, ℝ)) (I' := 𝓘(ℝ, ℝ))).trans mfderiv_id)
  have hGt : (mfderiv (𝓡∂ (2 + 1)) (𝓡 2) (fun w => (ψ w).2) (j t q.pt)
      (mfderiv 𝓘(ℝ, ℝ) (𝓡∂ (2 + 1)) (fun s => j s q.pt) t (1 : ℝ)) :
        EuclideanSpace ℝ (Fin 2)) = 0 := by
    refine (mfderiv_comp_apply t (hψ2.mdifferentiableAt (by simp)) hjt _).symm.trans ?_
    rw [show ((fun w => (ψ w).2) ∘ fun s => j s q.pt) = fun _ => q.pt from funext fun s => by
      simp [hj], mfderiv_const]
    rfl
  have hGx : (mfderiv (𝓡∂ (2 + 1)) (𝓡 2) (fun w => (ψ w).2) (j t q.pt)
      (mfderiv (𝓡 2) (𝓡∂ (2 + 1)) (j t) q.pt q.vec) : EuclideanSpace ℝ (Fin 2)) = q.vec := by
    refine (mfderiv_comp_apply q.pt (hψ2.mdifferentiableAt (by simp)) hjx _).symm.trans ?_
    rw [show ((fun w => (ψ w).2) ∘ j t) = id from funext fun x => by simp [hj], mfderiv_id]
    rfl
  refine ⟨q, hq, by simp, rfl, ⟨a, ha, ?_⟩, b, hb, ?_⟩
  · refine ((mfderiv (𝓡∂ (2 + 1)) 𝓘(ℝ, ℝ) (fun w => ((ψ w).1 : ℝ)) (j t q.pt)).map_smul _
      _).trans ?_
    exact (congrArg ((a * if q.positive then 1 else -1) • ·) hF).trans
      ((smul_eq_mul (α := ℝ) _ _).trans (_root_.mul_one _))
  · refine ((mfderiv (𝓡∂ (2 + 1)) (𝓡 2) (fun w => (ψ w).2) (j t q.pt)).map_add _ _).trans ?_
    refine (congrArg₂ (· + ·) (((mfderiv (𝓡∂ (2 + 1)) (𝓡 2) (fun w => (ψ w).2)
      (j t q.pt)).map_smul b _).trans (congrArg (b • ·) hGx))
      (((mfderiv (𝓡∂ (2 + 1)) (𝓡 2) (fun w => (ψ w).2) (j t q.pt)).map_smul c _).trans
        (congrArg (c • ·) hGt))).trans ?_
    rw [smul_zero, add_zero]
    rfl

/-- A marked point at the incoming end of a mapping cylinder has a marked point over it. -/
theorem exists_mark_over (hψ : CGP.IsCylinderMap M.toBordismB g ψ)
    (hfig : M.graph.figure =
      verticalFigure T (fun t x => ψ.symm (projIcc (0 : ℝ) 1 zero_le_one t, x)))
    {p : MarkedPoint C S.surface} (hp : p ∈ S.marks) :
    ∃ q ∈ T.marks, q.pt = g p.pt ∧ q.positive = p.positive ∧ q.colour = p.colour ∧
      ∃ c > (0 : ℝ), (q.vec : EuclideanSpace ℝ (Fin 2)) =
        c • (mfderiv (𝓡 2) (𝓡 2) g p.pt p.vec : EuclideanSpace ℝ (Fin 2)) := by
  obtain ⟨-, ε, hε, hin, -⟩ := hψ
  obtain ⟨a, ha, hn, hcol, hpos, g₀, k, U, δ, hU, haU, hδ, hk, hk01, hlim, hg₀, hdg₀, hprod⟩ :=
    M.graph.marks_bottom p hp
  set φ := M.graph.chart hn with hφ
  obtain ⟨η, hη, hvert, -, hex⟩ := M.graph.diagram.exists_nearFace false
  have hδ' : 0 < min δ ε := lt_min hδ hε
  have hsub : Ioo (0 : ℝ) (min δ ε) ⊆ Ioo 0 δ := Ioo_subset_Ioo_right (min_le_left _ _)
  obtain ⟨η', hη', hcov⟩ := CGP.exists_eq_height_near_face hδ' (hk.mono hsub)
    (fun u hu => hk01 u (hsub hu)) false hlim
  have hm : 0 < min η η' := lt_min hη.1 hη'.1
  -- the figure at a point of the segment over `a`
  have hpt : ∀ s ∈ Ioo (0 : ℝ) (min η η'), (a.1.1, a.1.2, s) ∈ M.graph.nhd ∧
      (∃ u ∈ Ioo (0 : ℝ) (min δ ε), k u = s) ∧
      ∃ κ : ℝ, 0 < (if a.2.2.2 then 1 else -1) * κ ∧ ∃ q ∈ T.marks,
        (ψ (φ (a.1.1, a.1.2, s))).2 = q.pt ∧ a.2.2.1 = q.colour ∧
        (∃ α > (0 : ℝ), (show ℝ from mfderiv (𝓡∂ (2 + 1)) 𝓘(ℝ, ℝ) (fun w => ((ψ w).1 : ℝ))
          (φ (a.1.1, a.1.2, s)) (mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) φ (a.1.1, a.1.2, s)
            (0, 0, κ))) = α * if q.positive then 1 else -1) ∧
        ∃ β > (0 : ℝ), (mfderiv (𝓡∂ (2 + 1)) (𝓡 2) (fun w => (ψ w).2) (φ (a.1.1, a.1.2, s))
          (mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) φ (a.1.1, a.1.2, s) (a.2.1.1, a.2.1.2, 0)) :
            EuclideanSpace ℝ (Fin 2)) = β • (q.vec : EuclideanSpace ℝ (Fin 2)) := by
    intro s hs
    obtain ⟨ρ, σ, hσ, hρσ⟩ := hex a ha s ⟨hs.1, hs.2.trans_le (min_le_left _ _)⟩
    have hpos' : M.graph.diagram.strand ρ σ = (a.1.1, a.1.2, s) := by
      rw [hρσ]
      simp [RibbonGraphB.level, RibbonGraphB.outward]
    have hcube : M.graph.diagram.strand ρ σ ∈ openCube :=
      M.graph.diagram.strand_mem_openCube ρ σ (Ioo_subset_Icc_self hσ) fun e _ he => by
        cases e <;> simp [RibbonGraphB.level] at he <;> linarith [hσ.1, hσ.2]
    have hdepth : depth false (M.graph.diagram.strand ρ σ) < η := by
      rw [hpos']
      simpa [depth, RibbonGraphB.level, RibbonGraphB.outward] using hs.2.trans_le (min_le_left _ _)
    obtain ⟨a', ha', h1, h2, hfr, hcolρ, κ, hder, hsign⟩ :=
      hvert ρ σ (Ioo_subset_Icc_self hσ) hcube hdepth
    obtain rfl : a' = a := M.graph.bottom.position_injective a' ha' a ha
      (Prod.ext (h1.symm.trans (congrArg Prod.fst hpos'))
        (h2.symm.trans (congrArg (fun z : ℝ × ℝ × ℝ => z.2.1) hpos')))
    refine ⟨hpos' ▸ M.graph.support_subset_nhd
      ⟨Or.inl (mem_iUnion.2 ⟨ρ, σ, Ioo_subset_Icc_self hσ, rfl⟩), hcube⟩, ?_,
      outward (M.graph.diagram.graph.dir ρ) * κ, hsign, ?_⟩
    · obtain ⟨u, hu, hku⟩ := hcov s ⟨hs.1, hs.2.trans_le (min_le_right _ _)⟩
      exact ⟨u, hu, hku.trans (by simp [RibbonGraphB.level, RibbonGraphB.outward])⟩
    have hmem : (⟨φ (a'.1.1, a'.1.2, s),
        mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) φ (a'.1.1, a'.1.2, s)
          (0, 0, outward (M.graph.diagram.graph.dir ρ) * κ),
        mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) φ (a'.1.1, a'.1.2, s) (a'.2.1.1, a'.2.1.2, 0),
        a'.2.2.1⟩ : Σ x : M.toBordismB.carrier,
          TangentSpace (𝓡∂ (2 + 1)) x × TangentSpace (𝓡∂ (2 + 1)) x × C) ∈
        M.graph.figure.1 := by
      refine (CobordismGraph.mem_figure_fst_iff _ _).2 ⟨hn, ((a'.1.1, a'.1.2, s),
        (0, 0, outward (M.graph.diagram.graph.dir ρ) * κ), (a'.2.1.1, a'.2.1.2, 0), a'.2.2.1),
        ⟨ρ, σ, Ioo_subset_Icc_self hσ, 1, one_pos, 1, one_pos, 0, ?_⟩, hpos' ▸ hcube, rfl⟩
      rw [hder, hfr, hcolρ, hpos']
      simp
    rw [hfig] at hmem
    exact exists_of_mem_verticalFigure hmem
  -- in the collar
  have hφd : ∀ s ∈ Ioo (0 : ℝ) (min η η'),
      MDifferentiableAt 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) φ (a.1.1, a.1.2, s) := fun s hs =>
    ((M.graph.contMDiffOn_chart hn).contMDiffAt
      (M.graph.isOpen_nhd.mem_nhds (hpt s hs).1)).mdifferentiableAt (by simp)
  have hψ1 : ContMDiff (𝓡∂ (2 + 1)) 𝓘(ℝ, ℝ) ∞ fun w => ((ψ w).1 : ℝ) :=
    contMDiff_subtypeVal_Icc.comp (contMDiff_fst.comp ψ.contMDiff)
  have hψ2 : ContMDiff (𝓡∂ (2 + 1)) (𝓡 2) ∞ fun w => (ψ w).2 :=
    contMDiff_snd.comp ψ.contMDiff
  have hcoll : ∀ q ∈ U, ∀ u ∈ Ioo (0 : ℝ) (min δ ε),
      ((ψ (φ (q.1, q.2, k u))).1 : ℝ) = u / (1 + 2 * u) ∧
        (ψ (φ (q.1, q.2, k u))).2 = g (g₀ q) := by
    intro q hq u hu
    have hcoord : (halfLineMk u).1 0 = u := halfLineCoord_mk_of_nonneg hu.1.le
    have h := hin (halfLineMk u, g₀ q) (by rw [hcoord]; exact hu.2.trans_le (min_le_right _ _))
    rw [(hprod q hq u (hsub hu)).2]
    exact ⟨by rw [h.1]; simp only [hcoord], h.2⟩
  have hframe : ∀ s ∈ Ioo (0 : ℝ) (min η η'),
      (mfderiv (𝓡∂ (2 + 1)) (𝓡 2) (fun w => (ψ w).2) (φ (a.1.1, a.1.2, s))
        (mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) φ (a.1.1, a.1.2, s) (a.2.1.1, a.2.1.2, 0)) :
          EuclideanSpace ℝ (Fin 2)) = mfderiv (𝓡 2) (𝓡 2) g p.pt p.vec := by
    intro s hs
    obtain ⟨-, ⟨u, hu, rfl⟩, -⟩ := hpt s hs
    let ι : ℝ × ℝ → ℝ × ℝ × ℝ := fun q => (q.1, q.2, k u)
    have hι : HasFDerivAt ι ((ContinuousLinearMap.fst ℝ ℝ ℝ).prod
        ((ContinuousLinearMap.snd ℝ ℝ ℝ).prod 0)) a.1 :=
      hasFDerivAt_fst.prodMk (hasFDerivAt_snd.prodMk (hasFDerivAt_const _ _))
    have hg₀d : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) (𝓡 2) g₀ a.1 := by
      by_contra hnd
      rw [mfderiv_zero_of_not_mdifferentiableAt hnd] at hdg₀
      exact p.vec_ne_zero hdg₀.symm
    have hG : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡 2) ((fun w => (ψ w).2) ∘ φ) (ι a.1) :=
      (hψ2.mdifferentiableAt (by simp)).comp _ (hφd _ hs)
    have heq : ((fun w => (ψ w).2) ∘ φ) ∘ ι =ᶠ[𝓝 a.1] g ∘ g₀ := by
      filter_upwards [hU.mem_nhds haU] with q hq
      exact (hcoll q hq u hu).2
    have h1 := congrArg (fun L => L a.2.1) (heq.mfderiv_eq (I := 𝓘(ℝ, ℝ × ℝ)) (I' := 𝓡 2))
    have h2 := (mfderiv_comp_apply a.1 hG hι.differentiableAt.mdifferentiableAt a.2.1).symm.trans
      (h1.trans (mfderiv_comp_apply a.1 (g.mdifferentiable (by simp) _) hg₀d a.2.1))
    rw [hdg₀, hg₀, mfderiv_eq_fderiv (f := ι), hι.fderiv] at h2
    exact (mfderiv_comp_apply (ι a.1) (hψ2.mdifferentiableAt (by simp)) (hφd _ hs) _).symm.trans h2
  -- the marked point over `p`
  obtain ⟨-, ⟨u₀, hu₀, hku₀⟩, κ₀, -, q, hq, hqpt, hqcol, -, β, hβ, hqvec⟩ :=
    hpt (min η η' / 2) ⟨half_pos hm, half_lt_self hm⟩
  have hover : ∀ s ∈ Ioo (0 : ℝ) (min η η'), (ψ (φ (a.1.1, a.1.2, s))).2 = g p.pt := by
    intro s hs
    obtain ⟨-, ⟨u, hu, rfl⟩, -⟩ := hpt s hs
    rw [(hcoll a.1 haU u hu).2, hg₀]
  have hqg : q.pt = g p.pt := hqpt.symm.trans (hover _ ⟨half_pos hm, half_lt_self hm⟩)
  refine ⟨q, hq, hqg, ?_, hqcol.symm.trans hcol, β⁻¹, inv_pos.2 hβ, ?_⟩
  swap
  · rw [← hframe _ ⟨half_pos hm, half_lt_self hm⟩, hqvec]
    exact (inv_smul_smul₀ hβ.ne' _).symm
  -- the height increases somewhere
  set H : ℝ → ℝ := fun s => ((ψ (φ (a.1.1, a.1.2, s))).1 : ℝ) with hH
  have hHd : ∀ s ∈ Ioo (0 : ℝ) (min η η'), HasDerivAt H
      (show ℝ from mfderiv (𝓡∂ (2 + 1)) 𝓘(ℝ, ℝ) (fun w => ((ψ w).1 : ℝ)) (φ (a.1.1, a.1.2, s))
        (mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) φ (a.1.1, a.1.2, s) ((0, 0, 1) : ℝ × ℝ × ℝ))) s := by
    intro s hs
    let ι : ℝ → ℝ × ℝ × ℝ := fun s => (a.1.1, a.1.2, s)
    have hι : HasDerivAt ι (0, 0, 1) s :=
      (hasDerivAt_const s a.1.1).prodMk ((hasDerivAt_const s a.1.2).prodMk (hasDerivAt_id s))
    have hG : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ × ℝ) 𝓘(ℝ, ℝ) ((fun w => ((ψ w).1 : ℝ)) ∘ φ) (ι s) :=
      (hψ1.mdifferentiableAt (by simp)).comp _ (hφd _ hs)
    have h := (mdifferentiableAt_iff_differentiableAt.1 hG).hasFDerivAt.comp_hasDerivAt s hι
    refine h.congr_deriv ?_
    rw [← mfderiv_eq_fderiv]
    exact mfderiv_comp_apply _ (hψ1.mdifferentiableAt (by simp)) (hφd _ hs) _
  obtain ⟨u₂, hku₂, hu₂⟩ := ((hlim.eventually (gt_mem_nhds
    (show RibbonGraphB.level false < min η η' / 2 by
      simpa [RibbonGraphB.level] using half_pos hm))).and
    (Ioo_mem_nhdsGT hu₀.1)).exists
  have hu₂' : u₂ ∈ Ioo (0 : ℝ) (min δ ε) := ⟨hu₂.1, hu₂.2.trans hu₀.2⟩
  have hs₂ : k u₂ ∈ Ioo (0 : ℝ) (min η η') :=
    ⟨(hk01 u₂ (hsub hu₂')).1, hku₂.trans (half_lt_self hm)⟩
  have hIcc : Icc (k u₂) (min η η' / 2) ⊆ Ioo (0 : ℝ) (min η η') :=
    Icc_subset_Ioo hs₂.1 (half_lt_self hm)
  obtain ⟨s, hs, hslope⟩ := exists_hasDerivAt_eq_slope H _ hku₂
    (fun s hs => (hHd s (hIcc hs)).continuousAt.continuousWithinAt)
    (fun s hs => hHd s (hIcc (Ioo_subset_Icc_self hs)))
  have hincr : H (k u₂) < H (min η η' / 2) := by
    have e₁ : H (k u₂) = u₂ / (1 + 2 * u₂) := (hcoll a.1 haU u₂ hu₂').1
    have e₂ : H (min η η' / 2) = u₀ / (1 + 2 * u₀) := by
      rw [← hku₀]
      exact (hcoll a.1 haU u₀ hu₀).1
    rw [e₁, e₂, div_lt_div_iff₀ (by linarith [hu₂.1]) (by linarith [hu₀.1])]
    linarith [hu₂.2]
  have hsI := hIcc (Ioo_subset_Icc_self hs)
  obtain ⟨-, -, κ, hκ, q', hq', hqpt', -, ⟨α, hα, hαv⟩, -⟩ := hpt s hsI
  obtain rfl : q' = q := T.injOn_pt hq' hq (hqpt'.symm.trans ((hover s hsI).trans hqg.symm))
  set L : ℝ → ℝ := fun κ => show ℝ from mfderiv (𝓡∂ (2 + 1)) 𝓘(ℝ, ℝ) (fun w => ((ψ w).1 : ℝ))
    (φ (a.1.1, a.1.2, s)) (mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) φ (a.1.1, a.1.2, s)
      ((0, 0, κ) : ℝ × ℝ × ℝ)) with hL
  have hLκ : L κ = κ * L 1 := by
    have e : ((0, 0, κ) : ℝ × ℝ × ℝ) = κ • (0, 0, 1) := by simp
    simp only [hL]
    rw [e]
    exact (congrArg _ (map_smul _ _ _)).trans (map_smul _ _ _)
  have hL1 : 0 < L 1 := by
    rw [show L 1 = _ from hslope]
    exact div_pos (sub_pos.2 hincr) (sub_pos.2 hku₂)
  have hsgn : L κ = α * if q'.positive then 1 else -1 := hαv
  rw [hLκ] at hsgn
  rw [← hpos]
  cases hqp : q'.positive <;> cases hap : a.2.2.2 <;>
    simp [hqp, hap] at hsgn hκ ⊢ <;> nlinarith [mul_pos hα one_pos, hL1, hκ]

/-- **A diffeomorphism with a mapping cylinder carries marked points and rays.** -/
theorem sameRays_of_isMappingCylinder (hM : M.IsMappingCylinder g) :
    SameRays (MarkedPoint.map g '' S.marks) T.marks := by
  obtain ⟨ψ, hψ, hfig, -⟩ := hM
  have hinto : RaysInto (MarkedPoint.map g '' S.marks) T.marks := by
    rintro _ ⟨p, hp, rfl⟩
    exact exists_mark_over hψ hfig hp
  refine ⟨hinto, fun q hq => ?_⟩
  -- the points of the graph over `q` reach the incoming end
  set j : ℝ → M.toBordismB.carrier := fun t => ψ.symm (projIcc (0 : ℝ) 1 zero_le_one t, q.pt)
  have hj : Continuous j :=
    ψ.symm.continuous.comp (continuous_projIcc.prodMk continuous_const)
  have hjsupp : ∀ t ∈ Ioo (0 : ℝ) 1, j t ∈ M.graph.support := fun t ht => by
    rw [DecoratedCobordism.support_eq_of_figure_eq_verticalFigure hfig]
    exact Or.inl (Or.inl ⟨q, hq, t, ht, rfl⟩)
  have h0 : j 0 ∈ M.graph.support := (M.graph.isClosed_support).mem_of_tendsto
    (hj.continuousWithinAt (s := Ioi (0 : ℝ))).tendsto
    (mem_of_superset (Ioo_mem_nhdsGT one_pos) hjsupp)
  have hj0 : M.toBordismB.inEnd (g.symm q.pt) = j 0 := ψ.injective (by
    show ψ (M.toBordismB.inEnd (g.symm q.pt)) = ψ (j 0)
    rw [hψ.apply_inEnd_eq, Diffeomorph.apply_symm_apply]
    simp [j])
  rw [← hj0, DecoratedCobordism.support_eq_of_figure_eq_verticalFigure hfig] at h0
  rcases h0 with (⟨p, hp, t, ht, e⟩ | ⟨x, ⟨p, hp, rfl⟩, e⟩) | ⟨x, -, e⟩
  · have h := congrArg (fun w => ((ψ w).1 : ℝ)) e
    rw [hj0] at h
    simp [j, projIcc_of_mem _ (Ioo_subset_Icc_self ht)] at h
    linarith [ht.1]
  · have hpt : g p.pt = q.pt := by
      have h := congrArg (fun w => (ψ w).2) e
      rw [hψ.apply_inEnd_eq, hψ.apply_inEnd_eq] at h
      simpa using h
    obtain ⟨q', hq', hq'pt, hq'pos, hq'col, c, hc, hvec⟩ :=
      hinto _ (mem_image_of_mem (MarkedPoint.map g) hp)
    obtain rfl : q' = q := T.injOn_pt hq' hq (hq'pt.trans hpt)
    exact ⟨_, mem_image_of_mem _ hp, hq'pt.symm, hq'pos.symm, hq'col.symm, c⁻¹, inv_pos.2 hc,
      (inv_smul_smul₀ hc.ne' _).symm.trans (congrArg (c⁻¹ • ·) hvec.symm)⟩
  · have h := congrArg (fun w => ((ψ w).1 : ℝ)) e
    rw [hψ.apply_inEnd_eq, hψ.apply_outEnd_eq] at h
    simp at h

end DefectTQFT.MappingCylinder

end
