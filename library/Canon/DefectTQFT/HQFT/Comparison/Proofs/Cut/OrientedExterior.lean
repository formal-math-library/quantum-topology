/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.DefectTQFT.HQFT.Comparison.Proofs.Cut.FlatSign
import Canon.DefectTQFT.HQFT.Comparison.Proofs.Cut.OrientedPlace
import Canon.DefectTQFT.HQFT.Comparison.Proofs.Exterior.Data
import Canon.DefectTQFT.Proofs.SurgeryHQFT.OpenBook.Stages.Book
import Canon.Lemmas.Manifold.LocalCyclePushOn
import Canon.Lemmas.RibbonGraph.SpaceChart
import Canon.FieldTheoryResults.SurgeryHQFT.Presentation

/-!
# Systems on the exterior of a drawn graph are oriented by one flip

Away from the slots the turned disc of the binding, followed by the surgery map of a presentation,
is a chart of the manifold that reverses space read in page and time coordinates.  So a system on
an exterior of the graph is oriented when near one inner point one of its tetrahedra goes to the
turned disc over the moved quadrilateral of a flip of the book, with the sign of that flip.

## Main results

* `FieldTheoryResults.CutOrientation.eventually_contMDiffAt_binding`: the chart by the turned disc.
* `FieldTheoryResults.CutOrientation.isOriented_exterior`: orientation of systems on exteriors.
-/

open Set Function Filter AlgebraicTopology Module CategoryTheory TensorCat
open scoped Manifold ContDiff Topology unitInterval

universe w w' v' v u

noncomputable section

namespace FieldTheoryResults.CutOrientation

open DefectTQFT DefectTQFT.SurgeryHQFT DefectTQFT.SurgeryHQFT.OpenBook
open DefectTQFT.SurgeryHQFT.OpenBook.Cell (straightPoint toSpace)
open DefectTQFT.SurgeryHQFT.OpenBook.Stages (bookSchedule bookFlips)
open RibbonGraphB (spaceOrientation det3 contMDiff_stereoInv_ofCoords3
  preserves_stereoInv_ofCoords3)
open SurgeryHQFT (Filling SurgeryPresentation)

variable {X : Type v'} [TopologicalSpace X] {x : X} {k : Type w} [Field k] {G : Type w'} [Group G]
  {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
  {S : BraidedGCrossed k G C} {φ : FundamentalGroup.Concat X x ≃* G}

variable {n : ℕ}

/-- Away from the slots the turned disc is the open book of the empty word in space. -/
theorem binding_eq_sphereChart {q : ℂ} (hq : q ∈ pageInterior n)
    (hfar : ∀ i : Fin n, 1 / 10 < ‖q - i.val‖) (t : ℝ) :
    binding n (q, 2 * Real.pi * t) = CGP.sphereChart
      (Knot.coords3 (seamBook (n := n) [] (-t, q))) := by
  have hb := book_eq_stereoInv (w := ([] : List (Fin (n - 1) × Bool)))
    (pageInterior_subset_page n hq) hq.1 t
  rw [book, squeeze_of_far fun i => (hfar i).le] at hb
  rw [CGP.sphereChart_eq_stereoInv, Skein.ofCoords3_coords3]
  simpa [seamBook, seam, turn, turnInv] using hb

/-- The open book of the empty word in page and time coordinates is smooth and reverses space. -/
theorem contDiffAt_pageSpace {v : ℝ × ℝ × ℝ} (hv : straightPoint v ∈ pageInterior n) :
    ContDiffAt ℝ ∞
        (fun u => Knot.coords3 (seamBook (n := n) [] (-u.2.2, straightPoint u))) v ∧
      reversedSpace.PreservesAt (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℝ × ℝ) spaceOrientation)
        (fun u => Knot.coords3 (seamBook (n := n) [] (-u.2.2, straightPoint u))) v := by
  let A : (ℝ × ℝ × ℝ) →L[ℝ] ℝ × ℂ :=
    (-((ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)))).prod
      (Complex.equivRealProdCLM.symm.toContinuousLinearMap.comp
        ((ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).prod
          ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)))))
  have hA : ∀ u, A u = (-u.2.2, straightPoint u) := fun u =>
    Prod.ext rfl (Complex.ext (by simp [A, straightPoint]) (by simp [A, straightPoint]))
  have e : (fun u : ℝ × ℝ × ℝ => Knot.coords3 (seamBook (n := n) [] (-u.2.2, straightPoint u))) =
      fun u => Knot.coords3 (seamBook (n := n) [] (A u)) := funext fun u => by rw [hA]
  rw [e]
  have hAv : (A v).2 ∈ pageInterior n := by rwa [hA]
  have hS : ContDiffAt ℝ ∞ (seamBook (n := n) []) (A v) := contDiffAt_seamBook hAv
  refine ⟨Knot.coords3.contDiff.contDiffAt.comp v (hS.comp v A.contDiff.contDiffAt), ?_⟩
  set F' := fderiv ℝ (seamBook (n := n) []) (A v)
  have hD : HasFDerivAt (fun u => Knot.coords3 (seamBook (n := n) [] (A u)))
      (Knot.coords3.comp (F'.comp A)) v :=
    Knot.coords3.hasFDerivAt.comp v
      (((hS.differentiableAt (by simp)).hasFDerivAt).comp v A.hasFDerivAt)
  refine Manifold.Orientation.preservesAt_neg_left_iff.2
    (Manifold.Orientation.preservesAt_neg_of_det_mfderiv_neg rfl rfl
      (mfderiv_eq_fderiv.trans hD.fderiv) ?_)
  rw [det_eq_det3]
  set f : Fin 3 → EuclideanSpace ℝ (Fin 3) := fun i => F' (Manifold3.realComplexBasis i) with hf
  have hlin : ∀ (a : ℝ) (z : ℂ), F' (a, z) = a • f 0 + z.re • f 1 + z.im • f 2 := fun a z => by
    simp only [hf, ← map_smul, ← map_add, Manifold3.realComplexBasis_zero,
      Manifold3.realComplexBasis_one, Manifold3.realComplexBasis_two]
    refine congrArg F' (Prod.ext (by simp) (Complex.ext ?_ ?_)) <;> simp
  have hdet := det_seamBook_pos (w := ([] : List (Fin (n - 1) × Bool))) (x := A v) hAv
  rw [Module.Basis.det_apply, Matrix.det_fin_three] at hdet
  simp only [Module.Basis.toMatrix_apply, OrthonormalBasis.coe_toBasis_repr_apply,
    EuclideanSpace.basisFun_repr] at hdet
  simp only [ContinuousLinearMap.comp_apply, hA, hlin,
    straightPoint, det3, Knot.coords3_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  linarith

variable {P : Filling S φ} (Q : SurgeryPresentation P)

/-- **The turned disc followed by the surgery map is a chart that reverses space** read in page and
time coordinates, away from the slots and the link. -/
theorem eventually_contMDiffAt_binding {v : ℝ × ℝ × ℝ}
    (hv : straightPoint v ∈ pageInterior Q.slots)
    (hfar : ∀ i : Fin Q.slots, 1 / 10 < ‖straightPoint v - i.val‖)
    (hlink : binding Q.slots (straightPoint v, 2 * Real.pi * v.2.2) ∈ Q.link.toSphere.complement) :
    (∀ᶠ u in 𝓝 v, ContMDiffAt 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) ∞
      (fun u => Q.surgery (binding Q.slots (straightPoint u, 2 * Real.pi * u.2.2))) u) ∧
      reversedSpace.PreservesAt P.bare.orientation.toOrientation
        (fun u => Q.surgery (binding Q.slots (straightPoint u, 2 * Real.pi * u.2.2))) v := by
  obtain ⟨-, -, h, r, s, hemb, hsm, ⟨oU, hUY, hUM⟩, -⟩ := Q.isSurgeryMap
  set g : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ := fun u =>
    Knot.coords3 (seamBook (n := Q.slots) [] (-u.2.2, straightPoint u))
  have hst : Continuous straightPoint :=
    Complex.equivRealProdCLM.symm.continuous.comp
      (continuous_fst.prodMk (continuous_fst.comp continuous_snd))
  have hev : ∀ᶠ u in 𝓝 v, straightPoint u ∈ pageInterior Q.slots ∧
      CGP.sphereChart (g u) ∈ Q.link.toSphere.complement ∧
        binding Q.slots (straightPoint u, 2 * Real.pi * u.2.2) = CGP.sphereChart (g u) := by
    have h₂ : ∀ᶠ u in 𝓝 v, ∀ i : Fin Q.slots, 1 / 10 < ‖straightPoint u - i.val‖ :=
      eventually_all.2 fun i => continuousAt_const.eventually_lt
        (hst.continuousAt.sub continuousAt_const).norm (hfar i)
    have hc : Continuous fun u : ℝ × ℝ × ℝ =>
        binding Q.slots (straightPoint u, 2 * Real.pi * u.2.2) :=
      (continuous_binding Q.slots).comp (hst.prodMk (by fun_prop))
    filter_upwards [hst.continuousAt.eventually_mem ((isOpen_pageInterior Q.slots).mem_nhds hv), h₂,
      hc.continuousAt.eventually_mem (Q.link.toSphere.complement.isOpen.mem_nhds hlink)]
      with u hu₁ hu₂ hu₃
    exact ⟨hu₁, binding_eq_sphereChart hu₁ hu₂ _ ▸ hu₃, binding_eq_sphereChart hu₁ hu₂ _⟩
  have key : ∀ᶠ u in 𝓝 v, ContMDiffAt 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) ∞
      (fun u => Q.surgery (binding Q.slots (straightPoint u, 2 * Real.pi * u.2.2))) u ∧
      reversedSpace.PreservesAt P.bare.orientation.toOrientation
        (fun u => Q.surgery (binding Q.slots (straightPoint u, 2 * Real.pi * u.2.2))) u := by
    filter_upwards [hev.eventually_nhds] with u hu
    obtain ⟨hdom, hcompl, -⟩ := hu.self_of_nhds
    obtain ⟨hB, hBo⟩ := contDiffAt_pageSpace hdom
    set y : Q.link.toSphere.complement := ⟨_, hcompl⟩
    have hσ : ContMDiffAt (𝓡 3) (𝓡∂ (2 + 1)) ∞ Q.surgery (CGP.sphereChart (g u)) :=
      contMDiffAt_subtype_iff.1 (hsm y)
    have hσo : (Manifold.sphereOrientation 3).PreservesAt P.bare.orientation.toOrientation
        Q.surgery (CGP.sphereChart (g u)) :=
      (Manifold.Orientation.preserves_iff_forall_preservesAt.1 hUY y).of_comp_right
        (Manifold.Orientation.preserves_iff_forall_preservesAt.1 hUM y)
        (hσ.mdifferentiableAt (by simp))
        (contMDiff_subtype_val.mdifferentiable (n := ∞) (by simp) y)
    have hch : ContMDiff 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡 3) ∞ CGP.sphereChart := by
      rw [funext CGP.sphereChart_eq_stereoInv]
      exact contMDiff_stereoInv_ofCoords3
    have hcho : (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℝ × ℝ) spaceOrientation).PreservesAt
        (Manifold.sphereOrientation 3) CGP.sphereChart (g u) := by
      rw [funext CGP.sphereChart_eq_stereoInv]
      exact Manifold.Orientation.preserves_iff_forall_preservesAt.1
        preserves_stereoInv_ofCoords3 _
    have hF : ContMDiffAt 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡 3) ∞ (CGP.sphereChart ∘ g) u :=
      (hch _).comp u hB.contMDiffAt
    have hFo : reversedSpace.PreservesAt (Manifold.sphereOrientation 3) (CGP.sphereChart ∘ g) u :=
      hcho.comp hBo (hch.mdifferentiable (by simp) _)
        (hB.differentiableAt (by simp)).mdifferentiableAt
    have e : Q.surgery ∘ (CGP.sphereChart ∘ g) =ᶠ[𝓝 u]
        fun u => Q.surgery (binding Q.slots (straightPoint u, 2 * Real.pi * u.2.2)) :=
      hu.mono fun w hw => (congrArg Q.surgery hw.2.2).symm
    exact ⟨(hσ.comp (f := CGP.sphereChart ∘ g) u hF).congr_of_eventuallyEq e.symm,
      (Manifold.Orientation.PreservesAt.comp (f := CGP.sphereChart ∘ g) hσo hFo
        (hσ.mdifferentiableAt (by simp)) (hF.mdifferentiableAt (by simp))).congr_of_eventuallyEq e⟩
  exact ⟨key.mono fun _ hu => hu.1, key.self_of_nhds.2⟩

open FurtherProofs.HQFTComparison (ExteriorData)

/-- The exterior keeps inner points inside. -/
theorem isInteriorPoint_place (D : ExteriorData P) {z : D.cob.W}
    (hz : (𝓡∂ (2 + 1)).IsInteriorPoint z) : (𝓡∂ (2 + 1)).IsInteriorPoint (D.place z) := by
  by_contra h
  have hb : D.place z ∈ (𝓡∂ (2 + 1)).boundary P.bare.W := by
    rw [← ModelWithCorners.compl_interior]
    exact h
  rw [← P.bare.range_union] at hb
  rcases hb with ⟨a, -⟩ | ⟨m, e⟩
  · exact P.isEmpty₀.elim a
  · obtain ⟨m', rfl⟩ := D.toSurface.toDiffeomorph.surjective m
    have e' : z = D.cob.incl₁ m' :=
      D.isClosedEmbedding.injective (e.symm.trans (D.apply_incl₁ m').symm)
    exact disjoint_left.1 ((𝓡∂ (2 + 1)).disjoint_interior_boundary (M := D.cob.W)) hz
      (D.cob.range_union ▸ Or.inr ⟨m', e'.symm⟩)

/-- **A system on an exterior is oriented by one flip of the book**: near one inner point a
tetrahedron, carried to the manifold, is the turned disc over the moved quadrilateral of a flip,
followed by the surgery map, and has the sign of the flip; its time may be changed over the page
keeping the order. -/
theorem isOriented_exterior (D : ExteriorData P) [ConnectedSpace D.cob.W]
    {U : TetraSystem D.cob.W ((𝓡∂ (2 + 1)).boundary D.cob.W)} {u : Fin U.card}
    {i : Fin (bookFlips Q.word).length} (hpos : U.positive u = (bookFlips Q.word)[i.1].positive)
    {y : stdSimplex ℝ (Fin 4)} (hy : ∀ i, 0 < y i)
    {c : stdSimplex ℝ (Fin 4) → Icc (0 : ℝ) 1}
    (hc : ∀ z, proj (bookFlips Q.word)[i.1].order ((bookSchedule Q.word).ratios i) z ∈ innerSquare →
      ContinuousAt c z)
    (hmono : ∀ a b,
      proj (bookFlips Q.word)[i.1].order ((bookSchedule Q.word).ratios i) a ∈ innerSquare →
      proj (bookFlips Q.word)[i.1].order ((bookSchedule Q.word).ratios i) a =
        proj (bookFlips Q.word)[i.1].order ((bookSchedule Q.word).ratios i) b →
      level (bookFlips Q.word)[i.1].order a < level (bookFlips Q.word)[i.1].order b → c a < c b)
    (Sc : C(page Q.slots × Icc (0 : ℝ) 1, Icc (0 : ℝ) 1))
    (hSc : ∀ q, StrictMono fun t => Sc (q, t))
    (q : stdSimplex ℝ (Fin 4) → page Q.slots)
    (hq : ∀ z, q z = (bookSchedule Q.word).isotopy (c z, (bookSchedule Q.word).quad i
      (proj (bookFlips Q.word)[i.1].order ((bookSchedule Q.word).ratios i) z)))
    (hfar : ∀ m : Fin Q.slots, 1 / 10 < ‖(q y : ℂ) - m.val‖)
    (hlink : binding Q.slots ((q y : ℂ), 2 * Real.pi * Sc (q y, c y)) ∈
      Q.link.toSphere.complement)
    (h : ∀ᶠ z in 𝓝 y, D.place (U.cell u z) =
      Q.surgery (binding Q.slots ((q z : ℂ), 2 * Real.pi * Sc (q z, c z)))) :
    U.IsOriented D.cob.orientation.toOrientation := by
  set ρ := (bookFlips Q.word)[i.1].order
  set hr := bookSchedule Q.word
  set r := hr.ratios i
  obtain rfl : q = fun z => hr.isotopy (c z, hr.quad i (proj ρ r z)) := funext hq
  set Γ : stdSimplex ℝ (Fin 4) → ℝ × ℝ × ℝ :=
    fun z => toSpace (hr.isotopy (c z, hr.quad i (proj ρ r z)) : ℂ)
      (Sc (hr.isotopy (c z, hr.quad i (proj ρ r z)), c z)) with hΓdef
  set F : ℝ × ℝ × ℝ → P.bare.W :=
    fun v => Q.surgery (binding Q.slots (straightPoint v, 2 * Real.pi * v.2.2))
  have hvz : ∀ a t, straightPoint (toSpace a t) = a := fun _ _ => rfl
  have hv : straightPoint (Γ y) ∈ pageInterior Q.slots :=
    (hvz _ _).symm ▸ (hr.isFixedIsotopy_isotopy.mem_innerPage_iff _ _).2
      (hr.quad_mem i (proj_mem_innerSquare_of_pos hy))
  obtain ⟨hev, hFo⟩ := eventually_contMDiffAt_binding Q (v := Γ y) hv
    hfar hlink
  have hld := hFo.isLocalDiffeomorphAt BoundarylessManifold.isInteriorPoint hev
  obtain ⟨Φ, hΦ, hΦeq⟩ := hld
  obtain ⟨R, hR, hball⟩ := Metric.mem_nhds_iff.1 (inter_mem (Φ.open_source.mem_nhds hΦ) hev)
  -- space pressed into a closed ball about the point
  set ρb : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ :=
    fun v => Γ y + (R / 2 / max (R / 2) ‖v - Γ y‖) • (v - Γ y) with hρb
  have hmax : ∀ v, 0 < max (R / 2) ‖v - Γ y‖ := fun v => lt_max_of_lt_left (half_pos hR)
  have hρmem : ∀ v, ρb v ∈ Metric.ball (Γ y) R := fun v => by
    rw [Metric.mem_ball, dist_eq_norm, hρb, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg (div_nonneg (half_pos hR).le (hmax v).le), div_mul_eq_mul_div,
      div_lt_iff₀ (hmax v)]
    nlinarith [le_max_right (R / 2) ‖v - Γ y‖, hmax v, norm_nonneg (v - Γ y)]
  have hρid : ∀ v ∈ Metric.ball (Γ y) (R / 2), ρb v = v := fun v hv => by
    rw [Metric.mem_ball, dist_eq_norm] at hv
    simp only [hρb]
    rw [max_eq_left hv.le, div_self (half_pos hR).ne', one_smul, add_sub_cancel]
  have hρc : Continuous ρb := continuous_const.add ((continuous_const.div
    (continuous_const.max (continuous_id.sub continuous_const).norm) fun v => (hmax v).ne').smul
      (continuous_id.sub continuous_const))
  have hFc : Continuous fun v => F (ρb v) := continuous_iff_continuousAt.2 fun v =>
    ContinuousAt.comp' (hball (hρmem v)).2.continuousAt hρc.continuousAt
  let Fc : C(ℝ × ℝ × ℝ, P.bare.W) := ⟨fun v => F (ρb v), hFc⟩
  have hFeq : ⇑Fc =ᶠ[𝓝 (Γ y)] F :=
    mem_of_superset (Metric.ball_mem_nhds _ (half_pos hR)) fun v hv => congrArg F (hρid v hv)
  -- the small tetrahedron
  have hΓc : ContinuousAt Γ y := by
    have h₀ := (map_continuous hr.isotopy).continuousAt.comp
      ((hc y (proj_mem_innerSquare_of_pos hy)).prodMk
        ((hr.quad i).continuous.comp (continuous_proj ρ r)).continuousAt)
    have h₁ := continuous_subtype_val.continuousAt.comp h₀
    exact (Complex.continuous_re.continuousAt.comp h₁).prodMk
      ((Complex.continuous_im.continuousAt.comp h₁).prodMk
        (continuous_subtype_val.continuousAt.comp ((map_continuous Sc).continuousAt.comp
          (h₀.prodMk (hc y (proj_mem_innerSquare_of_pos hy))))))
  obtain ⟨r₀, hr₀, hV, f, hf, hflat⟩ := isLocalCycleAt_retimed hr i hy hc hmono Sc hSc
    (inter_mem h (hΓc.eventually_mem (Metric.ball_mem_nhds _ (half_pos hR))))
  have hfball : ∀ z, f z ∈ Metric.ball (Γ y) (R / 2) := fun z => hf z ▸ (hV z).2
  have hx' : (𝓡∂ (2 + 1)).IsInteriorPoint (Fc (Γ y)) := by
    rw [show Fc (Γ y) = F (Γ y) from hFeq.self_of_nhds]
    exact ((hFo.isLocalDiffeomorphAt BoundarylessManifold.isInteriorPoint
      hev).isInteriorPoint_iff (by simp)).1 BoundarylessManifold.isInteriorPoint
  have hpushed := hflat.push_of_mem RibbonGraphB.finrank_space Fc
    BoundarylessManifold.isInteriorPoint hx'
    (((hball (Metric.mem_ball_self hR)).2.mdifferentiableAt (by simp)).congr_of_eventuallyEq hFeq)
    (hFo.congr_of_eventuallyEq hFeq.symm) Metric.isOpen_ball (Metric.mem_ball_self (half_pos hR))
    (fun v hv e => Φ.injOn (hball (Metric.ball_subset_ball (by linarith) hv)).1
      (hball (Metric.mem_ball_self hR)).1 (by
        rw [← hΦeq (hball (Metric.ball_subset_ball (by linarith) hv)).1,
          ← hΦeq (hball (Metric.mem_ball_self hR)).1]
        change F (ρb v) = F (ρb (Γ y)) at e
        rwa [hρid v hv, hρid _ (Metric.mem_ball_self (half_pos hR))] at e))
    (single_mem_singularChainsIn_of_forall_mem _ (fun z => by
      rw [SingularSimplex.toMap_ofMap]
      exact hfball z) _)
  rw [singularChainPush_single_ofMap] at hpushed
  have hcomp : Fc.comp f = D.place.comp ((U.cell u).comp (shrink y r₀)) :=
    ContinuousMap.ext fun z => by
      show F (ρb (f z)) = _
      rw [hρid _ (hfball z), hf]
      exact (hV z).1.symm
  rw [hcomp, show Fc (Γ y) = D.place (U.cell u y) from
    hFeq.self_of_nhds.trans h.self_of_nhds.symm] at hpushed
  -- the point is inside
  have hint : (𝓡∂ (2 + 1)).IsInteriorPoint (U.cell u y) := by
    by_contra hb
    have hb' : U.cell u y ∈ (𝓡∂ (2 + 1)).boundary D.cob.W :=
      ModelWithCorners.compl_interior.subset hb
    have hp : DualModel.bary (∑ i, y i • DualModel.vertex i) = y :=
      DualModel.bary_combination _ (stdSimplex.sum_eq_one y)
    have hopen : ∑ i, y i • DualModel.vertex i ∈ DualModel.openTetrahedron := fun i => by
      rw [hp]
      exact hy i
    obtain ⟨j, -, hj⟩ := U.chart_mem_boundary (t := u) (.inl hopen) (by
      have hmem : DualModel.bary (∑ i, y i • DualModel.vertex i) ∈ stdSimplex ℝ (Fin 4) :=
        hp.symm ▸ y.2
      rw [U.chart_of_mem hmem,
        show (⟨_, hmem⟩ : stdSimplex ℝ (Fin 4)) = y from Subtype.ext hp]
      exact hb')
    have e := hopen j
    rw [hj, TetraSystem.bary_leg_one, Fin.insertNth_apply_same] at e
    exact lt_irrefl _ e
  obtain ⟨m, -, hm, hmd, hmo⟩ := D.orientation_eq (U.cell u y)
  refine isOriented_of_push D.place D.isClosedEmbedding.injective
    (fun z hz => isInteriorPoint_place D hz) hm (hmd.self_of_nhds.mdifferentiableAt (by simp)) hmo
    hint ?_
  have hrel := ((homologousRel_chain_cell U u hy).trans
    (homologousRel_shrink U u hy hr₀ _)).singularChainPush_compl D.isClosedEmbedding.injective
      (K := {U.cell u y})
  rw [image_singleton, singularChainPush_single_ofMap, hpos] at hrel
  exact hpushed.of_homologousRel hrel.symm

end FieldTheoryResults.CutOrientation

end
