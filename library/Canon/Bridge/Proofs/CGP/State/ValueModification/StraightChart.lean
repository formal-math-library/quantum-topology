/-
A chart of a cube about an inner point of a ribbon in which the graph is a vertical ribbon.
-/
import Canon.Bridge.Proofs.CGP.State.ValueModification.BigonLegs
import Canon.Bridge.Proofs.Skein.Ribbon.SpaceFrame
import Canon.Lemmas.RibbonGraph.SpaceFrame
import Canon.Lemmas.RibbonGraph.TransverseDisc
import Canon.Skein.Module.RibbonCoefficients

/-!
# A straight chart about a ribbon

About the middle of a ribbon of a drawn graph there is a positive chart of a neighbourhood of the
cube in which the graph is the vertical ribbon through the centre of the square, run upwards with
the direction of the ribbon and framed by the first coordinate vector.

## Main results

* `CGP.exists_straightBox`: the chart of space for a ribbon of a diagram.
* `CGP.exists_straightChart`: the chart for a ribbon of a drawing in a manifold.
-/

universe v u

open Set CategoryTheory MonoidalCategory Filter Metric RibbonGraphB RibbonDiagramB
open scoped Manifold ContDiff Topology

noncomputable section

namespace CGP

set_option quotPrecheck false

/-- The closed unit cube. -/
local notation "cube" => ({q : ℝ × ℝ × ℝ | (q.1 ∈ Set.Icc (0 : ℝ) 1 ∧
  q.2.1 ∈ Set.Icc (0 : ℝ) 1) ∧ q.2.2 ∈ Set.Icc (0 : ℝ) 1} : Set (ℝ × ℝ × ℝ))

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

/-- Space mapped about the middle of a ribbon of a diagram: a map, injective and positive near the
origin and with values near the diagram there, that runs on the third axis along the ribbon and
carries on it the third vector to the velocity in the direction of the ribbon and the first to the
framing. -/
private theorem exists_ribbonMap {A B : Boundary C} (D : Diagram A B) (ρ : Fin D.graph.ribbons)
    {U : Set (ℝ × ℝ × ℝ)} (hU : IsOpen U) (hsub : D.support ⊆ U) :
    ∃ (F : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ) (R : ℝ), 0 < R ∧ ContDiff ℝ ∞ F ∧
      F 0 = D.strand ρ (1 / 2) ∧ InjOn F (ball 0 R) ∧
      (∀ q ∈ ball (0 : ℝ × ℝ × ℝ) R,
        0 < det3 (fderiv ℝ F q (1, 0, 0)) (fderiv ℝ F q (0, 1, 0)) (fderiv ℝ F q (0, 0, 1)) ∧
          F q ∈ U) ∧
      ∀ w : ℝ, F (0, 0, w) = D.strand ρ (1 / 2 + outward (D.graph.dir ρ) * w) ∧
        fderiv ℝ F (0, 0, w) (0, 0, 1) = outward (D.graph.dir ρ) •
          deriv (D.strand ρ) (1 / 2 + outward (D.graph.dir ρ) * w) ∧
        fderiv ℝ F (0, 0, w) (1, 0, 0) =
          D.framing ρ (1 / 2 + outward (D.graph.dir ρ) * w) := by
  set o : ℝ := outward (D.graph.dir ρ)
  have hoo : o * o = 1 := by simp only [o]; cases D.graph.dir ρ <;> simp [outward]
  set γ := D.strand ρ
  set ν := D.framing ρ
  have hγ : ContDiff ℝ ∞ γ := D.strand_contDiff ρ
  have hν : ContDiff ℝ ∞ ν := D.framing_contDiff ρ
  have hh : (1 / 2 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  set T := o • deriv γ (1 / 2)
  set m := o • TangleB.cross (deriv γ (1 / 2)) (ν (1 / 2))
  have hdet : 0 < det3 (ν (1 / 2)) m T := by
    have e : det3 (ν (1 / 2)) m T = o * o * TangleB.dotL (TangleB.cross (deriv γ (1 / 2))
        (ν (1 / 2))) (TangleB.cross (deriv γ (1 / 2)) (ν (1 / 2))) := by
      simp only [m, T, det3, TangleB.dotL_apply, TangleB.cross, Prod.smul_fst, Prod.smul_snd,
        smul_eq_mul]
      ring
    rw [e, hoo, one_mul]
    exact TangleB.dotL_cross_self_pos (D.framing_independent ρ (1 / 2) hh)
  -- the map about the middle of the ribbon
  set a : ℝ × ℝ × ℝ → ℝ := fun q => 1 / 2 + o * q.2.2
  set F : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ := fun q => γ (a q) + q.1 • ν (a q) + q.2.1 • m
  have ha : ContDiff ℝ ∞ a :=
    contDiff_const.add (contDiff_const.mul (contDiff_snd.comp contDiff_snd))
  have hF : ContDiff ℝ ∞ F := ((hγ.comp ha).add (contDiff_fst.smul (hν.comp ha))).add
    ((contDiff_fst.comp contDiff_snd).smul contDiff_const)
  have hFd : ∀ q, HasFDerivAt F (RibbonGraphB.frameMap (ν (a q)) m
      (o • deriv γ (a q) + q.1 • o • deriv ν (a q))) q := by
    intro q
    set p3 : ℝ × ℝ × ℝ →L[ℝ] ℝ :=
      (ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))
    have hda : HasFDerivAt a (o • p3) q := (p3.hasFDerivAt.const_mul o).const_add (1 / 2)
    have h1 : HasFDerivAt (fun q => γ (a q))
        ((ContinuousLinearMap.toSpanSingleton ℝ (deriv γ (a q))).comp (o • p3)) q :=
      ((hγ.differentiable (by simp) (a q)).hasDerivAt.hasFDerivAt).comp q hda
    have h2 : HasFDerivAt (fun q => ν (a q))
        ((ContinuousLinearMap.toSpanSingleton ℝ (deriv ν (a q))).comp (o • p3)) q :=
      ((hν.differentiable (by simp) (a q)).hasDerivAt.hasFDerivAt).comp q hda
    have h := (h1.fun_add ((hasFDerivAt_fst (p := q)).fun_smul h2)).fun_add
      (((ContinuousLinearMap.fst ℝ ℝ ℝ).comp
        (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))).hasFDerivAt (x := q) |>.smul_const m)
    refine h.congr_fderiv (ContinuousLinearMap.ext fun v => ?_)
    simp [RibbonGraphB.frameMap_apply, p3, smul_smul, smul_add]
    module
  have hF0 : fderiv ℝ F 0 = RibbonGraphB.frameMap (ν (1 / 2)) m T := by
    rw [(hFd 0).fderiv]
    simp [a, T]
  -- injective, positive and in the neighbourhood
  have hbij : Function.Bijective (fderiv ℝ F 0) := by
    have hi : Function.Injective (fderiv ℝ F 0) := by
      rw [hF0]
      exact injective_of_det3_pos _ (by rwa [det3_frameMap])
    exact ⟨hi, (LinearMap.injective_iff_surjective (f := (fderiv ℝ F 0).toLinearMap)).1 hi⟩
  set L := (LinearEquiv.ofBijective (fderiv ℝ F 0).toLinearMap hbij).toContinuousLinearEquiv
  have hstrict : HasStrictFDerivAt F (L : ℝ × ℝ × ℝ →L[ℝ] ℝ × ℝ × ℝ) 0 :=
    (hF.contDiffAt.hasStrictFDerivAt (by simp)).congr_fderiv
      (ContinuousLinearMap.ext fun _ => rfl)
  set H := hstrict.toOpenPartialHomeomorph F
  have hpos : ∀ᶠ q in 𝓝 (0 : ℝ × ℝ × ℝ),
      0 < det3 (fderiv ℝ F q (1, 0, 0)) (fderiv ℝ F q (0, 1, 0)) (fderiv ℝ F q (0, 0, 1)) := by
    have hc : ∀ v, Continuous fun q => fderiv ℝ F q v := fun v =>
      (hF.continuous_fderiv (by simp)).clm_apply continuous_const
    refine (Continuous.continuousAt ?_).eventually_const_lt ?_
    · simp only [det3]
      have h1 := hc (1, 0, 0)
      have h2 := hc (0, 1, 0)
      have h3 := hc (0, 0, 1)
      fun_prop
    · rw [hF0, det3_frameMap]
      exact hdet
  have hF00 : F 0 = γ (1 / 2) := by simp [F, a]
  have hmid : γ (1 / 2) ∈ D.support := .inl (mem_iUnion.2 ⟨ρ, 1 / 2, hh, rfl⟩)
  have hUmem : F ⁻¹' U ∈ 𝓝 (0 : ℝ × ℝ × ℝ) :=
    hF.continuous.continuousAt.preimage_mem_nhds (hU.mem_nhds (hF00.symm ▸ hsub hmid))
  obtain ⟨R, hR, hball⟩ := Metric.mem_nhds_iff.1
    (inter_mem (H.open_source.mem_nhds hstrict.mem_toOpenPartialHomeomorph_source)
      (inter_mem hpos hUmem))
  have hinj : InjOn F (ball 0 R) := H.injOn.mono fun q hq => (hball hq).1
  refine ⟨F, R, hR, hF, hF00, hinj,
    fun q hq => ⟨(hball hq).2.1, (hball hq).2.2⟩, fun w => ⟨?_, ?_, ?_⟩⟩
  · simp [F, a]
  · rw [(hFd _).fderiv, RibbonGraphB.frameMap_apply]
    simp [a]
  · rw [(hFd _).fderiv, RibbonGraphB.frameMap_apply]
    simp [a]

/-- About the middle of a ribbon of a diagram there is a positive map of a neighbourhood of the
cube into a given neighbourhood of the diagram that meets the diagram only in this ribbon, along
the vertical line through the centre, where it carries the vertical vector to a positive multiple
of the velocity in the direction of the ribbon and the first vector to one of the framing. -/
theorem exists_straightBox {A B : Boundary C} (D : Diagram A B) (ρ : Fin D.graph.ribbons)
    {U : Set (ℝ × ℝ × ℝ)} (hU : IsOpen U) (hsub : D.support ⊆ U) :
    ∃ (N : Set (ℝ × ℝ × ℝ)) (Ψ : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ) (s : ℝ → ℝ) (η : ℝ), 0 < η ∧
      IsOpen N ∧ cube ⊆ N ∧ ContDiff ℝ ∞ Ψ ∧ InjOn Ψ N ∧ MapsTo Ψ N U ∧
      (∀ q ∈ N, (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℝ × ℝ) spaceOrientation).PreservesAt
        (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℝ × ℝ) spaceOrientation) Ψ q) ∧
      (∀ t : ℝ, Ψ (1 / 2, 1 / 2, t) = D.strand ρ (s t) ∧
        fderiv ℝ Ψ (1 / 2, 1 / 2, t) (0, 0, 1) =
          (η * outward (D.graph.dir ρ)) • deriv (D.strand ρ) (s t) ∧
        fderiv ℝ Ψ (1 / 2, 1 / 2, t) (1, 0, 0) = η • D.framing ρ (s t)) ∧
      (∀ t ∈ Icc (0 : ℝ) 1, s t ∈ Icc (0 : ℝ) 1) ∧
      (∀ r, ∀ u ∈ Icc (0 : ℝ) 1, ∀ q ∈ N, D.strand r u = Ψ q →
        r = ρ ∧ q.1 = 1 / 2 ∧ q.2.1 = 1 / 2 ∧ u = s q.2.2) ∧
      ∀ c, Disjoint (Ψ '' N) (D.plaque c '' unitSquare) := by
  set o : ℝ := outward (D.graph.dir ρ)
  have hoo : o * o = 1 := by simp only [o]; cases D.graph.dir ρ <;> simp [outward]
  have ho1 : |o| = 1 := by simp only [o]; cases D.graph.dir ρ <;> simp [outward]
  set γ := D.strand ρ
  set ν := D.framing ρ
  have hγ : ContDiff ℝ ∞ γ := D.strand_contDiff ρ
  have hh : (1 / 2 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  obtain ⟨F, R, hR, hF, hF00, hinj, hball, hline⟩ := exists_ribbonMap D ρ hU hsub
  -- the rest of the diagram
  set δ : ℝ := min R (1 / 2)
  have hδ : 0 < δ := lt_min hR (by norm_num)
  set K : Set (ℝ × ℝ × ℝ) := γ '' (Icc 0 1 \ Ioo (1 / 2 - δ) (1 / 2 + δ)) ∪
    ((⋃ r : {r : Fin D.graph.ribbons // r ≠ ρ}, D.strand r '' Icc 0 1) ∪
      ⋃ c, D.plaque c '' unitSquare)
  have hKc : IsCompact K := by
    have h1 : IsCompact (γ '' (Icc 0 1 \ Ioo (1 / 2 - δ) (1 / 2 + δ))) :=
      (isCompact_Icc.diff isOpen_Ioo).image hγ.continuous
    have h2 : IsCompact (⋃ r : {r : Fin D.graph.ribbons // r ≠ ρ}, D.strand r '' Icc 0 1) :=
      isCompact_iUnion fun r => isCompact_Icc.image (D.strand_contDiff r.1).continuous
    have h3 : IsCompact (⋃ c, D.plaque c '' unitSquare) := isCompact_iUnion fun c =>
      (isCompact_Icc.prod isCompact_Icc).image (D.plaque_contDiff c).continuous
    exact h1.union (h2.union h3)
  have hpK : F 0 ∉ K := by
    rw [hF00]
    rintro (⟨u, ⟨hu, hu'⟩, he⟩ | h | h)
    · rcases (D.strand_injective ρ ρ u (1 / 2) hu hh he).2 with h | h
      · exact hu' (h ▸ ⟨by linarith, by linarith⟩)
      · have h2 : |u - 1 / 2| ≤ 1 / 2 := abs_le.2 ⟨by linarith [hu.1], by linarith [hu.2]⟩
        rw [h.2] at h2
        norm_num at h2
    · obtain ⟨r, u, hu, he⟩ := mem_iUnion.1 h
      exact r.2 (D.strand_injective r ρ u (1 / 2) hu hh he).1
    · obtain ⟨c, q, hq, he⟩ := mem_iUnion.1 h
      obtain ⟨e, top, -, he', -⟩ := D.strand_plaque ρ c (1 / 2) q hh hq he.symm
      cases e <;> simp [level] at he'
  obtain ⟨R', hR', hball'⟩ := Metric.mem_nhds_iff.1
    (hF.continuous.continuousAt.preimage_mem_nhds (hKc.isClosed.isOpen_compl.mem_nhds hpK))
  set η : ℝ := min δ R'
  have hη : 0 < η := lt_min hδ hR'
  have hηδ : η ≤ δ := min_le_left _ _
  have hηR : η ≤ R := hηδ.trans (min_le_left _ _)
  set z₀ : ℝ × ℝ × ℝ := (1 / 2, 1 / 2, 1 / 2)
  set g : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ := fun q => η • (q - z₀)
  have hg : ContDiff ℝ ∞ g := (contDiff_id.sub contDiff_const).const_smul η
  have hgball : ∀ q ∈ ball z₀ 1, g q ∈ ball (0 : ℝ × ℝ × ℝ) η := fun q hq => by
    rw [mem_ball_zero_iff, norm_smul, Real.norm_eq_abs, abs_of_pos hη]
    rw [mem_ball_iff_norm] at hq
    exact mul_lt_of_lt_one_right hη hq
  have hgd : ∀ q, HasFDerivAt g (η • ContinuousLinearMap.id ℝ (ℝ × ℝ × ℝ)) q := fun q =>
    ((hasFDerivAt_id q).sub_const z₀).const_smul η
  have hgF : ∀ q v, fderiv ℝ (F ∘ g) q v = η • fderiv ℝ F (g q) v := fun q v => by
    rw [(((hF.differentiable (by simp) (g q)).hasFDerivAt).comp q (hgd q)).fderiv]
    exact (fderiv ℝ F (g q)).map_smul η v
  have hax : ∀ t : ℝ, g (1 / 2, 1 / 2, t) = (0, 0, η * (t - 1 / 2)) := fun t => by
    simp [g, z₀]
  refine ⟨ball z₀ 1, F ∘ g, fun t => 1 / 2 + o * (η * (t - 1 / 2)), η, hη, isOpen_ball,
    fun q hq => ?_, hF.comp hg, fun q hq q' hq' h => ?_, fun q hq => ?_, fun q hq => ?_,
    fun t => ⟨?_, ?_, ?_⟩, fun t ht => ?_, fun r u hu q hq he => ?_, fun c => ?_⟩
  · obtain ⟨⟨h1, h2⟩, h3⟩ := hq
    simp only [mem_Icc] at h1 h2 h3
    simp only [z₀, mem_ball, Prod.dist_eq, Real.dist_eq, max_lt_iff, abs_lt]
    exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩, by linarith, by linarith⟩
  · have e := hinj (ball_subset_ball hηR (hgball q hq)) (ball_subset_ball hηR (hgball q' hq')) h
    simpa [g, hη.ne'] using e
  · exact (hball _ (ball_subset_ball hηR (hgball q hq))).2
  · refine preservesAt_space_of_det3_pos ?_
    rw [hgF, hgF, hgF, det3_smul_smul_smul]
    exact mul_pos (pow_pos hη 3) (hball _ (ball_subset_ball hηR (hgball q hq))).1
  · show F (g _) = _
    rw [hax]
    exact (hline _).1
  · rw [hgF, hax, (hline _).2.1, smul_smul]
  · rw [hgF, hax, (hline _).2.2]
  · have h1 : |η * (t - 1 / 2)| ≤ 1 / 2 * 1 := by
      rw [abs_mul, abs_of_pos hη]
      exact mul_le_mul (hηδ.trans (min_le_right _ _))
        (abs_le.2 ⟨by linarith [ht.1], by linarith [ht.2]⟩) (abs_nonneg _) (by norm_num)
    have h2 : |o * (η * (t - 1 / 2))| ≤ 1 / 2 := by
      rw [abs_mul, ho1, one_mul]
      linarith
    exact ⟨by linarith [(abs_le.1 h2).1], by linarith [(abs_le.1 h2).2]⟩
  · have hnK : F (g q) ∉ K := hball' (ball_subset_ball (min_le_right _ _) (hgball q hq))
    have hrρ : r = ρ := by
      by_contra hr
      exact hnK (.inr (.inl (mem_iUnion.2 ⟨⟨r, hr⟩, u, hu, he⟩)))
    subst hrρ
    have huI : u ∈ Ioo (1 / 2 - δ) (1 / 2 + δ) := by
      by_contra h
      exact hnK (.inl ⟨u, ⟨hu, h⟩, he⟩)
    set w : ℝ := o * (u - 1 / 2)
    have hw : 1 / 2 + o * w = u := by
      show 1 / 2 + o * (o * (u - 1 / 2)) = u
      rw [← mul_assoc, hoo]
      ring
    have hwb : ((0, 0, w) : ℝ × ℝ × ℝ) ∈ ball (0 : ℝ × ℝ × ℝ) R := by
      have : |w| < R := by
        rw [abs_mul, ho1, one_mul]
        exact (show |u - 1 / 2| < δ from
          abs_lt.2 ⟨by linarith [huI.1], by linarith [huI.2]⟩).trans_le (min_le_left _ _)
      simpa [Prod.norm_def, hR] using this
    have e : g q = (0, 0, w) := hinj (ball_subset_ball hηR (hgball q hq)) hwb <| by
      rw [show F (g q) = γ u from he.symm, (hline w).1, hw]
    have e1 : η * (q.1 - 1 / 2) = 0 := congrArg Prod.fst e
    have e2 : η * (q.2.1 - 1 / 2) = 0 := congrArg (fun z => z.2.1) e
    have e3 : η * (q.2.2 - 1 / 2) = w := congrArg (fun z => z.2.2) e
    refine ⟨rfl, ?_, ?_, ?_⟩
    · simpa [sub_eq_zero, hη.ne'] using e1
    · simpa [sub_eq_zero, hη.ne'] using e2
    · show u = 1 / 2 + o * (η * (q.2.2 - 1 / 2))
      rw [e3, ← mul_assoc, hoo]
      ring
  · refine disjoint_left.2 ?_
    rintro _ ⟨q, hq, rfl⟩ h
    exact hball' (ball_subset_ball (min_le_right _ _) (hgball q hq))
      (.inr (.inr (mem_iUnion.2 ⟨c, h⟩)))

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M}

/-- **A straight chart about a ribbon.** About the middle of a ribbon of a drawn graph there is a
positive chart of a neighbourhood of the cube in which the graph is exactly the vertical ribbon
of the colour of this ribbon, directed upwards. -/
theorem exists_straightChart (P : RibbonGraphB.InManifold.Drawing C o)
    (ρ : Fin P.diagram.graph.ribbons) :
    ∃ ψ : RibbonSkein.OtherBridge.SpaceChart o, cube ⊆ ψ.nhd ∧
      RibbonGraphB.ManifoldFigure.part P.graph.figure (ψ.chart '' cube) =
        RibbonGraphB.Figure.image (𝓡 3) ψ.chart (RibbonDiagramB.id
          (FreeMonoidalCategory.of (P.diagram.colouring.ribbon ρ, true))).figure := by
  obtain ⟨N, Ψ, s, η, hη, hN, hcube, hΨ, hinj, hmaps, hpres, hax, hs, hmeet, hplaque⟩ :=
    exists_straightBox P.diagram ρ P.isOpen_nhd P.support_subset_nhd
  have hΨm : ContMDiff 𝓘(ℝ, ℝ × ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ × ℝ) ∞ Ψ := hΨ.contMDiff
  have hchart : ∀ q ∈ N, MDifferentiableAt 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡 3) P.chart (Ψ q) := fun q hq =>
    (P.contMDiffOn_chart.contMDiffAt (P.isOpen_nhd.mem_nhds (hmaps hq))).mdifferentiableAt
      (by simp)
  have hd : ∀ q ∈ N, ∀ v, mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡 3) (P.chart ∘ Ψ) q v =
      mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡 3) P.chart (Ψ q) (fderiv ℝ Ψ q v) := fun q hq v => by
    rw [mfderiv_comp q (hchart q hq) (hΨm.mdifferentiable (by simp) q), mfderiv_eq_fderiv]
    rfl
  refine ⟨⟨N, P.chart ∘ Ψ, hN, P.contMDiffOn_chart.comp hΨm.contMDiffOn hmaps,
    fun q hq q' hq' h => hinj hq hq' (P.injOn_chart (hmaps hq) (hmaps hq') h), fun q hq =>
      (P.preservesAt_chart _ (hmaps hq)).comp (hpres q hq) (hchart q hq)
        (hΨm.mdifferentiable (by simp) q)⟩, hcube, ?_⟩
  rw [ModelBox.figure_id_of_true]
  set X := P.diagram.colouring.ribbon ρ
  set o' : ℝ := outward (P.diagram.graph.dir ρ)
  have hoo : o' * o' = 1 := by simp only [o']; cases P.diagram.graph.dir ρ <;> simp [outward]
  have hpt : ∀ r, ∀ u ∈ Icc (0 : ℝ) 1, P.diagram.strand r u ∈ P.nhd := fun r u hu =>
    P.support_subset_nhd (.inl (mem_iUnion.2 ⟨r, u, hu, rfl⟩))
  -- the vertical vector and the first vector, carried to the ribbon
  have hvec : ∀ t : ℝ, ∀ x b c : ℝ,
      fderiv ℝ Ψ (1 / 2, 1 / 2, t) (x • ((0 : ℝ), (0 : ℝ), (1 : ℝ))) =
        (x * η * o') • deriv (P.diagram.strand ρ) (s t) ∧
      fderiv ℝ Ψ (1 / 2, 1 / 2, t)
          (b • ((1 : ℝ), (0 : ℝ), (0 : ℝ)) + c • ((0 : ℝ), (0 : ℝ), (1 : ℝ))) =
        (b * η) • P.diagram.framing ρ (s t) +
          (c * η * o') • deriv (P.diagram.strand ρ) (s t) := fun t x b c => by
    simp only [map_add, map_smul, (hax t).2.1, (hax t).2.2, smul_smul, mul_assoc, o',
      and_self]
  have hleg : ModelBox.legRibbons X 0 (Icc 0 1) = {z | ∃ t ∈ Icc (0 : ℝ) 1, ∃ x > (0 : ℝ),
      ∃ b > (0 : ℝ), ∃ c : ℝ, z = (((1 / 2 : ℝ), (1 / 2 : ℝ), t), x • ((0 : ℝ), (0 : ℝ), (1 : ℝ)),
        b • ((1 : ℝ), (0 : ℝ), (0 : ℝ)) + c • ((0 : ℝ), (0 : ℝ), (1 : ℝ)), X)} := by
    simp [ModelBox.legRibbons]
  rw [hleg]
  -- a point of the vertical ribbon, carried to the manifold
  let read : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × C →
      Σ x : M, TangentSpace (𝓡 3) x × TangentSpace (𝓡 3) x × C := fun z =>
    ⟨P.chart z.1, mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡 3) P.chart z.1 z.2.1,
      mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡 3) P.chart z.1 z.2.2.1, z.2.2.2⟩
  have hmap : ∀ t : ℝ, ((1 / 2 : ℝ), (1 / 2 : ℝ), t) ∈ cube → ∀ x b c : ℝ,
      (⟨(P.chart ∘ Ψ) (1 / 2, 1 / 2, t),
        mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡 3) (P.chart ∘ Ψ) (1 / 2, 1 / 2, t)
          (x • ((0 : ℝ), (0 : ℝ), (1 : ℝ))),
        mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡 3) (P.chart ∘ Ψ) (1 / 2, 1 / 2, t)
          (b • ((1 : ℝ), (0 : ℝ), (0 : ℝ)) + c • ((0 : ℝ), (0 : ℝ), (1 : ℝ))), X⟩ :
        Σ x : M, TangentSpace (𝓡 3) x × TangentSpace (𝓡 3) x × C) =
      read (P.diagram.strand ρ (s t), (x * η * o') • deriv (P.diagram.strand ρ) (s t),
        (b * η) • P.diagram.framing ρ (s t) + (c * η * o') • deriv (P.diagram.strand ρ) (s t),
        X) := fun t hq x b c => by
    have e : (Ψ (1 / 2, 1 / 2, t),
        fderiv ℝ Ψ (1 / 2, 1 / 2, t) (x • ((0 : ℝ), (0 : ℝ), (1 : ℝ))),
        fderiv ℝ Ψ (1 / 2, 1 / 2, t)
          (b • ((1 : ℝ), (0 : ℝ), (0 : ℝ)) + c • ((0 : ℝ), (0 : ℝ), (1 : ℝ))), X) =
      (P.diagram.strand ρ (s t), (x * η * o') • deriv (P.diagram.strand ρ) (s t),
        (b * η) • P.diagram.framing ρ (s t) + (c * η * o') • deriv (P.diagram.strand ρ) (s t),
        X) := by
      rw [(hax t).1, (hvec t x b c).1, (hvec t x b c).2]
    refine Eq.trans ?_ (congrArg read e)
    exact congrArg (Sigma.mk ((P.chart ∘ Ψ) (1 / 2, 1 / 2, t)))
      (Prod.ext (hd _ (hcube hq) _) (Prod.ext (hd _ (hcube hq) _) rfl))
  refine Prod.ext (Set.ext fun z => ⟨?_, ?_⟩) (Set.ext fun w => ⟨?_, ?_⟩)
  · rintro ⟨⟨z', ⟨r, u, hu, x, hx, b, hb, c, rfl⟩, rfl⟩, q, hq, hqz⟩
    have he : P.diagram.strand r u = Ψ q :=
      P.injOn_chart (hpt r u hu) (hmaps (hcube hq)) hqz.symm
    obtain ⟨rfl, h1, h2, rfl⟩ := hmeet r u hu q (hcube hq) he
    obtain ⟨q1, q2, t⟩ := q
    obtain ⟨rfl, rfl⟩ : q1 = 1 / 2 ∧ q2 = 1 / 2 := ⟨h1, h2⟩
    refine ⟨((1 / 2, 1 / 2, t), (x / η) • ((0 : ℝ), (0 : ℝ), (1 : ℝ)),
      (b / η) • ((1 : ℝ), (0 : ℝ), (0 : ℝ)) + (c * o' / η) • ((0 : ℝ), (0 : ℝ), (1 : ℝ)), X),
      ⟨t, hq.2, x / η, div_pos hx hη, b / η, div_pos hb hη, c * o' / η, rfl⟩, ?_⟩
    refine (hmap t hq (x / η) (b / η) (c * o' / η)).trans (congrArg read ?_)
    have hηη : ∀ k : ℝ, k / η * η = k := fun k => div_mul_cancel₀ k hη.ne'
    simp only [hηη, mul_assoc c o' o', hoo, mul_one]
    rfl
  · rintro ⟨z', ⟨t, ht, x, hx, b, hb, c, rfl⟩, rfl⟩
    have hq : ((1 / 2 : ℝ), (1 / 2 : ℝ), t) ∈ cube :=
      ⟨⟨⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩, ht⟩
    exact ⟨⟨(P.diagram.strand ρ (s t), (x * η * o') • deriv (P.diagram.strand ρ) (s t),
        (b * η) • P.diagram.framing ρ (s t) + (c * η * o') • deriv (P.diagram.strand ρ) (s t), X),
      ⟨ρ, s t, hs t ht, x * η, mul_pos hx hη, b * η, mul_pos hb hη, c * η * o', rfl⟩,
      (hmap t hq x b c).symm⟩, _, hq, rfl⟩
  · rintro ⟨⟨w₀, ⟨k, rfl⟩, -, hsame⟩, y, hy, q, hq, hqy⟩
    rw [hsame.range_eq] at hy
    obtain ⟨q', rfl⟩ := hy
    exact absurd ⟨q', q'.2, (P.injOn_chart (hmaps (hcube hq))
        (P.support_subset_nhd (.inr (mem_iUnion.2 ⟨k, q', q'.2, rfl⟩))) hqy).symm⟩
      (disjoint_left.1 (hplaque k) (mem_image_of_mem Ψ (hcube hq)))
  · rintro ⟨w₀, hw₀, -⟩
    exact absurd hw₀ (notMem_empty w₀)

end CGP
