/-
Contractible curves of surfaces with boundary bound discs.
-/
import Canon.Lemmas.Surface.ContractibleCurveDisc
import Canon.Lemmas.Surface.PlaneChartsCurve
import Canon.Lemmas.TopManifold.CollarDouble.Chart

/-!
# Contractible curves of surfaces with boundary

Epstein's theorem for a surface with boundary that need not have a countable basis: a simple
closed curve is null-homotopic exactly when it bounds a disc.  The curve may run along the
boundary.  With an open collar attached the surface has no boundary; there the curve bounds a
disc, and the disc does not enter the collar, where the height of its points would have a least
value on an open set.

## Main statements

* `Checks.boundsDisk_iff_isContractibleCurve`: the theorem of Epstein.
-/

open scoped Manifold
open Set Metric Topology TopologicalSpace Surface TopManifold

noncomputable section

namespace Checks

variable {S : Type*} [TopologicalSpace S]

/-- The surface with an open collar attached to its boundary: the points above the lowest level of
the double. -/
private def collared (S : Type*) [TopologicalSpace S] : Opens ↥(collarDouble (boundary 2 S)) :=
  ⟨CollarDouble.above _ (-1), CollarDouble.isOpen_above _ _⟩

/-- The surface with an open collar attached has charts in the plane. -/
private theorem exists_planeChart_collared [ChartedSpace (EuclideanHalfSpace 2) S]
    (z : collared S) : ∃ e : OpenPartialHomeomorph (collared S) ℂ, z ∈ e.source := by
  obtain ⟨Θ, hΘ⟩ := exists_chart_collarDouble (X := S) rfl
    (fun x => ⟨chartAt (EuclideanHalfSpace 2) x, mem_chart_source _ x⟩) z
  refine ⟨(Θ.subtypeRestr ⟨z⟩).trans
    Complex.orthonormalBasisOneI.repr.symm.toHomeomorph.toOpenPartialHomeomorph, ?_⟩
  simpa using hΘ

/-- A disc of the surface with an open collar attached lies in the surface if its boundary
does. -/
private theorem snd_eq_one [ChartedSpace (EuclideanHalfSpace 2) S]
    {f : closedBall (0 : ℂ) 1 → collared S} (hf : IsEmbedding f)
    (hfC : ∀ z : closedBall (0 : ℂ) 1, ‖(z : ℂ)‖ = 1 → (f z).1.1.2 = 1) (z : closedBall (0 : ℂ) 1) :
    (f z).1.1.2 = 1 := by
  have : CompactSpace (closedBall (0 : ℂ) 1) :=
    isCompact_iff_compactSpace.1 (isCompact_closedBall 0 1)
  have hc : Continuous fun z => (f z).1.1.2 := continuous_snd.comp
    (continuous_subtype_val.comp (continuous_subtype_val.comp hf.continuous))
  obtain ⟨m, -, hm⟩ := isCompact_univ.exists_isMinOn ⟨z, mem_univ z⟩ hc.continuousOn
  have hle : ∀ z, (f z).1.1.2 ≤ 1 := fun z => (abs_le.1 (abs_snd_le_one (f z).1.2)).2
  refine (hle z).antisymm (le_trans ?_ (hm (mem_univ z)))
  -- the least height is one
  by_contra! hlt
  set s := (f m).1.1.2 with hs
  have hs1 : -1 < s := (f m).2
  have hm1 : ‖(m : ℂ)‖ < 1 :=
    (mem_closedBall_zero_iff.1 m.2).lt_of_ne fun h => hlt.ne (hfC m h)
  have hopen : IsOpenMap fun z : ball (0 : ℂ) 1 => f ⟨z, ball_subset_closedBall z.2⟩ :=
    Brouwer.isOpenMap_of_continuous_of_injective rfl continuous_id Function.injective_id
      (fun p => ⟨(OpenPartialHomeomorph.refl ℂ).subtypeRestr (s := ⟨ball 0 1, isOpen_ball⟩) ⟨p⟩,
        by simp⟩) exists_planeChart_collared (hf.continuous.comp (by fun_prop))
      fun a b h => Subtype.ext (Subtype.mk.inj (hf.injective h))
  have hb : (f m).1.1.1 ∈ boundary 2 S := fst_mem_of_abs_snd_lt_one (f m).1.2 (abs_lt.2 ⟨hs1, hlt⟩)
  let Γ : ℝ → collared S := fun t => ⟨⟨((f m).1.1.1, max (min t s) ((s - 1) / 2)),
    Or.inr ⟨hb, abs_le.2 ⟨(by linarith : -1 ≤ (s - 1) / 2).trans (le_max_right _ _),
      max_le ((min_le_right _ _).trans hlt.le) (by linarith)⟩⟩⟩,
    (by linarith : -1 < (s - 1) / 2).trans_le (le_max_right _ _)⟩
  have hΓ : Continuous Γ := by fun_prop
  have hΓs : Γ s = f m := by
    refine Subtype.ext (Subtype.ext (Prod.ext rfl ?_))
    show max (min s s) ((s - 1) / 2) = s
    rw [min_self, max_eq_left (by linarith)]
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 (hopen.isOpen_range.preimage hΓ) s
    ⟨⟨m, mem_ball_zero_iff.2 hm1⟩, hΓs.symm⟩
  obtain ⟨w, hw⟩ := hball (show s - ε / 2 ∈ ball s ε by simp [abs_of_pos hε, hε])
  have h1 : s ≤ (Γ (s - ε / 2)).1.1.2 := hw ▸ hm (mem_univ _)
  rcases le_max_iff.1 h1 with h2 | h2
  · linarith [h2.trans (min_le_left _ _)]
  · linarith

/-- **A simple closed curve of a surface is contractible exactly when it bounds a disc.**  The
surface may have a boundary, along which the curve may run, and needs no countable basis. -/
theorem boundsDisk_iff_isContractibleCurve [T2Space S] [ChartedSpace (EuclideanHalfSpace 2) S]
    {C : Set S} : BoundsDisk C ↔ IsContractibleCurve C := by
  refine ⟨BoundsDisk.isContractibleCurve, fun ⟨g, hg, hgC, hnull⟩ => ?_⟩
  let j : C(S, collared S) := ⟨fun x => ⟨CollarDouble.top _ x,
    CollarDouble.top_mem_above _ (by norm_num) x⟩, (CollarDouble.continuous_top _).subtype_mk _⟩
  have hj : IsEmbedding j := .of_comp j.continuous
    (continuous_fst.comp (continuous_subtype_val.comp continuous_subtype_val)) IsEmbedding.id
  obtain ⟨f, hf, hfC⟩ := IsContractibleCurve.boundsDisk_of_hasPlaneCharts
    (exists_planeChart_collared (S := S)) ⟨j.comp g, hj.comp hg, rfl, hnull.comp_right j⟩
  refine boundsDisk_of_isEmbedding hj hf ?_ (hfC.trans (hgC ▸ range_comp j g))
  rintro _ ⟨z, rfl⟩
  refine ⟨(f z).1.1.1, Subtype.ext (Subtype.ext (Prod.ext rfl (snd_eq_one hf (fun w hw => ?_)
    z).symm))⟩
  obtain ⟨u, hu⟩ := hfC.le ⟨w, hw, rfl⟩
  exact hu ▸ rfl

end Checks
