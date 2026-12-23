/-
A compact three-manifold with boundary as a retract of a closed one.
-/
import Canon.Other.Proofs.Lemmas.Manifold.Double.Existence

/-!
# The first copy in the double

A compact oriented three-manifold with boundary is a retract of a closed one, its double, by a map
that is smooth on the interior, where its differential is bijective and preserves orientation.

## Main results

* `FarFloer.Sutured.TautFlow.exists_retract_closed`
-/

noncomputable section

open Set Filter Module Topology
open scoped Manifold ContDiff

open Canon

namespace FarFloer.Sutured.TautFlow

variable {M : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M]
  [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M]

open SquareRootGraph in
/-- A compact oriented three-manifold with boundary embeds in a closed one as a retract, smoothly
and orientation preservingly on the interior, openly there; the closed one is connected when the
manifold is and has boundary. -/
theorem exists_retract_closed (o : ManifoldOrientation (𝓡∂ 3) M) :
    ∃ (D : ClosedOrientedManifold 3) (j : M → D.carrier) (r : D.carrier → M),
      IsClosedEmbedding j ∧ Continuous r ∧ (∀ x, r (j x) = x) ∧
      IsOpen (j '' (𝓡∂ 3).interior M) ∧
      (∀ x, (𝓡∂ 3).IsInteriorPoint x →
        ContMDiffAt (𝓡∂ 3) (𝓡 3) ∞ j x ∧ PreservesOrientationAt o D.orientation j x) ∧
      (ConnectedSpace M → ((𝓡∂ 3).boundary M).Nonempty → ConnectedSpace D.carrier) := by
  have : SecondCountableTopology (EuclideanHalfSpace 3) :=
    inferInstanceAs (SecondCountableTopology (Subtype _))
  have : SecondCountableTopology M :=
    ChartedSpace.secondCountable_of_sigmaCompact (EuclideanHalfSpace 3) M
  obtain ⟨τ, hτ, hτ0, hτd⟩ := exists_boundaryFunction (M := M)
  choose Ψ hΨs hΨ using fun z => exists_isSheetChart (o := o) hτ hτ0 hτd z
  let : ChartedSpace (EuclideanSpace ℝ (Fin 3)) (SquareRootGraph τ) :=
    { atlas := range Ψ
      chartAt := Ψ
      mem_chart_source := hΨs
      chart_mem_atlas := mem_range_self }
  have hat : ∀ Φ ∈ atlas (EuclideanSpace ℝ (Fin 3)) (SquareRootGraph τ), IsSheetChart o Φ := by
    rintro _ ⟨z, rfl⟩
    exact hΨ z
  obtain ⟨hman, oD, hoD⟩ := exists_orientation hτ hτ0 hat
  have hc : ∀ s, Continuous (sheet τ s) := continuous_sheet hτ.continuous
  have hun : range (sheet τ true) ∪ range (sheet τ false) = univ := by
    refine eq_univ_of_forall fun z => ?_
    rcases le_total 0 z.1.2 with h | h
    · exact .inl ⟨_, (sheet_fst_eq z).1 h⟩
    · exact .inr ⟨_, (sheet_fst_eq z).2 h⟩
  have : CompactSpace (SquareRootGraph τ) :=
    ⟨hun ▸ (isCompact_range (hc true)).union (isCompact_range (hc false))⟩
  have hτpos : ∀ x, (𝓡∂ 3).IsInteriorPoint x → 0 < τ x := fun x hx =>
    lt_of_le_of_ne (hτ0 x).1 fun h => by
      have hb := (hτ0 x).2.1 h.symm
      rw [manifoldBoundary_eq_boundary] at hb
      exact (ModelWithCorners.isBoundaryPoint_iff_not_isInteriorPoint _).1 hb hx
  refine ⟨⟨SquareRootGraph τ, oD⟩, sheet τ true, fun z => z.1.1,
    (hc true).isClosedEmbedding fun a b h => congrArg (fun z : SquareRootGraph τ => z.1.1) h,
    continuous_fst.comp continuous_subtype_val, fun _ => rfl, ?_, fun x hx => ?_, fun hM hb => ?_⟩
  · have himg : sheet τ true '' (𝓡∂ 3).interior M = {z : SquareRootGraph τ | 0 < z.1.2} := by
      ext z
      constructor
      · rintro ⟨a, ha, rfl⟩
        exact Real.sqrt_pos.2 (lt_max_of_lt_left (hτpos a ha))
      · intro (hz : 0 < z.1.2)
        refine ⟨z.1.1, ((𝓡∂ 3).isInteriorPoint_or_isBoundaryPoint z.1.1).resolve_right fun h => ?_,
          (sheet_fst_eq z).1 hz.le⟩
        have h0 : τ z.1.1 = 0 := (hτ0 _).2.2 (by rw [manifoldBoundary_eq_boundary]; exact h)
        have := z.2
        rw [h0, max_self] at this
        exact hz.ne' (pow_eq_zero_iff two_ne_zero |>.1 this)
    rw [himg]
    exact isOpen_lt continuous_const (continuous_snd.comp continuous_subtype_val)
  · set z := sheet τ true x
    set Φ := chartAt (EuclideanSpace ℝ (Fin 3)) z
    have hzs : z ∈ Φ.source := mem_chart_source _ z
    have hΦ := hat Φ (chart_mem_atlas _ z)
    set f : M → EuclideanSpace ℝ (Fin 3) := fun y => Φ (sheet τ true y)
    have hW : IsOpen (sheet τ true ⁻¹' Φ.source) := Φ.open_source.preimage (hc true)
    have hf : ContMDiffAt (𝓡∂ 3) (𝓡 3) ∞ f x := by
      obtain ⟨O, F, hO, hF, hΦF⟩ := hΦ.smooth
      have hsec : ContMDiffAt (𝓡∂ 3) ((𝓡∂ 3).prod 𝓘(ℝ, ℝ)) ∞
          (fun y => (sheet τ true y).1) x := by
        simp only [sheet, max_eq_left (hτ0 _).1, cond_true]
        exact contMDiffAt_id.prodMk
          (((Real.contDiffAt_sqrt (n := ∞) (hτpos x hx).ne').contMDiffAt).comp x (hτ x))
      refine ((hF.contMDiffAt (hO.mem_nhds (hΦF _ hzs).1)).comp x hsec).congr_of_eventuallyEq ?_
      filter_upwards [hW.mem_nhds hzs] with y hy using (hΦF _ hy).2
    have hj : ContMDiffAt (𝓡∂ 3) (𝓡 3) ∞ (sheet τ true) x := by
      refine ((contMDiffOn_chart_symm.contMDiffAt
        (Φ.open_target.mem_nhds (Φ.map_source hzs))).comp x hf).congr_of_eventuallyEq ?_
      filter_upwards [hW.mem_nhds hzs] with y hy using (Φ.left_inv hy).symm
    refine ⟨hj, ?_⟩
    have heq : differential (𝓡∂ 3) (𝓡 3) (sheet τ true) x = differential (𝓡∂ 3) (𝓡 3) f x := by
      simp only [differential, mfderiv, hj.mdifferentiableAt (by simp),
        hf.mdifferentiableAt (by simp)]
      simp [writtenInExtChartAt, extChartAt, chartAt_self_eq, f, Φ, z, Function.comp_def]
    have hroot : 0 < √(max (τ x) 0) := Real.sqrt_pos.2 (lt_max_of_lt_left (hτpos x hx))
    have hφ : PreservesOrientationAt (standardOrientation 3) o (fun u => (Φ.symm u).1.1) (f x) := by
      refine hΦ.preserving _ (Φ.map_source hzs) ?_
      rw [Φ.left_inv hzs]
      simp [z, sheet, hroot]
    have hid : (fun u => (Φ.symm u).1.1) ∘ f =ᶠ[𝓝 x] id := by
      filter_upwards [hW.mem_nhds hzs] with y hy
      simp only [f, Function.comp_apply]
      rw [Φ.left_inv hy]
      rfl
    have hfo : PreservesOrientationAt o (standardOrientation 3) f x :=
      hφ.of_comp_left ((preservesOrientationAt_id x).congr hid)
        (((contMDiff_fst.comp_contMDiffOn hΦ.smooth_symm).contMDiffAt
          (Φ.open_target.mem_nhds (Φ.map_source hzs))).mdifferentiableAt (by simp))
        (hf.mdifferentiableAt (by simp))
    show PreservesOrientation _ _ (oD.orient _)
    rw [hoD, heq]
    exact hfo
  · obtain ⟨x, hx⟩ := hb
    have h0 : τ x = 0 := (hτ0 x).2.2 (by rw [manifoldBoundary_eq_boundary]; exact hx)
    refine connectedSpace_iff_univ.2 (hun ▸ (isConnected_range (hc true)).union
      ⟨_, mem_range_self x, x, ?_⟩ (isConnected_range (hc false)))
    simp [sheet, h0]

end FarFloer.Sutured.TautFlow

end
