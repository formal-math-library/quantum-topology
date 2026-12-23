import Canon.AlgebraicTopology.FundamentalGroupoid.FundamentalGroup.Core
import Canon.Other.Proofs.Lemmas.Manifold.PuncturedSurface.CentreLoop

/-!
# The kernel of filling a puncture, without a separation hypothesis

A space in which every point has a neighbourhood like the plane is a T₁ space, and this is all
that is needed for the loops dying at a puncture to be the normal closure of the small circle.

## Main results

* `Export.t1Space_of_planeCharts`: a space with plane charts is T₁.
* `Export.hasPlaneCharts_of_nhds`: open neighbourhoods like the plane give plane charts.
* `Export.ker_map_compl_centre_of_planeCharts`: the kernel of filling the puncture.
* `Export.ker_concatMap_compl_centre`: the same with loops multiplied in the order they are run.
-/

noncomputable section

open Set Function Metric Topology Filter
open scoped unitInterval Real
open Path.Homotopic.Quotient (mk)

namespace Export

variable {S : Type*} [TopologicalSpace S]

/-- A space each point of which has a chart to the plane is a T₁ space. -/
theorem t1Space_of_planeCharts (hS : Canon.HasPlaneCharts S) : T1Space S := by
  refine ⟨fun y => ⟨isOpen_iff_forall_mem_open.2 fun x hx => ?_⟩⟩
  obtain ⟨e, he⟩ := hS x
  by_cases hy : y ∈ e.source
  · exact ⟨e.source ∩ e ⁻¹' {e y}ᶜ, fun z hz hzy => hz.2 (congrArg e (mem_singleton_iff.1 hzy)),
      e.isOpen_inter_preimage isClosed_singleton.isOpen_compl,
      he, fun h => hx (e.injOn he hy h)⟩
  · exact ⟨e.source, fun z hz hzy => hy (mem_singleton_iff.1 hzy ▸ hz), e.open_source, he⟩

/-- Open neighbourhoods homeomorphic to a copy `P` of the plane give plane charts. -/
theorem hasPlaneCharts_of_nhds {P : Type*} [TopologicalSpace P] (p : P ≃ₜ ℂ)
    (h : ∀ x : S, ∃ U : Set S, IsOpen U ∧ x ∈ U ∧ Nonempty (U ≃ₜ P)) :
    Canon.HasPlaneCharts S := by
  intro x
  obtain ⟨U, hU, hxU, ⟨h⟩⟩ := h x
  have : Nonempty U := ⟨⟨x, hxU⟩⟩
  exact ⟨(hU.isOpenEmbedding_subtypeVal.toOpenPartialHomeomorph _).symm.trans
    (h.trans p).toOpenPartialHomeomorph, by simp [hxU]⟩

variable {φ : ℂ → S} {x b : ({φ 0}ᶜ : Set S)}

/-- **Filling a puncture.**  In a space with plane charts the loops off the centre of an embedded
plane that die in the whole space form the normal closure of the unit circle of the plane; the
space need not be Hausdorff. -/
theorem ker_map_compl_centre_of_planeCharts (hS : Canon.HasPlaneCharts S)
    [PathConnectedSpace ({φ 0}ᶜ : Set S)] (hφ : IsOpenEmbedding φ) (hb : (b : S) = φ 1)
    (w : Path x b) (ℓ : Path b b) (hℓ : ∀ t : I, (ℓ t : S) = φ (Circle.exp (2 * π * t))) :
    (FundamentalGroup.map (⟨Subtype.val, continuous_subtype_val⟩ : C(({φ 0}ᶜ : Set S), S)) x).ker =
      Subgroup.normalClosure {FundamentalGroup.fromPath (mk ((w.trans ℓ).trans w.symm))} := by
  have := t1Space_of_planeCharts hS
  choose e he using hS
  let _ : ChartedSpace ℂ S :=
    { atlas := range e, chartAt := e, mem_chart_source := he, chart_mem_atlas := mem_range_self }
  have := ChartedSpace.locallyPathConnectedSpace ℂ S
  let U : Set S := {φ 0}ᶜ
  have hU : IsOpen U := isClosed_singleton.isOpen_compl
  set i : C(U, S) := ⟨Subtype.val, continuous_subtype_val⟩
  refine le_antisymm (fun γ hγ => ?_) (Subgroup.normalClosure_le_normal ?_)
  · set N := Subgroup.normalClosure {FundamentalGroup.fromPath (mk ((w.trans ℓ).trans w.symm))}
    have : N.Normal := Subgroup.normalClosure_normal
    -- small neighbourhoods of the centre meet the complement in a path connected set
    have hbasis : ∀ p ∉ U, ∀ V ∈ 𝓝 p, ∃ W : Set S, IsOpen W ∧ p ∈ W ∧ W ⊆ V ∧
        IsPathConnected ((↑) ⁻¹' W : Set U) := fun p hp V hV => by
      obtain rfl : p = φ 0 := by simpa [U] using hp
      obtain ⟨r, hr, hrV⟩ := Metric.mem_nhds_iff.1
        (hφ.continuous.continuousAt.preimage_mem_nhds hV)
      refine ⟨φ '' ball 0 r, hφ.isOpenMap _ isOpen_ball, ⟨0, mem_ball_self hr, rfl⟩,
        image_subset_iff.2 hrV, ?_⟩
      rw [IsInducing.subtypeVal.isPathConnected_iff, image_preimage_eq_inter_range,
        Subtype.range_coe]
      have e : φ '' ball 0 r ∩ U = φ '' (ball 0 r \ {0}) := by
        rw [image_sdiff hφ.injective, image_singleton]; rfl
      rw [e]
      have hc : IsPathConnected (ball (0 : ℂ) r \ {0}) := by
        refine (IsOpen.isConnected_iff_isPathConnected (isOpen_ball.sdiff isClosed_singleton)).1
          ⟨⟨((r / 2 : ℝ) : ℂ), ?_, ?_⟩, Canon.isPreconnected_ball_diff_center ?_ 0 r⟩
        · simp [abs_of_pos hr, half_lt_self hr]
        · simp [hr.ne']
        · rw [Complex.rank_real_complex]; exact Nat.one_lt_ofNat
      exact hc.image hφ.continuous
    obtain ⟨Ψ, hΨ⟩ := Canon.exists_perm_extending (QuotientGroup.mk' N) hU hbasis fun p => by
      by_cases hp : p ∈ U
      · obtain ⟨V, hV, hVl⟩ := Canon.exists_nhds_loops_nullhomotopic ℂ hU ⟨p, hp⟩
        obtain ⟨V', hV', hVV'⟩ := mem_nhds_subtype U ⟨p, hp⟩ V |>.1 hV
        refine ⟨V', hV', fun a c l hl => ?_⟩
        rw [Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_trans,
          Path.Homotopic.Quotient.eq.2 (hVl a l fun t => hVV' (hl t)),
          Path.Homotopic.Quotient.mk_refl, Path.Homotopic.Quotient.trans_refl,
          Path.Homotopic.Quotient.mk_symm, Path.Homotopic.Quotient.trans_symm]
        exact map_one _
      · obtain rfl : p = φ 0 := by simpa [U] using hp
        exact ⟨range φ, hφ.isOpen_range.mem_nhds (mem_range_self 0), fun a c l hl =>
          (QuotientGroup.eq_one_iff _).2
            (Canon.tie_mem_normalClosure_circle hφ hb w ℓ hℓ c l hl)⟩
    have h := congrArg (fun f : Equiv.Perm _ => f 1) (hΨ γ)
    rw [MonoidHom.mem_ker.1 hγ, map_one Ψ] at h
    exact (QuotientGroup.eq_one_iff γ).1 (inv_eq_one.1 (by simpa using h.symm))
  · -- the circle bounds a disc in the whole space
    rw [singleton_subset_iff]
    let c : Path (1 : ℂ) 1 := ⟨⟨fun t => Circle.exp (2 * π * t), by fun_prop⟩, by simp, by simp⟩
    have hnull : mk (ℓ.map i.continuous) = mk (Path.refl (i b)) := by
      rw [Path.Homotopic.Quotient.eq]
      have h := ((SimplyConnectedSpace.paths_homotopic c (Path.refl 1)).map
        ⟨φ, hφ.continuous⟩).pathCast (show i b = φ 1 from hb) (show i b = φ 1 from hb)
      convert h using 1 <;> ext t
      · exact hℓ t
      · exact hb
    show mk (((w.trans ℓ).trans w.symm).map i.continuous) = Path.Homotopic.Quotient.refl (i x)
    rw [Path.map_trans, Path.map_trans, Path.Homotopic.Quotient.mk_trans,
      Path.Homotopic.Quotient.mk_trans, hnull, Path.Homotopic.Quotient.mk_refl,
      Path.Homotopic.Quotient.trans_refl, ← Path.map_symm, Path.Homotopic.Quotient.mk_symm,
      Path.Homotopic.Quotient.trans_symm]

/-- Filling a puncture, with classes of loops multiplied in the order the loops are run. -/
theorem ker_concatMap_compl_centre (hS : Canon.HasPlaneCharts S)
    [PathConnectedSpace ({φ 0}ᶜ : Set S)] (hφ : IsOpenEmbedding φ) (hb : (b : S) = φ 1)
    (w : Path x b) (ℓ : Path b b) (hℓ : ∀ t : I, (ℓ t : S) = φ (Circle.exp (2 * π * t))) :
    (FundamentalGroup.Concat.map
        (⟨Subtype.val, continuous_subtype_val⟩ : C(({φ 0}ᶜ : Set S), S)) (rfl : _ = (x : S))).ker =
      Subgroup.normalClosure {FundamentalGroup.Concat.mk ((w.trans ℓ).trans w.symm)} := by
  set i : C(({φ 0}ᶜ : Set S), S) := ⟨Subtype.val, continuous_subtype_val⟩
  set u := FundamentalGroup.fromPath (mk ((w.trans ℓ).trans w.symm))
  have h := ker_map_compl_centre_of_planeCharts hS hφ hb w ℓ hℓ
  let ρ : FundamentalGroup ({φ 0}ᶜ : Set S) x ≃*
      FundamentalGroup.Concat ({φ 0}ᶜ : Set S) x := MulEquiv.inv' _
  have hρ : Subgroup.normalClosure {MulOpposite.op u} =
      (Subgroup.normalClosure {u}).map ρ.toMonoidHom := by
    rw [Subgroup.map_normalClosure _ ρ.toMonoidHom ρ.surjective, image_singleton]
    refine le_antisymm (Subgroup.normalClosure_le_normal ?_) (Subgroup.normalClosure_le_normal ?_)
    · simpa [ρ] using inv_mem (Subgroup.subset_normalClosure
        (mem_singleton ((MulOpposite.op u)⁻¹)))
    · simpa [ρ] using inv_mem (Subgroup.subset_normalClosure (mem_singleton (MulOpposite.op u)))
  refine Eq.trans ?_ hρ.symm
  rw [← h]
  ext z
  obtain ⟨a, rfl⟩ := ρ.surjective z
  rw [Subgroup.mem_map_equiv, MulEquiv.symm_apply_apply, MonoidHom.mem_ker, MonoidHom.mem_ker]
  show MulOpposite.op (FundamentalGroup.mapOfEq i rfl a⁻¹) = 1 ↔ _
  rw [MulOpposite.op_eq_one_iff, map_inv, inv_eq_one]
  refine iff_of_eq (congrArg (· = 1) ?_)
  exact (FundamentalGroup.mapOfEq_apply _ _ _).trans (Path.Homotopic.Quotient.cast_rfl_rfl _)

end Export

end
