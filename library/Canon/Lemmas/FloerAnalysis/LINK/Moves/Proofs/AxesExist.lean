/-
Axes of placed diagrams.
-/
import Canon.Lemmas.FloerAnalysis.LINK.Moves.Axes
import Canon.Lemmas.FloerAnalysis.LINK.Moves.Proofs.Successor

/-!
# Axes of placed diagrams

Two points of a connected open set of a surface are joined by an axis inside it.  In a placed
diagram the further point of a pair lies in the component of its basepoint off the lower circles,
and the further point of its successor in the one off the upper circles, so the diagram has axes
on both sides.

## Main results

* `FloerAnalysis.Link.exists_axis_of_isPreconnected`: an axis in a connected open set.
* `FloerAnalysis.Link.exists_axes`: axes in distinct components.
* `FloerAnalysis.Link.LinkPointed.IsPlacedFor.exists_lowerAxes`,
  `FloerAnalysis.Link.LinkPointed.IsPlacedFor.exists_upperAxes`: axes of placed diagrams.
-/

open Set Metric
open scoped Manifold ContDiff

noncomputable section

namespace FloerAnalysis.Link

section

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [IsManifold 𝓘(ℝ, ℂ) ∞ S]
  [IsManifold 𝓘(ℂ) ω S] [T2Space S]

/-- **An axis in a connected open set.**  Two points of a connected open set are the ends of an
axis inside it. -/
theorem exists_axis_of_isPreconnected {U : Set S} (hU : IsOpen U) (hc : IsPreconnected U)
    {x y : S} (hx : x ∈ U) (hy : y ∈ U) (hxy : x ≠ y) :
    ∃ (ψ : ℂ → S) (O : Set ℂ), BP.IsDisc ψ O ∧ axisSeg ⊆ O ∧ ψ (-1) = x ∧ ψ 1 = y ∧
      ψ '' axisSeg ⊆ U := by
  obtain ⟨φ, O, hφ, hO, hφ0, hsub⟩ := BP.exists_disc_within x (hU.mem_nhds hx)
  have h0 : (0 : ℂ) ∈ closedBall (0 : ℂ) 2 := mem_closedBall_self zero_le_two
  have h1 : (1 : ℂ) ∈ closedBall (0 : ℂ) 2 := by simp
  have hU' : IsPreconnected (U \ {x}) := by
    have h := hφ.isPreconnected_diff_image_closedBall (c := 0) le_rfl zero_lt_two
      (ball_subset_closedBall.trans hO) hc ((image_mono ball_subset_closedBall).trans hsub)
    rwa [closedBall_zero, image_singleton, hφ0] at h
  have hφ1 : φ 1 ∈ U \ {x} := ⟨hsub (mem_image_of_mem φ h1), fun h =>
    one_ne_zero (α := ℂ) (hφ.injOn (hO h1) (hO h0) ((mem_singleton_iff.1 h).trans hφ0.symm))⟩
  obtain ⟨π, hπ, hπfix, hπ1⟩ := BP.exists_diffeomorph_push (hU.sdiff isClosed_singleton) hU'
    hφ1 (y := y) ⟨hy, fun h => hxy (mem_singleton_iff.1 h).symm⟩
  set θ : ℂ → ℂ := fun z => (1 / 2 : ℝ) • (z + 1)
  have hθ : ContDiff ℝ ∞ θ := (contDiff_id.add contDiff_const).const_smul _
  have hmem : ∀ z ∈ axisSeg, θ z ∈ closedBall (0 : ℂ) 2 := by
    rintro _ ⟨s, hs, rfl⟩
    rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg (by norm_num),
      show (s : ℂ) + 1 = ((s + 1 : ℝ) : ℂ) by simp, Complex.norm_real,
      Real.norm_of_nonneg (by linarith [hs.1])]
    linarith [hs.2]
  refine ⟨fun z => π (φ (θ z)), θ ⁻¹' O, ⟨hφ.isOpen.preimage hθ.continuous,
    π.contMDiff.comp_contMDiffOn (hφ.contMDiffOn.comp hθ.contMDiff.contMDiffOn fun _ hz => hz),
    fun a ha b hb h => add_right_cancel (smul_right_injective ℂ (by norm_num : (1 / 2 : ℝ) ≠ 0)
      (hφ.injOn ha hb (π.injective h))),
    fun z hz => ?_⟩, fun z hz => hO (hmem z hz), ?_, ?_, ?_⟩
  · refine BP.det_mfderiv_comp_pos (f := fun z => φ (θ z))
      ((hφ.mdifferentiableAt hz).comp z (hθ.contMDiff.mdifferentiableAt (by simp)))
      (π.contMDiff.mdifferentiable (by simp) _)
      (BP.det_mfderiv_comp_pos (hθ.contMDiff.mdifferentiableAt (by simp))
        (hφ.mdifferentiableAt hz) ?_ (hφ.det_pos _ hz)) (hπ _)
    have hd : fderiv ℝ θ z = (1 / 2 : ℝ) • ContinuousLinearMap.id ℝ ℂ :=
      (((hasFDerivAt_id z).add_const 1).const_smul (1 / 2 : ℝ)).fderiv
    refine lt_of_lt_of_eq ?_ (congrArg ContinuousLinearMap.det
      (mfderiv_eq_fderiv.trans hd : mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) θ z = _)).symm
    show 0 < ((1 / 2 : ℝ) • ContinuousLinearMap.id ℝ ℂ).det
    rw [det_eq_im_conj_mul]
    simp
  · simp only [θ, neg_add_cancel, smul_zero, hφ0]
    exact hπfix x fun h => h.2 rfl
  · simpa [θ, Complex.real_smul, ← one_div, add_halves, ← mul_two] using hπ1
  · rintro _ ⟨z, hz, rfl⟩
    by_contra h
    have h2 : φ (θ z) ∈ U := hsub (mem_image_of_mem φ (hmem z hz))
    have h3 : π (π (φ (θ z))) = π (φ (θ z)) := hπfix _ fun h' => h h'.1
    exact h (by simpa only [π.injective h3] using h2)

/-- **Axes in distinct components.**  Pairs of distinct points, each in one component off a
closed set, the components distinct, are joined by axes off the set. -/
theorem exists_axes {k : ℕ} {x y : Fin k → S} {A : Set S} (hA : IsClosed A)
    (hxA : ∀ i, x i ∉ A) (hxy : ∀ i, x i ≠ y i)
    (hcomp : ∀ i, y i ∈ connectedComponentIn Aᶜ (x i))
    (hsep : Pairwise fun i j => connectedComponentIn Aᶜ (x i) ≠ connectedComponentIn Aᶜ (x j)) :
    ∃ ξ, IsAxes x y A ξ := by
  have : LocallyConnectedSpace S := ChartedSpace.locallyConnectedSpace ℂ S
  choose ψ O hψ hO hl hr hsub using fun i =>
    exists_axis_of_isPreconnected (hA.isOpen_compl.connectedComponentIn (x := x i))
      isPreconnected_connectedComponentIn (mem_connectedComponentIn (hxA i)) (hcomp i) (hxy i)
  refine ⟨ψ, fun i => ⟨O i, hψ i, hO i⟩, hl, hr, fun i j hij => disjoint_left.2 fun q hqi hqj =>
    hsep hij ?_, fun i => disjoint_left.2 fun q hq => connectedComponentIn_subset _ _ (hsub i hq)⟩
  rw [connectedComponentIn_eq (hsub i hqi), connectedComponentIn_eq (hsub j hqj)]

end

namespace LinkPointed.IsPlacedFor

open Canon MOV

variable {M : Canon.ClosedOrientedManifold 3} {r k : ℕ} {P : LinkPointed k}
  {L : Knot.Link (𝓡 3) M.carrier r} {comp : Fin k → Fin r} {U : Set M.carrier}
  {e : P.D.Surface → M.carrier}

/-- Axes off a family with one basepoint in each component, from paths off it which start or end
at the basepoints. -/
private theorem exists_axes_of_paths {A : Set P.D.Surface} (hA : IsClosed A)
    (huniq : ∀ p ∉ A, ∃! m, P.D.w m ∈ connectedComponentIn Aᶜ p)
    {x y : Fin k → P.D.Surface} (hxy : ∀ i, x i ≠ y i) (hw : ∀ i, P.w i = x i ∨ P.w i = y i)
    (hpath : ∀ i, ∃ σ : ℝ → P.D.Surface, ContinuousOn σ (Icc 0 1) ∧
      (∀ s ∈ Icc (0 : ℝ) 1, σ s ∉ A) ∧ σ 0 = x i ∧ σ 1 = y i) :
    ∃ ξ, IsAxes x y A ξ := by
  have hxA : ∀ i, x i ∉ A := fun i => by
    obtain ⟨σ, -, hσA, hσ0, -⟩ := hpath i
    exact hσ0 ▸ hσA 0 (left_mem_Icc.2 zero_le_one)
  have hyc : ∀ i, y i ∈ connectedComponentIn Aᶜ (x i) := fun i => by
    obtain ⟨σ, hσ, hσA, hσ0, hσ1⟩ := hpath i
    exact (isPreconnected_Icc.image σ hσ).subset_connectedComponentIn
      ⟨0, left_mem_Icc.2 zero_le_one, hσ0⟩ (by rintro _ ⟨s, hs, rfl⟩; exact hσA s hs)
      ⟨1, right_mem_Icc.2 zero_le_one, hσ1⟩
  have hwc : ∀ i, P.w i ∈ connectedComponentIn Aᶜ (x i) := fun i => by
    rcases hw i with h | h
    · rw [h]; exact mem_connectedComponentIn (hxA i)
    · exact h ▸ hyc i
  refine exists_axes hA hxA hxy hyc fun i j hij hc => hij ?_
  obtain ⟨m, hm⟩ := P.range_w ▸ mem_range_self i
  obtain ⟨m', hm'⟩ := P.range_w ▸ mem_range_self j
  refine P.w_injective ?_
  rw [← hm, ← hm']
  exact congrArg P.D.w ((huniq _ (hxA i)).unique (hm ▸ hwc i) (hc ▸ hm' ▸ hwc j))

/-- **Lower axes.**  A placed diagram has axes off the lower circles from each further point to
the basepoint of its pair. -/
theorem exists_lowerAxes (h : P.IsPlacedFor L comp U e) :
    ∃ ξ, IsAxes P.z P.w (⋃ j, range (P.D.lower j)) ξ :=
  exists_axes_of_paths (isClosed_iUnion_of_finite fun j =>
    (isCompact_range (P.D.lower_isSmoothEmbedding j).contMDiff.continuous).isClosed)
    P.D.lower_component (fun i => (h.w_ne_z i i).symm) (fun _ => Or.inr rfl) fun i => by
      obtain ⟨θ, θ', -, hz, hw, -, σ, G, hσ, -, hav, hG, hends, -⟩ := h.lower_arc i
      refine ⟨σ, hσ, hav, h.isEmbedding.injective ?_, h.isEmbedding.injective ?_⟩
      · rw [← (hG 0 (left_mem_Icc.2 zero_le_one)).1,
          (hends 0 (left_mem_Icc.2 zero_le_one)).1, hz]
      · rw [← (hG 1 (right_mem_Icc.2 zero_le_one)).1,
          (hends 0 (left_mem_Icc.2 zero_le_one)).2, hw]

/-- **Upper axes.**  A placed diagram has axes off the upper circles from each basepoint to the
further point of its successor, which lies on the same component of the link. -/
theorem exists_upperAxes (h : P.IsPlacedFor L comp U e) :
    ∃ (π : Equiv.Perm (Fin k)) (η : Fin k → ℂ → P.D.Surface),
      (∀ i, comp (π i) = comp i) ∧ IsAxes P.w (P.z ∘ π) (⋃ j, range (P.D.upper j)) η := by
  obtain ⟨π, harc, hcomp, -⟩ := h.exists_successor
  obtain ⟨η, hη⟩ := exists_axes_of_paths (P := P) (x := P.w) (y := P.z ∘ π) (isClosed_iUnion_of_finite fun j =>
    (isCompact_range (P.D.upper_isSmoothEmbedding j).contMDiff.continuous).isClosed)
    P.D.upper_component (fun i => h.w_ne_z i (π i)) (fun _ => Or.inl rfl) fun i => by
      obtain ⟨θ, θ', -, hz, hw, -, σ, G, hσ, -, hav, hG, hends, -⟩ := harc i
      refine ⟨σ, hσ, hav, h.isEmbedding.injective ?_, h.isEmbedding.injective ?_⟩
      · rw [← (hG 0 (left_mem_Icc.2 zero_le_one)).1,
          (hends 0 (left_mem_Icc.2 zero_le_one)).1, hw]
      · rw [← (hG 1 (right_mem_Icc.2 zero_le_one)).1,
          (hends 0 (left_mem_Icc.2 zero_le_one)).2, hz]
        rfl
  exact ⟨π, η, hcomp, hη⟩

end LinkPointed.IsPlacedFor

end FloerAnalysis.Link

end
