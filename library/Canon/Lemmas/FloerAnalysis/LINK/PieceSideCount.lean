/-
A piece lies on as many sides of a circle as its plane model has punctures at the circle, or fewer.
-/
import Canon.Lemmas.FloerAnalysis.INV.PieceSides
import Canon.Lemmas.Manifold3.PointedHeegaardDiagram

/-!
# The sides of a circle in a plane model

Near a point of a circle a piece with a plane model is the images of small punctured discs about
the punctures at this circle.  So a piece with no puncture there stays away from the point, and
with one puncture there it does not fill a neighbourhood of it off the circles.

## Main results

* `FloerAnalysis.Link.exists_nhds_piece_subset`: the piece near a point of a circle.
* `FloerAnalysis.Link.notMem_closure_piece`, `FloerAnalysis.Link.mem_closure_diff_piece`: no
  puncture and one puncture at the circle.
-/

open Set Function Filter Topology Metric
open scoped Manifold ContDiff

noncomputable section

namespace FloerAnalysis.Link

variable {X : Type*} [TopologicalSpace X] [T2Space X] [ChartedSpace ℂ X]
  {k d : ℕ} {w : Fin k → X} {γ : Fin d → Circle → X} {j : Fin k}
  {N : ℕ} {f : ℂ → X} {idx : ℕ → Fin d} {i : Fin d} {p : X}

/-- Near a point of a circle the piece consists of the images of small punctured discs about the
punctures at this circle. -/
theorem exists_nhds_piece_subset (h : INV.IsPieceModel w γ j N f idx)
    (hγ : INV.IsPointedFamily w γ) (hp : p ∈ range (γ i)) {s : ℝ} (hs : 0 < s) :
    ∃ U ∈ 𝓝 p, connectedComponentIn (⋃ l, range (γ l))ᶜ (w j) ∩ U ⊆
      ⋃ l ∈ {l | l ≤ N ∧ idx l = i}, f '' (ball (axisPoint l) s \ axisPoint '' Iic N) := by
  set P : Set ℂ := axisPoint '' Iic N
  set L₀ : Set ℕ := {l | l ≤ N ∧ idx l = i}
  obtain ⟨ψ, O, R₀, hψ, hR₀, hO, -, hR⟩ := h.exists_disc_ge
  obtain ⟨-, hcl, -⟩ := hR R₀ le_rfl
  set K : Set ℂ := closedBall 0 R₀ \ ⋃ l ∈ L₀, ball (axisPoint l) s
  have hK : IsCompact K := (isCompact_closedBall _ _).diff
    (isOpen_biUnion fun l _ => isOpen_ball)
  set C : Set X := ⋃ l ∈ {l | l ≤ N ∧ idx l ≠ i}, range (γ (idx l))
  have hend : ∀ q ∈ P ∩ K, ∃ A ε, IsSmoothEnd 𝓘(ℝ, ℂ) f q 0 A ε ∧ A '' sphere 0 1 ⊆ C := by
    rintro q ⟨⟨l, hl, rfl⟩, hlK⟩
    obtain ⟨A, ε, hA, hAi⟩ := h.exists_end l hl
    refine ⟨A, ε, hA, hAi.subset.trans (subset_biUnion_of_mem (u := fun l => range (γ (idx l)))
      ⟨hl, fun e => hlK.2 (mem_iUnion₂.2 ⟨l, ⟨hl, e⟩, mem_ball_self hs⟩)⟩)⟩
  have hpf : ∀ V ⊆ Pᶜ, p ∉ f '' V := fun V hV hmem =>
    disjoint_left.1 (h.disjoint_range i) hp (image_mono hV hmem)
  have hp1 : p ∉ closure (f '' (K \ P)) := fun hmem => by
    rcases INV.closure_image_diff_subset ((finite_Iic N).image _) h.contMDiffOn.continuousOn hK
      hend hmem with h1 | h1
    · exact hpf _ (fun z hz => hz.2) h1
    · obtain ⟨l, hl, hpl⟩ := mem_iUnion₂.1 h1
      exact disjoint_left.1 (hγ.disjoint hl.2) hpl hp
  have hp2 : p ∉ ψ '' closedBall 0 R₀⁻¹ := by
    rw [hcl]
    rintro (rfl | hmem)
    · exact hγ.notMem j (mem_iUnion.2 ⟨i, hp⟩)
    · exact hpf _ (fun z hz => INV.IsPieceModel.notMem_axisPoint_of_lt (hR₀.trans_le hz)) hmem
  have hclosed : IsClosed (ψ '' closedBall 0 R₀⁻¹) :=
    ((isCompact_closedBall _ _).image_of_continuousOn
      (hψ.contMDiffOn.continuousOn.mono hO)).isClosed
  refine ⟨(closure (f '' (K \ P)) ∪ ψ '' closedBall 0 R₀⁻¹)ᶜ,
    (isClosed_closure.union hclosed).isOpen_compl.mem_nhds (by simp [hp1, hp2]), ?_⟩
  rintro y ⟨hy, hyU⟩
  by_cases hyw : y = w j
  · exact absurd (Or.inr (hcl.symm.subset (Or.inl hyw))) hyU
  obtain ⟨z, hz, rfl⟩ := h.image_eq.symm.subset ⟨hy, hyw⟩
  rcases le_or_gt R₀ ‖z‖ with hzR | hzR
  · exact absurd (Or.inr (hcl.symm.subset (Or.inr ⟨z, hzR, rfl⟩))) hyU
  by_cases hzb : z ∈ ⋃ l ∈ L₀, ball (axisPoint l) s
  · obtain ⟨l, hl, hzl⟩ := mem_iUnion₂.1 hzb
    exact mem_iUnion₂.2 ⟨l, hl, z, ⟨hzl, hz⟩, rfl⟩
  · have hmem : f z ∈ f '' (K \ P) := ⟨z, ⟨⟨mem_closedBall_zero_iff.2 hzR.le, hzb⟩, hz⟩, rfl⟩
    exact absurd (Or.inl (subset_closure hmem)) hyU

/-- Without a puncture at a circle the piece stays away from it. -/
theorem notMem_closure_piece (h : INV.IsPieceModel w γ j N f idx) (hγ : INV.IsPointedFamily w γ)
    (hp : p ∈ range (γ i)) (hi : ∀ l ≤ N, idx l ≠ i) :
    p ∉ closure (connectedComponentIn (⋃ l, range (γ l))ᶜ (w j)) := fun hmem => by
  obtain ⟨U, hU, hsub⟩ := exists_nhds_piece_subset h hγ hp one_pos
  obtain ⟨y, hyU, hyT⟩ := mem_closure_iff_nhds.1 hmem U hU
  obtain ⟨l, hl, -⟩ := mem_iUnion₂.1 (hsub ⟨hyT, hyU⟩)
  exact hi l hl.1 hl.2

/-- With one puncture at a circle the piece does not fill a neighbourhood off the circles. -/
theorem mem_closure_diff_piece [IsManifold 𝓘(ℝ, ℂ) ∞ X] (h : INV.IsPieceModel w γ j N f idx)
    (hγ : INV.IsPointedFamily w γ) (hp : p ∈ range (γ i)) {l : ℕ} (hl : l ≤ N) (he : idx l = i)
    (huniq : ∀ l' ≤ N, idx l' = i → l' = l) :
    p ∈ closure ((⋃ l, range (γ l))ᶜ \ connectedComponentIn (⋃ l, range (γ l))ᶜ (w j)) := by
  obtain ⟨A, ε, hA, hAi⟩ := h.exists_end l hl
  rw [he] at hAi
  obtain ⟨δ, hδ, hδε, hδ4, hinj⟩ := INV.exists_injOn_end hA
  obtain ⟨U, hU, hsub⟩ := exists_nhds_piece_subset h hγ hp hδ
  obtain ⟨ζ₀, hζ₀, rfl⟩ := hAi.symm.subset hp
  rw [mem_sphere_zero_iff_norm] at hζ₀
  set c : ℝ → ℂ := fun t => (1 - t) • ζ₀
  have hc : ∀ t ∈ Ioo (0 : ℝ) δ, ‖c t‖ = 1 - t ∧ |‖c t‖ - 1| < δ := fun t ht => by
    have hn : ‖c t‖ = 1 - t := by
      simp only [c, norm_smul, hζ₀, mul_one]
      exact Real.norm_of_nonneg (by linarith [ht.2])
    exact ⟨hn, by rw [hn, abs_lt]; constructor <;> linarith [ht.1, ht.2]⟩
  have htend : Tendsto (fun t => A (c t)) (𝓝[>] (0 : ℝ)) (𝓝 (A ζ₀)) := by
    refine (((hA.contMDiffOn.continuousOn.continuousAt
      ((isOpen_unitAnnulus ε).mem_nhds ?_))).tendsto.comp
      (((by fun_prop : Continuous c).tendsto' 0 ζ₀ (by simp [c])).mono_left nhdsWithin_le_nhds))
    show |‖ζ₀‖ - 1| < ε
    rw [hζ₀, sub_self, abs_zero]
    exact hA.pos
  set C : Set X := ⋃ i' ∈ {i' | i' ≠ i}, range (γ i')
  have hC : IsClosed C := (Set.toFinite _).isClosed_biUnion fun i' _ =>
    (isCompact_range (hγ.isSmoothEmbedding i').isEmbedding.continuous).isClosed
  have hpC : A ζ₀ ∉ C := fun hmem => by
    obtain ⟨i', hi', hmem⟩ := mem_iUnion₂.1 hmem
    exact disjoint_left.1 (hγ.disjoint hi') hmem hp
  refine mem_closure_of_tendsto htend ?_
  filter_upwards [htend.eventually hU, htend.eventually (hC.isOpen_compl.mem_nhds hpC),
    Ioo_mem_nhdsGT hδ] with t htU htC ht
  obtain ⟨hn, hd⟩ := hc t ht
  refine ⟨fun hmem => ?_, fun hmem => ?_⟩
  · obtain ⟨i', hi'⟩ := mem_iUnion.1 hmem
    rcases eq_or_ne i' i with rfl | hne
    · obtain ⟨ξ, hξ, e⟩ := hAi.symm.subset hi'
      rw [mem_sphere_zero_iff_norm] at hξ
      have := congrArg norm (hinj (show |‖ξ‖ - 1| < δ by rwa [hξ, sub_self, abs_zero]) hd e)
      linarith [ht.1]
    · exact htC (mem_iUnion₂.2 ⟨i', hne, hi'⟩)
  · obtain ⟨l', hl', z, hz, hze⟩ := mem_iUnion₂.1 (hsub ⟨hmem, htU⟩)
    obtain rfl := huniq l' hl'.1 hl'.2
    have hne : z - axisPoint l' ≠ 0 := sub_ne_zero.2 fun e => hz.2 ⟨l', hl, e.symm⟩
    have hρ := norm_pos_iff.2 hne
    set ρ := ‖z - axisPoint l'‖ with hρdef
    have hρδ : ρ < δ := by simpa [hρdef, dist_eq_norm] using hz.1
    set ξ : ℂ := ((1 + ρ) / ρ) • (z - axisPoint l')
    have hξ : ‖ξ‖ = 1 + ρ := by
      rw [norm_smul, Real.norm_of_nonneg (by positivity), ← hρdef, div_mul_cancel₀ _ hρ.ne']
    have hξd : |‖ξ‖ - 1| < δ := by rw [hξ, add_sub_cancel_left, abs_of_pos hρ]; exact hρδ
    have hAξ : A ξ = f z := by
      rw [hA.eq ξ (hξd.trans_le hδε) (by rw [hξ]; linarith)]
      congr 1
      rw [radialMap, hξ, smul_smul, add_zero, add_sub_cancel_left,
        show ρ / (1 + ρ) * ((1 + ρ) / ρ) = 1 by field_simp, one_smul, add_sub_cancel]
    have := congrArg norm (hinj hξd hd (hAξ.trans hze))
    linarith [ht.1]

end FloerAnalysis.Link
