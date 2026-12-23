/-
Collars of the spheres of a system and the pieces beside them.
-/
import Canon.Bridge.Proofs.KneserMilnor.Planar
import Canon.Other.Proofs.Lemmas.Manifold.Flow.CollarClock

/-!
# Collars of a sphere system

A sphere of a system has a collar on which the function has the sign opposite to the height.  So
each piece is closed, open in the side, and connected also without one of its spheres.

* `KneserMilnor.IsSphereSystem.exists_collar`.
* `KneserMilnor.isClosed_piece`, `KneserMilnor.IsSphereSystem.eventually_mem_piece`.
* `KneserMilnor.isPreconnected_piece_diff`.
-/

open Set Metric Filter Topology
open scoped Manifold ContDiff

noncomputable section

namespace KneserMilnor

private abbrev S2 : Set (EuclideanSpace ℝ (Fin 3)) := sphere 0 1

section Space

variable {X : Type*} [TopologicalSpace X]

/-- A piece of the side of a continuous function is closed. -/
theorem isClosed_piece {h : X → ℝ} (hh : Continuous h) (x : X) : IsClosed (piece h x) := by
  refine isClosed_of_closure_subset fun y hy ↦ ?_
  rcases (piece h x).eq_empty_or_nonempty with he | ⟨z, hz⟩
  · simp [he] at hy
  have hcl : closure (piece h x) ⊆ {y | 0 ≤ h y} :=
    closure_minimal (connectedComponentIn_subset _ _) (isClosed_le continuous_const hh)
  rw [piece, connectedComponentIn_eq hz]
  exact isPreconnected_connectedComponentIn.closure.subset_connectedComponentIn (subset_closure hz)
    hcl hy

/-- Two pieces with a common point are equal. -/
theorem piece_eq_of_mem {h : X → ℝ} {x y : X} (hy : y ∈ piece h x) : piece h x = piece h y :=
  connectedComponentIn_eq hy

/-- The near half of a collar is connected. -/
theorem isPreconnected_image_collar {c : S2 × Ioo (-1 : ℝ) 1 → X} (hc : Continuous c)
    {T : Set ℝ} (hT : T.OrdConnected) :
    IsPreconnected (c '' (univ ×ˢ (Subtype.val ⁻¹' T))) := by
  have : PreconnectedSpace S2 := Subtype.preconnectedSpace
    (isConnected_sphere one_lt_rank_space (0 : EuclideanSpace ℝ (Fin 3)) zero_le_one).isPreconnected
  refine (isPreconnected_univ.prod ?_).image c hc.continuousOn
  rw [IsInducing.subtypeVal.isPreconnected_image.symm, image_preimage_eq_inter_range,
    Subtype.range_coe]
  exact (hT.inter ordConnected_Ioo).isPreconnected

/-- A collar of a sphere in a piece with the function positive on the near half has that half in
the piece. -/
theorem collar_mem_piece {c : S2 × Ioo (-1 : ℝ) 1 → X} (hc : Continuous c) {h : X → ℝ}
    (hs : ∀ v (s : Ioo (-1 : ℝ) 1), (s : ℝ) ≤ 0 → 0 ≤ h (c (v, s))) {x : X} {v₀ : S2}
    (hx : c (v₀, ⟨0, by simp⟩) ∈ piece h x) (v : S2) {s : Ioo (-1 : ℝ) 1} (hsn : (s : ℝ) ≤ 0) :
    c (v, s) ∈ piece h x := by
  rw [piece_eq_of_mem hx]
  refine (isPreconnected_image_collar hc (T := Iic 0) ordConnected_Iic).subset_connectedComponentIn
    ⟨(v₀, ⟨0, by simp⟩), ⟨mem_univ _, show (0 : ℝ) ≤ 0 from le_rfl⟩, rfl⟩ ?_ ⟨(v, s), ⟨mem_univ _, hsn⟩, rfl⟩
  rintro _ ⟨⟨w, r⟩, ⟨-, hr⟩, rfl⟩
  exact hs w r hr

/-- A piece stays connected without a collared sphere of it. -/
theorem isPreconnected_piece_diff [T2Space X] {c : S2 × Ioo (-1 : ℝ) 1 → X}
    (hc : IsOpenEmbedding c) {h : X → ℝ}
    (hs : ∀ v (s : Ioo (-1 : ℝ) 1), 0 ≤ h (c (v, s)) ↔ (s : ℝ) ≤ 0) {x : X} {v₀ : S2}
    (hx : c (v₀, ⟨0, by simp⟩) ∈ piece h x) : IsPreconnected (piece h x \ middle c) := by
  set P := piece h x
  have hnear : ∀ z ∈ P, z ∈ range c → z ∉ middle c →
      z ∈ c '' (univ ×ˢ (Subtype.val ⁻¹' Iio 0)) := by
    rintro _ hzP ⟨⟨v, s⟩, rfl⟩ hz
    refine ⟨(v, s), ⟨mem_univ _, ?_⟩, rfl⟩
    refine lt_of_le_of_ne ((hs v s).1 (connectedComponentIn_subset _ _ hzP :)) fun h0 ↦ hz ⟨v, ?_⟩
    rw [show (⟨0, by simp⟩ : Ioo (-1 : ℝ) 1) = s from Subtype.ext h0.symm]
  have hN : c '' (univ ×ˢ (Subtype.val ⁻¹' Iio 0)) ⊆ P \ middle c := by
    rintro _ ⟨⟨v, s⟩, ⟨-, hsn⟩, rfl⟩
    refine ⟨collar_mem_piece hc.continuous (fun v s ↦ (hs v s).2) hx v (le_of_lt hsn), ?_⟩
    rintro ⟨w, hw⟩
    have := congrArg (fun p : S2 × Ioo (-1 : ℝ) 1 ↦ (p.2 : ℝ)) (hc.injective hw)
    exact (show (s : ℝ) < 0 from hsn).ne this.symm
  have key : ∀ U V : Set X, IsOpen U → IsOpen V → P \ middle c ⊆ U ∪ V →
      c '' (univ ×ˢ (Subtype.val ⁻¹' Iio 0)) ⊆ U → (P \ middle c ∩ V).Nonempty →
      (P \ middle c ∩ (U ∩ V)).Nonempty := by
    intro U V hU hV hsub hNU ⟨y, hy, hyV⟩
    obtain ⟨z, hzP, hzU, hzV, hzm⟩ := (isPreconnected_connectedComponentIn :
      IsPreconnected P) (U ∪ range c) (V \ middle c) (hU.union hc.isOpen_range)
      (hV.sdiff (isCompact_middle hc.continuous).isClosed) (fun z hz ↦ by
        by_cases hzm : z ∈ middle c
        · obtain ⟨v, rfl⟩ := hzm
          exact Or.inl (Or.inr (mem_range_self _))
        · exact (hsub ⟨hz, hzm⟩).elim (fun h ↦ Or.inl (Or.inl h)) fun h ↦ Or.inr ⟨h, hzm⟩)
      ⟨_, hx, Or.inr (mem_range_self _)⟩ ⟨y, hy.1, hyV, hy.2⟩
    refine ⟨z, ⟨hzP, hzm⟩, ?_, hzV⟩
    rcases hzU with h | h
    · exact h
    · exact hNU (hnear z hzP h hzm)
  intro U V hU hV hsub hUne hVne
  by_cases hUV : ∀ z ∈ c '' (univ ×ˢ (Subtype.val ⁻¹' Iio 0)), z ∈ U
  · exact key U V hU hV hsub hUV hVne
  obtain ⟨z, hz, hzU⟩ := not_forall₂.1 hUV
  by_cases hVU : ∀ z ∈ c '' (univ ×ˢ (Subtype.val ⁻¹' Iio 0)), z ∈ V
  · rw [inter_comm U V]
    exact key V U hV hU (by rwa [union_comm]) hVU hUne
  obtain ⟨w, hw, hwV⟩ := not_forall₂.1 hVU
  obtain ⟨y, hy, hyU, hyV⟩ := isPreconnected_image_collar hc.continuous ordConnected_Iio U V hU hV
    (hN.trans hsub) ⟨w, hw, (hsub (hN hw)).resolve_right hwV⟩
    ⟨z, hz, (hsub (hN hz)).resolve_left hzU⟩
  exact ⟨y, hN hy, hyU, hyV⟩

end Space

section Manifold

variable {N : Type*} [TopologicalSpace N] [T2Space N]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] [IsManifold (𝓡 3) ∞ N] {h : N → ℝ}

/-- A sphere of a system has a collar with the side where the height is not positive. -/
theorem IsSphereSystem.exists_collar (hh : IsSphereSystem h) {x : N} (hx : h x = 0) :
    ∃ c : S2 × Ioo (-1 : ℝ) 1 → N, IsOpenEmbedding c ∧
      middle c = connectedComponentIn {y | h y = 0} x ∧
      ∀ v (s : Ioo (-1 : ℝ) 1),
        (0 ≤ h (c (v, s)) ↔ (s : ℝ) ≤ 0) ∧ (h (c (v, s)) = 0 ↔ (s : ℝ) = 0) := by
  obtain ⟨Φ, Y, δ, Ω, hc, hCΩ, -, hδ⟩ := Canon.exists_isFlowCollar (H := h) isOpen_univ
    hh.contMDiff.contMDiffOn hh.isCompact_zeros (subset_univ _) hh.regular fun y hy ↦ hy
  obtain ⟨q⟩ := hh.nonempty_homeomorph_sphere x hx
  set S := connectedComponentIn {y | h y = 0} x
  let ι : S2 → N := fun v ↦ (q.symm v : N)
  have hιc : Continuous ι := continuous_subtype_val.comp q.symm.continuous
  have hι0 : ∀ v, h (ι v) = 0 := fun v ↦
    (connectedComponentIn_subset _ _ (q.symm v).2 : ι v ∈ {y | h y = 0})
  have hmem : ∀ v, ι v ∈ range hc.levelPoint := fun v ↦
    hc.range_levelPoint.symm.subset ⟨hCΩ (hι0 v), hι0 v⟩
  choose g hg using hmem
  have hgc : Continuous g := hc.isEmbedding_levelPoint.continuous_iff.2 (by
    rw [show hc.levelPoint ∘ g = ι from funext hg]
    exact hιc)
  have hgi : Function.Injective g := fun v w e ↦
    q.symm.injective (Subtype.ext (show ι v = ι w by rw [← hg, ← hg, e]))
  have : LocallyConnectedSpace hc.clock.Section :=
    ChartedSpace.locallyConnectedSpace (EuclideanSpace ℝ (Fin 2)) _
  have : PreconnectedSpace S2 := Subtype.preconnectedSpace
    (isConnected_sphere one_lt_rank_space (0 : EuclideanSpace ℝ (Fin 3)) zero_le_one).isPreconnected
  have hgo : IsOpen (range g) := by
    obtain ⟨v₀⟩ : Nonempty S2 := ⟨⟨EuclideanSpace.single 0 1, by simp⟩⟩
    rw [show range g = connectedComponent (g v₀) from ?_]
    · exact isOpen_connectedComponent
    refine Subset.antisymm
      ((isPreconnected_range hgc).subset_connectedComponent (mem_range_self v₀)) fun y hy ↦ ?_
    have hyS : hc.levelPoint y ∈ S := by
      rw [show S = connectedComponentIn {y | h y = 0} (ι v₀) from
        connectedComponentIn_eq (q.symm v₀).2]
      refine (isPreconnected_connectedComponent.image _
        hc.isEmbedding_levelPoint.continuous.continuousOn).subset_connectedComponentIn
        ⟨g v₀, mem_connectedComponent, hg v₀⟩ ?_ (mem_image_of_mem _ hy)
      rintro _ ⟨z, -, rfl⟩
      exact hc.height_levelPoint z
    refine ⟨q ⟨_, hyS⟩, hc.isEmbedding_levelPoint.injective ?_⟩
    rw [hg]
    simp [ι]
  have hgo' : IsOpenEmbedding g := ⟨(hgc.isClosedEmbedding hgi).isEmbedding, hgo⟩
  have hcol : IsOpenEmbedding hc.collar :=
    .of_continuous_injective_isOpenMap hc.isLocalDiffeomorph_collar.contMDiff.continuous
      hc.injective_collar hc.isLocalDiffeomorph_collar.isLocalHomeomorph.isOpenMap
  let σ : Ioo (-1 : ℝ) 1 → ℝ := fun s ↦ -(s : ℝ)
  have hσ : IsOpenEmbedding σ :=
    (Homeomorph.neg ℝ).isOpenEmbedding.comp isOpen_Ioo.isOpenEmbedding_subtypeVal
  refine ⟨fun p ↦ hc.collar (g p.1, σ p.2), hcol.comp (hgo'.prodMap hσ), ?_, fun v s ↦ ?_⟩
  · refine Subset.antisymm ?_ fun y hy ↦ ⟨q ⟨y, hy⟩, ?_⟩
    · rintro _ ⟨v, rfl⟩
      simp only [σ, neg_zero, hc.collar_zero, hg]
      exact (q.symm v).2
    · simp only [σ, neg_zero, hc.collar_zero, hg]
      simp [ι]
  · have hpos : ∀ t : ℝ, 0 ≤ Canon.collarHeight δ t ↔ 0 ≤ t := fun t ↦ by
      have hk : 0 < δ * (2 / Real.pi) := by positivity
      rw [Canon.collarHeight, ← mul_assoc, mul_nonneg_iff_right_nonneg_of_pos hk]
      simp
    have hzero : ∀ t : ℝ, Canon.collarHeight δ t = 0 ↔ t = 0 := fun t ↦ by
      simp [Canon.collarHeight, hδ.ne', Real.pi_ne_zero]
    simp only [hc.height_collar, hpos, hzero, σ, neg_nonneg, neg_eq_zero, and_self]

/-- The collar of a sphere of a system shows the zeros near it to be that sphere. -/
theorem IsSphereSystem.eventually_mem_zeros (hh : IsSphereSystem h) {x : N} (hx : h x = 0) :
    ∀ᶠ y in 𝓝 x, h y = 0 → y ∈ connectedComponentIn {z | h z = 0} x := by
  obtain ⟨c, hc, hmid, hs⟩ := hh.exists_collar hx
  obtain ⟨v₀, hv₀⟩ := hmid.symm.subset
    (mem_connectedComponentIn (F := {z | h z = 0}) hx)
  filter_upwards [hc.isOpen_range.mem_nhds ⟨_, hv₀⟩] with y hy h0
  obtain ⟨⟨v, s⟩, rfl⟩ := hy
  rw [← hmid]
  refine ⟨v, ?_⟩
  rw [show (⟨0, by simp⟩ : Ioo (-1 : ℝ) 1) = s from Subtype.ext ((hs v s).2.1 h0).symm]

/-- A piece is open in the side. -/
theorem IsSphereSystem.eventually_mem_piece (hh : IsSphereSystem h) {x y : N}
    (hy : y ∈ piece h x) : ∀ᶠ z in 𝓝 y, 0 ≤ h z → z ∈ piece h x := by
  have hy0 : 0 ≤ h y := connectedComponentIn_subset {z | 0 ≤ h z} x hy
  rw [piece_eq_of_mem hy]
  rcases hy0.lt_or_eq with hpos | hzero
  · have : LocallyConnectedSpace N :=
      ChartedSpace.locallyConnectedSpace (EuclideanSpace ℝ (Fin 3)) N
    have ho : IsOpen {z | 0 < h z} := isOpen_lt continuous_const hh.contMDiff.continuous
    filter_upwards [ho.connectedComponentIn.mem_nhds (mem_connectedComponentIn hpos)] with z hz _
    exact connectedComponentIn_mono y (fun w hw ↦ le_of_lt (show 0 < h w from hw)) hz
  · obtain ⟨c, hc, hmid, hs⟩ := hh.exists_collar hzero.symm
    obtain ⟨v₀, hv₀⟩ := hmid.symm.subset
      (mem_connectedComponentIn (F := {z | h z = 0}) hzero.symm)
    filter_upwards [hc.isOpen_range.mem_nhds ⟨_, hv₀⟩] with z hz hz0
    obtain ⟨⟨v, s⟩, rfl⟩ := hz
    refine collar_mem_piece hc.continuous (fun v s ↦ (hs v s).1.2) (v₀ := v₀) ?_ v ((hs v s).1.1 hz0)
    rw [show c (v₀, ⟨0, by simp⟩) = y from hv₀]
    exact mem_connectedComponentIn hy0

end Manifold

end KneserMilnor

end
