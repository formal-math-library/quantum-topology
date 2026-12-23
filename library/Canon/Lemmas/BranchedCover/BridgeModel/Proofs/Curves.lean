/-
The circles over the arcs and loops of bridge data and their crossing charts.
-/
import Canon.Lemmas.BranchedCover.BridgeModel.Proofs.BranchChart
import Canon.Lemmas.BranchedCover.BridgeModel.Proofs.Diagram
import Canon.Lemmas.BranchedCover.CrossingLift

/-!
# The circles upstairs and their crossings

Over laminar arcs and loops there are circles, through any chosen lift of a point of each loop.
Near a point of one of them their union is the preimage of the plane curve under it.  So two plane
curves which cross in a chart off the ends of the arcs cross upstairs, and so do two arcs which
leave a common end in opposite directions.

## Main results

* `BranchedCover.BridgeModel.BridgeData.exists_areOverArcs`: the circles.
* `BranchedCover.BridgeModel.BridgeData.exists_isCrossingChart_of_chart`: a crossing off the ends.
* `BranchedCover.BridgeModel.BridgeData.exists_isCrossingChart_of_end`: a crossing at an end.
-/

open Set Metric Manifold Manifold3 Topology Filter

noncomputable section

namespace BranchedCover.BridgeModel

/-- A point of the circle as a point of the closed disc. -/
def rimPoint (u : Circle) : closedBall (0 : ℂ) 1 :=
  ⟨u, mem_closedBall_zero_iff.2 (Circle.norm_coe u).le⟩

theorem isEmbedding_rimPoint : IsEmbedding rimPoint :=
  IsEmbedding.of_comp (continuous_induced_rng.2 continuous_subtype_val) continuous_subtype_val
    IsEmbedding.subtypeVal

theorem range_rimPoint : range rimPoint = {z : closedBall (0 : ℂ) 1 | ‖(z : ℂ)‖ = 1} := by
  ext z
  exact ⟨fun ⟨u, hu⟩ => hu ▸ Circle.norm_coe u,
    fun hz => ⟨⟨z, mem_sphere_zero_iff_norm.2 hz⟩, rfl⟩⟩

/-- Near a point of one of finitely many closed disjoint sets their union is that set. -/
theorem eventually_mem_iUnion_iff {ι Y : Type*} [TopologicalSpace Y] [Finite ι] {C : ι → Set Y}
    (hC : ∀ i, IsClosed (C i)) (hd : Pairwise fun i j => Disjoint (C i) (C j)) {i : ι} {y : Y}
    (hy : y ∈ C i) : ∀ᶠ x in 𝓝 y, x ∈ (⋃ j, C j) ↔ x ∈ C i := by
  have h : ∀ᶠ x in 𝓝 y, ∀ j, j ≠ i → x ∉ C j := eventually_all.2 fun j => by
    by_cases hj : j = i
    · exact Eventually.of_forall fun _ h => absurd hj h
    · filter_upwards [(hC j).isOpen_compl.mem_nhds (disjoint_right.1 (hd hj) hy)] with x hx _
      exact hx
  filter_upwards [h] with x hx
  refine ⟨fun hxU => ?_, fun hxi => mem_iUnion.2 ⟨i, hxi⟩⟩
  obtain ⟨j, hj⟩ := mem_iUnion.1 hxU
  by_contra hne
  exact hx j (fun e => hne (e ▸ hj)) hj

namespace BridgeData

variable {g : ℕ} (D : BridgeData (g + 1)) {Y : Type*} [TopologicalSpace Y] [T2Space Y]
  {π : Y → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1}

/-- The loops avoid the ends of the arcs. -/
theorem equatorPoint_notMem_carrier_of_rim {A : Fin (g + 1) → Set ℂ}
    {u : Fin (g + 1) → Bool → ℂ} (hA : ∀ i, Jordan.IsArc (A i) (u i false) (u i true))
    (hP : D.points = range fun e : Fin (g + 1) × Bool => dir (u e.1 e.2))
    {r : Fin (g + 1)} {J : Set (Fin (g + 1))} {Δ : Fin (g + 1) → closedBall (0 : ℂ) 1 → ℂ}
    (hl : IsLaminar A r J Δ) {j : Fin (g + 1)} (hj : j ∈ J) (v : Circle) :
    equatorPoint (Δ j (rimPoint v)) ∉ D.carrier := fun h => by
  rw [D.equatorPoint_mem_carrier_iff g.succ_pos, hP] at h
  obtain ⟨⟨i, b⟩, e⟩ := h
  have hmem : Δ j (rimPoint v) ∈ A i := by
    rw [← dir_injective e]
    cases b
    exacts [(hA i).left_mem, (hA i).right_mem]
  rcases hl.side j hj i with h' | h'
  · exact disjoint_left.1 h' hmem (mem_range_self _)
  · obtain ⟨z, hz, e'⟩ := h' hmem
    rw [(hl.isEmbedding j hj).injective e'] at hz
    exact (hz : ‖(rimPoint v : ℂ)‖ < 1).ne (Circle.norm_coe v)

/-- **The circles.**  Circles over the arcs other than the root and over the loops, the latter
through chosen lifts of points of the loops and covering them once. -/
theorem exists_areOverArcs (hπ : IsDoubleBranchedCover π D.carrier) {ε ε' : ℤˣ} (hne : ε ≠ ε')
    {A : Fin (g + 1) → Set ℂ} {u : Fin (g + 1) → Bool → ℂ}
    (hA : ∀ i, Jordan.IsArc (A i) (u i false) (u i true))
    (hd : Pairwise fun i j => Disjoint (A i) (A j))
    (hP : D.points = range fun e : Fin (g + 1) × Bool => dir (u e.1 e.2))
    (hcar : ∀ x, ClosedBall.hemisphere ε x ∈ D.carrier ↔ x.val ∈ D.bridges A)
    {r : Fin (g + 1)} {J : Set (Fin (g + 1))} {Δ : Fin (g + 1) → closedBall (0 : ℂ) 1 → ℂ}
    (hl : IsLaminar A r J Δ) (s : Fin g ≃ {i : Fin (g + 1) // i ≠ r}) (y₀ : Fin g → Y)
    (hy₀ : ∀ a, (s a).1 ∈ J → ∃ v, π (y₀ a) = equatorPoint (Δ (s a).1 (rimPoint v))) :
    ∃ γ : Fin g → Circle → Y, AreOverArcs π A r J Δ s γ ∧ ∀ a, (s a).1 ∈ J →
      (∀ v, π (γ a v) = equatorPoint (Δ (s a).1 (rimPoint v))) ∧ y₀ a ∈ range (γ a) := by
  have hex : ∀ a, ∃ γ : Circle → Y, IsEmbedding γ ∧
      ((s a).1 ∉ J → range γ = π ⁻¹' (equatorPoint '' A (s a).1)) ∧
      ((s a).1 ∈ J → (∀ v, π (γ v) = equatorPoint (Δ (s a).1 (rimPoint v))) ∧
        y₀ a ∈ range γ) := by
    intro a
    by_cases hj : (s a).1 ∈ J
    · obtain ⟨F, hF, -, -, -, hFp, hall⟩ := D.exists_discs_of_loop hπ hne
        (fun i => (hA i).isCompact) hcar (hl.isEmbedding _ hj) (hl.side _ hj)
      obtain ⟨v, hv⟩ := hy₀ a hj
      obtain ⟨b, z, hz, e⟩ := mem_iUnion.1 (hall (a := y₀ a)
        ⟨_, mem_image_of_mem _ (show ‖(rimPoint v : ℂ)‖ = 1 from Circle.norm_coe v), hv.symm⟩)
      obtain ⟨w, rfl⟩ := range_rimPoint.ge hz
      exact ⟨F b ∘ rimPoint, (hF b).comp isEmbedding_rimPoint, fun h => absurd hj h,
        fun _ => ⟨fun v => hFp b _ (Circle.norm_coe v), w, e⟩⟩
    · obtain ⟨F, hF, -, -, hrim⟩ := D.exists_disc_of_arc hπ hne hA hd hP hcar (s a).1
      exact ⟨F ∘ rimPoint, hF.comp isEmbedding_rimPoint,
        fun _ => by rw [range_comp, range_rimPoint, hrim], fun h => absurd h hj⟩
  choose γ hγ harc hloop using hex
  refine ⟨γ, ⟨hγ, harc, fun a hj => range_subset_iff.2 fun v => ?_⟩, hloop⟩
  exact ⟨_, mem_image_of_mem _ (show ‖(rimPoint v : ℂ)‖ = 1 from Circle.norm_coe v),
    ((hloop a hj).1 v).symm⟩

section
variable {A : Fin (g + 1) → Set ℂ} {r : Fin (g + 1)} {J : Set (Fin (g + 1))}
  {Δ : Fin (g + 1) → closedBall (0 : ℂ) 1 → ℂ} {s : Fin g ≃ {i : Fin (g + 1) // i ≠ r}}
  {γ : Fin g → Circle → Y}

omit D

/-- Near a point of a circle over an arc the circles are the preimage of the arc. -/
theorem eventually_mem_circles_iff_arc (hγ : AreOverArcs π A r J Δ s γ)
    (hdis : Pairwise fun a b => Disjoint (range (γ a)) (range (γ b))) {a : Fin g}
    (ha : (s a).1 ∉ J) {y : Y} (hy : y ∈ range (γ a)) :
    ∀ᶠ x in 𝓝 y, x ∈ (⋃ b, range (γ b)) ↔ π x ∈ equatorPoint '' A (s a).1 := by
  filter_upwards [eventually_mem_iUnion_iff
    (fun b => (isCompact_range (hγ.isEmbedding b).continuous).isClosed) hdis hy] with x hx
  rw [hx, hγ.range_eq a ha, mem_preimage]

end

/-- Near a point of a circle over a loop the circles are the preimage of the loop. -/
theorem eventually_mem_circles_iff_loop (hπ : IsDoubleBranchedCover π D.carrier)
    {A : Fin (g + 1) → Set ℂ} {u : Fin (g + 1) → Bool → ℂ}
    (hA : ∀ i, Jordan.IsArc (A i) (u i false) (u i true))
    (hP : D.points = range fun e : Fin (g + 1) × Bool => dir (u e.1 e.2))
    {r : Fin (g + 1)} {J : Set (Fin (g + 1))} {Δ : Fin (g + 1) → closedBall (0 : ℂ) 1 → ℂ}
    (hl : IsLaminar A r J Δ) {s : Fin g ≃ {i : Fin (g + 1) // i ≠ r}} {γ : Fin g → Circle → Y}
    (hγ : AreOverArcs π A r J Δ s γ)
    (hdis : Pairwise fun a b => Disjoint (range (γ a)) (range (γ b))) {a : Fin g}
    (ha : (s a).1 ∈ J) (hlift : ∀ v, π (γ a v) = equatorPoint (Δ (s a).1 (rimPoint v))) {y : Y}
    (hy : y ∈ range (γ a)) :
    ∀ᶠ x in 𝓝 y, x ∈ (⋃ b, range (γ b)) ↔
      π x ∈ equatorPoint '' (Δ (s a).1 '' {z | ‖(z : ℂ)‖ = 1}) := by
  obtain ⟨v, rfl⟩ := hy
  have hc : IsEmbedding fun v => equatorPoint (Δ (s a).1 (rimPoint v)) :=
    isEmbedding_equatorPoint.comp ((hl.isEmbedding _ ha).comp isEmbedding_rimPoint)
  filter_upwards [eventually_mem_iUnion_iff
    (fun b => (isCompact_range (hγ.isEmbedding b).continuous).isClosed) hdis (mem_range_self v),
    eventually_mem_range_iff hπ hc (hγ.isEmbedding a).continuous hlift
      (D.equatorPoint_notMem_carrier_of_rim hA hP hl ha v)] with x hx hx'
  rw [hx, hx', ← range_rimPoint, ← range_comp, ← range_comp]
  rfl

omit [TopologicalSpace Y] [T2Space Y] in
theorem inter_eq_preimage_equator :
    π ⁻¹' range (ClosedBall.hemisphere (n := 3) (-1)) ∩
      π ⁻¹' range (ClosedBall.hemisphere (n := 3) 1) = π ⁻¹' equator := by
  rw [← preimage_inter, inter_comm]
  rfl

omit [T2Space Y] in
/-- **A crossing off the ends.**  Two plane curves crossing in a chart off the ends of the arcs
give a crossing chart of the sets which are their preimages near the point. -/
theorem exists_isCrossingChart_of_chart (hπ : IsDoubleBranchedCover π D.carrier) {c : ℂ → ℂ}
    (hc : IsEmbedding c) (hB : ∀ z, dir (c z) ∉ D.points) {Ca Cb : Set ℂ}
    (hCa : ∀ᶠ w in 𝓝 0, c w ∈ Ca ↔ w.im = 0) (hCb : ∀ᶠ w in 𝓝 0, c w ∈ Cb ↔ w.re = 0)
    {y : Y} (hy : π y = equatorPoint (c 0)) {A B : Set Y}
    (hA : ∀ᶠ x in 𝓝 y, x ∈ A ↔ π x ∈ equatorPoint '' Ca)
    (hB' : ∀ᶠ x in 𝓝 y, x ∈ B ↔ π x ∈ equatorPoint '' Cb) :
    ∃ cc, IsCrossingChart (π ⁻¹' range (ClosedBall.hemisphere (n := 3) (-1)) ∩
      π ⁻¹' range (ClosedBall.hemisphere (n := 3) 1)) A B y cc := by
  have hc' := isEmbedding_equatorPoint.comp hc
  obtain ⟨G, hG, hG0, hGp, W, hW, hWeq⟩ := exists_plane_lift hπ hc'
    (fun z hz => hB z ((D.equatorPoint_mem_carrier_iff g.succ_pos _).1 hz)) hy
  have hopen : IsOpen (range c) := by
    rw [← image_univ]
    exact Complex.isOpen_image_of_continuousOn_of_injOn isOpen_univ hc.continuous.continuousOn
      hc.injective.injOn
  obtain ⟨V, hV, hVeq⟩ := isOpen_preimage_image_equatorPoint hopen
  have ht : Tendsto G (𝓝 0) (𝓝 y) := hG0 ▸ hG.continuous.continuousAt
  obtain ⟨cc, hcc⟩ := exists_isCrossingChart_of_plane (S := π ⁻¹' equator) (A := A) (B' := B) hG
    (hW.inter (hV.preimage (continuous_of_isDoubleBranchedCover hπ)))
    (by rw [hWeq, range_comp, hVeq, preimage_inter, inter_assoc]) (by
      filter_upwards [hCa, hCb, ht.eventually hA, ht.eventually hB'] with w h1 h2 h3 h4
      rw [h3, h4, hGp, Function.comp_apply, equatorPoint_injective.mem_set_image,
        equatorPoint_injective.mem_set_image]
      exact ⟨h1, h2⟩)
  rw [inter_eq_preimage_equator]
  exact ⟨cc, hG0 ▸ hcc⟩

/-- **A crossing at an end.**  Two plane arcs which leave an end along the positive and the
negative real axis of a chart give a crossing chart of the sets which are their preimages near
the point over the end. -/
theorem exists_isCrossingChart_of_end (hπ : IsDoubleBranchedCover π D.carrier) {c : ℂ → ℂ}
    (hc : IsEmbedding c) (h0 : dir (c 0) ∈ D.points) (hB : ∀ z, z ≠ 0 → dir (c z) ∉ D.points)
    {Ca Cb : Set ℂ} (hCa : ∀ᶠ w in 𝓝 0, c w ∈ Ca ↔ w.im = 0 ∧ 0 ≤ w.re)
    (hCb : ∀ᶠ w in 𝓝 0, c w ∈ Cb ↔ w.im = 0 ∧ w.re ≤ 0)
    {y : Y} (hy : π y = equatorPoint (c 0)) {A B : Set Y}
    (hA : ∀ᶠ x in 𝓝 y, x ∈ A ↔ π x ∈ equatorPoint '' Ca)
    (hB' : ∀ᶠ x in 𝓝 y, x ∈ B ↔ π x ∈ equatorPoint '' Cb) :
    ∃ cc, IsCrossingChart (π ⁻¹' range (ClosedBall.hemisphere (n := 3) (-1)) ∩
      π ⁻¹' range (ClosedBall.hemisphere (n := 3) 1)) A B y cc := by
  obtain ⟨G, hG, hGp, hGr⟩ := D.exists_branchChart hπ hc h0 hB
  have hG0 : G 0 = y := (existsUnique_of_mem hπ
    ((D.equatorPoint_mem_carrier_iff g.succ_pos _).2 h0)).unique (by simp [hGp]) hy
  have hopen : IsOpen (range c) := by
    rw [← image_univ]
    exact Complex.isOpen_image_of_continuousOn_of_injOn isOpen_univ hc.continuous.continuousOn
      hc.injective.injOn
  obtain ⟨V, hV, hVeq⟩ := isOpen_preimage_image_equatorPoint hopen
  have ht : Tendsto G (𝓝 0) (𝓝 y) := hG0 ▸ hG.continuous.continuousAt
  have hsq : Tendsto (fun w : ℂ => w ^ 2) (𝓝 0) (𝓝 0) := by
    simpa using (continuous_pow 2).tendsto (0 : ℂ)
  obtain ⟨cc, hcc⟩ := exists_isCrossingChart_of_plane (S := π ⁻¹' equator) (A := A) (B' := B) hG
    (hV.preimage (continuous_of_isDoubleBranchedCover hπ))
    (by rw [hGr, hVeq, preimage_inter]) (by
      filter_upwards [hsq.eventually hCa, hsq.eventually hCb, ht.eventually hA,
        ht.eventually hB'] with w h1 h2 h3 h4
      rw [h3, h4, hGp, equatorPoint_injective.mem_set_image, equatorPoint_injective.mem_set_image,
        h1, h2, pow_two, Complex.mul_im, Complex.mul_re]
      constructor <;> constructor
      · rintro ⟨h, h'⟩
        rcases mul_eq_zero.1 (show w.re * w.im = 0 by linarith) with e | e
        · rw [e] at h'; nlinarith
        · exact e
      · rintro e
        rw [e]
        constructor <;> nlinarith
      · rintro ⟨h, h'⟩
        rcases mul_eq_zero.1 (show w.re * w.im = 0 by linarith) with e | e
        · exact e
        · rw [e] at h'; nlinarith
      · rintro e
        rw [e]
        constructor <;> nlinarith)
  rw [inter_eq_preimage_equator]
  exact ⟨cc, hG0 ▸ hcc⟩

end BridgeData

end BranchedCover.BridgeModel
