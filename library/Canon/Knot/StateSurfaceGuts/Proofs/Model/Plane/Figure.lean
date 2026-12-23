/-
The state curves and the strips near the points of the plane.
-/
import Canon.Knot.StateSurface.Proofs.SurfaceConnected
import Canon.Knot.StateSurfaceGuts.Proofs.Model.Plane.Collars
import Canon.Lemmas.SkeinStructure.Guts.FaceDiscs
import Canon.Lemmas.SkeinStructure.Guts.StripFigure

/-!
# The state curves with the strips

For a connected diagram the state curves with the strips form a connected figure.  In the strip
coordinates of a crossing it is the strip between two lines, and elsewhere it is near each of its
points a state circle with its two sides.

## Main results

* `SkeinStructure.StateSurface.BoxSystem.isPreconnected_faceGraph`
* `SkeinStructure.StateSurface.BoxSystem.stripPlane_mem_faceGraph_iff`
* `SkeinStructure.StateSurface.BoxSystem.exists_sides`
-/

open Set Metric Filter Topology

noncomputable section

namespace SkeinStructure.StateSurface.BoxSystem

open Diagram Diagram.PlaneDiagram SkeinStructure.Guts SkeinStructure.Guts.BoxLeaf

variable {n : ℕ} {D : PlaneDiagram n} (X : BoxSystem D)

/-- The curves of a connected diagram are not empty. -/
theorem nonempty_iUnion_range {P : Diagram.PD} {o : P.Orientation} (h : P.Presents o D)
    (hc : P.IsConnected) : (⋃ i, range (D i)).Nonempty := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exfalso
    obtain ⟨comp, -, -⟩ := id h
    have h0 : P.numCrossings = 0 := Nat.eq_zero_of_not_pos fun hpos => (comp (⟨0, hpos⟩, 0)).elim0
    exact absurd (eq_one_of_isConnected_of_numCrossings_eq_zero h hc h0).1 (by norm_num)
  · exact ⟨_, mem_iUnion.2 ⟨⟨0, hn⟩, mem_range_self 0⟩⟩

/-- The pieces at a crossing: its two corner segments with its strip. -/
theorem isPreconnected_box_corners_union_strip (x : D.crossings) :
    IsPreconnected (X.box x '' cornerSegments ∪ X.strip x) := by
  have hs : IsPreconnected (X.strip x) :=
    (isPreconnected_Icc.prod isPreconnected_Icc).image _ (X.continuous_stripPlane x).continuousOn
  set seg : ℝ → ℝ → EuclideanSpace ℝ (Fin 2) :=
    fun σ u => X.box x ((1 - u) * σ, -(u * σ)) with hseg
  have hcs : X.box x '' cornerSegments = seg 1 '' Icc 0 1 ∪ seg (-1) '' Icc 0 1 := by
    ext q
    constructor
    · rintro ⟨_, ⟨σ, u, hσ, hu, rfl⟩, rfl⟩
      rcases hσ with rfl | rfl
      exacts [.inl ⟨u, hu, rfl⟩, .inr ⟨u, hu, rfl⟩]
    · rintro (⟨u, hu, rfl⟩ | ⟨u, hu, rfl⟩)
      exacts [⟨_, ⟨1, u, .inl rfl, hu, rfl⟩, rfl⟩, ⟨_, ⟨-1, u, .inr rfl, hu, rfl⟩, rfl⟩]
  have hc : ∀ σ, IsPreconnected (seg σ '' Icc 0 1) := fun σ =>
    isPreconnected_Icc.image _ ((X.continuous_box x).comp (by fun_prop)).continuousOn
  have hmeet : ∀ σ : ℝ, |σ| = 1 → (seg σ '' Icc 0 1 ∩ X.strip x).Nonempty := by
    intro σ hσ
    have hσ' := abs_le.1 hσ.le
    have hq := abs_lt.1 (abs_stripPos_lt_one isHeight_bandProfile (p := σ) (t := 0) hσ'
      (by norm_num))
    refine ⟨_, ⟨(1 - σ * stripPos bandProfile σ 0) / 2, ?_, rfl⟩, (σ, 0),
      ⟨hσ', by norm_num, by norm_num⟩, ?_⟩
    · rcases eq_or_eq_neg_of_abs_eq hσ with rfl | rfl <;> constructor <;> linarith
    · simp only [hseg, stripPlane, boxPlane]
      congr 1
      rcases eq_or_eq_neg_of_abs_eq hσ with rfl | rfl <;> ext <;> simp <;> ring
  obtain ⟨a, ha1, ha2⟩ := hmeet 1 (by norm_num)
  obtain ⟨b, hb1, hb2⟩ := hmeet (-1) (by norm_num)
  have h1 := (hc 1).union a ha1 ha2 hs
  have h2 := h1.union b (Or.inr hb2) hb1 (hc (-1))
  have e : X.box x '' cornerSegments ∪ X.strip x =
      seg 1 '' Icc 0 1 ∪ X.strip x ∪ seg (-1) '' Icc 0 1 := by
    rw [hcs, union_right_comm]
  rwa [e]

/-- **The state curves with the strips of a connected diagram are connected.** -/
theorem isPreconnected_faceGraph {P : Diagram.PD} {o : P.Orientation} (h : P.Presents o D)
    (hc : P.IsConnected) : IsPreconnected X.faceGraph := by
  classical
  rw [isPreconnected_closed_iff]
  intro A B hA hB hcover hAne hBne
  by_contra hAB
  have hsep : ∀ q ∈ X.faceGraph, q ∈ A → q ∉ B := fun q hq h1 h2 => hAB ⟨q, hq, h1, h2⟩
  -- the box of a crossing lies on one side
  set T : D.crossings → Set (EuclideanSpace ℝ (Fin 2)) :=
    fun x => X.box x '' cornerSegments ∪ X.strip x
  have hT : ∀ x, T x ⊆ X.faceGraph := fun x => union_subset
    (fun q hq => Or.inl (Or.inr (mem_iUnion.2 ⟨x, hq⟩)))
    fun q hq => Or.inr (mem_iUnion.2 ⟨x, hq⟩)
  have hTside : ∀ x, T x ⊆ A ∨ T x ⊆ B := by
    intro x
    by_contra hno
    rw [not_or, not_subset, not_subset] at hno
    obtain ⟨⟨a, haT, haA⟩, b, hbT, hbB⟩ := hno
    obtain ⟨q, hqT, hqA, hqB⟩ := isPreconnected_closed_iff.1
      (X.isPreconnected_box_corners_union_strip x) A B hA hB ((hT x).trans hcover)
      ⟨b, hbT, (hcover (hT x hbT)).resolve_right hbB⟩
      ⟨a, haT, (hcover (hT x haT)).resolve_left haA⟩
    exact hsep q (hT x hqT) hqA hqB
  set O := (⋃ i, range (D i)) \ ⋃ x, X.box x '' square with hO
  have hsq : ∀ x, IsClosed (X.box x '' square) := fun x =>
    ((isCompact_Icc.prod isCompact_Icc).image (X.continuous_box x)).isClosed
  set C : Set (EuclideanSpace ℝ (Fin 2)) → Set (EuclideanSpace ℝ (Fin 2)) := fun A =>
    closure O ∩ A ∪ ⋃ x ∈ {x | T x ⊆ A}, X.box x '' square with hC
  have hCclosed : ∀ A, IsClosed A → IsClosed (C A) := fun A hA =>
    (isClosed_closure.inter hA).union ((Set.toFinite _).isClosed_biUnion fun x _ => hsq x)
  have hOS : O ⊆ X.stateCurves := fun q hq => Or.inl hq
  have hclO : closure O ⊆ X.faceGraph :=
    (closure_minimal hOS X.isCompact_stateCurves.isClosed).trans subset_union_left
  have hR : closure O ⊆ ⋃ i, range (D i) := closure_minimal sdiff_subset
    (isCompact_iUnion fun i => by
      simpa using isCompact_image_periodic D i isClosed_univ fun _ _ _ => trivial).isClosed
  -- a point of a box and of the rest is in its piece
  have hin : ∀ x, ∀ q ∈ closure O, q ∈ X.box x '' square → q ∈ T x := by
    rintro x q hq ⟨P, hP, rfl⟩
    rcases closure_minimal hOS X.isCompact_stateCurves.isClosed hq with ⟨-, hn⟩ | hcs
    · exact absurd ((mem_iUnion.2 ⟨x, P, hP, rfl⟩ : X.box x P ∈ ⋃ y, X.box y '' square)) hn
    · obtain ⟨y, P', hP', e⟩ := mem_iUnion.1 hcs
      have hP'w : P' ∈ wide := by
        obtain ⟨σ, u, hσ, hu, rfl⟩ := hP'
        rw [← cornerPath_of_mem hu]
        exact cornerPath_mem_wide hσ ⟨by linarith [hu.1], by linarith [hu.2]⟩
      by_cases hyx : y = x
      · subst hyx
        exact Or.inl ⟨P', hP', e⟩
      · exact absurd ⟨P, square_subset_wide hP, rfl⟩
          (disjoint_left.1 (X.disjoint_box hyx) ⟨P', hP'w, e⟩)
  have hcov : (⋃ i, range (D i)) ⊆ C A ∪ C B := by
    intro q hq
    by_cases hb : q ∈ ⋃ x, X.box x '' square
    · obtain ⟨x, hx⟩ := mem_iUnion.1 hb
      rcases hTside x with h' | h'
      exacts [Or.inl (Or.inr (mem_biUnion h' hx)), Or.inr (Or.inr (mem_biUnion h' hx))]
    · have : q ∈ closure O := subset_closure ⟨hq, hb⟩
      rcases hcover (hclO this) with h' | h'
      exacts [Or.inl (Or.inl ⟨this, h'⟩), Or.inr (Or.inl ⟨this, h'⟩)]
  have hne : ∀ A : Set (EuclideanSpace ℝ (Fin 2)), (∀ x, T x ⊆ A ∨ ∀ q ∈ T x, q ∉ A) →
      (X.faceGraph ∩ A).Nonempty → ((⋃ i, range (D i)) ∩ C A).Nonempty := by
    intro A hdich ⟨q, hq, hqA⟩
    have hTq : ∀ x, q ∈ T x → ((⋃ i, range (D i)) ∩ C A).Nonempty := fun x hqx =>
      ⟨x, mem_iUnion.2 ⟨X.overComp x, X.overParam x, X.apply_over x⟩, Or.inr (mem_biUnion
        ((hdich x).resolve_right fun hno => hno q hqx hqA)
        ⟨(0, 0), ⟨⟨by norm_num, by norm_num⟩, by norm_num, by norm_num⟩, X.box_zero x⟩)⟩
    rcases hq with (hqO | hqc) | hqs
    · exact ⟨q, hqO.1, Or.inl ⟨subset_closure hqO, hqA⟩⟩
    · obtain ⟨x, hx⟩ := mem_iUnion.1 hqc
      exact hTq x (Or.inl hx)
    · obtain ⟨x, hx⟩ := mem_iUnion.1 hqs
      exact hTq x (Or.inr hx)
  obtain ⟨q, hq, hqA, hqB⟩ := isPreconnected_closed_iff.1
    (isPreconnected_iUnion_range_of_presents h hc) (C A) (C B) (hCclosed A hA) (hCclosed B hB) hcov
    (hne A (fun x => (hTside x).imp id fun h' q hq hqA => hsep q (hT x hq) hqA (h' hq)) hAne)
    (hne B (fun x => (hTside x).symm.imp id fun h' q hq => hsep q (hT x hq) (h' hq)) hBne)
  rcases hqA with ⟨hqO, hqA⟩ | hqA <;> rcases hqB with ⟨hqO', hqB⟩ | hqB
  · exact hsep q (hclO hqO) hqA hqB
  · obtain ⟨x, hxB, hx⟩ := mem_iUnion₂.1 hqB
    exact hsep q (hclO hqO) hqA (hxB (hin x q hqO hx))
  · obtain ⟨x, hxA, hx⟩ := mem_iUnion₂.1 hqA
    exact hsep q (hclO hqO') (hxA (hin x q hqO' hx)) hqB
  · obtain ⟨x, hxA, hx⟩ := mem_iUnion₂.1 hqA
    obtain ⟨y, hyB, hy⟩ := mem_iUnion₂.1 hqB
    by_cases hxy : x = y
    · subst hxy
      obtain ⟨t, ht⟩ : (T x).Nonempty := ⟨_, Or.inr ⟨(0, 0), ⟨by norm_num, by norm_num⟩, rfl⟩⟩
      exact hsep t (hT x ht) (hxA ht) (hyB ht)
    · exact disjoint_left.1 (X.disjoint_box hxy) (image_mono square_subset_wide hx)
        (image_mono square_subset_wide hy)

/-- The graph of a connected diagram has a point. -/
theorem faceGraph_nonempty {P : Diagram.PD} {o : P.Orientation} (h : P.Presents o D)
    (hc : P.IsConnected) : X.faceGraph.Nonempty := by
  obtain ⟨q, hq⟩ := nonempty_iUnion_range h hc
  by_cases hb : q ∈ ⋃ x, X.box x '' square
  · obtain ⟨x, -⟩ := mem_iUnion.1 hb
    exact ⟨_, Or.inr (mem_iUnion.2 ⟨x, (0, 0), ⟨by norm_num, by norm_num⟩, rfl⟩)⟩
  · exact ⟨q, Or.inl (Or.inl ⟨hq, hb⟩)⟩

/-- **In the strip coordinates the graph is the strip between the two lines.** -/
theorem stripPlane_mem_faceGraph_iff (x : D.crossings) {P : ℝ × ℝ} (hP : P ∈ StripFigure.window) :
    X.stripPlane x P ∈ X.faceGraph ↔ P ∈ StripFigure.figure := by
  obtain ⟨p, t⟩ := P
  obtain ⟨hp, ht⟩ := hP
  have hp6 : |p| ≤ 6 / 5 := (abs_lt.2 hp).le
  have ht7 : |t| ≤ 7 / 2 := (abs_lt.2 ht).le
  refine ⟨fun h => ?_, ?_⟩
  · by_contra hno
    simp only [StripFigure.figure, mem_ofPred_eq, not_or, not_and, not_le] at hno
    exact X.stripPlane_notMem_faceGraph x hp6 ht7 hno.1
      ((lt_or_ge 1 |p|).imp_right fun h' => hno.2 h') h
  · rintro (h | ⟨h1, h2⟩)
    · exact Or.inl ((X.stripPlane_mem_stateCurves_iff_of_mem x hp6 ht7).2 h)
    · exact Or.inr (mem_iUnion.2 ⟨x, _, mk_mem_prod (abs_le.1 h1) (abs_le.1 h2), rfl⟩)

/-- The strip coordinates of a crossing cover its strip. -/
theorem strip_subset_image_window (x : D.crossings) :
    X.strip x ⊆ X.stripPlane x '' StripFigure.window :=
  image_mono (prod_mono (Icc_subset_Ioo (by norm_num) (by norm_num))
    (Icc_subset_Ioo (by norm_num) (by norm_num)))

/-- **Off the strips** the graph is near each of its points one state circle, and on either side of
it lies a connected set off the graph. -/
theorem exists_sides (S : X.StateDiscs) {y : EuclideanSpace ℝ (Fin 2)} (hy : y ∈ X.faceGraph)
    (hx : ∀ x, y ∉ X.stripPlane x '' StripFigure.window) :
    ∃ (j : Fin S.count) (w : ℂ) (N : Set ℂ), ‖w‖ = 1 ∧ S.param j w = y ∧ IsOpen N ∧ w ∈ N ∧
      (∀ v ∈ N, S.param j v ∈ X.faceGraph ↔ ‖v‖ = 1) ∧
      ∀ b, ∃ T : Set ℂ, IsPreconnected T ∧ T ⊆ circleSide b ∧
        S.param j '' T ⊆ X.faceGraphᶜ ∧ N ∩ circleSide b ⊆ T := by
  have hst : ∀ x, y ∉ X.strip x := fun x h => hx x (X.strip_subset_image_window x h)
  have hys : y ∈ X.stateCurves := hy.resolve_right fun h => by
    obtain ⟨x, hx'⟩ := mem_iUnion.1 h
    exact hst x hx'
  obtain ⟨j, hj⟩ := mem_iUnion.1 (S.iUnion_eq ▸ hys)
  obtain ⟨w, hw, rfl⟩ := hj
  set U : Set ℂ := S.param j ⁻¹'
    ((⋃ x, X.strip x) ∪ ⋃ k ∈ {k | k ≠ j}, S.param k '' sphere 0 1)ᶜ
  have hUo : IsOpen U := ((isClosed_iUnion_of_finite fun x => (X.isCompact_strip x).isClosed).union
    ((Set.toFinite _).isClosed_biUnion fun k _ =>
      ((isCompact_sphere 0 1).image (S.param k).continuous).isClosed)).isOpen_compl.preimage
        (S.param j).continuous
  have hwU : w ∈ U := by
    rintro (h | h)
    · obtain ⟨x, hx'⟩ := mem_iUnion.1 h
      exact hst x hx'
    · obtain ⟨k, hk, hk'⟩ := mem_iUnion₂.1 h
      exact disjoint_left.1 (S.disjoint (Ne.symm hk)) (mem_image_of_mem _ hw) hk'
  have hUF : ∀ v ∈ U, S.param j v ∈ X.faceGraph ↔ ‖v‖ = 1 := by
    intro v hv
    refine ⟨fun h => ?_, fun h => Or.inl (S.iUnion_eq ▸ mem_iUnion.2
      ⟨j, v, mem_sphere_zero_iff_norm.2 h, rfl⟩)⟩
    rcases h with h | h
    · obtain ⟨k, hk⟩ := mem_iUnion.1 (S.iUnion_eq ▸ h)
      by_cases hkj : k = j
      · subst hkj
        obtain ⟨v', hv', e⟩ := hk
        exact (S.param k).injective e ▸ mem_sphere_zero_iff_norm.1 hv'
      · exact (hv (Or.inr (mem_biUnion (show k ∈ {k | k ≠ j} from hkj) hk))).elim
    · exact (hv (Or.inl h)).elim
  have hw1 := mem_sphere_zero_iff_norm.1 hw
  obtain ⟨N₁, hN₁, T₁, hT₁, hc₁, hNT₁⟩ := exists_halfNhd true hw1 (hUo.mem_nhds hwU)
  obtain ⟨N₂, hN₂, T₂, hT₂, hc₂, hNT₂⟩ := exists_halfNhd false hw1 (hUo.mem_nhds hwU)
  refine ⟨j, w, interior (N₁ ∩ N₂) ∩ U, hw1, rfl, isOpen_interior.inter hUo,
    ⟨mem_interior_iff_mem_nhds.2 (Filter.inter_mem hN₁ hN₂), hwU⟩, fun v hv => hUF v hv.2,
    fun b => ?_⟩
  have hoff : ∀ {T : Set ℂ} {b : Bool}, T ⊆ U ∩ circleSide b →
      S.param j '' T ⊆ X.faceGraphᶜ := by
    rintro T b hT _ ⟨v, hv, rfl⟩ h
    have h1 := (hUF v (hT hv).1).1 h
    have h2 := (hT hv).2
    cases b <;> simp [circleSide, h1] at h2
  cases b
  · exact ⟨T₂, hc₂, fun v hv => (hT₂ hv).2, hoff hT₂,
      fun v hv => hNT₂ ⟨(interior_subset hv.1.1).2, hv.2⟩⟩
  · exact ⟨T₁, hc₁, fun v hv => (hT₁ hv).2, hoff hT₁,
      fun v hv => hNT₁ ⟨(interior_subset hv.1.1).1, hv.2⟩⟩

end SkeinStructure.StateSurface.BoxSystem

end
