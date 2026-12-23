/-
The vertices of a simple polyhedron as the nodes of its singular graph.
-/
import Canon.Models.TetrahedralCone

/-!
# The vertices of a simple polyhedron are the nodes of its singular graph

In a simple polyhedron the singular points are those without a neighbourhood homeomorphic to a
disc (`Checks.SpecialSpine.mem_spineSingularSet_iff`).  Here the vertices are shown to be the
singular points near which the set of singular points is not a line.
-/

noncomputable section

open Set Topology SpineModel SpinePointKinds TetrahedralCone

namespace Checks.SpineVertices

variable {X : Type*} [TopologicalSpace X]

/-- Three arcs of the line that leave one point meet again. -/
theorem false_of_arcs {ρ : ℝ} (hρ : 0 < ρ) (G : Fin 3 → Icc 0 ρ → ℝ) (hG : ∀ i, Continuous (G i))
    (hinj : ∀ i j a b, G i a = G j b → (a : ℝ) = b ∧ ((a : ℝ) = 0 ∨ i = j)) {p : ℝ}
    (hp : ∀ i, G i ⟨0, le_rfl, hρ.le⟩ = p) : False := by
  have : PreconnectedSpace (Icc (0 : ℝ) ρ) := Subtype.preconnectedSpace isPreconnected_Icc
  let top : Icc (0 : ℝ) ρ := ⟨ρ, hρ.le, le_rfl⟩
  have hne : ∀ i, G i top ≠ p := fun i h =>
    hρ.ne' (hinj i i top ⟨0, le_rfl, hρ.le⟩ (h.trans (hp i).symm)).1
  have hclash : ∀ i j, i ≠ j → G i top ∉ uIcc p (G j top) := by
    intro i j hij hm
    obtain ⟨b, hb⟩ : G i top ∈ range (G j) :=
      (isPreconnected_range (hG j)).ordConnected.uIcc_subset
        ⟨_, hp j⟩ (mem_range_self top) hm
    exact hij ((hinj i j top b hb.symm).2.resolve_left hρ.ne')
  obtain ⟨i, j, hij, hs⟩ : ∃ i j : Fin 3, i ≠ j ∧ (p < G i top ↔ p < G j top) := by
    by_cases h1 : p < G 0 top ↔ p < G 1 top
    · exact ⟨0, 1, by decide, h1⟩
    by_cases h2 : p < G 0 top ↔ p < G 2 top
    · exact ⟨0, 2, by decide, h2⟩
    exact ⟨1, 2, by decide, by tauto⟩
  have h1 := hclash i j hij
  have h2 := hclash j i hij.symm
  simp only [mem_uIcc, not_or, not_and, not_le] at h1 h2
  rcases (hne i).lt_or_gt with hi | hi
  · have hj : G j top < p := (hne j).lt_of_le (not_lt.1 (mt hs.2 hi.not_gt))
    rcases le_total (G i top) (G j top) with h | h
    · exact absurd hj.le (not_le.2 (h2.2 h))
    · exact absurd hi.le (not_le.2 (h1.2 h))
  · have hj := hs.1 hi
    rcases le_total (G i top) (G j top) with h | h
    · exact absurd h (not_le.2 (h1.1 hi.le))
    · exact absurd h (not_le.2 (h2.1 hj.le))

/-- Four arcs of singular points leave a vertex, and meet nowhere else. -/
theorem exists_rays [T2Space X] {x : X} (h : IsSpinePointOfKind X vertexCone x) {W : Set X}
    (hW : W ∈ 𝓝 x) : ∃ (ρ : ℝ) (hρ : 0 < ρ) (r : Fin 4 → Icc 0 ρ → X),
      (∀ i, Continuous (r i)) ∧ (∀ i, r i ⟨0, le_rfl, hρ.le⟩ = x) ∧ (∀ i a, r i a ∈ W) ∧
      (∀ i (a : Icc 0 ρ), 0 < (a : ℝ) → IsSpinePointOfKind X tripleLine (r i a)) ∧
      ∀ i j (a b : Icc 0 ρ), r i a = r j b → (a : ℝ) = b ∧ ((a : ℝ) = 0 ∨ i = j) := by
  obtain ⟨O, e, c, hO, he, hc, rfl⟩ := exists_local isConeModel_vertexCone vertexCone_eq h
  obtain ⟨ρ, hρ, hball⟩ := Metric.mem_nhds_iff.1
    (hO.isOpenEmbedding_subtypeVal.isOpenMap.image_mem_nhds
      (he.continuous.continuousAt.preimage_mem_nhds hW))
  have hin : ∀ (i : Fin 4) (a : Icc (0 : ℝ) (ρ / 2)), ∃ z : O, e z ∈ W ∧ z.1 = onRay a.2.1 i := by
    intro i a
    refine hball ?_
    rw [Metric.mem_ball, Subtype.dist_eq, hc, dist_zero_right]
    have hn := norm_combination (b := 0) (show i ≠ i + 1 by fin_cases i <;> decide) a.2.1 le_rfl
    simp only [zero_smul, add_zero] at hn
    change ‖a.1 • tetrahedronCorner i‖ < ρ
    rw [hn]
    linarith [a.2.2]
  choose z hz hzv using hin
  refine ⟨ρ / 2, half_pos hρ, fun i a => e (z i a), fun i => he.continuous.comp
    (IsEmbedding.subtypeVal.isInducing.continuous_iff.2 ?_), fun i => ?_, hz, fun i a ha => ?_,
    fun i j a b hab => ?_⟩
  · rw [show Subtype.val ∘ z i = fun a => onRay a.2.1 i from funext (hzv i)]
    exact Continuous.subtype_mk (continuous_subtype_val.smul continuous_const) _
  · exact congrArg e (Subtype.ext ((hzv _ _).trans (Subtype.ext (by simp [onRay, hc]))))
  · rw [kind_openEmbedding_iff he isConeModel_tripleLine,
      ← kind_openEmbedding_iff hO.isOpenEmbedding_subtypeVal isConeModel_tripleLine, hzv]
    exact tripleLine_onRay ha i
  · have hze : onRay a.2.1 i = onRay b.2.1 j := by
      rw [← hzv, ← hzv, he.injective hab]
    have hi := congrArg (fun y : space => weight i y.1) hze
    have hj := congrArg (fun y : space => weight j y.1) hze
    simp only [onRay, weight_smul a.2.1, weight_smul b.2.1, if_pos] at hi hj
    by_cases hij : i = j
    · subst hij; simpa using hi
    · rw [if_neg hij] at hi
      rw [if_neg (Ne.symm hij)] at hj
      exact ⟨hi.trans hj, Or.inl hi⟩

/-- The points of the axis of the triple space are of the triple kind. -/
theorem tripleLine_of_axis (y : tripleSpace) (hy : y.1 = y.1 0 • ![1, 0, 0]) :
    IsSpinePointOfKind tripleSpace tripleLine y := by
  have hm : ∀ z : tripleLine, ∃ s : ℝ, ∃ k : Fin 3, ∃ t : ℝ, 0 ≤ s ∧
      y.1 + z.1 = t • ![1, 0, 0] + s • wingEnd k := by
    rintro ⟨_, t, k, s, -, hs, -, rfl⟩
    exact ⟨s, k, y.1 0 + t, hs, by rw [hy, ← add_assoc, ← add_smul]; simp⟩
  refine kind_of_map isConeModel_tripleLine
    (fun z => ⟨y.1 + z.1, let ⟨s, k, t, hs, h⟩ := hm z; ⟨t, k, s, hs, h⟩⟩)
    (Continuous.subtype_mk (continuous_const.add continuous_subtype_val) _)
    (fun z z' h => Subtype.ext (add_left_cancel (congrArg Subtype.val h)))
    (Subtype.ext (add_zero _)) ?_
  refine Filter.mem_of_superset (Metric.ball_mem_nhds y one_pos) fun z hz => ?_
  rw [Metric.mem_ball, Subtype.dist_eq, dist_eq_norm] at hz
  obtain ⟨t, k, s, hs, h⟩ := z.2
  have hsub : z.1 - y.1 = (t - y.1 0) • ![1, 0, 0] + s • wingEnd k := by
    rw [h, sub_smul, ← hy]
    abel
  rw [hsub, norm_wing _ hs] at hz
  exact ⟨⟨z.1 - y.1, t - y.1 0, k, s, ((le_max_left _ _).trans_lt hz).le, hs,
    ((le_max_right _ _).trans_lt hz).le, hsub⟩, Subtype.ext (add_sub_cancel _ _)⟩

/-- Near a point of a triple line the singular set is a line. -/
theorem exists_line_of_tripleLine [T2Space X] {x : X} (h : IsSpinePointOfKind X tripleLine x) :
    ∃ N ⊆ spineSingularSet X, N ∈ 𝓝[spineSingularSet X] x ∧ Nonempty (N ≃ₜ ℝ) := by
  obtain ⟨O, e, c, hO, he, hc, rfl⟩ := exists_local isConeModel_tripleLine tripleLine_eq h
  obtain ⟨ρ, hρ, hball⟩ := Metric.mem_nhds_iff.1 (hO.mem_nhds c.2)
  have hax : ∀ t : ℝ, ‖t • (![1, 0, 0] : Fin 3 → ℝ)‖ = |t| := fun t => by
    have hn := norm_wing t le_rfl 0
    rwa [zero_smul, add_zero, max_eq_left (abs_nonneg _)] at hn
  have hin : ∀ t : Metric.ball (0 : ℝ) ρ, ∃ z : O, z.1.1 = t.1 • ![1, 0, 0] := by
    intro t
    refine ⟨⟨⟨t.1 • ![1, 0, 0], t.1, 0, 0, le_rfl, by simp⟩, hball ?_⟩, rfl⟩
    rw [Metric.mem_ball, Subtype.dist_eq, hc, dist_zero_right, hax]
    exact mem_ball_zero_iff.1 t.2
  choose a ha using hin
  have hac : Continuous a := IsEmbedding.subtypeVal.isInducing.continuous_iff.2
    (IsEmbedding.subtypeVal.isInducing.continuous_iff.2 (by
      rw [show Subtype.val ∘ Subtype.val ∘ a = fun t => t.1 • ![1, 0, 0] from funext ha]
      exact continuous_subtype_val.smul continuous_const))
  have hemb : IsEmbedding (e ∘ a) := he.isEmbedding.comp (IsEmbedding.of_comp hac
    (g := fun z : O => z.1.1 0)
    ((continuous_apply 0).comp (continuous_subtype_val.comp continuous_subtype_val)) (by
      rw [show (fun z : O => z.1.1 0) ∘ a = Subtype.val from funext fun t => by simp [ha]]
      exact IsEmbedding.subtypeVal))
  have hkind : ∀ (z : O) {m : Set (Fin 3 → ℝ)}, IsConeModel m →
      (IsSpinePointOfKind X m (e z) ↔ IsSpinePointOfKind tripleSpace m z.1) := fun z m hm => by
    rw [kind_openEmbedding_iff he hm,
      ← kind_openEmbedding_iff hO.isOpenEmbedding_subtypeVal hm]
  refine ⟨range (e ∘ a), ?_, ?_, ?_⟩
  · rintro _ ⟨t, rfl⟩
    refine Or.inl ((hkind _ isConeModel_tripleLine).2 (tripleLine_of_axis _ ?_))
    rw [ha]
    simp
  · rw [mem_nhdsWithin]
    refine ⟨e '' {z : O | ‖z.1.1‖ < ρ}, he.isOpenMap _ (isOpen_lt (by fun_prop) continuous_const),
      ⟨c, by simpa [hc] using hρ, rfl⟩, ?_⟩
    rintro _ ⟨⟨z, hz, rfl⟩, hS⟩
    have hnd : ¬ IsSpinePointOfKind tripleSpace disc z.1 := fun hd => hS.elim
      (fun h' => not_disc_of_tripleLine h' ((hkind z isConeModel_disc).2 hd))
      fun h' => not_disc_of_vertexCone h' ((hkind z isConeModel_disc).2 hd)
    obtain ⟨t, k, s, hs, hy⟩ := z.1.2
    rcases hs.eq_or_lt' with rfl | hpos
    · rw [zero_smul, add_zero] at hy
      have ht : t ∈ Metric.ball (0 : ℝ) ρ := by
        have hz' : ‖z.1.1‖ < ρ := hz
        rw [hy, hax] at hz'
        simpa using hz'
      exact ⟨⟨t, ht⟩, congrArg e (Subtype.ext (Subtype.ext ((ha _).trans hy.symm)))⟩
    · exact absurd (disc_off_axis _ hpos hy) hnd
  · let b := OpenPartialHomeomorph.univBall (0 : ℝ) ρ
    exact ⟨hemb.toHomeomorph.symm.trans ((Homeomorph.setCongr
      (OpenPartialHomeomorph.univBall_target 0 hρ).symm).trans
        (b.toHomeomorphSourceTarget.symm.trans
          ((Homeomorph.setCongr (OpenPartialHomeomorph.univBall_source 0 ρ)).trans
            (Homeomorph.Set.univ ℝ))))⟩

/-- Near a vertex the singular set is no line. -/
theorem not_exists_line_of_vertexCone [T2Space X] {x : X}
    (h : IsSpinePointOfKind X vertexCone x) :
    ¬ ∃ N ∈ 𝓝[spineSingularSet X] x, Nonempty (N ≃ₜ ℝ) := by
  rintro ⟨N, hN, ⟨g⟩⟩
  obtain ⟨W, hW, hWN⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.1 hN
  obtain ⟨ρ, hρ, r, hrc, hr0, hrW, hrk, hri⟩ := exists_rays h hW
  have hS : ∀ i a, r i a ∈ N := fun i a => by
    refine hWN ⟨hrW i a, ?_⟩
    rcases a.2.1.eq_or_lt with h0 | h0
    · rw [show a = ⟨0, le_rfl, hρ.le⟩ from Subtype.ext h0.symm, hr0]
      exact Or.inr h
    · exact Or.inl (hrk i a h0)
  refine false_of_arcs hρ (fun i a => g ⟨r (Fin.castSucc i) a, hS _ a⟩)
    (fun i => g.continuous.comp ((hrc _).subtype_mk _)) (fun i j a b hab => ?_)
    (p := g ⟨x, mem_of_mem_nhdsWithin (Or.inr h) hN⟩) fun i => congrArg g (Subtype.ext (hr0 _))
  have := hri _ _ a b (congrArg Subtype.val (g.injective hab))
  exact ⟨this.1, this.2.imp_right fun h => Fin.castSucc_injective 3 h⟩

/-- **The vertices of a simple polyhedron are the nodes of the graph of its singular points**: the
singular points near which the singular set is not homeomorphic to a line. -/
theorem mem_spineVertices_iff (hX : IsSimpleSpine X) (x : X) :
    x ∈ spineVertices X ↔ x ∈ spineSingularSet X ∧
      ¬ ∃ N ⊆ spineSingularSet X, N ∈ 𝓝[spineSingularSet X] x ∧ Nonempty (N ≃ₜ ℝ) := by
  have := hX.2.2.1
  refine ⟨fun h => ⟨Or.inr h, fun ⟨N, _, hN, hg⟩ => not_exists_line_of_vertexCone h ⟨N, hN, hg⟩⟩,
    fun ⟨h, hn⟩ => h.resolve_left fun h' => hn (exists_line_of_tripleLine h')⟩

end Checks.SpineVertices
