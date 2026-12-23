import Canon.Lemmas.BordismPresentation.StringNet.Cells.Cone
import Canon.Lemmas.BordismPresentation.StringNet.Cells.Sides
import Canon.Lemmas.BordismPresentation.StringNet.Surgery.Paths

/-!
# Paths of dual graphs

From chosen points inside the polygons straight segments run to chosen crossing points on the
sides; two of them, in the polygons on the sides of an edge, make the path of the edge of a dual
graph across that edge.
-/

namespace BordismPresentation.StringNets

open Set Filter Topology BordismPresentation.StringNet
open scoped Manifold

universe s t

/-- Where the edges of a dual graph are to be drawn: a point inside every polygon and a time
inside every dart, opposite for the two darts of an edge. -/
structure DualPlaces {D V E F : Type t} [Finite D] (M : CombinatorialMapB D V E F) where
  /-- The point inside the polygon of a face, in the coordinates of the square. -/
  apex : F → ℂ
  /-- The time at which a dart is crossed. -/
  time : D → ℝ
  apex_mem : ∀ f, apex f ∈ openUnitSquare
  time_mem : ∀ d, time d ∈ Ioo (0 : ℝ) 1
  time_flip : ∀ d, time (M.flip d) = 1 - time d

variable {S : Type s} [TopologicalSpace S] [ChartedSpace ℂ S]
  [HasGroupoid S (PL.plGroupoid 𝓘(ℝ, ℂ))] {D V E F : Type t} [Finite D]
  {σ : SurfaceOrientation S} {M : CombinatorialMapB D V E F}
  {base : {b : F → D // ∀ f, M.face (b f) = f}}

/-- The place of a dart among the sides of the polygon on its left. -/
noncomputable def sideIndex (base : {b : F → D // ∀ f, M.face (b f) = f}) (d : D) :
    Fin (_root_.StringNet.walk M (base.1 (M.face d))).length :=
  (exists_side d).choose

/-- The side with the index of a dart is that dart. -/
theorem get_sideIndex (d : D) :
    (_root_.StringNet.walk M (base.1 (M.face d))).get (sideIndex base d) = d :=
  (exists_side d).choose_spec

variable (P : DualPlaces M)

/-- The crossing point of a dart on the rim of the polygon on its left. -/
noncomputable def DualPlaces.sidePoint (base : {b : F → D // ∀ f, M.face (b f) = f}) (d : D) : ℂ :=
  rim (((sideIndex base d : ℝ) + P.time d) /
    (_root_.StringNet.walk M (base.1 (M.face d))).length)

/-- The segment from the point inside the polygon on the left of a dart to its crossing point. -/
noncomputable def DualPlaces.halfPath (Δ : CellDecomposition σ M base) (d : D) (s : ℝ) : S :=
  Δ.cell (M.face d) ((1 - s) • P.apex (M.face d) + s • P.sidePoint base d)

/-- The time of a crossing point on the rim. -/
theorem DualPlaces.sideTime_mem (d : D) :
    ((sideIndex base d : ℝ) + P.time d) /
      (_root_.StringNet.walk M (base.1 (M.face d))).length ∈ Ico (0 : ℝ) 1 := by
  have hn : (0 : ℝ) < (_root_.StringNet.walk M (base.1 (M.face d))).length := by
    exact_mod_cast length_walk_pos (base := base) (M.face d)
  have : ((sideIndex base d : ℕ) : ℝ) + 1 ≤
      (_root_.StringNet.walk M (base.1 (M.face d))).length := by
    exact_mod_cast (sideIndex base d).2
  exact ⟨div_nonneg (by linarith [(P.time_mem d).1, Nat.cast_nonneg (α := ℝ) (sideIndex base d).1])
    hn.le, (div_lt_one hn).2 (by linarith [(P.time_mem d).2])⟩

/-- The crossing points are on the rim. -/
theorem DualPlaces.sidePoint_mem (d : D) :
    P.sidePoint base d ∈ unitSquare \ openUnitSquare :=
  rim_mem (Ico_subset_Icc_self (P.sideTime_mem d))

/-- The points of a segment before its end lie in the open square. -/
theorem DualPlaces.segment_mem (d : D) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    (1 - s) • P.apex (M.face d) + s • P.sidePoint base d ∈ unitSquare ∧
      (s < 1 → (1 - s) • P.apex (M.face d) + s • P.sidePoint base d ∈ openUnitSquare) := by
  obtain ⟨⟨⟨a1, a2⟩, a3, a4⟩, -⟩ := P.sidePoint_mem (base := base) d
  obtain ⟨⟨b1, b2⟩, b3, b4⟩ := P.apex_mem (M.face d)
  obtain ⟨s0, s1⟩ := hs
  refine ⟨⟨⟨?_, ?_⟩, ?_, ?_⟩, fun h => ⟨⟨?_, ?_⟩, ?_, ?_⟩⟩ <;> simp <;> nlinarith

variable (Δ : CellDecomposition σ M base)

/-- A segment starts at the point inside. -/
theorem DualPlaces.halfPath_zero (d : D) :
    P.halfPath Δ d 0 = Δ.cell (M.face d) (P.apex (M.face d)) := by
  simp [DualPlaces.halfPath]

/-- A segment ends on its dart. -/
theorem DualPlaces.halfPath_one (d : D) : P.halfPath Δ d 1 = Δ.arc d (P.time d) := by
  rw [DualPlaces.halfPath, sub_self, zero_smul, zero_add, one_smul, DualPlaces.sidePoint,
    Δ.cell_rim _ _ _ (Ioo_subset_Icc_self (P.time_mem d)), get_sideIndex]

/-- The segments of the two darts of an edge end together. -/
theorem DualPlaces.halfPath_flip_one (d : D) :
    P.halfPath Δ (M.flip d) 1 = P.halfPath Δ d 1 := by
  have h := P.time_mem d
  rw [P.halfPath_one, P.halfPath_one, P.time_flip,
    Δ.arc_flip d _ ⟨by linarith [h.2], by linarith [h.1]⟩, sub_sub_cancel]

/-- Before its end a segment is in the open polygon. -/
theorem DualPlaces.halfPath_mem (d : D) {s : ℝ} (hs : s ∈ Ico (0 : ℝ) 1) :
    P.halfPath Δ d s ∈ Δ.cell (M.face d) '' openUnitSquare :=
  mem_image_of_mem _ ((P.segment_mem d (Ico_subset_Icc_self hs)).2 hs.2)

/-- Before its end a segment is off the skeleton. -/
theorem DualPlaces.halfPath_notMem (d : D) {s : ℝ} (hs : s ∈ Ico (0 : ℝ) 1) :
    P.halfPath Δ d s ∉ Δ.skeleton := by
  obtain ⟨z, hz, he⟩ := P.halfPath_mem Δ d hs
  rw [← he]
  exact Δ.cell_notMem _ z hz

/-- The end of a segment is on the skeleton and not at a vertex of the decomposition. -/
theorem DualPlaces.halfPath_one_mem (d : D) :
    P.halfPath Δ d 1 ∈ Δ.skeleton \ range Δ.point := by
  rw [P.halfPath_one]
  exact ⟨.inr (mem_iUnion.2 ⟨d, _, Ioo_subset_Icc_self (P.time_mem d), rfl⟩),
    Δ.arc_notMem d _ (P.time_mem d)⟩

/-- The segments avoid the vertices of the decomposition. -/
theorem DualPlaces.halfPath_notMem_point (d : D) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    P.halfPath Δ d s ∉ range Δ.point := by
  rcases hs.2.lt_or_eq with h | rfl
  · exact fun h' => P.halfPath_notMem Δ d ⟨hs.1, h⟩ (.inl h')
  · exact (P.halfPath_one_mem Δ d).2

/-- Two segments meet only at their starts in a common polygon, or at their common end. -/
theorem DualPlaces.halfPath_eq {d d' : D} {s s' : ℝ} (hs : s ∈ Ioc (0 : ℝ) 1)
    (hs' : s' ∈ Icc (0 : ℝ) 1) (h : P.halfPath Δ d s = P.halfPath Δ d' s') :
    s = s' ∧ (d = d' ∨ s = 1 ∧ d' = M.flip d) := by
  rcases hs.2.lt_or_eq with h1 | rfl <;> rcases hs'.2.lt_or_eq with h1' | rfl
  · have hz := (P.segment_mem (base := base) d (Ioc_subset_Icc_self hs)).2 h1
    have hz' := (P.segment_mem (base := base) d' hs').2 h1'
    have hf : M.face d = M.face d' := by
      by_contra hf
      exact Δ.cell_disjoint _ _ hf _ hz _ hz' h
    rw [DualPlaces.halfPath, DualPlaces.halfPath, ← hf] at h
    rw [← hf] at hz'
    have he := Δ.cell_injOn _ hz hz' h
    have he' : s • (P.sidePoint base d - P.apex (M.face d)) =
        s' • (P.sidePoint base d' - P.apex (M.face d)) := by
      linear_combination (norm := module) he
    have hne : ∀ e : D, P.sidePoint base e - P.apex (M.face d) ≠ 0 := fun e h0 =>
      (P.sidePoint_mem e).2 (by rw [sub_eq_zero.1 h0]; exact P.apex_mem _)
    have hs0' : 0 < s' := by
      rcases hs'.1.lt_or_eq with h0 | rfl
      · exact h0
      · rw [zero_smul] at he'
        exact absurd ((smul_eq_zero.1 he').resolve_left hs.1.ne') (hne d)
    have hpp : P.sidePoint base d = P.sidePoint base d' :=
      eq_of_sameRay (((convex_Icc (0 : ℝ) 1).linear_preimage Complex.reLm).inter
          ((convex_Icc (0 : ℝ) 1).linear_preimage Complex.imLm))
        (show P.apex (M.face d) ∈ interior unitSquare by
          rw [interior_unitSquare]; exact P.apex_mem _)
        (rim_mem_frontier (Ico_subset_Icc_self (P.sideTime_mem d)))
        (rim_mem_frontier (Ico_subset_Icc_self (P.sideTime_mem d')))
        (.inr (.inr ⟨s, s', hs.1, hs0', he'⟩))
    rw [← hpp] at he'
    refine ⟨smul_left_injective ℝ (hne d) he', .inl ?_⟩
    have ht := rim_injOn (P.sideTime_mem d) (P.sideTime_mem d') hpp
    have hn : (0 : ℝ) < (_root_.StringNet.walk M (base.1 (M.face d))).length := by
      exact_mod_cast length_walk_pos (base := base) (M.face d)
    have hlen : ((_root_.StringNet.walk M (base.1 (M.face d'))).length : ℝ) =
        (_root_.StringNet.walk M (base.1 (M.face d))).length := by rw [hf]
    rw [hlen, div_left_inj' hn.ne'] at ht
    have ha := P.time_mem d
    have hb := P.time_mem d'
    have hj : (sideIndex base d : ℕ) = (sideIndex base d' : ℕ) := by
      have h2 : ((sideIndex base d : ℕ) : ℝ) < ((sideIndex base d' : ℕ) : ℝ) + 1 := by
        linarith [ha.1, hb.2]
      have h3 : ((sideIndex base d' : ℕ) : ℝ) < ((sideIndex base d : ℕ) : ℝ) + 1 := by
        linarith [ha.2, hb.1]
      norm_cast at h2 h3
      omega
    calc d = (_root_.StringNet.walk M (base.1 (M.face d))).get (sideIndex base d) :=
          (get_sideIndex d).symm
      _ = (_root_.StringNet.walk M (base.1 (M.face d'))).get (sideIndex base d') := by
          simp only [List.get_eq_getElem, hf, hj]
      _ = d' := get_sideIndex d'
  · exact absurd (h ▸ (P.halfPath_one_mem Δ d').1) (P.halfPath_notMem Δ d ⟨hs.1.le, h1⟩)
  · exact absurd (h ▸ (P.halfPath_one_mem Δ d).1) (P.halfPath_notMem Δ d' ⟨hs'.1, h1'⟩)
  · rw [P.halfPath_one, P.halfPath_one] at h
    refine ⟨rfl, ?_⟩
    have he : M.edge d = M.edge d' := by
      by_contra he
      exact Δ.arc_disjoint d d' he _ (P.time_mem d) _ (P.time_mem d') h
    rcases (M.edge_eq_iff d d').1 he with h2 | h2
    · exact .inl h2.symm
    · exact .inr ⟨rfl, h2⟩

/-- A segment is piecewise linear in any affine parameter. -/
theorem DualPlaces.isPLMap_halfPath (d : D) {I : Set ℝ} (A : ℝ →ᵃ[ℝ] ℝ)
    (hA : MapsTo A I (Icc 0 1)) :
    PL.IsPLMap 𝓘(ℝ, ℂ) (I.domRestrict fun x => P.halfPath Δ d (A x)) := by
  refine isPLMap_congr (isPLMap_comp_affine (Δ.isPLMap_cell (M.face d))
    ((AffineMap.lineMap (P.apex (M.face d)) (P.sidePoint base d)).comp A) fun x hx => ?_)
    fun x _ => by simp [DualPlaces.halfPath, AffineMap.lineMap_apply_module]
  simpa [AffineMap.lineMap_apply_module] using (P.segment_mem (base := base) d (hA hx)).1

/-- The path from the polygon on the left of a dart across it into the one on its right. -/
noncomputable def DualPlaces.crossPath (d : D) (t : ℝ) : S :=
  if t ≤ 1 / 2 then P.halfPath Δ d (2 * t) else P.halfPath Δ (M.flip d) (2 - 2 * t)

/-- The path of the opposite dart runs backwards. -/
theorem DualPlaces.crossPath_flip (d : D) (t : ℝ) :
    P.crossPath Δ (M.flip d) t = P.crossPath Δ d (1 - t) := by
  rcases lt_trichotomy t (1 / 2) with h | rfl | h
  · rw [DualPlaces.crossPath, if_pos h.le, DualPlaces.crossPath, if_neg (by linarith),
      show 2 - 2 * (1 - t) = 2 * t by ring]
  · norm_num [DualPlaces.crossPath, P.halfPath_flip_one]
  · rw [DualPlaces.crossPath, if_neg h.not_ge, M.flip_flip, DualPlaces.crossPath,
      if_pos (by linarith), show 2 * (1 - t) = 2 - 2 * t by ring]

/-- The crossing paths are piecewise linear. -/
theorem DualPlaces.isPLPath_crossPath (d : D) : IsPLPath (P.crossPath Δ d) := by
  rw [IsPLPath, show Icc (0 : ℝ) 1 = Icc 0 (1 / 2) ∪ Icc (1 / 2) 1 from
    (Icc_union_Icc_eq_Icc (by norm_num) (by norm_num)).symm]
  refine isPLMap_union isClosed_Icc isClosed_Icc ?_ ?_
  · refine isPLMap_congr (P.isPLMap_halfPath Δ d ((2 : ℝ) • AffineMap.id ℝ ℝ)
      fun x hx => ⟨by simp; linarith [hx.1], by simp; linarith [hx.2]⟩) fun x hx => ?_
    rw [DualPlaces.crossPath, if_pos hx.2]
    simp
  · refine isPLMap_congr (P.isPLMap_halfPath Δ (M.flip d)
      (AffineMap.const ℝ ℝ (2 : ℝ) - (2 : ℝ) • AffineMap.id ℝ ℝ)
      fun x hx => ⟨by simp; linarith [hx.2], by simp; linarith [hx.1]⟩) fun x hx => ?_
    rcases hx.1.eq_or_lt with rfl | h
    · norm_num [DualPlaces.crossPath, P.halfPath_flip_one]
    · rw [DualPlaces.crossPath, if_neg h.not_ge]
      simp

/-- A crossing path meets the skeleton at its middle only. -/
theorem DualPlaces.crossPath_mem_skeleton_iff (d : D) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    P.crossPath Δ d t ∈ Δ.skeleton ↔ t = 1 / 2 := by
  rcases lt_trichotomy t (1 / 2) with h | rfl | h
  · rw [DualPlaces.crossPath, if_pos h.le]
    exact iff_of_false (P.halfPath_notMem Δ d ⟨by linarith [ht.1], by linarith⟩) h.ne
  · refine iff_of_true ?_ rfl
    rw [DualPlaces.crossPath, if_pos le_rfl, show (2 : ℝ) * (1 / 2) = 1 by norm_num]
    exact (P.halfPath_one_mem Δ d).1
  · rw [DualPlaces.crossPath, if_neg h.not_ge]
    exact iff_of_false (P.halfPath_notMem Δ _ ⟨by linarith [ht.2], by linarith⟩) h.ne'

end BordismPresentation.StringNets
