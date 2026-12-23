/-
Charts of a space glued from truncated tetrahedra off the edges.
-/
import Canon.Lemmas.ComparisonTheorems.IdealTriangulation.Neighbourhoods
import Canon.Lemmas.ComparisonTheorems.IdealTriangulation.SameFibres
import Canon.Lemmas.Manifold.HalfSpaceT2

/-!
# Charts at the points off the edges

A point of a truncated tetrahedron with at most one vanishing coordinate lies inside the
tetrahedron, inside a face or on a truncation triangle.  Near such a point the glued space is one
tetrahedron, or two of them side by side.  The greatest coordinate, subtracted from `2 / 3`, one
coordinate that may vanish, with a sign for the tetrahedron, and a third coordinate are a chart with
values in the closed half-space.  It sends exactly the points of the truncation triangles to the
bounding plane.

## Main results

* `ComparisonTheorems.IdealTriangulation.eq_or_eq_of_mk_eq`: the points glued to a point off the edges.
* `ComparisonTheorems.IdealTriangulation.exists_chart_of_forall_ne`: the charts.
-/

open Equiv Set Topology TuraevViro

namespace ComparisonTheorems.IdealTriangulation

variable {Tet Face : Type} {side : Face × Bool ≃ Tet × Fin 4} {perm : Face → Perm (Fin 4)}

section Fibres

variable (hperm : ∀ f, perm f (side (f, false)).2 = (side (f, true)).2)
include hperm

/-- A point whose coordinates do not vanish, except perhaps the third in the order of a flag, is
glued at most to the point across the side opposite to the third vertex. -/
theorem eq_or_eq_of_mk_eq {φ : Tet × Perm (Fin 4)} {y : Piece} (hy : ∀ i, i ≠ 2 → y.1 i ≠ 0)
    {q : Σ _ : Tet, Piece}
    (h : (Quot.mk _ (flagPoint φ y) : GluedSpace side perm fun _ _ => True) = Quot.mk _ q) :
    q = flagPoint φ y ∨ (y.1 2 = 0 ∧ q = flagPoint (crossFun side perm φ) y) := by
  refine (iff_of_mk_eq hperm (P := fun q => q = flagPoint φ y ∨
    (y.1 2 = 0 ∧ q = flagPoint (crossFun side perm φ) y)) ?_ h).1 (Or.inl rfl)
  rintro p q ⟨a, ha, hq⟩ (rfl | ⟨h2, rfl⟩)
  · have h1 : φ.2.symm a = 2 := by_contra fun h => hy _ h ha
    refine Or.inr ⟨h1 ▸ ha, (hq φ y ?_ rfl).symm⟩
    rw [← h1, apply_symm_apply]
  · have h1 : (crossFun side perm φ).2.symm a = 2 := by_contra fun h => hy _ h ha
    refine Or.inl ?_
    rw [← hq (crossFun side perm φ) y (by rw [← h1, apply_symm_apply]) rfl,
      crossFun_crossFun hperm]

end Fibres

section Places

/-- The place in the half-space of a point of a tetrahedron: the greatest coordinate subtracted from
`2 / 3`, the coordinate that may vanish with the sign `ε`, and a third coordinate. -/
noncomputable def place (ε : ℝ) (y : Piece) : EuclideanHalfSpace 3 :=
  ⟨!₂[2 / 3 - y.1 0, ε * y.1 2, y.1 1], sub_nonneg.2 ((mem_piece.1 y.2).2.2 0)⟩

/-- The place depends continuously on the point. -/
theorem continuous_place (ε : ℝ) : Continuous (place ε) := by
  have h : ∀ i, Continuous fun y : Piece => y.1 i := fun i =>
    (continuous_apply i).comp continuous_subtype_val
  refine Continuous.subtype_mk ((PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)) _
  fin_cases i
  · exact continuous_const.sub (h 0)
  · exact continuous_const.mul (h 2)
  · exact h 1

/-- Two points of tetrahedra with the same first three coordinates agree. -/
theorem eq_of_three_coordinates {y z : Piece} (h0 : y.1 0 = z.1 0) (h1 : y.1 1 = z.1 1)
    (h2 : y.1 2 = z.1 2) : y = z := by
  have hy := (mem_piece.1 y.2).2.1
  have hz := (mem_piece.1 z.2).2.1
  rw [Fin.sum_univ_four] at hy hz
  refine Subtype.ext (funext fun i => ?_)
  fin_cases i
  · exact h0
  · exact h1
  · exact h2
  · change y.1 3 = z.1 3
    linarith

/-- Two points of one tetrahedron have different places. -/
theorem place_eq_place_iff {ε : ℝ} (hε : ε ≠ 0) {y z : Piece} : place ε y = place ε z ↔ y = z := by
  refine ⟨fun h => ?_, fun h => h ▸ rfl⟩
  have h := congrArg Subtype.val h
  have h0 : 2 / 3 - y.1 0 = 2 / 3 - z.1 0 := congrArg (fun v => v 0) h
  have h1 : ε * y.1 2 = ε * z.1 2 := congrArg (fun v => v 1) h
  have h2 : y.1 1 = z.1 1 := congrArg (fun v => v 2) h
  exact eq_of_three_coordinates (by linarith) h2 (mul_left_cancel₀ hε h1)

/-- Points of the two tetrahedra have the same place only on the common side. -/
theorem place_one_eq_place_neg_one_iff {y z : Piece} :
    place 1 y = place (-1) z ↔ y = z ∧ y.1 2 = 0 := by
  constructor
  · intro h
    have h := congrArg Subtype.val h
    have h0 : 2 / 3 - y.1 0 = 2 / 3 - z.1 0 := congrArg (fun v => v 0) h
    have h1 : 1 * y.1 2 = -1 * z.1 2 := congrArg (fun v => v 1) h
    have h2 : y.1 1 = z.1 1 := congrArg (fun v => v 2) h
    have hy := (mem_piece.1 y.2).1 2
    have hz := (mem_piece.1 z.2).1 2
    exact ⟨eq_of_three_coordinates (by linarith) h2 (by linarith), by linarith⟩
  · rintro ⟨rfl, h⟩
    refine Subtype.ext ?_
    simp only [place, h, mul_zero]

/-- The places near that of a point are those of nearby points, up to the sign. -/
theorem eventually_exists_place {y₀ : Piece} (h : ∀ i, i ≠ 2 → 0 < y₀.1 i)
    (h' : ∀ i, i ≠ 0 → y₀.1 i < 2 / 3) {S : Set Piece} (hS : S ∈ 𝓝 y₀) :
    ∀ᶠ p in 𝓝 (place 1 y₀), ∃ y ∈ S, p.1 0 = 2 / 3 - y.1 0 ∧ |p.1 1| = y.1 2 ∧ p.1 2 = y.1 1 := by
  let r : EuclideanHalfSpace 3 → Fin 4 → ℝ := fun p =>
    ![2 / 3 - p.1 0, p.1 2, |p.1 1|, 1 / 3 + p.1 0 - |p.1 1| - p.1 2]
  have hp : ∀ i, Continuous fun p : EuclideanHalfSpace 3 => p.1 i := fun i =>
    (PiLp.continuous_apply 2 _ i).comp continuous_subtype_val
  have hr : Continuous r := continuous_pi fun i => by
    fin_cases i
    · exact continuous_const.sub (hp 0)
    · exact hp 2
    · exact (hp 1).abs
    · exact ((continuous_const.add (hp 0)).sub (hp 1).abs).sub (hp 2)
  have hr0 : r (place 1 y₀) = y₀.1 := by
    have hy := mem_piece.1 y₀.2
    have hsum := hy.2.1
    rw [Fin.sum_univ_four] at hsum
    have h2 : |1 * y₀.1 2| = y₀.1 2 := by rw [one_mul, abs_of_nonneg (hy.1 2)]
    funext i
    fin_cases i
    · exact sub_sub_cancel _ _
    · rfl
    · exact h2
    · change 1 / 3 + (2 / 3 - y₀.1 0) - |1 * y₀.1 2| - y₀.1 1 = y₀.1 3
      rw [h2]
      linarith
  have ht : ∀ i, Filter.Tendsto (fun p => r p i) (𝓝 (place 1 y₀)) (𝓝 (y₀.1 i)) := fun i =>
    hr0 ▸ ((continuous_apply i).comp hr).tendsto _
  obtain ⟨U, hU, hUS⟩ := mem_nhds_subtype _ _ _ |>.1 hS
  have e1 : ∀ᶠ p in 𝓝 (place 1 y₀), ∀ i, i ≠ 2 → 0 < r p i := Filter.eventually_all.2 fun i =>
    Filter.eventually_imp_distrib_left.2 fun hi => (ht i).eventually_const_lt (h i hi)
  have e2 : ∀ᶠ p in 𝓝 (place 1 y₀), ∀ i, i ≠ 0 → r p i < 2 / 3 := Filter.eventually_all.2 fun i =>
    Filter.eventually_imp_distrib_left.2 fun hi => (ht i).eventually_lt_const (h' i hi)
  have e3 : ∀ᶠ p in 𝓝 (place 1 y₀), r p ∈ U := hr.tendsto _ (hr0.symm ▸ hU)
  filter_upwards [e1, e2, e3] with p h1 h2 h3
  have hmem : r p ∈ Piece := by
    refine mem_piece.2 ⟨fun i => ?_, ?_, fun i => ?_⟩
    · by_cases hi : i = 2
      · subst hi
        exact abs_nonneg (p.1 1)
      · exact (h1 i hi).le
    · rw [Fin.sum_univ_four]
      change 2 / 3 - p.1 0 + p.1 2 + |p.1 1| + (1 / 3 + p.1 0 - |p.1 1| - p.1 2) = 1
      ring
    · by_cases hi : i = 0
      · subst hi
        exact sub_le_self _ p.2
      · exact (h2 i hi).le
  exact ⟨⟨r p, hmem⟩, hUS h3, (sub_sub_cancel _ _).symm, rfl, rfl⟩

end Places

section Charts

variable [Finite Tet] (hperm : ∀ f, perm f (side (f, false)).2 = (side (f, true)).2)
include hperm

/-- **A chart inside a tetrahedron.** -/
theorem exists_chart_of_pos (φ : Tet × Perm (Fin 4)) {y₀ : Piece} (h : ∀ i, 0 < y₀.1 i)
    (h' : ∀ i, i ≠ 0 → y₀.1 i < 2 / 3) :
    ∃ Φ : OpenPartialHomeomorph (GluedSpace side perm fun _ _ => True) (EuclideanHalfSpace 3),
      Quot.mk _ (flagPoint φ y₀) ∈ Φ.source ∧ Φ (Quot.mk _ (flagPoint φ y₀)) = place 1 y₀ := by
  have := compactSpace_truncatedTetrahedron fun _ => True
  have := GluedSpace.t2Space_of_forall_ideal (side := side) (perm := perm)
    (ideal := fun _ _ => True) fun _ _ => trivial
  have hc : ∀ i, Continuous fun y : Piece => y.1 i := fun i =>
    (continuous_apply i).comp continuous_subtype_val
  obtain ⟨δ, hδ, hδy⟩ : ∃ δ > 0, ∀ i, δ < y₀.1 i := by
    obtain ⟨i, hi⟩ := Finite.exists_min y₀.1
    exact ⟨y₀.1 i / 2, half_pos (h i), fun j => (half_lt_self (h i)).trans_le (hi j)⟩
  let K : Set Piece := {y | ∀ i, δ ≤ y.1 i}
  have hK : IsClosed K := by
    simp only [K, Set.ofPred_forall]
    exact isClosed_iInter fun i => isClosed_le continuous_const (hc i)
  have hK₀ : K ∈ 𝓝 y₀ := Filter.eventually_all.2 fun i =>
    (((hc i).tendsto y₀).eventually_const_lt (hδy i)).mono fun _ => le_of_lt
  have : CompactSpace K := isCompact_iff_compactSpace.1 hK.isCompact
  let g : K → GluedSpace side perm fun _ _ => True := fun y => Quot.mk _ (flagPoint φ y)
  have hg : Continuous g := continuous_quot_mk.comp
    ((isOpenEmbedding_flagPoint φ).continuous.comp continuous_subtype_val)
  refine exists_chart_of_same_fibres (g := g) (q := fun y : K => place 1 y) hg
    ((continuous_place 1).comp continuous_subtype_val) (fun y z => ?_)
    (a := ⟨y₀, mem_of_mem_nhds hK₀⟩) ?_ ?_
  · rw [place_eq_place_iff one_ne_zero]
    refine ⟨fun hyz => ?_, fun hyz => congrArg g (Subtype.ext hyz)⟩
    rcases eq_or_eq_of_mk_eq hperm (fun i _ => (hδ.trans_le (y.2 i)).ne') hyz with e | ⟨e, -⟩
    · exact (isOpenEmbedding_flagPoint φ).injective e.symm
    · exact absurd e (hδ.trans_le (y.2 2)).ne'
  · refine mem_nhds_of_forall_flagPoint fun z hz => ⟨φ, y₀, ?_, ?_⟩
    · rcases eq_or_eq_of_mk_eq hperm (fun i _ => (h i).ne') hz.symm with e | ⟨e, -⟩
      · exact e.symm
      · exact absurd e (h 2).ne'
    · filter_upwards [hK₀] with y hy using ⟨⟨y, hy⟩, rfl⟩
  · have hpos : ∀ᶠ p in 𝓝 (place 1 y₀), 0 < p.1 1 := by
      refine (((PiLp.continuous_apply 2 _ 1).comp
        continuous_subtype_val).tendsto (place 1 y₀)).eventually_const_lt ?_
      change 0 < 1 * y₀.1 2
      rw [one_mul]
      exact h 2
    filter_upwards [eventually_exists_place (fun i _ => h i) h' hK₀, hpos] with p hp h1
    obtain ⟨y, hy, e0, e1, e2⟩ := hp
    refine ⟨⟨y, hy⟩, Subtype.ext (PiLp.ext fun i => ?_)⟩
    fin_cases i
    · exact e0.symm
    · change 1 * y.1 2 = p.1 1
      rw [one_mul, ← e1, abs_of_pos h1]
    · exact e2.symm

/-- **A chart inside a face.** -/
theorem exists_chart_of_side (φ : Tet × Perm (Fin 4)) {y₀ : Piece} (h : ∀ i, i ≠ 2 → 0 < y₀.1 i)
    (h' : ∀ i, i ≠ 0 → y₀.1 i < 2 / 3) (h2 : y₀.1 2 = 0) :
    ∃ Φ : OpenPartialHomeomorph (GluedSpace side perm fun _ _ => True) (EuclideanHalfSpace 3),
      Quot.mk _ (flagPoint φ y₀) ∈ Φ.source ∧ Φ (Quot.mk _ (flagPoint φ y₀)) = place 1 y₀ := by
  have := compactSpace_truncatedTetrahedron fun _ => True
  have := GluedSpace.t2Space_of_forall_ideal (side := side) (perm := perm)
    (ideal := fun _ _ => True) fun _ _ => trivial
  have hc : ∀ i, Continuous fun y : Piece => y.1 i := fun i =>
    (continuous_apply i).comp continuous_subtype_val
  obtain ⟨δ, hδ, hδy⟩ : ∃ δ > 0, ∀ i, i ≠ 2 → 2 * δ < y₀.1 i := by
    have h3 : ∀ i : Fin 4, 0 < if i = 2 then 1 else y₀.1 i := fun i => by
      split_ifs with hi
      exacts [one_pos, h i hi]
    obtain ⟨i, hi⟩ := Finite.exists_min fun i : Fin 4 => if i = 2 then 1 else y₀.1 i
    refine ⟨(if i = 2 then 1 else y₀.1 i) / 4, by linarith [h3 i], fun j hj => ?_⟩
    have := hi j
    rw [if_neg hj] at this
    linarith [h3 i]
  let K : Set Piece := {y | y.1 2 ≤ δ} ∩ {y | ∀ i, i ≠ 2 → 2 * δ ≤ y.1 i}
  have hK : IsClosed K := by
    refine (isClosed_le (hc 2) continuous_const).inter ?_
    simp only [Set.ofPred_forall]
    exact isClosed_iInter fun i => isClosed_iInter fun _ => isClosed_le continuous_const (hc i)
  have hK₀ : K ∈ 𝓝 y₀ := Filter.inter_mem
    ((((hc 2).tendsto y₀).eventually_lt_const (h2.trans_lt hδ)).mono fun _ => le_of_lt)
    (Filter.eventually_all.2 fun i => Filter.eventually_imp_distrib_left.2 fun hi =>
      (((hc i).tendsto y₀).eventually_const_lt (hδy i hi)).mono fun _ => le_of_lt)
  have : CompactSpace K := isCompact_iff_compactSpace.1 hK.isCompact
  have hne : ∀ y ∈ K, ∀ i, i ≠ 2 → y.1 i ≠ 0 := fun y hy i hi =>
    ((mul_pos two_pos hδ).trans_le (hy.2 i hi)).ne'
  -- the two tetrahedra do not overlap near the face
  have hsep : ∀ y ∈ K, ∀ z ∈ K, flagPoint φ y ≠ flagPoint (crossFun side perm φ) z := by
    intro y hy z hz e
    have e1 : φ.1 = (crossFun side perm φ).1 := congrArg Sigma.fst e
    have e2 : y.1 2 = z.1 ((crossFun side perm φ).2.symm (φ.2 2)) := by
      have := congrFun (congrArg (fun p : Σ _ : Tet, Piece => p.2.1) e) (φ.2 2)
      simpa [flagPoint] using this
    have e3 : (crossFun side perm φ).2.symm (φ.2 2) = 2 := by
      by_contra hi
      linarith [hz.2 _ hi, hy.1.out]
    exact crossFun_ne hperm e1.symm (by rw [← e3, apply_symm_apply, e3])
  let g : K ⊕ K → GluedSpace side perm fun _ _ => True := Sum.elim
    (fun y => Quot.mk _ (flagPoint φ y)) fun y => Quot.mk _ (flagPoint (crossFun side perm φ) y)
  have hg : Continuous g := Continuous.sumElim
    (continuous_quot_mk.comp ((isOpenEmbedding_flagPoint φ).continuous.comp continuous_subtype_val))
    (continuous_quot_mk.comp ((isOpenEmbedding_flagPoint _).continuous.comp continuous_subtype_val))
  let q : K ⊕ K → EuclideanHalfSpace 3 := Sum.elim (fun y => place 1 y) fun y => place (-1) y
  have hq : Continuous q := Continuous.sumElim
    ((continuous_place 1).comp continuous_subtype_val)
    ((continuous_place (-1)).comp continuous_subtype_val)
  have h11 : ∀ y z : K, g (.inl y) = g (.inl z) ↔ y = z := fun y z => by
    refine ⟨fun e => ?_, fun e => e ▸ rfl⟩
    rcases eq_or_eq_of_mk_eq hperm (hne y y.2) e with e | ⟨-, e⟩
    · exact Subtype.ext ((isOpenEmbedding_flagPoint φ).injective e.symm)
    · exact absurd e (hsep z z.2 y y.2)
  have h22 : ∀ y z : K, g (.inr y) = g (.inr z) ↔ y = z := fun y z => by
    refine ⟨fun e => ?_, fun e => e ▸ rfl⟩
    rcases eq_or_eq_of_mk_eq hperm (hne y y.2) e with e | ⟨-, e⟩
    · exact Subtype.ext ((isOpenEmbedding_flagPoint _).injective e.symm)
    · rw [crossFun_crossFun hperm] at e
      exact absurd e.symm (hsep y y.2 z z.2)
  have h12 : ∀ y z : K, g (.inl y) = g (.inr z) ↔ y = z ∧ y.1.1 2 = 0 := fun y z => by
    constructor
    · intro e
      rcases eq_or_eq_of_mk_eq hperm (hne y y.2) e with e | ⟨e0, e⟩
      · exact absurd e.symm (hsep y y.2 z z.2)
      · exact ⟨Subtype.ext ((isOpenEmbedding_flagPoint _).injective e.symm), e0⟩
    · rintro ⟨rfl, e⟩
      exact mk_flagPoint_cross hperm φ e
  refine exists_chart_of_same_fibres (g := g) (q := q) hg hq ?_
    (a := .inl ⟨y₀, mem_of_mem_nhds hK₀⟩) ?_ ?_
  · rintro (y | y) (z | z)
    · exact (h11 y z).trans (Subtype.ext_iff.trans (place_eq_place_iff one_ne_zero).symm)
    · exact (h12 y z).trans ((and_congr_left fun _ => Subtype.ext_iff).trans
        place_one_eq_place_neg_one_iff.symm)
    · rw [eq_comm, h12, Subtype.ext_iff, ← place_one_eq_place_neg_one_iff, eq_comm]
      rfl
    · exact (h22 y z).trans (Subtype.ext_iff.trans (place_eq_place_iff (by norm_num)).symm)
  · refine mem_nhds_of_forall_flagPoint fun z hz => ?_
    rcases eq_or_eq_of_mk_eq hperm (fun i hi => (h i hi).ne') hz.symm with e | ⟨-, e⟩
    · refine ⟨φ, y₀, e.symm, ?_⟩
      filter_upwards [hK₀] with y hy using ⟨.inl ⟨y, hy⟩, rfl⟩
    · refine ⟨_, y₀, e.symm, ?_⟩
      filter_upwards [hK₀] with y hy using ⟨.inr ⟨y, hy⟩, rfl⟩
  · filter_upwards [eventually_exists_place h h' hK₀] with p hp
    obtain ⟨y, hy, e0, e1, e2⟩ := hp
    rcases le_total 0 (p.1 1) with h1 | h1
    · refine ⟨.inl ⟨y, hy⟩, Subtype.ext (PiLp.ext fun i => ?_)⟩
      fin_cases i
      · exact e0.symm
      · change 1 * y.1 2 = p.1 1
        rw [one_mul, ← e1, abs_of_nonneg h1]
      · exact e2.symm
    · refine ⟨.inr ⟨y, hy⟩, Subtype.ext (PiLp.ext fun i => ?_)⟩
      fin_cases i
      · exact e0.symm
      · change -1 * y.1 2 = p.1 1
        rw [← e1, abs_of_nonpos h1]
        ring
      · exact e2.symm

/-- **Charts off the edges.**  A point of the glued space with at most one vanishing coordinate has
a chart with values in the closed half-space.  It is sent to the bounding plane exactly when it lies
on a truncation triangle. -/
theorem exists_chart_of_forall_ne {z : Σ _ : Tet, Piece} {a : Fin 4}
    (h : ∀ i, i ≠ a → z.2.1 i ≠ 0) :
    ∃ Φ : OpenPartialHomeomorph (GluedSpace side perm fun _ _ => True) (EuclideanHalfSpace 3),
      Quot.mk _ z ∈ Φ.source ∧ ((Φ (Quot.mk _ z)).1 0 = 0 ↔ ∃ i, z.2.1 i = 2 / 3) := by
  obtain ⟨h0, hsum, -⟩ := mem_piece.1 z.2.2
  obtain ⟨b, hb⟩ := Finite.exists_max z.2.1
  have hb0 : 0 < z.2.1 b := by
    by_contra hn
    have : ∑ i, z.2.1 i ≤ 0 := Finset.sum_nonpos fun i _ => (hb i).trans (not_lt.1 hn)
    linarith
  obtain ⟨a', ha', hpos⟩ : ∃ a', a' ≠ b ∧ ∀ i, i ≠ a' → 0 < z.2.1 i := by
    by_cases hab : a = b
    · obtain ⟨c, hc⟩ := exists_ne b
      refine ⟨c, hc, fun i _ => ?_⟩
      by_cases hi : i = b
      · exact hi ▸ hb0
      · exact (h0 i).lt_of_ne' (h i (hab ▸ hi))
    · exact ⟨a, hab, fun i hi => (h0 i).lt_of_ne' (h i hi)⟩
  have hflag : ∀ a b : Fin 4, a ≠ b → ∃ π : Perm (Fin 4), π 0 = b ∧ π 2 = a := by decide
  obtain ⟨π, rfl, rfl⟩ := hflag a' b ha'
  obtain ⟨y₀, hy₀⟩ : ∃ y₀ : Piece, flagPoint (z.1, π) y₀ = z := by
    refine ⟨(flagPoint (z.1, π.symm) z.2).2, Sigma.ext rfl (heq_of_eq (Subtype.ext ?_))⟩
    exact funext fun i => congrArg z.2.1 (π.apply_symm_apply i)
  have hy : ∀ i, y₀.1 i = z.2.1 (π i) := fun i => by
    rw [← hy₀]
    exact (congrArg y₀.1 (π.symm_apply_apply i)).symm
  have hle : ∀ i, i ≠ 0 → y₀.1 i ≤ 1 / 2 := fun i hi => by
    have h1 := Finset.sum_le_univ_sum_of_nonneg (s := {i, 0}) (mem_piece.1 y₀.2).1
    rw [(mem_piece.1 y₀.2).2.1, Finset.sum_pair hi] at h1
    have h2 : y₀.1 i ≤ y₀.1 0 := by
      rw [hy, hy]
      exact hb _
    linarith
  have h1 : ∀ i, i ≠ 2 → 0 < y₀.1 i := fun i hi => by
    rw [hy]
    exact hpos _ (π.injective.ne hi)
  have h2 : ∀ i, i ≠ 0 → y₀.1 i < 2 / 3 := fun i hi => (hle i hi).trans_lt (by norm_num)
  have key : (place 1 y₀).1 0 = 0 ↔ ∃ i, z.2.1 i = 2 / 3 := by
    change 2 / 3 - y₀.1 0 = 0 ↔ _
    rw [sub_eq_zero, π.surjective.exists]
    constructor
    · exact fun h => ⟨0, (hy 0).symm.trans h.symm⟩
    · rintro ⟨i, hi⟩
      rw [← hy] at hi
      by_cases h0 : i = 0
      · exact h0 ▸ hi.symm
      · linarith [h2 i h0]
  rw [← hy₀] at key ⊢
  rcases ((mem_piece.1 y₀.2).1 2).eq_or_lt with h3 | h3
  · obtain ⟨Φ, hΦ, e⟩ := exists_chart_of_side hperm (z.1, π) h1 h2 h3.symm
    exact ⟨Φ, hΦ, e ▸ key⟩
  · obtain ⟨Φ, hΦ, e⟩ := exists_chart_of_pos hperm (z.1, π) (fun i => by
      by_cases hi : i = 2
      · exact hi ▸ h3
      · exact h1 i hi) h2
    exact ⟨Φ, hΦ, e ▸ key⟩

end Charts

end ComparisonTheorems.IdealTriangulation
