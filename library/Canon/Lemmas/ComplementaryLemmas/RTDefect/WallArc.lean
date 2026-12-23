/-
The points of walls near a point of a wall.
-/
import Canon.Lemmas.FurtherNotions.RTDefect.LabelProjection

/-!
# Arcs of walls

On the realisation of a decorated sphere the walls are curves: near a point of a wall the points of
walls form an arc, which runs in the direction of the wall.

## Main definitions and results

* `ComplementaryLemmas.RTDefect.IsAhead S x y`: the direction of a wall leads from `x` to `y` on an edge.
* `ComplementaryLemmas.RTDefect.IsWallArc S t α`: the arc `α` of the points of walls near the simplex `t`.
* `ComplementaryLemmas.RTDefect.exists_isWallArc`: these arcs exist.
-/

open Set Filter Topology DefectTQFT DefectTQFT.StratifiedComplex DefectTQFT.RTDefect
open FurtherNotions.RTDefect FurtherTheory FurtherTheory.RTDefect CategoryTheory MonoidalCategory
open TensorCat

noncomputable section

universe v

namespace ComplementaryLemmas.RTDefect

variable {L : Fin 4 → Type*} {S : StratifiedComplex L 1} {a b : ℕ}

section Edge

/-- The points of an edge, from `a` to `b`. -/
def edgePoint (h : {a, b} ∈ S.faces) (r : ℝ) : S.Space :=
  ⟨AffineMap.lineMap (Pi.single a 1) (Pi.single b 1) (projIcc (0 : ℝ) 1 zero_le_one r : ℝ), by
    obtain ⟨r, h₀, h₁⟩ := projIcc (0 : ℝ) 1 zero_le_one r
    refine mem_points_of_mem_faces h (fun v => ?_) (fun v hv => ?_) ?_
    · simp only [AffineMap.lineMap_apply_module, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
        Pi.single_apply]
      split_ifs <;> linarith
    · simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hv
      simp [AffineMap.lineMap_apply_module, hv.1, hv.2]
    · simp [AffineMap.lineMap_apply_module, Finset.sum_add_distrib, Pi.single_apply]⟩

variable (h : {a, b} ∈ S.faces)

theorem continuous_edgePoint : Continuous (edgePoint h) :=
  (AffineMap.lineMap_continuous.comp
    (continuous_subtype_val.comp continuous_projIcc)).subtype_mk _

theorem edgePoint_apply {r : ℝ} (hr : r ∈ Icc (0 : ℝ) 1) (v : ℕ) :
    (edgePoint h r).1 v = (if v = a then 1 - r else 0) + if v = b then r else 0 := by
  simp [edgePoint, AffineMap.lineMap_apply_module, Pi.single_apply, projIcc_of_mem _ hr]

theorem edgePoint_right (hab : a ≠ b) {r : ℝ} (hr : r ∈ Icc (0 : ℝ) 1) :
    (edgePoint h r).1 b = r := by
  simp [edgePoint_apply h hr, hab.symm]

theorem injOn_edgePoint (hab : a ≠ b) : InjOn (edgePoint h) (Icc 0 1) := fun r hr s hs hrs => by
  rw [← edgePoint_right h hab hr, hrs, edgePoint_right h hab hs]

theorem support_edgePoint (hab : a ≠ b) {r : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1) :
    S.support (edgePoint h r).1 = {a, b} := by
  ext v
  rw [← ne_zero_iff_mem_support, edgePoint_apply h (Ioo_subset_Icc_self hr), Finset.mem_insert,
    Finset.mem_singleton]
  by_cases ha : v = a
  · subst ha
    simp [hab, sub_ne_zero, hr.2.ne']
  · simp [ha, hr.1.ne']

theorem support_edgePoint_zero : S.support (edgePoint h 0).1 = {a} := by
  ext v
  rw [← ne_zero_iff_mem_support, edgePoint_apply h (left_mem_Icc.2 zero_le_one)]
  simp

theorem eq_edgePoint (hab : a ≠ b) {x : S.Space} (hx : S.support x.1 ⊆ {a, b}) :
    x.1 b ∈ Icc (0 : ℝ) 1 ∧ edgePoint h (x.1 b) = x := by
  have h₁ := sum_eq_one S x (subset_vertexFinset h) hx
  rw [Finset.sum_pair hab] at h₁
  have hb : x.1 b ∈ Icc (0 : ℝ) 1 := ⟨x.2.1 b, by linarith [x.2.1 a]⟩
  refine ⟨hb, Subtype.ext (funext fun v => ?_)⟩
  rw [edgePoint_apply h hb]
  by_cases ha : v = a
  · subst ha
    simp [hab, ← h₁]
  · by_cases hb : v = b
    · subst hb
      simp [ha]
    · simpa [ha, hb] using (eq_zero_of_support_subset x hx (by simp [ha, hb])).symm

/-- The inner points of an edge. -/
theorem exists_eq_edgePoint (hab : a ≠ b) {x : S.Space} (hx : S.support x.1 = {a, b}) :
    ∃ r ∈ Ioo (0 : ℝ) 1, edgePoint h r = x := by
  obtain ⟨hb, he⟩ := eq_edgePoint h hab hx.le
  have h₁ := sum_eq_one S x (subset_vertexFinset h) hx.le
  rw [Finset.sum_pair hab] at h₁
  have ha' := (ne_zero_iff_mem_support x a).2 (by simp [hx])
  have hb' := (ne_zero_iff_mem_support x b).2 (by simp [hx])
  exact ⟨_, ⟨hb.1.lt_of_ne hb'.symm, by linarith [(x.2.1 a).lt_of_ne ha'.symm]⟩, he⟩

end Edge

/-- On an edge of a wall the point `y` is ahead of `x`. -/
def IsAhead (S : StratifiedComplex L 1) (x y : S.Space) : Prop :=
  ∃ a b, IsWallEdge S a b ∧ IsInward S b a ∧ S.support x.1 ⊆ {a, b} ∧ S.support y.1 ⊆ {a, b} ∧
    x.1 b < y.1 b

theorem not_isAhead_self (x : S.Space) : ¬ IsAhead S x x :=
  fun ⟨_, _, _, _, _, _, h⟩ => h.false

theorem isAhead_iff (hab : IsWallEdge S a b) (hi : IsInward S b a) {x y : S.Space}
    (hxy : S.support x.1 ∪ S.support y.1 = {a, b}) : IsAhead S x y ↔ x.1 b < y.1 b := by
  refine ⟨?_, fun h => ⟨a, b, hab, hi, hxy ▸ Finset.subset_union_left,
    hxy ▸ Finset.subset_union_right, h⟩⟩
  rintro ⟨a', b', hab', hi', hx, hy, h⟩
  have hs : ({a, b} : Finset ℕ) = {a', b'} := Finset.eq_of_subset_of_card_le
    (hxy ▸ Finset.union_subset hx hy) (by rw [Finset.card_pair hab.1, Finset.card_pair hab'.1])
  have hb : b' ∈ ({a, b} : Finset ℕ) := by simp [hs]
  have ha : a' ∈ ({a, b} : Finset ℕ) := by simp [hs]
  simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
  rcases hb with rfl | rfl
  · obtain rfl := ha.resolve_left hab'.1
    exact ((isInward_iff_not hab.1).1 hi' hi).elim
  · exact h

/-- A parametrisation of the points of walls near a point of a wall. -/
structure IsWallArc (S : StratifiedComplex L 1) (t : Finset ℕ) (α : ℝ → S.Space) : Prop where
  continuous : Continuous α
  injOn : InjOn α (Icc (-1) 1)
  image_eq : α '' Ioo (-1) 1 = {x | t ⊆ S.support x.1 ∧ ∀ c, S.labelAt x ≠ some ⟨3, c⟩}
  isAhead_iff : ∀ s ∈ Ioo (-1 : ℝ) 1, ∀ᶠ s' in 𝓝 s, (IsAhead S (α s) (α s') ↔ s < s') ∧
    (IsAhead S (α s') (α s) ↔ s' < s)

/-- A simplex in a wall is a vertex or an edge. -/
theorem card_le_two {s : Finset ℕ} (hs : s ∈ S.faces) (h : ∀ c, S.label s ≠ some ⟨3, c⟩) :
    s.card ≤ 2 := by
  obtain ⟨⟨i, x⟩, hx⟩ := Option.isSome_iff_exists.1 hs
  have h₁ := S.card_le hx
  have h₂ : (i : ℕ) ≠ 3 := fun e => by
    obtain rfl : i = 3 := Fin.ext e
    exact h x hx
  have h₃ := i.is_le
  simp only at h₁
  omega

/-- The points in no region near a vertex are on the edges of walls there. -/
theorem exists_isWallEdge {p : ℕ} {x : S.Space} (hp : p ∈ S.support x.1)
    (hx : ∀ c, S.labelAt x ≠ some ⟨3, c⟩) (h : S.support x.1 ≠ {p}) :
    ∃ u, IsWallEdge S p u ∧ S.support x.1 = {p, u} := by
  obtain ⟨u, hu, hup⟩ : ∃ u ∈ S.support x.1, u ≠ p := by
    by_contra! h'
    exact h (Finset.eq_singleton_iff_unique_mem.2 ⟨hp, h'⟩)
  have hs : {p, u} = S.support x.1 := Finset.eq_of_subset_of_card_le
    (Finset.insert_subset hp (Finset.singleton_subset_iff.2 hu))
    (by rw [Finset.card_pair hup.symm]; exact card_le_two x.2.2.2.1 hx)
  refine ⟨u, ⟨hup.symm, ?_⟩, hs.symm⟩
  have hf := x.2.2.2.1
  rw [← hs] at hf
  obtain ⟨⟨i, y⟩, hy⟩ := Option.isSome_iff_exists.1 hf
  have h₁ := S.card_le hy
  rw [Finset.card_pair hup.symm] at h₁
  have h₂ : (i : ℕ) ≠ 3 := fun e => by
    obtain rfl : i = 3 := Fin.ext e
    exact hx y (by rw [labelAt, ← hs, hy])
  have h₃ := i.is_le
  obtain rfl : i = 2 := Fin.ext (by simp only at h₁; simp; omega)
  exact ⟨y, hy⟩

theorem exists_isWallArc_edge (hab : IsWallEdge S a b) (hi : IsInward S b a) :
    ∃ α, IsWallArc S {a, b} α := by
  have h : {a, b} ∈ S.faces := mem_faces.2 (by rw [hab.2.choose_spec]; rfl)
  have hI {s : ℝ} (hs : s ∈ Icc (-1 : ℝ) 1) : (1 + s) / 2 ∈ Icc (0 : ℝ) 1 :=
    ⟨by linarith [hs.1], by linarith [hs.2]⟩
  have hI' {s : ℝ} (hs : s ∈ Ioo (-1 : ℝ) 1) : (1 + s) / 2 ∈ Ioo (0 : ℝ) 1 :=
    ⟨by linarith [hs.1], by linarith [hs.2]⟩
  refine ⟨fun s => edgePoint h ((1 + s) / 2), (continuous_edgePoint h).comp (by fun_prop),
    fun s hs t ht hst => ?_, Set.ext fun x => ⟨?_, fun hx => ?_⟩, fun s hs => ?_⟩
  · have := injOn_edgePoint h hab.1 (hI hs) (hI ht) hst
    linarith
  · rintro ⟨s, hs, rfl⟩
    have e := support_edgePoint h hab.1 (hI' hs)
    refine ⟨e.ge, fun c hc => ?_⟩
    rw [labelAt, e, hab.2.choose_spec] at hc
    exact absurd (congrArg (fun z : Σ i, L i => (z.1 : ℕ)) (Option.some.inj hc)) (by norm_num)
  · obtain ⟨r, hr, rfl⟩ := exists_eq_edgePoint h hab.1 (Finset.eq_of_subset_of_card_le hx.1
      (by rw [Finset.card_pair hab.1]; exact card_le_two x.2.2.2.1 hx.2)).symm
    exact ⟨2 * r - 1, ⟨by linarith [hr.1], by linarith [hr.2]⟩, by ring_nf⟩
  · filter_upwards [Ioo_mem_nhds hs.1 hs.2] with s' hs'
    have e := support_edgePoint h hab.1 (hI' hs)
    have e' := support_edgePoint h hab.1 (hI' hs')
    rw [isAhead_iff hab hi (by rw [e, e', Finset.union_idempotent]),
      isAhead_iff hab hi (by rw [e, e', Finset.union_idempotent]),
      edgePoint_right h hab.1 (hI (Ioo_subset_Icc_self hs)),
      edgePoint_right h hab.1 (hI (Ioo_subset_Icc_self hs'))]
    constructor <;> constructor <;> intro <;> linarith

theorem exists_isWallArc_vertex {p : ℕ} (hp : ∀ c, S.label {p} ≠ some ⟨3, c⟩)
    (hn : ∀ u, IsWallEdge S p u ↔ u = a ∨ u = b) (ha : IsInward S p a) (hb : ¬ IsInward S p b) :
    ∃ α, IsWallArc S {p} α := by
  have hpa := (hn a).2 (.inl rfl)
  have hpb := (hn b).2 (.inr rfl)
  have fa : {p, a} ∈ S.faces := mem_faces.2 (by rw [hpa.2.choose_spec]; rfl)
  have fb : {p, b} ∈ S.faces := mem_faces.2 (by rw [hpb.2.choose_spec]; rfl)
  have hap : IsWallEdge S a p := ⟨hpa.1.symm, Finset.pair_comm p a ▸ hpa.2⟩
  have hb' : IsInward S b p := (isInward_iff_not hpb.1.symm).2 hb
  have h0 : edgePoint fa 0 = edgePoint fb 0 := Subtype.ext (funext fun v => by
    rw [edgePoint_apply fa (left_mem_Icc.2 zero_le_one),
      edgePoint_apply fb (left_mem_Icc.2 zero_le_one)]
    simp)
  set α : ℝ → S.Space := fun s => if 0 ≤ s then edgePoint fb s else edgePoint fa (-s) with hα
  have hα₁ {s : ℝ} (hs : 0 ≤ s) : α s = edgePoint fb s := if_pos hs
  have hα₂ {s : ℝ} (hs : s ≤ 0) : α s = edgePoint fa (-s) := by
    rcases hs.eq_or_lt with rfl | hs
    · rw [hα₁ le_rfl, neg_zero, h0]
    · exact if_neg hs.not_ge
  have hsupp (s : ℝ) (hs : s ∈ Ioo (-1 : ℝ) 1) : S.support (α s).1 =
      if 0 < s then {p, b} else if s < 0 then {p, a} else {p} := by
    rcases lt_trichotomy s 0 with h | rfl | h
    · rw [hα₂ h.le, support_edgePoint fa hpa.1 ⟨by linarith, by linarith [hs.1]⟩, if_neg h.not_gt,
        if_pos h]
    · rw [hα₁ le_rfl, support_edgePoint_zero]
      simp
    · rw [hα₁ h.le, support_edgePoint fb hpb.1 ⟨h, hs.2⟩, if_pos h]
  have hab : a ≠ b := fun e => hb (e ▸ ha)
  have hcoord {s : ℝ} (hs : s ∈ Icc (-1 : ℝ) 1) : (α s).1 b - (α s).1 a = s := by
    rcases le_total 0 s with h | h
    · rw [hα₁ h, edgePoint_right fb hpb.1 ⟨h, hs.2⟩, edgePoint_apply fb ⟨h, hs.2⟩]
      simp [hpa.1.symm, hab]
    · rw [hα₂ h, edgePoint_right fa hpa.1 ⟨by linarith, by linarith [hs.1]⟩,
        edgePoint_apply fa ⟨by linarith, by linarith [hs.1]⟩]
      simp [hpb.1.symm, hab.symm]
  refine ⟨α, Continuous.if_le (continuous_edgePoint fb) ((continuous_edgePoint fa).comp
    continuous_neg) continuous_const continuous_id fun s hs => ?_, fun s hs t ht hst => ?_,
    Set.ext fun x => ⟨?_, fun hx => ?_⟩, fun s hs => ?_⟩
  · obtain rfl : 0 = s := hs
    simp [h0]
  · rw [← hcoord hs, hst, hcoord ht]
  · rintro ⟨s, hs, rfl⟩
    refine ⟨by rw [hsupp s hs]; split_ifs <;> simp, fun c hc => ?_⟩
    rw [labelAt, hsupp s hs] at hc
    split_ifs at hc
    · rw [hpb.2.choose_spec] at hc
      exact absurd (congrArg (fun z : Σ i, L i => (z.1 : ℕ)) (Option.some.inj hc)) (by norm_num)
    · rw [hpa.2.choose_spec] at hc
      exact absurd (congrArg (fun z : Σ i, L i => (z.1 : ℕ)) (Option.some.inj hc)) (by norm_num)
    · exact hp c hc
  · have hpx := Finset.singleton_subset_iff.1 hx.1
    by_cases h : S.support x.1 = {p}
    · exact ⟨0, by norm_num, by
        rw [hα₁ le_rfl, ← (eq_edgePoint fb hpb.1 (h.le.trans (by simp))).2,
          eq_zero_of_support_subset x h.le (by simpa using hpb.1.symm)]⟩
    · obtain ⟨u, hw, hs⟩ := exists_isWallEdge hpx hx.2 h
      rcases (hn u).1 hw with rfl | rfl
      · obtain ⟨r, hr, rfl⟩ := exists_eq_edgePoint fa hpa.1 hs
        exact ⟨-r, ⟨by linarith [hr.2], by linarith [hr.1]⟩, by
          rw [hα₂ (by linarith [hr.1]), neg_neg]⟩
      · obtain ⟨r, hr, rfl⟩ := exists_eq_edgePoint fb hpb.1 hs
        exact ⟨r, ⟨by linarith [hr.1], hr.2⟩, hα₁ hr.1.le⟩
  have hpos {s s' : ℝ} (hs : s ∈ Ico (0 : ℝ) 1) (hs' : s' ∈ Ico (0 : ℝ) 1) :
      IsAhead S (α s) (α s') ↔ s < s' := by
    rcases eq_or_ne s s' with rfl | hne
    · exact iff_of_false (not_isAhead_self _) (lt_irrefl _)
    rw [isAhead_iff hpb hb', hα₁ hs.1, hα₁ hs'.1, edgePoint_right fb hpb.1 (Ico_subset_Icc_self hs),
      edgePoint_right fb hpb.1 (Ico_subset_Icc_self hs')]
    rw [hsupp s ⟨by linarith [hs.1], hs.2⟩, hsupp s' ⟨by linarith [hs'.1], hs'.2⟩,
      if_neg hs.1.not_gt, if_neg hs'.1.not_gt]
    rcases hs.1.eq_or_lt with rfl | h
    · rw [if_neg (lt_irrefl _), if_pos (hs'.1.lt_of_ne hne)]
      simp
    · rw [if_pos h]
      split_ifs <;> simp [Finset.pair_comm]
  have hneg {s s' : ℝ} (hs : s ∈ Ioc (-1 : ℝ) 0) (hs' : s' ∈ Ioc (-1 : ℝ) 0) :
      IsAhead S (α s) (α s') ↔ s < s' := by
    rcases eq_or_ne s s' with rfl | hne
    · exact iff_of_false (not_isAhead_self _) (lt_irrefl _)
    rw [isAhead_iff hap ha, hα₂ hs.2, hα₂ hs'.2,
      edgePoint_apply fa ⟨by linarith [hs.2], by linarith [hs.1]⟩,
      edgePoint_apply fa ⟨by linarith [hs'.2], by linarith [hs'.1]⟩]
    · simp [hpa.1]
    rw [hsupp s ⟨hs.1, by linarith [hs.2]⟩, hsupp s' ⟨hs'.1, by linarith [hs'.2]⟩,
      if_neg hs.2.not_gt, if_neg hs'.2.not_gt, Finset.pair_comm a p]
    rcases hs.2.eq_or_lt with rfl | h
    · rw [if_neg (lt_irrefl _), if_pos (hs'.2.lt_of_ne hne.symm)]
      simp
    · rw [if_pos h]
      split_ifs <;> simp [Finset.pair_comm]
  rcases lt_trichotomy s 0 with h | rfl | h
  · filter_upwards [Ioo_mem_nhds hs.1 h] with s' hs'
    exact ⟨hneg ⟨hs.1, h.le⟩ (Ioo_subset_Ioc_self hs'), hneg (Ioo_subset_Ioc_self hs') ⟨hs.1, h.le⟩⟩
  · filter_upwards [Ioo_mem_nhds hs.1 hs.2] with s' hs'
    rcases le_total 0 s' with h | h
    · exact ⟨hpos ⟨le_rfl, hs.2⟩ ⟨h, hs'.2⟩, hpos ⟨h, hs'.2⟩ ⟨le_rfl, hs.2⟩⟩
    · exact ⟨hneg ⟨hs.1, le_rfl⟩ ⟨hs'.1, h⟩, hneg ⟨hs'.1, h⟩ ⟨hs.1, le_rfl⟩⟩
  · filter_upwards [Ioo_mem_nhds h hs.2] with s' hs'
    exact ⟨hpos ⟨h.le, hs.2⟩ (Ioo_subset_Ico_self hs'), hpos (Ioo_subset_Ico_self hs') ⟨h.le, hs.2⟩⟩

variable {k : Type v} [Field k] {ι : Type (v + 1)} {C : ι → Type (v + 1)}
  [∀ i, Category.{v} (C i)] [∀ i, Preadditive (C i)] [∀ i, Linear k (C i)]
  [∀ i, MonoidalCategory (C i)] [∀ i, BraidedCategory (C i)] {θ : ∀ i, 𝟭 (C i) ≅ 𝟭 (C i)}
  {P : ∀ i j, FoldedProduct k (θ i) (θ j)}
  {E : ∀ {n : ℕ} (f : Fin n → ι), RegionProduct k fun a => θ (f a)}
  {S : StratifiedComplex (rtLabels P E PEmpty.{v + 2}) 1}

/-- Near a point of a wall the points of walls form an arc. -/
theorem exists_isWallArc (hS : ∀ v ∈ S.vertices, IsModelledAt (higherData P E).adjacency S v)
    {t : Finset ℕ} {w : WallLabel P} (ht : S.label t = some ⟨2, w⟩) : ∃ α, IsWallArc S t α := by
  have hf : t ∈ S.faces := mem_faces.2 (by rw [ht]; rfl)
  have h₃ (c) : S.label t ≠ some ⟨3, c⟩ := fun h => absurd (congrArg
    (fun z : Σ i, HigherLabel P E i => (z.1 : ℕ)) (Option.some.inj (ht.symm.trans h))) (by norm_num)
  have h₁ := (nonempty_of_mem_faces hf).card_pos
  obtain h | h : t.card = 1 ∨ t.card = 2 := by
    have := card_le_two hf h₃
    omega
  · obtain ⟨p, rfl⟩ := Finset.card_eq_one.1 h
    obtain ⟨a, b, hab, hn, hi⟩ := exists_wallEdges hS ht
    exact exists_isWallArc_vertex h₃ hn ((hi a ((hn a).2 (.inl rfl))).2.2 rfl) fun h =>
      hab ((hi b ((hn b).2 (.inr rfl))).2.1 h).symm
  · obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.1 h
    by_cases hi : IsInward S b a
    · exact exists_isWallArc_edge ⟨hab, w, ht⟩ hi
    · rw [Finset.pair_comm] at ht ⊢
      exact exists_isWallArc_edge ⟨hab.symm, w, ht⟩ ((isInward_iff_not hab).2 hi)

end ComplementaryLemmas.RTDefect
