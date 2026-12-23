/-
Polygons in the annulus as polygonal pictures with one hole.
-/
import Canon.Lemmas.ComparisonTheorems.AnnularIsotopy.VertexGraph

/-!
# The net of a polygon in the annulus

A polygon in the annulus becomes a polygonal picture with one hole when the marked points of the
inner rectangle are joined by spokes to a new vertex in the middle of that rectangle.

## Main definitions

* `ComparisonTheorems.AnnularIsotopy.graphNet`: the graph of the picture.

## Main results

* `ComparisonTheorems.AnnularIsotopy.IsPolygonIn.isDrawn`: the picture is drawn.
-/

open Set PlanarAlgebra Autonomous

namespace ComparisonTheorems.AnnularIsotopy

variable {j k : ℕ}

/-! ### Coordinates -/

/-- The coordinates in which the picture is swept: from top to bottom, and counted from the left. -/
noncomputable def toSweep : ℂ →ₗ[ℝ] ℝ × ℝ := -(Complex.imLm.prod Complex.reLm)

/-- The coordinates of a point. -/
@[simp] theorem toSweep_apply (z : ℂ) : toSweep z = (-z.im, -z.re) := rfl

/-- Different points have different coordinates. -/
theorem toSweep_injective : Function.Injective toSweep := fun _ _ h =>
  Complex.ext (neg_injective (congrArg Prod.snd h)) (neg_injective (congrArg Prod.fst h))

/-- In these coordinates segments stay segments. -/
theorem toSweep_image_segment (z w : ℂ) :
    segment ℝ (toSweep z) (toSweep w) = toSweep '' segment ℝ z w :=
  (image_segment ℝ toSweep.toAffineMap z w).symm

/-- The middle of the hole. -/
noncomputable def holeCentre (j : ℕ) : ℂ := ⟨((j : ℝ) + 1) / 2, 1 / 2⟩

/-- The marked points of the inner rectangle, on its upper (`true`) and lower edge. -/
def innerMark (j : ℕ) (s : Bool × Fin j) : ℂ := ⟨(s.2 : ℝ) + 1, bif s.1 then 1 else 0⟩

/-- The marked points of the outer rectangle, on its upper (`true`) and lower edge. -/
noncomputable def outerMark (j k : ℕ) (s : Bool × Fin k) : ℂ :=
  ⟨((j : ℝ) + 2) * ((s.2 : ℝ) + 1) - 1 / 2, bif s.1 then (j : ℝ) + 3 / 2 else -(1 / 2)⟩

/-- The marked points of the annulus are those of its two rectangles. -/
theorem mem_annulusMarks_iff {z : ℂ} :
    z ∈ annulusMarks j k ↔ (∃ s, innerMark j s = z) ∨ ∃ s, outerMark j k s = z := by
  rw [mem_annulusMarks]
  refine or_congr ?_ ?_
  · constructor
    · rintro ⟨⟨i, h₁, h₂, h₃⟩, h | h⟩
      · refine ⟨(false, ⟨i - 1, by omega⟩), Complex.ext ?_ h.symm⟩
        show ((i - 1 : ℕ) : ℝ) + 1 = z.re
        rw [h₃, Nat.cast_sub h₁, Nat.cast_one, sub_add_cancel]
      · refine ⟨(true, ⟨i - 1, by omega⟩), Complex.ext ?_ h.symm⟩
        show ((i - 1 : ℕ) : ℝ) + 1 = z.re
        rw [h₃, Nat.cast_sub h₁, Nat.cast_one, sub_add_cancel]
    · rintro ⟨⟨b, i⟩, rfl⟩
      refine ⟨⟨i + 1, by omega, by omega, by simp [innerMark]⟩, ?_⟩
      cases b
      · exact Or.inl rfl
      · exact Or.inr rfl
  · constructor
    · rintro ⟨⟨i, h₁, h₂, h₃⟩, h | h⟩
      · refine ⟨(false, ⟨i - 1, by omega⟩), Complex.ext ?_ h.symm⟩
        show ((j : ℝ) + 2) * (((i - 1 : ℕ) : ℝ) + 1) - 1 / 2 = z.re
        rw [h₃, Nat.cast_sub h₁, Nat.cast_one, sub_add_cancel]
      · refine ⟨(true, ⟨i - 1, by omega⟩), Complex.ext ?_ h.symm⟩
        show ((j : ℝ) + 2) * (((i - 1 : ℕ) : ℝ) + 1) - 1 / 2 = z.re
        rw [h₃, Nat.cast_sub h₁, Nat.cast_one, sub_add_cancel]
    · rintro ⟨⟨b, i⟩, rfl⟩
      refine ⟨⟨i + 1, by omega, by omega, by simp [outerMark]⟩, ?_⟩
      cases b
      · exact Or.inl rfl
      · exact Or.inr rfl

/-- The marked points of the inner rectangle do not lie at its corners. -/
theorem re_innerMark_mem (s : Bool × Fin j) : (innerMark j s).re ∈ Ioo (0 : ℝ) ((j : ℝ) + 1) := by
  have h : ((s.2 : ℕ) : ℝ) < j := by exact_mod_cast s.2.2
  have h' : (0 : ℝ) ≤ (s.2 : ℕ) := Nat.cast_nonneg _
  constructor <;> simp only [innerMark] <;> linarith

/-- The middle of the hole does not lie in the annulus. -/
theorem holeCentre_notMem : holeCentre j ∉ annulus j k := by
  rw [mem_annulus' rfl rfl rfl]
  rintro ⟨-, h⟩
  have hj : (0 : ℝ) ≤ j := Nat.cast_nonneg j
  exact h ⟨⟨by simp only [holeCentre]; linarith, by simp only [holeCentre]; linarith⟩,
    by norm_num [holeCentre], by norm_num [holeCentre]⟩

/-- A spoke meets the annulus only at its marked point. -/
theorem eq_innerMark_of_mem {z : ℂ} (hz : z ∈ annulus j k) {s : Bool × Fin j}
    (hs : z ∈ segment ℝ (holeCentre j) (innerMark j s)) : z = innerMark j s := by
  rw [segment_eq_image'] at hs
  obtain ⟨t, ht, rfl⟩ := hs
  rcases ht.2.eq_or_lt with rfl | ht'
  · simp
  · rw [mem_annulus' rfl rfl rfl] at hz
    refine absurd ?_ hz.2
    have h₁ := re_innerMark_mem s
    have hj : (0 : ℝ) ≤ j := Nat.cast_nonneg j
    simp only [Complex.add_re, Complex.add_im, Complex.real_smul, Complex.mul_re, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.sub_re, Complex.sub_im, zero_mul, sub_zero,
      add_zero]
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · simp only [holeCentre]
      nlinarith [mul_nonneg ht.1 h₁.1.le]
    · simp only [holeCentre]
      nlinarith [mul_nonneg ht.1 (sub_nonneg.2 h₁.2.le)]
    · obtain ⟨b, i⟩ := s
      cases b <;> simp only [holeCentre, innerMark, cond_true, cond_false] <;>
        constructor <;> linarith [ht.1]

/-- Two spokes only meet in the middle of the hole. -/
theorem eq_holeCentre_of_mem {z : ℂ} {s s' : Bool × Fin j} (hne : s ≠ s')
    (hs : z ∈ segment ℝ (holeCentre j) (innerMark j s))
    (hs' : z ∈ segment ℝ (holeCentre j) (innerMark j s')) : z = holeCentre j := by
  rw [segment_eq_image'] at hs hs'
  obtain ⟨t, ht, rfl⟩ := hs
  obtain ⟨t', ht', h⟩ := hs'
  have him := congrArg Complex.im h
  have hre := congrArg Complex.re h
  simp only [Complex.add_re, Complex.add_im, Complex.real_smul, Complex.mul_re, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.sub_re, Complex.sub_im, zero_mul, sub_zero,
      add_zero, add_right_inj] at him hre
  have ht0 : t = 0 := by
    obtain ⟨b, i⟩ := s
    obtain ⟨b', i'⟩ := s'
    by_cases hb : b = b'
    · subst hb
      have hi : (i : ℝ) ≠ i' := fun hi => hne (Prod.ext rfl (Fin.ext (by exact_mod_cast hi)))
      have htt : t' = t := by
        cases b <;> simp only [holeCentre, innerMark, cond_true, cond_false] at him <;> linarith
      subst htt
      simp only [innerMark] at hre
      have : t' * ((i : ℝ) - i') = 0 := by linarith
      exact (mul_eq_zero.1 this).resolve_right (sub_ne_zero.2 hi)
    · have h₁ := ht.1
      have h₂ := ht'.1
      cases b <;> cases b' <;> first
        | exact absurd rfl hb
        | (simp only [holeCentre, innerMark, cond_true, cond_false] at him; linarith)
  simp [ht0]


/-- The marked points of the inner rectangle are different. -/
theorem innerMark_injective : Function.Injective (innerMark j) := by
  rintro ⟨b, i⟩ ⟨b', i'⟩ h
  have h₁ := congrArg Complex.re h
  have h₂ := congrArg Complex.im h
  simp only [innerMark, add_left_inj, Nat.cast_inj] at h₁ h₂
  refine Prod.ext ?_ (Fin.ext h₁)
  cases b <;> cases b' <;> simp_all

/-- The marked points of the two rectangles are different. -/
theorem innerMark_ne_outerMark (s : Bool × Fin j) (s' : Bool × Fin k) :
    innerMark j s ≠ outerMark j k s' := by
  intro h
  have h₂ := congrArg Complex.im h
  have hj : (0 : ℝ) ≤ j := Nat.cast_nonneg j
  obtain ⟨b, i⟩ := s
  obtain ⟨b', i'⟩ := s'
  cases b <;> cases b' <;> simp only [innerMark, outerMark, cond_true, cond_false] at h₂ <;>
    linarith

/-! ### The graph -/

variable {W : Type} {Adj : W → W → Prop} {E : Set W}

/-- The edges of the polygon: pairs of neighbours in some fixed order. -/
abbrev Pair (Adj : W → W → Prop) : Type :=
  {x : W × W // Adj x.1 x.2 ∧ WellOrderingRel x.1 x.2}

/-- The vertex at an end of an edge of the polygon. -/
def Pair.vert (d : Pair Adj × Bool) : W := bif d.2 then d.1.1.2 else d.1.1.1

/-- The graph of the picture, with the vertices `m` at the marked points of the inner rectangle and
the ends `D` at those of the outer rectangle. -/
def graphNet (m : Bool × Fin j → W) (D : Bool × Fin k → Pair Adj × Bool) :
    Net (Option W) (Pair Adj ⊕ Bool × Fin j) where
  vert d := d.1.elim (fun x => some (Pair.vert (x, d.2))) fun s => bif d.2 then some (m s) else none
  hole := none
  ins := List.ofFn fun i => (Sum.inl (D (true, i)).1, (D (true, i)).2)
  outs := List.ofFn fun i => (Sum.inl (D (false, i)).1, (D (false, i)).2)
  up := List.ofFn fun i => (Sum.inr (true, i), false)
  down := List.ofFn fun i => (Sum.inr (false, i), false)

/-- The places of the vertices of the picture. -/
noncomputable def graphPlace (j : ℕ) (p : W → ℂ) (o : Option W) : ℝ × ℝ :=
  toSweep (o.elim (holeCentre j) p)

/-! ### Neighbours and edges -/

/-- The two ends of an edge are neighbours. -/
theorem IsCurveGraph.adj (hG : IsCurveGraph Adj E) (d : Pair Adj × Bool) :
    Adj (Pair.vert d) (Pair.vert (Net.flip d)) := by
  obtain ⟨x, _ | _⟩ := d
  · exact x.2.1
  · exact hG.symm _ _ x.2.1

/-- Two neighbours are the ends of an edge. -/
theorem IsCurveGraph.exists_pair (hG : IsCurveGraph Adj E) {v w : W} (h : Adj v w) :
    ∃ d : Pair Adj × Bool, Pair.vert d = v ∧ Pair.vert (Net.flip d) = w := by
  rcases trichotomous_of WellOrderingRel v w with h' | h' | h'
  · exact ⟨(⟨(v, w), h, h'⟩, false), rfl, rfl⟩
  · exact absurd h' (hG.ne v w h)
  · exact ⟨(⟨(w, v), hG.symm v w h, h'⟩, true), rfl, rfl⟩

/-- An end of an edge is determined by its vertex and the vertex at the other end. -/
theorem Pair.ext_vert {d d' : Pair Adj × Bool} (h : Pair.vert d = Pair.vert d')
    (h' : Pair.vert (Net.flip d) = Pair.vert (Net.flip d')) : d = d' := by
  obtain ⟨⟨⟨v, w⟩, hx, hr⟩, b⟩ := d
  obtain ⟨⟨⟨v', w'⟩, hx', hr'⟩, b'⟩ := d'
  cases b <;> cases b' <;> simp only [Pair.vert, Net.flip, cond_true, cond_false, Bool.not_true,
    Bool.not_false] at h h' <;> subst h h'
  · rfl
  · exact absurd hr' (asymm_of WellOrderingRel hr)
  · exact absurd hr' (asymm_of WellOrderingRel hr)
  · rfl

/-- At a marked vertex there is one end of an edge. -/
theorem IsCurveGraph.eq_of_vert_eq (hG : IsCurveGraph Adj E) {d d' : Pair Adj × Bool}
    (h : Pair.vert d' = Pair.vert d) (hd : Pair.vert d ∈ E) : d' = d := by
  obtain ⟨u, hu⟩ := hG.outer _ hd
  refine Pair.ext_vert h ?_
  have h₁ := hG.adj d
  have h₂ := hG.adj d'
  rw [h, hu] at h₂
  rw [hu] at h₁
  rw [h₁, h₂]

/-- At the other vertices there are two ends of edges. -/
theorem IsCurveGraph.exists_ne_vert_eq (hG : IsCurveGraph Adj E) (d : Pair Adj × Bool)
    (hd : Pair.vert d ∉ E) :
    ∃ d', d' ≠ d ∧ ∀ d'', Pair.vert d'' = Pair.vert d ↔ d'' = d ∨ d'' = d' := by
  obtain ⟨u, w, huw, hu⟩ := hG.inner _ hd
  have key : ∃ w', w' ≠ Pair.vert (Net.flip d) ∧
      ∀ x, Adj (Pair.vert d) x ↔ x = Pair.vert (Net.flip d) ∨ x = w' := by
    rcases (hu _).1 (hG.adj d) with h | h
    · exact ⟨w, h ▸ huw.symm, fun x => by rw [hu, h]⟩
    · exact ⟨u, h ▸ huw, fun x => by rw [hu, h, or_comm]⟩
  obtain ⟨w', hw', hx⟩ := key
  obtain ⟨d', h₁, h₂⟩ := hG.exists_pair ((hx w').2 (Or.inr rfl))
  refine ⟨d', fun h => hw' (by rw [← h₂, h]), fun d'' => ⟨fun h => ?_, ?_⟩⟩
  · rcases (hx _).1 (h ▸ hG.adj d'') with h' | h'
    · exact Or.inl (Pair.ext_vert h h')
    · exact Or.inr (Pair.ext_vert (h.trans h₁.symm) (h'.trans h₂.symm))
  · rintro (rfl | rfl)
    · rfl
    · exact h₁

/-! ### Polygons in the annulus -/

namespace IsPolygonIn

variable {p : W → ℂ} (hP : IsPolygonIn j k Adj E p) (hG : IsCurveGraph Adj E)
include hP hG

omit hP in
/-- Every vertex has a neighbour. -/
theorem exists_adj (v : W) : ∃ w, Adj v w := by
  by_cases hv : v ∈ E
  · obtain ⟨u, hu⟩ := hG.outer v hv
    exact ⟨u, (hu u).2 rfl⟩
  · obtain ⟨u, w, -, hu⟩ := hG.inner v hv
    exact ⟨u, (hu u).2 (Or.inl rfl)⟩

/-- The vertices lie in the annulus. -/
theorem mem_annulus (v : W) : p v ∈ annulus j k := by
  obtain ⟨w, hw⟩ := exists_adj hG v
  exact hP.mem v w hw _ (left_mem_segment _ _ _)

/-- The vertices on the boundary of the annulus are marked ones. -/
theorem mem_of_mem_frontier {v : W} (hv : p v ∈ frontier (annulus j k)) : v ∈ E := by
  obtain ⟨w, hw⟩ := exists_adj hG v
  obtain ⟨u, hu, he⟩ := hP.boundary v w hw _ (left_mem_segment _ _ _) hv
  rwa [← hP.inj he]

/-- A vertex on a segment is one of its ends. -/
theorem eq_or_eq_of_mem_segment {u v w : W} (hvw : Adj v w) (hu : p u ∈ segment ℝ (p v) (p w)) :
    u = v ∨ u = w := by
  obtain ⟨u', hu'⟩ := exists_adj hG u
  rcases hP.planar u u' v w hu' hvw _ (left_mem_segment _ _ _) hu with h | ⟨x, hx, he⟩
  · exact h.subset (mem_insert u {u'})
  · rw [hP.inj he]
    exact hx.2

omit hG in
/-- The vertices at the marked points are those of `E`. -/
theorem mem_iff {v : W} : v ∈ E ↔ p v ∈ annulusMarks j k := by
  rw [← hP.marks, hP.inj.mem_set_image]

variable {m : Bool × Fin j → W} (hm : ∀ s, p (m s) = innerMark j s)
  {D : Bool × Fin k → Pair Adj × Bool} (hD : ∀ s, p (Pair.vert (D s)) = outerMark j k s)

omit hP hG in
/-- A spoke ends in the middle of the hole and at its marked point. -/
theorem vert_spoke_eq_some {s : Bool × Fin j} {b : Bool} {v : W} :
    (graphNet m D).vert (Sum.inr s, b) = some v ↔ b = true ∧ m s = v := by
  cases b
  · exact iff_of_false (Option.some_ne_none v).symm fun h => Bool.false_ne_true h.1
  · exact ⟨fun h => ⟨rfl, Option.some_injective _ h⟩, fun h => congrArg some h.2⟩

include hm

omit hP hG in
/-- Different marked points of the inner rectangle have different vertices. -/
theorem mark_injective : Function.Injective m := fun s s' h =>
  innerMark_injective (by rw [← hm, ← hm, h])

omit hG in
/-- The vertices at the marked points of the inner rectangle are marked. -/
theorem mark_mem (s : Bool × Fin j) : m s ∈ E :=
  hP.mem_iff.2 (mem_annulusMarks_iff.2 (Or.inl ⟨s, (hm s).symm⟩))

omit hP hG in
/-- An edge of the picture is an edge of the polygon or a spoke. -/
theorem mem_seg {e : Pair Adj ⊕ Bool × Fin j} {z : ℝ × ℝ}
    (hz : z ∈ (graphNet m D).seg (graphPlace j p) e) :
    ∃ z', toSweep z' = z ∧ e.elim (fun x => z' ∈ segment ℝ (p x.1.1) (p x.1.2))
      fun s => z' ∈ segment ℝ (holeCentre j) (innerMark j s) := by
  obtain x | s := e
  · obtain ⟨z', hz', rfl⟩ := (toSweep_image_segment _ _).le hz
    exact ⟨z', rfl, hz'⟩
  · obtain ⟨z', hz', rfl⟩ := (toSweep_image_segment (holeCentre j) (p (m s))).le hz
    rw [hm] at hz'
    exact ⟨z', rfl, hz'⟩

/-- An edge of the polygon and a spoke only meet at a marked point. -/
theorem eq_of_mem_spoke {x : Pair Adj} {s : Bool × Fin j} {z : ℂ}
    (hz : z ∈ segment ℝ (p x.1.1) (p x.1.2)) (hz' : z ∈ segment ℝ (holeCentre j) (innerMark j s)) :
    z = p (m s) ∧ ∃ b, Pair.vert (x, b) = m s := by
  obtain rfl : z = p (m s) := (eq_innerMark_of_mem (hP.mem _ _ x.2.1 z hz) hz').trans (hm s).symm
  refine ⟨rfl, ?_⟩
  rcases hP.eq_or_eq_of_mem_segment hG x.2.1 hz with h | h
  · exact ⟨false, h.symm⟩
  · exact ⟨true, h.symm⟩

omit hm in
/-- Two edges of the polygon only meet in common vertices. -/
theorem exists_vert_eq {x x' : Pair Adj} (hne : x ≠ x') {z : ℂ}
    (hz : z ∈ segment ℝ (p x.1.1) (p x.1.2)) (hz' : z ∈ segment ℝ (p x'.1.1) (p x'.1.2)) :
    ∃ b b', Pair.vert (x, b) = Pair.vert (x', b') ∧ p (Pair.vert (x, b)) = z := by
  have hb : ∀ (x : Pair Adj) (v : W), v ∈ ({x.1.1, x.1.2} : Set W) →
      ∃ b, Pair.vert (x, b) = v := by
    rintro x v (rfl | rfl)
    · exact ⟨false, rfl⟩
    · exact ⟨true, rfl⟩
  rcases hP.planar _ _ _ _ x.2.1 x'.2.1 _ hz hz' with h | ⟨v, ⟨h₁, h₂⟩, rfl⟩
  · refine absurd ?_ hne
    obtain ⟨b, hb₁⟩ := hb x' x.1.1 (h ▸ mem_insert _ _)
    obtain ⟨b', hb₂⟩ := hb x' x.1.2 (h ▸ mem_insert_of_mem _ rfl)
    have hbb : b' = !b := by
      by_contra hbb
      exact hG.ne _ _ x.2.1 (by rw [← hb₁, ← hb₂, Bool.not_eq_not.1 hbb])
    subst hbb
    exact congrArg Prod.fst (Pair.ext_vert (d := (x, false)) (d' := (x', b)) hb₁.symm hb₂.symm)
  · obtain ⟨b, hb₁⟩ := hb x v h₁
    obtain ⟨b', hb₂⟩ := hb x' v h₂
    exact ⟨b, b', hb₁.trans hb₂.symm, congrArg p hb₁⟩

/-- The edges of the picture only meet in common vertices. -/
theorem planar_graphNet (e e' : Pair Adj ⊕ Bool × Fin j) (hne : e ≠ e') (z : ℝ × ℝ)
    (hz : z ∈ (graphNet m D).seg (graphPlace j p) e)
    (hz' : z ∈ (graphNet m D).seg (graphPlace j p) e') :
    ∃ b b', (graphNet m D).vert (e, b) = (graphNet m D).vert (e', b') ∧
      graphPlace j p ((graphNet m D).vert (e, b)) = z := by
  obtain ⟨y, hy, h₁⟩ := mem_seg hm hz
  obtain ⟨y', hy', h₂⟩ := mem_seg hm hz'
  obtain rfl := toSweep_injective (hy'.trans hy.symm)
  subst hy
  obtain x | s := e <;> obtain x' | s' := e'
  · obtain ⟨b, b', h, rfl⟩ := hP.exists_vert_eq hG (fun h => hne (congrArg Sum.inl h)) h₁ h₂
    exact ⟨b, b', congrArg some h, rfl⟩
  · obtain ⟨rfl, b, hb⟩ := hP.eq_of_mem_spoke hG hm h₁ h₂
    exact ⟨b, true, congrArg some hb, congrArg (graphPlace j p ∘ some) hb⟩
  · obtain ⟨rfl, b, hb⟩ := hP.eq_of_mem_spoke hG hm h₂ h₁
    exact ⟨true, b, congrArg some hb.symm, rfl⟩
  · rw [eq_holeCentre_of_mem (fun h => hne (congrArg Sum.inr h)) h₁ h₂]
    exact ⟨false, false, rfl, rfl⟩

/-- A vertex of the picture that lies on an edge is one of its ends. -/
theorem free_graphNet (v : Option W) (e : Pair Adj ⊕ Bool × Fin j)
    (hv : graphPlace j p v ∈ (graphNet m D).seg (graphPlace j p) e) :
    ∃ b, (graphNet m D).vert (e, b) = v := by
  obtain ⟨z, h, hz⟩ := mem_seg hm hv
  obtain rfl := toSweep_injective h
  obtain _ | v := v <;> obtain x | s := e
  · exact absurd (hP.mem _ _ x.2.1 _ hz) holeCentre_notMem
  · exact ⟨false, rfl⟩
  · rcases hP.eq_or_eq_of_mem_segment hG x.2.1 hz with rfl | rfl
    · exact ⟨false, rfl⟩
    · exact ⟨true, rfl⟩
  · have := eq_innerMark_of_mem (hP.mem_annulus hG v) hz
    exact ⟨true, congrArg some (hP.inj ((hm s).trans this.symm))⟩

/-- At a vertex other than the hole there are at most two ends of edges. -/
theorem joint_unique_graphNet (d d' d'' : (Pair Adj ⊕ Bool × Fin j) × Bool)
    (h' : (graphNet m D).vert d' = (graphNet m D).vert d)
    (h'' : (graphNet m D).vert d'' = (graphNet m D).vert d)
    (hh : (graphNet m D).vert d ≠ none) (hd' : d' ≠ d) (hd'' : d'' ≠ d) : d' = d'' := by
  obtain ⟨x, hx⟩ := Option.ne_none_iff_exists'.1 hh
  rw [hx] at h' h''
  have hpair : ∀ y b y' b', (graphNet m D).vert (Sum.inl y, b) = some x →
      (graphNet m D).vert (Sum.inl y', b') = some x → x ∈ E →
      ((Sum.inl y, b) : (Pair Adj ⊕ Bool × Fin j) × Bool) = (Sum.inl y', b') := by
    intro y b y' b' h₁ h₂ hxE
    have h₃ : Pair.vert (y', b') = x := Option.some_injective _ h₂
    exact congrArg (Prod.map Sum.inl id) (hG.eq_of_vert_eq (d := (y', b')) (d' := (y, b))
      (Option.some_injective _ (h₁.trans h₂.symm)) (h₃ ▸ hxE))
  have hspoke : ∀ s b, (graphNet m D).vert (Sum.inr s, b) = some x → x ∈ E := fun s b h =>
    (vert_spoke_eq_some.1 h).2 ▸ hP.mark_mem hm s
  have hsp : ∀ s b s' b', (graphNet m D).vert (Sum.inr s, b) = some x →
      (graphNet m D).vert (Sum.inr s', b') = some x →
      ((Sum.inr s, b) : (Pair Adj ⊕ Bool × Fin j) × Bool) = (Sum.inr s', b') := by
    intro s b s' b' h₁ h₂
    obtain ⟨rfl, h₃⟩ := vert_spoke_eq_some.1 h₁
    obtain ⟨rfl, h₄⟩ := vert_spoke_eq_some.1 h₂
    rw [mark_injective hm (h₃.trans h₄.symm)]
  obtain ⟨y | s, b⟩ := d <;> obtain ⟨y' | s', b'⟩ := d'
  · by_cases hxE : x ∈ E
    · exact absurd (hpair _ _ _ _ h' hx hxE) hd'
    · obtain ⟨y'' | s'', b''⟩ := d''
      · have e : Pair.vert (y, b) = x := Option.some_injective _ hx
        obtain ⟨d, -, h⟩ := hG.exists_ne_vert_eq (y, b) (e ▸ hxE)
        have f₁ := ((h (y', b')).1 (Option.some_injective _ (h'.trans hx.symm))).resolve_left
          fun h => hd' (congrArg (Prod.map Sum.inl id) h)
        have f₂ := ((h (y'', b'')).1 (Option.some_injective _ (h''.trans hx.symm))).resolve_left
          fun h => hd'' (congrArg (Prod.map Sum.inl id) h)
        exact congrArg (Prod.map Sum.inl id) (f₁.trans f₂.symm)
      · exact absurd (hspoke _ _ h'') hxE
  · obtain ⟨y'' | s'', b''⟩ := d''
    · exact absurd (hpair _ _ _ _ h'' hx (hspoke _ _ h')) hd''
    · exact hsp _ _ _ _ h' h''
  · obtain ⟨y'' | s'', b''⟩ := d''
    · exact hpair _ _ _ _ h' h'' (hspoke _ _ hx)
    · exact absurd (hsp _ _ _ _ h'' hx) hd''
  · exact absurd (hsp _ _ _ _ h' hx) hd'

include hD

omit hG hm in
/-- The vertices at the marked points of the outer rectangle are marked. -/
theorem end_mem (s : Bool × Fin k) : Pair.vert (D s) ∈ E :=
  hP.mem_iff.2 (mem_annulusMarks_iff.2 (Or.inr ⟨s, (hD s).symm⟩))

omit hG in
/-- Every marked vertex is at a marked point of one of the two rectangles. -/
theorem exists_of_mem {v : W} (hv : v ∈ E) : (∃ s, m s = v) ∨ ∃ s, Pair.vert (D s) = v := by
  rcases mem_annulusMarks_iff.1 (hP.mem_iff.1 hv) with ⟨s, hs⟩ | ⟨s, hs⟩
  · exact Or.inl ⟨s, hP.inj ((hm s).trans hs)⟩
  · exact Or.inr ⟨s, hP.inj ((hD s).trans hs)⟩

/-- At a vertex other than the hole and the ends of the picture there are two ends of edges. -/
theorem joint_graphNet (d : (Pair Adj ⊕ Bool × Fin j) × Bool) (hh : (graphNet m D).vert d ≠ none)
    (hd : ∀ s, (Sum.inl (D s).1, (D s).2) ≠ d) :
    ∃ d', d' ≠ d ∧ (graphNet m D).vert d' = (graphNet m D).vert d := by
  obtain ⟨x | s, b⟩ := d
  · by_cases hv : Pair.vert (x, b) ∈ E
    · rcases hP.exists_of_mem hm hD hv with ⟨s, hs⟩ | ⟨s, hs⟩
      · exact ⟨(Sum.inr s, true), fun h => Sum.inr_ne_inl (congrArg Prod.fst h),
          congrArg some hs⟩
      · exact absurd (congrArg (Prod.map Sum.inl id) (hG.eq_of_vert_eq hs hv)) (hd s)
    · obtain ⟨d', hd', h⟩ := hG.exists_ne_vert_eq (x, b) hv
      exact ⟨(Sum.inl d'.1, d'.2), fun h' => hd' (Prod.ext
        (Sum.inl_injective (congrArg Prod.fst h')) (congrArg Prod.snd h' :)),
        congrArg some ((h d').2 (Or.inr rfl))⟩
  · cases b
    · exact absurd rfl hh
    · obtain ⟨w, hw⟩ := exists_adj hG (m s)
      obtain ⟨d', hd', -⟩ := hG.exists_pair hw
      exact ⟨(Sum.inl d'.1, d'.2), fun h => Sum.inl_ne_inr (congrArg Prod.fst h),
        congrArg some hd'⟩

/-- At an end of the picture there is only one end of an edge. -/
theorem end_unique_graphNet (s : Bool × Fin k) (d : (Pair Adj ⊕ Bool × Fin j) × Bool)
    (h : (graphNet m D).vert d = some (Pair.vert (D s))) : d = (Sum.inl (D s).1, (D s).2) := by
  obtain ⟨x | s', b⟩ := d
  · exact congrArg (Prod.map Sum.inl id)
      (hG.eq_of_vert_eq (d := D s) (Option.some_injective _ h) (hP.end_mem hD s))
  · refine absurd ?_ (innerMark_ne_outerMark s' s)
    rw [← hm, ← hD, (vert_spoke_eq_some.1 h).2]

/-- The ends of the picture are the ends of edges on the upper and the lower edge of the outer
rectangle. -/
theorem fst_graphPlace_eq_iff (c : Bool) (d : (Pair Adj ⊕ Bool × Fin j) × Bool) :
    (graphPlace j p ((graphNet m D).vert d)).1 = -(bif c then (j : ℝ) + 3 / 2 else -(1 / 2)) ↔
      ∃ i, (Sum.inl (D (c, i)).1, (D (c, i)).2) = d := by
  have hj : (0 : ℝ) ≤ j := Nat.cast_nonneg j
  constructor
  · intro h
    rcases hv : (graphNet m D).vert d with _ | v <;> rw [hv] at h
    · have h₁ : (holeCentre j).im = bif c then (j : ℝ) + 3 / 2 else -(1 / 2) := neg_injective h
      cases c <;> simp only [holeCentre, cond_true, cond_false] at h₁ <;> linarith
    · have h₁ : (p v).im = bif c then (j : ℝ) + 3 / 2 else -(1 / 2) := neg_injective h
      have h₂ := hP.mem_annulus hG v
      rw [mem_annulus' rfl rfl rfl] at h₂
      have h₃ := hP.mem_of_mem_frontier hG (v := v) (by
        rw [mem_frontier_annulus]
        refine Or.inl ⟨h₂.1.1, h₂.1.2, Or.inr (Or.inr ?_)⟩
        rw [h₁]
        cases c
        · exact Or.inl rfl
        · exact Or.inr rfl)
      rcases hP.exists_of_mem hm hD h₃ with ⟨⟨b, i⟩, rfl⟩ | ⟨⟨b, i⟩, rfl⟩
      · rw [hm] at h₁
        cases b <;> cases c <;> simp only [innerMark, cond_true, cond_false] at h₁ <;> linarith
      · rw [hD] at h₁
        obtain rfl : b = c := by
          cases b <;> cases c <;> simp only [outerMark, cond_true, cond_false] at h₁ <;>
            first | rfl | linarith
        exact ⟨i, (hP.end_unique_graphNet hG hm hD _ d hv).symm⟩
  · rintro ⟨i, rfl⟩
    exact congrArg Neg.neg (congrArg Complex.im (hD (c, i)))

omit hm in
/-- No edge joins two marked points on the same edge of the outer rectangle. -/
theorem end_ne_flip (c : Bool) (i i' : Fin k) : D (c, i') ≠ Net.flip (D (c, i)) := by
  intro h
  have hvw := hG.adj (D (c, i))
  rw [← h] at hvw
  have hz := midpoint_mem_segment (𝕜 := ℝ) (p (Pair.vert (D (c, i)))) (p (Pair.vert (D (c, i'))))
  have h₁ := hP.mem _ _ hvw _ hz
  rw [mem_annulus' rfl rfl rfl] at h₁
  have h₂ : (midpoint ℝ (p (Pair.vert (D (c, i)))) (p (Pair.vert (D (c, i'))))).im =
      bif c then (j : ℝ) + 3 / 2 else -(1 / 2) := by
    rw [hD, hD, midpoint_eq_smul_add]
    simp only [outerMark, Complex.smul_im, Complex.add_im, invOf_eq_inv, smul_eq_mul]
    ring
  obtain ⟨u, -, hu⟩ := hP.boundary _ _ hvw _ hz (by
    rw [mem_frontier_annulus]
    refine Or.inl ⟨h₁.1.1, h₁.1.2, Or.inr (Or.inr ?_)⟩
    rw [h₂]
    cases c
    · exact Or.inl rfl
    · exact Or.inr rfl)
  rcases hP.eq_or_eq_of_mem_segment hG hvw (hu ▸ hz) with rfl | rfl
  · exact hG.ne _ _ hvw (hP.inj ((midpoint_eq_left_iff ℝ).1 hu.symm))
  · exact hG.ne _ _ hvw (hP.inj ((midpoint_eq_right_iff ℝ).1 hu.symm))

/-- A polygon in the annulus gives a polygonal picture with one hole. -/
theorem isDrawn : (graphNet m D).IsDrawn j (-((j : ℝ) + 3 / 2)) (1 / 2) (graphPlace j p) := by
  have hj : (0 : ℝ) ≤ j := Nat.cast_nonneg j
  have hcen : ∀ v, p v ≠ holeCentre j := fun v hv =>
    holeCentre_notMem (k := k) (hv ▸ hP.mem_annulus hG v)
  have hends : ∀ d, d ∈ (graphNet m D).ins ∨ d ∈ (graphNet m D).outs ↔
      ∃ s, (Sum.inl (D s).1, (D s).2) = d := by
    intro d
    rw [Prod.exists, Bool.exists_bool, or_comm]
    exact or_congr List.mem_ofFn List.mem_ofFn
  have hside : ∀ c i i', ((Sum.inl (D (c, i')).1, (D (c, i')).2) :
      (Pair Adj ⊕ Bool × Fin j) × Bool) ≠ Net.flip (Sum.inl (D (c, i)).1, (D (c, i)).2) :=
    fun c i i' h => hP.end_ne_flip hG hD c i i' (Prod.ext (Sum.inl_injective (congrArg Prod.fst h))
      (congrArg Prod.snd h :))
  have hsorted : ∀ c, (List.ofFn fun i => ((Sum.inl (D (c, i)).1, (D (c, i)).2) :
      (Pair Adj ⊕ Bool × Fin j) × Bool)).Pairwise fun d d' => (graphPlace j p
        ((graphNet m D).vert d')).2 < (graphPlace j p ((graphNet m D).vert d)).2 := by
    refine fun c => List.pairwise_ofFn.2 fun i i' hi => ?_
    show -(p (Pair.vert (D (c, i')))).re < -(p (Pair.vert (D (c, i)))).re
    rw [hD, hD, neg_lt_neg_iff]
    have : (i : ℝ) < i' := by exact_mod_cast hi
    simp only [outerMark]
    nlinarith
  refine
    { inj := ?_
      ne := ?_
      planar := hP.planar_graphNet hG hm
      free := hP.free_graphNet hG hm
      joint := fun d hd h₁ h₂ => hP.joint_graphNet hG hm hD d hd fun s hs =>
        ((hends d).2 ⟨s, hs⟩).elim h₁ h₂
      joint_unique := hP.joint_unique_graphNet hG hm
      end_unique := ?_
      hole_mem := ?_
      mem := ?_
      eq_left := fun d => (hP.fst_graphPlace_eq_iff hG hm hD true d).trans List.mem_ofFn.symm
      eq_right := fun d => ?_
      ins_side := ?_
      outs_side := ?_
      ins_sorted := hsorted true
      outs_sorted := hsorted false
      length_up := List.length_ofFn
      length_down := List.length_ofFn
      at_hole := ?_
      up_lt := ?_
      lt_down := ?_
      up_sorted := ?_
      down_sorted := ?_ }
  · refine toSweep_injective.comp ?_
    rintro (_ | v) (_ | w) h
    · rfl
    · exact absurd h.symm (hcen w)
    · exact absurd h (hcen v)
    · exact congrArg some (hP.inj h)
  · rintro ⟨x | s, b⟩ h
    · exact hG.ne _ _ (hG.adj (x, b)) (Option.some_injective _ h)
    · cases b
      · exact Option.some_ne_none _ h.symm
      · exact Option.some_ne_none _ h
  · intro d d' hd h'
    obtain ⟨s, rfl⟩ := (hends d).1 hd
    exact hP.end_unique_graphNet hG hm hD s d' h'
  · show -((j : ℝ) + 3 / 2) < -(1 / 2 : ℝ) ∧ -(1 / 2 : ℝ) < 1 / 2
    constructor <;> linarith
  · intro d
    rcases (graphNet m D).vert d with _ | v
    · show -((j : ℝ) + 3 / 2) ≤ -(1 / 2 : ℝ) ∧ -(1 / 2 : ℝ) ≤ 1 / 2
      constructor <;> linarith
    · have h₁ := hP.mem_annulus hG v
      rw [mem_annulus' rfl rfl rfl] at h₁
      exact ⟨neg_le_neg h₁.1.2.2, neg_le.2 h₁.1.2.1⟩
  · have h := hP.fst_graphPlace_eq_iff hG hm hD false d
    rw [cond_false, neg_neg] at h
    exact h.trans List.mem_ofFn.symm
  · intro d hd hd'
    obtain ⟨i, rfl⟩ := List.mem_ofFn.1 hd
    obtain ⟨i', hi'⟩ := List.mem_ofFn.1 hd'
    exact hside true i i' hi'
  · intro d hd hd'
    obtain ⟨i, rfl⟩ := List.mem_ofFn.1 hd
    obtain ⟨i', hi'⟩ := List.mem_ofFn.1 hd'
    exact hside false i i' hi'
  · rintro ⟨x | s, b⟩
    · refine iff_of_false (Option.some_ne_none _) ?_
      rintro (h | h) <;> obtain ⟨i, hi⟩ := List.mem_ofFn.1 h <;>
        exact Sum.inr_ne_inl (congrArg Prod.fst hi)
    · cases b
      · refine iff_of_true rfl ?_
        obtain ⟨_ | _, i⟩ := s
        · exact Or.inr (List.mem_ofFn.2 ⟨i, rfl⟩)
        · exact Or.inl (List.mem_ofFn.2 ⟨i, rfl⟩)
      · refine iff_of_false (Option.some_ne_none _) ?_
        rintro (h | h) <;> obtain ⟨i, hi⟩ := List.mem_ofFn.1 h <;>
          exact Bool.false_ne_true (congrArg Prod.snd hi)
  · intro d hd
    obtain ⟨i, rfl⟩ := List.mem_ofFn.1 hd
    show -(p (m (true, i))).im < -(holeCentre j).im
    rw [hm]
    norm_num [innerMark, holeCentre]
  · intro d hd
    obtain ⟨i, rfl⟩ := List.mem_ofFn.1 hd
    show -(holeCentre j).im < -(p (m (false, i))).im
    rw [hm]
    norm_num [innerMark, holeCentre]
  · refine List.pairwise_ofFn.2 fun i i' hi => ?_
    show 0 < cross (toSweep (p (m (true, i))) - toSweep (holeCentre j))
      (toSweep (p (m (true, i'))) - toSweep (holeCentre j))
    rw [hm, hm]
    have : (i : ℝ) < i' := by exact_mod_cast hi
    simp only [cross, toSweep_apply, innerMark, holeCentre, Prod.fst_sub, Prod.snd_sub, cond_true]
    linarith
  · refine List.pairwise_ofFn.2 fun i i' hi => ?_
    show cross (toSweep (p (m (false, i))) - toSweep (holeCentre j))
      (toSweep (p (m (false, i'))) - toSweep (holeCentre j)) < 0
    rw [hm, hm]
    have : (i : ℝ) < i' := by exact_mod_cast hi
    simp only [cross, toSweep_apply, innerMark, holeCentre, Prod.fst_sub, Prod.snd_sub, cond_false]
    linarith

end IsPolygonIn

end ComparisonTheorems.AnnularIsotopy
