/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.DefectTQFT.HQFT.Comparison.Proofs.Rim.Faces
import Canon.DefectTQFT.HQFT.Comparison.Proofs.Exterior.Union

/-!
# Paths to the base point at the corners of the rim

The corners of the triangles on the boxes of a graph are off the graph.  From each of them a curve
in the boxes leads off the graph to the base point of a track: from the bottom of a coupon the
constant one, from the top the curve that goes round the first arc on the left, and from an end of
the slit of an arc a curve in the square of the arc.  The tracks lead on to the base point.

## Main definitions

* `FurtherProofs.HQFTComparison.rimCurve`: the curves.
* `FurtherProofs.HQFTComparison.rimPath`: the paths to the base point.
* `FurtherProofs.HQFTComparison.imageVertex`: the corner at the image of a graph.

## Main results

* `FurtherProofs.HQFTComparison.rimVertex_injective`: different corners are different points.
* `FurtherProofs.HQFTComparison.rimPath_image`: the paths follow images of graphs.
-/

open Set CategoryTheory TensorCat HQFT DefectTQFT FieldTheoryResults.SurgeryHQFT FieldTheoryResults.CutExterior
  HQFTExterior
open scoped Manifold unitInterval

universe w w' v' v u

noncomputable section

namespace FurtherProofs.HQFTComparison

section Graph

variable {W : HQFT.Cobordism.{0} 2} (Γ : RibbonGraph W)

theorem poleBox_mem (b : Bool) : poleBox b ∈ box := by
  cases b <;> exact ⟨by norm_num [poleBox], by norm_num [poleBox], by norm_num [poleBox]⟩

theorem endBox_mem (b : Bool) : endBox b ∈ box := by
  cases b <;> exact ⟨by norm_num [endBox], by norm_num [endBox], by norm_num [endBox]⟩

theorem arc_ne_coupon {a : Γ.Arc} {c : Fin Γ.coupons} {p q : ℝ × ℝ × ℝ} (hp : p ∈ box)
    (hq : q ∈ box) (h₀ : p.2.1 ≠ 0) (h₁ : p.2.1 ≠ 1) : Γ.arc a p ≠ Γ.coupon c q := fun e => by
  rcases Γ.arc_coupon a c p hp q hq e with ⟨h, -⟩ | ⟨h, -⟩
  exacts [h₁ h, h₀ h]

/-- A point of an arc beside its middle, away from its ends, is off the graph. -/
theorem arc_notMem_beside (a : Γ.Arc) {p : ℝ × ℝ × ℝ} (hp : p ∈ box) (hs : p.1 ≠ 1 / 2)
    (h₀ : p.2.1 ≠ 0) (h₁ : p.2.1 ≠ 1) : Γ.arc a p ∈ Γ.supportᶜ := by
  rintro (h | h) <;> simp only [mem_iUnion, mem_image] at h
  · obtain ⟨c, ⟨s, t, z⟩, ⟨hs', ht, rfl : z = 0⟩, e⟩ := h
    exact arc_ne_coupon Γ hp ⟨hs', ht, by norm_num⟩ h₀ h₁ e.symm
  · obtain ⟨a', ⟨s, t, z⟩, ⟨rfl : s = 1 / 2, ht, rfl : z = 0⟩, e⟩ := h
    have hq : ((1 / 2 : ℝ), t, (0 : ℝ)) ∈ box := ⟨by norm_num, ht, by norm_num⟩
    by_cases ha : a' = a
    · subst ha
      obtain ⟨U, -, hU, -, hi, -⟩ := Γ.isBoxEmbedding_arc a'
      exact hs (congrArg Prod.fst (hi (hU hq) (hU hp) e)).symm
    · exact (Γ.arc_disjoint a' a ha).ne_of_mem (mem_image_of_mem _ hq) (mem_image_of_mem _ hp) e

/-- The corners are off the graph. -/
theorem rimVertex_mem (v : RimVertex Γ) : rimVertex Γ v ∈ Γ.supportᶜ := by
  rcases v with ⟨c, b⟩ | ⟨a, b⟩
  · exact Γ.coupon_notMem c (poleBox_mem b) (by cases b <;> norm_num [poleBox])
  · exact Γ.arc_notMem a (endBox_mem b) (by cases b <;> norm_num [endBox])

/-- **Different corners are different points.** -/
theorem rimVertex_injective : Function.Injective (rimVertex Γ) := by
  have cross : ∀ (a : Γ.Arc) b c d, Γ.arc a (endBox b) ≠ Γ.coupon c (poleBox d) := fun a b c d =>
    arc_ne_coupon Γ (endBox_mem b) (poleBox_mem d) (by norm_num [endBox]) (by norm_num [endBox])
  rintro (⟨c, b⟩ | ⟨a, b⟩) (⟨c', b'⟩ | ⟨a', b'⟩) e
  · change Γ.coupon c (poleBox b) = Γ.coupon c' (poleBox b') at e
    by_cases hc : c = c'
    · subst hc
      obtain ⟨U, -, hU, -, hi, -⟩ := Γ.isBoxEmbedding_coupon c
      have := congrArg (fun q : ℝ × ℝ × ℝ => q.2.2)
          (hi (hU (poleBox_mem b)) (hU (poleBox_mem b')) e)
      cases b <;> cases b' <;> norm_num [poleBox] at this <;> rfl
    · exact absurd e ((Γ.coupon_disjoint c c' hc).ne_of_mem (mem_image_of_mem _ (poleBox_mem b))
        (mem_image_of_mem _ (poleBox_mem b')))
  · exact absurd e.symm (cross a' b' c b)
  · exact absurd e (cross a b c' b')
  · change Γ.arc a (endBox b) = Γ.arc a' (endBox b') at e
    by_cases ha : a = a'
    · subst ha
      obtain ⟨U, -, hU, -, hi, -⟩ := Γ.isBoxEmbedding_arc a
      have := congrArg Prod.fst (hi (hU (endBox_mem b)) (hU (endBox_mem b')) e)
      cases b <;> cases b' <;> norm_num [endBox] at this <;> rfl
    · exact absurd e ((Γ.arc_disjoint a a' ha).ne_of_mem (mem_image_of_mem _ (endBox_mem b))
        (mem_image_of_mem _ (endBox_mem b')))

/-- The point of the segment from `p` to `q` at `s`. -/
def boxMix (p q : ℝ × ℝ × ℝ) (s : ℝ) : ℝ × ℝ × ℝ :=
  (1 - s) • p + s • q

theorem boxMix_mem {p q : ℝ × ℝ × ℝ} (hp : p ∈ box) (hq : q ∈ box) (s : I) :
    boxMix p q s ∈ box :=
  (((convex_Icc (0 : ℝ) 1).prod ((convex_Icc (0 : ℝ) 1).prod (convex_Icc (-1 : ℝ) 1))) :
    Convex ℝ box) hp hq (by linarith [s.2.2]) s.2.1 (by ring)

/-- The curve along a segment in a box. -/
def boxCurve {e : ℝ × ℝ × ℝ → W.W} (he : IsBoxEmbedding W e) {p q : ℝ × ℝ × ℝ} (hp : p ∈ box)
    (hq : q ∈ box) (h : ∀ s : I, e (boxMix p q s) ∈ Γ.supportᶜ) :
    Path (⟨e p, by simpa [boxMix] using h 0⟩ : ↥Γ.supportᶜ) ⟨e q, by simpa [boxMix] using h 1⟩ where
  toFun s := ⟨e (boxMix p q s), h s⟩
  continuous_toFun := ((FieldTheoryResults.CutExterior.continuousOn_of_isBoxEmbedding he).comp_continuous
    (by unfold boxMix; fun_prop) (boxMix_mem hp hq)).subtype_mk _
  source' := Subtype.ext (congrArg e (by simp [boxMix]))
  target' := Subtype.ext (congrArg e (by simp [boxMix]))

@[simp]
theorem boxCurve_apply {e : ℝ × ℝ × ℝ → W.W} (he : IsBoxEmbedding W e) {p q : ℝ × ℝ × ℝ}
    (hp : p ∈ box) (hq : q ∈ box) (h : ∀ s : I, e (boxMix p q s) ∈ Γ.supportᶜ) (s : I) :
    (boxCurve Γ he hp hq h s : W.W) = e (boxMix p q s) :=
  rfl

/-- A segment of a coupon above or below the graph. -/
theorem couponMix_notMem (c : Fin Γ.coupons) {p q : ℝ × ℝ × ℝ} (hp : p ∈ box) (hq : q ∈ box)
    (h : p.2.2 = q.2.2) (hz : p.2.2 ≠ 0) (s : I) :
    Γ.coupon c (boxMix p q s) ∈ Γ.supportᶜ := by
  refine Γ.coupon_notMem c (boxMix_mem hp hq s) ?_
  simp only [boxMix, Prod.smul_snd, Prod.snd_add, smul_eq_mul, ← h]
  rwa [← add_mul, sub_add_cancel, one_mul]

/-- A segment of an arc on one side of its middle in height. -/
theorem arcMix_notMem (a : Γ.Arc) {p q : ℝ × ℝ × ℝ} (hp : p ∈ box) (hq : q ∈ box)
    (h : (0 < p.2.2 ∧ 0 < q.2.2) ∨ (p.2.2 < 0 ∧ q.2.2 < 0)) (s : I) :
    Γ.arc a (boxMix p q s) ∈ Γ.supportᶜ := by
  refine Γ.arc_notMem a (boxMix_mem hp hq s) ?_
  simp only [boxMix, Prod.smul_snd, Prod.snd_add, smul_eq_mul]
  have h₀ := s.2.1
  have h₁ := s.2.2
  rcases h with ⟨a, b⟩ | ⟨a, b⟩
  · refine ne_of_gt ?_
    rcases eq_or_lt_of_le h₀ with e | e <;> nlinarith
  · refine ne_of_lt ?_
    rcases eq_or_lt_of_le h₀ with e | e <;> nlinarith

/-- A segment beside the middle of an arc. -/
theorem arcSide_notMem (a : Γ.Arc) {u u' z z' : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) (hu' : u ≠ 1 / 2)
    (ht : u' ∈ Ioo (0 : ℝ) 1) (hz : z ∈ Icc (-1 : ℝ) 1) (hz' : z' ∈ Icc (-1 : ℝ) 1) (s : I) :
    Γ.arc a (boxMix (u, u', z) (u, u', z') s) ∈ Γ.supportᶜ := by
  refine arc_notMem_beside Γ a
    (boxMix_mem ⟨hu, Ioo_subset_Icc_self ht, hz⟩ ⟨hu, Ioo_subset_Icc_self ht, hz'⟩ s) ?_ ?_ ?_ <;>
    simp only [boxMix, Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add, smul_eq_mul,
      ← add_mul, sub_add_cancel, one_mul]
  exacts [hu', ht.1.ne', ht.2.ne]

/-- The first port of a coupon. -/
def firstArc (c : Fin Γ.coupons) : Γ.Arc :=
  ⟨c, ⟨0, Γ.size_pos c⟩⟩

theorem firstPort_mem (c : Fin Γ.coupons) {z : ℝ} (hz : z ∈ Icc (-1 : ℝ) 1) :
    (portPlace (Γ.size c) 0 0, (0 : ℝ), z) ∈ box :=
  ⟨Ioo_subset_Icc_self (portPlace_mem_Ioo (⟨0, Γ.size_pos c⟩ : Fin (Γ.size c))
    ⟨le_rfl, zero_le_one⟩), by norm_num, hz⟩

theorem arc_firstPort (c : Fin Γ.coupons) {z : ℝ} (hz : z ∈ Icc (-1 : ℝ) 1) :
    Γ.arc (firstArc Γ c) (0, 1, z) = Γ.coupon c (portPlace (Γ.size c) 0 0, 0, z) := by
  obtain ⟨δ, hδ, h⟩ := Γ.arc_start (firstArc Γ c)
  simpa [firstArc] using h 0 ⟨le_rfl, zero_le_one⟩ z hz 0 (by simpa using hδ)

/-- **The curve from the top of a coupon round the first arc on the left to its base point.** -/
def topCurve (c : Fin Γ.coupons) :
    Path (⟨rimVertex Γ (.inl (c, true)), rimVertex_mem Γ _⟩ : ↥Γ.supportᶜ) (Γ.couponBase c) :=
  have hA := Γ.isBoxEmbedding_arc (firstArc Γ c)
  have hC := Γ.isBoxEmbedding_coupon c
  have m₁ : ((0 : ℝ), (1 : ℝ), (-1 : ℝ)) ∈ box := ⟨by norm_num, by norm_num, by norm_num⟩
  have m₂ : ((0 : ℝ), (1 / 2 : ℝ), (-1 : ℝ)) ∈ box := ⟨by norm_num, by norm_num, by norm_num⟩
  have m₃ : ((0 : ℝ), (1 / 2 : ℝ), (1 : ℝ)) ∈ box := ⟨by norm_num, by norm_num, by norm_num⟩
  have m₄ : ((0 : ℝ), (1 : ℝ), (1 : ℝ)) ∈ box := ⟨by norm_num, by norm_num, by norm_num⟩
  have hb : ((1 / 2 : ℝ), (1 / 2 : ℝ), (1 : ℝ)) ∈ box := poleBox_mem false
  ((boxCurve Γ hC (poleBox_mem true) (firstPort_mem Γ c ⟨le_rfl, by norm_num⟩)
      (couponMix_notMem Γ c (poleBox_mem true) (firstPort_mem Γ c ⟨le_rfl, by norm_num⟩)
        (by norm_num [poleBox]) (by norm_num [poleBox]))).cast
      (Subtype.ext rfl) (Subtype.ext (arc_firstPort Γ c ⟨le_rfl, by norm_num⟩))).trans
    (((boxCurve Γ hA m₁ m₂ (arcMix_notMem Γ _ m₁ m₂ (Or.inr ⟨by norm_num, by norm_num⟩))).trans
      ((boxCurve Γ hA m₂ m₃ (arcSide_notMem Γ _ ⟨le_rfl, zero_le_one⟩ (by norm_num)
          ⟨by norm_num, by norm_num⟩ ⟨le_rfl, by norm_num⟩ ⟨by norm_num, le_rfl⟩)).trans
        (boxCurve Γ hA m₃ m₄ (arcMix_notMem Γ _ m₃ m₄ (Or.inl ⟨by norm_num, by norm_num⟩))))).trans
      ((boxCurve Γ hC (firstPort_mem Γ c ⟨by norm_num, le_rfl⟩) hb
          (couponMix_notMem Γ c (firstPort_mem Γ c ⟨by norm_num, le_rfl⟩) hb rfl one_ne_zero)).cast
        (Subtype.ext (arc_firstPort Γ c ⟨by norm_num, le_rfl⟩)) (Subtype.ext rfl)))

/-- The curve from the right end of a slit to the base point of its arc. -/
def rightCurve (a : Γ.Arc) :
    Path (⟨rimVertex Γ (.inr (a, true)), rimVertex_mem Γ _⟩ : ↥Γ.supportᶜ) (Γ.arcBase a) :=
  have hA := Γ.isBoxEmbedding_arc a
  have m₁ : ((1 : ℝ), (1 / 2 : ℝ), (1 : ℝ)) ∈ box := ⟨by norm_num, by norm_num, by norm_num⟩
  have m₂ : ((1 / 2 : ℝ), (1 : ℝ), (1 : ℝ)) ∈ box := ⟨by norm_num, by norm_num, by norm_num⟩
  ((boxCurve Γ hA (endBox_mem true) m₁ (arcSide_notMem Γ _ ⟨zero_le_one, le_rfl⟩ (by norm_num)
      ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ ⟨by norm_num, le_rfl⟩)).cast
      (Subtype.ext rfl) (Subtype.ext rfl)).trans
    ((boxCurve Γ hA m₁ m₂ (arcMix_notMem Γ _ m₁ m₂ (Or.inl ⟨by norm_num, by norm_num⟩))).cast
      (Subtype.ext rfl) (Subtype.ext rfl))

/-- The curve from the left end of a slit to the base point of its arc. -/
def leftCurve (a : Γ.Arc) :
    Path (⟨rimVertex Γ (.inr (a, false)), rimVertex_mem Γ _⟩ : ↥Γ.supportᶜ) (Γ.arcBase a) :=
  have m₂ : ((1 / 2 : ℝ), (1 : ℝ), (1 : ℝ)) ∈ box := ⟨by norm_num, by norm_num, by norm_num⟩
  (boxCurve Γ (Γ.isBoxEmbedding_arc a) (endBox_mem false) m₂
    (arcMix_notMem Γ _ (endBox_mem false) m₂ (Or.inl ⟨by norm_num [endBox], by norm_num⟩))).cast
    (Subtype.ext rfl) (Subtype.ext rfl)

/-- The base point to which the curve from a corner leads. -/
def rimBase : RimVertex Γ → ↥Γ.supportᶜ :=
  Sum.elim (fun p => Γ.couponBase p.1) fun p => Γ.arcBase p.1

/-- **The curves from the corners to the base points of tracks.** -/
def rimCurve : ∀ v, Path (⟨rimVertex Γ v, rimVertex_mem Γ v⟩ : ↥Γ.supportᶜ) (rimBase Γ v)
  | .inl (c, false) => (Path.refl (Γ.couponBase c)).cast (Subtype.ext rfl) rfl
  | .inl (c, true) => topCurve Γ c
  | .inr (a, false) => leftCurve Γ a
  | .inr (a, true) => rightCurve Γ a

end Graph

section Image

/-- One path is the image of another. -/
def IsCarried {V V' : Type} [TopologicalSpace V] [TopologicalSpace V'] {s : Set V} {s' : Set V'}
    (j : V → V') {a b : s} {a' b' : s'} (γ : Path a b) (γ' : Path a' b') : Prop :=
  ∀ t, (γ' t : V') = j (γ t)

variable {V V' : Type} [TopologicalSpace V] [TopologicalSpace V'] {s : Set V} {s' : Set V'}
  {j : V → V'}

theorem IsCarried.trans {a b c : s} {a' b' c' : s'} {γ : Path a b} {γ' : Path a' b'}
    {δ : Path b c} {δ' : Path b' c'} (h : IsCarried j γ γ') (h' : IsCarried j δ δ') :
    IsCarried j (γ.trans δ) (γ'.trans δ') := fun t => by
  rw [Path.trans_apply, Path.trans_apply]
  split_ifs
  exacts [h _, h' _]

theorem IsCarried.cast {a b : s} {a' b' : s'} {γ : Path a b} {γ' : Path a' b'}
    (h : IsCarried j γ γ') {c d : s} {c' d' : s'} (e : c = a) (f : d = b) (e' : c' = a')
    (f' : d' = b') : IsCarried j (γ.cast e f) (γ'.cast e' f') :=
  h

variable {X : Type v'} [TopologicalSpace X] {x : X} {k : Type w} [Field k] {G : Type w'} [Group G]
  {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
  {S : BraidedGCrossed k G C} {φ : FundamentalGroup.Concat X x ≃* G}
  {P Q : Filling S φ} {i : P.bare.W → Q.bare.W}

/-- The corner at the image of a graph. -/
def imageVertex (F : P.GraphImage Q i) : RimVertex P.graph → RimVertex Q.graph :=
  Sum.map (Prod.map F.index id) (Prod.map (arcImage F) id)

theorem rimVertex_image (F : P.GraphImage Q i) (v : RimVertex P.graph) :
    rimVertex Q.graph (imageVertex F v) = i (rimVertex P.graph v) := by
  rcases v with ⟨c, b⟩ | ⟨a, b⟩
  · exact F.coupon_eq c _ (poleBox_mem b)
  · exact F.arc_eq a _ (endBox_mem b)

/-- The curves follow images. -/
theorem isCarried_rimCurve (F : P.GraphImage Q i) (v : RimVertex P.graph) :
    IsCarried i (rimCurve P.graph v) (rimCurve Q.graph (imageVertex F v)) := by
  rcases v with ⟨c, _ | _⟩ | ⟨a, _ | _⟩
  · intro t
    exact F.coupon_eq c _ (poleBox_mem false)
  · have hfirst : arcImage F (firstArc P.graph c) = firstArc Q.graph (F.index c) :=
      Sigma.ext rfl (heq_of_eq (Fin.ext rfl))
    have hport : portPlace (Q.graph.size (F.index c)) 0 0 = portPlace (P.graph.size c) 0 0 := by
      rw [F.size_eq c]
    have arc : ∀ p ∈ box, Q.graph.arc (firstArc Q.graph (F.index c)) p =
        i (P.graph.arc (firstArc P.graph c) p) := fun p hp => hfirst ▸ F.arc_eq _ p hp
    refine IsCarried.trans (IsCarried.cast (fun t => ?_) _ _ _ _)
      (IsCarried.trans (IsCarried.trans (fun t => arc _ (boxMix_mem ?_ ?_ t))
        (IsCarried.trans (fun t => arc _ (boxMix_mem ?_ ?_ t))
          fun t => arc _ (boxMix_mem ?_ ?_ t))) (IsCarried.cast (fun t => ?_) _ _ _ _))
    · simp only [boxCurve_apply, hport]
      exact F.coupon_eq c _
        (boxMix_mem (poleBox_mem true) (firstPort_mem _ c ⟨le_rfl, by norm_num⟩) t)
    pick_goal 7
    · show Q.graph.coupon (F.index c) (boxMix (portPlace (Q.graph.size (F.index c)) 0 0, 0, 1)
        (1 / 2, 1 / 2, 1) t) = i (P.graph.coupon c (boxMix (portPlace (P.graph.size c) 0 0, 0, 1)
        (1 / 2, 1 / 2, 1) t))
      rw [hport]
      exact F.coupon_eq c _
        (boxMix_mem (firstPort_mem _ c ⟨by norm_num, le_rfl⟩) (poleBox_mem false) t)
    all_goals exact ⟨by norm_num, by norm_num, by norm_num⟩
  · exact fun t => F.arc_eq a _
      (boxMix_mem (endBox_mem false) ⟨by norm_num, by norm_num, by norm_num⟩ t)
  · refine IsCarried.trans (fun t => F.arc_eq a _ (boxMix_mem (endBox_mem true) ?_ t))
      fun t => F.arc_eq a _ (boxMix_mem ?_ ?_ t) <;>
    exact ⟨by norm_num, by norm_num, by norm_num⟩

end Image

section Paths

variable {X : Type v'} [TopologicalSpace X] {x : X} {k : Type w} [Field k] {G : Type w'} [Group G]
  {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
  {S : BraidedGCrossed k G C} {φ : FundamentalGroup.Concat X x ≃* G}

/-- The track backwards from the base point to which the curve from a corner leads. -/
def rimTrack (P : Filling S φ) : ∀ v, Path (P.map (rimBase P.graph v)) x
  | .inl p => (P.colouring.couponTrack p.1).symm
  | .inr p => (P.colouring.arcTrack p.1).symm

/-- The path to the base point at a corner. -/
def cornerPath (P : Filling S φ) (v : RimVertex P.graph) :
    Path (P.map ⟨rimVertex P.graph v, rimVertex_mem P.graph v⟩) x :=
  ((rimCurve P.graph v).map P.map.continuous).trans (rimTrack P v)

variable [PathConnectedSpace X]

open scoped Classical in
/-- **The paths to the base point**: those at the corners, others chosen. -/
def rimPath (P : Filling S φ) (q : ↥P.graph.supportᶜ) : Path (P.map q) x :=
  if h : ∃ v, rimVertex P.graph v = q then
    (cornerPath P h.choose).cast (congrArg P.map (Subtype.ext h.choose_spec.symm)) rfl
  else PathConnectedSpace.somePath _ _

theorem rimPath_vertex (P : Filling S φ) (v : RimVertex P.graph)
    (h : rimVertex P.graph v ∈ P.graph.supportᶜ) :
    rimPath P ⟨rimVertex P.graph v, h⟩ = cornerPath P v := by
  have hex : ∃ v', rimVertex P.graph v' = rimVertex P.graph v := ⟨v, rfl⟩
  rw [rimPath, dif_pos hex]
  have key : ∀ v' (e : v' = v) (p : P.map ⟨rimVertex P.graph v, h⟩ =
      P.map ⟨rimVertex P.graph v', rimVertex_mem P.graph v'⟩),
      (cornerPath P v').cast p rfl = cornerPath P v := by
    rintro _ rfl p
    rfl
  exact key _ (rimVertex_injective P.graph hex.choose_spec) _

/-- **The paths follow images of graphs.** -/
theorem rimPath_image {P Q : Filling S φ} {i : P.bare.W → Q.bare.W} (F : P.GraphImage Q i)
    (v : RimVertex P.graph) (h : i (rimVertex P.graph v) ∈ Q.graph.supportᶜ) :
    ∃ e : P.map ⟨rimVertex P.graph v, rimVertex_mem P.graph v⟩ =
        Q.map ⟨i (rimVertex P.graph v), h⟩,
      ((rimPath Q ⟨i (rimVertex P.graph v), h⟩).cast e rfl).Homotopic
        (rimPath P ⟨rimVertex P.graph v, rimVertex_mem P.graph v⟩) := by
  refine ⟨(F.map_eq _ _ _).symm, ?_⟩
  rw [rimPath_vertex]
  set v' := imageVertex F v
  have key : ∀ (q : ↥Q.graph.supportᶜ) (hq : q = ⟨rimVertex Q.graph v', rimVertex_mem Q.graph v'⟩)
      (e : P.map ⟨rimVertex P.graph v, rimVertex_mem P.graph v⟩ = Q.map q),
      (rimPath Q q).cast e rfl = cornerPath P v := by
    rintro _ rfl e
    rw [rimPath_vertex]
    refine Path.ext (funext fun t => ?_)
    simp only [Path.cast_coe, cornerPath, Path.trans_apply]
    split_ifs
    · simp only [Path.map_coe, Function.comp_apply]
      refine (congrArg Q.map (Subtype.ext (isCarried_rimCurve F v _))).trans
        (F.map_eq _ (rimCurve P.graph v _).2 ?_)
      exact Set.mem_of_eq_of_mem (isCarried_rimCurve F v _).symm (rimCurve Q.graph v' _).2
    · rcases v with ⟨c, b⟩ | ⟨a, b⟩
      · simp only [v', imageVertex, Sum.map_inl, rimTrack, Prod.map_fst]
        exact F.couponTrack_eq c _
      · simp only [v', imageVertex, Sum.map_inr, rimTrack, Prod.map_fst]
        exact F.arcTrack_eq a _
  rw [key _ (Subtype.ext (rimVertex_image F v).symm) _]

end Paths

end FurtherProofs.HQFTComparison

end
