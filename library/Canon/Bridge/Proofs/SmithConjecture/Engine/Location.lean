/-
Places of the points of a pattern on the edges of their triangles.
-/
import Canon.Bridge.Proofs.SmithConjecture.Engine.Plane
import Canon.Other.Proofs.Lemmas.Combinatorics.NormalPattern.Strips

/-!
# Locations of the points of a pattern

A point of a pattern on the edge `e` at the place `t` has the barycentric coordinates `1 - t` at
the lesser and `t` at the greater end. Seen from one side of a triangle, the far ends of the arcs
of a pattern without returns have heights in the order of their starting points, whenever the places
respect the numbering of the points along every edge.

## Main definitions

* `SmithConjecture.Engine.HasNoReturn`: no arc joins two points of one edge.
* `SmithConjecture.Engine.location`, `SmithConjecture.Engine.dir`: coordinates and their change.
* `SmithConjecture.Engine.farHeight`: the height of a point seen from a side of a triangle.
* `SmithConjecture.Engine.Ascends`: the height grows with the place.
* `SmithConjecture.Engine.IsWeakPlacing`, `SmithConjecture.Engine.IsPlacing`: places of points.

## Main results

* `SmithConjecture.Engine.farHeight_lt_farHeight`: the height along one side.
* `SmithConjecture.Engine.farHeight_le_of_lt`: the order of the far ends in a block.
-/

open Finset

noncomputable section

namespace SmithConjecture.Engine

open Canon Canon.TetraComplex

variable {V : Type*} [LinearOrder V] {K : TetraComplex V} {P : K.Pattern}

/-- No arc joins two points of one edge. -/
def HasNoReturn (P : K.Pattern) : Prop :=
  ∀ F x, P.IsIncidence F x → (P.partner F x).1 ≠ x.1

/-- An arc of a pattern without returns joins different edges. -/
theorem HasNoReturn.partner_fst_ne (hR : HasNoReturn P) {F : Finset V} {x : Finset V × ℤ}
    (hi : P.IsIncidence F x) : (P.partner F x).1 ≠ x.1 :=
  hR F x hi

/-- Along two parallel arcs of a pattern without returns the other ends go up exactly when one of
the two sides descends. -/
theorem HasNoReturn.partner_lt_iff (hR : HasNoReturn P) {F : Finset V} {x y : Finset V × ℤ}
    (hx : P.IsIncidence F x) (hy : P.IsIncidence F y) (he : x.1 = y.1)
    (hp : (P.partner F x).1 = (P.partner F y).1) (hlt : x.2 < y.2) :
    (P.partner F x).2 < (P.partner F y).2 ↔
      descent F x.1 + descent F (P.partner F x).1 = 1 := by
  have hF := card_of_mem_triangles hx.1
  have hne : x ≠ y := fun e => hlt.ne (e ▸ rfl)
  have hn := hR.partner_fst_ne hx
  have hx2 := P.card_fst hx.2.1
  have hy2 := P.card_fst hx.partner.2.1
  have hc := P.noncrossing F hx.1 x hx.2.1 hx.2.2 y hy.2.1 hy.2.2 hne.symm
    fun e => hn (by rw [← e, he])
  -- the mixed terms are those of the two edges alone
  rw [before_congr (x₁ := x) (z₁ := P.partner F x) hF hx.2.2 hx2 hy.partner.2.2
      (P.card_fst hy.partner.2.1) (hp ▸ hn.symm) rfl hp.symm,
    before_congr (x₁ := P.partner F x) (z₁ := x) hF hx.partner.2.2 hy2 hy.2.2
      (P.card_fst hy.2.1) (he ▸ hn) rfl he.symm] at hc
  have hm := before_add_before hF hx.2.2 hx2 hx.partner.2.2 hy2 hx.partner_ne.symm
  have h₁ := before_same_edge hF hx.2.2 hx2 hlt.ne
  have h₂ := before_same_edge hF hx.partner.2.2 hy2 (i := (P.partner F x).2)
    (j := (P.partner F y).2) fun e => hne (hx.partner_inj hy (Prod.ext hp e))
  rw [show (x.1, y.2) = y from Prod.ext he rfl, Prod.mk.eta, if_pos hlt] at h₁
  rw [show ((P.partner F x).1, (P.partner F y).2) = P.partner F y from Prod.ext hp rfl,
    Prod.mk.eta] at h₂
  rw [h₁, h₂] at hc
  by_cases h : (P.partner F x).2 < (P.partner F y).2
  · rw [if_pos h] at hc
    exact iff_of_true h ((by decide : ∀ a b c d : ZMod 2,
      1 + a + c + d + (1 + b) = 0 → d + c = 1 → a + b = 1) _ _ _ _ (by linear_combination hc) hm)
  · rw [if_neg h] at hc
    exact iff_of_false h fun hd => (by decide : ∀ a b c d : ZMod 2,
      1 + a + c + d + (0 + b) = 0 → d + c = 1 → a + b ≠ 1) _ _ _ _ (by linear_combination hc) hm hd

/-- A reduced pattern has no returns. -/
theorem _root_.Canon.TetraComplex.Pattern.IsReduced.hasNoReturn (hR : P.IsReduced) :
    HasNoReturn P :=
  fun _ _ hi => hR.partner_fst_ne hi

/-- The barycentric coordinates of the place `t` on the edge `e`, counted from the lesser end. -/
def location (e : Finset V) (t : ℝ) (v : V) : ℝ :=
  if v ∈ e then (if ∀ u ∈ e, v ≤ u then 1 - t else t) else 0

/-- The direction of an edge, from the lesser to the greater end. -/
def dir (e : Finset V) (v : V) : ℝ :=
  if v ∈ e then (if ∀ u ∈ e, v ≤ u then -1 else 1) else 0

/-- Moving a place moves its coordinates along the edge. -/
theorem location_add (e : Finset V) (t h : ℝ) (v : V) :
    location e (t + h) v = location e t v + h * dir e v := by
  unfold location dir
  split_ifs <;> ring

/-- A coordinate off the edge vanishes. -/
theorem location_of_notMem {e : Finset V} {v : V} (t : ℝ) (h : v ∉ e) : location e t v = 0 :=
  if_neg h

/-- The coordinate at the lesser end. -/
theorem location_lower {a b : V} (h : a < b) (t : ℝ) : location {a, b} t a = 1 - t := by
  rw [location, if_pos (by simp), if_pos (by simp [h.le])]

/-- The coordinate at the greater end. -/
theorem location_upper {a b : V} (h : a < b) (t : ℝ) : location {a, b} t b = t := by
  rw [location, if_pos (by simp), if_neg (by simp [h.not_ge])]

/-- The coordinate at one end of an edge. -/
theorem location_end {a b : V} (h : a ≠ b) (t : ℝ) :
    location {a, b} t a = if a < b then 1 - t else t := by
  rcases h.lt_or_gt with h | h
  · rw [if_pos h, location_lower h]
  · rw [if_neg h.not_gt, Finset.pair_comm, location_upper h]

/-- The two coordinates of a place add up to one. -/
theorem location_add_location {a b : V} (h : a ≠ b) (t : ℝ) :
    location {a, b} t a + location {a, b} t b = 1 := by
  rcases h.lt_or_gt with h | h
  · rw [location_lower h, location_upper h]
    ring
  · rw [Finset.pair_comm, location_lower h, location_upper h]
    ring

/-- A triangle at an edge is the edge with a third vertex. -/
theorem exists_edge_triangle {F e : Finset V} (hF : F.card = 3) (he : e ⊆ F) (he2 : e.card = 2) :
    ∃ lo hi r, lo < hi ∧ r ≠ lo ∧ r ≠ hi ∧ e = {lo, hi} ∧ F = {lo, hi, r} := by
  obtain ⟨r, hr⟩ := Finset.card_eq_one.1 (show (F \ e).card = 1 by
    rw [Finset.card_sdiff_of_subset he, hF, he2])
  have hre : r ∈ F \ e := by simp [hr]
  rw [Finset.mem_sdiff] at hre
  have hFe : F = e ∪ {r} := by rw [← hr, Finset.union_sdiff_of_subset he]
  obtain ⟨p, q, hpq, rfl⟩ := Finset.card_eq_two.1 he2
  wlog hlt : p < q generalizing p q
  · rw [Finset.pair_comm p q]
    exact this q p hpq.symm (by rwa [Finset.pair_comm]) (by rwa [Finset.pair_comm])
      (by rwa [Finset.pair_comm]) (by rwa [Finset.pair_comm]) (by rwa [Finset.pair_comm])
      ((not_lt.1 hlt).lt_of_ne hpq.symm)
  refine ⟨p, q, r, hlt, ?_, ?_, rfl, by rw [hFe]; ext; simp⟩
  · rintro rfl
    exact hre.2 (by simp)
  · rintro rfl
    exact hre.2 (by simp)

/-- The other two sides of a triangle. -/
theorem other_side {lo hi r : V} (h₁ : lo ≠ hi) (h₂ : r ≠ lo) (h₃ : r ≠ hi) {f : Finset V}
    (hf : f ⊆ {lo, hi, r}) (hf2 : f.card = 2) (hne : f ≠ {lo, hi}) :
    f = {r, lo} ∨ f = {r, hi} := by
  rcases (Pattern.subset_three_iff h₁ h₂.symm h₃.symm hf2).1 hf with h | h | h
  · exact absurd h hne
  · exact Or.inr (h.trans (Finset.pair_comm _ _))
  · exact Or.inl (h.trans (Finset.pair_comm _ _))

/-- The height of a point seen from the side opposite to `r` with greater end `hi`. -/
def farHeight (hi r : V) (z : V → ℝ) : ℝ := height (abscissa hi r z) (z r)

/-- A point of the left side. -/
theorem left_side {lo hi r : V} (h₁ : lo ≠ hi) (h₂ : r ≠ lo) (h₃ : r ≠ hi) {t : ℝ} (ht : 0 < t)
    (ht' : t < 1) :
    IsSidePoint (abscissa hi r (location {r, lo} t)) (location {r, lo} t r) ∧
      farHeight hi r (location {r, lo} t) = location {r, lo} t r ∧
        location {r, lo} t r < 1 := by
  have h0 : location {r, lo} t hi = 0 := location_of_notMem t (by simp [h₃.symm, h₁.symm])
  have hy : 0 < location {r, lo} t r ∧ location {r, lo} t r < 1 := by
    rw [location_end h₂]
    split_ifs <;> constructor <;> linarith
  have hu : abscissa hi r (location {r, lo} t) = location {r, lo} t r / 2 := by
    rw [abscissa, h0, zero_add]
  exact ⟨⟨hy.1, hy.2, Or.inl hu⟩, height_left hu, hy.2⟩

/-- A point of the right side. -/
theorem right_side {hi r : V} (h₃ : r ≠ hi) {t : ℝ} (ht : 0 < t) (ht' : t < 1) :
    IsSidePoint (abscissa hi r (location {r, hi} t)) (location {r, hi} t r) ∧
      farHeight hi r (location {r, hi} t) = 2 - location {r, hi} t r ∧
        location {r, hi} t r < 1 := by
  have hsum := location_add_location h₃ t
  have hy : 0 < location {r, hi} t r ∧ location {r, hi} t r < 1 := by
    rw [location_end h₃]
    split_ifs <;> constructor <;> linarith
  have hu : abscissa hi r (location {r, hi} t) = 1 - location {r, hi} t r / 2 := by
    rw [abscissa]
    linarith
  exact ⟨⟨hy.1, hy.2, Or.inr hu⟩, height_right hy.2 hu, hy.2⟩

/-- A point of another side is a side point. -/
theorem isSidePoint_location {lo hi r : V} (h₁ : lo ≠ hi) (h₂ : r ≠ lo) (h₃ : r ≠ hi)
    {f : Finset V} (hf : f ⊆ {lo, hi, r}) (hf2 : f.card = 2) (hne : f ≠ {lo, hi}) {t : ℝ}
    (ht : 0 < t) (ht' : t < 1) :
    IsSidePoint (abscissa hi r (location f t)) (location f t r) := by
  rcases other_side h₁ h₂ h₃ hf hf2 hne with rfl | rfl
  exacts [(left_side h₁ h₂ h₃ ht ht').1, (right_side h₃ ht ht').1]

/-- On two sides of a triangle, the greater place on the second is the higher one. -/
def Ascends (F e f : Finset V) : Prop := descent F e + descent F f = 1

/-- The descents along the sides of a triangle, from the place of the third vertex. -/
theorem descent_sides {lo hi r : V} (h₁ : lo < hi) (h₂ : r ≠ lo) (h₃ : r ≠ hi) :
    descent ({lo, hi, r} : Finset V) {lo, hi} =
        (if lo < r then 1 else 0) + (if hi < r then 1 else 0) ∧
      descent ({lo, hi, r} : Finset V) {r, lo} = (if r < hi then 1 else 0) + 1 ∧
      descent ({lo, hi, r} : Finset V) {r, hi} = (if r < lo then 1 else 0) := by
  have a₁ : ({lo, hi, r} : Finset V) \ {lo, hi} = {r} := by
    ext v; simp only [mem_sdiff, mem_insert, mem_singleton, not_or]; aesop
  have a₂ : ({lo, hi, r} : Finset V) \ {r, lo} = {hi} := by
    ext v; simp only [mem_sdiff, mem_insert, mem_singleton, not_or]; aesop
  have a₃ : ({lo, hi, r} : Finset V) \ {r, hi} = {lo} := by
    ext v; simp only [mem_sdiff, mem_insert, mem_singleton, not_or]; aesop
  refine ⟨?_, ?_, ?_⟩
  · rw [descent, a₁, sum_singleton, sum_pair h₁.ne]
  · rw [descent, a₂, sum_singleton, sum_pair h₂, if_pos h₁]
  · rw [descent, a₃, sum_singleton, sum_pair h₃, if_neg h₁.not_gt, add_zero]

/-- Along another side the height grows with the place if the two sides ascend, and falls
otherwise. -/
theorem farHeight_lt_farHeight {lo hi r : V} (h₁ : lo < hi) (h₂ : r ≠ lo) (h₃ : r ≠ hi)
    {f : Finset V} (hf : f ⊆ {lo, hi, r}) (hf2 : f.card = 2) (hne : f ≠ {lo, hi}) {t t' : ℝ}
    (ht : 0 < t) (htt : t < t') (ht' : t' < 1) :
    (Ascends {lo, hi, r} {lo, hi} f →
        farHeight hi r (location f t) < farHeight hi r (location f t')) ∧
      (¬ Ascends {lo, hi, r} {lo, hi} f →
        farHeight hi r (location f t') < farHeight hi r (location f t)) := by
  obtain ⟨de, dl, dr⟩ := descent_sides h₁ h₂ h₃
  rcases other_side h₁.ne h₂ h₃ hf hf2 hne with rfl | rfl
  · rw [(left_side h₁.ne h₂ h₃ ht (htt.trans ht')).2.1,
      (left_side h₁.ne h₂ h₃ (ht.trans htt) ht').2.1, location_end h₂, location_end h₂,
      Ascends, de, dl]
    rcases h₂.lt_or_gt with hr | hr
    · simp [hr, hr.not_gt, hr.trans h₁, (hr.trans h₁).not_gt, CharTwo.add_self_eq_zero, htt]
    · rcases h₃.lt_or_gt with hr' | hr'
      · simp [hr, hr.not_gt, hr', hr'.not_gt, CharTwo.add_self_eq_zero, htt]
      · simp [hr, hr.not_gt, hr', hr'.not_gt, CharTwo.add_self_eq_zero, htt]
  · rw [(right_side h₃ ht (htt.trans ht')).2.1, (right_side h₃ (ht.trans htt) ht').2.1,
      location_end h₃, location_end h₃, Ascends, de, dr]
    rcases h₃.lt_or_gt with hr' | hr'
    · rcases h₂.lt_or_gt with hr | hr
      · simp [hr, hr.not_gt, hr', hr'.not_gt, htt]
      · simp [hr, hr.not_gt, hr', hr'.not_gt, htt]
    · simp [hr', hr'.not_gt, h₁.trans hr', (h₁.trans hr').not_gt, CharTwo.add_self_eq_zero, htt]

/-- Places in the open unit interval that do not fall along the numbering of any edge. -/
structure IsWeakPlacing (P : K.Pattern) (u : Finset V × ℤ → ℝ) : Prop where
  pos : ∀ x ∈ P.pts, 0 < u x
  lt_one : ∀ x ∈ P.pts, u x < 1
  mono : ∀ x ∈ P.pts, ∀ z ∈ P.pts, x.1 = z.1 → x.2 < z.2 → u x ≤ u z

/-- Places that grow strictly along the numbering of every edge. -/
structure IsPlacing (P : K.Pattern) (u : Finset V × ℤ → ℝ) : Prop where
  pos : ∀ x ∈ P.pts, 0 < u x
  lt_one : ∀ x ∈ P.pts, u x < 1
  strictMono : ∀ x ∈ P.pts, ∀ z ∈ P.pts, x.1 = z.1 → x.2 < z.2 → u x < u z

/-- Strictly growing places do not fall. -/
theorem IsPlacing.weak {u : Finset V × ℤ → ℝ} (h : IsPlacing P u) : IsWeakPlacing P u :=
  ⟨h.pos, h.lt_one, fun x hx z hz he hl => (h.strictMono x hx z hz he hl).le⟩

/-- Different points at strictly growing places are at different places. -/
theorem IsPlacing.eq_of_eq {u : Finset V × ℤ → ℝ} (h : IsPlacing P u) {x z : Finset V × ℤ}
    (hx : x ∈ P.pts) (hz : z ∈ P.pts) (he : x.1 = z.1) (hu : u x = u z) : x = z := by
  rcases lt_trichotomy x.2 z.2 with hl | hl | hl
  · exact absurd hu (h.strictMono x hx z hz he hl).ne
  · exact Prod.ext he hl
  · exact absurd hu (h.strictMono z hz x hx he.symm hl).ne'

/-- The far end of a higher starting point on the right side, that of a lower one on the left:
such arcs would cross. -/
theorem not_right_left {lo hi r : V} (h₁ : lo < hi) (h₂ : r ≠ lo) (h₃ : r ≠ hi)
    {a b : Finset V × ℤ} (ha : P.IsIncidence {lo, hi, r} a) (hb : P.IsIncidence {lo, hi, r} b)
    (hea : a.1 = {lo, hi}) (heb : b.1 = {lo, hi}) (hlt : a.2 < b.2)
    (hpa : (P.partner {lo, hi, r} a).1 = {r, hi})
    (hpb : (P.partner {lo, hi, r} b).1 = {r, lo}) : False := by
  have hab : b ≠ a := fun e => hlt.ne' (congrArg Prod.snd e)
  have hbp : b ≠ P.partner {lo, hi, r} a := fun e => by
    have h := congrArg Prod.fst e
    rw [hpa, heb] at h
    have hm : lo ∈ ({r, hi} : Finset V) := h ▸ by simp
    simp [h₁.ne, h₂.symm] at hm
  have hc := P.noncrossing _ ha.1 a ha.2.1 ha.2.2 b hb.2.1 hb.2.2 hab hbp
  generalize P.partner {lo, hi, r} a = pa at hpa hc
  generalize P.partner {lo, hi, r} b = pb at hpb hc
  obtain ⟨a₁, a₂⟩ := a
  obtain ⟨b₁, b₂⟩ := b
  obtain ⟨pa₁, pa₂⟩ := pa
  obtain ⟨pb₁, pb₂⟩ := pb
  simp only at hea heb hlt hpa hpb
  subst hea heb hpa hpb
  have key : ∀ x : Finset V × ℤ, rimKey {lo, hi, r} x = if ∀ c ∈ ({lo, hi, r} : Finset V),
      c ∉ x.1 → ∀ d ∈ ({lo, hi, r} : Finset V), d ≤ c then toLex (0, x.2)
      else if ∀ c ∈ ({lo, hi, r} : Finset V), c ∉ x.1 → ∀ d ∈ ({lo, hi, r} : Finset V), c ≤ d
      then toLex (1, x.2) else toLex (2, -x.2) := fun x => rfl
  simp only [before, key, mem_singleton, mem_insert, not_or] at hc
  rcases h₂.lt_or_gt with hr | hr
  · simp [hr.not_ge, hr.le, (hr.trans h₁).le, (hr.trans h₁).not_ge, h₁.le, h₁.not_ge, h₁.ne,
      h₁.ne', h₂, h₂.symm, h₃, h₃.symm, Prod.Lex.lt_iff, hlt] at hc
  · rcases h₃.lt_or_gt with hr' | hr'
    · simp [hr.not_ge, hr.le, hr'.le, hr'.not_ge, h₁.le, h₁.not_ge, h₁.ne,
        h₁.ne', h₂, h₂.symm, h₃, h₃.symm, Prod.Lex.lt_iff, hlt.not_gt] at hc
    · simp [hr.not_ge, hr.le, hr'.le, hr'.not_ge, h₁.le, h₁.not_ge, h₁.ne,
        h₁.ne', h₂, h₂.symm, h₃, h₃.symm, Prod.Lex.lt_iff, hlt, CharTwo.add_self_eq_zero] at hc

/-- **Blocks keep their order**: seen from a side, the far end of the higher starting point is
the higher one. -/
theorem farHeight_le_of_lt {u : Finset V × ℤ → ℝ} (hR : HasNoReturn P) (hu : IsWeakPlacing P u)
    {lo hi r : V} (h₁ : lo < hi) (h₂ : r ≠ lo) (h₃ : r ≠ hi) {a b : Finset V × ℤ}
    (ha : P.IsIncidence {lo, hi, r} a) (hb : P.IsIncidence {lo, hi, r} b) (hea : a.1 = {lo, hi})
    (heb : b.1 = {lo, hi}) (hlt : a.2 < b.2) :
    farHeight hi r (location (P.partner {lo, hi, r} a).1 (u (P.partner {lo, hi, r} a))) ≤
      farHeight hi r (location (P.partner {lo, hi, r} b).1 (u (P.partner {lo, hi, r} b))) := by
  set pa := P.partner {lo, hi, r} a
  set pb := P.partner {lo, hi, r} b
  have hma := ha.partner.2.1
  have hmb := hb.partner.2.1
  have hab : a ≠ b := fun e => hlt.ne (congrArg Prod.snd e)
  have hna : pa.1 ≠ {lo, hi} := hea ▸ hR.partner_fst_ne ha
  have hnb : pb.1 ≠ {lo, hi} := heb ▸ hR.partner_fst_ne hb
  have sa := other_side h₁.ne h₂ h₃ ha.partner.2.2 (P.card_fst hma) hna
  have sb := other_side h₁.ne h₂ h₃ hb.partner.2.2 (P.card_fst hmb) hnb
  by_cases hp : pa.1 = pb.1
  · have hiff := hR.partner_lt_iff ha hb (hea.trans heb.symm) hp hlt
    rw [hea] at hiff
    have hne : pa ≠ pb := fun e => hab (ha.partner_inj hb e)
    rw [← hp]
    by_cases hasc : Ascends {lo, hi, r} {lo, hi} pa.1
    · rcases (hu.mono pa hma pb hmb hp (hiff.2 hasc)).lt_or_eq with h | h
      · exact ((farHeight_lt_farHeight h₁ h₂ h₃ ha.partner.2.2 (P.card_fst hma) hna
          (hu.pos _ hma) h (hu.lt_one _ hmb)).1 hasc).le
      · rw [h]
    · have hgt : pb.2 < pa.2 := (not_lt.1 fun h => hasc (hiff.1 h)).lt_of_ne
        fun e => hne (Prod.ext hp e.symm)
      rcases (hu.mono pb hmb pa hma hp.symm hgt).lt_or_eq with h | h
      · exact ((farHeight_lt_farHeight h₁ h₂ h₃ ha.partner.2.2 (P.card_fst hma) hna
          (hu.pos _ hmb) h (hu.lt_one _ hma)).2 hasc).le
      · rw [h]
  rcases sa with sa | sa <;> rcases sb with sb | sb
  · exact absurd (sa.trans sb.symm) hp
  · rw [sa, sb]
    have hl := left_side h₁.ne h₂ h₃ (hu.pos _ hma) (hu.lt_one _ hma)
    have hr := right_side h₃ (hu.pos _ hmb) (hu.lt_one _ hmb)
    linarith [hl.2.1, hl.2.2, hr.2.1, hr.2.2]
  · exact (not_right_left h₁ h₂ h₃ ha hb hea heb hlt sa sb).elim
  · exact absurd (sa.trans sb.symm) hp

end SmithConjecture.Engine
