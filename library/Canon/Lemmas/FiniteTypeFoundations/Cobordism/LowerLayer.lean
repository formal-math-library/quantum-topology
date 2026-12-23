/-
The product layer cut along a seam which follows that of a sum along the side.
-/
import Canon.Lemmas.FiniteTypeFoundations.StandardHandlebody
import Canon.Lemmas.FiniteTypeFoundations.HandlebodyHomology
import Canon.Lemmas.FiniteTypeFoundations.Cobordism.SumModel
import Canon.Lemmas.FiniteTypeFoundations.Topology.CompositeSplit

/-!
# A product layer as the carrier of a sum

On the front and back of `F_f × [-1, 1]` the seam of a sum along the side with the cap of a
given genus moves with the height, over the handles it has to stand still: blended in the second
coordinate it cuts the layer into a left copy of the layer and a cube, and a map of a body over
the square carrying the cap which is the cube on the bottom and the sides extends to the sum.

## Main definitions and results

* `FiniteTypeFoundations.seamLeft`, `FiniteTypeFoundations.seamRight`: the two parts.
* `FiniteTypeFoundations.exists_sumEmbedding`: the map of the sum.
-/

open Set Topology TopManifold

noncomputable section

namespace FiniteTypeFoundations

/-- Zero near the handles, one near the front and the back. -/
def seamBlend (y : ℝ) : ℝ := min 1 (max 0 (12 * |y| - 1))

theorem seamBlend_mem (y : ℝ) : seamBlend y ∈ Icc (0 : ℝ) 1 :=
  ⟨le_min zero_le_one (le_max_left _ _), min_le_left _ _⟩

theorem seamBlend_of_le {y : ℝ} (h : |y| ≤ 1 / 12) : seamBlend y = 0 := by
  rw [seamBlend, max_eq_left (by linarith), min_eq_right zero_le_one]

theorem seamBlend_of_eq_one {y : ℝ} (h : |y| = 1) : seamBlend y = 1 := by
  rw [seamBlend, h]
  norm_num

/-- The first coordinate in the layer of a point of the left part. -/
def leftMix (f m : ℕ) (x y z : ℝ) : ℝ :=
  (1 - seamBlend y) * leftCoord f 0 x + seamBlend y * sideLeftCoord f f m 0 x z

/-- The first coordinate in the layer of a point of the right part. -/
def rightMix (f m : ℕ) (x y z : ℝ) : ℝ :=
  (1 - seamBlend y) * rightCoord f 0 x + seamBlend y * sideRightCoord f f m 0 x z

section Mix

variable {f m : ℕ} {x y z : ℝ}

theorem strictMono_mix {a b : ℝ → ℝ} (ha : StrictMono a) (hb : StrictMono b) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) : StrictMono fun x => (1 - t) * a x + t * b x := fun p q hpq => by
  rcases ht.1.eq_or_lt with rfl | h0
  · simpa using ha hpq
  · have := mul_lt_mul_of_pos_left (hb hpq) h0
    have := mul_le_mul_of_nonneg_left (ha hpq).le (sub_nonneg.2 ht.2)
    linarith

theorem strictMono_leftMix (hz : |z| ≤ 1) : StrictMono fun x => leftMix f m x y z :=
  strictMono_mix (strictMono_leftCoord f 0) (strictMono_sideLeftCoord hz) (seamBlend_mem y)

theorem strictMono_rightMix (hz : |z| ≤ 1) : StrictMono fun x => rightMix f m x y z :=
  strictMono_mix (strictMono_rightCoord f 0) (strictMono_sideRightCoord hz) (seamBlend_mem y)

theorem leftMix_neg_one : leftMix f m (-1) y z = -1 := by
  rw [leftMix, leftCoord_neg_one, sideLeftCoord_neg_one]
  ring

theorem rightMix_one : rightMix f m 1 y z = 1 := by
  rw [rightMix, rightCoord_one, sideRightCoord_one]
  ring

theorem leftMix_one_eq : leftMix f m 1 y z = rightMix f m (-1) y z := by
  rw [leftMix, rightMix, leftCoord_one_eq, sideLeftCoord_one_eq]

theorem abs_leftMix_le (hx : |x| ≤ 1) (hz : |z| ≤ 1) : |leftMix f m x y z| ≤ 1 := by
  have h1 := abs_le.1 (abs_leftCoord_le (g := f) (h := 0) hx)
  have h2 := abs_le.1 (abs_sideLeftCoord_le (g := f) (f := f) (h := m) (k := 0) hx hz)
  have ht := seamBlend_mem y
  rw [leftMix, abs_le]
  constructor <;> nlinarith [ht.1, ht.2]

theorem abs_rightMix_le (hx : |x| ≤ 1) (hz : |z| ≤ 1) : |rightMix f m x y z| ≤ 1 := by
  have h1 := abs_le.1 (abs_rightCoord_le (g := f) (h := 0) hx)
  have h2 := abs_le.1 (abs_sideRightCoord_le (g := f) (f := f) (h := m) (k := 0) hx hz)
  have ht := seamBlend_mem y
  rw [rightMix, abs_le]
  constructor <;> nlinarith [ht.1, ht.2]

/-- The seam is strictly inside. -/
theorem abs_leftMix_one_lt (hz : |z| ≤ 1) : |leftMix f m 1 y z| < 1 := by
  rw [abs_lt]
  constructor
  · have h := strictMono_leftMix (f := f) (m := m) (y := y) hz (show (-1 : ℝ) < 1 by norm_num)
    simpa [leftMix_neg_one] using h
  · have h := strictMono_rightMix (f := f) (m := m) (y := y) hz (show (-1 : ℝ) < 1 by norm_num)
    simpa [rightMix_one, leftMix_one_eq] using h

/-- The two parts meet in the seam alone. -/
theorem eq_one_of_leftMix_eq_rightMix {a b : ℝ} (ha : a ≤ 1) (hb : -1 ≤ b) (hz : |z| ≤ 1)
    (e : leftMix f m a y z = rightMix f m b y z) : a = 1 ∧ b = -1 := by
  have hl := (strictMono_leftMix (f := f) (m := m) (y := y) hz).monotone ha
  have hr := (strictMono_rightMix (f := f) (m := m) (y := y) hz).monotone hb
  simp only [leftMix_one_eq] at hl
  exact ⟨(strictMono_leftMix (f := f) (m := m) (y := y) hz).injective (le_antisymm
    (by simpa only [leftMix_one_eq] using hl) (by simpa only [leftMix_one_eq, e] using hr)),
    (strictMono_rightMix (f := f) (m := m) (y := y) hz).injective (le_antisymm
      (by simpa only [e] using hl) hr)⟩

/-- On the front and back the left part has the coordinate of the side of the sum. -/
theorem leftMix_eq_side (h : max |sideLeftCoord f f m 0 x z| |y| = 1) (hx : |x| ≤ 1)
    (hz : |z| ≤ 1) : leftMix f m x y z = sideLeftCoord f f m 0 x z := by
  rcases max_choice |sideLeftCoord f f m 0 x z| |y| with e | e <;> rw [e] at h
  · rcases (abs_eq zero_le_one).1 h with hs | hs
    · refine absurd hs (ne_of_lt (lt_of_le_of_lt
        ((strictMono_sideLeftCoord hz).monotone (abs_le.1 hx).2) ?_))
      have := (strictMono_sideRightCoord (g := f) (f := f) (h := m) (k := 0) hz)
        (show (-1 : ℝ) < 1 by norm_num)
      simpa [sideLeftCoord_one_eq, sideRightCoord_one] using this
    · have hx1 : x = -1 := (strictMono_sideLeftCoord hz).injective
        (hs.trans (sideLeftCoord_neg_one z).symm)
      rw [hx1, leftMix_neg_one, sideLeftCoord_neg_one]
  · rw [leftMix, seamBlend_of_eq_one h]
    ring

/-- On the front and back the right part has the coordinate of the side of the sum. -/
theorem rightMix_eq_side (h : max |sideRightCoord f f m 0 x z| |y| = 1) (hx : |x| ≤ 1)
    (hz : |z| ≤ 1) : rightMix f m x y z = sideRightCoord f f m 0 x z := by
  rcases max_choice |sideRightCoord f f m 0 x z| |y| with e | e <;> rw [e] at h
  · rcases (abs_eq zero_le_one).1 h with hs | hs
    · have hx1 : x = 1 := (strictMono_sideRightCoord hz).injective
        (hs.trans (sideRightCoord_one z).symm)
      rw [hx1, rightMix_one, sideRightCoord_one]
    · refine absurd hs (ne_of_gt (lt_of_lt_of_le ?_
        ((strictMono_sideRightCoord hz).monotone (abs_le.1 hx).1)))
      have := (strictMono_sideLeftCoord (g := f) (f := f) (h := m) (k := 0) hz)
        (show (-1 : ℝ) < 1 by norm_num)
      simpa [← sideLeftCoord_one_eq, sideLeftCoord_neg_one] using this
  · rw [rightMix, seamBlend_of_eq_one h]
    ring

theorem leftMix_bottom : leftMix f m x y (-1) = leftCoord f 0 x := by
  rw [leftMix, sideLeftCoord]
  ring

theorem rightMix_bottom : rightMix f m x y (-1) = rightCoord f 0 x := by
  rw [rightMix, sideRightCoord]
  ring

end Mix

/-- A point of the square in front of the handles or behind them is on the surface. -/
theorem flat_mem_standardSurface {n : ℕ} {x y : ℝ} (hx : |x| ≤ 1) (hy : |y| ≤ 1)
    (h : 1 / 12 < |y|) : (!₂[x, y, 0] : Space) ∈ standardSurface n := by
  refine ⟨by simpa using hx, by simpa using hy, by simp, Or.inl ⟨by simp, fun i => ?_⟩⟩
  refine le_trans ?_ (le_add_of_nonneg_left (sq_nonneg _))
  simp only [Matrix.cons_val_one, Matrix.cons_val_zero]
  nlinarith [sq_abs y]

/-- A point of a surface away from the axis has height zero. -/
theorem apply_two_of_lt_abs {n : ℕ} {q : Space} (hq : q ∈ standardSurface n)
    (h : 1 / 12 < |q 1|) : q 2 = 0 := by
  rcases hq.2.2.2 with ⟨e, -⟩ | ⟨i, hi⟩
  · exact e
  · exact absurd (bounds_of_coreDistSq_le hi.le).2.2 (not_le.2 h)

theorem seamLeft_mem (f m : ℕ) (a : (Cobordism.identity f).carrier) :
    (!₂[leftMix f m ((a.1 : Space) 0) ((a.1 : Space) 1) (a.2 : ℝ), (a.1 : Space) 1,
      (a.1 : Space) 2] : Space) ∈ standardSurface f := by
  obtain ⟨q, t⟩ := a
  have hz : |(t : ℝ)| ≤ 1 := abs_le.2 t.2
  rcases le_or_gt |(q : Space) 1| (1 / 12) with h | h
  · have e : leftMix f m ((q : Space) 0) ((q : Space) 1) (t : ℝ) =
        leftCoord f 0 ((q : Space) 0) := by
      rw [leftMix, seamBlend_of_le h]
      ring
    rw [e]
    exact leftPoint_mem 0 q.2
  · rw [apply_two_of_lt_abs q.2 h]
    exact flat_mem_standardSurface (abs_leftMix_le q.2.1 hz) q.2.2.1 h

/-- **The left part** of the layer. -/
def seamLeft (f m : ℕ) :
    C((Cobordism.identity f).carrier, (Cobordism.identity f).carrier) :=
  ⟨fun a => (⟨_, seamLeft_mem f m a⟩, a.2), by
    refine Continuous.prodMk (Continuous.subtype_mk ?_ _) continuous_snd
    unfold leftMix seamBlend sideLeftCoord
    fun_prop⟩

theorem seamRight_mem (f m : ℕ) (x y z : Icc (-1 : ℝ) 1) :
    (!₂[rightMix f m x y z, (y : ℝ), 0] : Space) ∈ standardSurface f := by
  rcases le_or_gt |(y : ℝ)| (1 / 12) with h | h
  · have e : rightMix f m x y z = rightCoord f 0 x := by
      rw [rightMix, seamBlend_of_le h]
      ring
    have hq : (!₂[(x : ℝ), (y : ℝ), 0] : Space) ∈ standardSurface 0 :=
      ⟨by simpa using abs_le.2 x.2, by simpa using abs_le.2 y.2, by simp,
        Or.inl ⟨by simp, fun i => i.elim0⟩⟩
    rw [e]
    simpa [rightPoint] using rightPoint_mem f hq
  · exact flat_mem_standardSurface (abs_rightMix_le (abs_le.2 x.2) (abs_le.2 z.2)) (abs_le.2 y.2) h

/-- **The right part** of the layer, a cube; outside the cube the coordinates are clamped. -/
def seamRight (f m : ℕ) : C(Space, (Cobordism.identity f).carrier) :=
  ⟨fun q => (⟨_, seamRight_mem f m (projIcc (-1) 1 (by norm_num) (q 0))
      (projIcc (-1) 1 (by norm_num) (q 1)) (projIcc (-1) 1 (by norm_num) (q 2))⟩,
      projIcc (-1) 1 (by norm_num) (q 2)), by
    refine Continuous.prodMk (Continuous.subtype_mk ?_ _) (by fun_prop)
    unfold rightMix seamBlend sideRightCoord
    fun_prop⟩

/-- Coordinates on the left part. -/
theorem seamLeft_apply (f m : ℕ) (a : (Cobordism.identity f).carrier) :
    ((seamLeft f m a).1 : Space) = !₂[leftMix f m ((a.1 : Space) 0) ((a.1 : Space) 1) (a.2 : ℝ),
      (a.1 : Space) 1, (a.1 : Space) 2] ∧ ((seamLeft f m a).2 : ℝ) = a.2 :=
  ⟨rfl, rfl⟩

/-- Coordinates on the cube. -/
theorem seamRight_apply (f m : ℕ) {q : Space} (h0 : |q 0| ≤ 1) (h1 : |q 1| ≤ 1) (h2 : |q 2| ≤ 1) :
    ((seamRight f m q).1 : Space) = !₂[(1 - seamBlend (q 1)) * rightCoord f 0 (q 0) +
      seamBlend (q 1) * sideRightCoord f f m 0 (q 0) (q 2), q 1, 0] ∧
      ((seamRight f m q).2 : ℝ) = q 2 := by
  have h : (-1 : ℝ) ≤ 1 := by norm_num
  have e0 := congrArg Subtype.val (projIcc_of_mem h (abs_le.1 h0))
  have e1 := congrArg Subtype.val (projIcc_of_mem h (abs_le.1 h1))
  have e2 := congrArg Subtype.val (projIcc_of_mem h (abs_le.1 h2))
  refine ⟨?_, e2⟩
  show (!₂[rightMix f m (projIcc (-1) 1 h (q 0)) (projIcc (-1) 1 h (q 1))
    (projIcc (-1) 1 h (q 2)), (projIcc (-1) 1 h (q 1) : ℝ), 0] : Space) = _
  rw [e0, e1, e2]
  rfl

theorem seamLeft_injective (f m : ℕ) : Function.Injective (seamLeft f m) := fun a b e => by
  have e1 := congrArg (fun c : (Cobordism.identity f).carrier => (c.1 : Space)) e
  have et : (seamLeft f m a).2 = (seamLeft f m b).2 :=
    congrArg (fun c : (Cobordism.identity f).carrier => c.2) e
  change a.2 = b.2 at et
  simp only [(seamLeft_apply f m a).1, (seamLeft_apply f m b).1] at e1
  have h1 := congrArg (fun p : Space => p 1) e1
  have h2 := congrArg (fun p : Space => p 2) e1
  have h0 := congrArg (fun p : Space => p 0) e1
  simp at h0 h1 h2
  rw [h1, et] at h0
  exact Prod.ext (Subtype.ext (space_ext
    ((strictMono_leftMix (abs_le.2 b.2.2)).injective h0) h1 h2)) et

theorem injOn_seamRight (f m : ℕ) :
    InjOn (seamRight f m) {q | |q 0| ≤ 1 ∧ |q 1| ≤ 1 ∧ |q 2| ≤ 1} := fun p hp q hq e => by
  obtain ⟨a1, a2⟩ := seamRight_apply f m hp.1 hp.2.1 hp.2.2
  obtain ⟨b1, b2⟩ := seamRight_apply f m hq.1 hq.2.1 hq.2.2
  rw [e, b1] at a1
  rw [e, b2] at a2
  have h1 := congrArg (fun p : Space => p 1) a1
  have h0 := congrArg (fun p : Space => p 0) a1
  simp at h0 h1
  rw [h1, a2] at h0
  exact space_ext ((strictMono_rightMix (f := f) (m := m) (y := p 1) hp.2.2).injective h0.symm)
    h1.symm a2.symm

/-- A point of the product on a side has that height. -/
theorem identity_side_apply (f : ℕ) (q : sideFaces) :
    (((Cobordism.identity f).side q).1 : Space) = !₂[(q : Space) 0, (q : Space) 1, 0] ∧
      (((Cobordism.identity f).side q).2 : ℝ) = (q : Space) 2 := by
  have h : ((Cobordism.identity f).side q).1.1 = (q : Space) - productHeight q • vertical := rfl
  refine ⟨?_, productHeight_side q.2⟩
  rw [h, productHeight_side q.2]
  exact space_ext (by simp [vertical]) (by simp [vertical]) (by simp [vertical])

/-- The seam of the two parts. -/
theorem seamLeft_eq_seamRight_iff (f m : ℕ) (a : (Cobordism.identity f).carrier) {q : Space}
    (h0 : |q 0| ≤ 1) (h1 : |q 1| ≤ 1) (h2 : |q 2| ≤ 1) :
    seamLeft f m a = seamRight f m q ↔ q 0 = -1 ∧ (a.1 : Space) 0 = 1 ∧
      (a.1 : Space) 1 = q 1 ∧ (a.1 : Space) 2 = 0 ∧ (a.2 : ℝ) = q 2 := by
  obtain ⟨b1, b2⟩ := seamRight_apply f m h0 h1 h2
  constructor
  · intro e
    rw [← e, (seamLeft_apply f m a).1] at b1
    rw [← e, (seamLeft_apply f m a).2] at b2
    have e1 := congrArg (fun p : Space => p 1) b1
    have e2 := congrArg (fun p : Space => p 2) b1
    have e0 := congrArg (fun p : Space => p 0) b1
    simp at e0 e1 e2
    rw [e1, b2] at e0
    obtain ⟨hx, hq⟩ := eq_one_of_leftMix_eq_rightMix (f := f) (m := m) (y := q 1)
      (abs_le.1 a.1.2.1).2
      (abs_le.1 h0).1 h2 e0
    exact ⟨hq, hx, e1, e2, b2⟩
  · rintro ⟨hq, ha0, ha1, ha2, hat⟩
    refine Prod.ext (Subtype.ext ?_) (Subtype.ext (hat.trans b2.symm))
    rw [b1, (seamLeft_apply f m a).1, ha0, ha1, ha2, hat, leftMix_one_eq, hq]
    rfl

/-- **The map of a sum with the cap, from its right part.** -/
theorem exists_sumEmbedding {g f m : ℕ} {cap : Cobordism m 0} {V : Set Space}
    (hV : ∀ v ∈ V, |v 0| ≤ 1 ∧ |v 1| ≤ 1 ∧ -2 ≤ v 2) (φ : cap.carrier ≃ₜ V)
    (hside : ∀ q, (φ (cap.side q) : Space) = q - vertical)
    (hbot : ∀ x, (φ (cap.bottom x) : Space) = x - vertical - vertical)
    {X : Cobordism g f}
    {j : C((Cobordism.identity f).carrier, X.carrier)} (hj : IsEmbedding j)
    (hbo : ∀ x, X.bottom x = j ((Cobordism.identity f).bottom x))
    (hdn : ∀ p q : sideFaces, (q : Space) 0 = (p : Space) 0 → (q : Space) 1 = (p : Space) 1 →
      (q : Space) 2 = 2 * (p : Space) 2 + 1 → X.side p = j ((Cobordism.identity f).side q))
    (hpar : ∀ a, j a ∈ range X.param →
      a ∈ range (Cobordism.identity f).bottom ∪ range (Cobordism.identity f).side)
    {N : Cobordism (f + m) (f + 0)} {iN : C((Cobordism.identity f).carrier, N.carrier)}
    {jN : C(cap.carrier, N.carrier)}
    (hiN : IsEmbedding iN) (hjN : IsEmbedding jN) (hcovN : range iN ∪ range jN = univ)
    (hmN : ∀ a b, iN a = jN b ↔ ∃ y z, a = (Cobordism.identity f).side (rightFace y z) ∧
      b = cap.side (leftFace y z))
    (hb₁ : ∀ x, N.bottom (sumLeft f 0 x) = iN ((Cobordism.identity f).bottom x))
    (hb₂ : ∀ x, N.bottom (sumRight f 0 x) = jN (cap.bottom x))
    (hs₁ : ∀ p q : sideFaces,
      (p : Space) 0 = sideLeftCoord f f m 0 ((q : Space) 0) ((q : Space) 2) →
      (p : Space) 1 = (q : Space) 1 → (p : Space) 2 = (q : Space) 2 →
      N.side p = iN ((Cobordism.identity f).side q))
    (hs₂ : ∀ p q : sideFaces,
      (p : Space) 0 = sideRightCoord f f m 0 ((q : Space) 0) ((q : Space) 2) →
      (p : Space) 1 = (q : Space) 1 → (p : Space) 2 = (q : Space) 2 →
      N.side p = jN (cap.side q))
    {G : Space → X.carrier} (hGc : ContinuousOn G V)
    (hGi : InjOn G V)
    (hGb : ∀ v ∈ V, v 2 ≤ 0 → v 2 = -2 ∨ |v 0| = 1 ∨ |v 1| = 1 →
      G v = j (seamRight f m (v + vertical)))
    (hGo : ∀ v ∈ V, ¬ (v 2 ≤ 0 ∧ (v 2 = -2 ∨ |v 0| = 1 ∨ |v 1| = 1)) →
      G v ∉ range X.param ∧ G v ∉ range (j ∘ seamLeft f m)) :
    ∃ J : C(N.carrier, X.carrier), IsEmbedding J ∧ (∀ x, J (N.bottom x) = X.bottom x) ∧
      (∀ p q : sideFaces, (q : Space) 0 = (p : Space) 0 → (q : Space) 1 = (p : Space) 1 →
        (q : Space) 2 = 2 * (p : Space) 2 + 1 → X.side p = J (N.side q)) ∧
      (∀ a, J a ∈ range X.param → a ∈ range N.bottom ∪ range N.side) ∧
      (∀ v : V, J (jN (φ.symm v)) = G v) ∧
      ∀ a, J (iN a) = j (seamLeft f m a) := by
  have := N.compactSpace
  have := (Cobordism.identity f).compactSpace
  have := cap.compactSpace
  have := N.isTopologicalManifold.t2Space
  have := X.isTopologicalManifold.t2Space
  let coord : cap.carrier → Space := fun b => (φ b : Space)
  replace hside : ∀ q : sideFaces, coord (cap.side q) = (q : Space) - vertical := hside
  replace hbot : ∀ x, coord (cap.bottom x) = (x : Space) - vertical - vertical := hbot
  have hcube : ∀ v ∈ V, v 2 ≤ 0 → |(v + vertical) 0| ≤ 1 ∧
      |(v + vertical) 1| ≤ 1 ∧ |(v + vertical) 2| ≤ 1 := fun v hv h => by
    refine ⟨by simpa [vertical] using (hV v hv).1, by simpa [vertical] using (hV v hv).2.1, ?_⟩
    simp [vertical, abs_le]
    constructor <;> linarith [(hV v hv).2.2]
  -- the two parts agree on the seam
  have hface : ∀ y z : Icc (-1 : ℝ) 1, G (coord (cap.side (leftFace y z))) =
      j (seamLeft f m ((Cobordism.identity f).side (rightFace y z))) := fun y z => by
    rw [hside]
    have hv : ((leftFace y z : Space) - vertical) ∈ V :=
      hside (leftFace y z) ▸ (φ (cap.side (leftFace y z))).2
    have h2 : ((leftFace y z : Space) - vertical) 2 ≤ 0 := by
      simp [leftFace, vertical]
      linarith [z.2.2]
    rw [hGb _ hv h2 (Or.inr (Or.inl (by simp [leftFace, vertical]))), sub_add_cancel]
    obtain ⟨e1, e2⟩ := identity_side_apply f (rightFace y z)
    refine congrArg j ((seamLeft_eq_seamRight_iff f m _ (q := (leftFace y z : Space))
      (by simp [leftFace]) (by simpa [leftFace] using abs_le.2 y.2)
      (by simpa [leftFace] using abs_le.2 z.2)).2 ⟨by simp [leftFace], ?_, ?_, ?_, ?_⟩).symm
    · rw [e1]; simp [rightFace]
    · rw [e1]; simp [rightFace, leftFace]
    · rw [e1]; simp
    · rw [e2]; simp [rightFace, leftFace]
  classical
  let Jf : N.carrier → X.carrier := fun n =>
    if h : n ∈ range iN then j (seamLeft f m h.choose)
    else G (coord ((hcovN.symm.subset (mem_univ n)).resolve_left h).choose)
  have hJi : ∀ a, Jf (iN a) = j (seamLeft f m a) := fun a => by
    simp only [Jf, dif_pos (mem_range_self (f := iN) a)]
    rw [hiN.injective (mem_range_self (f := iN) a).choose_spec]
  have hJj : ∀ b, Jf (jN b) = G (coord b) := fun b => by
    by_cases h : jN b ∈ range iN
    · obtain ⟨a, ha⟩ := h
      obtain ⟨y, z, rfl, rfl⟩ := (hmN a b).1 ha
      rw [← ha, hJi, hface]
    · simp only [Jf, dif_neg h]
      rw [hjN.injective ((hcovN.symm.subset (mem_univ (jN b))).resolve_left h).choose_spec]
  have hJc : Continuous Jf := by
    have hcoord : Continuous coord := continuous_subtype_val.comp φ.continuous
    have hGcoord : Continuous fun b => G (coord b) :=
      hGc.comp_continuous hcoord fun b => (φ b).2
    rw [← continuousOn_univ, ← hcovN]
    refine ContinuousOn.union_of_isClosed ?_ ?_ (isCompact_range iN.continuous).isClosed
      (isCompact_range jN.continuous).isClosed
    · rw [← image_univ, hiN.isInducing.continuousOn_image_iff, continuousOn_univ]
      exact (j.continuous.comp (seamLeft f m).continuous).congr fun a => (hJi a).symm
    · rw [← image_univ, hjN.isInducing.continuousOn_image_iff, continuousOn_univ]
      exact hGcoord.congr fun b => (hJj b).symm
  -- a common point of the two images lies on the seam
  have hmix : ∀ a b, j (seamLeft f m a) = G (coord b) → iN a = jN b := fun a b e => by
    have hv : coord b ∈ V := (φ b).2
    by_cases hbd : coord b 2 ≤ 0 ∧ (coord b 2 = -2 ∨ |coord b 0| = 1 ∨ |coord b 1| = 1)
    · rw [hGb _ hv hbd.1 hbd.2] at e
      obtain ⟨c0, c1, c2⟩ := hcube _ hv hbd.1
      obtain ⟨hq, ha0, ha1, ha2, hat⟩ :=
        (seamLeft_eq_seamRight_iff f m a c0 c1 c2).1 (hj.injective e)
      refine (hmN a b).2 ⟨⟨(coord b + vertical) 1, abs_le.1 c1⟩,
        ⟨(coord b + vertical) 2, abs_le.1 c2⟩, ?_, ?_⟩
      · obtain ⟨e1, e2⟩ := identity_side_apply f
          (rightFace ⟨(coord b + vertical) 1, abs_le.1 c1⟩ ⟨(coord b + vertical) 2, abs_le.1 c2⟩)
        refine Prod.ext (Subtype.ext (space_ext ?_ ?_ ?_)) (Subtype.ext ?_)
        · rw [e1]; simp [ha0, rightFace]
        · rw [e1]; simp [ha1, rightFace]
        · rw [e1]; simp [ha2]
        · rw [e2]; simp [hat, rightFace]
      · refine φ.injective (Subtype.ext ((?_ : coord b = _).trans (hside _).symm))
        simp [vertical] at hq
        exact space_ext (by simp [leftFace, vertical, hq]) (by simp [leftFace, vertical])
          (by simp [leftFace, vertical])
    · exact absurd ⟨a, e⟩ (hGo _ hv hbd).2
  let J : C(N.carrier, X.carrier) := ⟨Jf, hJc⟩
  have hJinj : Function.Injective J := by
    intro a₀ b₀ e
    rcases hcovN.symm.subset (mem_univ a₀) with ⟨a, rfl⟩ | ⟨b, rfl⟩ <;>
      rcases hcovN.symm.subset (mem_univ b₀) with ⟨a', rfl⟩ | ⟨b', rfl⟩ <;>
      simp only [J, ContinuousMap.coe_mk, hJi, hJj] at e
    · rw [seamLeft_injective f m (hj.injective e)]
    · exact hmix a b' e
    · exact (hmix a' b e.symm).symm
    · rw [φ.injective (Subtype.ext
        (hGi (φ b).2 (φ b').2 e))]
  -- a boundary point of the left part
  have hleft : ∀ a, j (seamLeft f m a) ∈ range X.param → iN a ∈ range N.bottom ∪ range N.side := by
    intro a ha
    rcases hpar _ ha with ⟨x, hx⟩ | ⟨q, hq⟩
    · have ht : a.2 = ⟨-1, by norm_num⟩ :=
        (congrArg Prod.snd hx).symm.trans (congrArg Prod.snd (productParam_bottom x))
      refine Or.inl ⟨sumLeft f 0 a.1, (hb₁ a.1).trans (congrArg iN ?_)⟩
      exact (productParam_bottom a.1).trans (Prod.ext rfl ht.symm)
    · obtain ⟨e1, e2⟩ := identity_side_apply f q
      rw [hq] at e1 e2
      rw [(seamLeft_apply f m a).1] at e1
      rw [(seamLeft_apply f m a).2] at e2
      have k0 := congrArg (fun p : Space => p 0) e1
      have k1 := congrArg (fun p : Space => p 1) e1
      have k2 := congrArg (fun p : Space => p 2) e1
      simp at k0 k1 k2
      have hx := a.1.2.1
      have hz : |(a.2 : ℝ)| ≤ 1 := abs_le.2 a.2.2
      have hrim : max |(a.1 : Space) 0| |(a.1 : Space) 1| = 1 := by
        have hm := q.2.1
        rw [← k0, ← k1] at hm
        rcases max_choice |leftMix f m ((a.1 : Space) 0) ((a.1 : Space) 1) (a.2 : ℝ)|
          |(a.1 : Space) 1| with e | e <;> rw [e] at hm
        · rcases (abs_eq zero_le_one).1 hm with hs | hs
          · exact absurd hs (ne_of_lt (lt_of_le_of_lt ((strictMono_leftMix hz).monotone
              (abs_le.1 hx).2) (abs_lt.1 (abs_leftMix_one_lt hz)).2))
          · rw [(strictMono_leftMix (f := f) (m := m) (y := (a.1 : Space) 1) hz).injective
              (hs.trans leftMix_neg_one.symm), abs_neg, abs_one]
            exact max_eq_left a.1.2.2.1
        · rw [hm]
          exact max_eq_right hx
      let qa : sideFaces := ⟨!₂[(a.1 : Space) 0, (a.1 : Space) 1, (a.2 : ℝ)],
        by simpa using hrim, by simpa using hz⟩
      have hp : (!₂[sideLeftCoord f f m 0 ((a.1 : Space) 0) (a.2 : ℝ), (a.1 : Space) 1,
          (a.2 : ℝ)] : Space) ∈ sideFaces := by
        refine ⟨?_, by simpa using hz⟩
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
        refine le_antisymm (max_le (abs_sideLeftCoord_le hx hz) a.1.2.2.1) ?_
        rcases max_choice |(a.1 : Space) 0| |(a.1 : Space) 1| with e | e <;> rw [e] at hrim
        · rcases (abs_eq zero_le_one).1 hrim with hs | hs
          · have hm := q.2.1
            rw [← k0, ← k1, hs] at hm
            rcases max_choice |leftMix f m 1 ((a.1 : Space) 1) (a.2 : ℝ)| |(a.1 : Space) 1| with
              e' | e' <;> rw [e'] at hm
            · exact absurd hm (abs_leftMix_one_lt hz).ne
            · exact le_max_of_le_right hm.ge
          · rw [hs, sideLeftCoord_neg_one, abs_neg, abs_one]
            exact le_max_left _ _
        · exact hrim.ge.trans (le_max_right _ _)
      refine Or.inr ⟨⟨_, hp⟩, (hs₁ ⟨_, hp⟩ qa (by simp [qa]) (by simp [qa]) (by simp [qa])).trans
        (congrArg iN ?_)⟩
      obtain ⟨d1, d2⟩ := identity_side_apply f qa
      exact Prod.ext (Subtype.ext (d1.trans (space_ext (by simp [qa]) (by simp [qa])
        (by simp [k2])))) (Subtype.ext (d2.trans (by simp [qa])))
  refine ⟨J, (J.continuous.isClosedEmbedding hJinj).isEmbedding, fun x => ?_,
    fun p q h0 h1 h2 => ?_, fun a₀ hm' => ?_, fun v => ?_, hJi⟩
  · rw [hbo]
    rcases (range_sumLeft_union_range_sumRight f 0).symm.subset (mem_univ x) with
      ⟨y, rfl⟩ | ⟨y, rfl⟩
    · show Jf _ = _
      rw [hb₁, hJi]
      refine congrArg j (Eq.trans ?_ (productParam_bottom (sumLeft f 0 y)).symm)
      rw [show (Cobordism.identity f).bottom y = _ from productParam_bottom y]
      refine Prod.ext (Subtype.ext ?_) rfl
      show _ = leftPoint f 0 y
      refine (seamLeft_apply f m _).1.trans (space_ext ?_ rfl rfl)
      show leftMix f m ((y : Space) 0) ((y : Space) 1) (-1) = leftCoord f 0 ((y : Space) 0)
      exact leftMix_bottom
    · show Jf _ = _
      rw [hb₂, hJj, hbot]
      have hy2 : (y : Space) 2 = 0 := by
        rcases y.2.2.2.2 with ⟨e, -⟩ | ⟨l, -⟩
        · exact e
        · exact l.elim0
      have hv : ((y : Space) - vertical - vertical) ∈ V :=
        hbot y ▸ (φ (cap.bottom y)).2
      have e2 : ((y : Space) - vertical - vertical) 2 = -2 := by
        simp [vertical, hy2]; norm_num
      rw [hGb _ hv (by rw [e2]; norm_num) (Or.inl e2), sub_add_cancel]
      refine congrArg j (Eq.trans ?_ (productParam_bottom (sumRight f 0 y)).symm)
      obtain ⟨b1, b2⟩ := seamRight_apply f m (q := (y : Space) - vertical)
        (by simpa [vertical] using y.2.1) (by simpa [vertical] using y.2.2.1)
        (by simp [vertical, hy2])
      refine Prod.ext (Subtype.ext ?_) (Subtype.ext (b2.trans (by simp [vertical, hy2])))
      show _ = rightPoint f 0 y
      rw [b1, show ((y : Space) - vertical) 2 = -1 by simp [vertical, hy2]]
      refine space_ext ?_ ?_ ?_
      · simpa [rightPoint, vertical, rightMix] using
          rightMix_bottom (f := f) (m := m) (x := (y : Space) 0) (y := (y : Space) 1)
      · simp [rightPoint, vertical]
      · simp [rightPoint, vertical, hy2]
  · rw [hdn p q h0 h1 h2]
    have hz := q.2.2
    rcases exists_sideLeftCoord_or_sideRightCoord f f m 0 q with
      ⟨q', e0, e1, e2⟩ | ⟨q', e0, e1, e2⟩
    · show _ = Jf _
      rw [hs₁ q q' e0 e1 e2, hJi]
      refine congrArg j ?_
      obtain ⟨a1, a2⟩ := identity_side_apply f q'
      obtain ⟨b1, b2⟩ := identity_side_apply f q
      refine Prod.ext (Subtype.ext (b1.trans ?_)) (Subtype.ext (b2.trans (e2.trans a2.symm)))
      rw [(seamLeft_apply f m _).1, a1, a2]
      have hm := q.2.1
      rw [e0, e1] at hm
      exact space_ext (by simpa [e0] using (leftMix_eq_side hm
        ((le_max_left _ _).trans q'.2.1.le) (e2 ▸ hz)).symm) (by simp [e1]) (by simp)
    · show _ = Jf _
      rw [hs₂ q q' e0 e1 e2, hJj, hside]
      have hv : ((q' : Space) - vertical) ∈ V :=
        hside q' ▸ (φ (cap.side q')).2
      have hz' := abs_le.1 q'.2.2
      have hb : |((q' : Space) - vertical) 0| = 1 ∨ |((q' : Space) - vertical) 1| = 1 := by
        rcases max_choice |(q' : Space) 0| |(q' : Space) 1| with e | e
        · exact Or.inl (by simpa [vertical] using e.symm.trans q'.2.1)
        · exact Or.inr (by simpa [vertical] using e.symm.trans q'.2.1)
      rw [hGb _ hv (by simp [vertical]; linarith) (Or.inr hb), sub_add_cancel]
      refine congrArg j ?_
      obtain ⟨b1, b2⟩ := identity_side_apply f q
      obtain ⟨a1, a2⟩ := seamRight_apply f m (q := (q' : Space))
        ((le_max_left _ _).trans q'.2.1.le) ((le_max_right _ _).trans q'.2.1.le) q'.2.2
      refine Prod.ext (Subtype.ext (b1.trans ?_)) (Subtype.ext (b2.trans (e2.trans a2.symm)))
      rw [a1]
      have hm := q.2.1
      rw [e0, e1] at hm
      exact space_ext (by simpa [e0, rightMix] using (rightMix_eq_side hm
        ((le_max_left _ _).trans q'.2.1.le) (e2 ▸ hz)).symm) (by simp [e1]) (by simp)
  · rcases hcovN.symm.subset (mem_univ a₀) with ⟨a, rfl⟩ | ⟨b, rfl⟩
    · exact hleft a (hJi a ▸ hm')
    · have hm2 : G (coord b) ∈ range X.param := hJj b ▸ hm'
      have hv : coord b ∈ V := (φ b).2
      by_cases hbd : coord b 2 ≤ 0 ∧ (coord b 2 = -2 ∨ |coord b 0| = 1 ∨ |coord b 1| = 1)
      · obtain ⟨c0, c1, c2⟩ := hcube _ hv hbd.1
        rcases hbd.2 with h | h
        · let x : standardSurface 0 := ⟨!₂[coord b 0, coord b 1, 0], by simpa using (hV _ hv).1,
            by simpa using (hV _ hv).2.1, by simp, Or.inl ⟨by simp, fun l => l.elim0⟩⟩
          refine Or.inl ⟨sumRight f 0 x, (hb₂ x).trans (congrArg jN ?_)⟩
          refine φ.injective (Subtype.ext ((hbot x).trans ?_))
          exact space_ext (by simp [x, coord, vertical]) (by simp [x, coord, vertical])
            (by simp [x, vertical]; linarith)
        · have hmax : max |(coord b + vertical) 0| |(coord b + vertical) 1| = 1 := by
            refine le_antisymm (max_le c0 c1) ?_
            rcases h with h | h
            · exact le_max_of_le_left (by simpa [vertical] using h.ge)
            · exact le_max_of_le_right (by simpa [vertical] using h.ge)
          let qb : sideFaces := ⟨coord b + vertical, hmax, c2⟩
          have hbq : b = cap.side qb := φ.injective (Subtype.ext
            ((add_sub_cancel_right (coord b) vertical).symm.trans (hside qb).symm))
          by_cases hp : max |sideRightCoord f f m 0 ((qb : Space) 0) ((qb : Space) 2)|
              |(qb : Space) 1| = 1
          · refine Or.inr ⟨⟨!₂[sideRightCoord f f m 0 ((qb : Space) 0) ((qb : Space) 2),
              (qb : Space) 1, (qb : Space) 2], by simpa using hp, by simpa using qb.2.2⟩, ?_⟩
            rw [hbq]
            exact hs₂ _ qb (by simp) (by simp) (by simp)
          · -- on the seam
            have hx : (qb : Space) 0 = -1 := by
              rcases max_choice |(qb : Space) 0| |(qb : Space) 1| with e | e
              · rcases (abs_eq zero_le_one).1 (e.symm.trans qb.2.1) with hs | hs
                · refine absurd (le_antisymm (max_le (abs_sideRightCoord_le c0 c2) c1) ?_) hp
                  rw [hs, sideRightCoord_one, abs_one]
                  exact le_max_left _ _
                · exact hs
              · exact absurd (le_antisymm (max_le (abs_sideRightCoord_le c0 c2) c1)
                  (le_max_of_le_right (e.symm.trans qb.2.1).ge)) hp
            have hl : qb = leftFace ⟨(qb : Space) 1, abs_le.1 c1⟩ ⟨(qb : Space) 2, abs_le.1 c2⟩ :=
              Subtype.ext (space_ext (by simp [hx, leftFace]) (by simp [leftFace])
                (by simp [leftFace]))
            rw [hbq, hl] at hm2 ⊢
            rw [hface] at hm2
            have := hleft _ hm2
            rwa [(hmN _ _).2 ⟨_, _, rfl, rfl⟩] at this
      · exact absurd hm2 (hGo _ hv hbd).1
  · show Jf _ = _
    rw [hJj]
    simp only [coord, Homeomorph.apply_symm_apply]

end FiniteTypeFoundations

end
