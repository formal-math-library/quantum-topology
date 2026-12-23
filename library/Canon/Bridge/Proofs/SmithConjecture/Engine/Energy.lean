/-
The energy of the places of the points of a pattern and its first variation.
-/
import Canon.Bridge.Proofs.SmithConjecture.Engine.Location
import Canon.Other.Proofs.Lemmas.Combinatorics.NormalPattern.Count
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Topology.MetricSpace.Pseudo.Real

/-!
# The energy of a placed pattern

The energy of places for the points of a pattern is the total length of the arcs, drawn straight
in equilateral triangles, plus a barrier at each point that blows up at the ends of its edge. Its
first variation at a point is the derivative of the barrier less the cosines of the angles of the
arcs there with the edge, and these cosines are ordered as the points are.

## Main definitions

* `SmithConjecture.Engine.barrier`, `SmithConjecture.Engine.energy`: the energy.
* `SmithConjecture.Engine.tangent`, `SmithConjecture.Engine.gradient`: its first variation.

## Main results

* `SmithConjecture.Engine.energy_add_le`: the energy lies below its linear part up to a square.
* `SmithConjecture.Engine.tangent_le_tangent`: the order of the angles at a common place.
-/

open Finset Filter Topology

noncomputable section

namespace SmithConjecture.Engine

open Canon Canon.TetraComplex

/-- The barrier of a place on an edge. -/
def barrier (t : ℝ) : ℝ := 1 / t + 1 / (1 - t)

/-- The derivative of the barrier. -/
def barrierDeriv (t : ℝ) : ℝ := 1 / (1 - t) ^ 2 - 1 / t ^ 2

/-- A reciprocal lies below its tangent up to a square. -/
theorem one_div_add_le {t h : ℝ} (ht : 0 < t) (hh : |h| ≤ t / 2) :
    1 / (t + h) ≤ 1 / t - h / t ^ 2 + 2 * h ^ 2 / t ^ 3 := by
  have hlow : t / 2 ≤ t + h := by linarith [(abs_le.1 hh).1]
  have hpos : 0 < t + h := by linarith
  have e : 1 / (t + h) = 1 / t - h / t ^ 2 + h ^ 2 / (t ^ 2 * (t + h)) := by
    field_simp
    ring
  have le : h ^ 2 / (t ^ 2 * (t + h)) ≤ h ^ 2 / (t ^ 2 * (t / 2)) := by gcongr
  have e' : h ^ 2 / (t ^ 2 * (t / 2)) = 2 * h ^ 2 / t ^ 3 := by field_simp
  linarith

/-- The barrier lies below its tangent up to a square. -/
theorem barrier_add_le {t h : ℝ} (ht : 0 < t) (ht' : t < 1) (h₁ : |h| ≤ t / 2)
    (h₂ : |h| ≤ (1 - t) / 2) :
    barrier (t + h) ≤
      barrier t + h * barrierDeriv t + h ^ 2 * (2 / t ^ 3 + 2 / (1 - t) ^ 3) := by
  have a := one_div_add_le ht h₁
  have b := one_div_add_le (sub_pos.2 ht') (h := -h) (by rwa [abs_neg])
  have eq : barrier t + h * barrierDeriv t + h ^ 2 * (2 / t ^ 3 + 2 / (1 - t) ^ 3) =
      (1 / t - h / t ^ 2 + 2 * h ^ 2 / t ^ 3) +
        (1 / (1 - t) - -h / (1 - t) ^ 2 + 2 * (-h) ^ 2 / (1 - t) ^ 3) := by
    rw [barrier, barrierDeriv]
    ring
  rw [eq, barrier, show 1 - (t + h) = 1 - t + -h by ring]
  exact add_le_add a b

variable {V : Type*} [LinearOrder V] {K : TetraComplex V} {P : K.Pattern}
  {u : Finset V × ℤ → ℝ} {F : Finset V} {x z : Finset V × ℤ}

/-- The length of the straight arc between two points in a triangle. -/
def chordAt (u : Finset V × ℤ → ℝ) (F : Finset V) (x z : Finset V × ℤ) : ℝ :=
  chordLength F (location x.1 (u x)) (location z.1 (u z))

/-- The energy: the lengths of the arcs and the barriers of the points. -/
def energy (P : K.Pattern) (u : Finset V × ℤ → ℝ) : ℝ :=
  (∑ q ∈ P.incidences, chordAt u q.1 q.2 (P.partner q.1 q.2)) / 2 + ∑ x ∈ P.pts, barrier (u x)

/-- The cosine of the angle at `x` between its edge and the straight arc to `z`. -/
def tangent (u : Finset V × ℤ → ℝ) (F : Finset V) (x z : Finset V × ℤ) : ℝ :=
  (∑ v ∈ F, (location z.1 (u z) v - location x.1 (u x) v) * dir x.1 v) / (2 * chordAt u F x z)

/-- The first variation of the energy at a point. -/
def gradient (P : K.Pattern) (u : Finset V × ℤ → ℝ) (x : Finset V × ℤ) : ℝ :=
  barrierDeriv (u x) - ∑ F ∈ K.trianglesAt x.1, tangent u F x (P.partner F x)

/-- A length is symmetric. -/
theorem chordAt_comm (u : Finset V × ℤ → ℝ) (F : Finset V) (x z : Finset V × ℤ) :
    chordAt u F x z = chordAt u F z x :=
  chordLength_comm _ _ _

/-- The lengths depend only on the places of their ends. -/
theorem chordAt_congr {u' : Finset V × ℤ → ℝ} (hx : u x = u' x) (hz : u z = u' z) :
    chordAt u F x z = chordAt u' F x z := by
  rw [chordAt, chordAt, hx, hz]

/-- An arc of a reduced pattern has positive length. -/
theorem chordAt_pos (hR : HasNoReturn P) (hu : IsWeakPlacing P u) (hi : P.IsIncidence F x) :
    0 < chordAt u F x (P.partner F x) := by
  obtain ⟨v, hv, hv'⟩ : ∃ v ∈ x.1, v ∉ (P.partner F x).1 := not_subset.1 fun h =>
    hR.partner_fst_ne hi (Finset.eq_of_subset_of_card_le h (by
      rw [P.card_fst hi.partner.2.1, P.card_fst hi.2.1])).symm
  refine Real.sqrt_pos.2 (div_pos (lt_of_lt_of_le ?_
    (Finset.single_le_sum (fun w _ => sq_nonneg _) (hi.2.2 hv))) two_pos)
  rw [location_of_notMem _ hv', sub_zero]
  refine sq_pos_of_ne_zero ?_
  have := hu.pos x hi.2.1
  have := hu.lt_one x hi.2.1
  rw [location, if_pos hv]
  split_ifs <;> linarith

/-- An incidence is a point with a triangle at its edge. -/
theorem sum_incidences {M : Type*} [AddCommMonoid M] (g : Finset V → Finset V × ℤ → M) :
    ∑ q ∈ P.incidences, g q.1 q.2 = ∑ x ∈ P.pts, ∑ F ∈ K.trianglesAt x.1, g F x := by
  rw [Pattern.incidences, Finset.sum_filter, Finset.sum_product_right]
  exact Finset.sum_congr rfl fun x _ => (Finset.sum_filter _ _).symm

/-- The two ends of the arcs can be exchanged in a sum over the incidences. -/
theorem sum_incidences_partner {M : Type*} [AddCommMonoid M]
    (g : Finset V → Finset V × ℤ → M) :
    ∑ q ∈ P.incidences, g q.1 (P.partner q.1 q.2) = ∑ q ∈ P.incidences, g q.1 q.2 := by
  have hmem : ∀ q ∈ P.incidences, (q.1, P.partner q.1 q.2) ∈ P.incidences := fun q hq =>
    Pattern.mem_incidences.2 (Pattern.mem_incidences.1 hq).partner
  exact Finset.sum_nbij' (fun q => (q.1, P.partner q.1 q.2)) (fun q => (q.1, P.partner q.1 q.2))
    hmem hmem (fun q hq => Prod.ext rfl (Pattern.mem_incidences.1 hq).partner_partner)
    (fun q hq => Prod.ext rfl (Pattern.mem_incidences.1 hq).partner_partner) fun q _ => rfl

/-- The length of a chord lies below its linear part up to a square. -/
theorem chordAt_add_le (c : Finset V × ℤ → ℝ) (h : 0 < chordAt u F x z) :
    ∃ B, ∀ η : ℝ, chordAt (fun p => u p + η * c p) F x z ≤
      chordAt u F x z + η * (-(c x * tangent u F x z) - c z * tangent u F z x) + η ^ 2 * B := by
  set X := location x.1 (u x)
  set Z := location z.1 (u z)
  set w := fun v => c x * dir x.1 v - c z * dir z.1 v
  refine ⟨(∑ v ∈ F, w v ^ 2) / 2 / (2 * chordAt u F x z), fun η => ?_⟩
  have hl : chordAt u F x z ^ 2 = (∑ v ∈ F, (X v - Z v) ^ 2) / 2 :=
    Real.sq_sqrt (div_nonneg (Finset.sum_nonneg fun v _ => sq_nonneg _) two_pos.le)
  have hnew : chordAt (fun p => u p + η * c p) F x z = √(chordAt u F x z ^ 2 +
      (η * ∑ v ∈ F, (X v - Z v) * w v + η ^ 2 * ((∑ v ∈ F, w v ^ 2) / 2))) := by
    rw [hl, chordAt, chordLength]
    simp only [Finset.mul_sum, Finset.sum_div, ← Finset.sum_add_distrib]
    congr 1
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [location_add, location_add]
    simp only [X, Z, w]
    ring
  have hlin : (∑ v ∈ F, (X v - Z v) * w v) / (2 * chordAt u F x z) =
      -(c x * tangent u F x z) - c z * tangent u F z x := by
    rw [tangent, tangent, chordAt_comm u F z x, ← mul_div_assoc, ← mul_div_assoc, ← neg_div,
      ← sub_div, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_neg_distrib,
      ← Finset.sum_sub_distrib]
    congr 1
    refine Finset.sum_congr rfl fun v _ => ?_
    simp only [X, Z, w]
    ring
  rw [hnew]
  refine (sqrt_le_tangent h ?_).trans_eq ?_
  · rw [hl]
    simp only [Finset.mul_sum, Finset.sum_div, ← Finset.sum_add_distrib]
    refine Finset.sum_nonneg fun v _ => ?_
    nlinarith [sq_nonneg (X v - Z v + η * w v)]
  · rw [← hlin]
    ring

/-- **The first variation**: the energy lies below its linear part up to a square. -/
theorem energy_add_le (hR : HasNoReturn P) (hu : IsWeakPlacing P u) (c : Finset V × ℤ → ℝ) :
    ∃ C, ∀ᶠ η in 𝓝 (0 : ℝ), energy P (fun p => u p + η * c p) ≤
      energy P u + η * ∑ x ∈ P.pts, c x * gradient P u x + η ^ 2 * C := by
  have hB : ∀ q : Finset V × (Finset V × ℤ), ∃ B, q ∈ P.incidences → ∀ η : ℝ,
      chordAt (fun p => u p + η * c p) q.1 q.2 (P.partner q.1 q.2) ≤
        chordAt u q.1 q.2 (P.partner q.1 q.2) +
          η * (-(c q.2 * tangent u q.1 q.2 (P.partner q.1 q.2)) -
            c (P.partner q.1 q.2) * tangent u q.1 (P.partner q.1 q.2) q.2) + η ^ 2 * B := by
    intro q
    by_cases hq : q ∈ P.incidences
    · obtain ⟨B, hB⟩ := chordAt_add_le c (chordAt_pos hR hu (Pattern.mem_incidences.1 hq))
      exact ⟨B, fun _ => hB⟩
    · exact ⟨0, fun h => absurd h hq⟩
  choose B hB using hB
  refine ⟨(∑ q ∈ P.incidences, B q) / 2 +
    ∑ x ∈ P.pts, c x ^ 2 * (2 / u x ^ 3 + 2 / (1 - u x) ^ 3), ?_⟩
  have hsmall : ∀ᶠ η in 𝓝 (0 : ℝ), ∀ x ∈ P.pts,
      |η * c x| ≤ u x / 2 ∧ |η * c x| ≤ (1 - u x) / 2 := by
    rw [Filter.eventually_all_finset]
    intro x hx
    have ht : Tendsto (fun η : ℝ => |η * c x|) (𝓝 0) (𝓝 0) := by
      simpa using ((continuous_id.mul continuous_const).abs.tendsto (0 : ℝ) :
        Tendsto (fun η : ℝ => |η * c x|) (𝓝 0) (𝓝 |0 * c x|))
    exact (ht.eventually_le_const (half_pos (hu.pos x hx))).and
      (ht.eventually_le_const (half_pos (sub_pos.2 (hu.lt_one x hx))))
  filter_upwards [hsmall] with η hη
  have hb := Finset.sum_le_sum fun x hx => barrier_add_le (hu.pos x hx) (hu.lt_one x hx)
    (hη x hx).1 (hη x hx).2
  have hc := Finset.sum_le_sum fun q hq => hB q hq η
  have hlin : ∑ q ∈ P.incidences, c (P.partner q.1 q.2) *
      tangent u q.1 (P.partner q.1 q.2) q.2 =
        ∑ q ∈ P.incidences, c q.2 * tangent u q.1 q.2 (P.partner q.1 q.2) := by
    rw [← sum_incidences_partner fun F x => c x * tangent u F x (P.partner F x)]
    exact Finset.sum_congr rfl fun q hq => by
      rw [(Pattern.mem_incidences.1 hq).partner_partner]
  have hT : ∑ q ∈ P.incidences, c q.2 * tangent u q.1 q.2 (P.partner q.1 q.2) =
      ∑ x ∈ P.pts, c x * ∑ F ∈ K.trianglesAt x.1, tangent u F x (P.partner F x) := by
    rw [sum_incidences fun F x => c x * tangent u F x (P.partner F x)]
    simp only [Finset.mul_sum]
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_neg_distrib, mul_sub,
    ← Finset.mul_sum, mul_neg, hlin, hT] at hc
  have hsq : ∑ x ∈ P.pts, (η * c x) ^ 2 * (2 / u x ^ 3 + 2 / (1 - u x) ^ 3) =
      η ^ 2 * ∑ x ∈ P.pts, c x ^ 2 * (2 / u x ^ 3 + 2 / (1 - u x) ^ 3) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun x _ => by ring
  have hd : ∑ x ∈ P.pts, η * c x * barrierDeriv (u x) =
      η * ∑ x ∈ P.pts, c x * barrierDeriv (u x) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun x _ => by ring
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, hsq, hd] at hb
  simp only [energy, gradient, mul_sub, Finset.sum_sub_distrib]
  linarith

/-- The coordinates of a point on a side add up to one. -/
theorem location_sum {lo hi r : V} (h₁ : lo ≠ hi) (h₂ : r ≠ lo) (h₃ : r ≠ hi) {f : Finset V}
    (hf : f ⊆ {lo, hi, r}) (hf2 : f.card = 2) (t : ℝ) :
    location f t lo + location f t hi + location f t r = 1 := by
  have e := fun {a b : V} (h : a ≠ b) => location_add_location h t
  rcases (Pattern.subset_three_iff h₁ h₂.symm h₃.symm hf2).1 hf with rfl | rfl | rfl
  · rw [location_of_notMem (v := r) t (by simp [h₂, h₃]), e h₁, add_zero]
  · rw [location_of_notMem (v := lo) t (by simp [h₁, h₂.symm]), zero_add, e h₃.symm]
  · rw [location_of_notMem (v := hi) t (by simp [h₁.symm, h₃.symm]), add_zero, e h₂.symm]

/-- In the plane of a triangle seen from the edge of `x`, the first variation of the length is
the cosine of the slope. -/
theorem tangent_eq_cosine {lo hi r : V} (h₁ : lo < hi) (h₂ : r ≠ lo) (h₃ : r ≠ hi)
    (hx : x.1 = {lo, hi}) (hz : z.1 ⊆ {lo, hi, r}) (hz2 : z.1.card = 2) (hne : z.1 ≠ {lo, hi})
    (h0 : 0 < u z) (h1 : u z < 1) :
    tangent u {lo, hi, r} x z = cosine (slope (u x) (abscissa hi r (location z.1 (u z)))
      (location z.1 (u z) r)) := by
  have hs := isSidePoint_location h₁.ne h₂ h₃ hz hz2 hne h0 h1
  have e := location_sum h₁.ne h₂ h₃ hz hz2 (u z)
  have hxr : location x.1 (u x) r = 0 := location_of_notMem _ (by simp [hx, h₂, h₃])
  have hxh : location x.1 (u x) hi = u x := by rw [hx, location_upper h₁]
  have hxl : location x.1 (u x) lo = 1 - u x := by rw [hx, location_lower h₁]
  have dl : dir x.1 lo = -1 := by simp [dir, hx, h₁.le]
  have dh : dir x.1 hi = 1 := by simp [dir, hx, h₁.not_ge]
  have dr : dir x.1 r = 0 := by simp [dir, hx, h₂, h₃]
  have hn : ∑ v ∈ ({lo, hi, r} : Finset V),
      (location z.1 (u z) v - location x.1 (u x) v) * dir x.1 v =
        2 * (abscissa hi r (location z.1 (u z)) - u x) := by
    rw [Finset.sum_insert (by simp [h₁.ne, h₂.symm]), Finset.sum_pair h₃.symm, hxr, hxh, hxl, dl,
      dh, dr, abscissa]
    linarith
  have hxs : location x.1 (u x) lo + location x.1 (u x) hi + location x.1 (u x) r = 1 := by
    rw [hxr, hxh, hxl]
    ring
  rw [tangent, hn, chordAt, chordLength_eq_plane h₁.ne h₂.symm h₃.symm hxs e,
    show abscissa hi r (location x.1 (u x)) = u x by rw [abscissa, hxh, hxr]; ring, hxr, sub_zero,
    mul_div_mul_left _ _ two_ne_zero]
  generalize abscissa hi r (location z.1 (u z)) = a
  have hy := hs.pos
  rw [cosine, slope, div_div, ← Real.sqrt_sq hy.le, ← Real.sqrt_mul (sq_nonneg _),
    Real.sqrt_sq hy.le]
  congr 2
  field_simp

/-- The height of a point tells its side and its place. -/
theorem eq_of_farHeight_eq {lo hi r : V} (h₁ : lo < hi) (h₂ : r ≠ lo) (h₃ : r ≠ hi)
    {f g : Finset V} (hf : f ⊆ {lo, hi, r}) (hf2 : f.card = 2) (hfn : f ≠ {lo, hi})
    (hg : g ⊆ {lo, hi, r}) (hg2 : g.card = 2) (hgn : g ≠ {lo, hi}) {s t : ℝ} (hs : 0 < s)
    (hs' : s < 1) (ht : 0 < t) (ht' : t < 1)
    (h : farHeight hi r (location f s) = farHeight hi r (location g t)) : f = g ∧ s = t := by
  have hfg : f = g := by
    rcases other_side h₁.ne h₂ h₃ hf hf2 hfn with rfl | rfl <;>
      rcases other_side h₁.ne h₂ h₃ hg hg2 hgn with rfl | rfl
    · rfl
    · have a := left_side h₁.ne h₂ h₃ hs hs'
      have b := right_side h₃ ht ht'
      linarith [a.2.1, a.2.2, b.2.1, b.2.2]
    · have a := left_side h₁.ne h₂ h₃ ht ht'
      have b := right_side h₃ hs hs'
      linarith [a.2.1, a.2.2, b.2.1, b.2.2]
    · rfl
  subst hfg
  refine ⟨rfl, ?_⟩
  by_cases hasc : Ascends {lo, hi, r} {lo, hi} f <;> rcases lt_trichotomy s t with hl | hl | hl
  · exact absurd h ((farHeight_lt_farHeight h₁ h₂ h₃ hf hf2 hfn hs hl ht').1 hasc).ne
  · exact hl
  · exact absurd h ((farHeight_lt_farHeight h₁ h₂ h₃ hf hf2 hfn ht hl hs').1 hasc).ne'
  · exact absurd h ((farHeight_lt_farHeight h₁ h₂ h₃ hf hf2 hfn hs hl ht').2 hasc).ne'
  · exact hl
  · exact absurd h ((farHeight_lt_farHeight h₁ h₂ h₃ hf hf2 hfn ht hl hs').2 hasc).ne

/-- **The order of angles**: of two points of an edge at one place, the higher has the greater
cosine in every triangle, with equality only if the arcs end at one place. -/
theorem tangent_le_tangent (hR : HasNoReturn P) (hu : IsWeakPlacing P u) {a b : Finset V × ℤ}
    (ha : P.IsIncidence F a) (hb : P.IsIncidence F b) (he : a.1 = b.1) (hlt : a.2 < b.2)
    (hut : u a = u b) :
    tangent u F a (P.partner F a) ≤ tangent u F b (P.partner F b) ∧
      (tangent u F a (P.partner F a) = tangent u F b (P.partner F b) →
        (P.partner F a).1 = (P.partner F b).1 ∧ u (P.partner F a) = u (P.partner F b)) := by
  obtain ⟨lo, hi, r, h₁, h₂, h₃, hae, rfl⟩ :=
    exists_edge_triangle (card_of_mem_triangles ha.1) ha.2.2 (P.card_fst ha.2.1)
  have hma := ha.partner.2.1
  have hmb := hb.partner.2.1
  have hna : (P.partner {lo, hi, r} a).1 ≠ {lo, hi} := hae ▸ hR.partner_fst_ne ha
  have hnb : (P.partner {lo, hi, r} b).1 ≠ {lo, hi} :=
    (he.symm.trans hae) ▸ hR.partner_fst_ne hb
  have sa := isSidePoint_location h₁.ne h₂ h₃ ha.partner.2.2 (P.card_fst hma) hna
    (hu.pos _ hma) (hu.lt_one _ hma)
  have sb := isSidePoint_location h₁.ne h₂ h₃ hb.partner.2.2 (P.card_fst hmb) hnb
    (hu.pos _ hmb) (hu.lt_one _ hmb)
  have t₀ := hu.pos a ha.2.1
  have t₁ := hu.lt_one a ha.2.1
  rw [tangent_eq_cosine h₁ h₂ h₃ hae ha.partner.2.2 (P.card_fst hma) hna (hu.pos _ hma)
      (hu.lt_one _ hma),
    tangent_eq_cosine h₁ h₂ h₃ (he.symm.trans hae) hb.partner.2.2 (P.card_fst hmb) hnb
      (hu.pos _ hmb) (hu.lt_one _ hmb), ← hut]
  refine ⟨cosine_strictMono.monotone ((slope_le_slope_iff t₀ t₁ sa sb).2
    (farHeight_le_of_lt hR hu h₁ h₂ h₃ ha hb hae (he.symm.trans hae) hlt)), fun h => ?_⟩
  obtain ⟨e₁, e₂⟩ := eq_of_slope_eq t₀ t₁ sa sb (cosine_strictMono.injective h)
  exact eq_of_farHeight_eq h₁ h₂ h₃ ha.partner.2.2 (P.card_fst hma) hna hb.partner.2.2
    (P.card_fst hmb) hnb (hu.pos _ hma) (hu.lt_one _ hma) (hu.pos _ hmb) (hu.lt_one _ hmb)
    (by rw [farHeight, farHeight, e₁, e₂])

end SmithConjecture.Engine
