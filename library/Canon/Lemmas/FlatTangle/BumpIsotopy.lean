/-
Two strands with a bump: distinct flat tangles in one connected component of the space of flat
tangles.
-/
import Canon.Topology.Knot.Khovanov.TemperleyLieb.Flat
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# A path of flat tangles

Two vertical strands, both pushed to the right by a smooth bump whose height is controlled by a
parameter `lam ≥ 1`, form a flat `(1, 1)`-tangle without circles.  Changing the parameter moves
the bump along the strands, so these tangles lie in one connected component of the space of flat
`(1, 1)`-tangles, while tangles with different parameters are different subsets of the plane.

## Main definitions

* `FlatTangle.bumpedStrandsEmbedding lam hlam`: the parametrised flat tangle.
* `FlatTangle.bumpedStrands lam hlam`: its picture, a point of the space of flat tangles.

## Main statements

* `FlatTangle.bumpedStrands_mem_connectedComponent`: any two of these tangles lie in one
  connected component.
* `FlatTangle.bumpedStrands_one_ne_two`: the tangles with parameters `1` and `2` are different.
-/

open Set Topology
open scoped ContDiff

namespace FlatTangle

/-- A smooth bump: `0` for `u ≤ 1/8` and for `1/2 ≤ u`, and `1` at `u = 1/4`. -/
noncomputable def strandBump (u : ℝ) : ℝ :=
  Real.smoothTransition (8 * u - 1) * (1 - Real.smoothTransition (8 * u - 3))

/-- The bump vanishes up to `1/8`. -/
theorem strandBump_of_le {u : ℝ} (h : u ≤ 1 / 8) : strandBump u = 0 := by
  rw [strandBump, Real.smoothTransition.zero_of_nonpos (by linarith), zero_mul]

/-- The bump vanishes from `1/2` on. -/
theorem strandBump_of_ge {u : ℝ} (h : 1 / 2 ≤ u) : strandBump u = 0 := by
  rw [strandBump, Real.smoothTransition.one_of_one_le (x := 8 * u - 3) (by linarith), sub_self,
    mul_zero]

/-- The bump has height `1` at `1/4`. -/
theorem strandBump_quarter : strandBump (1 / 4) = 1 := by
  rw [strandBump, Real.smoothTransition.one_of_one_le (by norm_num),
    Real.smoothTransition.zero_of_nonpos (by norm_num)]
  norm_num

/-- The bump is smooth. -/
theorem contDiff_strandBump : ContDiff ℝ ∞ strandBump :=
  (Real.smoothTransition.contDiff.comp ((contDiff_const.mul contDiff_id).sub contDiff_const)).mul
    (contDiff_const.sub
      (Real.smoothTransition.contDiff.comp ((contDiff_const.mul contDiff_id).sub contDiff_const)))

/-- Two strands from `(1, 0)` to `(1, 1)` and from `(2, 0)` to `(2, 1)`, both pushed to the right
by `strandBump (lam * s) / 2` at height `s`, as a parametrised flat `(1, 1)`-tangle with two arcs
and no loop. -/
noncomputable def bumpedStrandsEmbedding (lam : ℝ) (hlam : 1 ≤ lam) : FlatTangleEmbedding 1 1 where
  nA := 2
  nL := 0
  arc i s := (((i : ℕ) : ℝ) + 1 + strandBump (lam * s) / 2, s)
  loop j := j.elim0
  smooth_arc i := (contDiff_const.add
    ((contDiff_strandBump.comp (contDiff_const.mul contDiff_id)).div_const 2)).prodMk contDiff_id
  smooth_loop j := j.elim0
  periodic j := j.elim0
  immersion_arc _ s _ := Or.inr (by simp)
  immersion_loop j := j.elim0
  arc_inj i i' s _ s' _ h := by
    have h2 : s = s' := congrArg Prod.snd h
    subst h2
    have h1 : ((i : ℕ) : ℝ) + 1 + strandBump (lam * s) / 2 =
        ((i' : ℕ) : ℝ) + 1 + strandBump (lam * s) / 2 := congrArg Prod.fst h
    have h3 : ((i : ℕ) : ℝ) = ((i' : ℕ) : ℝ) := by linarith
    exact ⟨Fin.ext (Nat.cast_injective h3), rfl⟩
  loop_inj j := j.elim0
  arc_ne_loop _ j := j.elim0
  arc_mem _ _ hs := hs
  loop_mem j := j.elim0
  ends x := by
    have h0 : strandBump 0 = 0 := strandBump_of_le (by norm_num)
    have h1 : strandBump lam = 0 := strandBump_of_ge (by linarith)
    constructor
    · rintro ⟨k, ⟨hk, rfl⟩ | ⟨hk, rfl⟩⟩
      · exact ⟨⟨k, hk⟩, Or.inl (by simp [h0])⟩
      · exact ⟨⟨k, hk⟩, Or.inr (by simp [h1])⟩
    · rintro ⟨i, rfl | rfl⟩
      · exact ⟨i, Or.inl ⟨i.2, by simp [h0]⟩⟩
      · exact ⟨i, Or.inr ⟨i.2, by simp [h1]⟩⟩
  vertical i := by
    have hpos : 0 < lam := by linarith
    refine ⟨1 / (8 * lam), by positivity, fun s hs => ?_⟩
    have hs1 : lam * s ≤ 1 / 8 := by
      have := mul_le_mul_of_nonneg_left hs.2 hpos.le
      rwa [show lam * (1 / (8 * lam)) = 1 / 8 by field_simp] at this
    have hs8 : s ≤ 1 / 8 := by
      refine hs.2.trans ?_
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      linarith
    have hs2 : 1 / 2 ≤ lam * (1 - s) := by nlinarith
    have h0 : strandBump (lam * 0) = 0 := strandBump_of_le (by norm_num)
    have h1 : strandBump (lam * 1) = 0 := strandBump_of_ge (by linarith)
    simp only [strandBump_of_le hs1, strandBump_of_ge hs2, h0, h1, and_self]

/-- The parametrised tangle of two bumped strands has no loop. -/
theorem bumpedStrandsEmbedding_nL (lam : ℝ) (hlam : 1 ≤ lam) :
    (bumpedStrandsEmbedding lam hlam).nL = 0 :=
  rfl

/-- The flat `(1, 1)`-tangle of two bumped strands, a point of the space of flat tangles. -/
noncomputable def bumpedStrands (lam : ℝ) (hlam : 1 ≤ lam) : FlatTangle 1 1 :=
  ⟨(bumpedStrandsEmbedding lam hlam).image, bumpedStrandsEmbedding lam hlam, rfl⟩

/-- The picture of two bumped strands: the points `(1 + strandBump (lam * s) / 2, s)` and
`(2 + strandBump (lam * s) / 2, s)` with `0 ≤ s ≤ 1`. -/
theorem mem_carrier_bumpedStrands (lam : ℝ) (hlam : 1 ≤ lam) (x : ℝ × ℝ) :
    x ∈ (bumpedStrands lam hlam).carrier ↔ x.2 ∈ Icc (0 : ℝ) 1 ∧
      (x.1 = 1 + strandBump (lam * x.2) / 2 ∨ x.1 = 2 + strandBump (lam * x.2) / 2) := by
  have h : (⋃ j : Fin (bumpedStrandsEmbedding lam hlam).nL,
      range ((bumpedStrandsEmbedding lam hlam).loop j)) = ∅ := iUnion_eq_empty.2 fun j => j.elim0
  show x ∈ (bumpedStrandsEmbedding lam hlam).image ↔ _
  rw [FlatTangleEmbedding.image, h, union_empty]
  constructor
  · intro hx
    obtain ⟨i, s, hs, rfl⟩ := mem_iUnion.1 hx
    refine ⟨hs, ?_⟩
    have hi : (i : ℕ) = 0 ∨ (i : ℕ) = 1 := by
      have : (i : ℕ) < 2 := i.2
      omega
    rcases hi with hi | hi
    · left
      show ((i : ℕ) : ℝ) + 1 + strandBump (lam * s) / 2 = 1 + strandBump (lam * s) / 2
      rw [hi]
      norm_num
    · right
      show ((i : ℕ) : ℝ) + 1 + strandBump (lam * s) / 2 = 2 + strandBump (lam * s) / 2
      rw [hi]
      norm_num
  · rintro ⟨hs, h1 | h1⟩
    · refine mem_iUnion.2 ⟨(⟨0, by norm_num⟩ : Fin 2), x.2, hs, Prod.ext ?_ rfl⟩
      show ((0 : ℕ) : ℝ) + 1 + strandBump (lam * x.2) / 2 = x.1
      rw [h1]
      norm_num
    · refine mem_iUnion.2 ⟨(⟨1, by norm_num⟩ : Fin 2), x.2, hs, Prod.ext ?_ rfl⟩
      show ((1 : ℕ) : ℝ) + 1 + strandBump (lam * x.2) / 2 = x.1
      rw [h1]
      norm_num

/-- The bumped strands with parameters `1` and `2` are different flat tangles: at height `1/4`
the first passes through `(3/2, 1/4)` and the second does not. -/
theorem bumpedStrands_one_ne_two : bumpedStrands 1 le_rfl ≠ bumpedStrands 2 one_le_two := by
  intro h
  have h1 : ((3 / 2 : ℝ), (1 / 4 : ℝ)) ∈ (bumpedStrands 1 le_rfl).carrier := by
    rw [mem_carrier_bumpedStrands]
    refine ⟨⟨by norm_num, by norm_num⟩, Or.inl ?_⟩
    show (3 / 2 : ℝ) = 1 + strandBump (1 * (1 / 4)) / 2
    rw [one_mul, strandBump_quarter]
    norm_num
  rw [h, mem_carrier_bumpedStrands] at h1
  obtain ⟨-, h3 | h3⟩ := h1
  · have h4 : (3 / 2 : ℝ) = 1 + strandBump (2 * (1 / 4)) / 2 := h3
    rw [strandBump_of_ge (by norm_num)] at h4
    norm_num at h4
  · have h4 : (3 / 2 : ℝ) = 2 + strandBump (2 * (1 / 4)) / 2 := h3
    rw [strandBump_of_ge (by norm_num)] at h4
    norm_num at h4

/-- The parametrised tangles of bumped strands depend continuously on the parameter. -/
theorem continuous_bumpedStrandsEmbedding :
    Continuous fun l : Ici (1 : ℝ) => bumpedStrandsEmbedding l.1 l.2 := by
  refine continuous_induced_rng.2 ?_
  have hG : Continuous fun l : Ici (1 : ℝ) =>
      (((fun i => ⟨fun s : unitInterval => (bumpedStrandsEmbedding l.1 l.2).arc i s,
          ((bumpedStrandsEmbedding l.1 l.2).smooth_arc i).continuous.comp continuous_subtype_val⟩),
        (fun j => ⟨fun s : unitInterval => (bumpedStrandsEmbedding l.1 l.2).loop j s,
          ((bumpedStrandsEmbedding l.1 l.2).smooth_loop j).continuous.comp
            continuous_subtype_val⟩)) :
        (Fin 2 → C(unitInterval, ℝ × ℝ)) × (Fin 0 → C(unitInterval, ℝ × ℝ))) := by
    refine Continuous.prodMk (continuous_pi fun i => ?_) (continuous_pi fun j => j.elim0)
    refine ContinuousMap.continuous_of_continuous_uncurry _ ?_
    have hb : Continuous strandBump := contDiff_strandBump.continuous
    show Continuous fun q : Ici (1 : ℝ) × unitInterval =>
      (((i : ℕ) : ℝ) + 1 + strandBump (q.1.1 * q.2) / 2, (q.2 : ℝ))
    fun_prop
  exact (continuous_sigmaMk (σ := fun k : ℕ × ℕ =>
    (Fin k.1 → C(unitInterval, ℝ × ℝ)) × (Fin k.2 → C(unitInterval, ℝ × ℝ))) (i := (2, 0))).comp hG

/-- Any two of the tangles of bumped strands lie in one connected component of the space of flat
`(1, 1)`-tangles: the parameter gives a path between them. -/
theorem bumpedStrands_mem_connectedComponent {lam lam' : ℝ} (hlam : 1 ≤ lam) (hlam' : 1 ≤ lam') :
    bumpedStrands lam' hlam' ∈ connectedComponent (bumpedStrands lam hlam) := by
  have hc : Continuous fun l : Ici (1 : ℝ) => bumpedStrands l.1 l.2 :=
    (continuous_coinduced_rng (f := fun p : FlatTangleEmbedding 1 1 =>
      (⟨p.image, p, rfl⟩ : FlatTangle 1 1))).comp continuous_bumpedStrandsEmbedding
  have : PreconnectedSpace (Ici (1 : ℝ)) := Subtype.preconnectedSpace isPreconnected_Ici
  exact (isPreconnected_range hc).subset_connectedComponent ⟨⟨lam, hlam⟩, rfl⟩
    ⟨⟨lam', hlam'⟩, rfl⟩

end FlatTangle
