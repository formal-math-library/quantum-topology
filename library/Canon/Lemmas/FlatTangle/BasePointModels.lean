/-
Models for the base points of the spaces of flat tangles: an isotopy from two straight strands to
two strands with a bump, and systems of representatives of the circle-free components.
-/
import Canon.Lemmas.FlatTangle.CircleFreeExamples
import Canon.Lemmas.Topology.ComponentRepresentatives
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.Deriv.Add

/-!
# Models for the base points of flat tangles

* `FlatTangle.pushedTangle t`: the flat `(1, 1)`-tangle of two vertical strands pushed to the right
  by `t` times a bump in the lower half of the strip.  It depends continuously on `t`, so all these
  tangles lie in one connected component; the one at `t = 0` is symmetric under the flip, the one
  at `t = 1`, the bumped strands `FlatTangle.bumpedStrands 1`, is not.
* `FlatTangle.exists_representatives`: the circle-free components have systems of representatives
  for all pairs of indices, which may be asked to contain the flat tangle with a given
  circle-free picture; `FlatTangle.exists_representatives_with_roundCircle`: such a system
  together with the round circle still has exactly one point in every circle-free component.
-/

open Set Topology
open scoped ContDiff

namespace FlatTangle

/-! ### Two strands pushed by a bump -/

/-- Two strands from `(1, 0)` to `(1, 1)` and from `(2, 0)` to `(2, 1)`, both pushed to the right
by `t * strandBump s / 2` at the height `s`; the strandBump sits at heights between `1 / 8` and `1 / 2`. -/
noncomputable def pushedStrands (t : ℝ) : FlatTangleEmbedding 1 1 where
  nA := 2
  nL := 0
  arc i s := (((i : ℕ) : ℝ) + 1 + t * strandBump s / 2, s)
  loop j := j.elim0
  smooth_arc i := (contDiff_const.add
    ((contDiff_const.mul contDiff_strandBump).div_const 2)).prodMk contDiff_id
  smooth_loop j := j.elim0
  periodic j := j.elim0
  immersion_arc _ s _ := Or.inr (by simp)
  immersion_loop j := j.elim0
  arc_inj i i' s _ s' _ h := by
    have h2 : s = s' := congrArg Prod.snd h
    subst h2
    have h1 : ((i : ℕ) : ℝ) + 1 + t * strandBump s / 2 = ((i' : ℕ) : ℝ) + 1 + t * strandBump s / 2 :=
      congrArg Prod.fst h
    have h3 : ((i : ℕ) : ℝ) = ((i' : ℕ) : ℝ) := by linarith
    exact ⟨Fin.ext (Nat.cast_injective h3), rfl⟩
  loop_inj j := j.elim0
  arc_ne_loop _ j := j.elim0
  arc_mem _ _ hs := hs
  loop_mem j := j.elim0
  ends x := by
    have h0 : strandBump 0 = 0 := strandBump_of_le (by norm_num)
    have h1 : strandBump 1 = 0 := strandBump_of_ge (by norm_num)
    constructor
    · rintro ⟨k, ⟨hk, rfl⟩ | ⟨hk, rfl⟩⟩
      · exact ⟨⟨k, hk⟩, Or.inl (by simp [h0])⟩
      · exact ⟨⟨k, hk⟩, Or.inr (by simp [h1])⟩
    · rintro ⟨i, rfl | rfl⟩
      · exact ⟨i, Or.inl ⟨i.2, by simp [h0]⟩⟩
      · exact ⟨i, Or.inr ⟨i.2, by simp [h1]⟩⟩
  vertical i := by
    refine ⟨1 / 8, by norm_num, fun s hs => ?_⟩
    have h0 : strandBump 0 = 0 := strandBump_of_le (by norm_num)
    have h1 : strandBump 1 = 0 := strandBump_of_ge (by norm_num)
    have hs1 : strandBump s = 0 := strandBump_of_le hs.2
    have hs2 : strandBump (1 - s) = 0 := strandBump_of_ge (by linarith [hs.2])
    simp only [hs1, hs2, h0, h1, and_self]

/-- The flat `(1, 1)`-tangle of two strands pushed to the right by `t` times the bump. -/
noncomputable def pushedTangle (t : ℝ) : FlatTangle 1 1 :=
  ⟨(pushedStrands t).image, pushedStrands t, rfl⟩

/-- The points of the pushed strands: the height `s` lies between `0` and `1`, and the abscissa is
`1 + t * strandBump s / 2` or `2 + t * strandBump s / 2`. -/
theorem mem_carrier_pushedTangle {t : ℝ} {x : ℝ × ℝ} :
    x ∈ (pushedTangle t).carrier ↔ x.2 ∈ Icc (0 : ℝ) 1 ∧
      (x.1 = 1 + t * strandBump x.2 / 2 ∨ x.1 = 2 + t * strandBump x.2 / 2) := by
  have h : (⋃ j : Fin (pushedStrands t).nL, range ((pushedStrands t).loop j)) = ∅ :=
    iUnion_eq_empty.2 fun j => j.elim0
  show x ∈ (pushedStrands t).image ↔ _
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
      show ((i : ℕ) : ℝ) + 1 + t * strandBump s / 2 = 1 + t * strandBump s / 2
      rw [hi]; norm_num
    · right
      show ((i : ℕ) : ℝ) + 1 + t * strandBump s / 2 = 2 + t * strandBump s / 2
      rw [hi]; norm_num
  · rintro ⟨hs, h1 | h1⟩
    · refine mem_iUnion.2 ⟨(⟨0, by norm_num⟩ : Fin 2), x.2, hs, Prod.ext ?_ rfl⟩
      show ((0 : ℕ) : ℝ) + 1 + t * strandBump x.2 / 2 = x.1
      rw [h1]; norm_num
    · refine mem_iUnion.2 ⟨(⟨1, by norm_num⟩ : Fin 2), x.2, hs, Prod.ext ?_ rfl⟩
      show ((1 : ℕ) : ℝ) + 1 + t * strandBump x.2 / 2 = x.1
      rw [h1]; norm_num

/-- The pushed strands have no circle. -/
theorem isCircleFree_pushedTangle (t : ℝ) : HasNoCircles (pushedTangle t).carrier :=
  (pushedStrands t).sep_image_eq_image_iff.2 rfl

/-- The maps of the unit interval that parametrise the pushed strands. -/
private noncomputable def pushedMaps (t : ℝ) :
    (Fin 2 → C(unitInterval, ℝ × ℝ)) × (Fin 0 → C(unitInterval, ℝ × ℝ)) :=
  (fun i => ⟨fun s => (pushedStrands t).arc i s,
      ((pushedStrands t).smooth_arc i).continuous.comp continuous_subtype_val⟩,
    fun j => j.elim0)

private theorem toMaps_pushedStrands (t : ℝ) :
    (pushedStrands t).toMaps = ⟨(2, 0), pushedMaps t⟩ :=
  Sigma.ext rfl (heq_of_eq (Prod.ext rfl (funext fun j => j.elim0)))

private theorem continuous_pushedMaps : Continuous pushedMaps := by
  refine Continuous.prodMk (continuous_pi fun i => ?_) (continuous_pi fun j => j.elim0)
  refine ContinuousMap.continuous_of_continuous_uncurry _ ?_
  exact (continuous_const.add ((continuous_fst.mul (contDiff_strandBump.continuous.comp
    (continuous_subtype_val.comp continuous_snd))).div_const 2)).prodMk
    (continuous_subtype_val.comp continuous_snd)

/-- The pushed strands depend continuously on the amount of the push. -/
theorem continuous_pushedTangle : Continuous pushedTangle := by
  have h : Continuous pushedStrands := by
    refine continuous_induced_rng.2 ?_
    have h2 : (FlatTangleEmbedding.toMaps ∘ pushedStrands) = fun t => ⟨(2, 0), pushedMaps t⟩ :=
      funext toMaps_pushedStrands
    rw [h2]
    have h3 : Continuous (Sigma.mk (β := fun k : ℕ × ℕ =>
        (Fin k.1 → C(unitInterval, ℝ × ℝ)) × (Fin k.2 → C(unitInterval, ℝ × ℝ))) (2, 0)) :=
      continuous_sigmaMk
    exact h3.comp continuous_pushedMaps
  have hq : Continuous fun p : FlatTangleEmbedding 1 1 => (⟨p.image, p, rfl⟩ : FlatTangle 1 1) :=
    continuous_coinduced_rng
  exact hq.comp h

/-- All the pushed strands lie in one connected component of the space of flat
`(1, 1)`-tangles. -/
theorem pushedTangle_mem_connectedComponent (t t' : ℝ) :
    pushedTangle t' ∈ connectedComponent (pushedTangle t) :=
  (isPreconnected_range continuous_pushedTangle).subset_connectedComponent ⟨t, rfl⟩ ⟨t', rfl⟩

/-- The point `(3 / 2, 1 / 4)` lies on the strands pushed by `1`. -/
theorem mem_carrier_pushedTangle_one : ((3 / 2 : ℝ), (1 / 4 : ℝ)) ∈ (pushedTangle 1).carrier := by
  refine mem_carrier_pushedTangle.2 ⟨⟨by norm_num, by norm_num⟩, Or.inl ?_⟩
  show (3 / 2 : ℝ) = 1 + 1 * strandBump (1 / 4) / 2
  rw [strandBump_quarter]; norm_num

/-- The straight strands and the strands pushed by `1` are different flat tangles. -/
theorem pushedTangle_zero_ne_one : pushedTangle 0 ≠ pushedTangle 1 := fun h => by
  have h1 := mem_carrier_pushedTangle_one
  rw [← h] at h1
  obtain ⟨-, h2 | h2⟩ := mem_carrier_pushedTangle.1 h1
  · norm_num at h2
  · norm_num at h2

/-- The straight strands are symmetric under the flip. -/
theorem flip_carrier_pushedTangle_zero :
    flip (pushedTangle 0).carrier = (pushedTangle 0).carrier := by
  ext x
  simp only [flip, mem_image, mem_carrier_pushedTangle, zero_mul, zero_div, add_zero]
  constructor
  · rintro ⟨y, ⟨hy, h⟩, rfl⟩
    exact ⟨⟨by linarith [hy.2], by linarith [hy.1]⟩, h⟩
  · rintro ⟨hx, h⟩
    exact ⟨(x.1, 1 - x.2), ⟨⟨by linarith [hx.2], by linarith [hx.1]⟩, h⟩, by simp⟩

/-- The strands pushed by `1` are not symmetric under the flip: the strandBump sits in the lower half
of the strip. -/
theorem flip_carrier_pushedTangle_one_ne :
    flip (pushedTangle 1).carrier ≠ (pushedTangle 1).carrier := fun h => by
  have h1 : ((3 / 2 : ℝ), (3 / 4 : ℝ)) ∈ flip (pushedTangle 1).carrier :=
    ⟨_, mem_carrier_pushedTangle_one, by norm_num⟩
  rw [h] at h1
  obtain ⟨-, h2 | h2⟩ := mem_carrier_pushedTangle.1 h1
  · rw [show strandBump (3 / 4 : ℝ) = 0 from strandBump_of_ge (by norm_num)] at h2
    norm_num at h2
  · rw [show strandBump (3 / 4 : ℝ) = 0 from strandBump_of_ge (by norm_num)] at h2
    norm_num at h2

/-! ### The round circle and the empty flat tangle -/

/-- The strands pushed by `1` are the bumped strands with the parameter `1`. -/
theorem pushedTangle_one : pushedTangle 1 = bumpedStrands 1 le_rfl := by
  refine FlatTangle.ext (Set.ext fun x => ?_)
  rw [mem_carrier_pushedTangle, mem_carrier_bumpedStrands]
  simp only [one_mul]

/-- The round circle is not circle-free. -/
theorem not_isCircleFree_roundCircle : ¬ HasNoCircles roundCircle.carrier := fun h => by
  have hx : ((1 / 4 : ℝ), (1 / 2 : ℝ)) ∈ roundCircle.carrier :=
    (mem_carrier_roundCircle _).2 (by norm_num)
  have h1 : discardCircles roundCircle.carrier = ∅ := sep_boundary_carrier_roundCircle
  rw [← show discardCircles roundCircle.carrier = roundCircle.carrier from h, h1] at hx
  exact hx

/-- The empty picture is circle-free. -/
theorem isCircleFree_empty : HasNoCircles ∅ := by
  ext x
  simp [discardCircles]

/-- The empty flat tangle is circle-free. -/
theorem isCircleFree_emptyTangle : HasNoCircles emptyTangle.carrier := by
  rw [carrier_emptyTangle]
  exact isCircleFree_empty

/-- The empty flat tangle is the only circle-free flat `(0, 0)`-tangle. -/
theorem eq_emptyTangle_of_isCircleFree (T : FlatTangle 0 0) (h : HasNoCircles T.carrier) :
    T = emptyTangle :=
  FlatTangle.ext ((carrier_eq_empty_of_sep_boundary_eq h).trans carrier_emptyTangle.symm)

/-! ### Systems of representatives of the circle-free components -/

/-- The circle-free components of the spaces of flat tangles have a system of representatives,
one circle-free flat tangle in each, that contains every flat tangle with the circle-free
picture `P`. -/
theorem exists_representatives (P : Set (ℝ × ℝ)) (hP : HasNoCircles P) :
    ∃ S : ∀ m n : ℕ, Set (FlatTangle m n),
      (∀ m n, ∀ s ∈ S m n, HasNoCircles s.carrier) ∧
      (∀ m n (T : FlatTangle m n), HasNoCircles T.carrier →
        ∃! s, s ∈ S m n ∧ s ∈ connectedComponent T) ∧
      ∀ m n (T : FlatTangle m n), T.carrier = P → T ∈ S m n := by
  have key : ∀ m n : ℕ, ∃ B : Set (FlatTangle m n),
      {T : FlatTangle m n | T.carrier = P} ⊆ B ∧
      B ⊆ {T : FlatTangle m n | HasNoCircles T.carrier} ∧
      ∀ T ∈ {T : FlatTangle m n | HasNoCircles T.carrier},
        ∃! s, s ∈ B ∧ s ∈ connectedComponent T := fun m n =>
    exists_subset_existsUnique_mem_connectedComponent _ _
      (fun T hT => by
        show HasNoCircles T.carrier
        rw [show T.carrier = P from hT]
        exact hP)
      (fun T hT T' hT' _ => FlatTangle.ext ((show T.carrier = P from hT).trans
        (show T'.carrier = P from hT').symm))
  choose S h1 h2 h3 using key
  exact ⟨S, fun m n s hs => h2 m n hs, fun m n T hT => h3 m n T hT, fun m n T hT => h1 m n hT⟩

/-- A system of representatives of the circle-free components together with the round circle
still holds exactly one point of each circle-free component. -/
theorem exists_representatives_with_roundCircle :
    ∃ S : ∀ m n : ℕ, Set (FlatTangle m n),
      (∀ m n (T : FlatTangle m n), HasNoCircles T.carrier →
        ∃! s, s ∈ S m n ∧ s ∈ connectedComponent T) ∧ roundCircle ∈ S 0 0 := by
  obtain ⟨S, -, hone, -⟩ := exists_representatives ∅ isCircleFree_empty
  refine ⟨fun m n => S m n ∪ {T | m = 0 ∧ n = 0 ∧ T.carrier = roundCircle.carrier},
    fun m n T hT => ?_, Or.inr ⟨rfl, rfl, rfl⟩⟩
  obtain ⟨s, ⟨hs, hsT⟩, huniq⟩ := hone m n T hT
  refine ⟨s, ⟨Or.inl hs, hsT⟩, ?_⟩
  rintro s' ⟨hs' | ⟨hm, hn, hs'⟩, hs'T⟩
  · exact huniq s' ⟨hs', hs'T⟩
  · subst hm hn
    have h1 : s' = roundCircle := FlatTangle.ext hs'
    have h2 : T = emptyTangle := eq_emptyTangle_of_isCircleFree T hT
    rw [h1, h2] at hs'T
    exact absurd hs'T roundCircle_notMem_connectedComponent_emptyTangle

end FlatTangle
