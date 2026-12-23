/-
The map of the unordered pairs of points of the torus to a disc times the torus.
-/
import Canon.Geometry.Manifold.SymmetricProduct
import Canon.Lemmas.FloerAnalysis.MINUS.Stab.PairLift
import Canon.Lemmas.FloerAnalysis.MINUS.Stab.PairRange

/-!
# The map of the pairs

A long neck of size `l` glued to the torus is the torus off the closed disc `|η| ≤ l` about the
centre, with `ζ = l / η`.  An unordered pair of its points with sum off the centre goes to
`l` times its coordinate and its sum, changed by the cut-off to the split pair `(ζ, e)` where a
point `η` is deep in the neck.

## Main definitions

* `FloerAnalysis.PairBlend.squeezeLift`, `FloerAnalysis.PairBlend.squeezeSum`: the sum.
* `FloerAnalysis.PairBlend.neckPairs`, `FloerAnalysis.PairBlend.pairMap`: the pairs and the map.

## Main results

* `FloerAnalysis.PairBlend.pairMap_eq_blend`, `FloerAnalysis.PairBlend.pairMap_eq_coordinate`:
  its values near a pole and away from the poles.
-/

open Filter Topology Set Metric Complex HeegaardFloer SymmetricProductSpace
open scoped Manifold ContDiff Real

noncomputable section

namespace FloerAnalysis.PairBlend

open FloerAnalysis.Stab FloerAnalysis.PairFunction

/-- The lift weighted by the cut-off at the point of the neck. -/
def squeezeLift (l : ℝ) (β : ℂ → ℝ) (y : AngleTorus) : ℂ :=
  β (l / centredLift y) * centredLift y

/-- The sum of the weighted lifts of a pair, in the torus. -/
def squeezeSum (l : ℝ) (β : ℂ → ℝ) (P : SymmetricProductSpace AngleTorus (1 + 1)) : AngleTorus :=
  torusSum (fun y => centredProj (squeezeLift l β y)) P

/-- The pairs of points off the small disc with the sum in `C`. -/
def neckPairs (l : ℝ) (β : ℂ → ℝ) (C : Set AngleTorus) :
    Set (SymmetricProductSpace AngleTorus (1 + 1)) :=
  {P | (∀ y ∈ points P, l < ‖centredLift y‖) ∧ squeezeSum l β P ∈ C}

/-- The value at an ordered pair. -/
def neckPairValue (l ε : ℝ) (β : ℂ → ℝ) (p : Fin (1 + 1) → AngleTorus) : ℂ × AngleTorus :=
  if ‖centredLift (p 0)‖ < ε then torusBlend l β (l / centredLift (p 0), p 1)
  else if ‖centredLift (p 1)‖ < ε then torusBlend l β (l / centredLift (p 1), p 0)
  else ((l : ℂ) * coordinate torusPeriods (centredLift (p 0) + centredLift (p 1))
      (centredLift (p 0)), centredProj (centredLift (p 0) + centredLift (p 1)))

/-- **The map of the pairs.** -/
def pairMap (l ε : ℝ) (β : ℂ → ℝ) (P : SymmetricProductSpace AngleTorus (1 + 1)) :
    ℂ × AngleTorus :=
  neckPairValue l ε β (Function.surjInv mk_surjective P)

/-- An ordered pair of an unordered one is one of the two. -/
theorem eq_or_eq_swap {S : Type*} [TopologicalSpace S] {p q : Fin (1 + 1) → S}
    (h : (SymmetricProductSpace.mk p : SymmetricProductSpace S (1 + 1)) =
      SymmetricProductSpace.mk q) :
    q = p ∨ q 0 = p 1 ∧ q 1 = p 0 := by
  obtain ⟨σ, rfl⟩ := (mk_eq_mk_iff p q).1 h
  have h01 : σ 0 ≠ σ 1 := σ.injective.ne (by decide)
  rcases Fin.exists_fin_two.1 ⟨σ 0, rfl⟩ with h0 | h0
  · have h1 : σ 1 = 1 := by
      rcases Fin.exists_fin_two.1 ⟨σ 1, rfl⟩ with h1 | h1
      exacts [absurd (h0.trans h1.symm) h01, h1]
    exact Or.inl (funext fun i => by
      rcases Fin.exists_fin_two.1 ⟨i, rfl⟩ with rfl | rfl <;> simp [h0, h1])
  · have h1 : σ 1 = 0 := by
      rcases Fin.exists_fin_two.1 ⟨σ 1, rfl⟩ with h1 | h1
      exacts [h1, absurd (h0.trans h1.symm) h01]
    exact Or.inr ⟨by simp [h0], by simp [h1]⟩

/-- The two orders give one pair. -/
theorem mk_swap {S : Type*} [TopologicalSpace S] (a b : S) :
    (SymmetricProductSpace.mk ![a, b] : SymmetricProductSpace S (1 + 1)) =
      SymmetricProductSpace.mk ![b, a] := by
  refine (mk_eq_mk_iff _ _).2 ⟨Equiv.swap 0 1, funext fun i => ?_⟩
  rcases Fin.exists_fin_two.1 ⟨i, rfl⟩ with rfl | rfl <;> simp

/-- A lift that is not zero is off the periods. -/
theorem centredLift_notMem {y : AngleTorus} (hy : centredLift y ≠ 0) :
    centredLift y ∉ torusPeriods.lattice := fun h => hy (by
  have h0 : centredProj 0 = centredProj (centredLift y) :=
    (centredProj_eq_iff _ _).2 (by simpa using h)
  rw [centredProj_centredLift] at h0
  rw [← h0, centredLift_centredProj (by simpa using Real.pi_pos)])

/-- The set off the periods shrinks as the distance grows. -/
theorem offLattice_mono {δ δ' : ℝ} (h : δ' ≤ δ) {z : ℂ} (hz : z ∈ offLattice torusPeriods δ) :
    z ∈ offLattice torusPeriods δ' :=
  mem_offLattice.2 fun m hm => h.trans (mem_offLattice.1 hz m hm)

/-- A point of norm at least `δ` that is short is off the periods by `δ`. -/
theorem norm_centredLift_le_norm_sub {y : AngleTorus} {δ : ℝ} (hδ : δ ≤ π)
    (hy : δ ≤ ‖centredLift y‖) : centredLift y ∈ offLattice torusPeriods δ :=
  mem_offLattice.2 fun m hm => by
    by_contra! hlt
    have he : centredProj (centredLift y - m) = y := by
      conv_rhs => rw [← centredProj_centredLift y]
      exact (centredProj_eq_iff _ _).2 (by simpa using hm)
    have := centredLift_centredProj (hlt.trans_le hδ)
    rw [he] at this
    rw [this] at hy
    linarith

/-- The points with a lift of norm at most `a < 1` form a closed set. -/
theorem isClosed_norm_centredLift_le {a : ℝ} (ha : a < 1) :
    IsClosed {y : AngleTorus | ‖centredLift y‖ ≤ a} := by
  have h : {y : AngleTorus | ‖centredLift y‖ ≤ a} =
      (torusCoordinates.coord 0).symm '' closedBall 0 (4 * a) := by
    ext y
    rw [mem_ofPred_eq, mem_torusDisc_iff (by linarith)]
    exact ⟨fun h => by linarith, fun h => by linarith⟩
  rw [h]
  exact ((isCompact_closedBall (0 : ℂ) _).image_of_continuousOn
    ((torusCoordinates.coord 0).continuousOn_symm.mono
      (torusCoordinates_target ▸ closedBall_subset_ball (by linarith)))).isClosed

variable {B ε M l r : ℝ} {β : ℂ → ℝ} (h : IsPairScale B ε M l r β)
include h

/-- Away from the neck the weighted lift is the lift. -/
theorem squeezeLift_of_le {y : AngleTorus} (hy : l / r ≤ ‖centredLift y‖) :
    squeezeLift l β y = centredLift y := by
  have hpos : 0 < ‖centredLift y‖ := lt_of_lt_of_le (div_pos h.pos h.r_pos) hy
  have hβ : β (l / centredLift y) = 1 := by
    refine h.cutoff.eq_one _ ?_
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg h.pos.le, div_le_iff₀ hpos]
    rw [div_le_iff₀ h.r_pos] at hy
    linarith
  simp [squeezeLift, hβ]

/-- The weight makes the lift no longer. -/
theorem norm_squeezeLift_le (y : AngleTorus) : ‖squeezeLift l β y‖ ≤ ‖centredLift y‖ := by
  rw [squeezeLift, norm_mul, Complex.norm_real, Real.norm_of_nonneg (h.cutoff.mem_Icc _).1]
  exact mul_le_of_le_one_left (norm_nonneg _) (h.cutoff.mem_Icc _).2

/-- The weighted lift gives a continuous map of the torus. -/
theorem continuous_squeeze : Continuous fun y => centredProj (squeezeLift l β y) := by
  rw [continuous_iff_continuousAt]
  intro y
  rcases lt_or_ge ‖centredLift y‖ (1 / 2) with hy | hy
  · have hc := continuousAt_centredLift (hy.trans (by linarith [Real.pi_gt_three]))
    refine contMDiff_centredProj.continuous.continuousAt.comp ?_
    rcases eq_or_ne (centredLift y) 0 with h0 | h0
    · have hz : squeezeLift l β y = 0 := by simp [squeezeLift, h0]
      rw [ContinuousAt, hz]
      exact squeeze_zero_norm (norm_squeezeLift_le h) (by simpa [h0] using hc.norm.tendsto)
    · exact (Complex.continuous_ofReal.continuousAt.comp ((h.cutoff.contDiff.continuous.continuousAt).comp
        (continuousAt_const.div hc h0))).mul hc
  · refine continuousAt_id.congr ?_
    filter_upwards [(isClosed_norm_centredLift_le (a := 1 / 4) (by norm_num)).isOpen_compl.mem_nhds
      (show ¬‖centredLift y‖ ≤ 1 / 4 by linarith)] with z hz
    have hz' : (1 : ℝ) / 4 < ‖centredLift z‖ := not_le.1 hz
    rw [squeezeLift_of_le h (by linarith [h.div_le, h.range.le_quarter, h.range.pos]),
      centredProj_centredLift]
    rfl

/-- The sum of a pair in the torus is continuous. -/
theorem continuous_squeezeSum : Continuous (squeezeSum l β) :=
  continuous_torusSum (continuous_squeeze h)

/-- The domain of the map is open. -/
theorem isOpen_neckPairs {C : Set AngleTorus} (hC : IsOpen C) :
    IsOpen (neckPairs l β C) := by
  have hl : IsOpen {y : AngleTorus | l < ‖centredLift y‖} := by
    have := (isClosed_norm_centredLift_le (a := l)
      (by linarith [h.lt_small, h.le_eighth])).isOpen_compl
    simpa [compl_ofPred, not_le] using this
  exact (isOpen_setOf_forall_mem hl).inter (hC.preimage (continuous_squeezeSum h))

variable {C : Set AngleTorus} (hC : ∀ y ∈ C, centredLift y ∈ offLattice torusPeriods 2)
include hC

omit h in
/-- Every lift of a point of `C` is off the periods by two. -/
theorem mem_offLattice_of_proj_mem {s : ℂ} (hs : centredProj s ∈ C) :
    s ∈ offLattice torusPeriods 2 := by
  have hm : centredLift (centredProj s) - s ∈ torusPeriods.lattice :=
    (centredProj_eq_iff _ _).1 (centredProj_centredLift _).symm
  have := sub_mem_offLattice (hC _ hs) hm
  rwa [sub_sub_cancel] at this

omit h in
/-- The weighted sum of a pair of the domain, and the lifts off the periods. -/
theorem squeezeSum_mk {p : Fin (1 + 1) → AngleTorus}
    (hp : SymmetricProductSpace.mk p ∈ neckPairs l β C) :
    squeezeSum l β (SymmetricProductSpace.mk p) =
        centredProj (squeezeLift l β (p 0) + squeezeLift l β (p 1)) ∧
      squeezeLift l β (p 0) + squeezeLift l β (p 1) ∈ offLattice torusPeriods 2 ∧
      ∀ i, l < ‖centredLift (p i)‖ := by
  have he : squeezeSum l β (SymmetricProductSpace.mk p) =
      centredProj (squeezeLift l β (p 0) + squeezeLift l β (p 1)) := by
    rw [squeezeSum, torusSum_mk_centredProj (π' := fun y => centredProj (squeezeLift l β y))
      (η := fun k => squeezeLift l β (p k)) fun k => rfl,
      Fin.sum_univ_two]
  exact ⟨he, mem_offLattice_of_proj_mem hC (he ▸ hp.2),
    fun i => hp.1 _ (mem_points_mk.2 ⟨i, rfl⟩)⟩

/-- Where one point is near the centre the other is far. -/
theorem far_of_near {p : Fin (1 + 1) → AngleTorus}
    (hp : SymmetricProductSpace.mk p ∈ neckPairs l β C) (h0 : ‖centredLift (p 0)‖ < ε) :
    1 ≤ ‖centredLift (p 1)‖ ∧ centredLift (p 1) ∈ offLattice torusPeriods 1 ∧
      squeezeLift l β (p 1) = centredLift (p 1) := by
  obtain ⟨-, hs, -⟩ := squeezeSum_mk hC hp
  have hsum : 2 ≤ ‖squeezeLift l β (p 0) + squeezeLift l β (p 1)‖ := by
    simpa using mem_offLattice.1 hs 0 (zero_mem _)
  have h1 : 1 ≤ ‖centredLift (p 1)‖ := by
    linarith [norm_add_le (squeezeLift l β (p 0)) (squeezeLift l β (p 1)),
      norm_squeezeLift_le h (p 0), norm_squeezeLift_le h (p 1), h.range.le_quarter]
  exact ⟨h1, norm_centredLift_le_norm_sub (by linarith [Real.pi_gt_three]) h1,
    squeezeLift_of_le h (by linarith [h.div_le, h.range.le_quarter, h.range.pos])⟩

/-- **Near a pole the map is the blend.** -/
theorem pairMap_eq_blend {p : Fin (1 + 1) → AngleTorus}
    (hp : SymmetricProductSpace.mk p ∈ neckPairs l β C) (h0 : ‖centredLift (p 0)‖ < ε) :
    pairMap l ε β (SymmetricProductSpace.mk p) =
      torusBlend l β (l / centredLift (p 0), p 1) := by
  obtain ⟨h1, -⟩ := far_of_near h hC hp h0
  have h1' : ¬‖centredLift (p 1)‖ < ε := fun hh => by linarith [h.range.le_quarter]
  rw [pairMap]
  rcases eq_or_eq_swap (Function.surjInv_eq mk_surjective (SymmetricProductSpace.mk p)).symm
    with hq | ⟨hq0, hq1⟩
  · rw [hq, neckPairValue, if_pos h0]
  · rw [neckPairValue, hq0, hq1, if_neg h1', if_pos h0]

/-- The second value near a pole is the sum. -/
theorem squeezeSum_eq_blend {p : Fin (1 + 1) → AngleTorus}
    (hp : SymmetricProductSpace.mk p ∈ neckPairs l β C) (h0 : ‖centredLift (p 0)‖ < ε) :
    squeezeSum l β (SymmetricProductSpace.mk p) =
      (torusBlend l β (l / centredLift (p 0), p 1)).2 := by
  obtain ⟨he, -, -⟩ := squeezeSum_mk hC hp
  obtain ⟨-, -, h1⟩ := far_of_near h hC hp h0
  conv_rhs => rw [← centredProj_centredLift (p 1)]
  rw [torusBlend_centredProj, he, h1]
  show _ = centredProj (centredLift (p 1) + β (l / centredLift (p 0)) * (l / (l / centredLift (p 0))))
  rw [div_div_cancel₀ (Complex.ofReal_ne_zero.2 h.pos.ne'), add_comm]
  rfl

/-- **Away from the neck the map is the coordinate of the pair and its sum.** -/
theorem pairMap_eq_coordinate {p : Fin (1 + 1) → AngleTorus}
    (hp : SymmetricProductSpace.mk p ∈ neckPairs l β C)
    (hfar : ∀ i, l / r ≤ ‖centredLift (p i)‖) :
    pairMap l ε β (SymmetricProductSpace.mk p) =
      ((l : ℂ) * coordinate torusPeriods (centredLift (p 0) + centredLift (p 1))
        (centredLift (p 0)), centredProj (centredLift (p 0) + centredLift (p 1))) := by
  have hblend : ∀ q : Fin (1 + 1) → AngleTorus,
      SymmetricProductSpace.mk q ∈ neckPairs l β C → (∀ i, l / r ≤ ‖centredLift (q i)‖) →
      ‖centredLift (q 0)‖ < ε → torusBlend l β (l / centredLift (q 0), q 1) =
        ((l : ℂ) * coordinate torusPeriods (centredLift (q 0) + centredLift (q 1))
          (centredLift (q 0)), centredProj (centredLift (q 0) + centredLift (q 1))) := by
    intro q hq hqfar h0
    obtain ⟨he, hs, hl⟩ := squeezeSum_mk hC hq
    obtain ⟨h1, -, -⟩ := far_of_near h hC hq h0
    rw [squeezeLift_of_le h (hqfar 0), squeezeLift_of_le h (hqfar 1)] at hs
    have hne : ∀ i, centredLift (q i) ≠ 0 := fun i hi => by
      have := hl i
      rw [hi, norm_zero] at this
      linarith [h.pos]
    have hl0 : (l : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 h.pos.ne'
    have hd : (l : ℂ) / (l / centredLift (q 0)) = centredLift (q 0) := div_div_cancel₀ hl0
    have hζ : (l : ℂ) / centredLift (q 0) ≠ 0 := div_ne_zero hl0 (hne 0)
    have hβ : β (l / centredLift (q 0)) = 1 := by
      refine h.cutoff.eq_one _ ?_
      rw [norm_div, Complex.norm_real, Real.norm_of_nonneg h.pos.le,
        div_le_iff₀ (norm_pos_iff.2 (hne 0))]
      have := hqfar 0
      rw [div_le_iff₀ h.r_pos] at this
      linarith
    conv_lhs => rw [← centredProj_centredLift (q 1)]
    rw [torusBlend_centredProj, blend_of_eq_one h.pos.ne' hβ hζ]
    · simp only [hd, add_comm (centredLift (q 1))]
    · simp only [hd]
      rw [add_comm]
      exact notMem_of_mem_offLattice two_pos hs
    · simp only [hd]
      exact centredLift_notMem (hne 0)
    · exact centredLift_notMem (hne 1)
    · simp only [hd]
      rw [add_comm (centredLift (q 1))]
      exact add_notMem_of_mem_offLattice hs (by linarith [h.range.le_quarter])
  have hswap : SymmetricProductSpace.mk ![p 1, p 0] ∈ neckPairs l β C := by
    rw [mk_swap]
    convert hp using 2
    exact funext fun i => by rcases Fin.exists_fin_two.1 ⟨i, rfl⟩ with rfl | rfl <;> simp
  have hcomm : ∀ a b : ℂ, coordinate torusPeriods (b + a) b =
      coordinate torusPeriods (a + b) a := fun a b => by
    rw [← coordinate_sub_self torusPeriods (b + a) b, add_sub_cancel_left, add_comm]
  rw [pairMap]
  rcases eq_or_eq_swap (Function.surjInv_eq mk_surjective (SymmetricProductSpace.mk p)).symm
    with hq | ⟨hq0, hq1⟩
  · rw [hq, neckPairValue]
    split_ifs with h0 h1
    · exact hblend p hp hfar h0
    · have hb := hblend ![p 1, p 0] hswap (fun i => by
        rcases Fin.exists_fin_two.1 ⟨i, rfl⟩ with rfl | rfl <;> simp [hfar]) (by simpa using h1)
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at hb
      rw [hb, hcomm (centredLift (p 0)) (centredLift (p 1)),
        add_comm (centredLift (p 1)) (centredLift (p 0))]
    · rfl
  · rw [neckPairValue, hq0, hq1]
    split_ifs with h0 h1
    · have hb := hblend ![p 1, p 0] hswap (fun i => by
        rcases Fin.exists_fin_two.1 ⟨i, rfl⟩ with rfl | rfl <;> simp [hfar]) (by simpa using h0)
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at hb
      rw [hb, hcomm (centredLift (p 0)) (centredLift (p 1)),
        add_comm (centredLift (p 1)) (centredLift (p 0))]
    · exact hblend p hp hfar h1
    · rw [hcomm (centredLift (p 0)) (centredLift (p 1)),
        add_comm (centredLift (p 1)) (centredLift (p 0))]

omit h hC in
/-- Every pair of the domain is near a pole or away from the neck. -/
theorem exists_near_or_far (ε : ℝ) (P : SymmetricProductSpace AngleTorus (1 + 1)) :
    ∃ p, P = SymmetricProductSpace.mk p ∧
      (‖centredLift (p 0)‖ < ε ∨ ∀ i, ε ≤ ‖centredLift (p i)‖) := by
  obtain ⟨p, rfl⟩ := mk_surjective P
  rcases lt_or_ge ‖centredLift (p 0)‖ ε with h0 | h0
  · exact ⟨p, rfl, Or.inl h0⟩
  rcases lt_or_ge ‖centredLift (p 1)‖ ε with h1 | h1
  · refine ⟨![p 1, p 0], ?_, Or.inl (by simpa using h1)⟩
    rw [← mk_swap]
    exact congrArg _ (funext fun i => by rcases Fin.exists_fin_two.1 ⟨i, rfl⟩ with rfl | rfl <;> simp)
  · exact ⟨p, rfl, Or.inr fun i => by
      rcases Fin.exists_fin_two.1 ⟨i, rfl⟩ with rfl | rfl <;> assumption⟩

/-- The second value of the map is the sum. -/
theorem pairMap_snd {P : SymmetricProductSpace AngleTorus (1 + 1)}
    (hP : P ∈ neckPairs l β C) : (pairMap l ε β P).2 = squeezeSum l β P := by
  obtain ⟨p, rfl, hp | hp⟩ := exists_near_or_far ε P
  · rw [pairMap_eq_blend h hC hP hp, squeezeSum_eq_blend h hC hP hp]
  · have hfar : ∀ i, l / r ≤ ‖centredLift (p i)‖ := fun i => by
      linarith [hp i, h.div_le, h.range.pos]
    rw [pairMap_eq_coordinate h hC hP hfar, (squeezeSum_mk hC hP).1,
      squeezeLift_of_le h (hfar 0), squeezeLift_of_le h (hfar 1)]

end FloerAnalysis.PairBlend
