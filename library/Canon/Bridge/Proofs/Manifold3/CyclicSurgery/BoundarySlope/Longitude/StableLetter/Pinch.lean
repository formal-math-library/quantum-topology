/-
Pinching the pushed tube onto its two edges away from a middle band.
-/
import Canon.Bridge.Proofs.Manifold3.CyclicSurgery.BoundarySlope.Compress.PushedPieces

/-!
# Pinching the tube

The second piece of the split along a pushed tube is the second piece with the tube.  The tube is
pinched in the angle: its outer thirds go to the two edges, which lie in the second piece, and
its middle third is spread over all of it.  So after the pinch a short path runs in the second
piece or in the tube.

## Main results

* `CyclicSurgery.Split.exists_pinch`: the pinch, with the two open sets.
-/

open Set Topology Real
open scoped unitInterval NNReal

noncomputable section

namespace CyclicSurgery.Split

variable {M : Type*} [TopologicalSpace M] (S : Split M)

/-- An angle of the band is the angle of one number in `[0, 1]` after `l`. -/
theorem rimAngle_band_injective (l : ℕ) {t t' : ℝ} (ht : t ∈ Icc (0 : ℝ) 1)
    (ht' : t' ∈ Icc (0 : ℝ) 1) (h : S.rimAngle (l + t) = S.rimAngle (l + t')) : t = t' := by
  obtain ⟨j, hj⟩ := S.rimAngle_eq_iff.1 h
  have hn : (1 : ℝ) ≤ S.num := by exact_mod_cast S.num_pos
  obtain hj0 | rfl | hj0 := lt_trichotomy j 0
  · have : (j : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt hj0
    nlinarith [ht.1, ht.2, ht'.1, ht'.2]
  · simpa using hj
  · have : (1 : ℝ) ≤ j := by exact_mod_cast hj0
    nlinarith [ht.1, ht.2, ht'.1, ht'.2]

/-- **The pinch.** The second piece with the tube is deformed in itself, fixing the second piece,
so that near each of its points the deformed points are in the second piece, or in the tube. -/
theorem exists_pinch [T2Space M] {l : ℕ} (hl : Odd l) :
    ∃ (G : C(S.pushedTwo l, M)) (F : (⟨Subtype.val, continuous_subtype_val⟩ :
      C(S.pushedTwo l, M)).Homotopy G) (U : Set M), IsOpen U ∧ S.pieceTwo ⊆ U ∧
      (∀ s, ∀ x : S.pushedTwo l, (x : M) ∈ S.pieceTwo → F (s, x) = x) ∧
      (∀ x : S.pushedTwo l, (x : M) ∈ U → G x ∈ S.pieceTwo) ∧
      ∀ x : S.pushedTwo l, (x : M) ∉ S.pieceTwo → G x ∈ S.tube l := by
  classical
  let ι : Circle × Icc (0 : ℝ) 1 × Icc (0 : ℝ≥0) 1 → M := fun q =>
    S.collar ((q.1, S.rimAngle (l + q.2.1)), q.2.2)
  have hang : Continuous fun t : ℝ => S.rimAngle (l + t) :=
    S.continuous_rimAngle.comp (continuous_const.add continuous_id)
  have hιc : Continuous ι := S.isOpenEmbedding_collar.continuous.comp
    ((continuous_fst.prodMk (hang.comp (by fun_prop))).prodMk (by fun_prop))
  have hιi : Function.Injective ι := fun q q' h => by
    have e := S.isOpenEmbedding_collar.injective h
    simp only [Prod.mk.injEq] at e
    exact Prod.ext e.1.1 (Prod.ext
      (Subtype.ext (S.rimAngle_band_injective l q.2.1.2 q'.2.1.2 e.1.2))
      (Subtype.ext e.2))
  have hι : IsClosedEmbedding ι := hιc.isClosedEmbedding hιi
  have hrange : range ι = S.tube l := by
    ext x
    constructor
    · rintro ⟨⟨u, t, r⟩, rfl⟩
      exact ⟨_, ⟨⟨l + t, ⟨by linarith [t.2.1], by linarith [t.2.2]⟩, rfl⟩, r.2.2⟩, rfl⟩
    · rintro ⟨⟨⟨u, _⟩, r⟩, ⟨⟨t, ht, rfl⟩, hr⟩, rfl⟩
      refine ⟨(u, ⟨t - l, by linarith [ht.1], by linarith [ht.2]⟩, ⟨r, zero_le, hr⟩), ?_⟩
      simp [ι]
  have hsign : ∀ q, ι q ∈ S.pieceTwo ↔ (q.2.1 : ℝ) = 0 ∨ (q.2.1 : ℝ) = 1 := fun q => by
    show S.collar _ ∈ S.pieceTwo ↔ _
    rw [S.collar_mem_pieceTwo, S.im_rimAngle_pow, mul_add, mul_comm π (l : ℝ), add_comm,
      sin_add_nat_mul_pi, hl.neg_one_pow, neg_one_mul, neg_nonneg]
    constructor
    · intro h
      by_contra hne
      rw [not_or] at hne
      exact (sin_pos_of_pos_of_lt_pi (mul_pos pi_pos (q.2.1.2.1.lt_of_ne (Ne.symm hne.1)))
        (mul_lt_of_lt_one_right pi_pos (q.2.1.2.2.lt_of_ne hne.2))).not_ge h
    · rintro (h | h) <;> simp [h]
  -- the moved angle
  let φ : I → ℝ → ℝ := fun s t => (1 - (s : ℝ)) * t + s * max 0 (min 1 (3 * t - 1))
  let g : I × (Circle × Icc (0 : ℝ) 1 × Icc (0 : ℝ≥0) 1) → M := fun p =>
    S.collar ((p.2.1, S.rimAngle (l + φ p.1 p.2.2.1)), p.2.2.2)
  have hgc : Continuous g := S.isOpenEmbedding_collar.continuous.comp
    (((by fun_prop : Continuous fun p : I × (Circle × Icc (0 : ℝ) 1 × Icc (0 : ℝ≥0) 1) =>
        p.2.1).prodMk
      (hang.comp (by simp only [φ]; fun_prop))).prodMk (by fun_prop))
  let move : I × M → M := fun p => Function.extend ι (fun q => g (p.1, q)) id p.2
  have hmove : ∀ s q, move (s, ι q) = g (s, q) := fun s q => hιi.extend_apply _ _ q
  have hfix : ∀ s, ∀ x ∈ S.pieceTwo, move (s, x) = x := fun s x hx => by
    by_cases hr : x ∈ range ι
    · obtain ⟨q, rfl⟩ := hr
      rw [hmove]
      rcases (hsign q).1 hx with h | h <;> norm_num [g, ι, φ, h]
    · exact Function.extend_apply' _ _ _ fun ⟨q, hq⟩ => hr ⟨q, hq⟩
  have hclosed : IsClosed (S.tube l) := hrange ▸ hι.isClosed_range
  have hcontT : ContinuousOn move (univ ×ˢ S.tube l) := by
    have h : ContinuousOn (fun p : I × M => move p) (univ ×ˢ range ι) := by
      rw [continuousOn_iff_continuous_domRestrict]
      let e := hι.isEmbedding.toHomeomorph
      refine (hgc.comp ((continuous_fst.comp continuous_subtype_val).prodMk
        (e.symm.continuous.comp (Continuous.subtype_mk
          (continuous_snd.comp continuous_subtype_val) fun p => p.2.2)))).congr fun p => ?_
      obtain ⟨⟨s, x⟩, hs, q, hq⟩ := p
      show g (s, e.symm ⟨x, _⟩) = move (s, x)
      rw [show (⟨x, ⟨q, hq⟩⟩ : range ι) = e q from Subtype.ext hq.symm, e.symm_apply_apply,
        ← show ι q = x from hq, hmove]
    rwa [hrange] at h
  have hcont : Continuous fun p : I × S.pushedTwo l => move (p.1, p.2) := by
    refine ((hcontT.union_of_isClosed (continuous_snd.continuousOn.congr fun p hp =>
      hfix p.1 p.2 hp.2) (isClosed_univ.prod hclosed)
      (isClosed_univ.prod S.isClosed_pieceTwo)).comp_continuous (by fun_prop) fun p => ?_)
    rw [← prod_union]
    exact ⟨trivial, p.2.2.symm⟩
  have hzero : ∀ x : S.pushedTwo l, move (0, x) = x := fun x => by
    rcases x.2 with h | h
    · exact hfix 0 _ h
    · obtain ⟨q, hq⟩ := hrange.ge h
      rw [← hq, hmove]
      simp [g, φ, ι]
  let mid : Set M := ι '' {q | (q.2.1 : ℝ) ∈ Icc (1 / 3 : ℝ) (2 / 3)}
  have hmid : IsClosed mid :=
    hι.isClosedMap _ (isClosed_Icc.preimage (by fun_prop))
  refine ⟨⟨fun x => move (1, x), hcont.comp (Continuous.prodMk_right 1)⟩,
    { toFun := fun p => move (p.1, p.2)
      continuous_toFun := hcont
      map_zero_left := hzero
      map_one_left := fun x => rfl }, midᶜ, hmid.isOpen_compl, ?_, fun s x hx => hfix s _ hx,
    fun x hx => ?_, fun x hx => ?_⟩
  · rintro _ hx ⟨q, hq, rfl⟩
    rcases (hsign q).1 hx with h | h <;> rw [mem_ofPred_eq, h] at hq <;> norm_num at hq
  · show move (1, (x : M)) ∈ S.pieceTwo
    rcases x.2 with h | h
    · rwa [hfix 1 _ h]
    obtain ⟨⟨u, t, r⟩, hq⟩ := hrange.ge h
    rw [← hq, hmove]
    have ht : max 0 (min 1 (3 * (t : ℝ) - 1)) = 0 ∨ max 0 (min 1 (3 * (t : ℝ) - 1)) = 1 := by
      rcases lt_or_ge (t : ℝ) (1 / 3) with h3 | h3
      · exact .inl (max_eq_left ((min_le_right _ _).trans (by linarith)))
      · refine .inr ?_
        have : (2 / 3 : ℝ) < t := not_le.1 fun h' => hx ⟨(u, t, r), ⟨h3, h'⟩, hq⟩
        rw [min_eq_left (by linarith), max_eq_right zero_le_one]
    refine (hsign (u, ⟨max 0 (min 1 (3 * (t : ℝ) - 1)), le_max_left _ _,
      max_le zero_le_one (min_le_left _ _)⟩, r)).2 ht |> cast (congrArg (· ∈ S.pieceTwo) ?_)
    simp [g, ι, φ]
  · show move (1, (x : M)) ∈ S.tube l
    obtain ⟨⟨u, t, r⟩, hq⟩ := hrange.ge (x.2.resolve_left hx)
    rw [← hq, hmove, ← hrange]
    exact ⟨(u, ⟨max 0 (min 1 (3 * (t : ℝ) - 1)), le_max_left _ _,
      max_le zero_le_one (min_le_left _ _)⟩, r), by simp [g, ι, φ]⟩

end CyclicSurgery.Split

end
