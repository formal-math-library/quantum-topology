/-
Prime links are not split.
-/
import Canon.Knot.PrimeLink
import Canon.Knot.SplitUnion
import Canon.Lemmas.Checks.PrimeLink.Cap
import Canon.Lemmas.Knot.LinkUnion
import Canon.Lemmas.Knot.Menasco.SplitColourings
import Canon.Lemmas.Knot.SphereEquivalence
import Canon.Lemmas.Knot.SplitUnionUnique
import Canon.Lemmas.Knot.TrivialLink
import Canon.Lemmas.Knot.UnlinkBalls

/-!
# Prime links are not split

A split union of two links is a connected sum in two ways: a sphere around the second link that
cuts a small arc off a component of the first one leaves the first link on one side, and likewise
with the two links exchanged.  If the union is prime, both links are trivial knots and the union is
the trivial link with two components, which is not prime.

## Main results

* `not_isPrime_of_isSplitUnion`: a split union of two links with components is not prime.
* `not_isSplitLink_of_isPrime`: every prime link is nonsplit.
-/

open scoped Manifold
open Metric

namespace Checks.PrimeLink

open Knot Knot.Link

variable {m n N : ℕ}

/-- **Cutting off one side.**  If a link consists of a capped link and a link beyond the cap, then
it is a connected sum of the capped link and a link with one component more than the other. -/
theorem exists_isConnectedSum {a : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) m}
    {b : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n} {l : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) N}
    {i : Fin m} (hi : IsRightCapped (a i)) (ha : ∀ j, j ≠ i → ∀ t, a j t 0 < 0)
    (hb : ∀ j t, 1 < b j t 0) (e : Fin m → Fin N) (f : Fin n → Fin N) (he : ∀ j, l (e j) = a j)
    (hf : ∀ j, l (f j) = b j) (hef : ∀ k, (∃ j, e j = k) ∨ ∃ j, f j = k) :
    ∃ c : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) (1 + n), a.IsConnectedSum c l := by
  have h (i j s t) : unknot i s ≠ b j t := fun h => by
    have h1 := hb j t
    rw [← h] at h1
    exact absurd h1 (not_lt.2 (Real.cos_le_one s))
  have h0 : unknot.append b h (Fin.castAdd n 0) = fun t => !₂[Real.cos t, Real.sin t, 0] :=
    funext fun t => append_castAdd _ _ h 0 t
  have h1 (j) : unknot.append b h (Fin.natAdd 1 j) = b j := funext fun t => append_natAdd _ _ h j t
  refine ⟨unknot.append b h, a, unknot.append b h, l, i, Fin.castAdd n 0, e i, .refl _, .refl _,
    .refl _, ?_, fun j hj => ⟨ha j hj, e j, fun h => ?_, he j⟩, fun j => ?_, fun k hk => ?_⟩
  · rw [h0, he]
    exact hi.isSumPosition
  · refine hj (a.injective (s := 0) (t := 0) ?_).1
    rw [← he, h, he]
  · refine Fin.addCases (fun j hj => absurd (Subsingleton.elim j 0 ▸ rfl) hj) (fun j _ => ?_) j
    rw [h1]
    refine ⟨fun t => one_pos.trans (hb j t), f j, fun h => ?_, hf j⟩
    have h2 := hb j Real.pi
    rw [← hf, h, he] at h2
    exact absurd h2 (not_lt.2 ((hi.apply_zero_neg (by simp)).le.trans zero_le_one))
  · rcases hef k with ⟨j, rfl⟩ | ⟨j, rfl⟩
    · exact .inl ⟨j, fun h => hk (h ▸ rfl), (he j).symm⟩
    · refine .inr ⟨Fin.natAdd 1 j, fun h => ?_, by rw [h1, hf]⟩
      have := congrArg Fin.val h
      simp at this

/-- Two links, the first with a component, have copies in two disjoint balls, a capped copy of the
first and a copy of the second beyond the cap. -/
theorem exists_cap_position (hm : 0 < m) (A : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) m)
    (B : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n) :
    ∃ (a : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) m) (b : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n)
      (i : Fin m) (p q : EuclideanSpace ℝ (Fin 3)) (r s : ℝ), a.IsotopicB A ∧ b.IsotopicB B ∧
        IsRightCapped (a i) ∧ (∀ j, j ≠ i → ∀ t, a j t 0 < 0) ∧ (∀ j t, 1 < b j t 0) ∧
        Disjoint (closedBall p r) (closedBall q s) ∧ (∀ j t, a j t ∈ closedBall p r) ∧
        ∀ j t, b j t ∈ closedBall q s := by
  obtain ⟨a, i, ha, hi, ha'⟩ := exists_isRightCapped hm A
  obtain ⟨R, hR, haR⟩ := a.exists_forall_norm_le
  let q : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single 0 (R + 3)
  obtain ⟨b, hb, hb'⟩ := B.exists_isotopic_forall_mem_closedBall q one_pos
  refine ⟨a, b, i, 0, q, R, 1, ha, hb.symm, hi, ha', fun j t => ?_, ?_, fun j t => ?_, hb'⟩
  · have h1 := (PiLp.norm_apply_le (b j t - q) 0).trans (mem_closedBall_iff_norm.1 (hb' j t))
    have h2 := (abs_le.1 h1).1
    simp only [q, PiLp.sub_apply, PiLp.single_apply, if_true] at h2
    linarith
  · refine closedBall_disjoint_closedBall ?_
    rw [dist_zero_left, PiLp.norm_single, Real.norm_of_nonneg (by linarith)]
    linarith
  · rw [mem_closedBall_zero_iff]
    exact haR j t

/-- A split union of two trivial knots is a trivial link, whatever the orientations. -/
theorem unorientedEquivalent_trivialLink {A B : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1}
    {L : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) (1 + 1)} (h : A.IsSplitUnion B L)
    (hA : A.UnorientedEquivalent (trivialLink 1)) (hB : B.UnorientedEquivalent (trivialLink 1)) :
    L.UnorientedEquivalent (trivialLink (1 + 1)) := by
  obtain ⟨P, p, q, r, s, hP, hd, ⟨hPA, hp⟩, hPB, hq⟩ := h
  rw [unorientedEquivalent_trivialLink_iff_unlink] at hA hB ⊢
  obtain ⟨σ, ε, hA⟩ := hA
  obtain ⟨τ, ε', hB⟩ := hB
  obtain rfl : σ = 1 := Subsingleton.elim _ _
  obtain rfl : τ = 1 := Subsingleton.elim _ _
  let δ : Fin (1 + 1) → Bool := Fin.addCases ε ε'
  refine ⟨1, δ, (hP.reorient δ).trans (isotopicB_of_groups_in_disjoint_balls hd (L₁ := unlink 1)
    (L₂ := unlink 1) ?_ (fun i t => hp i _) ?_ (fun i t => hq i _)
    (disjoint_closedBall_unlink 1 1) ?_ (unlink_castAdd_mem_closedBall 1 1)
    (unlink_sublink_natAddEmb_isotopic 1 1) (unlink_natAdd_mem_closedBall 1 1))⟩
  · refine (IsotopicB.of_eq (Link.ext fun i t => ?_)).trans ((hPA.reorient ε).trans hA)
    change P (Fin.castAdd 1 i) (flip (δ (Fin.castAdd 1 i)) t) = _
    simp only [δ, Fin.addCases_left]
    rfl
  · refine (IsotopicB.of_eq (Link.ext fun i t => ?_)).trans ((hPB.reorient ε').trans hB)
    change P (Fin.natAdd 1 i) (flip (δ (Fin.natAdd 1 i)) t) = _
    simp only [δ, Fin.addCases_right]
    rfl
  · exact .of_eq (unlink_sublink_castAddEmb 1 1)

/-- **A split union of two links with components is not prime.** -/
theorem not_isPrime_of_isSplitUnion (hm : 0 < m) (hn : 0 < n)
    {A : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) m} {B : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n}
    {L : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) (m + n)} (h : A.IsSplitUnion B L) :
    ¬L.toSphere.IsPrime := by
  rintro ⟨htriv, hdec⟩
  have key {k k' : ℕ} {K a : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) k}
      {l : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) (m + n)} (hk : 0 < k') (ha : a.IsotopicB K)
      (hl : L.IsotopicB l) (h : ∃ c : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) (1 + k'),
        a.IsConnectedSum c l) : k = 1 ∧ K.UnorientedEquivalent (trivialLink k) := by
    obtain ⟨c, hc⟩ := h
    have hl' := unorientedEquivalent_toSphere_iff.2 hl.symm.equivalent.unorientedEquivalent
    rcases hdec k (1 + k') a c l hl' hc with ⟨h1, h2⟩ | ⟨h1, -⟩
    · exact ⟨h1, ha.symm.equivalent.unorientedEquivalent.trans h2⟩
    · omega
  have h' := h
  obtain ⟨P, p, q, r, s, hP, hd, ⟨hPA, hp⟩, hPB, hq⟩ := h'
  have hA : m = 1 ∧ A.UnorientedEquivalent (trivialLink m) := by
    obtain ⟨a, b, i, p', q', r', s', ha, hb, hi, ha', hb', hd', hp', hq'⟩ :=
      exists_cap_position hm A B
    have hab (j k t u) : a j t ≠ b k u := fun h => hd'.ne_of_mem (hp' j t) (hq' k u) h
    exact key hn ha (hP.trans (isotopicB_of_groups_in_disjoint_balls hd hPA hp hPB hq hd'
      (by rwa [sublink_castAddEmb_append]) (fun j t => by simp [hp' j t])
      (by rwa [sublink_natAddEmb_append]) fun j t => by simp [hq' j t]))
      (exists_isConnectedSum (l := a.append b hab) hi ha' hb' (Fin.castAdd n) (Fin.natAdd m)
        (fun j => funext fun t => append_castAdd _ _ _ j t)
        (fun j => funext fun t => append_natAdd _ _ _ j t)
        fun k => Fin.addCases (fun j => .inl ⟨j, rfl⟩) (fun j => .inr ⟨j, rfl⟩) k)
  have hB : n = 1 ∧ B.UnorientedEquivalent (trivialLink n) := by
    obtain ⟨b, a, i, q', p', s', r', hb, ha, hi, hb', ha', hd', hq', hp'⟩ :=
      exists_cap_position hn B A
    have hab (j k t u) : a j t ≠ b k u := fun h => hd'.symm.ne_of_mem (hp' j t) (hq' k u) h
    exact key hm hb (hP.trans (isotopicB_of_groups_in_disjoint_balls hd hPA hp hPB hq hd'.symm
      (by rwa [sublink_castAddEmb_append]) (fun j t => by simp [hp' j t])
      (by rwa [sublink_natAddEmb_append]) fun j t => by simp [hq' j t]))
      (exists_isConnectedSum (l := a.append b hab) hi hb' ha' (Fin.natAdd m) (Fin.castAdd n)
        (fun j => funext fun t => append_natAdd _ _ _ j t)
        (fun j => funext fun t => append_castAdd _ _ _ j t)
        fun k => Fin.addCases (fun j => .inr ⟨j, rfl⟩) (fun j => .inl ⟨j, rfl⟩) k)
  obtain ⟨rfl, hA⟩ := hA
  obtain ⟨rfl, hB⟩ := hB
  exact htriv ⟨by norm_num, le_rfl, unorientedEquivalent_toSphere_iff.2
    (unorientedEquivalent_trivialLink h hA hB)⟩

/-- Points on one side of a plane in a bounded set lie in a ball on that side of the plane. -/
theorem mem_closedBall_of_one_le {v : EuclideanSpace ℝ (Fin 3)} {c R s : ℝ} (hs : s ^ 2 = 1)
    (hv : ‖v‖ ≤ R) (h : 1 ≤ s * (v 0 - c)) :
    v ∈ closedBall (EuclideanSpace.single 0 (c + s * ((R + |c|) ^ 2 + 1)))
      ((R + |c|) ^ 2 + 1 / 2) := by
  have hR := (norm_nonneg v).trans hv
  refine dist_le_of_sq_le (by positivity) ?_
  have h1 := pow_le_pow_left₀ (norm_nonneg v) hv 2
  have h2 : |v 0| ≤ R := (PiLp.norm_apply_le v 0).trans hv
  have h3 : -(v 0 * c) ≤ R * |c| :=
    (neg_le_abs _).trans (by rw [abs_mul]; exact mul_le_mul_of_nonneg_right h2 (abs_nonneg c))
  rw [StandardCap.norm_sq_eq] at h1
  simp only [PiLp.single_apply, (by decide : (1 : Fin 3) ≠ 0), (by decide : (2 : Fin 3) ≠ 0),
    if_true, if_false, sub_zero]
  have h4 : (R + |c|) ^ 2 + 1 ≤ ((R + |c|) ^ 2 + 1) * (s * (v 0 - c)) :=
    le_mul_of_one_le_right (by positivity) h
  have h5 : (v 0 - (c + s * ((R + |c|) ^ 2 + 1))) ^ 2 = (v 0 - c) ^ 2 -
      2 * (((R + |c|) ^ 2 + 1) * (s * (v 0 - c))) + s ^ 2 * ((R + |c|) ^ 2 + 1) ^ 2 := by ring
  rw [h5, hs]
  nlinarith [sq_abs c]

/-- **Every prime link is nonsplit.** -/
theorem not_isSplitLink_of_isPrime {L : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n}
    (hL : L.toSphere.IsPrime) : ¬L.IsSplitLink := fun h => by
  classical
  obtain ⟨M, S, c, hM, hS, hS', hr, hl⟩ := h.exists_isotopicB_slab
  obtain ⟨a, b, e, ha, hb, hea, heb⟩ : ∃ (a b : ℕ) (e : Fin (a + b) ≃ Fin n), 0 < a ∧ 0 < b ∧
      (∀ i, e (Fin.castAdd b i) ∈ S) ∧ ∀ j, e (Fin.natAdd a j) ∉ S :=
    ⟨Fintype.card S, Fintype.card ↑Sᶜ, finSumFinEquiv.symm.trans ((Equiv.sumCongr
      (Fintype.equivFin S).symm (Fintype.equivFin ↑Sᶜ).symm).trans (Equiv.Set.sumCompl S)),
      Fintype.card_pos_iff.2 hS.to_subtype, Fintype.card_pos_iff.2 hS'.to_subtype,
      fun i => by simp, fun j => by
        rw [Equiv.trans_apply, finSumFinEquiv_symm_apply_natAdd]
        exact ((Fintype.equivFin ↑Sᶜ).symm j).2⟩
  obtain rfl : a + b = n := by simpa using Fintype.card_congr e
  obtain ⟨R, hR, hMR⟩ := M.exists_forall_norm_le
  have he : L.toSphere.UnorientedEquivalent (M.reindex e).toSphere :=
    unorientedEquivalent_toSphere_iff.2 (Equivalent.unorientedEquivalent ⟨e, hM.reindex e⟩)
  refine not_isPrime_of_isSplitUnion ha hb (A := (M.reindex e).sublink (Fin.castAddEmb b))
    (B := (M.reindex e).sublink (Fin.natAddEmb a)) (L := M.reindex e) ⟨M.reindex e, _, _, _, _,
      .refl _, closedBall_disjoint_closedBall ?_, ⟨.refl _, fun i t =>
        mem_closedBall_of_one_le (s := 1) (c := c) (one_pow 2) (hMR _ t) ?_⟩, .refl _, fun j t =>
        mem_closedBall_of_one_le (s := -1) (c := c) (by norm_num) (hMR _ t) ?_⟩
    ⟨fun ⟨h1, h2, h3⟩ => hL.1 ⟨h1, h2, he.trans h3⟩,
      fun n₁ n₂ L₁ L₂ l h1 => hL.2 n₁ n₂ L₁ L₂ l (h1.trans he.symm)⟩
  · rw [PiLp.dist_single_same, Real.dist_eq, lt_abs]
    left
    linarith
  · have h1 : c + 1 < M.reindex e (Fin.castAdd b i) t 0 := hr _ (hea i) t
    linarith
  · have h1 : M.reindex e (Fin.natAdd a j) t 0 < c - 1 := hl _ (heb j) t
    linarith

end Checks.PrimeLink
