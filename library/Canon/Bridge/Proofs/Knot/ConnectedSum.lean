import Canon.Bridge.Proofs.Knot.Unoriented
import Canon.Knot.ConnectedSum
import Canon.Other.Proofs.Lemmas.Knot.ConnectedSumExists

/-!
# Connected sums in period one

Knots in sum position, reparametrised with period one, are cut and joined along the plane `x = 0`
in the sense of `Canon.Link.IsPlaneSum`. So a connected sum, and an iterated connected sum, stays
one in period one: `Knot.IsConnectedSum.toPeriodOneKnot` and
`Knot.IsIteratedConnectedSum.toPeriodOneKnot`.
-/

noncomputable section

open scoped Manifold ContDiff
open Real Set Function

namespace Knot

/-- The first coordinate of a sum in sum position is negative, zero or positive with `cos t`. -/
theorem IsSumPosition.coord_zero_eq_zero_iff {k₁ k₂ k : ℝ → EuclideanSpace ℝ (Fin 3)}
    (h : IsSumPosition k₁ k₂ k) (t : ℝ) : (k t) 0 = 0 ↔ cos t = 0 := by
  obtain ⟨⟨c, hc, hcirc, hneg⟩, ⟨d, hd, -, hpos⟩, hk₂, hk₁⟩ := h
  rcases lt_trichotomy (cos t) 0 with ht | ht | ht
  · simp [hk₁ t ht.le, (hneg t ht).ne, ht.ne]
  · simp [hk₁ t ht.le, hcirc t (by linarith), ht]
  · simp [hk₂ t ht.le, (hpos t ht).ne', ht.ne']

/-- A sum in sum position runs to the left of the plane `x = 0` exactly where `cos t < 0`. -/
theorem IsSumPosition.coord_zero_neg_iff {k₁ k₂ k : ℝ → EuclideanSpace ℝ (Fin 3)}
    (h : IsSumPosition k₁ k₂ k) (t : ℝ) : (k t) 0 < 0 ↔ cos t < 0 := by
  obtain ⟨⟨c, hc, hcirc, hneg⟩, ⟨d, hd, -, hpos⟩, hk₂, hk₁⟩ := h
  rcases lt_trichotomy (cos t) 0 with ht | ht | ht
  · simp [hk₁ t ht.le, hneg t ht, ht]
  · simp [hk₁ t ht.le, hcirc t (by linarith), ht]
  · simp [hk₂ t ht.le, (hpos t ht).le.not_gt, ht.le.not_gt]

/-- A sum in sum position runs to the right of the plane `x = 0` exactly where `0 < cos t`. -/
theorem IsSumPosition.coord_zero_pos_iff {k₁ k₂ k : ℝ → EuclideanSpace ℝ (Fin 3)}
    (h : IsSumPosition k₁ k₂ k) (t : ℝ) : 0 < (k t) 0 ↔ 0 < cos t := by
  rw [lt_iff_le_and_ne, lt_iff_le_and_ne (a := (0 : ℝ)) (b := cos t), ← not_lt, ← not_lt,
    h.coord_zero_neg_iff, ne_comm, ne_comm (a := (0 : ℝ)), ne_eq, ne_eq, h.coord_zero_eq_zero_iff]

/-- A knot that agrees with another where `0 < σ cos t` and otherwise follows the unit circle of
the plane `z = 0` is a planar closure of it. -/
theorem isPlanarClosure_of_capped (K₁ K : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1) {σ : ℝ}
    (hagree : ∀ t, 0 < σ * cos t → K₁ 0 t = K 0 t)
    (hcirc : ∀ t, σ * cos t ≤ 0 → K₁ 0 t = !₂[cos t, sin t, 0])
    (hside : ∀ t, 0 < σ * cos t → 0 < σ * (K₁ 0 t) 0)
    (hsideK : ∀ t, 0 < σ * (K 0 t) 0 → 0 < σ * cos t)
    (hne : ∃ t, 0 < σ * cos t) :
    Canon.Link.IsPlanarClosure σ K₁.toPeriodOne K.toPeriodOne := by
  have hside' : ∀ t, 0 < σ * (K₁ 0 t) 0 → 0 < σ * cos t := fun t ht => by
    by_contra hle
    rw [hcirc t (not_lt.1 hle)] at ht
    exact hle (by simpa using ht)
  have hsurj : ∀ y : ℝ, ∃ s, 2 * π * s = y :=
    fun y => ⟨y / (2 * π), mul_div_cancel₀ y (by positivity)⟩
  refine ⟨?_, fun i j s t heq ht => ?_, fun i s hs => ?_, fun i => ?_⟩
  · rw [Link.image_toPeriodOne, Link.image_toPeriodOne]
    ext p
    simp only [Link.carrier, mem_inter_iff, mem_iUnion, mem_range, mem_ofPred_eq]
    constructor
    · rintro ⟨⟨i, t, rfl⟩, hp⟩
      rw [Subsingleton.elim i 0] at hp ⊢
      exact ⟨⟨0, t, (hagree t (hside' t hp)).symm⟩, hp⟩
    · rintro ⟨⟨i, t, rfl⟩, hp⟩
      rw [Subsingleton.elim i 0] at hp ⊢
      exact ⟨⟨0, t, hagree t (hsideK t hp)⟩, hp⟩
  · obtain rfl : i = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) i 0
    obtain rfl : j = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) j 0
    refine ⟨1, one_pos, ?_⟩
    rw [one_smul]
    have ht' : 0 < σ * cos (2 * π * t) := hsideK _ ht
    have hloc : (fun u => K₁ 0 (2 * π * u)) =ᶠ[nhds t] fun u => K 0 (2 * π * u) :=
      Filter.eventually_of_mem ((isOpen_lt continuous_const (by fun_prop :
        Continuous fun u : ℝ => σ * cos (2 * π * u))).mem_nhds ht') fun u hu => hagree _ hu
    have heq' : K₁.toPeriodOne.curve (0 : Fin 1) s = K₁.toPeriodOne.curve (0 : Fin 1) t :=
      heq.trans (hagree _ ht').symm
    obtain ⟨-, k, hk⟩ := K₁.toPeriodOne.eq_imp _ _ _ _ heq'
    have hper : (K₁.toPeriodOne.curve (0 : Fin 1)).Periodic (k : ℝ) := by
      simpa using (K₁.toPeriodOne.periodic (0 : Fin 1)).int_mul k
    have hd : deriv (K₁.toPeriodOne.curve (0 : Fin 1)) t =
        deriv (K₁.toPeriodOne.curve (0 : Fin 1)) s := by
      rw [hk, ← deriv_comp_add_const]
      exact congrArg (fun f => deriv f s) (funext hper)
    rw [← hd]
    exact (Filter.EventuallyEq.deriv_eq hloc).symm
  · obtain rfl : i = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) i 0
    rw [Link.toPeriodOne_curve] at hs ⊢
    rw [hcirc _ (le_of_not_gt fun h => hs.not_gt (hside _ h))]
    simp
  · obtain rfl : i = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) i 0
    obtain ⟨t, ht⟩ := hne
    obtain ⟨s, rfl⟩ := hsurj t
    exact ⟨s, hside _ ht⟩

/-- Knots in sum position are a plane sum in period one. -/
theorem isPlaneSum_of_isSumPosition (K₁ K₂ K : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1)
    (h : IsSumPosition (K₁ 0) (K₂ 0) (K 0)) :
    Canon.Link.IsPlaneSum K₁.toPeriodOne K₂.toPeriodOne K.toPeriodOne := by
  obtain ⟨⟨c, hc, hcirc₁, hneg⟩, ⟨d, hd, hcirc₂, hpos⟩, hk₂, hk₁⟩ := id h
  refine ⟨?_, fun i s hs => ?_, ?_, ?_⟩
  · have hset : {p : Fin 1 × ℝ | p.2 ∈ Ico (0 : ℝ) 1 ∧
        K.toPeriodOne.curve p.1 p.2 0 = 0} = {((0 : Fin 1), 1 / 4), ((0 : Fin 1), 3 / 4)} := by
      ext ⟨i, s⟩
      obtain rfl : i = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) i 0
      change s ∈ Ico (0 : ℝ) 1 ∧ (K 0 (2 * π * s)) 0 = 0 ↔ _
      rw [h.coord_zero_eq_zero_iff, Real.cos_eq_zero_iff]
      simp only [mem_insert_iff, mem_singleton_iff, Prod.mk.injEq, true_and]
      constructor
      · rintro ⟨⟨hs0, hs1⟩, k, hk⟩
        have hs : s = (2 * k + 1) / 4 := by
          field_simp at hk ⊢
          linear_combination hk
        rw [hs] at hs0 hs1 ⊢
        have h3 : (-1 : ℤ) < k := by
          have : ((-1 : ℤ) : ℝ) < (k : ℝ) := by push_cast; linarith
          exact_mod_cast this
        have h4 : k < (2 : ℤ) := by
          have : (k : ℝ) < ((2 : ℤ) : ℝ) := by push_cast; linarith
          exact_mod_cast this
        interval_cases k <;> norm_num
      · rintro (rfl | rfl)
        · exact ⟨⟨by norm_num, by norm_num⟩, 0, by push_cast; ring⟩
        · exact ⟨⟨by norm_num, by norm_num⟩, 1, by push_cast; ring⟩
    refine (congrArg Set.ncard hset).trans ?_
    exact ncard_pair fun he => absurd (congrArg Prod.snd he) (by norm_num)
  · obtain rfl : i = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) i 0
    have hcos : cos (2 * π * s) = 0 := (h.coord_zero_eq_zero_iff _).1 hs
    have hloc : (fun u => (K 0 (2 * π * u)) 0) =ᶠ[nhds s] fun u => cos (2 * π * u) := by
      have hopen : IsOpen {u : ℝ | c < cos (2 * π * u) ∧ cos (2 * π * u) < d} :=
        (isOpen_lt continuous_const (by fun_prop : Continuous fun u : ℝ => cos (2 * π * u))).inter
          (isOpen_lt (by fun_prop : Continuous fun u : ℝ => cos (2 * π * u)) continuous_const)
      refine Filter.eventually_of_mem (hopen.mem_nhds ⟨by linarith, by linarith⟩) fun u hu => ?_
      rcases le_total (cos (2 * π * u)) 0 with hle | hle
      · simp [hk₁ _ hle, hcirc₁ _ hu.1]
      · simp [hk₂ _ hle, hcirc₂ _ hu.2]
    change deriv (fun u => (K 0 (2 * π * u)) 0) s ≠ 0
    rw [hloc.deriv_eq, (((hasDerivAt_id' s).const_mul (2 * π)).cos).deriv]
    have hsin : sin (2 * π * s) ≠ 0 := fun h0 => by
      simpa [hcos, h0] using Real.sin_sq_add_cos_sq (2 * π * s)
    simp [hsin, Real.pi_ne_zero]
  · refine isPlanarClosure_of_capped K₁ K (fun t ht => (hk₁ t (by linarith)).symm)
      (fun t ht => hcirc₁ t (by linarith)) (fun t ht => by linarith [hneg t (by linarith)])
      (fun t ht => by linarith [(h.coord_zero_neg_iff t).1 (by linarith)]) ⟨π, by simp⟩
  · refine isPlanarClosure_of_capped K₂ K (fun t ht => (hk₂ t (by linarith)).symm)
      (fun t ht => hcirc₂ t (by linarith)) (fun t ht => by linarith [hpos t (by linarith)])
      (fun t ht => by linarith [(h.coord_zero_pos_iff t).1 (by linarith)]) ⟨0, by simp⟩

/-- A connected sum of knots is one in period one. -/
theorem IsConnectedSum.toPeriodOneKnot {K₁ K₂ K : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1}
    (h : IsConnectedSum K₁ K₂ K) :
    Canon.Knot.IsConnectedSum K₁.toPeriodOneKnot K₂.toPeriodOneKnot K.toPeriodOneKnot :=
  let ⟨k₁, k₂, k, h₁, h₂, h₀, hpos⟩ := h
  ⟨k₁.toPeriodOne, k₂.toPeriodOne, k.toPeriodOne, Link.isIsotopic_toPeriodOne h₁.symm,
    Link.isIsotopic_toPeriodOne h₂.symm, Link.isIsotopic_toPeriodOne h₀.symm,
    isPlaneSum_of_isSumPosition k₁ k₂ k hpos⟩

/-- An iterated connected sum of knots is one in period one; a sum of one knot `P` is there a sum
of `P` and an unknot. -/
theorem IsIteratedConnectedSum.toPeriodOneKnot :
    ∀ {Ks : List (Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1)}
      {K : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1}, IsIteratedConnectedSum Ks K →
      Canon.Knot.IsConnectedSumList (Ks.map Link.toPeriodOneKnot) K.toPeriodOneKnot
  | [], _, h => .nil (Link.isUnknot_toPeriodOne_iff.2 h)
  | [P], K, h => by
    have hU : unknot.toPeriodOne.IsUnknot :=
      Link.isUnknot_toPeriodOne_iff.2 (Link.IsotopicB.refl unknot)
    obtain ⟨A, B, C, hA, hB, hC, hpos⟩ :=
      Canon.Knot.isConnectedSum_unknot (U := unknot.toPeriodOneKnot) hU P.toPeriodOneKnot
    exact .cons (.nil hU) ⟨A, B, C, hA, hB, (Link.isIsotopic_toPeriodOne h).trans hC, hpos⟩
  | _ :: _ :: _, _, ⟨_, hK', hsum⟩ => .cons hK'.toPeriodOneKnot hsum.toPeriodOneKnot

end Knot
