/-
The pairs of points of a long neck and a torus, and the blend with the split pairs.
-/
import Canon.Lemmas.FloerAnalysis.MINUS.PairCoordinate
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.FDeriv.Analytic

/-!
# The blend of the pairs in a long neck

Let `L` be a period pair and glue the torus `ℂ / L` to a disc with coordinate `ζ` by `ζ η = l`.
A pair of a point `ζ` of the neck and a point `e` of the torus has the sum `s = e + l / ζ`, and
`l` times the normalised coordinate of the pair is `ζ + l R s (l / ζ)`.  For a cut-off `β` the
blend `Γ` interpolates this with the split pair `(ζ, e)`.  With the first variable measured
relative to `‖ζ‖`, the blend differs from the identity by the order of `l / ‖ζ‖` with its first
derivative, so it is injective where this quotient is small.

## Main definitions

* `FloerAnalysis.PairBlend.offLattice`: the points at a distance from the lattice.
* `FloerAnalysis.PairBlend.scaledNorm`: the norm relative to the modulus of the first point.
* `FloerAnalysis.PairBlend.blend`: the blend.

## Main results

* `FloerAnalysis.PairBlend.exists_bound_remainder`,
  `FloerAnalysis.PairBlend.exists_bound_coordinate`: the uniform bounds.
* `FloerAnalysis.PairBlend.exists_blend_close`: the blend is close to the identity.
* `FloerAnalysis.PairBlend.exists_blend_injective`: it is injective.
* `FloerAnalysis.PairBlend.exists_pair_values`: the pairs with given values.
-/

open Filter Topology PeriodPair Set Metric
open FloerAnalysis.PairFunction

noncomputable section

namespace FloerAnalysis.PairBlend

variable (L : PeriodPair)

/-- The points of distance at least `δ` from the lattice. -/
def offLattice (δ : ℝ) : Set ℂ := ⋂ m ∈ L.lattice, (ball m δ)ᶜ

/-- The norm of a pair of tangent vectors, the first relative to `r`. -/
def scaledNorm (r : ℝ) (v : ℂ × ℂ) : ℝ := max (‖v.1‖ / r) ‖v.2‖

/-- The blend of the split pair and the pair in the neck of size `l`, for the cut-off `β`. -/
def blend (l : ℝ) (β : ℂ → ℝ) (p : ℂ × ℂ) : ℂ × ℂ :=
  (p.1 + β p.1 * (l * remainder L (p.2 + β p.1 * (l / p.1)) (l / p.1)),
    p.2 + β p.1 * (l / p.1))

variable {L}

/-- Membership in the set off the lattice. -/
theorem mem_offLattice {δ : ℝ} {s : ℂ} :
    s ∈ offLattice L δ ↔ ∀ m ∈ L.lattice, δ ≤ ‖s - m‖ := by
  simp [offLattice, dist_eq_norm]

/-- The set off the lattice is periodic. -/
theorem sub_mem_offLattice {δ : ℝ} {s : ℂ} (hs : s ∈ offLattice L δ) {m : ℂ}
    (hm : m ∈ L.lattice) : s - m ∈ offLattice L δ :=
  mem_offLattice.2 fun n hn => by
    simpa [sub_sub, add_comm] using mem_offLattice.1 hs (n + m) (add_mem hn hm)

/-- A point off the lattice by a positive distance is not in the lattice. -/
theorem notMem_of_mem_offLattice {δ : ℝ} (hδ : 0 < δ) {s : ℂ} (hs : s ∈ offLattice L δ) :
    s ∉ L.lattice := fun h => by
  have := mem_offLattice.1 hs s h
  rw [sub_self, norm_zero] at this
  exact absurd this (not_le.2 hδ)

/-- A point near a point off the lattice is off the lattice. -/
theorem mem_offLattice_of_norm_sub_le {δ ε : ℝ} {s t : ℂ} (hs : s ∈ offLattice L δ)
    (h : ‖t - s‖ ≤ ε) : t ∈ offLattice L (δ - ε) :=
  mem_offLattice.2 fun m hm => by
    have h1 := mem_offLattice.1 hs m hm
    have h2 := norm_sub_le_norm_sub_add_norm_sub s t m
    rw [norm_sub_rev s t] at h2
    linarith

/-- Adding a short vector to a point off the lattice gives no lattice point. -/
theorem add_notMem_of_mem_offLattice {δ : ℝ} {s : ℂ} (hs : s ∈ offLattice L δ) {v : ℂ}
    (hv : ‖v‖ < δ) : s + v ∉ L.lattice := fun h => by
  have h1 := mem_offLattice.1 hs _ h
  rw [sub_add_cancel_left, norm_neg] at h1
  exact absurd h1 (not_le.2 hv)

/-- The set off the lattice is closed. -/
theorem isClosed_offLattice (δ : ℝ) : IsClosed (offLattice L δ) :=
  isClosed_biInter fun _ _ => isOpen_ball.isClosed_compl

variable (L) in
/-- Every point is a lattice point and a point of a fixed ball. -/
theorem exists_norm_sub_le : ∃ M : ℝ, ∀ z : ℂ, ∃ m ∈ L.lattice, ‖z - m‖ ≤ M := by
  refine ⟨∑ i, ‖L.basis i‖, fun z => ⟨ZSpan.floor L.basis z, ?_, ?_⟩⟩
  · rw [L.lattice_eq_span_range_basis]
    exact (ZSpan.floor L.basis z).2
  · exact ZSpan.norm_fract_le L.basis z

/-- **The remainder is analytic and bounded with its derivative near the pole, uniformly for
sums off the lattice.** -/
theorem exists_bound_remainder {δ : ℝ} (hδ : 0 < δ) :
    ∃ ρ > 0, ρ ≤ δ / 2 ∧ ρ ≤ 1 ∧ ∃ C ≥ 0, ∀ s ∈ offLattice L δ, ∀ η : ℂ, ‖η‖ ≤ ρ →
      AnalyticAt ℂ (fun p : ℂ × ℂ => remainder L p.1 p.2) (s, η) ∧
        ‖remainder L s η‖ ≤ C * ‖η‖ ∧
        ‖fderiv ℂ (fun p : ℂ × ℂ => remainder L p.1 p.2) (s, η)‖ ≤ C := by
  obtain ⟨M, hM⟩ := exists_norm_sub_le L
  set R : ℂ × ℂ → ℂ := fun p => remainder L p.1 p.2 with hR
  set K : Set ℂ := closedBall 0 M ∩ offLattice L δ with hK
  have hKc : IsCompact K := (isCompact_closedBall 0 M).inter_right (isClosed_offLattice δ)
  have hsub : K ×ˢ {(0 : ℂ)} ⊆ {q | AnalyticAt ℂ R q} := by
    rintro ⟨s, η⟩ ⟨hs, rfl : η = 0⟩
    have := notMem_of_mem_offLattice hδ hs.2
    exact analyticAt_remainder this (fun _ => rfl) (by simpa using this) (by simpa using this)
  obtain ⟨ρ', hρ', hsub'⟩ := (hKc.prod isCompact_singleton).exists_cthickening_subset_open
    (isOpen_analyticAt ℂ R) hsub
  set ρ := min ρ' (min (δ / 2) 1) with hρdef
  have hρ : 0 < ρ := lt_min hρ' (lt_min (by positivity) one_pos)
  have hKρ : K ×ˢ closedBall (0 : ℂ) ρ ⊆ {q | AnalyticAt ℂ R q} := by
    rintro ⟨s, η⟩ ⟨hs, hη⟩
    refine hsub' (mem_cthickening_of_dist_le _ (s, 0) _ _ ⟨hs, rfl⟩ ?_)
    rw [Prod.dist_eq, dist_self, max_eq_right dist_nonneg]
    exact (mem_closedBall.1 hη).trans (min_le_left _ _)
  obtain ⟨C, hC⟩ := (hKc.prod (isCompact_closedBall (0 : ℂ) ρ)).exists_bound_of_continuousOn
    (f := fderiv ℂ R) fun q hq => (hKρ hq).fderiv.continuousAt.continuousWithinAt
  refine ⟨ρ, hρ, (min_le_right _ _).trans (min_le_left _ _),
    (min_le_right _ _).trans (min_le_right _ _), max C 0, le_max_right _ _, fun s hs η hη => ?_⟩
  obtain ⟨m, hm, hmM⟩ := hM s
  have hsK : s - m ∈ K := ⟨mem_closedBall_zero_iff.2 hmM, sub_mem_offLattice hs hm⟩
  have heq : R = fun p => R (p - (m, 0)) := by
    funext p
    simpa [hR] using remainder_add_coe L (p.1 - m) p.2 ⟨m, hm⟩
  have han : ∀ z ∈ closedBall (0 : ℂ) ρ, AnalyticAt ℂ R (s - m, z) := fun z hz => hKρ ⟨hsK, hz⟩
  have hηb : η ∈ closedBall (0 : ℂ) ρ := mem_closedBall_zero_iff.2 hη
  refine ⟨?_, ?_, ?_⟩
  · rw [heq]
    exact AnalyticAt.comp (g := R) (f := fun p : ℂ × ℂ => p - (m, 0))
      (by simpa using han η hηb) (analyticAt_id.sub analyticAt_const)
  · have hv := congrFun heq (s, η)
    simp only [hR, Prod.mk_sub_mk, sub_zero] at hv
    rw [hv]
    have hd : ∀ z ∈ closedBall (0 : ℂ) ρ, HasDerivWithinAt (fun w => remainder L (s - m) w)
        (fderiv ℂ R (s - m, z) (0, 1)) (closedBall (0 : ℂ) ρ) z := fun z hz =>
      (((han z hz).differentiableAt.hasFDerivAt).comp_hasDerivAt z
        ((hasDerivAt_const z (s - m)).prodMk (hasDerivAt_id z))).hasDerivWithinAt
    have h := (convex_closedBall (0 : ℂ) ρ).norm_image_sub_le_of_norm_hasDerivWithin_le hd
      (C := max C 0) (fun z hz => (ContinuousLinearMap.le_opNorm _ _).trans (by
        simpa [Prod.norm_def] using (hC _ ⟨hsK, hz⟩).trans (le_max_left C 0)))
      (mem_closedBall_self hρ.le) hηb
    simpa [remainder_zero] using h
  · have : fderiv ℂ R (s, η) = fderiv ℂ R (s - m, η) := by
      conv_lhs => rw [heq]
      rw [fderiv_comp_sub]
      simp
    show ‖fderiv ℂ R (s, η)‖ ≤ _
    rw [this]
    exact (hC _ ⟨hsK, hηb⟩).trans (le_max_left _ _)

/-- The coordinate is unchanged by periods of the point. -/
theorem coordinate_sub_coe (s η : ℂ) {m : ℂ} (hm : m ∈ L.lattice) :
    coordinate L s (η - m) = coordinate L s η := by
  have h := coordinate_add_coe L s (η - m) ⟨m, hm⟩
  rw [sub_add_cancel] at h
  exact h.symm

/-- Near a pole the coordinate is `1 / η` up to a uniform multiple of `η`. -/
theorem exists_bound_coordinate_sub {δ : ℝ} (hδ : 0 < δ) :
    ∃ ρ > 0, ρ ≤ δ / 2 ∧ ∃ C ≥ 0, ∀ s ∈ offLattice L δ, ∀ η : ℂ, η ∉ L.lattice →
      ∀ m ∈ L.lattice, ‖η - m‖ ≤ ρ →
        ‖coordinate L s η - (η - m)⁻¹‖ ≤ C * ‖η - m‖ := by
  obtain ⟨ρ, hρ, hρδ, -, C, hC, h⟩ := exists_bound_remainder (L := L) hδ
  refine ⟨ρ, hρ, hρδ, C, hC, fun s hs η hη m hm hηm => ?_⟩
  have h₀ : η - m ∉ L.lattice := fun h => hη (by simpa using add_mem h hm)
  have hlt : ‖η - m‖ < δ := by linarith
  have h₁ : η - m - s ∉ L.lattice := fun h =>
    add_notMem_of_mem_offLattice hs (v := -(η - m)) (by rwa [norm_neg])
      (by rw [show s + -(η - m) = -(η - m - s) by ring]; exact neg_mem h)
  have h₂ : η - m + s ∉ L.lattice := fun h =>
    add_notMem_of_mem_offLattice hs hlt (by rwa [add_comm])
  rw [← coordinate_sub_coe s η hm,
    coordinate_eq_inv_add_remainder (notMem_of_mem_offLattice hδ hs) h₀ h₁ h₂, add_sub_cancel_left]
  exact (h s hs _ hηm).2.1

/-- **A pair at distance `ε` from the poles has coordinate at most `1 / ε` plus a constant, and a
pair nearer to a pole at least `1 / ε` minus it.** -/
theorem exists_bound_coordinate {δ : ℝ} (hδ : 0 < δ) :
    ∃ ρ > 0, ∃ C ≥ 0, ∀ s ∈ offLattice L δ, ∀ (η : ℂ) (ε : ℝ), 0 < ε →
      (η ∈ offLattice L ε → η - s ∈ offLattice L ε → ‖coordinate L s η‖ ≤ ε⁻¹ + C) ∧
      (η ∉ L.lattice → η - s ∉ L.lattice → ε ≤ ρ →
        η ∉ offLattice L ε ∨ η - s ∉ offLattice L ε → ε⁻¹ - C ≤ ‖coordinate L s η‖) := by
  obtain ⟨ρ, hρ, hρδ, C, hC0, hC⟩ := exists_bound_coordinate_sub (L := L) hδ
  obtain ⟨M, hM⟩ := exists_norm_sub_le L
  set Q : Set (ℂ × ℂ) := {p | p ∈ (closedBall 0 M ∩ offLattice L δ) ×ˢ closedBall (0 : ℂ) M ∧
    p.2 ∈ offLattice L ρ ∧ p.2 - p.1 ∈ offLattice L ρ} with hQ
  have hQc : IsCompact Q := (((isCompact_closedBall 0 M).inter_right
    (isClosed_offLattice δ)).prod (isCompact_closedBall (0 : ℂ) M)).inter_right
    (((isClosed_offLattice ρ).preimage continuous_snd).inter
      ((isClosed_offLattice ρ).preimage (continuous_snd.sub continuous_fst)))
  obtain ⟨A, hA⟩ := hQc.exists_bound_of_continuousOn
    (f := fun p : ℂ × ℂ => coordinate L p.1 p.2) fun p hp =>
      (analyticAt_coordinate (notMem_of_mem_offLattice hδ hp.1.1.2)
        (notMem_of_mem_offLattice hρ hp.2.1)
        (notMem_of_mem_offLattice hρ hp.2.2)).continuousAt.continuousWithinAt
  refine ⟨ρ, hρ, max A 0 + C * ρ, by positivity, fun s hs η ε hε => ?_⟩
  -- near the two poles
  have hnear : ∀ z, z ∉ L.lattice → ∀ m ∈ L.lattice, ‖z - m‖ ≤ ρ →
      ‖coordinate L s z - (z - m)⁻¹‖ ≤ C * ρ := fun z hz m hm hzm =>
    (hC s hs z hz m hm hzm).trans (mul_le_mul_of_nonneg_left hzm hC0)
  have hsymm : coordinate L s (s - η) = coordinate L s η := coordinate_sub_self L s η
  have hneg : ∀ r z, z ∈ offLattice L r → -z ∈ offLattice L r := fun r z h =>
    mem_offLattice.2 fun m hm => by
      rw [show -z - m = -(z - -m) by ring, norm_neg]
      exact mem_offLattice.1 h _ (neg_mem hm)
  have hflip : ∀ r, s - η ∈ offLattice L r ↔ η - s ∈ offLattice L r := fun r =>
    ⟨fun h => by simpa using hneg r _ h, fun h => by simpa using hneg r _ h⟩
  constructor
  · intro h1 h2
    have hbig : ∀ z, z ∈ offLattice L ε → z ∉ offLattice L ρ →
        ‖coordinate L s z‖ ≤ ε⁻¹ + C * ρ := by
      intro z hz hzρ
      obtain ⟨m, hm, hlt⟩ : ∃ m ∈ L.lattice, ‖z - m‖ < ρ := by
        by_contra! h
        exact hzρ (mem_offLattice.2 h)
      refine (norm_le_norm_add_norm_sub' _ (z - m)⁻¹).trans (add_le_add ?_ ?_)
      · rw [norm_inv]
        exact inv_anti₀ hε (mem_offLattice.1 hz m hm)
      · exact hnear z (notMem_of_mem_offLattice hε hz) m hm hlt.le
    by_cases hη : η ∈ offLattice L ρ
    · by_cases hη' : η - s ∈ offLattice L ρ
      · obtain ⟨m, hm, hmM⟩ := hM s
        obtain ⟨n, hn, hnM⟩ := hM η
        have hmem : (s - m, η - n) ∈ Q := ⟨⟨⟨mem_closedBall_zero_iff.2 hmM,
          sub_mem_offLattice hs hm⟩, mem_closedBall_zero_iff.2 hnM⟩, sub_mem_offLattice hη hn, by
          show η - n - (s - m) ∈ offLattice L ρ
          rw [show η - n - (s - m) = η - s - (n - m) by ring]
          exact sub_mem_offLattice hη' (sub_mem hn hm)⟩
        have h := hA _ hmem
        have hper : coordinate L (s - m) (η - n) = coordinate L s η := by
          rw [coordinate_sub_coe _ _ hn]
          have h1 := coordinate_add_coe_left (L := L)
            (notMem_of_mem_offLattice hδ (sub_mem_offLattice hs hm))
            (notMem_of_mem_offLattice hρ hη)
            (η := η) (fun h => notMem_of_mem_offLattice hρ hη'
              (by have := sub_mem h hm; rwa [show η - (s - m) - m = η - s by ring] at this))
            ⟨m, hm⟩
          rw [sub_add_cancel] at h1
          exact h1.symm
        rw [hper] at h
        have : 0 ≤ C * ρ := by positivity
        linarith [inv_pos.2 hε, le_max_left A 0]
      · have h := hbig _ ((hflip ε).2 h2) (mt (hflip ρ).1 hη')
        rw [hsymm] at h
        linarith [le_max_right A 0]
    · linarith [hbig η h1 hη, le_max_right A 0]
  · intro hη hη' hερ h
    have hbig : ∀ z, z ∉ L.lattice → z ∉ offLattice L ε → ε⁻¹ - C * ρ ≤ ‖coordinate L s z‖ := by
      intro z hz hzε
      obtain ⟨m, hm, hlt⟩ : ∃ m ∈ L.lattice, ‖z - m‖ < ε := by
        by_contra! h
        exact hzε (mem_offLattice.2 h)
      have hpos : 0 < ‖z - m‖ := norm_pos_iff.2 (sub_ne_zero.2 fun h => hz (h ▸ hm))
      have h1 := hnear z hz m hm (hlt.le.trans hερ)
      have h2 := inv_anti₀ hpos hlt.le
      rw [← norm_inv] at h2
      have h3 := norm_le_norm_add_norm_sub (coordinate L s z) (z - m)⁻¹
      linarith
    rcases h with h | h
    · linarith [hbig η hη h, le_max_right A 0]
    · have := hbig (s - η) (fun h' => hη' (by simpa using neg_mem h')) (mt (hflip ε).1 h)
      rw [hsymm] at this
      linarith [le_max_right A 0]

/-- **The pairs with values in a disc**: for small `l` the pairs whose two points keep the
distance `l / r` from the puncture have `l` times the coordinate at most about `r`, and every
smaller value is taken by such a pair, by one pair only. -/
theorem exists_pair_values {δ : ℝ} (hδ : 0 < δ) :
    ∃ ρ > 0, ∃ C ≥ 0, ∀ (l r : ℝ), 0 < l → 0 < r → l / r ≤ ρ → ∀ s ∈ offLattice L δ,
      (∀ η, η ∈ offLattice L (l / r) → η - s ∈ offLattice L (l / r) →
        ‖(l : ℂ) * coordinate L s η‖ ≤ r + C * l) ∧
      ∀ G : ℂ, ‖G‖ < r - C * l →
        ∃ η, η ∈ offLattice L (l / r) ∧ η - s ∈ offLattice L (l / r) ∧
          (l : ℂ) * coordinate L s η = G ∧
          ∀ η', η' ∉ L.lattice → η' - s ∉ L.lattice → (l : ℂ) * coordinate L s η' = G →
            η' - η ∈ L.lattice ∨ η' + η - s ∈ L.lattice := by
  obtain ⟨ρ, hρ, C, hC, h⟩ := exists_bound_coordinate (L := L) hδ
  refine ⟨ρ, hρ, C, hC, fun l r hl hr hlr s hs => ⟨fun η h1 h2 => ?_, fun G hG => ?_⟩⟩
  · have := (h s hs η (l / r) (by positivity)).1 h1 h2
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hl.le]
    calc l * ‖coordinate L s η‖ ≤ l * ((l / r)⁻¹ + C) := by gcongr
      _ = r + C * l := by field_simp
  · have hs0 := notMem_of_mem_offLattice hδ hs
    have hl0 : (l : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hl.ne'
    obtain ⟨η, hη, hη', he⟩ := exists_coordinate_eq hs0 (G / l)
    have hval : (l : ℂ) * coordinate L s η = G := by rw [he]; field_simp
    have hoff : η ∈ offLattice L (l / r) ∧ η - s ∈ offLattice L (l / r) := by
      by_contra hno
      rw [not_and_or] at hno
      have h2 := (h s hs η (l / r) (by positivity)).2 hη hη' hlr hno
      have h3 : ‖G‖ = l * ‖coordinate L s η‖ := by
        rw [← hval, norm_mul, Complex.norm_real, Real.norm_of_nonneg hl.le]
      have h4 : l * ((l / r)⁻¹ - C) ≤ ‖G‖ := h3 ▸ mul_le_mul_of_nonneg_left h2 hl.le
      have h5 : l * ((l / r)⁻¹ - C) = r - C * l := by field_simp
      linarith
    refine ⟨η, hoff.1, hoff.2, hval, fun η' h1 h2 he' => ?_⟩
    exact (coordinate_eq_iff hs0 hη hη' h1 h2).1 (mul_left_cancel₀ hl0 (hval.trans he'.symm))

/-- Where the cut-off is zero the blend is the split pair. -/
theorem blend_of_eq_zero (l : ℝ) {β : ℂ → ℝ} {p : ℂ × ℂ} (h : β p.1 = 0) :
    blend L l β p = p := by
  simp [blend, h]

/-- The blend commutes with the periods of the torus. -/
theorem blend_add_coe (l : ℝ) (β : ℂ → ℝ) (p : ℂ × ℂ) (m : L.lattice) :
    blend L l β (p.1, p.2 + m) = ((blend L l β p).1, (blend L l β p).2 + m) := by
  simp only [blend, add_right_comm p.2 (m : ℂ), remainder_add_coe]

/-- **Where the cut-off is one the blend is the coordinate of the pair and its sum.** -/
theorem blend_of_eq_one {l : ℝ} (hl : l ≠ 0) {β : ℂ → ℝ} {p : ℂ × ℂ} (h : β p.1 = 1)
    (hp : p.1 ≠ 0) (hs : p.2 + l / p.1 ∉ L.lattice) (hη : (l : ℂ) / p.1 ∉ L.lattice)
    (he : p.2 ∉ L.lattice) (h₂ : p.2 + l / p.1 + l / p.1 ∉ L.lattice) :
    blend L l β p =
      ((l : ℂ) * coordinate L (p.2 + l / p.1) (l / p.1), p.2 + l / p.1) := by
  have hl' : (l : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hl
  rw [coordinate_eq_inv_add_remainder hs hη
    (fun h => he (by simpa using neg_mem h)) (by rwa [add_comm]), blend, h]
  simp only [Complex.ofReal_one, one_mul, inv_div, mul_add]
  field_simp

/-- **The blend is close to the identity with its derivative, in the scaled norm.** -/
theorem exists_blend_close {δ : ℝ} (hδ : 0 < δ) {B : ℝ} (hB : 0 ≤ B) :
    ∃ ε > 0, ∃ K ≥ 0, ∀ (l : ℝ) (β : ℂ → ℝ) (p : ℂ × ℂ), 0 < l → p.1 ≠ 0 →
      l ≤ ε * ‖p.1‖ → p.2 ∈ offLattice L δ → β p.1 ∈ Icc (0 : ℝ) 1 →
      DifferentiableAt ℝ β p.1 → ‖fderiv ℝ β p.1‖ * ‖p.1‖ ≤ B →
      ‖(blend L l β p).1 - p.1‖ ≤ K * (l / ‖p.1‖) * l ∧
      ‖(blend L l β p).2 - p.2‖ ≤ l / ‖p.1‖ ∧
      ∃ D : ℂ × ℂ →L[ℝ] ℂ × ℂ,
        HasFDerivAt (blend L l β) (ContinuousLinearMap.id ℝ (ℂ × ℂ) + D) p ∧
        ∀ v, scaledNorm ‖p.1‖ (D v) ≤ K * (l / ‖p.1‖) * scaledNorm ‖p.1‖ v := by
  obtain ⟨ρ, hρ, -, hρ1, C, hC, hR⟩ := exists_bound_remainder (L := L) (half_pos hδ)
  refine ⟨min ρ (δ / 2), lt_min hρ (half_pos hδ), (C + 1) * (2 * B + 2), by positivity,
    fun l β p hl hp hlp he hβ hβd hβB => ?_⟩
  set r := ‖p.1‖ with hr
  have hrpos : 0 < r := norm_pos_iff.2 hp
  set ε := l / r with hε
  have hεpos : 0 < ε := div_pos hl hrpos
  have hεle : ε ≤ min ρ (δ / 2) := (div_le_iff₀ hrpos).2 hlp
  have hε1 : ε ≤ 1 := hεle.trans ((min_le_left _ _).trans hρ1)
  set b : ℂ × ℂ → ℂ := fun q => (β q.1 : ℂ) with hb
  set η : ℂ × ℂ → ℂ := fun q => (l : ℂ) / q.1 with hη
  set s : ℂ × ℂ → ℂ := fun q => q.2 + b q * η q with hs
  set R : ℂ × ℂ → ℂ := fun q => remainder L q.1 q.2 with hRdef
  have hb1 : ‖b p‖ ≤ 1 := by
    simp only [hb, Complex.norm_real, Real.norm_of_nonneg hβ.1]
    exact hβ.2
  have hηn : ‖η p‖ = ε := by simp [hη, hε, hr, abs_of_pos hl]
  have hbη : ‖b p * η p‖ ≤ ε := by
    rw [norm_mul, hηn]
    exact mul_le_of_le_one_left hεpos.le hb1
  have hsmem : s p ∈ offLattice L (δ / 2) := by
    have h := mem_offLattice_of_norm_sub_le he (t := s p) (ε := δ / 2)
      (by simpa [hs] using hbη.trans (hεle.trans (min_le_right _ _)))
    rwa [sub_half] at h
  obtain ⟨hRa, hRv, hRd⟩ := hR (s p) hsmem (η p) (hηn.le.trans (hεle.trans (min_le_left _ _)))
  rw [hηn] at hRv
  have hblend : blend L l β = fun q => (q.1 + b q * (l * R (s q, η q)), q.2 + b q * η q) := rfl
  -- derivatives
  set db : ℂ × ℂ →L[ℝ] ℂ :=
    Complex.ofRealCLM.comp ((fderiv ℝ β p.1).comp (ContinuousLinearMap.fst ℝ ℂ ℂ)) with hdb
  have hbd : HasFDerivAt b db p :=
    Complex.ofRealCLM.hasFDerivAt.comp p (hβd.hasFDerivAt.comp p hasFDerivAt_fst)
  set dη : ℂ × ℂ →L[ℝ] ℂ :=
    (-(l : ℂ) / p.1 ^ 2) • ContinuousLinearMap.fst ℝ ℂ ℂ with hdη
  have hηd : HasFDerivAt η dη p := by
    have h : HasDerivAt (fun z : ℂ => (l : ℂ) / z) (-(l : ℂ) / p.1 ^ 2) p.1 :=
      ((hasDerivAt_const p.1 (l : ℂ)).fun_div (hasDerivAt_id p.1) hp).congr_deriv (by simp)
    refine ((h.hasFDerivAt.restrictScalars ℝ).comp p hasFDerivAt_fst).congr_fderiv ?_
    ext v <;> simp [dη, mul_comm]
  set dt : ℂ × ℂ →L[ℝ] ℂ := b p • dη + η p • db with hdt
  have htd : HasFDerivAt (fun q => b q * η q) dt p := hbd.mul hηd
  set dR : ℂ × ℂ →L[ℝ] ℂ :=
    ((fderiv ℂ R (s p, η p)).restrictScalars ℝ).comp
      ((ContinuousLinearMap.snd ℝ ℂ ℂ + dt).prod dη) with hdR
  have hRdd : HasFDerivAt (fun q => R (s q, η q)) dR p := by
    have hh : HasFDerivAt R ((fderiv ℂ R (s p, η p)).restrictScalars ℝ) (s p, η p) :=
      hRa.differentiableAt.hasFDerivAt.restrictScalars ℝ
    have hin : HasFDerivAt (fun q => (s q, η q))
        ((ContinuousLinearMap.snd ℝ ℂ ℂ + dt).prod dη) p :=
      ((hasFDerivAt_snd (𝕜 := ℝ)).fun_add htd).prodMk hηd
    exact hh.comp p hin
  set df : ℂ × ℂ →L[ℝ] ℂ := b p • ((l : ℂ) • dR) + ((l : ℂ) * R (s p, η p)) • db with hdf
  have hfd : HasFDerivAt (fun q => b q * ((l : ℂ) * R (s q, η q))) df p :=
    hbd.mul (hRdd.const_mul (l : ℂ))
  refine ⟨?_, ?_, df.prod dt, ?_, fun v => ?_⟩
  · rw [hblend]
    simp only [add_sub_cancel_left, norm_mul, Complex.norm_real, Real.norm_of_nonneg hl.le]
    calc ‖b p‖ * (l * ‖R (s p, η p)‖) ≤ 1 * (l * (C * ε)) := by gcongr
      _ = C * ε * l := by ring
      _ ≤ (C + 1) * (2 * B + 2) * ε * l := by gcongr; nlinarith
  · rw [hblend]
    simpa [hε] using hbη
  · rw [hblend]
    refine ((hasFDerivAt_fst.add hfd).prodMk (hasFDerivAt_snd.add htd)).congr_fderiv ?_
    ext v <;> simp
  · set a := ‖v.1‖ / r with ha
    set N := scaledNorm r v with hN
    have ha0 : 0 ≤ a := by positivity
    have haN : a ≤ N := le_max_left _ _
    have hv2 : ‖v.2‖ ≤ N := le_max_right _ _
    have hN0 : 0 ≤ N := ha0.trans haN
    have h1 : ‖db v‖ ≤ B * a := by
      simp only [hdb, ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_fst',
        Complex.ofRealCLM_apply, Complex.norm_real]
      refine (ContinuousLinearMap.le_opNorm _ _).trans ?_
      rw [ha, mul_div_assoc', le_div_iff₀ hrpos, mul_right_comm]
      exact mul_le_mul_of_nonneg_right hβB (norm_nonneg _)
    have h2 : ‖dη v‖ = ε * a := by
      simp only [hdη, smul_apply, ContinuousLinearMap.coe_fst', smul_eq_mul,
        norm_mul, norm_div, norm_neg, norm_pow, Complex.norm_real, Real.norm_of_nonneg hl.le,
        hε, ha, ← hr]
      field_simp
    have h3 : ‖dt v‖ ≤ (B + 1) * ε * a := by
      simp only [hdt, add_apply, smul_apply, smul_eq_mul]
      refine (norm_add_le _ _).trans ?_
      rw [norm_mul, norm_mul, h2, hηn]
      calc ‖b p‖ * (ε * a) + ε * ‖db v‖ ≤ 1 * (ε * a) + ε * (B * a) := by gcongr
        _ = (B + 1) * ε * a := by ring
    have h4 : ‖dR v‖ ≤ C * ((B + 2) * N) := by
      simp only [hdR, ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_restrictScalars']
      refine (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul hRd ?_ (norm_nonneg _) hC)
      simp only [ContinuousLinearMap.prod_apply, Prod.norm_def, add_apply,
        ContinuousLinearMap.coe_snd', h2]
      have hεN : ε * a ≤ N := (mul_le_of_le_one_left ha0 hε1).trans haN
      refine max_le ((norm_add_le _ _).trans ?_) ?_
      · calc ‖v.2‖ + ‖dt v‖ ≤ N + (B + 1) * (ε * a) := by rw [← mul_assoc]; gcongr
          _ ≤ N + (B + 1) * N := by gcongr
          _ = (B + 2) * N := by ring
      · nlinarith
    have h5 : ‖df v‖ ≤ l * (C * ((2 * B + 2) * N)) := by
      simp only [hdf, add_apply, smul_apply, smul_eq_mul]
      refine (norm_add_le _ _).trans ?_
      have hln : ‖(l : ℂ)‖ = l := by rw [Complex.norm_real, Real.norm_of_nonneg hl.le]
      simp only [norm_mul, hln]
      calc ‖b p‖ * (l * ‖dR v‖) + l * ‖R (s p, η p)‖ * ‖db v‖
          ≤ 1 * (l * (C * ((B + 2) * N))) + l * (C * 1) * (B * N) := by
            gcongr
            · exact hRv.trans (by gcongr)
            · exact h1.trans (by gcongr)
        _ = l * (C * ((2 * B + 2) * N)) := by ring
    simp only [scaledNorm, ContinuousLinearMap.prod_apply]
    refine max_le ?_ ?_
    · calc ‖df v‖ / r ≤ l * (C * ((2 * B + 2) * N)) / r := by gcongr
        _ = C * (2 * B + 2) * ε * N := by rw [hε]; ring
        _ ≤ (C + 1) * (2 * B + 2) * ε * N := by gcongr; linarith
    · calc ‖dt v‖ ≤ (B + 1) * ε * N := h3.trans (by gcongr)
        _ ≤ (C + 1) * (2 * B + 2) * ε * N := by gcongr; nlinarith

/-- A small perturbation of the identity, and every point on the segment to it, is bijective. -/
theorem bijective_id_add_smul {r c t : ℝ} (hr : 0 < r) (hc : c < 1) (ht : t ∈ Icc (0 : ℝ) 1)
    {D : ℂ × ℂ →L[ℝ] ℂ × ℂ} (hD : ∀ v, scaledNorm r (D v) ≤ c * scaledNorm r v) :
    Function.Bijective (ContinuousLinearMap.id ℝ (ℂ × ℂ) + t • D) := by
  have hinj : Function.Injective (ContinuousLinearMap.id ℝ (ℂ × ℂ) + t • D) := by
    refine (injective_iff_map_eq_zero _).2 fun v hv => ?_
    simp only [add_apply, ContinuousLinearMap.id_apply,
      smul_apply] at hv
    have heq : v = (-t) • D v := by rw [neg_smul]; exact eq_neg_of_add_eq_zero_left hv
    have h1 : scaledNorm r ((-t) • D v) = t * scaledNorm r (D v) := by
      simp [scaledNorm, abs_of_nonneg ht.1, mul_max_of_nonneg _ _ ht.1, mul_div_assoc]
    have h2 := hD v
    have h0 : 0 ≤ scaledNorm r (D v) := le_max_of_le_right (norm_nonneg _)
    have h3 : scaledNorm r v ≤ c * scaledNorm r v := by
      have hv' : scaledNorm r v = t * scaledNorm r (D v) := (congrArg _ heq).trans h1
      nlinarith [ht.2]
    have h4 : scaledNorm r v ≤ 0 := by nlinarith
    obtain ⟨h5, h6⟩ := max_le_iff.1 h4
    refine Prod.ext ?_ (norm_le_zero_iff.1 h6)
    rw [div_le_iff₀ hr, zero_mul] at h5
    exact norm_le_zero_iff.1 h5
  have hinj' : Function.Injective (ContinuousLinearMap.id ℝ (ℂ × ℂ) + t • D).toLinearMap := hinj
  exact ⟨hinj, LinearMap.injective_iff_surjective.1 hinj'⟩

/-- **The blend is injective on the pairs deep in the neck.** -/
theorem exists_blend_injective {δ : ℝ} (hδ : 0 < δ) {B : ℝ} (hB : 0 ≤ B) :
    ∃ ε > 0, ∀ (l : ℝ) (β : ℂ → ℝ), 0 < l → (∀ z, β z ∈ Icc (0 : ℝ) 1) →
      (∀ z : ℂ, z ≠ 0 → DifferentiableAt ℝ β z ∧ ‖fderiv ℝ β z‖ * ‖z‖ ≤ B) →
      ∀ p q : ℂ × ℂ, p.1 ≠ 0 → q.1 ≠ 0 → l ≤ ε * ‖p.1‖ → l ≤ ε * ‖q.1‖ →
        p.2 ∈ offLattice L δ → q.2 ∈ offLattice L δ →
        (blend L l β q).1 = (blend L l β p).1 →
        (blend L l β q).2 - (blend L l β p).2 ∈ L.lattice →
        q.1 = p.1 ∧ q.2 - p.2 ∈ L.lattice := by
  obtain ⟨ε₀, hε₀, K, hK, hclose⟩ := exists_blend_close (L := L) (half_pos hδ) hB
  set ε := min (ε₀ / 2) (min (δ / 4) (min (1 / 2) (1 / (16 * (K + 1))))) with hεdef
  have hε : 0 < ε := lt_min (half_pos hε₀) (lt_min (by positivity) (lt_min (by norm_num)
    (by positivity)))
  have he0 : ε ≤ ε₀ / 2 := min_le_left _ _
  have he1 : ε ≤ δ / 4 := (min_le_right _ _).trans (min_le_left _ _)
  have he2 : ε ≤ 1 / 2 := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have he3 : 16 * (K + 1) * ε ≤ 1 := by
    have := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)) (a := ε)
    rwa [le_div_iff₀ (by positivity), mul_comm] at this
  refine ⟨ε, hε, fun l β hl hβ hβd p q₀ hp hq hlp hlq hpe hqe h1 h2 => ?_⟩
  -- move the second point to the same lift
  set m : L.lattice := ⟨_, h2⟩
  set q : ℂ × ℂ := (q₀.1, q₀.2 + -(m : ℂ)) with hqdef
  have hbq : blend L l β q = blend L l β p := by
    have h := blend_add_coe (L := L) l β q₀ (-m)
    rw [NegMemClass.coe_neg] at h
    rw [hqdef, h]
    refine Prod.ext h1 ?_
    show (blend L l β q₀).2 + -((blend L l β q₀).2 - (blend L l β p).2) = _
    ring
  have hqe' : q.2 ∈ offLattice L δ := by
    have := sub_mem_offLattice hqe m.2
    simpa [hqdef, sub_eq_add_neg] using this
  have hhalf : ∀ {z : ℂ}, z ∈ offLattice L δ → z ∈ offLattice L (δ / 2) := fun hz =>
    mem_offLattice.2 fun n hn => (by linarith : δ / 2 ≤ δ).trans (mem_offLattice.1 hz n hn)
  obtain ⟨hpa, hpb, -⟩ := hclose l β p hl hp (hlp.trans (by gcongr; linarith)) (hhalf hpe)
    (hβ _) (hβd _ hp).1 (hβd _ hp).2
  obtain ⟨hqa, hqb, -⟩ := hclose l β q hl hq (hlq.trans (by
    show ε * ‖q₀.1‖ ≤ ε₀ * ‖q.1‖
    gcongr; linarith)) (hhalf hqe') (hβ _) (hβd _ hq).1 (hβd _ hq).2
  rw [hbq] at hqa hqb
  set r := ‖p.1‖ with hr
  have hrpos : 0 < r := norm_pos_iff.2 hp
  have hqpos : 0 < ‖q.1‖ := norm_pos_iff.2 hq
  have hεp : l / r ≤ ε := (div_le_iff₀ hrpos).2 hlp
  have hεq : l / ‖q.1‖ ≤ ε := (div_le_iff₀ hqpos).2 hlq
  set Δ := q - p with hΔ
  have hΔ1 : ‖Δ.1‖ ≤ r / 2 := by
    have h := (norm_sub_le_norm_sub_add_norm_sub q.1 (blend L l β p).1 p.1).trans
      (add_le_add (by rwa [norm_sub_rev]) hpa : _ ≤ K * (l / ‖q.1‖) * l + K * (l / r) * l)
    refine h.trans ?_
    calc K * (l / ‖q.1‖) * l + K * (l / r) * l ≤ K * ε * (ε * r) + K * ε * (ε * r) := by gcongr
      _ = (2 * K * ε) * ε * r := by ring
      _ ≤ (1 / 8) * 1 * r := by gcongr <;> nlinarith
      _ ≤ r / 2 := by linarith
  have hΔ2 : ‖Δ.2‖ ≤ δ / 2 := by
    have h := (norm_sub_le_norm_sub_add_norm_sub q.2 (blend L l β p).2 p.2).trans
      (add_le_add (by rwa [norm_sub_rev]) hpb : _ ≤ l / ‖q.1‖ + l / r)
    exact h.trans (by linarith)
  -- along the segment
  set γ : ℝ → ℂ × ℂ := fun t => p + t • Δ with hγ
  set N := scaledNorm r Δ with hN
  set F : ℂ × ℂ → ℂ × ℂ := fun x => blend L l β x - x with hF
  have hseg : ∀ t ∈ Icc (0 : ℝ) 1, ∃ D : ℂ × ℂ →L[ℝ] ℂ × ℂ,
      HasDerivAt (F ∘ γ) (D Δ) t ∧ ‖(D Δ).1‖ ≤ 8 * K * ε * r * N ∧
        ‖(D Δ).2‖ ≤ 8 * K * ε * N := by
    intro t ht
    have htΔ : ∀ w : ℂ, ‖t • w‖ ≤ ‖w‖ := fun w => by
      rw [norm_smul, Real.norm_of_nonneg ht.1]
      exact mul_le_of_le_one_left (norm_nonneg _) ht.2
    have hγ1 : r / 2 ≤ ‖(γ t).1‖ ∧ ‖(γ t).1‖ ≤ 2 * r := by
      have h := htΔ Δ.1
      have hh := norm_sub_norm_le p.1 (-(t • Δ.1))
      have hh' := norm_add_le p.1 (t • Δ.1)
      rw [norm_neg, sub_neg_eq_add] at hh
      simp only [hγ, Prod.fst_add, Prod.smul_fst]
      constructor <;> linarith
    have hpos : 0 < ‖(γ t).1‖ := lt_of_lt_of_le (half_pos hrpos) hγ1.1
    have hne : (γ t).1 ≠ 0 := norm_pos_iff.1 hpos
    have hoff : (γ t).2 ∈ offLattice L (δ / 2) := by
      have h := mem_offLattice_of_norm_sub_le hpe (t := (γ t).2) (ε := δ / 2)
        (by simpa [hγ] using (htΔ Δ.2).trans hΔ2)
      rwa [sub_half] at h
    have hl2 : l ≤ ε₀ * ‖(γ t).1‖ := by
      calc l ≤ ε * r := hlp
        _ ≤ (ε₀ / 2) * (2 * ‖(γ t).1‖) := by gcongr; linarith [hγ1.1]
        _ = ε₀ * ‖(γ t).1‖ := by ring
    obtain ⟨-, -, D, hD, hDle⟩ := hclose l β (γ t) hl hne hl2 hoff (hβ _) (hβd _ hne).1
      (hβd _ hne).2
    have hγd : HasDerivAt γ Δ t := by
      simpa [hγ] using ((hasDerivAt_id t).smul_const Δ).const_add p
    have hFd : HasFDerivAt F D (γ t) := by
      refine (hD.sub (hasFDerivAt_id (γ t))).congr_fderiv ?_
      simp
    refine ⟨D, hFd.comp_hasDerivAt t hγd, ?_⟩
    have hle : scaledNorm ‖(γ t).1‖ Δ ≤ 2 * N := by
      refine max_le ?_ ?_
      · calc ‖Δ.1‖ / ‖(γ t).1‖ ≤ ‖Δ.1‖ / (r / 2) := by gcongr; exact hγ1.1
          _ = 2 * (‖Δ.1‖ / r) := by ring
          _ ≤ 2 * N := by gcongr; exact le_max_left _ _
      · have : ‖Δ.2‖ ≤ N := le_max_right _ _
        linarith [norm_nonneg Δ.2]
    have hq2 : l / ‖(γ t).1‖ ≤ 2 * ε := by
      rw [div_le_iff₀ hpos]
      calc l ≤ ε * r := hlp
        _ ≤ ε * (2 * ‖(γ t).1‖) := by gcongr; linarith [hγ1.1]
        _ = 2 * ε * ‖(γ t).1‖ := by ring
    have hb : scaledNorm ‖(γ t).1‖ (D Δ) ≤ 4 * K * ε * N := by
      calc _ ≤ K * (l / ‖(γ t).1‖) * scaledNorm ‖(γ t).1‖ Δ := hDle Δ
        _ ≤ K * (2 * ε) * (2 * N) := by
          gcongr
          exact le_max_of_le_right (norm_nonneg _)
        _ = 4 * K * ε * N := by ring
    obtain ⟨hb1, hb2⟩ := max_le_iff.1 hb
    have hN0 : 0 ≤ N := le_max_of_le_right (norm_nonneg _)
    constructor
    · rw [div_le_iff₀ hpos] at hb1
      calc ‖(D Δ).1‖ ≤ 4 * K * ε * N * ‖(γ t).1‖ := hb1
        _ ≤ 4 * K * ε * N * (2 * r) := by gcongr; exact hγ1.2
        _ = 8 * K * ε * r * N := by ring
    · calc ‖(D Δ).2‖ ≤ 4 * K * ε * N := hb2
        _ ≤ 8 * K * ε * N := by gcongr; norm_num
  choose! D hDd hD1 hD2 using hseg
  have hends : (F ∘ γ) 1 - (F ∘ γ) 0 = -Δ := by
    simp only [Function.comp_apply, hγ, hF, one_smul, zero_smul, add_zero, hΔ, add_sub_cancel,
      hbq]
    abel
  have e1 := norm_image_sub_le_of_norm_deriv_le_segment_01'
    (f := fun t => ((F ∘ γ) t).1) (f' := fun t => (D t Δ).1)
    (fun t ht => ((ContinuousLinearMap.fst ℝ ℂ ℂ).hasFDerivAt.comp_hasDerivAt t
      (hDd t ht)).hasDerivWithinAt)
    (fun t ht => hD1 t (Ico_subset_Icc_self ht))
  have e2 := norm_image_sub_le_of_norm_deriv_le_segment_01'
    (f := fun t => ((F ∘ γ) t).2) (f' := fun t => (D t Δ).2)
    (fun t ht => ((ContinuousLinearMap.snd ℝ ℂ ℂ).hasFDerivAt.comp_hasDerivAt t
      (hDd t ht)).hasDerivWithinAt)
    (fun t ht => hD2 t (Ico_subset_Icc_self ht))
  rw [show ((F ∘ γ) 1).1 - ((F ∘ γ) 0).1 = -Δ.1 from congrArg Prod.fst hends, norm_neg] at e1
  rw [show ((F ∘ γ) 1).2 - ((F ∘ γ) 0).2 = -Δ.2 from congrArg Prod.snd hends, norm_neg] at e2
  have hN1 : N ≤ 8 * K * ε * N :=
    max_le ((div_le_iff₀ hrpos).2 (e1.trans_eq (by ring))) e2
  have hN0 : N ≤ 0 := by nlinarith
  obtain ⟨hz1, hz2⟩ := max_le_iff.1 hN0
  rw [div_le_iff₀ hrpos, zero_mul] at hz1
  have hzero1 : q.1 = p.1 := sub_eq_zero.1 (norm_le_zero_iff.1 hz1)
  have hzero2 : q.2 = p.2 := sub_eq_zero.1 (norm_le_zero_iff.1 hz2)
  refine ⟨hzero1, ?_⟩
  have : q₀.2 - p.2 = (m : ℂ) := by
    rw [← hzero2, hqdef]
    ring
  rw [this]
  exact m.2

/-- The blend is as smooth as the cut-off. -/
theorem contDiffAt_blend {n : ℕ∞} {l : ℝ} {β : ℂ → ℝ} {p : ℂ × ℂ} (hβ : ContDiffAt ℝ n β p.1)
    (hp : p.1 ≠ 0)
    (hR : AnalyticAt ℂ (fun q : ℂ × ℂ => remainder L q.1 q.2)
      (p.2 + β p.1 * (l / p.1), l / p.1)) :
    ContDiffAt ℝ n (blend L l β) p := by
  have hb : ContDiffAt ℝ n (fun q : ℂ × ℂ => (β q.1 : ℂ)) p :=
    Complex.ofRealCLM.contDiff.contDiffAt.comp p (hβ.comp p contDiffAt_fst)
  have hη : ContDiffAt ℝ n (fun q : ℂ × ℂ => (l : ℂ) / q.1) p :=
    (contDiffAt_const (c := (l : ℂ))).mul (contDiffAt_fst.inv hp) |>.congr_of_eventuallyEq
      (Eventually.of_forall fun q => div_eq_mul_inv _ _)
  have hin : ContDiffAt ℝ n
      (fun q : ℂ × ℂ => (q.2 + β q.1 * ((l : ℂ) / q.1), (l : ℂ) / q.1)) p :=
    (contDiffAt_snd.add (hb.mul hη)).prodMk hη
  have hout : ContDiffAt ℝ n (fun q : ℂ × ℂ =>
      remainder L (q.2 + β q.1 * ((l : ℂ) / q.1)) ((l : ℂ) / q.1)) p :=
    ContDiffAt.comp (g := fun q : ℂ × ℂ => remainder L q.1 q.2) p
      (hR.contDiffAt.restrict_scalars ℝ) hin
  exact (contDiffAt_fst.add (hb.mul (contDiffAt_const.mul hout))).prodMk
    (contDiffAt_snd.add (hb.mul hη))

/-- Where the cut-off is constant the blend is holomorphic. -/
theorem differentiableAt_blend {l c : ℝ} {β : ℂ → ℝ} {p : ℂ × ℂ} (h : ∀ᶠ z in 𝓝 p.1, β z = c)
    (hp : p.1 ≠ 0)
    (hR : AnalyticAt ℂ (fun q : ℂ × ℂ => remainder L q.1 q.2)
      (p.2 + c * (l / p.1), l / p.1)) :
    DifferentiableAt ℂ (blend L l β) p := by
  have hη : DifferentiableAt ℂ (fun q : ℂ × ℂ => (l : ℂ) / q.1) p := by fun_prop (disch := exact hp)
  have hin : DifferentiableAt ℂ
      (fun q : ℂ × ℂ => (q.2 + c * ((l : ℂ) / q.1), (l : ℂ) / q.1)) p :=
    (differentiableAt_snd.add (hη.const_mul _)).prodMk hη
  have hout : DifferentiableAt ℂ (fun q : ℂ × ℂ =>
      remainder L (q.2 + c * ((l : ℂ) / q.1)) ((l : ℂ) / q.1)) p :=
    DifferentiableAt.comp (g := fun q : ℂ × ℂ => remainder L q.1 q.2) p hR.differentiableAt hin
  have hf1 : DifferentiableAt ℂ (fun q : ℂ × ℂ =>
      (q.1 + c * (l * remainder L (q.2 + c * ((l : ℂ) / q.1)) ((l : ℂ) / q.1)),
        q.2 + c * ((l : ℂ) / q.1))) p :=
    (differentiableAt_fst.fun_add ((hout.const_mul (l : ℂ)).const_mul (c : ℂ))).prodMk
      (differentiableAt_snd.fun_add (hη.const_mul (c : ℂ)))
  refine hf1.congr_of_eventuallyEq ?_
  filter_upwards [continuousAt_fst.eventually h] with q hq
  simp [blend, hq]

/-- At a pair of two distinct points the derivative of the coordinate is not zero. -/
theorem deriv_coordinate_ne_zero {s η : ℂ} (hs : s ∉ L.lattice) (h₀ : η ∉ L.lattice)
    (h₁ : η - s ∉ L.lattice) (h₂ : η + η - s ∉ L.lattice) :
    deriv (fun z => coordinate L s z) η ≠ 0 := by
  unfold coordinate
  rw [deriv_sub_const, deriv_comp_sub_const (fun w => value L (s / 2) w)]
  refine deriv_ne_zero (by rwa [add_halves]) ?_ ?_ ?_
  · rwa [show η - s / 2 + (η - s / 2) = η + η - s by ring]
  · rwa [sub_sub, add_halves]
  · rwa [sub_add_cancel]

/-- Near a double pair the coordinate is an analytic function of the sum and the square of half
the difference, with non-zero derivative in the square. -/
theorem exists_coordinate_descent {s η₀ : ℂ} (hs : s ∉ L.lattice)
    (h₂ : η₀ + η₀ - s ∈ L.lattice) :
    ∃ Φ : ℂ × ℂ → ℂ, AnalyticAt ℂ Φ (s, 0) ∧
      (∀ᶠ p in 𝓝 (s, (0 : ℂ)),
        coordinate L p.1 (η₀ + (p.1 - s) / 2 + p.2) = Φ (p.1, p.2 ^ 2)) ∧
      deriv (fun u => Φ (s, u)) 0 ≠ 0 := by
  have ha : s / 2 + s / 2 ∉ L.lattice := by rwa [add_halves]
  have hw : η₀ - s / 2 + (η₀ - s / 2) ∈ L.lattice := by
    rwa [show η₀ - s / 2 + (η₀ - s / 2) = η₀ + η₀ - s by ring]
  obtain ⟨Φ, hΦ, hev, hd⟩ := exists_descent ha hw
  set k : ℂ → ℂ := fun t =>
    deriv L.derivWeierstrassP (t / 2) / (2 * L.derivWeierstrassP (t / 2)) with hk
  have hka : AnalyticAt ℂ k s := by
    have hD := L.analyticOnNhd_derivWeierstrassP _ (notMem_of_add_self ha)
    exact (AnalyticAt.comp (g := deriv L.derivWeierstrassP) (f := fun t : ℂ => t / 2) hD.deriv
      (by fun_prop)).div (analyticAt_const.mul (AnalyticAt.comp (g := L.derivWeierstrassP)
        (f := fun t : ℂ => t / 2) hD (by fun_prop)))
      (mul_ne_zero two_ne_zero (derivWeierstrassP_ne_zero ha))
  refine ⟨fun p => Φ (p.1 / 2, p.2) - k p.1, ?_, ?_, ?_⟩
  · exact (AnalyticAt.comp (g := Φ) (f := fun p : ℂ × ℂ => (p.1 / 2, p.2)) (by simpa using hΦ)
      (analyticAt_fst.div_const.prod analyticAt_snd)).sub
        (AnalyticAt.comp (g := k) (f := fun p : ℂ × ℂ => p.1) hka analyticAt_fst)
  · have ht : Tendsto (fun p : ℂ × ℂ => (p.1 / 2, p.2)) (𝓝 (s, (0 : ℂ))) (𝓝 (s / 2, 0)) :=
      ((continuous_fst.div_const 2).prodMk continuous_snd).tendsto' _ _ rfl
    filter_upwards [ht.eventually hev] with p hp
    rw [coordinate, ← hp, show η₀ + (p.1 - s) / 2 + p.2 - p.1 / 2 = η₀ - s / 2 + p.2 by ring]
  · simp only [deriv_sub_const]
    exact hd

end FloerAnalysis.PairBlend
