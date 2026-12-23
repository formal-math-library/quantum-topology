/-
The only point of an unordered tuple in a coordinate disc, and its motion in the disc.
-/
import Canon.Lemmas.FloerAnalysis.GenericCurves.PointsInDisc
import Canon.Lemmas.FloerAnalysis.GenericCurves.RemovePoint

/-!
# The only point of a tuple in a disc

The tuples with one point in a coordinate disc form an open set.  The coordinate of this point is a
holomorphic function of the tuple, and the tuple with this point moved depends holomorphically on
the tuple and the motion.

## Main result

* `FloerAnalysis.GenericCurves.onePoint_props`
-/

open Filter Metric Set SymmetricProductSpace Topology

open scoped Manifold ContDiff

namespace FloerAnalysis.GenericCurves

variable {S : Type*} [TopologicalSpace S] {d : ℕ} {φ : OpenPartialHomeomorph S ℂ} {c : ℂ} {r : ℝ}

open Classical in
theorem mem_onePoint_iff {s : SymmetricProductSpace S d} : s ∈ onePoint φ c r d ↔
    (∀ p ∈ points s, p ∈ φ.source → ‖φ p - c‖ ≠ r) ∧
      (points s).countP (fun p => p ∈ φ.source ∧ ‖φ p - c‖ < r) = 1 := by
  constructor
  · rintro ⟨p, t, hs, hp, hp', ht⟩
    have ht' : t.countP (fun p => p ∈ φ.source ∧ ‖φ p - c‖ < r) = 0 :=
      Multiset.countP_eq_zero.2 fun q hq h => h.2.not_gt (ht q hq h.1)
    refine ⟨fun q hq hq' => ?_, by rw [hs, Multiset.countP_cons_of_pos _ ⟨hp, hp'⟩, ht']⟩
    rw [hs, Multiset.mem_cons] at hq
    obtain rfl | hq := hq
    · exact hp'.ne
    · exact (ht q hq hq').ne'
  · rintro ⟨h₁, h₂⟩
    obtain ⟨p, hp, hp'⟩ := Multiset.countP_pos.1 (h₂.symm ▸ one_pos)
    obtain ⟨t, ht⟩ := Multiset.exists_cons_of_mem hp
    rw [ht, Multiset.countP_cons_of_pos (p := fun p => p ∈ φ.source ∧ ‖φ p - c‖ < r) _ hp',
      add_eq_right, Multiset.countP_eq_zero] at h₂
    exact ⟨p, t, ht, hp'.1, hp'.2, fun q hq hq' => lt_of_le_of_ne (not_lt.1 fun h =>
      h₂ q hq ⟨hq', h⟩) (h₁ q (ht ▸ Multiset.mem_cons_of_mem hq) hq').symm⟩

theorem isOpen_onePoint [T2Space S] (hc : closedBall c r ⊆ φ.target) :
    IsOpen (onePoint φ c r d) := by
  refine isOpen_iff_eventually.2 fun s hs => ?_
  rw [mem_onePoint_iff] at hs
  filter_upwards [eventually_countP_eq hc hs.1] with t ht
  exact mem_onePoint_iff.2 ⟨ht.1, ht.2.trans hs.2⟩

theorem coordinate_eq {s : SymmetricProductSpace S d} {p : S} {t : Multiset S}
    (hs : points s = p ::ₘ t) (hp : p ∈ φ.source) (hp' : ‖φ p - c‖ < r)
    (ht : ∀ q ∈ t, q ∈ φ.source → r < ‖φ q - c‖) : coordinate φ c r s = φ p - c := by
  rw [coordinate, hs, Multiset.map_cons, Multiset.sum_cons, if_pos ⟨hp, hp'⟩, add_eq_left]
  refine Multiset.sum_eq_zero fun x hx => ?_
  obtain ⟨q, hq, rfl⟩ := Multiset.mem_map.1 hx
  exact if_neg fun h => h.2.not_gt (ht q hq h.1)

/-- A point of a tuple in a disc which contains only one point of it. -/
theorem coordinate_eq_of_mem {s : SymmetricProductSpace S d} {p : S} (hs : s ∈ onePoint φ c r d)
    (hp : p ∈ points s) (hpφ : p ∈ φ.source) (hpc : ‖φ p - c‖ < r) :
    coordinate φ c r s = φ p - c := by
  obtain ⟨q, t, hqt, hq, hq', ht⟩ := hs
  rw [hqt, Multiset.mem_cons] at hp
  obtain rfl := hp.resolve_right fun h => hpc.not_gt (ht p h hpφ)
  exact coordinate_eq hqt hq hq' ht

/-- The only point of a tuple in a disc. -/
theorem exists_points_eq_cons_coordinate {s : SymmetricProductSpace S d} {p : S}
    (hs : s ∈ onePoint φ c r d) (hp : p = φ.symm (c + coordinate φ c r s)) :
    ∃ t, points s = p ::ₘ t ∧ p ∈ φ.source ∧ ‖φ p - c‖ < r ∧
      ∀ q ∈ t, q ∈ φ.source → r < ‖φ q - c‖ := by
  obtain ⟨q, t, hqt, hq, hq', ht⟩ := hs
  obtain rfl : p = q := by rw [hp, coordinate_eq hqt hq hq' ht, add_sub_cancel, φ.left_inv hq]
  exact ⟨t, hqt, hq, hq', ht⟩

/-- A simple point of a tuple is its only point in a small disc. -/
theorem exists_mem_onePoint {s : SymmetricProductSpace S d} {p : S} (hs : (points s).Nodup)
    (hp : p ∈ points s) (hpφ : p ∈ φ.source) :
    ∃ r > 0, closedBall (φ p) r ⊆ φ.target ∧ s ∈ onePoint φ (φ p) r d := by
  classical
  obtain ⟨t, ht⟩ := Multiset.exists_cons_of_mem hp
  rw [ht, Multiset.nodup_cons] at hs
  obtain ⟨r₀, hr₀, hsub⟩ := nhds_basis_closedBall.mem_iff.1
    (φ.open_target.mem_nhds (φ.map_source hpφ))
  have h1 : ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ q ∈ t.toFinset, q ∈ φ.source → r < ‖φ q - φ p‖ := by
    rw [Filter.eventually_all_finset]
    intro q hq
    by_cases hqφ : q ∈ φ.source
    · have h2 : φ q ≠ φ p := fun h => hs.1 (φ.injOn hqφ hpφ h ▸ Multiset.mem_toFinset.1 hq)
      filter_upwards [nhdsWithin_le_nhds (gt_mem_nhds (norm_pos_iff.2 (sub_ne_zero.2 h2)))]
        with r hr _ using hr
    · exact .of_forall fun r h => (hqφ h).elim
  obtain ⟨r, h2, hr⟩ := (h1.and (Ioc_mem_nhdsGT hr₀)).exists
  exact ⟨r, hr.1, (closedBall_subset_closedBall hr.2).trans hsub, p, t, ht, hpφ,
    by simpa using hr.1, fun q hq => h2 q (Multiset.mem_toFinset.2 hq)⟩

theorem points_moveIn {s : SymmetricProductSpace S d} {p : S} {t : Multiset S}
    (hs : points s = p ::ₘ t) (hp : p ∈ φ.source) (hp' : ‖φ p - c‖ < r)
    (ht : ∀ q ∈ t, q ∈ φ.source → r < ‖φ q - c‖) (z : ℂ) :
    points (moveIn φ c r z s) = φ.symm (φ p + z) ::ₘ t := by
  rw [moveIn, points_map, hs, Multiset.map_cons, shift, if_pos hp, if_pos hp']
  refine congrArg _ ((Multiset.map_congr rfl fun q hq => ?_).trans (Multiset.map_id t))
  by_cases h : q ∈ φ.source
  · rw [shift, if_pos h, if_neg (ht q hq h).not_gt, add_zero, φ.left_inv h, id]
  · rw [shift, if_neg h, id]

variable [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]

theorem contMDiffOn_coordinate (hφ : φ ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω S)
    (hc : closedBall c r ⊆ φ.target) :
    ContMDiffOn 𝓘(ℂ, Fin d → ℂ) 𝓘(ℂ) ω (coordinate φ c r) (onePoint φ c r d) := by
  classical
  obtain _ | d := d
  · intro s hs
    have := (mem_onePoint_iff.1 hs).2
    rw [Multiset.card_eq_zero.1 (card_points s), Multiset.countP_zero] at this
    exact absurd this zero_ne_one
  have h (s : SymmetricProductSpace S (d + 1)) : coordinate φ c r s =
      -coefficients (fun p => if p ∈ φ.source ∧ ‖φ p - c‖ < r then φ p else c) s (Fin.last d) -
        (d + 1 : ℕ) • c := by
    have h₁ := Polynomial.multiset_prod_X_sub_C_coeff_card_pred
      ((points s).map fun p => if p ∈ φ.source ∧ ‖φ p - c‖ < r then φ p else c)
      (by rw [Multiset.card_map, card_points]; exact d.succ_pos)
    rw [Multiset.card_map, card_points, Multiset.map_map, Function.comp_def,
      Nat.add_sub_cancel] at h₁
    have h₂ (p : S) : (if p ∈ φ.source ∧ ‖φ p - c‖ < r then φ p - c else 0) =
        (if p ∈ φ.source ∧ ‖φ p - c‖ < r then φ p else c) - c := by
      split_ifs <;> simp
    simp only [coefficients, Fin.val_last, h₁, neg_neg, coordinate, h₂, Multiset.sum_map_sub,
      Multiset.map_const', Multiset.sum_replicate, card_points]
  refine fun s hs => ContMDiffAt.contMDiffWithinAt ?_
  rw [funext h]
  exact ((contMDiffAt_pi_space.1 (contMDiffAt_coefficients_ite hφ hc (mem_onePoint_iff.1 hs).1 c)
    (Fin.last d)).neg).sub contMDiffAt_const

/-- **The only point of a tuple in a disc is a holomorphic function of the tuple and can be
moved.** -/
theorem onePoint_props (hφ : φ ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω S)
    (hc : closedBall c r ⊆ φ.target) :
    IsOpen (onePoint φ c r d) ∧
      ContMDiffOn 𝓘(ℂ, Fin d → ℂ) 𝓘(ℂ) ω (coordinate φ c r) (onePoint φ c r d) ∧
      ∀ s ∈ onePoint φ c r d, ∀ z : ℂ, ‖coordinate φ c r s + z‖ < r →
        moveIn φ c r z s ∈ onePoint φ c r d ∧
        coordinate φ c r (moveIn φ c r z s) = coordinate φ c r s + z ∧
        ContMDiffAt (𝓘(ℂ, Fin d → ℂ).prod 𝓘(ℂ)) 𝓘(ℂ, Fin d → ℂ) ω
          (fun a : SymmetricProductSpace S d × ℂ => moveIn φ c r a.2 a.1) (s, z) := by
  refine ⟨isOpen_onePoint hc, contMDiffOn_coordinate hφ hc, fun s hs z hz => ?_⟩
  obtain ⟨p, t, hpt, hp, hp', ht⟩ := id hs
  have h₁ := coordinate_eq hpt hp hp' ht
  have h₂ := points_moveIn hpt hp hp' ht z
  have h₃ : φ p + z ∈ φ.target := hc (by
    rw [mem_closedBall, dist_eq_norm, add_sub_right_comm, ← h₁]
    exact hz.le)
  have h₄ : ‖φ (φ.symm (φ p + z)) - c‖ < r := by
    rwa [φ.right_inv h₃, add_sub_right_comm, ← h₁]
  refine ⟨⟨_, t, h₂, φ.map_target h₃, h₄, ht⟩, ?_, ?_⟩
  · rw [coordinate_eq h₂ (φ.map_target h₃) h₄ ht, φ.right_inv h₃, h₁, add_sub_right_comm]
  · obtain _ | d := d
    · simpa [hpt] using card_points s
    have h (s : SymmetricProductSpace S (d + 1)) : ∃ t : SymmetricProductSpace S d,
        s ∈ onePoint φ c r (d + 1) → points s = φ.symm (c + coordinate φ c r s) ::ₘ points t ∧
          ∀ z, moveIn φ c r z s = appendPoint (t, φ.symm (c + coordinate φ c r s + z)) := by
      by_cases hs : s ∈ onePoint φ c r (d + 1)
      · obtain ⟨p, t, hpt, hp, hp', ht⟩ := id hs
        obtain ⟨t, rfl⟩ : ∃ t' : SymmetricProductSpace S d, points t' = t := by
          obtain ⟨t', h⟩ := exists_points_eq_cons (p := p) (s := s)
            (hpt ▸ Multiset.mem_cons_self _ _)
          exact ⟨t', (Multiset.cons_inj_right p).1 (h.symm.trans hpt)⟩
        have h₁ := coordinate_eq hpt hp hp' ht
        refine ⟨t, fun _ => ⟨by rw [h₁, add_sub_cancel, φ.left_inv hp, hpt], fun z =>
          SymmetricProductSpace.ext ?_⟩⟩
        rw [points_moveIn hpt hp hp' ht, points_appendPoint, h₁, add_sub_cancel]
      · exact ⟨mk fun _ => p, fun h => (hs h).elim⟩
    choose T hT using h
    have hopen := (isOpen_onePoint (d := d + 1) hc).mem_nhds hs
    have hco := (contMDiffOn_coordinate hφ hc).contMDiffAt hopen
    have hsymm {w : ℂ} (hw : w ∈ φ.target) : ContMDiffAt 𝓘(ℂ) 𝓘(ℂ) ω φ.symm w :=
      (contMDiffOn_symm_of_mem_maximalAtlas hφ).contMDiffAt (φ.open_target.mem_nhds hw)
    have h₅ : c + coordinate φ c r s = φ p := by rw [h₁, add_sub_cancel]
    have h₆ : ContMDiffAt 𝓘(ℂ, Fin (d + 1) → ℂ) 𝓘(ℂ, Fin d → ℂ) ω T s :=
      contMDiffAt_of_points_eq_cons contMDiffAt_id
        (ContMDiffAt.comp (f := fun t => c + coordinate φ c r t) s
          (hsymm (h₅.symm ▸ φ.map_source hp)) (contMDiffAt_const.add hco))
            (eventually_of_mem hopen fun s hs => (hT s hs).1)
    have h₇ : ContMDiffAt (𝓘(ℂ, Fin (d + 1) → ℂ).prod 𝓘(ℂ)) 𝓘(ℂ) ω
        (fun a : SymmetricProductSpace S (d + 1) × ℂ => φ.symm (c + coordinate φ c r a.1 + a.2))
        (s, z) :=
      ContMDiffAt.comp (f := fun a : SymmetricProductSpace S (d + 1) × ℂ =>
        c + coordinate φ c r a.1 + a.2) (s, z) (hsymm (h₅.symm ▸ h₃))
          ((contMDiffAt_const.add (hco.comp (s, z) contMDiffAt_fst)).add contMDiffAt_snd)
    refine ((contMDiffAt_appendPoint _).comp (s, z) ((h₆.comp (s, z)
      contMDiffAt_fst).prodMk h₇)).congr_of_eventuallyEq ?_
    filter_upwards [continuousAt_fst.eventually_mem hopen] with a ha using (hT a.1 ha).2 a.2

end FloerAnalysis.GenericCurves
