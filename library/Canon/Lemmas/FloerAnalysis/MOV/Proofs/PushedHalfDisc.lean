/-
A half disc between an arc and its shadow on the surface is pushed below the surface.
-/
import Canon.Bridge.Proofs.Heegaard.SideBicollar

/-!
# Pushed half discs

Let the ends of an arc in a side run down the lines of a collar over the ends of its shadow.
Squeezing those lines near the surface, by `r ↦ max r (d + r / 2)` in the depth `r`, carries a
half disc between arc and shadow into the interior of the side: the shadow goes to depth `d`, the
arc to its part cut off at depth `d`, and new points stay off the arc.

## Main results

* `FloerAnalysis.MOV.exists_pushedHalfDisc`.
-/

noncomputable section

open Set Metric Filter Function Bridge
open scoped Manifold ContDiff Topology

namespace FloerAnalysis.MOV

variable {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  {S : Type*} [TopologicalSpace S] [CompactSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]
  {A : Set M} {u : S × ℝ → M}

open scoped Classical in
/-- The squeeze of the lines of the collar near the surface by `d`. -/
def squeezeCollar [Nonempty S] (u : S × ℝ → M) (d : ℝ) (x : M) : M :=
  if x ∈ u '' (univ ×ˢ Icc (-2 * d) 0) then
    u ((invFun u x).1, -max (-(invFun u x).2) (d - (invFun u x).2 / 2))
  else x

omit [T2Space M] [CompactSpace S] in
/-- The squeeze on a line of the collar. -/
theorem squeezeCollar_collar [Nonempty S] (hu : IsSideBicollar A u) {d : ℝ} (p : S)
    {r : ℝ} (hr : 0 ≤ r) : squeezeCollar u d (u (p, -r)) = u (p, -max r (d + r / 2)) := by
  rw [squeezeCollar, leftInverse_invFun hu.injective (p, -r)]
  split_ifs with h
  · simp only [neg_neg, neg_div, sub_neg_eq_add]
  · have h2 : 2 * d < r := lt_of_not_ge fun h2 =>
      h ⟨(p, -r), ⟨mem_univ _, by linarith, by linarith⟩, rfl⟩
    rw [max_eq_left (by linarith)]

omit [TopologicalSpace M] [T2Space M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [TopologicalSpace S] [CompactSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S] in
/-- Off a neighbourhood of the surface the squeeze moves nothing. -/
theorem squeezeCollar_eq_self [Nonempty S] {d : ℝ} {x : M}
    (hx : x ∉ u '' (univ ×ˢ Icc (-2 * d) 0)) : squeezeCollar u d x = x :=
  if_neg hx

/-- The squeeze is continuous on the side. -/
theorem continuousOn_squeezeCollar [Nonempty S] (hu : IsSideBicollar A u) (d : ℝ) :
    ContinuousOn (squeezeCollar u d) A := by
  have hemb := hu.isOpenEmbedding
  set C := u '' (univ ×ˢ Icc (-2 * d) 0)
  set O := u '' (univ ×ˢ Ioi (-2 * d))
  have hC : IsClosed C :=
    ((isCompact_univ.prod isCompact_Icc).image hemb.continuous).isClosed
  have hO : IsOpen O := hemb.isOpenMap _ (isOpen_univ.prod isOpen_Ioi)
  refine (ContinuousOn.union_of_isClosed ?_ ?_ hC (hu.isClosed.sdiff hO)).mono fun x hx => ?_
  · have hinv : ContinuousOn (invFun u) C := by
      refine (hemb.toOpenPartialHomeomorph u).continuousOn_symm.congr_mono (fun x hx => ?_)
        (fun x hx => ?_)
      · obtain ⟨z, -, rfl⟩ := hx
        rw [leftInverse_invFun hu.injective z, hemb.toOpenPartialHomeomorph_left_inv]
      · simpa using image_subset_range _ _ hx
    refine ((hemb.continuous.comp (show Continuous fun z : S × ℝ =>
      (z.1, -max (-z.2) (d - z.2 / 2)) by fun_prop)).comp_continuousOn hinv).congr fun x hx => ?_
    rw [squeezeCollar, if_pos hx]
    rfl
  · refine continuousOn_id.congr fun x hx => ?_
    by_cases hxC : x ∈ C
    · obtain ⟨⟨p, t⟩, ⟨-, ht, ht0⟩, rfl⟩ := hxC
      have : t = -2 * d := le_antisymm (le_of_not_gt fun h => hx.2 ⟨(p, t), ⟨trivial, h⟩, rfl⟩) ht
      rw [show t = -(2 * d) by linarith, squeezeCollar_collar hu p (by linarith),
        max_eq_left (by linarith)]
      rfl
    · exact squeezeCollar_eq_self hxC
  · by_cases hxO : x ∈ O
    · obtain ⟨⟨p, t⟩, ⟨-, ht⟩, rfl⟩ := hxO
      exact .inl ⟨(p, t), ⟨trivial, le_of_lt ht, (hu.mem_iff p t).1 hx⟩, rfl⟩
    · exact .inr ⟨hx, hxO⟩

omit [T2Space M] [CompactSpace S] in
/-- The squeeze by a positive amount carries the side into its interior. -/
theorem squeezeCollar_mem_interior [Nonempty S] (hu : IsSideBicollar A u) {d : ℝ} (hd : 0 < d)
    {x : M} (hx : x ∈ A) : squeezeCollar u d x ∈ interior A := by
  rw [← self_sdiff_frontier, hu.frontier_eq]
  by_cases hxC : x ∈ u '' (univ ×ˢ Icc (-2 * d) 0)
  · obtain ⟨⟨p, t⟩, ⟨-, -, ht0⟩, rfl⟩ := hxC
    obtain ⟨r, hr, rfl⟩ : ∃ r, 0 ≤ r ∧ t = -r := ⟨-t, neg_nonneg.2 ht0, by ring⟩
    rw [squeezeCollar_collar hu p hr]
    have hpos : 0 < max r (d + r / 2) := lt_max_of_lt_right (by linarith)
    refine ⟨(hu.mem_iff _ _).2 (by linarith), fun ⟨q, hq⟩ => ?_⟩
    have := congrArg Prod.snd (hu.injective hq)
    simp only at this
    linarith
  · rw [squeezeCollar_eq_self hxC]
    refine ⟨hx, ?_⟩
    rintro ⟨q, rfl⟩
    exact hxC ⟨(q, 0), ⟨trivial, by linarith, le_rfl⟩, rfl⟩

/-- A half disc `G` in the side between an arc `α`, whose ends run down the lines of the collar,
and its shadow is pushed below the surface inside a given open set: the shadow to depth `d`, the
arc to its part cut off at that depth. -/
theorem exists_pushedHalfDisc (hu : IsSideBicollar A u)
    {σ : EuclideanSpace ℝ (Fin 2) → S} {η : ℝ} (hη : 0 < η) {α : ℝ → M}
    (hα : ContinuousOn α (Icc (-1) 1))
    (hend : ∀ t ∈ Ico (0 : ℝ) η,
      α (-1 + t) = u (σ !₂[-1, 0], -t) ∧ α (1 - t) = u (σ !₂[1, 0], -t))
    (hαA : MapsTo α (Ioo (-1) 1) (interior A)) {G : ℝ × ℝ → M}
    (hG : ContinuousOn G (Icc (-1) 1 ×ˢ Icc 0 1))
    (hG0 : ∀ s ∈ Icc (-1 : ℝ) 1, G (s, 0) = α s ∧ G (s, 1) = u (σ !₂[s, 0], 0))
    (hG1 : ∀ t ∈ Icc (0 : ℝ) 1, G (-1, t) = α (-1) ∧ G (1, t) = α 1)
    (hGA : MapsTo G (Icc (-1) 1 ×ˢ Icc 0 1) A)
    (hGα : ∀ s ∈ Ioo (-1 : ℝ) 1, ∀ t ∈ Ioc (0 : ℝ) 1, G (s, t) ∉ α '' Icc (-1) 1)
    {U : Set M} (hU : IsOpen U) (hGU : MapsTo G (Icc (-1) 1 ×ˢ Icc 0 1) U) :
    ∃ d₀ > 0, ∀ d ∈ Ioo 0 d₀, ∃ G' : ℝ × ℝ → M,
      ContinuousOn G' (Icc (-1) 1 ×ˢ Icc 0 1) ∧
        MapsTo G' (Icc (-1) 1 ×ˢ Icc 0 1) (U ∩ interior A) ∧
          (∀ x ∈ Icc (-1 : ℝ) 1,
            G' (x, 0) = α (x * (1 - d)) ∧ G' (x, 1) = u (σ !₂[x, 0], -d)) ∧
            (∀ t ∈ Icc (0 : ℝ) 1,
              G' (-1, t) = u (σ !₂[-1, 0], -d) ∧ G' (1, t) = u (σ !₂[1, 0], -d)) ∧
              ∀ x ∈ Ioo (-1 : ℝ) 1, ∀ t ∈ Ioc (0 : ℝ) 1, G' (x, t) ∉ α '' Icc (-1) 1 := by
  have : Nonempty S := ⟨σ 0⟩
  have hemb := hu.isOpenEmbedding
  set η' : ℝ := min η (1 / 2) / 2
  have hη' : 0 < η' ∧ η' < η ∧ η' ≤ 1 / 4 := by
    simp only [η']
    refine ⟨by positivity, ?_, ?_⟩
    · linarith [min_le_left η (1 / 2 : ℝ)]
    · linarith [min_le_right η (1 / 2 : ℝ)]
  -- the middle of the arc stays away from the surface
  set mid := α '' Icc (-1 + η') (1 - η')
  have hmidIcc : Icc (-1 + η') (1 - η') ⊆ Ioo (-1 : ℝ) 1 := fun x hx =>
    ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have hmid : IsClosed mid := (isCompact_Icc.image_of_continuousOn
    (hα.mono (hmidIcc.trans Ioo_subset_Icc_self))).isClosed
  obtain ⟨O₁, O₂, -, hO₂, hS, h0, hOO⟩ := generalized_tube_lemma isCompact_univ
    (isCompact_singleton (x := (0 : ℝ))) (hmid.isOpen_compl.preimage hemb.continuous) (by
      rintro ⟨p, t⟩ ⟨-, rfl⟩ ⟨x, hx, hxp⟩
      have h := hαA (hmidIcc hx)
      rw [← self_sdiff_frontier, hu.frontier_eq] at h
      exact h.2 ⟨p, hxp.symm⟩)
  obtain ⟨ε₁, hε₁, hεO₁⟩ := Metric.isOpen_iff.1 hO₂ 0 (h0 rfl)
  have hfar : ∀ p, ∀ r : ℝ, |r| < ε₁ → u (p, -r) ∉ mid := fun p r hr =>
    hOO ⟨hS (mem_univ p), hεO₁ (by simpa using hr)⟩
  -- short moves along the lines keep the half disc in `U`
  set Q : Set (ℝ × ℝ) := Icc (-1) 1 ×ˢ Icc 0 1
  set C : Set (S × ℝ) := u ⁻¹' (G '' Q) ∩ univ ×ˢ Icc (-1) 0
  have hC : IsCompact C := (isCompact_univ.prod isCompact_Icc).inter_left
    ((((isCompact_Icc.prod isCompact_Icc).image_of_continuousOn hG).isClosed).preimage
      hemb.continuous)
  obtain ⟨P₁, P₂, -, hP₂, hCP, hP0, hPP⟩ := generalized_tube_lemma hC
    (isCompact_singleton (x := (0 : ℝ)))
    (hU.preimage (hemb.continuous.comp
      (show Continuous fun q : (S × ℝ) × ℝ => (q.1.1, q.1.2 - q.2) by fun_prop))) (by
      rintro ⟨⟨p, t⟩, a⟩ ⟨⟨⟨q, hq, hqz⟩, -⟩, rfl⟩
      show u (p, t - 0) ∈ U
      rw [sub_zero, ← hqz]
      exact hGU hq)
  obtain ⟨ε₂, hε₂, hεP₂⟩ := Metric.isOpen_iff.1 hP₂ 0 (hP0 rfl)
  refine ⟨min (min ε₁ ε₂) η' / 2, by positivity, fun d hd => ?_⟩
  obtain ⟨hd0, hd₁, hd₂, hd₃⟩ : 0 < d ∧ 2 * d < ε₁ ∧ 2 * d < ε₂ ∧ 2 * d < η' :=
    ⟨hd.1, by linarith [hd.2, min_le_left (min ε₁ ε₂) η', min_le_left ε₁ ε₂],
      by linarith [hd.2, min_le_left (min ε₁ ε₂) η', min_le_right ε₁ ε₂],
      by linarith [hd.2, min_le_right (min ε₁ ε₂) η']⟩
  -- the bottom edge is parametrised so that it becomes the arc cut off at depth `d`
  set k : ℝ → ℝ := fun y => max (min y (2 * y - 2 * d + 1)) (2 * y + 2 * d - 1)
  set ξ : ℝ × ℝ → ℝ := fun q => (1 - q.2) * k (q.1 * (1 - d)) + q.2 * q.1
  have hk : ∀ x ∈ Icc (-1 : ℝ) 1, k (x * (1 - d)) ∈ Icc (-1 : ℝ) 1 ∧
      (x ∈ Ioo (-1 : ℝ) 1 → k (x * (1 - d)) ∈ Ioo (-1 : ℝ) 1) := fun x hx => by
    have hd1 : 0 < 1 - d := by linarith
    refine ⟨⟨?_, max_le ((min_le_left _ _).trans (by nlinarith [hx.2])) (by nlinarith [hx.2])⟩,
      fun h => ⟨?_, max_lt ((min_le_left _ _).trans_lt (by nlinarith [h.2]))
        (by nlinarith [h.2])⟩⟩
    · exact le_max_of_le_left (le_min (by nlinarith [hx.1]) (by nlinarith [hx.1]))
    · exact lt_max_of_lt_left (lt_min (by nlinarith [h.1]) (by nlinarith [h.1]))
  have hξ : ∀ q ∈ Q, (ξ q, q.2) ∈ Q := fun q hq =>
    ⟨convex_Icc (-1 : ℝ) 1 (hk _ hq.1).1 hq.1 (by linarith [hq.2.2]) hq.2.1 (by ring), hq.2⟩
  -- the squeeze on the ends of the arc
  have hP : ∀ r ∈ Ico (0 : ℝ) η', max r (d + r / 2) ∈ Ico (0 : ℝ) η := fun r hr =>
    ⟨le_max_of_le_left hr.1, max_lt (by linarith [hr.2, hη'.2.1]) (by linarith [hr.2, hη'.2.1])⟩
  have harc : ∀ x ∈ Icc (-1 : ℝ) 1,
      squeezeCollar u d (α (k (x * (1 - d)))) = α (x * (1 - d)) := fun x hx => by
    obtain ⟨hkI, -⟩ := hk x hx
    set y := x * (1 - d)
    have hd1 : 0 ≤ 1 - d := by linarith
    have hy1 : y ≤ 1 - d := mul_le_of_le_one_left hd1 hx.2
    have hy2 : -(1 - d) ≤ y :=
      le_of_eq_of_le (neg_one_mul _).symm (mul_le_mul_of_nonneg_right hx.1 hd1)
    rcases le_or_gt (1 - η') y with h | h
    · -- the upper end
      have hk' : k y = max y (2 * y + 2 * d - 1) := by
        simp only [k]
        rw [min_eq_left (by linarith)]
      have hky : y ≤ k y := hk' ▸ le_max_left _ _
      have hr : 1 - k y ∈ Ico (0 : ℝ) η := ⟨by linarith [hkI.2], by linarith⟩
      have hf : max (1 - k y) (d + (1 - k y) / 2) = 1 - y := by
        rcases le_total y (2 * y + 2 * d - 1) with b | b
        · rw [hk', max_eq_right b, max_eq_right (by linarith)]; ring
        · rw [hk', max_eq_left b, max_eq_left (by linarith)]
      have h1 := (hend _ hr).2
      have h2 := (hend (1 - y) ⟨by linarith, by linarith⟩).2
      rw [sub_sub_cancel] at h1 h2
      rw [h1, squeezeCollar_collar hu _ hr.1, hf, h2]
    rcases le_or_gt y (-1 + η') with h' | h'
    · -- the lower end
      have hk' : k y = min y (2 * y - 2 * d + 1) := by
        simp only [k]
        exact max_eq_left (le_min (by linarith) (by linarith))
      have hky : k y ≤ y := hk' ▸ min_le_left _ _
      have hr : k y + 1 ∈ Ico (0 : ℝ) η := ⟨by linarith [hkI.1], by linarith⟩
      have hf : max (k y + 1) (d + (k y + 1) / 2) = y + 1 := by
        rcases le_total y (2 * y - 2 * d + 1) with b | b
        · rw [hk', min_eq_left b, max_eq_left (by linarith)]
        · rw [hk', min_eq_right b, max_eq_right (by linarith)]; ring
      have h1 := (hend _ hr).1
      have h2 := (hend (y + 1) ⟨by linarith, by linarith⟩).1
      rw [neg_add_cancel_comm_assoc] at h1 h2
      rw [h1, squeezeCollar_collar hu _ hr.1, hf, h2]
    · -- the middle
      rw [show k y = y by
        simp only [k]; rw [min_eq_left (by linarith), max_eq_left (by linarith)]]
      refine squeezeCollar_eq_self ?_
      rintro ⟨⟨p, t⟩, ⟨-, ht, ht0⟩, he⟩
      refine hfar p (-t) ?_ ?_
      · rw [abs_of_nonneg (by linarith)]; linarith
      · rw [neg_neg, he]
        exact ⟨y, ⟨h'.le, h.le⟩, rfl⟩
  have hsurf : ∀ p, squeezeCollar u d (u (p, 0)) = u (p, -d) := fun p => by
    have h := squeezeCollar_collar hu (d := d) p (r := 0) le_rfl
    rwa [neg_zero, zero_div, add_zero, max_eq_right hd0.le] at h
  refine ⟨fun q => squeezeCollar u d (G (ξ q, q.2)), ?_, fun q hq => ⟨?_, ?_⟩,
    fun x hx => ⟨?_, ?_⟩, fun t ht => ⟨?_, ?_⟩, fun x hx t ht hm => ?_⟩
  · exact (continuousOn_squeezeCollar hu d).comp
      (hG.comp ((show Continuous ξ by fun_prop).prodMk continuous_snd).continuousOn hξ)
      fun q hq => hGA (hξ q hq)
  · by_cases hz : G (ξ q, q.2) ∈ u '' (univ ×ˢ Icc (-2 * d) 0)
    · obtain ⟨⟨p, t⟩, ⟨-, ht, ht0⟩, he⟩ := hz
      obtain ⟨r, hr, rfl⟩ : ∃ r, 0 ≤ r ∧ t = -r := ⟨-t, neg_nonneg.2 ht0, by ring⟩
      show squeezeCollar u d (G (ξ q, q.2)) ∈ U
      rw [← he, squeezeCollar_collar hu p hr]
      have hm : ((p, -r), max r (d + r / 2) - r) ∈ P₁ ×ˢ P₂ := by
        refine ⟨hCP ⟨?_, mem_univ _, by linarith, by linarith⟩, hεP₂ ?_⟩
        · exact ⟨_, hξ q hq, he.symm⟩
        · rw [mem_ball, Real.dist_eq, sub_zero, abs_of_nonneg (sub_nonneg.2 (le_max_left _ _))]
          have : max r (d + r / 2) ≤ r + d := max_le (by linarith) (by linarith)
          linarith
      have h' : u (p, -r - (max r (d + r / 2) - r)) ∈ U := hPP hm
      convert h' using 2
      ring_nf
    · show squeezeCollar u d (G (ξ q, q.2)) ∈ U
      rw [squeezeCollar_eq_self hz]
      exact hGU (hξ q hq)
  · exact squeezeCollar_mem_interior hu hd0 (hGA (hξ q hq))
  · show squeezeCollar u d (G (ξ (x, 0), 0)) = _
    rw [(hG0 _ (hξ (x, 0) ⟨hx, left_mem_Icc.2 zero_le_one⟩).1).1]
    simpa [ξ] using harc x hx
  · show squeezeCollar u d (G (ξ (x, 1), 1)) = _
    rw [show ξ (x, 1) = x by simp [ξ], (hG0 x hx).2, hsurf]
  · show squeezeCollar u d (G (ξ (-1, t), t)) = _
    have hk1 : k (-1 * (1 - d)) = -1 := by
      simp only [k]
      rw [min_eq_right (by linarith), max_eq_left (by linarith)]
      ring
    rw [show ξ (-1, t) = -1 by simp only [ξ, hk1]; ring, (hG1 t ht).1]
    have h := (hend 0 ⟨le_rfl, hη⟩).1
    rw [add_zero, neg_zero] at h
    rw [h, hsurf]
  · show squeezeCollar u d (G (ξ (1, t), t)) = _
    have hk1 : k (1 * (1 - d)) = 1 := by
      simp only [k]
      rw [min_eq_left (by linarith), max_eq_right (by linarith)]
      ring
    rw [show ξ (1, t) = 1 by simp only [ξ, hk1]; ring, (hG1 t ht).2]
    have h := (hend 0 ⟨le_rfl, hη⟩).2
    rw [sub_zero, neg_zero] at h
    rw [h, hsurf]
  · have hxI := Ioo_subset_Icc_self hx
    have hoff : G (ξ (x, t), t) ∉ α '' Icc (-1) 1 :=
      hGα _ (convex_Ioo (-1 : ℝ) 1 ((hk x hxI).2 hx) hx (by linarith [ht.2]) ht.1.le (by ring))
        t ht
    change squeezeCollar u d (G (ξ (x, t), t)) ∈ _ at hm
    by_cases hz : G (ξ (x, t), t) ∈ u '' (univ ×ˢ Icc (-2 * d) 0)
    · obtain ⟨⟨p, s⟩, ⟨-, hs, hs0⟩, he⟩ := hz
      obtain ⟨r, hr, rfl⟩ : ∃ r, 0 ≤ r ∧ s = -r := ⟨-s, neg_nonneg.2 hs0, by ring⟩
      rw [← he, squeezeCollar_collar hu p hr] at hm
      obtain ⟨y, hy, hye⟩ := hm
      have hr2 : max r (d + r / 2) ≤ 2 * d := max_le (by linarith) (by linarith)
      have hr0 : 0 ≤ max r (d + r / 2) := le_max_of_le_left hr
      rw [← he] at hoff
      rcases lt_or_ge (1 - η') y with hy1 | hy1
      · have h := (hend (1 - y) ⟨by linarith [hy.2], by linarith⟩).2
        rw [sub_sub_cancel, hye] at h
        obtain rfl : p = σ !₂[1, 0] := congrArg Prod.fst (hu.injective h)
        exact hoff ⟨1 - r, ⟨by linarith, by linarith⟩, (hend r ⟨hr, by linarith⟩).2⟩
      rcases lt_or_ge y (-1 + η') with hy2 | hy2
      · have h := (hend (y + 1) ⟨by linarith [hy.1], by linarith⟩).1
        rw [show -1 + (y + 1) = y by ring, hye] at h
        obtain rfl : p = σ !₂[-1, 0] := congrArg Prod.fst (hu.injective h)
        exact hoff ⟨-1 + r, ⟨by linarith, by linarith⟩, (hend r ⟨hr, by linarith⟩).1⟩
      exact hfar p _ (by rw [abs_of_nonneg hr0]; linarith) ⟨y, ⟨hy2, hy1⟩, hye⟩
    · rw [squeezeCollar_eq_self hz] at hm
      exact hoff hm

end FloerAnalysis.MOV

end
