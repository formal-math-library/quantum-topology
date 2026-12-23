/-
The map of the model of a cap.
-/
import Canon.Lemmas.DiscEmbedding.HandleModel.CapModel.PlanarPart
import Canon.Lemmas.DiscEmbedding.HandleModel.CapModel.SweepPart

/-!
# The map of the model of a cap

The planar part and the collared bodies of the children, each with its sweep and its rise, make
one embedding of the handle less the children.

## Main definitions

* `DiscEmbedding.PlumbedDiscs.CornerPlan.IsSweep`: the sweep of one child.
* `DiscEmbedding.PlumbedDiscs.CornerPlan.IsModelMap`: the map of the model.

## Main results

* `DiscEmbedding.PlumbedDiscs.CornerPlan.exists_capMap`: the map of the model.
-/

open Set Metric Function Complex
open scoped Manifold ContDiff

noncomputable section

namespace DiscEmbedding

namespace PlumbedDiscs.CornerPlan

open CapModel StageHandle

variable {EM : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM]
  {HM : Type*} [TopologicalSpace HM] {J : ModelWithCorners ℝ EM HM}
  {M : Type*} [TopologicalSpace M] [ChartedSpace HM M] {ι : Type*}
  {C : PlumbedDiscs J M ι} (P : C.CornerPlan)

/-- The sweep of the rim of a child of the pair `pq` to the front at `X₀`, as `P.exists_sweepPart`
gives. -/
structure IsSweep (pq : (ι × ℂ) × (ι × ℂ)) (r : Bool) (X₀ k e R : ℝ) (F : ℝ → ℝ → ℂ → M) :
    Prop where
  /-- It is continuous. -/
  continuousOn : ContinuousOn (fun p : ℝ × ℝ × ℂ => F p.1 p.2.1 p.2.2)
    (Icc 0 3 ×ˢ (Icc (-Real.pi) Real.pi ×ˢ closedBall 0 1))
  /-- Its two ends agree. -/
  ends : ∀ u ∈ Icc (0 : ℝ) 3, ∀ b : ℂ, ‖b‖ ≤ 1 → F u (-Real.pi) b = F u Real.pi b
  /-- It starts on the kinky handle. -/
  start : ∀ a, ∀ b : ℂ, ‖b‖ ≤ 1 → F 0 a b = P.rowPlumbing pq e r
    (levelPlace (rowSense (C.sign pq) r) (levelKink (rowSense (C.sign pq) r) (loopPoint a, b)))
  /-- It stops on the square in the frame of the loop. -/
  stop : ∀ a ∈ Icc (-Real.pi) Real.pi, ∀ b : ℂ, ‖b‖ ≤ 1 → F 3 a b = P.loop pq
    ((socketParam a : ℂ) + ((k * b.im : ℝ) : ℂ) * I,
      cornerPhase * ((X₀ : ℂ) + ((k * ((if r then 1 else -1) * b.re) : ℝ) : ℂ) * I))
  /-- It does not meet itself. -/
  injective : ∀ u ∈ Icc (0 : ℝ) 3, ∀ u' ∈ Icc (0 : ℝ) 3, ∀ a ∈ Icc (-Real.pi) Real.pi,
    ∀ a' ∈ Icc (-Real.pi) Real.pi, ∀ b b' : ℂ, ‖b‖ ≤ 1 → ‖b'‖ ≤ 1 →
      F u a b = F u' a' b' → u = u' ∧ loopPoint a = loopPoint a' ∧ b = b'
  /-- It meets the kinky handle only at the start. -/
  apart : ∀ u ∈ Icc (0 : ℝ) 3, ∀ a ∈ Icc (-Real.pi) Real.pi, ∀ b : ℂ, ‖b‖ ≤ 1 →
    ∀ z ∈ levelBody (rowSense (C.sign pq) r),
      F u a b = P.rowPlumbing pq e r (levelPlace (rowSense (C.sign pq) r) z) → u = 0
  /-- At first it retreats over the closed fill. -/
  retreat : ∀ u ∈ Icc (0 : ℝ) 1, ∀ a ∈ Icc (-Real.pi) Real.pi, ∀ b : ℂ, ‖b‖ ≤ 1 →
    ∃ s ∈ Icc (0 : ℝ) (1 / 4), ∃ z ∈ kinkBody (rowSense (C.sign pq) r),
      F u a b = P.rowPlumbing pq e r (thicken s (kinkPlace (rowSense (C.sign pq) r) z))
  /-- Then it follows the fronts. -/
  follow : ∀ u ∈ Icc (1 : ℝ) 3, ∀ a ∈ Icc (-Real.pi) Real.pi, ∀ b : ℂ, ‖b‖ ≤ 1 →
    ∃ y : (ℝ × ℝ) × ℂ, P.IsShadowed e X₀ y ∧ y ∈ P.quadrantDom (2 * R) ∧ 0 ≤ y.1.1 ∧
      0 ≤ y.1.2 ∧ |y.2.re| ≤ e / 8 ∧ |y.2.im| ≤ e / 8 ∧ F u a b = P.quadrant pq y
  /-- The middles of the fibres run along the fronts. -/
  middles : ∀ u ∈ Icc (0 : ℝ) 3, ∀ a ∈ Icc (-Real.pi) Real.pi,
    F u a 0 = P.quadrant pq (P.stretch e X₀ (u - 1) a (0, 0), 0)

variable {P} {i : ι} {r : Bool} {N : ℕ} {q : Fin N ≃ {pq // pq ∈ C.pairs ∧ pq.1.1 = i}}
  {w η X₀ k e R S : ℝ} {Ψ : ℂ → ℂ} {v : ℂ → ℂ → ℂ}

variable (P) in
/-- A map `Φ` of the model of a cap: the planar part and the kinky handles sheared by `H`, then
the sweeps sheared and the rises. -/
structure IsModelMap (i : ι) (r : Bool) {N : ℕ}
    (q : Fin N ≃ {pq // pq ∈ C.pairs ∧ pq.1.1 = i}) (w η X₀ k e : ℝ) (Ψ : ℂ → ℂ) (v : ℂ → ℂ → ℂ)
    (H : M → M) (φ : Fin N → ℂ → ℂ) (F : Fin N → ℝ → ℝ → ℂ → M) (Φ : ℂ × ℂ → M) : Prop where
  /-- It is continuous on the model. -/
  continuousOn : ContinuousOn Φ
    (handleModel (capChild (fun j => rowSense (C.sign (q j).1) r) φ))
  /-- It is injective on the model. -/
  injOn : InjOn Φ (handleModel (capChild (fun j => rowSense (C.sign (q j).1) r) φ))
  /-- The planar part. -/
  planar : ∀ z ∈ outerDisc N ×ˢ closedBall (0 : ℂ) 1, Φ z = H (C.toFun i (Ψ z.1, v z.1 z.2))
  /-- The kinky handles. -/
  level : ∀ j, ∀ z ∈ levelBody (rowSense (C.sign (q j).1) r), Φ (capPlace N j z) =
    H (P.rowPlumbing (q j).1 e r (levelPlace (rowSense (C.sign (q j).1) r) z))
  /-- The sweeps. -/
  sweep : ∀ j, ∀ p ∈ capCollar, p.1 ≤ 3 →
    Φ (capPlace N j (levelKink (rowSense (C.sign (q j).1) r) (collarPlace p))) =
      H (F j p.1 p.2.1 p.2.2)
  /-- The rises. -/
  rise : ∀ j, ∀ p ∈ capCollar, 3 ≤ p.1 →
    Φ (capPlace N j (levelKink (rowSense (C.sign (q j).1) r) (collarPlace p))) =
      P.risePoint w η X₀ k (q j).1 (socketParam p.2.1) (p.1 - 3) (riseSquare r p.2.2)
  /-- A child is in the shadow, or in the tube of its circle at most at the level. -/
  cases : ∀ j, ∀ u ∈ collaredBody (rowSense (C.sign (q j).1) r),
    (∃ y, P.IsShadowed e X₀ y ∧ Φ (capPlace N j u) = H (P.quadrant (q j).1 y)) ∨
      ∃ p : ℂ × ℂ, |p.1.im| ≤ 2 * η ∧ ‖p.2‖ ≤ 2 * η ∧ p.2.re ≤ η ∧
        Φ (capPlace N j u) = P.circle w (q j).1 p

/-- Before the rise a sweep is in the shadow. -/
theorem IsSweep.exists_shadowed {pq : (ι × ℂ) × (ι × ℂ)} {F : ℝ → ℝ → ℂ → M}
    (hF : P.IsSweep pq r X₀ k e R F) (hs : P.CapSizes w η X₀ k e R) (h : pq ∈ C.pairs)
    {u a : ℝ} {b : ℂ} (hu : u ∈ Icc (0 : ℝ) 3) (ha : a ∈ Icc (-Real.pi) Real.pi) (hb : ‖b‖ ≤ 1) :
    ∃ y, P.IsShadowed e X₀ y ∧ F u a b = P.quadrant pq y := by
  rcases le_total u 1 with h1 | h1
  · obtain ⟨s, hs', z, hz, hFz⟩ := hF.retreat u ⟨hu.1, h1⟩ a ha b hb
    obtain ⟨y, hy, he⟩ := P.exists_shadowed_pushedBody hs.thin_pos hs.six_le hs.thin_plane
      (by linarith [hs.plane_le, hs.radius_le, P.scale_pos.1]) h r (rowSense_eq _ _) hs' hz
    exact ⟨y, hy, hFz.trans he.symm⟩
  · obtain ⟨y, hy, -, -, -, -, -, he⟩ := hF.follow u ⟨h1, hu.2⟩ a ha b hb
    exact ⟨y, hy, he⟩

/-- **The map of the model of a cap.** -/
theorem exists_capMap (hs : P.CapSizes w η X₀ k e R) (hO : P.IsPlanarPart i r q η e R S Ψ v)
    {H : M ≃ₜ M} (hH : ∀ j, P.IsShearing H R (q j).1)
    (htube : ∀ j, IsTube J circlePeriods (P.circle w (q j).1))
    (hd : Pairwise fun j l => Disjoint (tubeBox (P.circle w (q j).1) (2 * η))
      (tubeBox (P.circle w (q l).1) (2 * η)))
    {φ : Fin N → ℂ → ℂ} (hφ : ∀ j, IsDiscTurn (φ j))
    {F : Fin N → ℝ → ℝ → ℂ → M} (hF : ∀ j, P.IsSweep (q j).1 r X₀ k e R (F j)) :
    ∃ Φ : ℂ × ℂ → M, P.IsModelMap i r q w η X₀ k e Ψ v H φ F Φ := by
  set n : Fin N → ℤ := fun j => rowSense (C.sign (q j).1) r with hn'
  have hn : ∀ j, n j = 1 ∨ n j = -1 := fun j => rowSense_eq _ _
  have hw := hs.rise.width_pos
  have hη := hs.rise.level_pos
  choose B hBc hBi hBlev hBcol using fun j => P.exists_capBody (hH j) hs.behind (q j).2.1 r
    (htube j) hs.rise hs.tube_le hs.radius_le hs.rowsIn hs.thin_pos hs.thin_le hs.thin_plane
    hs.plane_le (hF j).continuousOn (hF j).ends (hF j).start (hF j).stop (hF j).injective
    (hF j).apart fun u hu a ha b hb => (hF j).exists_shadowed hs (q j).2.1 hu ha hb
  set E : ℂ × ℂ → M := fun z => H (C.toFun i (Ψ z.1, v z.1 z.2)) with hE
  -- the values on a body
  have hcases : ∀ j, ∀ u ∈ collaredBody (n j),
      (∃ y, P.IsShadowed e X₀ y ∧ B j u = H (P.quadrant (q j).1 y)) ∨
        ∃ p : ℂ × ℂ, |p.1.im| ≤ 2 * η ∧ ‖p.2‖ ≤ 2 * η ∧ p.2.re ≤ η ∧
          B j u = P.circle w (q j).1 p := by
    intro j u hu
    rcases collaredBody_cases hu with hu | ⟨p, hp, rfl⟩
    · obtain ⟨y, hy, he⟩ := P.exists_shadowed_pushedBody hs.thin_pos hs.six_le hs.thin_plane
        (by linarith [hs.plane_le, hs.radius_le, P.scale_pos.1]) (q j).2.1 r (hn j)
        (levelPush_mem (handle_bound hu.1).2) hu.2
      exact Or.inl ⟨y, hy, by rw [hBlev j u hu, he]; rfl⟩
    · have hb := mem_closedBall_zero_iff.1 hp.2.2
      rcases le_total p.1 3 with h3 | h3
      · obtain ⟨y, hy, he⟩ := (hF j).exists_shadowed hs (q j).2.1 ⟨hp.1.1, h3⟩ hp.2.1 hb
        exact Or.inl ⟨y, hy, by rw [((hBcol j) p hp).1 h3, he]⟩
      · have hl : p.1 - 3 ∈ Icc (0 : ℝ) 1 := ⟨by linarith, by linarith [hp.1.2]⟩
        obtain ⟨n1, n2⟩ := hs.rise.norm_socketRise_le hl (riseSquare_mem r hb)
        exact Or.inr ⟨_, by simpa using n1, n2,
          (socketRise_bound hs.rise hl (riseSquare_mem r hb)).2.1, ((hBcol j) p hp).2 h3⟩
  have hsmall : ∀ {p : ℂ × ℂ}, |p.1.im| ≤ 2 * η → ‖p.2‖ ≤ 2 * η →
      w * |p.1.im| ≤ R ∧ w * ‖p.2‖ ≤ R / 2 := fun h1 h2 =>
    ⟨by linarith [mul_le_mul_of_nonneg_left h1 hw.le, hs.tube_le, mul_pos hw hη],
      by linarith [mul_le_mul_of_nonneg_left h2 hw.le, hs.tube_le]⟩
  have hedge : ∀ j, ∀ u ∈ collaredBody (n j), ‖u.1‖ = 1 → u ∈ levelBody (n j) := by
    intro j u hu h1
    rcases collaredBody_cases hu with hu | ⟨p, hp, rfl⟩
    · exact hu
    refine (levelKink_collar_mem_iff hp).2 (le_antisymm (not_lt.1 fun hlt => ?_) hp.1.1)
    have := (isLevelled_levelKink (hn j)).isHandleMap.norm_fst_lt _ (collarPlace_mem hp)
      (by rw [norm_collarPlace_fst hp]; linarith)
    exact this.ne h1
  obtain ⟨Φ, hΦc, hΦi, hΦE, hΦB⟩ := exists_capGlue (φ := φ) hn hφ (E := E) (B := B)
    (H.continuous.comp_continuousOn hO.continuousOn) (H.injective.comp_injOn hO.injOn) hBc hBi
    (by
      intro j u hu h1
      have hu' := hedge j u hu h1
      obtain ⟨-, -, he⟩ := hO.hole_value hs j h1 (handle_bound hu'.1).2
      rw [hBlev j u hu']
      exact congrArg H he.symm)
    (by
      rintro j u hu ⟨a, b⟩ ⟨ha, hb'⟩ he
      have hb := mem_closedBall_zero_iff.1 hb'
      have hbody : ∀ z ∈ levelBody (n j), C.toFun i (Ψ a, v a b) =
          P.rowPlumbing (q j).1 e r (levelPlace (n j) z) → ‖z.1‖ = 1 := fun z hz he => by
        obtain ⟨c, hc, -, hcb, hval⟩ :=
          hO.exists_hole hs ha hb j (levelPush_mem (handle_bound hz.1).2) hz.2 he
        rw [← injOn_comp_levelPlace (hn j)
          (P.isPlumbed_rowPlumbing hs.thin_pos
            (hs.thin_le.trans (by linarith [hs.thin_le, hs.thin_pos] : R ≤ 2 * R))
            (by linarith [hs.radius_le, P.scale_pos.1]) hs.rowsIn (q j).2.1 r)
          hcb hz (hval.symm.trans he)]
        exact hc
      rcases collaredBody_cases hu with hu | ⟨p, hp, rfl⟩
      · rw [hBlev j u hu] at he
        exact hbody u hu (H.injective he)
      have hpb := mem_closedBall_zero_iff.1 hp.2.2
      rcases le_total p.1 3 with h3 | h3
      · rw [((hBcol j) p hp).1 h3] at he
        have he' := H.injective he
        rcases le_or_gt p.1 1 with h1 | h1
        · obtain ⟨s, hs', z, hz, hFz⟩ := (hF j).retreat _ ⟨hp.1.1, h1⟩ _ hp.2.1 _ hpb
          obtain ⟨c, hc, -, hcb, hval⟩ := hO.exists_hole hs ha hb j hs' hz (he'.trans hFz)
          have h0 := (hF j).apart _ ⟨hp.1.1, h3⟩ _ hp.2.1 _ hpb _ hcb (he'.symm.trans hval)
          have hlev := (levelKink_collar_mem_iff (n := n j) hp).2 h0
          refine hbody _ hlev ?_
          rw [he', h0, (hF j).start _ _ hpb]
          simp [collarPlace, h0, hn']
        · obtain ⟨y, -, hy, g1, g2, g3, g4, hFy⟩ :=
            (hF j).follow _ ⟨h1.le, h3⟩ _ hp.2.1 _ hpb
          exact absurd (hFy.symm.trans he'.symm) (hO.ne_quadrant hs ha hb j hy g1 g2 g3 g4)
      · rcases h3.eq_or_lt with e3 | e3
        · rw [((hBcol j) p hp).1 e3.symm.le] at he
          obtain ⟨y, -, hy, g1, g2, g3, g4, hFy⟩ :=
            (hF j).follow p.1 ⟨by linarith, e3.symm.le⟩ _ hp.2.1 _ hpb
          exact absurd (hFy.symm.trans (H.injective he).symm)
            (hO.ne_quadrant hs ha hb j hy g1 g2 g3 g4)
        · rw [((hBcol j) p hp).2 e3.le] at he
          have hl : p.1 - 3 ∈ Ioc (0 : ℝ) 1 := ⟨by linarith, by linarith [hp.1.2]⟩
          obtain ⟨n1, n2⟩ := hs.rise.norm_socketRise_le ⟨hl.1.le, hl.2⟩ (riseSquare_mem r hpb)
          obtain ⟨g1, g2⟩ := hO.mem_strip hs (q j).2.1 (q j).2.2 (hH j) H.injective ha hb
            (p := (⟨socketParam p.2.1, (socketRise w η X₀ k (p.1 - 3) (riseSquare r p.2.2)).1⟩,
              (socketRise w η X₀ k (p.1 - 3) (riseSquare r p.2.2)).2))
            (hsmall n1 n2).1 (hsmall (p := (⟨socketParam p.2.1, _⟩, _)) n1 n2).2 he
          exact (hs.rise.circleFibre_socketRise_ne hl (riseSquare_mem r hpb) g1 g2 rfl).elim)
    (by
      intro j l hjl
      refine disjoint_left.2 ?_
      rintro _ ⟨u, hu, rfl⟩ ⟨u', hu', he⟩
      have hne : (q j).1 ≠ (q l).1 := fun h => hjl (q.injective (Subtype.ext h))
      rcases hcases j u hu with ⟨y, hy, hye⟩ | ⟨p, p1, p2, -, hpe⟩ <;>
        rcases hcases l u' hu' with ⟨y', hy', hye'⟩ | ⟨p', p1', p2', -, hpe'⟩
      · rw [hye, hye'] at he
        exact hne (P.eq_of_shadowed_quadrant_eq hs.radius_le hs.rowsIn hs.thin_le
          (by rw [abs_of_pos hs.rise.plane_pos]; exact hs.plane_le) (q j).2.1 (q l).2.1 hy hy'
          (H.injective he).symm)
      · rw [hye, hpe'] at he
        exact hne (P.mem_strip_of_shear_eq_circle (hH l) H.injective hs.behind (q l).2.1 (q j).2.1
          hw hs.thin_pos.le hs.thin_plane hy (hsmall p1' p2').1 (hsmall p1' p2').2 he.symm).1
      · rw [hpe, hye'] at he
        exact hne (P.mem_strip_of_shear_eq_circle (hH j) H.injective hs.behind (q j).2.1 (q l).2.1
          hw hs.thin_pos.le hs.thin_plane hy' (hsmall p1 p2).1 (hsmall p1 p2).2 he).1.symm
      · rw [hpe, hpe'] at he
        exact disjoint_left.1 (hd hjl) ⟨p, ⟨p1, p2⟩, rfl⟩ ⟨p', ⟨p1', p2'⟩, he⟩)
  have hmem : ∀ j, ∀ p ∈ capCollar, levelKink (n j) (collarPlace p) ∈ collaredBody (n j) :=
    fun j p hp => Or.inr ⟨_, ⟨collarPlace_mem hp, show 1 / 2 ≤ ‖(collarPlace p).1‖ by
      rw [norm_collarPlace_fst hp]; linarith [hp.1.2]⟩, rfl⟩
  refine ⟨Φ, hΦc, hΦi, fun z hz => hΦE hz,
    fun j z hz => (hΦB j (Or.inl hz)).trans (hBlev j z hz),
    fun j p hp h => (hΦB j (hmem j p hp)).trans ((hBcol j p hp).1 h),
    fun j p hp h => (hΦB j (hmem j p hp)).trans ((hBcol j p hp).2 h), fun j u hu => ?_⟩
  rw [show Φ (capPlace N j u) = B j u from hΦB j hu]
  exact hcases j u hu

end PlumbedDiscs.CornerPlan

end DiscEmbedding
