/-
Boundary curves of bands that come back through a side of a disc.
-/
import Canon.Knot.StateSurfaceGuts.Proofs.Position.NormalBigon

/-!
# Boundary curves and cancellations

A side curve runs along a boundary curve of a set in `P` off the parabolic part.  If the set is
straight at the rims with width one, each of its crossings of a rim fills an interval of times
which runs straight across the slab.  When two consecutive crossings go through one side of a
disc there and back, the curve between them is a bigon, and pushing it lessens the rim crossings.

## Main definitions

* `SkeinStructure.Guts.IsSideCurve`: side curves.
* `SkeinStructure.Guts.DiscSystem.IsCrossingInterval`: a straight crossing of a slab.

## Main results

* `SkeinStructure.Guts.IsSideCurve.exists_crossingInterval`.
* `SkeinStructure.Guts.DiscSystem.HasNoBacktrack`: no direct crossing back.
* `SkeinStructure.Guts.IsSideCurve.exists_reduce`: the reduction at a cancellation.
-/

open Set Topology Metric
open scoped unitInterval

noncomputable section

namespace SkeinStructure.Guts

variable {X : Type*} [TopologicalSpace X] {P : Set X}

/-- The curve `γ` over the times `J` runs along the boundary curves of `T` in `P` off the
parabolic part: it is open onto its image there, repeats itself with periods only, and lifts the
paths in them. -/
structure IsSideCurve (P T : Set X) (γ : ℝ → X) (J : Set ℝ) : Prop where
  isOpen : IsOpen J
  ordConnected : J.OrdConnected
  continuousOn : ContinuousOn γ J
  mapsTo : MapsTo γ J (T ∩ (P \ parabolic P))
  period : ∀ s ∈ J, ∀ t ∈ J, γ s = γ t → s = t ∨ J = univ ∧ ∀ u, γ (u + (t - s)) = γ u
  exists_isOpen : ∀ U ⊆ J, IsOpen U → ∃ O, IsOpen O ∧
    O ∩ (T ∩ TopManifold.boundary 3 X) = γ '' U
  exists_lift : ∀ c : ℝ → X, ContinuousOn c (Icc (-1) 1) →
    MapsTo c (Icc (-1) 1) (T ∩ (P \ parabolic P)) → ∀ s ∈ J, c 0 = γ s →
      ∃ τ : ℝ → ℝ, ContinuousOn τ (Icc (-1) 1) ∧ MapsTo τ (Icc (-1) 1) J ∧ τ 0 = s ∧
        ∀ u ∈ Icc (-1 : ℝ) 1, γ (τ u) = c u

namespace DiscSystem

variable {m : ℕ} (D : DiscSystem P m)

/-- Over the increasing times `τ`, in `J`, the curve `γ` crosses the slab `i` straight over the
rim point `z`, upwards when `d` holds and downwards otherwise. -/
def IsCrossingInterval (γ : ℝ → X) (J : Set ℝ) (i : Fin m) (z : closedBall (0 : ℂ) 1) (d : Bool)
    (τ : ℝ → ℝ) : Prop :=
  ContinuousOn τ (Icc (-1) 1) ∧ StrictMonoOn τ (Icc (-1) 1) ∧ MapsTo τ (Icc (-1) 1) J ∧
    ‖(z : ℂ)‖ = 1 ∧ ∀ u ∈ Icc (-1 : ℝ) 1, γ (τ u) = D.slab i (z, height d * u)

/-- No side curve of `T` crosses a disc back directly: between two opposite crossings of one
disc it meets the middle discs again. -/
def HasNoBacktrack (T : Set X) : Prop :=
  ∀ (γ : ℝ → X) (J : Set ℝ), IsSideCurve P T γ J →
    ∀ (i : Fin m) (z₁ z₂ : closedBall (0 : ℂ) 1) (d : Bool) (τ₁ τ₂ : ℝ → ℝ),
      D.IsCrossingInterval γ J i z₁ d τ₁ → D.IsCrossingInterval γ J i z₂ (!d) τ₂ →
      τ₁ 0 < τ₂ 0 → ∃ s ∈ Ioo (τ₁ 0) (τ₂ 0), γ s ∈ D.middle

end DiscSystem

namespace IsSideCurve

open DiscSystem

variable {T : Set X} {γ : ℝ → X} {J : Set ℝ} {m : ℕ} {D : DiscSystem P m}

/-- A point of the curve over a slab within width one lies in a crossing interval. -/
theorem exists_crossingInterval (hγ : IsSideCurve P T γ J) (hk : ∀ i, D.sides i ≠ 0)
    (hwid : ∀ (i : Fin m) (z : closedBall (0 : ℂ) 1) (t : ℝ), ‖(z : ℂ)‖ = 1 → |t| ≤ 1 →
      (D.slab i (z, t) ∈ T ↔ D.slab i (z, 0) ∈ T))
    {s : ℝ} (hs : s ∈ J) {i : Fin m} {z : closedBall (0 : ℂ) 1} {t : ℝ} (ht : t ∈ Icc (-1 : ℝ) 1)
    (he : γ s = D.slab i (z, t)) :
    ∃ d τ, D.IsCrossingInterval γ J i z d τ ∧ τ (height d * t) = s := by
  obtain ⟨hsT, hsP⟩ := hγ.mapsTo hs
  rw [he] at hsT hsP
  have hz : ‖(z : ℂ)‖ = 1 := ((D.slab_mem_iff i _).1 hsP.1).1
  obtain ⟨θ, rfl⟩ := exists_eq_rimPoint hz
  have hpos := (slab_rimPoint_mem_iff (hk i) θ t).1 hsP
  have h0 := (hwid i _ t hz (abs_le.2 ht)).1 hsT
  have hline : ∀ u ∈ Icc (-1 : ℝ) 1,
      D.slab i (rimPoint θ, u) ∈ T ∩ (P \ parabolic P) := fun u hu =>
    ⟨(hwid i _ u hz (abs_le.2 hu)).2 h0, (slab_rimPoint_mem_iff (hk i) θ u).2 hpos⟩
  -- lift in two steps, from the point to the middle and from there to both ends
  obtain ⟨τ₁, hτ₁c, hτ₁J, hτ₁0, hτ₁⟩ := hγ.exists_lift
    (fun u => D.slab i (rimPoint θ, t * (1 - |u|)))
    (((D.isOpenEmbedding_slab i).continuous.comp (by fun_prop)).continuousOn)
    (fun u hu => hline _ (by
      have h1 : |u| ≤ 1 := abs_le.2 hu
      rw [mem_Icc, ← abs_le, abs_mul, abs_of_nonneg (sub_nonneg.2 h1)]
      exact mul_le_one₀ (abs_le.2 ht) (sub_nonneg.2 h1) (by linarith [abs_nonneg u])))
    s hs (by simp [he])
  have h1m : (1 : ℝ) ∈ Icc (-1 : ℝ) 1 := right_mem_Icc.2 (by norm_num)
  obtain ⟨τ₀, hτc, hτJ, hτ0, hτ⟩ := hγ.exists_lift (fun u => D.slab i (rimPoint θ, u))
    (((D.isOpenEmbedding_slab i).continuous.comp (by fun_prop)).continuousOn) hline (τ₁ 1)
    (hτ₁J h1m) (by simp [hτ₁ 1 h1m])
  -- the lift passes the point
  have hper : γ (τ₀ t) = γ s := (hτ t ht).trans he.symm
  obtain ⟨τ, hτc, hτJ, hτs, hτ⟩ : ∃ τ : ℝ → ℝ, ContinuousOn τ (Icc (-1) 1) ∧
      MapsTo τ (Icc (-1) 1) J ∧ τ t = s ∧
      ∀ u ∈ Icc (-1 : ℝ) 1, γ (τ u) = D.slab i (rimPoint θ, u) := by
    rcases hγ.period _ (hτJ ht) _ hs hper with h | ⟨hJ, h⟩
    · exact ⟨τ₀, hτc, hτJ, h, hτ⟩
    · exact ⟨fun u => τ₀ u + (s - τ₀ t), hτc.add continuousOn_const,
        fun u _ => hJ ▸ mem_univ _, by ring, fun u hu => (h _).trans (hτ u hu)⟩
  have hinj : InjOn τ (Icc (-1) 1) := fun u hu v hv e => by
    have := congrArg γ e
    rw [hτ u hu, hτ v hv] at this
    exact (Prod.mk.inj ((D.isOpenEmbedding_slab i).injective this)).2
  rcases hτc.strictMonoOn_of_injOn_Icc' (by norm_num) hinj with hm | hm
  · exact ⟨true, τ, ⟨hτc, hm, hτJ, hz, fun u hu => by rw [hτ u hu]; simp [height]⟩,
      by simpa [height] using hτs⟩
  · have hneg : ∀ u ∈ Icc (-1 : ℝ) 1, -u ∈ Icc (-1 : ℝ) 1 := fun u hu =>
      ⟨by linarith [hu.2], by linarith [hu.1]⟩
    refine ⟨false, fun u => τ (-u), ⟨hτc.comp continuous_neg.continuousOn hneg,
      fun u hu v hv huv => hm (hneg v hv) (hneg u hu) (neg_lt_neg huv),
      fun u hu => hτJ (hneg u hu), hz, fun u hu => ?_⟩, ?_⟩
    · rw [hτ _ (hneg u hu)]
      simp [height]
    · simpa [height] using hτs

/-- A crossing interval holds no other crossing time. -/
theorem eq_of_mem_middle {i : Fin m} {z : closedBall (0 : ℂ) 1} {d : Bool} {τ : ℝ → ℝ}
    (hτ : D.IsCrossingInterval γ J i z d τ) {u : ℝ} (hu : u ∈ Icc (-1 : ℝ) 1)
    (hm : γ (τ u) ∈ D.middle) : u = 0 := by
  rw [hτ.2.2.2.2 u hu] at hm
  obtain ⟨l, p, hp, hpe⟩ := mem_iUnion.1 hm
  obtain rfl : l = i := by
    by_contra hne
    exact disjoint_left.1 (D.disjoint_range hne) ⟨p, hpe⟩ ⟨_, rfl⟩
  have := congrArg Prod.snd ((D.isOpenEmbedding_slab l).injective hpe)
  rw [show p.2 = 0 from hp] at this
  cases d <;> simp [height] at this <;> linarith

/-- The middle time of a crossing interval is a crossing of a middle disc. -/
private theorem mem_middle_zero {i : Fin m} {z : closedBall (0 : ℂ) 1} {d : Bool} {τ : ℝ → ℝ}
    (hτ : D.IsCrossingInterval γ J i z d τ) : γ (τ 0) ∈ D.middle := by
  rw [hτ.2.2.2.2 0 ⟨by norm_num, by norm_num⟩, mul_zero]
  exact mem_iUnion.2 ⟨i, (z, 0), rfl, rfl⟩

/-- **At a cancellation the rim crossings can be lessened.** -/
theorem exists_reduce (hX : IsPared P) (hD : D.IsPrime) (hT : IsClosed T)
    (hR : D.IsRimStraight T)
    (hwid : ∀ (i : Fin m) (z : closedBall (0 : ℂ) 1) (t : ℝ), ‖(z : ℂ)‖ = 1 → |t| ≤ 1 →
      (D.slab i (z, t) ∈ T ↔ D.slab i (z, 0) ∈ T))
    (hγ : IsSideCurve P T γ J) {i : Fin m} {z₁ z₂ : closedBall (0 : ℂ) 1} {d : Bool}
    {τ₁ τ₂ : ℝ → ℝ} (h₁ : D.IsCrossingInterval γ J i z₁ d τ₁)
    (h₂ : D.IsCrossingInterval γ J i z₂ (!d) τ₂) (hlt : τ₁ 0 < τ₂ 0)
    (hnone : ∀ s ∈ Ioo (τ₁ 0) (τ₂ 0), γ s ∉ D.middle) :
    ∃ h : I → X ≃ₜ X, KeepsSet P h ∧ D.IsRimStraight (h 1 '' T) ∧
      D.rimCrossings (h 1 '' T) ⊂ D.rimCrossings T := by
  classical
  have := hX.t2Space
  have hk : ∀ i, D.sides i ≠ 0 := fun i => by linarith [hD.two_le_sides i]
  obtain ⟨hτ₁c, hm₁, hJ₁, hz₁, hγ₁⟩ := id h₁
  obtain ⟨hτ₂c, hm₂, hJ₂, hz₂, hγ₂⟩ := id h₂
  have m0 : (0 : ℝ) ∈ Icc (-1 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have m1 : (1 : ℝ) ∈ Icc (-1 : ℝ) 1 := right_mem_Icc.2 (by norm_num)
  have m1' : (-1 : ℝ) ∈ Icc (-1 : ℝ) 1 := left_mem_Icc.2 (by norm_num)
  have hd : height (!d) = -height d := by cases d <;> simp [height]
  -- the rim points differ
  have hne : z₁ ≠ z₂ := by
    rintro rfl
    have h0 : γ (τ₁ 0) = γ (τ₂ 0) := by simp [hγ₁ 0 m0, hγ₂ 0 m0]
    rcases hγ.period _ (hJ₁ m0) _ (hJ₂ m0) h0 with h | ⟨-, hp⟩
    · exact hlt.ne h
    set p := τ₂ 0 - τ₁ 0
    -- a time after the first crossing, carried to after the second
    obtain ⟨u, hu, hu1, hu2⟩ : ∃ u : ℝ, 0 < u ∧ u ≤ 1 ∧ τ₁ u + p < τ₂ 1 := by
      have hev : ∀ᶠ u in 𝓝[Icc (-1 : ℝ) 1] 0, τ₁ u + p < τ₂ 1 := by
        refine ((hτ₁c 0 m0).add continuousWithinAt_const).eventually_lt continuousWithinAt_const ?_
        show τ₁ 0 + p < τ₂ 1
        rw [show τ₁ 0 + p = τ₂ 0 by ring]
        exact hm₂ m0 m1 one_pos
      obtain ⟨ε, hε, hεu⟩ := Metric.mem_nhdsWithin_iff.1 hev
      refine ⟨min (ε / 2) 1, lt_min (half_pos hε) one_pos, min_le_right _ _, hεu ⟨?_, ?_, ?_⟩⟩
      · rw [mem_ball, Real.dist_eq, sub_zero, abs_of_pos (lt_min (half_pos hε) one_pos)]
        linarith [min_le_left (ε / 2) 1]
      · linarith [lt_min (half_pos hε) one_pos]
      · exact min_le_right _ _
    have hum : u ∈ Icc (-1 : ℝ) 1 := ⟨by linarith, hu1⟩
    have hin : τ₁ u + p ∈ Icc (τ₂ 0) (τ₂ 1) :=
      ⟨by linarith [hm₁ m0 hum hu, show τ₂ 0 = τ₁ 0 + p by ring], hu2.le⟩
    obtain ⟨v, hv, hve⟩ := intermediate_value_Icc (zero_le_one' ℝ)
      (hτ₂c.mono (Icc_subset_Icc (by norm_num) le_rfl)) hin
    have hve' : γ (τ₂ v) = γ (τ₁ u) := by rw [hve, hp]
    rw [hγ₂ v ⟨by linarith [hv.1], hv.2⟩, hγ₁ u hum] at hve'
    have h2 := congrArg Prod.snd ((D.isOpenEmbedding_slab i).injective hve')
    cases d <;> simp [height] at h2 <;> linarith [hv.1]
  set e₁ := τ₁ 1 with he₁
  set e₂ := τ₂ (-1) with he₂
  have hmid₁ := mem_middle_zero h₁
  have hmid₂ := mem_middle_zero h₂
  have he12 : e₁ < e₂ := by
    by_contra! hle
    rcases le_or_gt (τ₂ 0) e₁ with hA | hA
    · obtain ⟨v, hv, hve⟩ := intermediate_value_Icc (zero_le_one' ℝ)
        (hτ₁c.mono (Icc_subset_Icc (by norm_num) le_rfl)) ⟨hlt.le, hA⟩
      have hv0 := eq_of_mem_middle h₁ ⟨by linarith [hv.1], hv.2⟩ (hve ▸ hmid₂)
      rw [hv0] at hve
      exact hlt.ne hve
    · obtain ⟨v, hv, hve⟩ := intermediate_value_Icc (show (-1 : ℝ) ≤ 0 by norm_num)
        (hτ₂c.mono (Icc_subset_Icc le_rfl (by norm_num))) ⟨hle, hA.le⟩
      have hv' : γ (τ₂ v) = γ (τ₁ 1) := by rw [hve]
      rw [hγ₂ v ⟨hv.1, by linarith [hv.2]⟩, hγ₁ 1 m1] at hv'
      exact hne (Prod.mk.inj ((D.isOpenEmbedding_slab i).injective hv')).1.symm
  have hτ₁e : τ₁ 0 < e₁ := hm₁ m0 m1 one_pos
  have hτ₂e : e₂ < τ₂ 0 := hm₂ m1' m0 (by norm_num)
  have hsubJ : Icc (τ₁ 0) (τ₂ 0) ⊆ J := hγ.ordConnected.out (hJ₁ m0) (hJ₂ m0)
  -- strictly between there is no point over a slab
  have hfree : ∀ s ∈ Ioo e₁ e₂, ∀ l z t, |t| ≤ 1 → γ s ≠ D.slab l (z, t) := by
    intro s hs l z t ht he
    obtain ⟨d', τ', hτ', hτs⟩ := hγ.exists_crossingInterval hk hwid
      (hsubJ ⟨by linarith [hs.1], by linarith [hs.2]⟩) (abs_le.1 ht) he
    obtain ⟨hτ'c, hm', -, -, hγ'⟩ := id hτ'
    have hu : height d' * t ∈ Icc (-1 : ℝ) 1 := by
      cases d' <;> simp [height] <;> constructor <;> linarith [(abs_le.1 ht).1, (abs_le.1 ht).2]
    have hmid' := mem_middle_zero hτ'
    rcases le_total (τ' 0) s with hA | hA
    · -- the middle of the interval is at or before the first crossing
      have hle : τ' 0 ≤ τ₁ 0 := not_lt.1 fun h => hnone _ ⟨h, by linarith [hs.2]⟩ hmid'
      have hrev : 0 ≤ height d' * t := (hm'.le_iff_le m0 hu).1 (hτs.symm ▸ hA)
      obtain ⟨v, hv, hve⟩ := intermediate_value_Icc hrev (hτ'c.mono fun w hw =>
        ⟨by linarith [hw.1], hw.2.trans hu.2⟩) ⟨hle, hτs.symm ▸ (by linarith [hs.1])⟩
      have hv0 := eq_of_mem_middle hτ' ⟨by linarith [hv.1], hv.2.trans hu.2⟩ (hve ▸ hmid₁)
      rw [hv0] at hve
      -- then it is the first interval, which ends earlier
      obtain ⟨rfl, rfl⟩ : i = l ∧ z₁ = z := by
        have h0 : D.slab i (z₁, 0) = D.slab l (z, 0) := by
          have := congrArg γ hve
          rw [hγ' 0 m0, hγ₁ 0 m0, mul_zero, mul_zero] at this
          exact this.symm
        obtain rfl : i = l := by
          by_contra hne'
          exact disjoint_left.1 (D.disjoint_range hne') ⟨_, h0⟩ ⟨_, rfl⟩
        exact ⟨rfl, (Prod.mk.inj ((D.isOpenEmbedding_slab i).injective h0)).1⟩
      obtain ⟨w, hw, hwe⟩ := intermediate_value_Icc hrev (hτ'c.mono fun w hw =>
        ⟨by linarith [hw.1], hw.2.trans hu.2⟩)
        (show e₁ ∈ Icc (τ' 0) (τ' (height d' * t)) from ⟨by linarith, hτs.symm ▸ hs.1.le⟩)
      have hwe' : γ (τ' w) = γ (τ₁ 1) := by rw [hwe]
      rw [hγ' w ⟨by linarith [hw.1], hw.2.trans hu.2⟩, hγ₁ 1 m1] at hwe'
      have h2 := congrArg Prod.snd ((D.isOpenEmbedding_slab i).injective hwe')
      have : w = height d' * t := by
        have hw1 : w ≤ height d' * t := hw.2
        cases d <;> cases d' <;> simp [height] at h2 hw1 hu ⊢ <;>
          linarith [hw.1, (abs_le.1 ht).1, (abs_le.1 ht).2]
      rw [this, hτs] at hwe
      exact hs.1.ne' hwe
    · -- the middle of the interval is at or after the second crossing
      have hge : τ₂ 0 ≤ τ' 0 := not_lt.1 fun h => hnone _ ⟨by linarith [hs.1], h⟩ hmid'
      have hrev : height d' * t ≤ 0 := (hm'.le_iff_le hu m0).1 (hτs.symm ▸ hA)
      obtain ⟨v, hv, hve⟩ := intermediate_value_Icc hrev (hτ'c.mono fun w hw =>
        ⟨hu.1.trans hw.1, by linarith [hw.2]⟩) ⟨hτs.symm ▸ (by linarith [hs.2]), hge⟩
      have hv0 := eq_of_mem_middle hτ' ⟨hu.1.trans hv.1, by linarith [hv.2]⟩ (hve ▸ hmid₂)
      rw [hv0] at hve
      obtain ⟨rfl, rfl⟩ : i = l ∧ z₂ = z := by
        have h0 : D.slab i (z₂, 0) = D.slab l (z, 0) := by
          have := congrArg γ hve
          rw [hγ' 0 m0, hγ₂ 0 m0, mul_zero, mul_zero] at this
          exact this.symm
        obtain rfl : i = l := by
          by_contra hne'
          exact disjoint_left.1 (D.disjoint_range hne') ⟨_, h0⟩ ⟨_, rfl⟩
        exact ⟨rfl, (Prod.mk.inj ((D.isOpenEmbedding_slab i).injective h0)).1⟩
      obtain ⟨w, hw, hwe⟩ := intermediate_value_Icc hrev (hτ'c.mono fun w hw =>
        ⟨hu.1.trans hw.1, by linarith [hw.2]⟩)
        (show e₂ ∈ Icc (τ' (height d' * t)) (τ' 0) from ⟨hτs.symm ▸ hs.2.le, by linarith⟩)
      have hwe' : γ (τ' w) = γ (τ₂ (-1)) := by rw [hwe]
      rw [hγ' w ⟨hu.1.trans hw.1, by linarith [hw.2]⟩, hγ₂ (-1) m1', hd] at hwe'
      have h2 := congrArg Prod.snd ((D.isOpenEmbedding_slab i).injective hwe')
      have : w = height d' * t := by
        have hw1 : height d' * t ≤ w := hw.1
        cases d <;> cases d' <;> simp [height] at h2 hw1 hu ⊢ <;>
          linarith [hw.2, (abs_le.1 ht).1, (abs_le.1 ht).2]
      rw [this, hτs] at hwe
      exact hs.2.ne hwe
  -- the arc
  let aff : ℝ → ℝ := fun x => e₁ + x * (e₂ - e₁)
  have haff : MapsTo aff (Icc 0 1) (Icc e₁ e₂) := fun x hx =>
    ⟨by nlinarith [hx.1], by nlinarith [hx.2]⟩
  have haffJ : MapsTo aff (Icc 0 1) J := fun x hx =>
    hsubJ ⟨by linarith [(haff hx).1], by linarith [(haff hx).2]⟩
  set β : ℝ → X := fun x => γ (aff x) with hβ
  have hβc : ContinuousOn β (Icc 0 1) := hγ.continuousOn.comp (by fun_prop) haffJ
  have hside₁ : γ e₁ = D.side i d z₁ := by rw [he₁, hγ₁ 1 m1, mul_one]; rfl
  have hside₂ : γ e₂ = D.side i d z₂ := by
    rw [he₂, hγ₂ (-1) m1', hd]; simp [side]
  have hβ0 : β 0 = D.side i d z₁ := by simp [hβ, aff, hside₁]
  have hβ1 : β 1 = D.side i d z₂ := by simp [hβ, aff, hside₂]
  have hopen : ∀ x ∈ Ioo (0 : ℝ) 1, aff x ∈ Ioo e₁ e₂ := fun x hx =>
    ⟨by show e₁ < e₁ + _; nlinarith [hx.1], by show e₁ + _ < e₂; nlinarith [hx.2]⟩
  have hβP : MapsTo β (Icc 0 1) (P \ parabolic P) := fun x hx => (hγ.mapsTo (haffJ hx)).2
  have hβcut : MapsTo β (Icc 0 1) D.cut := fun x hx l hl => by
    obtain ⟨⟨w, t⟩, ht, hwt⟩ := hl
    rcases hx.1.eq_or_lt with rfl | h0
    · exact side_mem_cut i d z₁ l ⟨(w, t), ht, hwt.trans hβ0⟩
    rcases hx.2.eq_or_lt with rfl | h1
    · exact side_mem_cut i d z₂ l ⟨(w, t), ht, hwt.trans hβ1⟩
    exact hfree _ (hopen x ⟨h0, h1⟩) l w t (abs_le.2 ⟨ht.1.le, ht.2.le⟩) hwt.symm
  have hβside : ∀ x ∈ Ioo (0 : ℝ) 1, ∀ l c w, β x ≠ D.side l c w := fun x hx l c w =>
    hfree _ (hopen x hx) l w (height c) (by cases c <;> simp [height])
  have hβi : InjOn β (Icc 0 1) := by
    intro x hx y hy e
    by_contra hxy
    rcases hγ.period _ (haffJ hx) _ (haffJ hy) e with h | ⟨-, hp⟩
    · exact hxy (mul_right_cancel₀ (sub_pos.2 he12).ne' (add_left_cancel h))
    -- a period shorter than the gap carries a crossing between the two
    have key : ∀ q, 0 < q → q ≤ e₂ - e₁ → (∀ u, γ (u + q) = γ u) → False := fun q hq hq' hp =>
      hnone (τ₁ 0 + q) ⟨by linarith, by linarith⟩ (hp (τ₁ 0) ▸ hmid₁)
    rcases lt_or_gt_of_ne hxy with h | h
    · refine key (aff y - aff x) (by show 0 < (e₁ + _) - (e₁ + _); nlinarith) ?_ hp
      show (e₁ + _) - (e₁ + _) ≤ _
      nlinarith [hy.2, hx.1]
    · refine key (aff x - aff y) (by show 0 < (e₁ + _) - (e₁ + _); nlinarith) ?_ fun u => ?_
      · show (e₁ + _) - (e₁ + _) ≤ _
        nlinarith [hx.2, hy.1]
      · have := hp (u + (aff x - aff y))
        rw [← this]; congr 1; ring
  -- one edge
  have hedge₁ : z₁ ∈ D.edges i :=
    (D.slab_mem_iff i _).1 (hβ0 ▸ (hβP (left_mem_Icc.2 zero_le_one)).1 :)
  have hedge₂ : z₂ ∈ D.edges i :=
    (D.slab_mem_iff i _).1 (hβ1 ▸ (hβP (right_mem_Icc.2 zero_le_one)).1 :)
  have hface : D.face (D.side i d z₁) = D.face (D.side i d z₂) := by
    refine connectedComponentIn_eq ?_
    exact hβ0 ▸ hβ1 ▸ (isPreconnected_Icc.image β hβc).subset_connectedComponentIn
      (mem_image_of_mem β (left_mem_Icc.2 zero_le_one))
      (fun w ⟨x, hx, hw⟩ => hw ▸ ⟨(hβP hx).1, hβcut hx⟩)
      (mem_image_of_mem β (right_mem_Icc.2 zero_le_one))
  obtain ⟨j, hj1, hjc, -⟩ := exists_face_side_eq_edgeFace hedge₁ (hk i)
  have hj2 : z₂ ∈ D.edgeArc i j := hjc ▸ hD.edge_eq i d z₁ hedge₁ z₂ hedge₂ hface
  obtain ⟨θ₁, hθ₁, hz₁e⟩ := hj1
  obtain ⟨θ₂, hθ₂, hz₂e⟩ := hj2
  -- nothing else near the arc
  obtain ⟨N, hN, hNeq⟩ := hγ.exists_isOpen (Ioo (τ₁ 0) (τ₂ 0))
    (fun x hx => hsubJ (Ioo_subset_Icc_self hx)) isOpen_Ioo
  have hβN : β '' Icc 0 1 ⊆ N := fun w ⟨x, hx, hw⟩ => (hNeq.superset ⟨aff x,
    ⟨by linarith [(haff hx).1], by linarith [(haff hx).2]⟩, hw⟩).1
  have hnear : T ∩ N ∩ TopManifold.boundary 3 X ⊆ β '' Icc 0 1 ∪ D.slab i ''
      {p | (p.1 = z₁ ∨ p.1 = z₂) ∧ height d * p.2 ∈ Icc (0 : ℝ) 1} := by
    rintro w ⟨⟨hwT, hwN⟩, hwY⟩
    obtain ⟨s, hs, rfl⟩ := hNeq.subset ⟨hwN, hwT, hwY⟩
    rcases le_or_gt s e₁ with hA | hA
    · obtain ⟨v, hv, hve⟩ := intermediate_value_Icc (zero_le_one' ℝ)
        (hτ₁c.mono (Icc_subset_Icc (by norm_num) le_rfl)) ⟨hs.1.le, hA⟩
      refine Or.inr ⟨(z₁, height d * v), ⟨Or.inl rfl, ?_⟩, ?_⟩
      · cases d <;> simpa [height] using hv
      · rw [← hve, hγ₁ v ⟨by linarith [hv.1], hv.2⟩]
    rcases le_or_gt e₂ s with hB | hB
    · obtain ⟨v, hv, hve⟩ := intermediate_value_Icc (show (-1 : ℝ) ≤ 0 by norm_num)
        (hτ₂c.mono (Icc_subset_Icc le_rfl (by norm_num))) ⟨hB, hs.2.le⟩
      refine Or.inr ⟨(z₂, height d * (-v)), ⟨Or.inr rfl, ?_⟩, ?_⟩
      · cases d <;> simp [height] <;> constructor <;> linarith [hv.1, hv.2]
      · rw [← hve, hγ₂ v ⟨hv.1, by linarith [hv.2]⟩, hd]; simp
    · refine Or.inl ⟨(s - e₁) / (e₂ - e₁), ⟨div_nonneg (by linarith) (by linarith),
        (div_le_one (by linarith)).2 (by linarith)⟩, ?_⟩
      show γ (e₁ + _) = γ s
      rw [div_mul_cancel₀ _ (sub_pos.2 he12).ne', add_sub_cancel]
  have hlen : ∀ {a c : ℝ},
      a ∈ Icc (Real.pi * (2 * (j : ℕ)) / D.sides i) (Real.pi * (2 * (j : ℕ) + 1) / D.sides i) →
      c ∈ Icc (Real.pi * (2 * (j : ℕ)) / D.sides i) (Real.pi * (2 * (j : ℕ) + 1) / D.sides i) →
      c < a + 2 * Real.pi ∧ ∀ θ ∈ Icc a c, 0 ≤ Real.sin (D.sides i * θ) := by
    intro a c ha hc
    refine ⟨?_, fun θ hθ => ?_⟩
    · have h1 : Real.pi * (2 * (j : ℕ) + 1) / D.sides i =
          Real.pi * (2 * (j : ℕ)) / D.sides i + Real.pi / D.sides i := by ring
      have h2 : Real.pi / D.sides i ≤ Real.pi :=
        div_le_self Real.pi_pos.le (by exact_mod_cast Nat.one_le_iff_ne_zero.2 (hk i))
      linarith [ha.1, hc.2, Real.pi_pos]
    · have hm : rimPoint θ ∈ D.edgeArc i j := ⟨θ, ⟨ha.1.trans hθ.1, hθ.2.trans hc.2⟩, rfl⟩
      exact im_pow_rimPoint θ _ ▸ (edgeArc_subset_edges i j hm).2
  have hcr : ∀ z : closedBall (0 : ℂ) 1, z = z₁ ∨ z = z₂ → D.slab i (z, 0) ∈ T := by
    rintro z (rfl | rfl)
    · simpa [hγ₁ 0 m0] using (hγ.mapsTo (hJ₁ m0)).1
    · simpa [hγ₂ 0 m0] using (hγ.mapsTo (hJ₂ m0)).1
  subst hz₁e hz₂e
  rcases lt_or_gt_of_ne (show θ₁ ≠ θ₂ from fun h => hne (h ▸ rfl)) with h | h
  · obtain ⟨hp, hs⟩ := hlen hθ₁ hθ₂
    exact exists_push_bigon hX hk hT hR hwid h hp hs (hcr _ (Or.inl rfl)) (hcr _ (Or.inr rfl))
      hβc hβi hβ0 hβ1 hβP hβcut hβside hN hβN hnear
  · obtain ⟨hp, hs⟩ := hlen hθ₂ hθ₁
    have hrev : MapsTo (fun x : ℝ => 1 - x) (Icc 0 1) (Icc 0 1) := fun x hx =>
      ⟨by linarith [hx.2], by linarith [hx.1]⟩
    refine exists_push_bigon hX hk hT hR hwid h hp hs (hcr _ (Or.inr rfl)) (hcr _ (Or.inl rfl))
      (β := β ∘ fun x => 1 - x) (b := d)
      (hβc.comp (by fun_prop) hrev)
      (fun x hx y hy e => by linarith [hβi (hrev hx) (hrev hy) e])
      (by simp [hβ1]) (by simp [hβ0]) (hβP.comp hrev) (hβcut.comp hrev)
      (fun x hx => hβside _ ⟨by linarith [hx.2], by linarith [hx.1]⟩) hN ?_ ?_
    · exact (image_comp _ _ _).subset.trans ((image_mono hrev.image_subset).trans hβN)
    · have himg : (fun x : ℝ => 1 - x) '' Icc 0 1 = Icc 0 1 := by
        simp [image_const_sub_Icc]
      rw [image_comp, himg]
      refine hnear.trans (union_subset_union_right _ (image_mono ?_))
      rintro p ⟨hp1, hp2⟩
      exact ⟨hp1.symm, hp2⟩

end IsSideCurve

end SkeinStructure.Guts

end
