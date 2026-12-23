/-
The sphere of a ball beside one side of a disc as a disc in the plane.
-/
import Canon.Knot.StateSurfaceGuts.Proofs.Existence.Compression.CutBalls
import Canon.Knot.StateSurfaceGuts.Proofs.Existence.EdgeArcs
import Canon.Lemmas.SkeinStructure.Guts.BallCharts

/-!
# The sphere beside a side

The sphere of the ball at a side of a disc is that side and a disc.  The disc can be taken to be
the closed disc of radius `2`, the annulus beyond radius `1` being the collar of the side in its
slab.

## Main results

* `SkeinStructure.Guts.DiscSystem.exists_collarDisc`.
-/

open Set Metric Topology Filter TopManifold BallCut

noncomputable section

namespace SkeinStructure.Guts.DiscSystem

variable {X : Type*} [TopologicalSpace X] {P : Set X} {m : ℕ}

/-- A point divided by its norm lies in the unit disc. -/
theorem div_norm_mem_closedBall (w : ℂ) : w / (‖w‖ : ℂ) ∈ closedBall (0 : ℂ) 1 := by
  rw [mem_closedBall_zero_iff, norm_div, Complex.norm_real, norm_norm]
  exact div_self_le_one _

/-- The direction of a point as a point of the unit disc. -/
def unitPoint (w : ℂ) : closedBall (0 : ℂ) 1 :=
  ⟨w / (‖w‖ : ℂ), div_norm_mem_closedBall w⟩

/-- The direction is continuous away from the origin. -/
theorem continuousOn_unitPoint : ContinuousOn unitPoint {0}ᶜ := by
  rw [IsInducing.subtypeVal.continuousOn_iff]
  exact continuousOn_id.div (Complex.continuous_ofReal.comp continuous_norm).continuousOn
    fun w hw => by simpa using hw

/-- The direction of a positive multiple of a point of the circle is that point. -/
theorem unitPoint_ofReal_mul {z : closedBall (0 : ℂ) 1} (hz : ‖(z : ℂ)‖ = 1) {r : ℝ} (hr : 0 < r) :
    unitPoint (r * z) = z := by
  refine Subtype.ext ?_
  simp [unitPoint, hz, abs_of_pos hr, Complex.ofReal_ne_zero.2 hr.ne']

variable [T2Space X] {D : DiscSystem P m}

/-- The ball at a side, the side left out, is a disc with the collar of the side in standard
form. -/
theorem exists_collarDisc (hM : IsTopologicalManifold 3 X) (i : Fin m) (b : Bool) :
    ∃ τ : ℂ → X, ContinuousOn τ (closedBall 0 2) ∧ InjOn τ (closedBall 0 2) ∧
      MapsTo τ (closedBall 0 2) (connectedComponentIn D.cut (D.side i b 0) ∩
        (boundary 3 X ∪ ⋃ l, ⋃ c, range (D.side l c))) ∧
      connectedComponentIn D.cut (D.side i b 0) ∩ (boundary 3 X ∪ ⋃ l, ⋃ c, range (D.side l c)) ⊆
        range (D.side i b) ∪ τ '' closedBall 0 2 ∧
      (∀ w ∈ closedBall (0 : ℂ) 2, τ w ∈ range (D.side i b) → ‖w‖ = 2) ∧
      ∀ w : ℂ, 1 ≤ ‖w‖ → ‖w‖ ≤ 2 → τ w = D.slab i (unitPoint w, height b * (3 - ‖w‖)) := by
  set B := connectedComponentIn D.cut (D.side i b 0) with hBdef
  set T : Set X := boundary 3 X ∪ ⋃ l, ⋃ c, range (D.side l c) with hT
  have hB : IsBallPair (ℂ × ℝ) B T := isBallPair_component hM (range_side_subset_cut i b ⟨0, rfl⟩)
  have hbb : height b * height b = 1 := by cases b <;> simp [height]
  have hB0 : ∀ z, connectedComponentIn D.cut (D.side i b z) = B := fun z =>
    connectedComponentIn_side_eq i b z 0
  have hside : ∀ z, D.side i b z ∈ B ∩ T := fun z =>
    ⟨hB0 z ▸ mem_connectedComponentIn (range_side_subset_cut (D := D) i b ⟨z, rfl⟩),
      Or.inr (mem_iUnion₂.2 ⟨i, b, z, rfl⟩)⟩
  have hcol : ∀ (z : closedBall (0 : ℂ) 1) (t : ℝ), ‖(z : ℂ)‖ = 1 → 1 ≤ t →
      D.slab i (z, height b * t) ∈ B ∩ T := fun z t hz ht =>
    ⟨hB0 z ▸ slab_mem_component (D := D) i b z (by rw [← mul_assoc, hbb, one_mul]; exact ht),
      Or.inl ((D.slab_mem_boundary_iff i _).2 hz)⟩
  have hheight : ∀ {s t : ℝ}, height b * s = height b * t → s = t := fun h =>
    mul_left_cancel₀ (left_ne_zero_of_mul (hbb.symm ▸ one_ne_zero)) h
  have hinj := (D.isOpenEmbedding_slab i).injective
  have hcirc : ∀ u : Circle, (u : ℂ) ∈ closedBall (0 : ℂ) 1 := fun u =>
    mem_closedBall_zero_iff.2 (Circle.norm_coe u).le
  -- the cap beyond the height two
  set C₀ := range (D.side i b) ∪
    D.slab i '' ((fun p : closedBall (0 : ℂ) 1 × ℝ => (p.1, height b * p.2)) ''
      ({z : closedBall (0 : ℂ) 1 | ‖(z : ℂ)‖ = 1} ×ˢ Ico (1 : ℝ) 2)) with hC₀
  obtain ⟨f, hfc, hfi, hfm, hfb, hfC⟩ := exists_cap_of_ball hB
    (γ := fun u : Circle => D.slab i (⟨u, hcirc u⟩, height b * 2))
    ((D.isOpenEmbedding_slab i).continuous.comp (by fun_prop))
    (fun u v h => Circle.coe_injective (congrArg (fun p => (p.1 : ℂ)) (hinj h) :))
    (fun u => hcol _ 2 (Circle.norm_coe u) one_le_two) (hside 0) (by
      rintro ⟨u, hu⟩
      have := congrArg (fun p => (p.1 : ℂ)) (hinj hu)
      exact Circle.coe_ne_zero u this)
  have hfC₀ : ∀ z ∈ closedBall (0 : ℂ) 1, f z ∉ C₀ := by
    refine hfC _ (union_subset (range_subset_iff.2 hside) ?_) ?_ (Or.inl ⟨0, rfl⟩) ?_
    · rintro _ ⟨_, ⟨⟨z, t⟩, ⟨hz, ht⟩, rfl⟩, rfl⟩
      exact hcol z t hz ht.1
    · have hp : D.side i b ⟨1, by simp⟩ ∈ D.slab i ''
          ((fun p : closedBall (0 : ℂ) 1 × ℝ => (p.1, height b * p.2)) ''
            ({z : closedBall (0 : ℂ) 1 | ‖(z : ℂ)‖ = 1} ×ˢ Ico (1 : ℝ) 2)) :=
        ⟨_, ⟨(⟨1, by simp⟩, 1), ⟨by simp, le_rfl, one_lt_two⟩, rfl⟩, by simp [side]⟩
      refine IsPreconnected.union _ (mem_range_self _) hp (isPreconnected_range_side i b) ?_
      refine ((IsPreconnected.prod ?_ isPreconnected_Ico).image _ (by fun_prop)).image _
        (D.isOpenEmbedding_slab i).continuous.continuousOn
      rw [← IsEmbedding.subtypeVal.isInducing.isPreconnected_image]
      convert isPreconnected_sphere (by simp [Complex.rank_real_complex]) (0 : ℂ) 1
      ext z
      simp +contextual
    · refine disjoint_left.2 ?_
      rintro _ (⟨z, rfl⟩ | ⟨_, ⟨⟨z, t⟩, ⟨-, ht⟩, rfl⟩, rfl⟩) ⟨u, hu⟩
      · have h := congrArg Prod.snd (hinj hu)
        rw [← mul_one (height b)] at h
        simp only [mul_one] at h
        have := hheight (h.trans (mul_one _).symm)
        norm_num at this
      · exact ht.2.ne (hheight (congrArg Prod.snd (hinj hu)).symm)
  classical
  let τ : ℂ → X := fun w =>
    if 1 ≤ ‖w‖ then D.slab i (unitPoint w, height b * (3 - ‖w‖)) else f w
  have hcollar : ∀ w : ℂ, 1 ≤ ‖w‖ → τ w = D.slab i (unitPoint w, height b * (3 - ‖w‖)) :=
    fun w h => if_pos h
  have hinner : EqOn τ f (closedBall 0 1) := fun w hw => by
    rw [mem_closedBall_zero_iff] at hw
    rcases hw.lt_or_eq with h | h
    · exact if_neg h.not_ge
    · rw [hcollar w h.ge, h]
      refine Eq.trans ?_ (hfb ⟨w, mem_sphere_zero_iff_norm.2 h⟩).symm
      congr 1
      refine Prod.ext (Subtype.ext ?_) (by norm_num)
      simp [unitPoint, h]
  have hunit : ∀ {w : ℂ}, 1 ≤ ‖w‖ → ‖(unitPoint w : ℂ)‖ = 1 := fun {w} h => by
    simp [unitPoint, show ‖w‖ ≠ 0 by linarith]
  have hτm : MapsTo τ (closedBall 0 2) (B ∩ T) := fun w hw => by
    rw [mem_closedBall_zero_iff] at hw
    by_cases h : 1 ≤ ‖w‖
    · rw [hcollar w h]
      exact hcol _ _ (hunit h) (by linarith)
    · rw [hinner (mem_closedBall_zero_iff.2 (not_le.1 h).le)]
      exact hfm (mem_closedBall_zero_iff.2 (not_le.1 h).le)
  have hτc : ContinuousOn τ (closedBall 0 2) := by
    have h1 : ContinuousOn τ ({w | 1 ≤ ‖w‖} ∩ closedBall 0 2) := by
      refine ContinuousOn.congr ?_ fun w hw => hcollar w hw.1
      refine (D.isOpenEmbedding_slab i).continuous.comp_continuousOn
        (ContinuousOn.prodMk (continuousOn_unitPoint.mono ?_) (by fun_prop))
      rintro w ⟨hw, -⟩ (rfl : w = 0)
      simp at hw
      linarith
    refine ((h1.union_of_isClosed (hfc.congr hinner) ((isClosed_le continuous_const
      continuous_norm).inter isClosed_closedBall) isClosed_closedBall)).mono fun w hw => ?_
    rcases le_total 1 ‖w‖ with h | h
    exacts [Or.inl ⟨h, hw⟩, Or.inr (mem_closedBall_zero_iff.2 h)]
  -- the collar of small height is off the cap
  have hmix : ∀ v w : ℂ, 1 ≤ ‖v‖ → ‖v‖ ≤ 2 → ‖w‖ < 1 → τ v ≠ τ w := by
    intro v w hv hv2 hw h
    rw [hinner (mem_closedBall_zero_iff.2 hw.le), hcollar v hv] at h
    rcases hv.lt_or_eq with hv1 | hv1
    · exact hfC₀ w (mem_closedBall_zero_iff.2 hw.le) (h ▸ Or.inr ⟨_, ⟨(unitPoint v, 3 - ‖v‖),
        ⟨hunit hv, by linarith, by linarith⟩, rfl⟩, rfl⟩)
    · rw [← hcollar v hv, hinner (mem_closedBall_zero_iff.2 hv1.ge)] at h
      have := hfi (mem_closedBall_zero_iff.2 hv1.ge) (mem_closedBall_zero_iff.2 hw.le) h
      rw [← this] at hw
      linarith
  have hτi : InjOn τ (closedBall 0 2) := by
    intro v hv w hw h
    rw [mem_closedBall_zero_iff] at hv hw
    by_cases hv1 : 1 ≤ ‖v‖ <;> by_cases hw1 : 1 ≤ ‖w‖
    · rw [hcollar v hv1, hcollar w hw1] at h
      have h' := hinj h
      have hn : ‖v‖ = ‖w‖ := by linarith [hheight (congrArg Prod.snd h')]
      have hu := congrArg (fun p => (p.1 : ℂ)) h'
      simp only [unitPoint, hn] at hu
      exact (div_left_inj' (Complex.ofReal_ne_zero.2 (by linarith))).1 hu
    · exact absurd h (hmix v w hv1 hv (not_le.1 hw1))
    · exact absurd h.symm (hmix w v hw1 hw (not_le.1 hv1))
    · rw [hinner (mem_closedBall_zero_iff.2 (not_le.1 hv1).le),
        hinner (mem_closedBall_zero_iff.2 (not_le.1 hw1).le)] at h
      exact hfi (mem_closedBall_zero_iff.2 (not_le.1 hv1).le)
        (mem_closedBall_zero_iff.2 (not_le.1 hw1).le) h
  have hrim : ∀ w ∈ closedBall (0 : ℂ) 2, τ w ∈ range (D.side i b) → ‖w‖ = 2 := by
    rintro w hw ⟨z, hz⟩
    rw [mem_closedBall_zero_iff] at hw
    by_cases h : 1 ≤ ‖w‖
    · rw [hcollar w h, side] at hz
      have := hheight ((mul_one (height b)).trans (congrArg Prod.snd (hinj hz)))
      linarith
    · refine absurd ?_ (hfC₀ w (mem_closedBall_zero_iff.2 (not_le.1 h).le))
      rw [← hinner (mem_closedBall_zero_iff.2 (not_le.1 h).le), ← hz]
      exact Or.inl ⟨z, rfl⟩
  refine ⟨τ, hτc, hτi, hτm, ?_, hrim, fun w hw _ => hcollar w hw⟩
  -- the side and the disc make the sphere
  let e : ℂ → X := fun z =>
    if h : z ∈ closedBall (0 : ℂ) 1 then D.side i b ⟨z, h⟩ else D.side i b 0
  have he : ∀ {z : ℂ} (h : z ∈ closedBall (0 : ℂ) 1), e z = D.side i b ⟨z, h⟩ := fun h => dif_pos h
  let g : ℂ × ℝ → X := fun p =>
    if p.2 ≤ -1 then e p.1 else τ ((3 / 2 - p.2 / 2 : ℝ) * p.1)
  have hscale : ∀ p : ℂ × ℝ, |p.2| ≤ 1 → ‖((3 / 2 - p.2 / 2 : ℝ) : ℂ) * p.1‖ =
      (3 / 2 - p.2 / 2) * ‖p.1‖ := fun p hp => by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by linarith [(abs_le.1 hp).2])]
  have hin : ∀ p ∈ sphere (0 : ℂ × ℝ) 1,
      ((3 / 2 - p.2 / 2 : ℝ) : ℂ) * p.1 ∈ closedBall (0 : ℂ) 2 := fun p hp => by
    obtain ⟨h1, h2, -⟩ := mem_sphere_cylinder.1 hp
    rw [mem_closedBall_zero_iff, hscale p h2]
    nlinarith [norm_nonneg p.1, (abs_le.1 h2).1, (abs_le.1 h2).2]
  have hgc : ContinuousOn g (sphere 0 1) := by
    set S₁ := sphere (0 : ℂ × ℝ) 1 ∩ {p | p.2 = -1}
    set S₂ := sphere (0 : ℂ × ℝ) 1 ∩ {p | ‖p.1‖ = 1 ∨ p.2 = 1}
    have hsplit : sphere (0 : ℂ × ℝ) 1 = S₁ ∪ S₂ := by
      refine Subset.antisymm (fun p hp => ?_) (union_subset inter_subset_left inter_subset_left)
      obtain ⟨-, -, h | h⟩ := mem_sphere_cylinder.1 hp
      · exact Or.inr ⟨hp, Or.inl h⟩
      · rcases eq_or_eq_neg_of_abs_eq h with h | h
        exacts [Or.inr ⟨hp, Or.inr h⟩, Or.inl ⟨hp, h⟩]
    have hball1 : ∀ p ∈ sphere (0 : ℂ × ℝ) 1, p.1 ∈ closedBall (0 : ℂ) 1 := fun p hp =>
      mem_closedBall_zero_iff.2 (mem_sphere_cylinder.1 hp).1
    rw [hsplit]
    refine ContinuousOn.union_of_isClosed ?_ ?_
      (isClosed_sphere.inter (isClosed_eq continuous_snd continuous_const))
      (isClosed_sphere.inter ((isClosed_eq (by fun_prop) continuous_const).union
        (isClosed_eq continuous_snd continuous_const)))
    · have hec : ContinuousOn e (closedBall 0 1) := by
        rw [continuousOn_iff_continuous_domRestrict]
        refine (continuous_side (D := D) i b).congr fun z => ?_
        simp only [Set.domRestrict_apply, he z.2]
      refine (hec.comp continuousOn_fst fun p hp => hball1 p hp.1).congr fun p hp => ?_
      simp [g, (mem_ofPred.1 hp.2).le]
    · refine (hτc.comp (by fun_prop) fun p hp => hin p hp.1).congr ?_
      rintro p ⟨hp, hp'⟩
      by_cases h : p.2 ≤ -1
      · have h2 : p.2 = -1 := le_antisymm h (abs_le.1 (mem_sphere_cylinder.1 hp).2.1).1
        have h1 : ‖p.1‖ = 1 := hp'.resolve_right (by linarith)
        simp only [g, if_pos h, h2, Function.comp_apply, he (hball1 p hp), side]
        norm_num
        rw [hcollar _ (by simp [h1])]
        refine congrArg _ (Prod.ext ?_ (by norm_num [h1]))
        have := unitPoint_ofReal_mul (z := ⟨p.1, hball1 p hp⟩) h1 (show (0 : ℝ) < 2 by norm_num)
        simpa using this.symm
      · simp only [g, if_neg h, Function.comp_apply]
  have hgm : MapsTo g (sphere 0 1) (B ∩ T) := fun p hp => by
    by_cases h : p.2 ≤ -1
    · simp only [g, if_pos h, he (mem_closedBall_zero_iff.2 (mem_sphere_cylinder.1 hp).1)]
      exact hside _
    · simp only [g, if_neg h]
      exact hτm (hin p hp)
  have hgi : InjOn g (sphere 0 1) := by
    intro p hp q hq h
    obtain ⟨hp1, hp3, hp4⟩ := mem_sphere_cylinder.1 hp
    obtain ⟨hq1, hq3, hq4⟩ := mem_sphere_cylinder.1 hq
    have hcross : ∀ (u : ℂ) (r : ℂ × ℝ), r ∈ sphere (0 : ℂ × ℝ) 1 → ¬r.2 ≤ -1 →
        τ ((3 / 2 - r.2 / 2 : ℝ) * r.1) ≠ e u ∨ u ∉ closedBall (0 : ℂ) 1 := by
      intro u r hr hr2
      by_cases hu : u ∈ closedBall (0 : ℂ) 1
      · refine Or.inl fun h => ?_
        have := hrim _ (hin r hr) (h ▸ he hu ▸ mem_range_self _)
        obtain ⟨h1, h2, -⟩ := mem_sphere_cylinder.1 hr
        rw [hscale r h2] at this
        nlinarith [lt_of_not_ge hr2, (abs_le.1 h2).2, norm_nonneg r.1]
      · exact Or.inr hu
    have hp5 := mem_closedBall_zero_iff.2 hp1
    have hq5 := mem_closedBall_zero_iff.2 hq1
    by_cases hp2 : p.2 ≤ -1 <;> by_cases hq2 : q.2 ≤ -1 <;>
      simp only [g, if_pos, if_neg, hp2, hq2, not_false_iff] at h
    · rw [he hp5, he hq5] at h
      exact Prod.ext (congrArg (fun r => (r.1 : ℂ)) (hinj h) :)
        (by linarith [(abs_le.1 hp3).1, (abs_le.1 hq3).1])
    · exact absurd h.symm ((hcross _ q hq hq2).resolve_right (not_not.2 hp5))
    · exact absurd h ((hcross _ p hp hp2).resolve_right (not_not.2 hq5))
    · have hm := hτi (hin p hp) (hin q hq) h
      have hn : (3 / 2 - p.2 / 2) * ‖p.1‖ = (3 / 2 - q.2 / 2) * ‖q.1‖ := by
        rw [← hscale p hp3, ← hscale q hq3, hm]
      have htop : ∀ r : ℂ × ℝ, ¬r.2 ≤ -1 → (‖r.1‖ = 1 ∨ |r.2| = 1) → ‖r.1‖ = 1 ∨ r.2 = 1 :=
        fun r hr hr' => hr'.imp_right fun h =>
          (eq_or_eq_neg_of_abs_eq h).resolve_right fun h => hr h.le
      have hpq : p.2 = q.2 := by
        rcases htop p hp2 hp4 with hp6 | hp6 <;> rcases htop q hq2 hq4 with hq6 | hq6
        · rw [hp6, hq6] at hn; linarith
        · rw [hp6, hq6] at hn; nlinarith [(abs_le.1 hp3).2]
        · rw [hp6, hq6] at hn; nlinarith [(abs_le.1 hq3).2]
        · rw [hp6, hq6]
      rw [hpq] at hm
      exact Prod.ext (mul_left_cancel₀
        (Complex.ofReal_ne_zero.2 (by linarith [(abs_le.1 hq3).2])) hm) hpq
  obtain ⟨c, hc, hcg⟩ := exists_ballChart hB hgc hgi hgm
  rintro x ⟨hxB, hxT⟩
  obtain ⟨p, hp⟩ := c.surjective ⟨x, hxB⟩
  have hn : ‖(p : ℂ × ℝ)‖ = 1 := (hc p).1 (by rw [hp]; exact hxT)
  have hx : g p = x := (hcg p hn).symm.trans (congrArg Subtype.val hp)
  rw [← hx]
  have hps := mem_sphere_zero_iff_norm.2 hn
  by_cases h : (p : ℂ × ℝ).2 ≤ -1
  · simp only [g, if_pos h, he (mem_closedBall_zero_iff.2 (mem_sphere_cylinder.1 hps).1)]
    exact Or.inl ⟨_, rfl⟩
  · simp only [g, if_neg h]
    exact Or.inr (mem_image_of_mem τ (hin p hps))

end SkeinStructure.Guts.DiscSystem

end
