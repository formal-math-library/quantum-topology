/-
The sphere of a ball straightened along a bigon.
-/
import Canon.Knot.StateSurfaceGuts.Proofs.Existence.Compression.BigonArc
import Canon.Lemmas.Jordan.ArcChain
import Canon.Lemmas.Jordan.Annulus
import Canon.Lemmas.Jordan.Ladder

/-!
# The straightened sphere of a bigon

When a face meets one side of a disc in two edges, the sphere of the ball beside that side, the
side left out, is the disc of radius `2` with the collar of the side as the annulus, the rim read
by `bigonRim`, and a strip about the real axis inside the face.

## Main definitions

* `SkeinStructure.Guts.DiscSystem.IsBigonDisc`: such a parametrisation.

## Main results

* `SkeinStructure.Guts.DiscSystem.exists_isBigonDisc`.
* `SkeinStructure.Guts.DiscSystem.IsBigonDisc.neg`: the two edges exchanged.
-/

open Set Metric Topology Filter TopManifold
open scoped Real

noncomputable section

namespace SkeinStructure.Guts.DiscSystem

variable {X : Type*} [TopologicalSpace X] {P : Set X} {m : ℕ} {D : DiscSystem P m}

/-- The map `τ` presents the sphere of the ball at the side `b` of the disc `i`, that side left
out, as the disc of radius `2`: beyond radius `1` the collar of the side in its slab, up to the
factor `c` of the height, and about the real axis a strip of width `ε` in the face of the edge
`j`. -/
structure IsBigonDisc (D : DiscSystem P m) (i : Fin m) (b : Bool) (j j' : Fin (D.sides i))
    (c ε : ℝ) (τ : ℂ → X) : Prop where
  pos_c : 0 < c
  pos : 0 < ε
  small : 2 * ε * D.sides i ≤ 1
  continuousOn : ContinuousOn τ (closedBall 0 2)
  injOn : InjOn τ (closedBall 0 2)
  mapsTo : MapsTo τ (closedBall 0 2) (connectedComponentIn D.cut (D.side i b 0) ∩
    (boundary 3 X ∪ ⋃ l, ⋃ c, range (D.side l c)))
  sphere_subset : connectedComponentIn D.cut (D.side i b 0) ∩
    (boundary 3 X ∪ ⋃ l, ⋃ c, range (D.side l c)) ⊆ range (D.side i b) ∪ τ '' closedBall 0 2
  norm_eq : ∀ w ∈ closedBall (0 : ℂ) 2, τ w ∈ range (D.side i b) → ‖w‖ = 2
  collar : ∀ w : ℂ, 1 ≤ ‖w‖ → ‖w‖ ≤ 2 →
    τ w = D.slab i (bigonRim D j j' w, height b * (1 + (2 - ‖w‖) * c))
  strip : ∀ w : ℂ, ‖w‖ ≤ 2 → |w.im| ≤ ε → τ w ∈ D.edgeFace i b j
  strip_notMem : ∀ w : ℂ, ‖w‖ < 2 → |w.im| ≤ ε → τ w ∉ ⋃ l, ⋃ c, range (D.side l c)

/-- The two edges can be exchanged by turning the plane by half a turn. -/
theorem IsBigonDisc.neg {i : Fin m} {b : Bool} {j j' : Fin (D.sides i)} {c ε : ℝ} {τ : ℂ → X}
    (h : IsBigonDisc D i b j j' c ε τ) (hne : j ≠ j')
    (hface : D.edgeFace i b j = D.edgeFace i b j') :
    IsBigonDisc D i b j' j c ε fun w => τ (-w) := by
  have hm : ∀ w : ℂ, w ∈ closedBall (0 : ℂ) 2 → -w ∈ closedBall (0 : ℂ) 2 := fun w hw => by
    simpa using hw
  refine ⟨h.pos_c, h.pos, h.small, h.continuousOn.comp continuousOn_neg hm,
    fun v hv w hw e => neg_injective (h.injOn (hm v hv) (hm w hw) e),
    fun w hw => h.mapsTo (hm w hw), fun x hx => ?_, fun w hw hs => ?_, fun w h1 h2 => ?_,
    fun w h1 h2 => ?_, fun w h1 h2 => h.strip_notMem (-w) (by simpa using h1) (by simpa using h2)⟩
  · exact (h.sphere_subset hx).imp id fun ⟨w, hw, e⟩ => ⟨-w, hm w hw, by simpa using e⟩
  · simpa using h.norm_eq (-w) (hm w hw) hs
  · rw [h.collar (-w) (by simpa using h1) (by simpa using h2), norm_neg,
      bigonRim_neg hne (norm_pos_iff.1 (by linarith))]
  · exact hface ▸ h.strip (-w) (by simpa using h1) (by simpa using h2)

/-- A point in a strip about the real axis and outside the unit disc is at a small angle from the
axis, so in the first or the last sector. -/
theorem cos_nonneg_of_abs_im_le {d : ℕ} {ε : ℝ} (hεd : 2 * ε * d ≤ 1) {w : ℂ} (h1 : 1 ≤ ‖w‖)
    (him : |w.im| ≤ ε) : 0 ≤ Real.cos (2 * d * w.arg) := by
  have hπ := Real.pi_pos
  set a := |w.arg| with ha
  have ha0 : 0 ≤ a := abs_nonneg _
  have haπ : a ≤ π := Complex.abs_arg_le_pi w
  have hsin : Real.sin a ≤ ε := by
    have h : |Real.sin w.arg| ≤ ε := by
      rw [Complex.sin_arg, abs_div, abs_norm]
      exact (div_le_self (abs_nonneg _) h1).trans him
    rwa [Real.abs_sin_eq_sin_abs_of_abs_le_pi haπ] at h
  have hcos : Real.cos (2 * d * w.arg) = Real.cos (2 * d * a) := by
    rw [ha, ← Real.cos_abs, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 2 * d)]
  rw [hcos]
  have key : ∀ t : ℝ, 0 ≤ t → t ≤ π / 2 → Real.sin t ≤ ε → 0 ≤ Real.cos (2 * d * t) := by
    intro t ht0 ht1 hts
    have h := (Real.mul_le_sin ht0 ht1).trans hts
    rw [div_mul_eq_mul_div, div_le_iff₀ hπ] at h
    refine Real.cos_nonneg_of_neg_pi_div_two_le_of_le ?_ ?_
    · nlinarith [mul_nonneg (mul_nonneg zero_le_two (Nat.cast_nonneg (α := ℝ) d)) ht0]
    · nlinarith [mul_le_mul_of_nonneg_left h (Nat.cast_nonneg (α := ℝ) d)]
  rcases le_total a (π / 2) with h | h
  · exact key a ha0 h hsin
  · have hk := key (π - a) (by linarith) (by linarith) (by rwa [Real.sin_pi_sub])
    rw [show 2 * (d : ℝ) * (π - a) = (d : ℕ) * (2 * π) - 2 * d * a by ring,
      Real.cos_nat_mul_two_pi_sub] at hk
    exact hk

variable [T2Space X]

/-- When a face meets one side of a disc in two edges, the sphere beside the side can be
straightened along the bigon. -/
theorem exists_isBigonDisc (hX : IsPared P) (i : Fin m) (b : Bool) {j j' : Fin (D.sides i)}
    (hne : j ≠ j') (hface : D.edgeFace i b j = D.edgeFace i b j') :
    ∃ c ε τ, IsBigonDisc D i b j j' c ε τ := by
  obtain ⟨τ₀, h₀c, h₀i, h₀m, h₀s, h₀n, h₀col⟩ := exists_collarDisc (D := D) hX.isManifold i b
  obtain ⟨W, r, L, hWo, hWb, hWP, ⟨hr1, hr2⟩, hL, hLr, hLW⟩ :=
    exists_bigonArc hX i b hne hface h₀c h₀i h₀m h₀s h₀col
  have hk : (0 : ℝ) < D.sides i := Nat.cast_pos.2 j.pos
  have hr0 : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (by linarith)
  have hrimn : ∀ w, ‖(bigonRim D j j' w : ℂ)‖ = 1 := fun w => norm_rimPoint _
  -- straighten the disc of radius `r`
  have hJ : Jordan.IsJordanCurve (sphere (0 : ℂ) 1) :=
    ⟨fun z : Circle => (z : ℂ), continuous_subtype_val, Circle.coe_injective,
      Subtype.range_coe⟩
  have hρc : ContinuousOn (fun w => (bigonRim D j j' w : ℂ)) (sphere 0 1) :=
    continuous_subtype_val.comp_continuousOn ((continuousOn_bigonRim hne).mono fun w hw h => by
      simp [mem_singleton_iff.1 h] at hw)
  have hρi : InjOn (fun w => (bigonRim D j j' w : ℂ)) (sphere 0 1) := fun v hv w hw h =>
    Complex.ext_norm_arg ((mem_sphere_zero_iff_norm.1 hv).trans (mem_sphere_zero_iff_norm.1 hw).symm)
      (eq_arg_of_bigonRim_eq hne (Subtype.ext h))
  have hρs : (fun w => (bigonRim D j j' w : ℂ)) '' sphere 0 1 = sphere 0 1 := by
    refine Subset.antisymm (image_subset_iff.2 fun w _ => mem_sphere_zero_iff_norm.2 (hrimn w)) ?_
    intro z hz
    obtain ⟨w, hw, hwz⟩ := exists_bigonRim_eq hne
      (z := ⟨z, sphere_subset_closedBall hz⟩) (mem_sphere_zero_iff_norm.1 hz)
    exact ⟨w, mem_sphere_zero_iff_norm.2 hw, congrArg Subtype.val hwz⟩
  set p : ℂ := (bigonRim D j j' (-1) : ℂ) with hp
  set q : ℂ := (bigonRim D j j' 1 : ℂ) with hq
  have hL' : Jordan.IsArc ((fun w => w / (r : ℂ)) '' L) p q := by
    obtain ⟨γ, hγc, hγi, hγim, hγ0, hγ1⟩ := hL
    refine ⟨fun t => γ t / r, hγc.div_const _, fun s hs t ht h => hγi hs ht ?_, ?_, ?_, ?_⟩
    · exact (div_left_inj' hr0).1 h
    · rw [← hγim, image_image]
    · show γ 0 / r = p
      rw [hγ0, hp, bigonRim_neg_one hne, mul_div_cancel_left₀ _ hr0]
    · show γ 1 / r = q
      rw [hγ1, hq, bigonRim_one, mul_div_cancel_left₀ _ hr0]
  obtain ⟨H, hHc, hHi, hHim, hHJ, hHL⟩ := Jordan.exists_homeomorph_cell_of_crosscuts
    ({()} : Finset Unit) hJ hJ hρc hρi hρs (fun _ => segment ℝ (-1 : ℂ) 1)
    (fun _ => (fun w => w / (r : ℂ)) '' L) (fun _ => -1) (fun _ => 1)
    (fun _ _ => Jordan.isArc_segment (by norm_num))
    (fun _ _ x hx => by
      rw [segment_eq_image] at hx
      obtain ⟨a, ⟨ha0, ha1⟩, rfl⟩ := hx
      have e : (1 - a) • (-1 : ℂ) + a • (1 : ℂ) = ((2 * a - 1 : ℝ) : ℂ) := by
        simp only [Complex.real_smul]
        push_cast
        ring
      dsimp only
      rw [e, Jordan.inside_sphere one_pos]
      rcases ha0.lt_or_eq with h0 | h0
      · rcases ha1.lt_or_eq with h1 | h1
        · refine Or.inl (mem_ball_zero_iff.2 ?_)
          rw [Complex.norm_real, Real.norm_eq_abs, abs_lt]
          constructor <;> linarith
        · exact Or.inr (Or.inr (by rw [h1]; norm_num))
      · exact Or.inr (Or.inl (by rw [← h0]; norm_num)))
    (fun _ _ => by simp) (fun _ _ => by simp) (fun a _ a' _ h => absurd (Subsingleton.elim a a') h)
    (fun _ _ => hL')
    (fun _ _ => by
      rintro _ ⟨x, hx, rfl⟩
      dsimp only
      rw [Jordan.inside_sphere one_pos]
      rcases hLr hx with h | h | h
      · refine Or.inl (mem_ball_zero_iff.2 ?_)
        rw [mem_ball_zero_iff] at h
        rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (by linarith),
          div_lt_one (by linarith)]
        exact h
      · exact Or.inr (Or.inl (by rw [h, bigonRim_neg_one hne, mul_div_cancel_left₀ _ hr0]))
      · exact Or.inr (Or.inr (mem_singleton_iff.2
          (by rw [h, bigonRim_one, mul_div_cancel_left₀ _ hr0]))))
    (fun a _ a' _ h => absurd (Subsingleton.elim a a') h)
  have hcell : Jordan.cell (sphere (0 : ℂ) 1) = closedBall 0 1 := by
    rw [Jordan.cell, Jordan.inside_sphere one_pos, ball_union_sphere]
  rw [hcell] at hHc hHi hHim
  have hHmem : ∀ {w : ℂ}, ‖w‖ ≤ 1 → ‖H w‖ ≤ 1 := fun {w} hw =>
    mem_closedBall_zero_iff.1 (hHim ▸ mem_image_of_mem H (mem_closedBall_zero_iff.2 hw))
  set c := 2 - r with hc
  classical
  let u : ℂ → ℂ := fun w =>
    if ‖w‖ ≤ 1 then r * H w else ((r + c * (‖w‖ - 1) : ℝ) : ℂ) * bigonRim D j j' w
  have hu1 : ∀ w : ℂ, 1 ≤ ‖w‖ → u w = ((r + c * (‖w‖ - 1) : ℝ) : ℂ) * bigonRim D j j' w := by
    intro w hw
    rcases hw.lt_or_eq with h | h
    · exact if_neg h.not_ge
    · simp only [u, if_pos h.ge]
      rw [hHJ (mem_sphere_zero_iff_norm.2 h.symm), ← h]
      simp
  have hu0 : ∀ w : ℂ, ‖w‖ ≤ 1 → u w = r * H w := fun w hw => if_pos hw
  have hun1 : ∀ w : ℂ, 1 ≤ ‖w‖ → ‖u w‖ = r + c * (‖w‖ - 1) := fun w hw => by
    rw [hu1 w hw, norm_mul, hrimn, mul_one, Complex.norm_real,
      Real.norm_of_nonneg (by nlinarith)]
  have hun0 : ∀ w : ℂ, ‖w‖ ≤ 1 → ‖u w‖ ≤ r := fun w hw => by
    rw [hu0 w hw, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by linarith)]
    exact mul_le_of_le_one_right (by linarith) (hHmem hw)
  have hum : MapsTo u (closedBall 0 2) (closedBall 0 2) := fun w hw => by
    rw [mem_closedBall_zero_iff] at hw ⊢
    rcases le_total ‖w‖ 1 with h | h
    · linarith [hun0 w h]
    · rw [hun1 w h]
      nlinarith
  have huc : ContinuousOn u (closedBall 0 2) := by
    have h1 : ContinuousOn u ({w | 1 ≤ ‖w‖} ∩ closedBall 0 2) := by
      refine ContinuousOn.congr ?_ fun w hw => hu1 w hw.1
      refine (Complex.continuous_ofReal.comp_continuousOn (by fun_prop)).mul
        (continuous_subtype_val.comp_continuousOn ((continuousOn_bigonRim hne).mono ?_))
      rintro w ⟨hw, -⟩ (rfl : w = 0)
      simp at hw
      linarith
    refine (h1.union_of_isClosed ((continuousOn_const.mul hHc).congr fun w hw =>
      hu0 w (mem_closedBall_zero_iff.1 hw)) ((isClosed_le continuous_const
      continuous_norm).inter isClosed_closedBall) isClosed_closedBall).mono fun w hw => ?_
    rcases le_total 1 ‖w‖ with h | h
    exacts [Or.inl ⟨h, hw⟩, Or.inr (mem_closedBall_zero_iff.2 h)]
  have hui : InjOn u (closedBall 0 2) := by
    intro v hv w hw h
    rw [mem_closedBall_zero_iff] at hv hw
    have hn := congrArg norm h
    have mixed : ∀ a a' : ℂ, 1 ≤ ‖a‖ → ‖a'‖ ≤ 1 → u a = u a' → ‖a‖ = 1 := fun a a' ha ha' e => by
      have := hun1 a ha
      have := hun0 a' ha'
      rw [e] at *
      nlinarith
    have inner : ‖v‖ ≤ 1 → ‖w‖ ≤ 1 → v = w := fun h1 h2 => by
      rw [hu0 v h1, hu0 w h2] at h
      exact hHi (mem_closedBall_zero_iff.2 h1) (mem_closedBall_zero_iff.2 h2)
        (mul_left_cancel₀ hr0 h)
    rcases le_total ‖v‖ 1 with hv1 | hv1 <;> rcases le_total ‖w‖ 1 with hw1 | hw1
    · exact inner hv1 hw1
    · exact inner hv1 (mixed w v hw1 hv1 h.symm).le
    · exact inner (mixed v w hv1 hw1 h).le hw1
    · have hnorm : ‖v‖ = ‖w‖ := by
        rw [hun1 v hv1, hun1 w hw1] at hn
        nlinarith
      rw [hu1 v hv1, hu1 w hw1, hnorm] at h
      exact Complex.ext_norm_arg hnorm (eq_arg_of_bigonRim_eq hne (Subtype.ext
        (mul_left_cancel₀ (Complex.ofReal_ne_zero.2 (by nlinarith)) h)))
  have hus : SurjOn u (closedBall 0 2) (closedBall 0 2) := by
    intro z hz
    rw [mem_closedBall_zero_iff] at hz
    rcases le_or_gt ‖z‖ r with h | h
    · obtain ⟨w, hw, hwz⟩ : z / r ∈ H '' closedBall 0 1 := by
        rw [hHim, mem_closedBall_zero_iff, norm_div, Complex.norm_real,
          Real.norm_of_nonneg (by linarith), div_le_one (by linarith)]
        exact h
      refine ⟨w, closedBall_subset_closedBall one_le_two hw, ?_⟩
      rw [hu0 w (mem_closedBall_zero_iff.1 hw), hwz, mul_div_cancel₀ _ hr0]
    · have hz0 : ‖z‖ ≠ 0 := by linarith
      obtain ⟨v, hv, hvz⟩ := exists_bigonRim_eq (j := j) (j' := j') hne (z := unitPoint z)
        (by simp [unitPoint, hz0])
      set a := 1 + (‖z‖ - r) / c with ha
      have ha1 : 1 < a := by
        have : 0 < (‖z‖ - r) / c := div_pos (by linarith) (by linarith)
        linarith
      have ha2 : a ≤ 2 := by
        have : (‖z‖ - r) / c ≤ 1 := by rw [div_le_one (by linarith)]; linarith
        linarith
      have hn : ‖(a : ℂ) * v‖ = a := by
        rw [norm_mul, hv, Complex.norm_real, Real.norm_of_nonneg (by linarith), mul_one]
      refine ⟨(a : ℂ) * v, mem_closedBall_zero_iff.2 (by rw [hn]; exact ha2), ?_⟩
      rw [hu1 _ (by rw [hn]; linarith), hn, bigonRim_ofReal_mul (by linarith), hvz]
      have e : r + c * (a - 1) = ‖z‖ := by
        have hc0 : c ≠ 0 := by linarith
        rw [ha]
        field_simp
        ring
      rw [e]
      simp only [unitPoint]
      rw [mul_div_cancel₀ _ (Complex.ofReal_ne_zero.2 hz0)]
  -- the width of the strip
  have hhor : ∀ w : ℂ, ‖w‖ ≤ 1 → w.im = 0 → u w ∈ W := by
    intro w hw him
    rw [hu0 w hw]
    have hseg : w ∈ segment ℝ (-1 : ℂ) 1 := by
      have h := abs_le.1 ((Complex.abs_re_le_norm w).trans hw)
      refine ⟨(1 - w.re) / 2, (1 + w.re) / 2, by linarith [h.2], by linarith [h.1], by ring, ?_⟩
      apply Complex.ext <;> simp [him]
      ring
    have := hHL () (Finset.mem_singleton_self ())
    obtain ⟨x, hx, hxw⟩ : H w ∈ (fun w => w / (r : ℂ)) '' L := this ▸ mem_image_of_mem H hseg
    rw [← hxw, mul_div_cancel₀ _ hr0]
    exact hLW hx
  have hK : IsCompact (closedBall (0 : ℂ) 1 ∩ u ⁻¹' Wᶜ) :=
    (isCompact_closedBall (0 : ℂ) 1).of_isClosed_subset
      ((huc.mono (closedBall_subset_closedBall one_le_two)).preimage_isClosed_of_isClosed
        isClosed_closedBall hWo.isClosed_compl) inter_subset_left
  obtain ⟨δ, hδ, hδK⟩ : ∃ δ > 0, ∀ w ∈ closedBall (0 : ℂ) 1 ∩ u ⁻¹' Wᶜ, δ ≤ |w.im| :=
    hK.exists_forall_le' Complex.continuous_im.abs.continuousOn fun w hw =>
      abs_pos.2 fun him => hw.2 (hhor w (mem_closedBall_zero_iff.1 hw.1) him)
  set ε := min (δ / 2) (1 / (2 * D.sides i)) with hε
  have hε0 : 0 < ε := lt_min (by linarith) (by positivity)
  have hεk : 2 * ε * D.sides i ≤ 1 := by
    have := min_le_right (δ / 2) (1 / (2 * (D.sides i : ℝ)))
    rw [← hε, le_div_iff₀ (by positivity)] at this
    linarith
  have hcol : ∀ w : ℂ, 1 ≤ ‖w‖ → ‖w‖ ≤ 2 →
      τ₀ (u w) = D.slab i (bigonRim D j j' w, height b * (1 + (2 - ‖w‖) * c)) := by
    intro w h1 h2
    rw [h₀col _ (by rw [hun1 w h1]; nlinarith) (by rw [hun1 w h1]; nlinarith), hun1 w h1, hu1 w h1,
      unitPoint_ofReal_mul (hrimn w) (by nlinarith)]
    congr 2
    rw [hc]
    ring
  have hstrip : ∀ w : ℂ, ‖w‖ ≤ 2 → |w.im| ≤ ε →
      τ₀ (u w) ∈ P ∧ (‖w‖ < 2 → τ₀ (u w) ∉ ⋃ l, ⋃ c, range (D.side l c)) := by
    intro w h2 him
    rcases le_or_gt ‖w‖ 1 with h1 | h1
    · have hW' : u w ∈ W := by_contra fun h => by
        have := hδK w ⟨mem_closedBall_zero_iff.2 h1, h⟩
        have := min_le_left (δ / 2) (1 / (2 * (D.sides i : ℝ)))
        linarith
      refine ⟨(hWP _ hW').1, fun _ hs => ?_⟩
      obtain ⟨l, c', z, hz⟩ := mem_iUnion₂.1 hs
      exact (hWP _ hW').2 l ⟨(z, height c'), ⟨mem_univ _, by cases c' <;> simp [height]⟩, hz⟩
    · rw [hcol w h1.le h2]
      refine ⟨(D.slab_mem_iff i _).2 ⟨hrimn w, ?_⟩, fun hlt hs => ?_⟩
      · simp only
        rw [im_bigonRim_pow]
        obtain ⟨hsum, -, -⟩ := edgeSteps_add hne
        have hs : (edgeSteps j j' : ℝ) + edgeSteps j' j = D.sides i := by exact_mod_cast hsum
        split_ifs
        · exact cos_nonneg_of_abs_im_le (by nlinarith [(edgeSteps j' j).cast_nonneg (α := ℝ)])
            h1.le him
        · exact cos_nonneg_of_abs_im_le (by nlinarith [(edgeSteps j j').cast_nonneg (α := ℝ)])
            h1.le him
      · obtain ⟨l, c', z, hz⟩ := mem_iUnion₂.1 hs
        obtain rfl : l = i := by
          by_contra hne'
          exact disjoint_left.1 (D.disjoint_range hne') ⟨_, hz⟩ ⟨_, rfl⟩
        have h := congrArg Prod.snd ((D.isOpenEmbedding_slab l).injective hz)
        have : 0 < (2 - ‖w‖) * c := mul_pos (by linarith) (by linarith)
        cases b <;> cases c' <;> simp only [height, ↓reduceIte, Bool.false_eq_true] at h <;>
          linarith
  refine ⟨c, ε, τ₀ ∘ u, ⟨by linarith, hε0, hεk, h₀c.comp huc hum, h₀i.comp hui hum,
    h₀m.comp hum, fun x hx => ?_, fun w hw hs => ?_, hcol, fun w h2 him => ?_,
    fun w h2 him => (hstrip w h2.le him).2 h2⟩⟩
  · refine (h₀s hx).imp id ?_
    rintro ⟨z, hz, rfl⟩
    obtain ⟨w, hw, rfl⟩ := hus hz
    exact ⟨w, hw, rfl⟩
  · have h := h₀n _ (hum hw) hs
    rcases le_total ‖w‖ 1 with h1 | h1
    · linarith [hun0 w h1]
    · rw [hun1 w h1] at h
      rw [hc] at h
      nlinarith
  · -- the strip is connected and meets the side at the middle of the edge
    set K : Set ℂ := {w : ℂ | ‖w‖ ≤ 2 ∧ |w.im| ≤ ε}
    have hKc : IsPreconnected ((τ₀ ∘ u) '' K) := by
      refine IsPreconnected.image ?_ _ ((h₀c.comp huc hum).mono fun v hv =>
        mem_closedBall_zero_iff.2 hv.1)
      have : K = closedBall 0 2 ∩ ({v | v.im ≤ ε} ∩ {v | -ε ≤ v.im}) := by
        ext v
        simp [K, abs_le, and_comm]
      rw [this]
      exact ((convex_closedBall 0 2).inter ((convex_halfSpace_le Complex.imLm.isLinear _).inter
        (convex_halfSpace_ge Complex.imLm.isLinear _))).isPreconnected
    have hKs : (τ₀ ∘ u) '' K ⊆ P ∩ D.cut := image_subset_iff.2 fun v hv =>
      ⟨(hstrip v hv.1 hv.2).1, connectedComponentIn_subset _ _
        (h₀m (hum (mem_closedBall_zero_iff.2 hv.1))).1⟩
    have h2K : (2 : ℂ) ∈ K := ⟨by simp, by simp [hε0.le]⟩
    have e2 : (τ₀ ∘ u) 2 = D.side i b (D.edgePoint i j) := by
      show τ₀ (u 2) = _
      rw [hcol 2 (by simp) (by simp), side]
      have : bigonRim D j j' 2 = D.edgePoint i j := by
        rw [show (2 : ℂ) = ((2 : ℝ) : ℂ) * 1 by simp, bigonRim_ofReal_mul two_pos, bigonRim_one]
      rw [this]
      simp
    exact (hKc.subset_connectedComponentIn (e2 ▸ mem_image_of_mem _ h2K) hKs)
      (mem_image_of_mem (τ₀ ∘ u) (show w ∈ K from ⟨h2, him⟩))

end SkeinStructure.Guts.DiscSystem

end
