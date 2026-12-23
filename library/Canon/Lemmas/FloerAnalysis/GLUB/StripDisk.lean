/-
Whitney disks read on the strip, built from maps of the strip, and their homotopies.
-/
import Canon.Lemmas.FloerAnalysis.REG.StripDisc
import Canon.Lemmas.FloerAnalysis.GLUB.StripSquare

/-!
# Whitney disks and maps of the strip

A continuous map of the strip `[0, 1] × ℝ` that sends the two edges into `Tβ`, `Tα` and tends to
`x` and `y` at the two ends, uniformly in `s`, is the strip form of one Whitney disk, and a
continuous family of such maps with locally uniform limits gives homotopic disks.  In a chart
along the strip the segments between two sections give such a family, so two nearby disks have
one class.

## Main results

* `FloerAnalysis.GLUB.exists_whitneyDisk_of_strip`, `FloerAnalysis.GLUB.eq_of_stripForm_eq`.
* `FloerAnalysis.GLUB.tendsto_stripForm_atBot`, `FloerAnalysis.GLUB.tendsto_stripForm_atTop`.
* `FloerAnalysis.GLUB.mk_eq_mk_of_strip_homotopy`, `FloerAnalysis.GLUB.mk_eq_mk_of_chart`.
* `FloerAnalysis.GLUB.classEquiv_mk`: the class as a path of arcs read in strip coordinates.
-/

noncomputable section

open Complex Metric Set Filter Topology
open scoped Real unitInterval

namespace FloerAnalysis.GLUB

open HeegaardFloer

/-- The strip `[0, 1] × ℝ` near the end `t → -∞`. -/
def stripBot : Filter (ℝ × ℝ) :=
  comap Prod.snd atBot ⊓ 𝓟 (Icc (0 : ℝ) 1 ×ˢ univ)

/-- The strip `[0, 1] × ℝ` near the end `t → +∞`. -/
def stripTop : Filter (ℝ × ℝ) :=
  comap Prod.snd atTop ⊓ 𝓟 (Icc (0 : ℝ) 1 ×ˢ univ)

/-- The times `stripTime τ` tend to `-∞` as `τ → 0` from the right. -/
theorem tendsto_stripTime_zero : Tendsto stripTime (𝓝[Ioo 0 1] 0) atBot := by
  have h : Tendsto (fun τ : ℝ => τ / (1 - τ)) (𝓝[Ioo 0 1] 0) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, eventually_nhdsWithin_of_forall fun τ hτ => ?_⟩
    · have hc : ContinuousAt (fun τ : ℝ => τ / (1 - τ)) 0 :=
        continuousAt_id.div (continuousAt_const.sub continuousAt_id) (by simp)
      simpa using hc.tendsto.mono_left nhdsWithin_le_nhds
    · exact div_pos hτ.1 (sub_pos.2 hτ.2)
  exact (Real.tendsto_log_nhdsGT_zero.comp h).atBot_div_const Real.pi_pos

/-- The times `stripTime τ` tend to `+∞` as `τ → 1` from the left. -/
theorem tendsto_stripTime_one : Tendsto stripTime (𝓝[Ioo 0 1] 1) atTop := by
  have h : Tendsto (fun τ : ℝ => 1 - τ) (𝓝[Ioo 0 1] 1) (𝓝[Ioo 0 1] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, eventually_nhdsWithin_of_forall fun τ hτ =>
      ⟨sub_pos.2 hτ.2, by linarith [hτ.1]⟩⟩
    have hc : ContinuousAt (fun τ : ℝ => 1 - τ) 1 := continuousAt_const.sub continuousAt_id
    simpa using hc.tendsto.mono_left nhdsWithin_le_nhds
  refine (tendsto_neg_atBot_atTop.comp (tendsto_stripTime_zero.comp h)).congr' ?_
  refine eventually_nhdsWithin_of_forall fun τ hτ => ?_
  simp only [Function.comp_apply, stripTime, sub_sub_cancel]
  rw [show τ / (1 - τ) = ((1 - τ) / τ)⁻¹ from (inv_div _ _).symm, Real.log_inv]
  ring

/-- The times are continuous on the open interval. -/
theorem continuousAt_stripTime {τ : ℝ} (h0 : 0 < τ) (h1 : τ < 1) : ContinuousAt stripTime τ :=
  ((continuousAt_id.div (continuousAt_const.sub continuousAt_id) (sub_pos.2 h1).ne').log
    (div_pos h0 (sub_pos.2 h1)).ne').div_const π

variable {X : Type*} [TopologicalSpace X]

/-- A map of the strip read on the square, with the values `x` and `y` on the collapsed edges. -/
def squareExtend (f : ℝ × ℝ → X) (x y : X) (p : I × I) : X :=
  if (p.1 : ℝ) = 0 then x else if (p.1 : ℝ) = 1 then y else f ((p.2 : ℝ), stripTime p.1)

/-- A family of maps of the strip with locally uniform limits is continuous on the square. -/
theorem continuous_squareExtend {A : Type*} [TopologicalSpace A] {F : A → ℝ × ℝ → X} {x y : X}
    (hF : ContinuousOn (fun q : A × (ℝ × ℝ) => F q.1 q.2) (univ ×ˢ (Icc (0 : ℝ) 1 ×ˢ univ)))
    (hbot : ∀ a, Tendsto (fun q : A × (ℝ × ℝ) => F q.1 q.2) (𝓝 a ×ˢ stripBot) (𝓝 x))
    (htop : ∀ a, Tendsto (fun q : A × (ℝ × ℝ) => F q.1 q.2) (𝓝 a ×ˢ stripTop) (𝓝 y)) :
    Continuous fun q : A × (I × I) => squareExtend (F q.1) x y q.2 := by
  refine continuous_iff_continuousAt.2 fun ⟨a, τ, s⟩ => ?_
  have hτc : Continuous fun q : A × (I × I) => ((q.2.1 : I) : ℝ) := by fun_prop
  have hsc : Continuous fun q : A × (I × I) => ((q.2.2 : I) : ℝ) := by fun_prop
  set g : A × (I × I) → A × (ℝ × ℝ) :=
    fun q => (q.1, ((q.2.2 : ℝ), stripTime q.2.1)) with hg
  set M : Set (A × (I × I)) := {q | ((q.2.1 : I) : ℝ) ∈ Ioo (0 : ℝ) 1} with hM
  have hmid : ∀ q ∈ M, squareExtend (F q.1) x y q.2 = F (g q).1 (g q).2 := fun q hq => by
    rw [squareExtend, if_neg hq.1.ne', if_neg hq.2.ne]
  rcases τ.2.1.eq_or_lt with h0 | h0
  · rw [ContinuousAt, show squareExtend (F (a, τ, s).1) x y (a, τ, s).2 = x from if_pos h0.symm]
    have hlt : ∀ᶠ q : A × (I × I) in 𝓝 (a, τ, s), ((q.2.1 : I) : ℝ) < 1 :=
      hτc.continuousAt.eventually (gt_mem_nhds (show (τ : ℝ) < 1 by linarith))
    have hg0 : Tendsto g (𝓝[M] (a, τ, s)) (𝓝 a ×ˢ stripBot) := by
      refine (continuous_fst.continuousWithinAt).tendsto.prodMk ?_
      rw [stripBot, tendsto_inf, tendsto_comap_iff, tendsto_principal]
      refine ⟨?_, Eventually.of_forall fun q => ⟨q.2.2.2, mem_univ _⟩⟩
      refine tendsto_stripTime_zero.comp (tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩)
      · simpa [← h0] using (hτc.continuousWithinAt (s := M) (x := (a, τ, s))).tendsto
      · exact eventually_nhdsWithin_of_forall fun q hq => hq
    intro U hU
    have h1 : ∀ᶠ q in 𝓝[M] (a, τ, s), F (g q).1 (g q).2 ∈ U := ((hbot a).comp hg0) hU
    rw [eventually_nhdsWithin_iff] at h1
    rw [Filter.mem_map]
    filter_upwards [h1, hlt] with q hq hq1
    rcases q.2.1.2.1.eq_or_lt with e | e
    · show squareExtend (F q.1) x y q.2 ∈ U
      rw [squareExtend, if_pos e.symm]
      exact mem_of_mem_nhds hU
    · show squareExtend (F q.1) x y q.2 ∈ U
      rw [hmid q ⟨e, hq1⟩]
      exact hq ⟨e, hq1⟩
  rcases τ.2.2.eq_or_lt with h1 | h1
  · rw [ContinuousAt, show squareExtend (F (a, τ, s).1) x y (a, τ, s).2 = y by
      rw [squareExtend, if_neg h0.ne', if_pos h1]]
    have hlt : ∀ᶠ q : A × (I × I) in 𝓝 (a, τ, s), 0 < ((q.2.1 : I) : ℝ) :=
      hτc.continuousAt.eventually (lt_mem_nhds (show 0 < (τ : ℝ) by linarith))
    have hg0 : Tendsto g (𝓝[M] (a, τ, s)) (𝓝 a ×ˢ stripTop) := by
      refine (continuous_fst.continuousWithinAt).tendsto.prodMk ?_
      rw [stripTop, tendsto_inf, tendsto_comap_iff, tendsto_principal]
      refine ⟨?_, Eventually.of_forall fun q => ⟨q.2.2.2, mem_univ _⟩⟩
      refine tendsto_stripTime_one.comp (tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩)
      · simpa [h1] using (hτc.continuousWithinAt (s := M) (x := (a, τ, s))).tendsto
      · exact eventually_nhdsWithin_of_forall fun q hq => hq
    intro U hU
    have h1 : ∀ᶠ q in 𝓝[M] (a, τ, s), F (g q).1 (g q).2 ∈ U := ((htop a).comp hg0) hU
    rw [eventually_nhdsWithin_iff] at h1
    rw [Filter.mem_map]
    filter_upwards [h1, hlt] with q hq hq1
    rcases q.2.1.2.2.eq_or_lt with e | e
    · show squareExtend (F q.1) x y q.2 ∈ U
      rw [squareExtend, if_neg hq1.ne', if_pos e]
      exact mem_of_mem_nhds hU
    · show squareExtend (F q.1) x y q.2 ∈ U
      rw [hmid q ⟨hq1, e⟩]
      exact hq ⟨hq1, e⟩
  · have hMn : M ∈ 𝓝 (a, τ, s) := hτc.continuousAt.preimage_mem_nhds (Ioo_mem_nhds h0 h1)
    have hgc : ContinuousAt g (a, τ, s) :=
      continuousAt_fst.prodMk (hsc.continuousAt.prodMk
        (ContinuousAt.comp (g := stripTime) (x := ((a, τ, s) : A × (I × I))) (continuousAt_stripTime h0 h1) hτc.continuousAt))
    have hgm : ∀ q, g q ∈ univ ×ˢ (Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ)) :=
      fun q => ⟨mem_univ _, q.2.2.2, mem_univ _⟩
    have hcomp : Tendsto (fun q => F (g q).1 (g q).2) (𝓝 (a, τ, s))
        (𝓝 (F (g (a, τ, s)).1 (g (a, τ, s)).2)) :=
      (hF _ (hgm _)).tendsto.comp (tendsto_nhdsWithin_iff.2 ⟨hgc, Eventually.of_forall hgm⟩)
    refine ContinuousAt.congr ?_ (mem_of_superset hMn fun q hq => (hmid q hq).symm)
    exact hcomp

variable {Tα Tβ : Set X} {x y : X}

/-- The disk of a map of the strip. -/
def diskOfStrip (f : ℝ × ℝ → X) (x y : X) (w : closedBall (0 : ℂ) 1) : X :=
  squareExtend f x y (Function.surjInv surjective_squarePoint w)

omit [TopologicalSpace X] in
/-- The disk of a map of the strip takes the values of its square. -/
theorem diskOfStrip_squarePoint (f : ℝ × ℝ → X) (p : I × I) :
    diskOfStrip f x y (squarePoint p) = squareExtend f x y p := by
  have h := Function.surjInv_eq surjective_squarePoint (squarePoint p)
  rcases eq_of_squarePoint_eq h with e | ⟨e₁, e₂⟩ | ⟨e₁, e₂⟩
  · rw [diskOfStrip, e]
  · simp [diskOfStrip, squareExtend, e₁, e₂]
  · simp [diskOfStrip, squareExtend, e₁, e₂]

/-- The strip form of a map of the disk, through the square. -/
theorem stripForm_eq (u : C(closedBall (0 : ℂ) 1, X)) (s τ : I) (t : ℝ)
    (hτ : (τ : ℝ) = squareTime t) : stripForm u ((s : ℝ), t) = u (squarePoint (τ, s)) := by
  have h := coe_squarePoint_squareTime s t τ hτ
  rw [stripForm, diskExtension, dif_pos (h ▸ (squarePoint (τ, s)).2)]
  exact congrArg u (Subtype.ext h.symm)

/-- The disk of a continuous map of the square that is constant on the two collapsed edges and
keeps the other edges in the two subsets is a Whitney disk. -/
theorem isWhitneyDisk_of_square {u : C(closedBall (0 : ℂ) 1, X)} {g : I × I → X}
    (hu : ∀ p, u (squarePoint p) = g p) (h0 : ∀ s, g (0, s) = x) (h1 : ∀ s, g (1, s) = y)
    (hβ : ∀ τ, g (τ, 0) ∈ Tβ) (hα : ∀ τ, g (τ, 1) ∈ Tα) (hx : x ∈ Tα ∩ Tβ) (hy : y ∈ Tα ∩ Tβ) :
    IsWhitneyDisk Tα Tβ x y u := by
  refine ⟨fun w hw => ?_, fun w hw => ?_, fun w hn hr => ?_, fun w hn hr => ?_⟩
  · rw [show w = squarePoint (0, 0) from Subtype.ext (hw.trans (coe_squarePoint_zero 0).symm),
      hu, h0]
  · rw [show w = squarePoint (1, 0) from Subtype.ext (hw.trans (coe_squarePoint_one 0).symm),
      hu, h1]
  all_goals
    obtain ⟨⟨τ, s⟩, rfl⟩ := surjective_squarePoint w
    rw [hu]
    rcases τ.2.1.eq_or_lt with a | a
    · rw [show τ = 0 from Subtype.ext a.symm, h0]
      first | exact hx.1 | exact hx.2
    rcases τ.2.2.eq_or_lt with b | b
    · rw [show τ = 1 from Subtype.ext b, h1]
      first | exact hy.1 | exact hy.2
    rw [coe_squarePoint, squarePointFun_eq_stripMap _ a b] at hn hr
    rcases s.2.1.eq_or_lt with c | c
    · obtain rfl : s = 0 := Subtype.ext c.symm
      first
        | exact hβ τ
        | exact absurd hr (not_le.2 (re_stripMap_neg_of_re_eq_zero (by simp)))
    rcases s.2.2.eq_or_lt with e | e
    · obtain rfl : s = 1 := Subtype.ext e
      first
        | exact hα τ
        | exact absurd hr (not_le.2 (re_stripMap_pos_of_re_eq_one (by simp)))
    exact absurd hn (norm_stripMap_lt (by simpa using c) (by simpa using e)).ne

/-- A continuous map of the strip with edges in the two subsets and limits `x`, `y` at the two
ends, uniform in `s`, is the strip form of a Whitney disk from `x` to `y`. -/
theorem exists_whitneyDisk_of_strip {f : ℝ × ℝ → X}
    (hf : ContinuousOn f (Icc (0 : ℝ) 1 ×ˢ univ)) (hbot : Tendsto f stripBot (𝓝 x))
    (htop : Tendsto f stripTop (𝓝 y)) (hβ : ∀ t : ℝ, f (0, t) ∈ Tβ)
    (hα : ∀ t : ℝ, f (1, t) ∈ Tα) (hx : x ∈ Tα ∩ Tβ) (hy : y ∈ Tα ∩ Tβ) :
    ∃ u : C(closedBall (0 : ℂ) 1, X), IsWhitneyDisk Tα Tβ x y u ∧
      ∀ p ∈ Icc (0 : ℝ) 1 ×ˢ univ, stripForm u p = f p := by
  have hc : Continuous fun p : I × I => squareExtend f x y p :=
    (continuous_squareExtend (A := Unit) (F := fun _ => f)
      (hf.comp continuous_snd.continuousOn fun q hq => hq.2)
      (fun _ => hbot.comp tendsto_snd) (fun _ => htop.comp tendsto_snd)).comp
      (continuous_const.prodMk continuous_id : Continuous fun p : I × I => ((), p))
  refine ⟨⟨diskOfStrip f x y, isQuotientMap_squarePoint.continuous_iff.2
    (hc.congr fun p => (diskOfStrip_squarePoint f p).symm)⟩, ?_, ?_⟩
  · refine isWhitneyDisk_of_square (g := squareExtend f x y) (diskOfStrip_squarePoint f)
      (fun s => by simp [squareExtend]) (fun s => by simp [squareExtend])
      (fun τ => ?_) (fun τ => ?_) hx hy
    · simp only [squareExtend]
      split_ifs
      · exact hx.2
      · exact hy.2
      · simpa using hβ _
    · simp only [squareExtend]
      split_ifs
      · exact hx.1
      · exact hy.1
      · simpa using hα _
  · rintro ⟨s, t⟩ ⟨hs, -⟩
    have hm := squareTime_mem t
    rw [stripForm_eq _ ⟨s, hs⟩ ⟨squareTime t, Ioo_subset_Icc_self hm⟩ t rfl, ContinuousMap.coe_mk,
      diskOfStrip_squarePoint, squareExtend, if_neg hm.1.ne', if_neg hm.2.ne]
    simp only [stripTime_squareTime]

/-- A Whitney disk on the square is the extension of its strip form. -/
theorem apply_squarePoint {u : C(closedBall (0 : ℂ) 1, X)} (hu : IsWhitneyDisk Tα Tβ x y u)
    (p : I × I) : u (squarePoint p) = squareExtend (stripForm u) x y p := by
  obtain ⟨τ, s⟩ := p
  rw [squareExtend]
  split_ifs with h0 h1
  · exact hu.1 _ (by rw [show τ = 0 from Subtype.ext h0, coe_squarePoint_zero])
  · exact hu.2.1 _ (by rw [show τ = 1 from Subtype.ext h1, coe_squarePoint_one])
  · exact (stripForm_eq u s τ _ (squareTime_stripTime (lt_of_le_of_ne τ.2.1 (Ne.symm h0))
      (lt_of_le_of_ne τ.2.2 h1)).symm).symm

/-- Whitney disks from `x` to `y` with the same strip form are equal. -/
theorem eq_of_stripForm_eq {u v : C(closedBall (0 : ℂ) 1, X)}
    (hu : IsWhitneyDisk Tα Tβ x y u) (hv : IsWhitneyDisk Tα Tβ x y v)
    (h : ∀ p ∈ Icc (0 : ℝ) 1 ×ˢ univ, stripForm u p = stripForm v p) : u = v := by
  ext w
  obtain ⟨⟨τ, s⟩, rfl⟩ := surjective_squarePoint w
  rw [apply_squarePoint hu, apply_squarePoint hv]
  simp only [squareExtend]
  rw [h _ ⟨s.2, mem_univ _⟩]

/-- The strip form of a Whitney disk tends to `x` at `t → -∞`, uniformly in `s`. -/
theorem tendsto_stripForm_atBot {u : C(closedBall (0 : ℂ) 1, X)}
    (hu : IsWhitneyDisk Tα Tβ x y u) : Tendsto (stripForm u) stripBot (𝓝 x) := by
  intro W hW
  obtain ⟨R, hR⟩ := StripDisc.exists_mapsTo_halfStrip_bot hu hW
  refine mem_inf_of_inter (preimage_mem_comap (Iic_mem_atBot (-R))) (mem_principal_self _)
    fun p hp => ?_
  have h := hR (x := (p.1, -p.2)) ⟨hp.2.1, by simpa [mem_Ici, le_neg] using hp.1⟩
  simpa using h

/-- The strip form of a Whitney disk tends to `y` at `t → +∞`, uniformly in `s`. -/
theorem tendsto_stripForm_atTop {u : C(closedBall (0 : ℂ) 1, X)}
    (hu : IsWhitneyDisk Tα Tβ x y u) : Tendsto (stripForm u) stripTop (𝓝 y) := by
  intro W hW
  obtain ⟨R, hR⟩ := StripDisc.exists_mapsTo_halfStrip_top hu hW
  exact mem_inf_of_inter (preimage_mem_comap (Ici_mem_atTop R)) (mem_principal_self _)
    fun p hp => hR ⟨hp.2.1, hp.1⟩

/-- Two Whitney disks whose strip forms are joined by a family of maps of the strip with edges in
the two subsets and locally uniform limits `x`, `y` have the same class. -/
theorem mk_eq_mk_of_strip_homotopy
    {u v : {u : C(closedBall (0 : ℂ) 1, X) // IsWhitneyDisk Tα Tβ x y u}}
    {F : I → ℝ × ℝ → X}
    (hF : ContinuousOn (fun q : I × (ℝ × ℝ) => F q.1 q.2) (univ ×ˢ (Icc (0 : ℝ) 1 ×ˢ univ)))
    (hbot : ∀ r, Tendsto (fun q : I × (ℝ × ℝ) => F q.1 q.2) (𝓝 r ×ˢ stripBot) (𝓝 x))
    (htop : ∀ r, Tendsto (fun q : I × (ℝ × ℝ) => F q.1 q.2) (𝓝 r ×ˢ stripTop) (𝓝 y))
    (hβ : ∀ r (t : ℝ), F r (0, t) ∈ Tβ) (hα : ∀ r (t : ℝ), F r (1, t) ∈ Tα)
    (h0 : ∀ p ∈ Icc (0 : ℝ) 1 ×ˢ univ, F 0 p = stripForm u.1 p)
    (h1 : ∀ p ∈ Icc (0 : ℝ) 1 ×ˢ univ, F 1 p = stripForm v.1 p) :
    (Quot.mk _ u : WhitneyClass Tα Tβ x y) = Quot.mk _ v := by
  have hc := continuous_squareExtend hF hbot htop
  have hd : Continuous fun q : I × closedBall (0 : ℂ) 1 => diskOfStrip (F q.1) x y q.2 :=
    isQuotientMap_prodMap_squarePoint.continuous_iff.2
      (hc.congr fun q => (diskOfStrip_squarePoint (F q.1) q.2).symm)
  have hx : x ∈ Tα ∩ Tβ := by
    obtain ⟨h1', -, ha, hb⟩ := u.2
    have hz : ((⟨-Complex.I, by simp⟩ : closedBall (0 : ℂ) 1) : ℂ) = -Complex.I := rfl
    rw [← h1' _ hz]
    exact ⟨ha _ (by simp) (by simp), hb _ (by simp) (by simp)⟩
  have hy : y ∈ Tα ∩ Tβ := by
    obtain ⟨-, h2', ha, hb⟩ := u.2
    have hz : ((⟨Complex.I, by simp⟩ : closedBall (0 : ℂ) 1) : ℂ) = Complex.I := rfl
    rw [← h2' _ hz]
    exact ⟨ha _ (by simp) (by simp), hb _ (by simp) (by simp)⟩
  refine Quot.sound ⟨{ toFun := fun q => diskOfStrip (F q.1) x y q.2
                       continuous_toFun := hd
                       map_zero_left := fun w => ?_
                       map_one_left := fun w => ?_
                       prop' := fun r => ?_ }⟩
  · obtain ⟨⟨τ, s⟩, rfl⟩ := surjective_squarePoint w
    simp only [diskOfStrip_squarePoint, apply_squarePoint u.2, squareExtend,
      h0 ((s : ℝ), stripTime τ) ⟨s.2, mem_univ _⟩]
  · obtain ⟨⟨τ, s⟩, rfl⟩ := surjective_squarePoint w
    simp only [diskOfStrip_squarePoint, apply_squarePoint v.2, squareExtend,
      h1 ((s : ℝ), stripTime τ) ⟨s.2, mem_univ _⟩]
  · refine isWhitneyDisk_of_square (g := squareExtend (F r) x y)
      (fun p => diskOfStrip_squarePoint (F r) p)
      (fun s => by simp [squareExtend]) (fun s => by simp [squareExtend])
      (fun τ => ?_) (fun τ => ?_) hx hy
    · simp only [squareExtend]
      split_ifs
      · exact hx.2
      · exact hy.2
      · simpa using hβ r _
    · simp only [squareExtend]
      split_ifs
      · exact hx.1
      · exact hy.1
      · simpa using hα r _

/-- In a chart `Φ` along the strip whose model edges are linear, two sections in a convex
neighbourhood of zero give disks of the same class. -/
theorem mk_eq_mk_of_chart {G : Type*} [AddCommGroup G] [Module ℝ G] [TopologicalSpace G]
    [ContinuousAdd G] [ContinuousSMul ℝ G] {Φ : (ℝ × ℝ) × G → X} {B : Set G} {L₀ L₁ : Submodule ℝ G}
    (hB : Convex ℝ B) (hΦ : ContinuousOn Φ ((Icc (0 : ℝ) 1 ×ˢ univ) ×ˢ B))
    (hbot : Tendsto Φ (stripBot ×ˢ 𝓝[B] 0) (𝓝 x))
    (htop : Tendsto Φ (stripTop ×ˢ 𝓝[B] 0) (𝓝 y))
    (hβ : ∀ t : ℝ, ∀ v ∈ B, v ∈ L₀ → Φ ((0, t), v) ∈ Tβ)
    (hα : ∀ t : ℝ, ∀ v ∈ B, v ∈ L₁ → Φ ((1, t), v) ∈ Tα)
    {ξ η : ℝ × ℝ → G} (hξ : ContinuousOn ξ (Icc (0 : ℝ) 1 ×ˢ univ))
    (hη : ContinuousOn η (Icc (0 : ℝ) 1 ×ˢ univ))
    (hξB : ∀ p ∈ Icc (0 : ℝ) 1 ×ˢ univ, ξ p ∈ B) (hηB : ∀ p ∈ Icc (0 : ℝ) 1 ×ˢ univ, η p ∈ B)
    (hξ₀ : ∀ t : ℝ, ξ (0, t) ∈ L₀ ∧ η (0, t) ∈ L₀) (hξ₁ : ∀ t : ℝ, ξ (1, t) ∈ L₁ ∧ η (1, t) ∈ L₁)
    (hξbot : Tendsto ξ stripBot (𝓝 0)) (hηbot : Tendsto η stripBot (𝓝 0))
    (hξtop : Tendsto ξ stripTop (𝓝 0)) (hηtop : Tendsto η stripTop (𝓝 0))
    {u v : {u : C(closedBall (0 : ℂ) 1, X) // IsWhitneyDisk Tα Tβ x y u}}
    (hu : ∀ p ∈ Icc (0 : ℝ) 1 ×ˢ univ, stripForm u.1 p = Φ (p, ξ p))
    (hv : ∀ p ∈ Icc (0 : ℝ) 1 ×ˢ univ, stripForm v.1 p = Φ (p, η p)) :
    (Quot.mk _ u : WhitneyClass Tα Tβ x y) = Quot.mk _ v := by
  set ζ : I × (ℝ × ℝ) → G := fun q => (1 - (q.1 : ℝ)) • ξ q.2 + (q.1 : ℝ) • η q.2 with hζ
  have hζB : ∀ r : I, ∀ p ∈ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ), ζ (r, p) ∈ B := fun r p hp =>
    hB (hξB p hp) (hηB p hp) (sub_nonneg.2 r.2.2) r.2.1 (sub_add_cancel _ _)
  have hlim : ∀ (r : I) (l : Filter (ℝ × ℝ)), l ≤ 𝓟 (Icc (0 : ℝ) 1 ×ˢ univ) →
      Tendsto ξ l (𝓝 0) → Tendsto η l (𝓝 0) →
      Tendsto (fun q : I × (ℝ × ℝ) => (q.2, ζ q)) (𝓝 r ×ˢ l) (l ×ˢ 𝓝[B] 0) := by
    intro r l hl h₀ h₁
    refine tendsto_snd.prodMk (tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩)
    · have hr : Tendsto (fun q : I × (ℝ × ℝ) => (q.1 : ℝ)) (𝓝 r ×ˢ l) (𝓝 (r : ℝ)) :=
        (continuous_subtype_val.tendsto r).comp tendsto_fst
      simpa using ((tendsto_const_nhds.sub hr).smul (h₀.comp tendsto_snd)).add
        (hr.smul (h₁.comp tendsto_snd))
    · exact (tendsto_snd.eventually (hl (mem_principal_self _))).mono fun q hq => hζB q.1 q.2 hq
  refine mk_eq_mk_of_strip_homotopy (F := fun r p => Φ (p, ζ (r, p))) ?_
    (fun r => hbot.comp (hlim r _ inf_le_right hξbot hηbot))
    (fun r => htop.comp (hlim r _ inf_le_right hξtop hηtop))
    (fun r t => ?_) (fun r t => ?_) (fun p hp => ?_) (fun p hp => ?_)
  · have hc : ContinuousOn ζ (univ ×ˢ (Icc (0 : ℝ) 1 ×ˢ univ)) := by
      have hr : ContinuousOn (fun q : I × (ℝ × ℝ) => (q.1 : ℝ))
          (univ ×ˢ (Icc (0 : ℝ) 1 ×ˢ univ)) := by fun_prop
      exact ((continuousOn_const.sub hr).smul
        (hξ.comp continuous_snd.continuousOn fun q hq => hq.2)).add
        (hr.smul (hη.comp continuous_snd.continuousOn fun q hq => hq.2))
    exact hΦ.comp (continuous_snd.continuousOn.prodMk hc) fun q hq => ⟨hq.2, hζB q.1 q.2 hq.2⟩
  · exact hβ t _ (hζB r _ ⟨by norm_num, mem_univ _⟩)
      (L₀.add_mem (L₀.smul_mem _ (hξ₀ t).1) (L₀.smul_mem _ (hξ₀ t).2))
  · exact hα t _ (hζB r _ ⟨by norm_num, mem_univ _⟩)
      (L₁.add_mem (L₁.smul_mem _ (hξ₁ t).1) (L₁.smul_mem _ (hξ₁ t).2))
  · simp [hζ, hu p hp]
  · simp [hζ, hv p hp]

/-- The path of arcs of a Whitney disk read through `squarePoint`. -/
def squarePath {hx : x ∈ Tα ∩ Tβ} {hy : y ∈ Tα ∩ Tβ}
    (u : {u : C(closedBall (0 : ℂ) 1, X) // IsWhitneyDisk Tα Tβ x y u}) :
    Path (WhitneyPath.constArc x hx) (WhitneyPath.constArc y hy) where
  toFun τ := ⟨(u.1.comp squarePoint).curry τ,
    u.2.2.2.2 _ (squarePoint_left τ).1 (squarePoint_left τ).2,
    u.2.2.2.1 _ (squarePoint_right τ).1 (squarePoint_right τ).2⟩
  continuous_toFun := Continuous.subtype_mk (u.1.comp squarePoint).curry.continuous _
  source' := Subtype.ext (ContinuousMap.ext fun s => u.2.1 _ (coe_squarePoint_zero s))
  target' := Subtype.ext (ContinuousMap.ext fun s => u.2.2.1 _ (coe_squarePoint_one s))

/-- The class of a Whitney disk is the path of arcs read in strip coordinates. -/
theorem classEquiv_mk {hx : x ∈ Tα ∩ Tβ} {hy : y ∈ Tα ∩ Tβ}
    (u : {u : C(closedBall (0 : ℂ) 1, X) // IsWhitneyDisk Tα Tβ x y u}) :
    WhitneyPath.classEquiv hx hy (Quot.mk _ u) = Path.Homotopic.Quotient.mk (squarePath u) := by
  let G : C((I × I) × I, X) := ⟨fun p => u.1 (squareHomotopy (p.1.1, (p.1.2, p.2))), by fun_prop⟩
  refine Path.Homotopic.Quotient.eq.2 ⟨{
    toFun := fun p => ⟨G.curry p, ?_, ?_⟩
    continuous_toFun := Continuous.subtype_mk G.curry.continuous _
    map_zero_left := fun τ => Subtype.ext (ContinuousMap.ext fun s =>
      congrArg u.1 (squareHomotopy_zero (τ, s)))
    map_one_left := fun τ => Subtype.ext (ContinuousMap.ext fun s =>
      congrArg u.1 (squareHomotopy_one (τ, s)))
    prop' := ?_ }⟩
  · exact u.2.2.2.2 _ (squareHomotopy_left p.1 p.2).1 (squareHomotopy_left p.1 p.2).2
  · exact u.2.2.2.1 _ (squareHomotopy_right p.1 p.2).1 (squareHomotopy_right p.1 p.2).2
  · rintro r τ hτ
    refine Subtype.ext (ContinuousMap.ext fun s => ?_)
    rcases hτ with rfl | rfl
    · exact (u.2.1 _ (coe_squareHomotopy_zero r s)).trans
        (u.2.1 _ (WhitneyPath.coe_strip_zero s)).symm
    · exact (u.2.2.1 _ (coe_squareHomotopy_one r s)).trans
        (u.2.2.1 _ (WhitneyPath.coe_strip_one s)).symm

end FloerAnalysis.GLUB
