import Canon.Bridge.Proofs.Knot.Movie.CircleRegular
import Canon.Bridge.Proofs.Knot.Movie.StillPiece
import Canon.Other.Proofs.Lemmas.Knot.Cobordism.Fine.CircleDrawing
import Canon.Other.Proofs.Lemmas.Knot.Cobordism.Fine.RelabelledEnds
import Canon.Other.Proofs.Lemmas.Knot.Cobordism.Fine.WindowIsotopy
import Canon.Other.Proofs.Lemmas.Knot.Cobordism.Columns.RestingColumn

/-!
# The movie of a birth or a death

A cobordism with one circle over a disc is isotopic, relative to its ends, to a cobordism that has,
from any drawing of its first end to any drawing of its last, a movie of one birth or death and one
relabelling; the relabelling keeps the crossings and the circles outside the disc at their places.

## Main results

* `Canon.LinkCobordism.IsCircleShape.isGenericOver`,
  `Canon.LinkCobordism.IsCircleShape.isHandlePiece`;
* `Canon.LinkCobordism.IsCircleShape.exists_birth`,
  `Canon.LinkCobordism.IsCircleShape.exists_death`.
-/

noncomputable section

open Set Filter Topology Function
open scoped ContDiff

namespace Canon

open LinkHomology

/-- The image of a link is closed. -/
theorem Link.isClosed_image (L : Link) : IsClosed L.image := isClosed_iUnion_of_finite fun m => by
  rw [← (L.periodic m).image_Icc one_pos 0]
  exact (isCompact_Icc.image (L.smooth m).continuous).isClosed

theorem isClosed_roundDisc (c : ℝ × ℝ) (r : ℝ) : IsClosed (roundDisc c r) :=
  isClosed_le (by fun_prop) continuous_const

namespace LinkCobordism

variable {L₀ L₁ : Link}

namespace IsCircleShape

variable {T : LinkCobordism L₀ L₁} {K : Link} {c : ℝ × ℝ} {r h τ σ : ℝ} {ρ : ℝ → ℝ}

/-- Over the disc the slices have one point over each place. -/
theorem eq_of_shadow_eq (hT : T.IsCircleShape K.image c r h τ σ ρ) {t : ℝ}
    {x y : EuclideanSpace ℝ (Fin 3)} (hx : (x, t) ∈ T.carrier) (hy : (y, t) ∈ T.carrier)
    (hd : (x 0, x 1) ∈ roundDisc c r) (he : (x 0, x 1) = (y 0, y 1)) : x = y := by
  have hxh := (hT.height_and_sqDistTo hx hd).1
  have hyh := (hT.height_and_sqDistTo hy (he ▸ hd :)).1
  rw [show x = flatPoint h _ from eq_flatPoint hxh, show y = flatPoint h _ from
      eq_flatPoint hyh, he]

/-- Away from the time of the change the slices are in general position. -/
theorem isGenericOver (hT : T.IsCircleShape K.image c r h τ σ ρ) (hK : K.IsGeneric)
    (hone : ∀ q, T.IsCriticalPoint q → shadowPoint q ∈ roundDisc c r → q = (flatPoint h c, τ))
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) (hne : t ≠ τ) : T.IsGenericOver t univ := by
  have hout : T.IsGenericOver t (roundDisc c r)ᶜ :=
    isGenericOver_of_resting zero_lt_one (isClosed_roundDisc c r) hT.outside hK ht
  have hin : T.IsGenericOver t (roundDisc c r) := by
    have hsame : ∀ p ∈ {p ∈ T.carrier | p.2 = t ∧ shadowPoint p ∈ roundDisc c r}, ∀ q ∈ T.carrier,
        q.2 = t → shadowPoint p = shadowPoint q → p = q := fun p ⟨hp, hpt, hpd⟩ q hq hqt he =>
      Prod.ext (hT.eq_of_shadow_eq (t := t) (by rw [← hpt]; exact hp) (by rw [← hqt]; exact hq)
        hpd he) (hpt.trans hqt.symm)
    refine ⟨fun p ⟨hp, hpt, hpd⟩ => ⟨fun hc => hne ?_, fun v hv hv2 hv0 => ?_⟩,
      fun p hp q ⟨hq, hqt, _⟩ he hpq => absurd (hsame p hp q hq hqt he) hpq,
      fun p hp q ⟨hq, hqt, _⟩ r' _ he _ => .inl (hsame p hp q hq hqt he)⟩
    · rw [← hpt, hone p hc hpd]
    · let Q : SpaceTime →L[ℝ] ℝ :=
        (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).comp (ContinuousLinearMap.fst ℝ _ ℝ)
      have hker : tangentSpan T.carrier p ≤ LinearMap.ker Q.toLinearMap :=
        tangentSpan_le_ker Q.hasFDerivAt ((hT.eventually_inside hpd).mono fun q hq =>
          hq.2.1.trans (hT.height_and_sqDistTo hp hpd).1.symm)
      refine Prod.ext ?_ hv2
      ext i
      fin_cases i
      exacts [congrArg Prod.fst hv0, congrArg Prod.snd hv0, hker hv]
  exact (union_compl_self (roundDisc c r)) ▸ hin.union hout

/-- The surface over the disc up to a time of the circle is a disc. -/
theorem nonempty_homeomorph (hT : T.IsCircleShape K.image c r h τ σ ρ) {a b d : ℝ}
    (hab : Icc a b ⊆ Icc 0 1) (hd : σ * (d - τ) > 0) (hτ : τ ∈ Icc a b) (hdI : d ∈ Icc a b)
    (hside : ∀ t ∈ Icc (0 : ℝ) 1, 0 ≤ σ * (t - τ) →
      (t ∈ Icc a b ↔ σ * (t - τ) ≤ σ * (d - τ))) :
    Nonempty ({q ∈ T.carrier | q.1 ∈ cylinderOver (roundDisc c r) ∧ q.2 ∈ Icc a b} ≃ₜ
      Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1) := by
  set P := {q ∈ T.carrier | q.1 ∈ cylinderOver (roundDisc c r) ∧ q.2 ∈ Icc a b}
  set m := σ * (d - τ)
  -- the time, from nought to one, and the direction
  let g : SpaceTime → ℝ := fun q => Real.sqrt (σ * (q.2 - τ) / m)
  let Φ : SpaceTime → EuclideanSpace ℝ (Fin 2) := fun q =>
    (g q / Real.sqrt (sqDistTo c (shadowPoint q))) • !₂[q.1 0 - c.1, q.1 1 - c.2]
  have hrange : ∀ q ∈ P, 0 ≤ σ * (q.2 - τ) / m ∧ σ * (q.2 - τ) / m ≤ 1 ∧
      sqDistTo c (shadowPoint q) = ρ q.2 ∧ q.1 2 = h := fun q ⟨hq, hqd, hqt⟩ => by
    have hs := hT.side_nonneg hq hqd
    exact ⟨div_nonneg hs hd.le, (div_le_one hd).2 ((hside q.2 (hab hqt) hs).1 hqt),
      (hT.height_and_sqDistTo hq hqd).2, (hT.height_and_sqDistTo hq hqd).1⟩
  have happ : ∀ q ∈ P, σ * (q.2 - τ) = 0 → q.2 = τ ∧ sqDistTo c (shadowPoint q) = 0 :=
    fun q hq h0 => by
      have : q.2 = τ := by rcases hT.sign with rfl | rfl <;> linarith
      exact ⟨this, by rw [(hrange q hq).2.2.1, this, hT.rho_time]⟩
  have hnorm : ∀ q ∈ P, ‖Φ q‖ = g q := fun q hq => by
    have hv : ‖!₂[q.1 0 - c.1, q.1 1 - c.2]‖ = Real.sqrt (sqDistTo c (shadowPoint q)) := by
      rw [EuclideanSpace.norm_eq]
      simp [Fin.sum_univ_two, sqDistTo, shadowPoint]
    rw [norm_smul, hv, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    rcases (sqDistTo_nonneg c (shadowPoint q)).eq_or_lt with h0 | h0
    · have : σ * (q.2 - τ) = 0 := by
        by_contra hne
        have hpos := (hT.after q.2 (hab hq.2.2)
          ((hT.side_nonneg hq.1 hq.2.1).lt_of_ne' hne)).1
        linarith [(hrange q hq).2.2.1]
      simp [g, this]
    · rw [div_mul_cancel₀ _ (Real.sqrt_pos.2 h0).ne']
  let F : P → Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 := fun q => ⟨Φ q.1,
    mem_closedBall_zero_iff.2
        (by rw [hnorm q.1 q.2]; exact Real.sqrt_le_one.2 (hrange q.1 q.2).2.1)⟩
  have hdir : Continuous fun q : SpaceTime => !₂[q.1 0 - c.1, q.1 1 - c.2] :=
    (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => by fin_cases i <;> fun_prop)
  have hsq : Continuous fun q : SpaceTime => sqDistTo c (shadowPoint q) :=
    (contDiff_sqDistTo c).continuous.comp (by unfold shadowPoint; fun_prop)
  have hgc : Continuous g := by fun_prop
  have hΦ : ContinuousOn Φ P := by
    intro q hq
    rcases (sqDistTo_nonneg c (shadowPoint q)).eq_or_lt with h0 | h0
    · have hg0 : g q = 0 := by
        have : σ * (q.2 - τ) = 0 := by
          by_contra hne
          have := (hT.after q.2 (hab hq.2.2) ((hT.side_nonneg hq.1 hq.2.1).lt_of_ne' hne)).1
          linarith [(hrange q hq).2.2.1]
        simp [g, this]
      have hΦ0 : Φ q = 0 := norm_eq_zero.1 ((hnorm q hq).trans hg0)
      rw [ContinuousWithinAt, hΦ0, tendsto_zero_iff_norm_tendsto_zero]
      refine (hg0 ▸ (hgc.tendsto q).mono_left nhdsWithin_le_nhds).congr' ?_
      filter_upwards [self_mem_nhdsWithin] with w hw
      exact (hnorm w hw).symm
    · exact (((hgc.continuousAt.div (Real.continuous_sqrt.comp hsq).continuousAt
        (Real.sqrt_pos.2 h0).ne')).smul hdir.continuousAt).continuousWithinAt
  have hF : Continuous F := Continuous.subtype_mk hΦ.domRestrict _
  have hbij : Bijective F := by
    constructor
    · rintro ⟨q, hq⟩ ⟨w, hw⟩ he
      have he' : Φ q = Φ w := congrArg Subtype.val he
      have hg : g q = g w := by rw [← hnorm q hq, ← hnorm w hw, he']
      have ht : q.2 = w.2 := by
        have := (Real.sqrt_inj (hrange q hq).1 (hrange w hw).1).1 hg
        rw [div_left_inj' hd.ne'] at this
        rcases hT.sign with rfl | rfl <;> linarith
      refine Subtype.ext (Prod.ext ?_ ht)
      rw [eq_flatPoint (hrange q hq).2.2.2, eq_flatPoint (hrange w hw).2.2.2]
      refine congrArg (flatPoint h) ?_
      have hρ : sqDistTo c (shadowPoint q) = sqDistTo c (shadowPoint w) := by
        rw [(hrange q hq).2.2.1, (hrange w hw).2.2.1, ht]
      by_cases h0 : σ * (q.2 - τ) = 0
      · have e1 := sqDistTo_eq_zero.1 (happ q hq h0).2
        have e2 := sqDistTo_eq_zero.1 (happ w hw (ht ▸ h0 :)).2
        exact e1.trans e2.symm
      · have hs : 0 < σ * (q.2 - τ) := (hT.side_nonneg hq.1 hq.2.1).lt_of_ne' h0
        have hk : 0 < g q / Real.sqrt (sqDistTo c (shadowPoint q)) :=
          div_pos (Real.sqrt_pos.2 (div_pos hs hd)) (Real.sqrt_pos.2 (by
            rw [(hrange q hq).2.2.1]; exact (hT.after q.2 (hab hq.2.2) hs).1))
        have hv : !₂[q.1 0 - c.1, q.1 1 - c.2] = !₂[w.1 0 - c.1, w.1 1 - c.2] := by
          refine smul_right_injective _ hk.ne' ?_
          show _ • _ = _ • _
          conv_rhs => rw [hρ, hg]
          exact he'
        refine Prod.ext ?_ ?_
        · simpa using congrArg (fun u : EuclideanSpace ℝ (Fin 2) => u 0) hv
        · simpa using congrArg (fun u : EuclideanSpace ℝ (Fin 2) => u 1) hv
    · rintro ⟨u, hu⟩
      rw [mem_closedBall_zero_iff] at hu
      set t := τ + (d - τ) * ‖u‖ ^ 2 with htdef
      have hst : σ * (t - τ) = m * ‖u‖ ^ 2 := by simp [t, m]; ring
      have hu2 : ‖u‖ ^ 2 ≤ 1 := pow_le_one₀ (norm_nonneg u) hu
      have ht01 : t ∈ Icc (0 : ℝ) 1 := by
        obtain ⟨hτ0, hτ1⟩ := hab hτ
        obtain ⟨hd0, hd1⟩ := hab hdI
        constructor <;> nlinarith [sq_nonneg ‖u‖]
      have hts : 0 ≤ σ * (t - τ) := by rw [hst]; positivity
      have htI : t ∈ Icc a b := (hside t ht01 hts).2 (by rw [hst]; nlinarith)
      have htm : t ∈ times τ σ := ⟨ht01, hts⟩
      set k := Real.sqrt (ρ t) / ‖u‖
      set z : ℝ × ℝ := (c.1 + k * u 0, c.2 + k * u 1)
      have hu' : u 0 ^ 2 + u 1 ^ 2 = ‖u‖ ^ 2 := by
        rw [EuclideanSpace.norm_eq, Real.sq_sqrt (by positivity)]
        simp [Fin.sum_univ_two]
      have hz : sqDistTo c z = ρ t := by
        simp only [sqDistTo, z, add_sub_cancel_left, mul_pow, ← mul_add, hu']
        rcases eq_or_ne ‖u‖ 0 with h0 | h0
        · have : t = τ := by simp [t, h0]
          simp [h0, this, hT.rho_time]
        · rw [div_pow, Real.sq_sqrt (hT.rho_mem htm).1, div_mul_cancel₀ _ (pow_ne_zero 2 h0)]
      have hzd : z ∈ roundDisc c r := mem_roundDisc_iff.2 (hz.le.trans (hT.rho_mem htm).2.le)
      refine ⟨⟨(flatPoint h z, t), (hT.inside t ht01 _ hzd).2 ⟨rfl, hz⟩, hzd, htI⟩,
        Subtype.ext ?_⟩
      show Φ _ = u
      have hg : Real.sqrt (σ * (t - τ) / m) = ‖u‖ := by
        rw [hst, mul_div_cancel_left₀ _ hd.ne', Real.sqrt_sq (norm_nonneg u)]
      simp only [Φ, g, shadowPoint, flatPoint_apply_zero, flatPoint_apply_one, hg, Prod.mk.eta, hz]
      ext i
      rcases eq_or_ne ‖u‖ 0 with h0 | h0
      · simp [norm_eq_zero.1 h0]
      · have hs : 0 < σ * (t - τ) := by rw [hst]; positivity
        have hk : Real.sqrt (ρ t) ≠ 0 := (Real.sqrt_pos.2 (hT.after t ht01 hs).1).ne'
        fin_cases i <;> simp [z, k] <;> field_simp
  have hcompact : IsCompact P := by
    have : P = T.carrier ∩ ((fun q : SpaceTime => (q.1 0, q.1 1)) ⁻¹' roundDisc c r ∩
        (fun q : SpaceTime => q.2) ⁻¹' Icc a b) := by
      ext q
      exact Iff.rfl
    rw [this]
    exact T.isCompact.inter_right (((isClosed_roundDisc c r).preimage (by fun_prop)).inter
      (isClosed_Icc.preimage continuous_snd))
  have : CompactSpace P := isCompact_iff_compactSpace.1 hcompact
  exact ⟨hF.homeoOfEquivCompactToT2 (f := Equiv.ofBijective F hbij)⟩

/-- From a time without the circle to a time with it the surface is a handle over the disc. -/
theorem isHandlePiece (hT : T.IsCircleShape K.image c r h τ σ ρ)
    (hnd : T.IsNondegenerateCriticalPoint (flatPoint h c, τ))
    (hone : ∀ q, T.IsCriticalPoint q → shadowPoint q ∈ roundDisc c r → q = (flatPoint h c, τ))
    {a b d : ℝ} (hab : Icc a b ⊆ Icc 0 1) (hd : σ * (d - τ) > 0) (hτ : τ ∈ Icc a b)
    (hdI : d ∈ Icc a b)
    (hside : ∀ t ∈ Icc (0 : ℝ) 1, 0 ≤ σ * (t - τ) →
      (t ∈ Icc a b ↔ σ * (t - τ) ≤ σ * (d - τ))) :
    T.IsHandlePiece a b K c r := by
  refine ⟨hT.radius_pos, fun t ht => ?_,
    ⟨fun _ => h, contDiff_const, fun q ⟨hq, hd', _⟩ => (hT.height_and_sqDistTo hq hd').1⟩,
    hT.nonempty_homeomorph hab hd hτ hdI hside,
    ⟨_, hnd, mem_roundDisc_iff.2 (by simpa [sqDistTo_self] using sq_nonneg r), hτ,
      fun q hq hd' _ => hone q hq hd'⟩⟩
  ext x
  refine and_congr_left fun hx => ?_
  by_cases hd' : (x 0, x 1) ∈ roundDisc c r
  · refine iff_of_false (fun hm => ?_) fun hm => hT.missed x hm hd'
    have hsq := (hT.height_and_sqDistTo (p := (x, t)) hm hd').2
    have hts := hT.side_nonneg (p := (x, t)) hm hd'
    refine hx (mem_openRoundDisc_iff.2 ?_)
    show sqDistTo c (x 0, x 1) < r ^ 2
    rw [show sqDistTo c (x 0, x 1) = ρ t from hsq]
    exact (hT.rho_mem ⟨hab ht, hts⟩).2
  · exact hT.outside t (hab ht) x hd'

/-- A slice with the circle has a drawing of the drawing of the resting link with one more free
circle, which is drawn inside the disc. -/
theorem exists_drawing (hT : T.IsCircleShape K.image c r h τ σ ρ)
    (hone : ∀ q, T.IsCriticalPoint q → shadowPoint q ∈ roundDisc c r → q = (flatPoint h c, τ))
    {a b u d : ℝ} (hlt : a < b) (hab : Icc a b ⊆ Icc 0 1) (hu : u ∈ Icc a b) (hd : d ∈ Icc a b)
    (hside : 0 < σ * (d - τ)) (hKu : T.IsSliceAt u K) {D : LinkDiagram} (V : D.Drawing K) :
    ∃ (L : Link) (W : D.addCircle.Drawing L), T.IsSliceAt d L ∧
      V.AgreesOutside W (openRoundDisc c r) ∅ ∅ (fun k => k)
        (fun k => .inr (k.castSucc : Fin (D.numFreeCircles + 1))) ∧
      (∀ s, L.shadow (W.freeCircle (Fin.last D.numFreeCircles)).1 s ∈ openRoundDisc c r) ∧
      (∀ k, W.crossingPoint k = V.crossingPoint k) ∧
      ∀ k : Fin D.numFreeCircles,
        range (L.curve (W.freeCircle (k.castSucc : Fin (D.numFreeCircles + 1))).1) =
          range (K.curve (V.freeCircle k).1) := by
  have hd01 := hab hd
  have hgen := hT.isGenericOver V.generic hone hd01
    (fun e => by rw [e] at hside; simp at hside)
  obtain ⟨-, L', hL', -⟩ := T.exists_drawing_of_isGenericOver hd01 hgen
  have hdt : d ∈ times τ σ := ⟨hd01, hside.le⟩
  have hpos := (hT.after d hd01 hside).1
  have hcirc : L'.image ∩ cylinderOver (roundDisc c r) =
      (fun φ : ℝ => flatPoint h (c.1 + Real.sqrt (ρ d) * Real.cos φ,
        c.2 + Real.sqrt (ρ d) * Real.sin φ)) '' univ := by
    rw [← hL'.1]
    ext x
    constructor
    · rintro ⟨hx, hxd⟩
      obtain ⟨hxh, hxs⟩ := hT.height_and_sqDistTo (p := (x, d)) hx hxd
      set z : ℂ := ⟨x 0 - c.1, x 1 - c.2⟩
      have hn : ‖z‖ = Real.sqrt (ρ d) := by
        rw [Complex.norm_def, Complex.normSq_mk, ← hxs]
        simp [sqDistTo, shadowPoint, sq]
      refine ⟨z.arg, mem_univ _, ?_⟩
      show flatPoint h _ = x
      rw [← hn, Complex.norm_mul_cos_arg, Complex.norm_mul_sin_arg,
        show x = flatPoint h _ from eq_flatPoint hxh]
      simp [z]
    · rintro ⟨φ, -, rfl⟩
      have hs : sqDistTo c (c.1 + Real.sqrt (ρ d) * Real.cos φ,
          c.2 + Real.sqrt (ρ d) * Real.sin φ) = ρ d := by
        simp only [sqDistTo, add_sub_cancel_left, mul_pow, Real.sq_sqrt hpos.le]
        linear_combination ρ d * Real.cos_sq_add_sin_sq φ
      have hdisc := mem_roundDisc_iff.2 (hs.le.trans (hT.rho_mem hdt).2.le)
      exact ⟨(hT.inside d hd01 _ hdisc).2 ⟨rfl, hs⟩, hdisc⟩
  have hpre : IsPreconnected (L'.image ∩ cylinderOver (roundDisc c r)) := by
    rw [hcirc]
    exact isPreconnected_univ.image _ ((contDiff_flatPoint h).continuous.comp
        (by fun_prop)).continuousOn
  have hne : (L'.image ∩ cylinderOver (roundDisc c r)).Nonempty := by
    rw [hcirc]; exact univ_nonempty.image _
  have hmiss : ∀ i s, K.shadow i s ∉ roundDisc c r := fun i s =>
    hT.missed _ (mem_iUnion.2 ⟨i, s, rfl⟩)
  have hin : L'.image ∩ cylinderOver (roundDisc c r) ⊆ cylinderOver (openRoundDisc c r) := by
    rintro x ⟨hx, hxd⟩
    have hxT : (x, d) ∈ T.carrier := hL'.1.superset hx
    refine mem_openRoundDisc_iff.2 ?_
    show sqDistTo c (x 0, x 1) < r ^ 2
    rw [show sqDistTo c (x 0, x 1) = ρ d from (hT.height_and_sqDistTo hxT hxd).2]
    exact (hT.rho_mem hdt).2
  have hsame : K.image \ cylinderOver (openRoundDisc c r) =
      L'.image \ cylinderOver (openRoundDisc c r) := by
    ext x
    refine and_congr_left fun hx => ?_
    by_cases hxd : (x 0, x 1) ∈ roundDisc c r
    · exact iff_of_false (fun hK => hT.missed x hK hxd) fun hL => hx (hin ⟨hL, hxd⟩)
    · rw [← hL'.1]
      exact (hT.outside d hd01 x hxd).symm
  obtain ⟨L, W, hL, hag, hlast⟩ := exists_drawing_addCircle hlt hu hd
    (fun t ht y hy => (hT.outside t (hab ht) y hy).trans
      (hT.outside a (hab (left_mem_Icc.2 hlt.le)) y hy).symm)
    V hKu hL' hgen hmiss hsame hpre hne hin
    (fun x hx y hy e0 e1 => hT.eq_of_shadow_eq (t := d) (hL'.1.superset hx.1) (hL'.1.superset hy.1)
      hx.2 (Prod.ext e0 e1))
  refine ⟨L, W, hL, hag, hlast, fun k => (hag.1 k (Finset.notMem_empty k)).2.2, fun k => ?_⟩
  obtain ⟨p, p', hp, hp', -, he⟩ := hag.2.2.2.1 k
  rw [show p.1 = (V.freeCircle k).1 from hp] at he
  rw [show p'.1 = (W.freeCircle (k.castSucc : Fin (D.numFreeCircles + 1))).1 from hp'] at he
  refine Link.range_curve_eq_of_apart (L' := K)
    (A := {x | (x 0, x 1) ∈ roundDisc c r}) ((isClosed_roundDisc c r).preimage (by fun_prop))
    (fun x hx => hT.missed x hx) (fun x hx => hL.1.subset
      ((hT.outside d hd01 x (hT.missed x hx)).2 hx)) (fun x hx => ?_) he.symm
  by_cases hxd : (x 0, x 1) ∈ roundDisc c r
  · exact Or.inr hxd
  · exact Or.inl ((hT.outside d hd01 x hxd).1 (hL.1.superset hx))

end IsCircleShape

variable {S : LinkCobordism L₀ L₁} {c : ℝ × ℝ} {r h τ : ℝ} {ρ : ℝ → ℝ} {D D' : LinkDiagram}

/-- A cobordism of the shape of a birth is isotopic to one that has a movie of a birth and a
relabelling, which keeps the crossings and the circles at their places. -/
theorem IsCircleShape.exists_birth (hS : S.IsCircleShape L₀.image c r h τ 1 ρ)
    (hup : IsCircleShape.IsUprightAtEnds S c r) (V : D.Drawing L₀) (V' : D'.Drawing L₁) :
    ∃ (T : LinkCobordism L₀ L₁) (b : ℝ) (L : Link) (W : D.addCircle.Drawing L)
      (M : D.addCircle.Relabelling D'),
      S.IsIsotopicRelBoundary T ∧ 0 < b ∧ b < 1 ∧ T.IsSliceAt b L ∧
      (MovieStep.birth D).IsSweptOut T 0 b V W ∧ (MovieStep.relabel M).IsSweptOut T b 1 W V' ∧
      (∀ k : Fin D.numCrossings, V'.crossingPoint (M.crossing k) = V.crossingPoint k) ∧
      ∀ k : Fin D.numFreeCircles,
        range (L₁.curve (V'.freeCircle (M.circle (k.castSucc : Fin (D.numFreeCircles + 1)))).1) =
          range (L₀.curve (V.freeCircle k).1) := by
  obtain ⟨T, ρ', hiso, hT, hnd, hone⟩ := hS.exists_regular hup
  obtain ⟨hτ0, hτ1⟩ := hT.time_mem
  have hgen : ∀ t ∈ Icc (0 : ℝ) 1, t ≠ τ → T.IsGenericOver t univ := fun t ht hne =>
    hT.isGenericOver V.generic hone ht hne
  obtain ⟨δ, hδ, hnear⟩ := T.exists_planarIsotopyPiece_near (right_mem_Icc.2 zero_le_one)
    (hgen 1 (right_mem_Icc.2 zero_le_one) hτ1.ne')
  obtain ⟨b, hτb, hb1, hbδ⟩ : ∃ b, τ < b ∧ b < 1 ∧ 1 - δ ≤ b :=
    ⟨max ((τ + 1) / 2) (1 - δ), lt_of_lt_of_le (by linarith) (le_max_left _ _),
      max_lt (by linarith) (by linarith), le_max_right _ _⟩
  have hb0 : 0 < b := hτ0.trans hτb
  have hsub : Icc (0 : ℝ) b ⊆ Icc 0 1 := Icc_subset_Icc_right hb1.le
  obtain ⟨L, W, hL, hag, hlast, hcr, hci⟩ := hT.exists_drawing hone hb0 hsub
    (left_mem_Icc.2 hb0.le) (right_mem_Icc.2 hb0.le) (by linarith) T.slice_zero V
  have hhandle := hT.isHandlePiece hnd hone hsub (d := b) (by linarith) ⟨hτ0.le, hτb.le⟩
    (right_mem_Icc.2 hb0.le)
    fun t ht hs => ⟨fun h => by linarith [h.2], fun h => ⟨ht.1, by linarith⟩⟩
  obtain ⟨M, hM⟩ := hnear b 1 hb1
    (fun t ht => ⟨⟨by linarith [ht.1], by linarith [ht.2]⟩, hb0.le.trans ht.1, ht.2⟩)
    (fun t ht => hgen t ⟨hb0.le.trans ht.1, ht.2⟩ (hτb.trans_le ht.1).ne') W V' hL T.slice_one
  have hIcc : ∀ t ∈ Icc b 1, t ∈ Icc (0 : ℝ) 1 := fun t ht => ⟨hb0.le.trans ht.1, ht.2⟩
  refine ⟨T, b, L, W, M, hiso, hb0, hb1, hL, ?_, hM, fun k => ?_, fun k => ?_⟩
  · exact (show (_ ∧ _) ∧ T.IsCirclePiece 0 b V W from ⟨⟨T.slice_zero, hL⟩, .inl ⟨T.slice_zero, hL⟩,
      c, r, hhandle, fun i s => hT.missed _ (mem_iUnion.2 ⟨i, s, rfl⟩), hag, hlast⟩)
  · exact (hM.crossingPoint_eq_of_rest V
      (fun t ht x hx hxd => (hT.outside t (hIcc t ht) x hxd).1 hx)
      (fun t _ x y hx hy => hT.eq_of_shadow_eq hx hy) k).trans (hcr k)
  · refine (hM.range_freeCircle_eq_of_rest hL T.slice_one hT.missed
      (fun t ht x hxd => hT.outside t (hIcc t ht) x hxd) (.inl ?_)).trans (hci k)
    obtain ⟨s, hs⟩ := (hci k).superset (mem_range_self (f := L₀.curve (V.freeCircle k).1) 0)
    exact ⟨s, by simp only [Link.shadow, hs]; exact hT.missed _ (mem_iUnion.2 ⟨_, 0, rfl⟩)⟩

/-- A cobordism of the shape of a death is isotopic to one that has a movie of a relabelling and a
death, the relabelling keeping the crossings and the circles at their places. -/
theorem IsCircleShape.exists_death (hS : S.IsCircleShape L₁.image c r h τ (-1) ρ)
    (hup : IsCircleShape.IsUprightAtEnds S c r) (V : D'.Drawing L₀) (V' : D.Drawing L₁) :
    ∃ (T : LinkCobordism L₀ L₁) (a : ℝ) (L : Link) (W : D.addCircle.Drawing L)
      (M : D'.Relabelling D.addCircle),
      S.IsIsotopicRelBoundary T ∧ 0 < a ∧ a < 1 ∧ T.IsSliceAt a L ∧
      (MovieStep.relabel M).IsSweptOut T 0 a V W ∧ (MovieStep.death D).IsSweptOut T a 1 W V' ∧
      (∀ k : Fin D'.numCrossings, V'.crossingPoint (M.crossing k) = V.crossingPoint k) ∧
      ∀ k : Fin D.numFreeCircles,
        range (L₀.curve (V.freeCircle (M.circle.symm (k.castSucc :
          Fin (D.numFreeCircles + 1)))).1) = range (L₁.curve (V'.freeCircle k).1) := by
  obtain ⟨T, ρ', hiso, hT, hnd, hone⟩ := hS.exists_regular hup
  obtain ⟨hτ0, hτ1⟩ := hT.time_mem
  have hgen : ∀ t ∈ Icc (0 : ℝ) 1, t ≠ τ → T.IsGenericOver t univ := fun t ht hne =>
    hT.isGenericOver V'.generic hone ht hne
  obtain ⟨δ, hδ, hnear⟩ := T.exists_planarIsotopyPiece_near (left_mem_Icc.2 zero_le_one)
    (hgen 0 (left_mem_Icc.2 zero_le_one) hτ0.ne)
  obtain ⟨a, ha0, haτ, haδ⟩ : ∃ a, 0 < a ∧ a < τ ∧ a ≤ δ :=
    ⟨min (τ / 2) δ, lt_min (half_pos hτ0) hδ, (min_le_left _ _).trans_lt (half_lt_self hτ0),
      min_le_right _ _⟩
  have ha1 : a < 1 := haτ.trans hτ1
  have hsub : Icc a (1 : ℝ) ⊆ Icc 0 1 := Icc_subset_Icc_left ha0.le
  obtain ⟨L, W, hL, hag, hlast, hcr, hci⟩ := hT.exists_drawing hone ha1 hsub
    (right_mem_Icc.2 ha1.le) (left_mem_Icc.2 ha1.le) (by linarith) T.slice_one V'
  have hhandle := hT.isHandlePiece hnd hone hsub (d := a) (by linarith) ⟨haτ.le, hτ1.le⟩
    (left_mem_Icc.2 ha1.le)
    fun t ht hs => ⟨fun h => by linarith [h.1], fun h => ⟨by linarith, ht.2⟩⟩
  obtain ⟨M, hM⟩ := hnear 0 a ha0
    (fun t ht => ⟨⟨by linarith [ht.1], by linarith [ht.2]⟩, ht.1, ht.2.trans ha1.le⟩)
    (fun t ht => hgen t ⟨ht.1, ht.2.trans ha1.le⟩ (ht.2.trans_lt haτ).ne) V W T.slice_zero hL
  have hIcc : ∀ t ∈ Icc (0 : ℝ) a, t ∈ Icc (0 : ℝ) 1 := fun t ht => ⟨ht.1, ht.2.trans ha1.le⟩
  refine ⟨T, a, L, W, M, hiso, ha0, ha1, hL, hM, ?_, fun k => ?_, fun k => ?_⟩
  · exact (show (_ ∧ _) ∧ T.IsCirclePiece a 1 V' W from ⟨⟨hL, T.slice_one⟩, .inr ⟨hL, T.slice_one⟩,
      c, r, hhandle, fun i s => hT.missed _ (mem_iUnion.2 ⟨i, s, rfl⟩), hag, hlast⟩)
  · exact (hcr (M.crossing k)).symm.trans (hM.crossingPoint_eq_of_rest V'
      (fun t ht x hx hxd => (hT.outside t (hIcc t ht) x hxd).1 hx)
      (fun t _ x y hx hy => hT.eq_of_shadow_eq hx hy) k)
  · set j := M.circle.symm (k.castSucc : Fin (D.numFreeCircles + 1))
    have hj : M.circle j = (k.castSucc : Fin (D.numFreeCircles + 1)) := M.circle.apply_symm_apply _
    refine (hM.range_freeCircle_eq_of_rest (k := j) T.slice_zero hL hT.missed
      (fun t ht x hxd => hT.outside t (hIcc t ht) x hxd) (.inr ?_)).symm.trans
          (by rw [hj]; exact hci k)
    obtain ⟨s, hs⟩ := (hci k).superset (mem_range_self (f := L₁.curve (V'.freeCircle k).1) 0)
    refine ⟨s, ?_⟩
    rw [hj]
    simp only [Link.shadow, hs]
    exact hT.missed _ (mem_iUnion.2 ⟨_, 0, rfl⟩)

end LinkCobordism

end Canon
