/-
A band of a circle to cut along, crossed by one arc between its two edges.
-/
import Canon.Lemmas.DefectTQFT.FRS.Factorisation.CircleBand
import Canon.Lemmas.DefectTQFT.FRS.Net.StraightDisc
import Canon.Lemmas.DefectTQFT.Manifold.InjOnPart
import Mathlib.Analysis.Normed.Module.Ball.Homeomorph

/-!
# The arc across a band

The band `|a| ≤ 1` of a collar of a circle is crossed by the arc over `φ = crossingAngle a`.  A set
which near a point of the arc consists of the arc is straight there; where it also holds the edge
of the band it has three rays at the end of the arc.  The band less the arc is a plane.

## Main definitions

* `DefectTQFT.FRS.arcPoint f r a`: the point of the arc at the height `a`.
* `DefectTQFT.FRS.bandArc f r`: the arc, edge to edge.

## Main results

* `DefectTQFT.FRS.IsCircleCollar.exists_straight_bandArc`,
  `DefectTQFT.FRS.IsCircleCollar.exists_star_bandArc_end`: the stars.
* `DefectTQFT.FRS.IsCircleCollar.nonempty_homeomorph_bandFace`: the face in the band.
-/

open CategoryTheory Set Metric Real
open scoped Manifold ContDiff Topology

noncomputable section

universe w v u

namespace DefectTQFT.FRS

open Net (Plane Disc IsStar)

/-- The point of the arc across the band at the height `a`. -/
def arcPoint {α : Type*} (f : ℝ × ℝ × ℝ → α) (r a : ℝ) : α :=
  bandMap f r (crossingAngle a, a)

/-- The arc across the band, from edge to edge. -/
def bandArc {α : Type*} (f : ℝ × ℝ × ℝ → α) (r : ℝ) : Set α :=
  arcPoint f r '' Icc (-1) 1

variable {k : Type w} [Semiring k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [BraidedCategory C]
  {A : C} [MonObj A] {X : WorldSheet k A} {f : ℝ × ℝ × ℝ → X.carrier} {ε r : ℝ}

namespace IsCircleCollar

theorem mul_abs_lt (hr : 0 < r) (hr3 : r * 3 < 2 * ε) {a : ℝ} (ha : |a| ≤ 3) :
    r * |a| < 2 * ε :=
  (mul_le_mul_of_nonneg_left ha hr.le).trans_lt hr3

theorem contMDiffAt_arcPoint (hf : IsCircleCollar X f ε) (hr : 0 < r) (hr3 : r * 3 < 2 * ε)
    {a : ℝ} (ha : |a| ≤ 3) : ContMDiffAt 𝓘(ℝ, ℝ) (𝓡∂ 2) ∞ (arcPoint f r) a :=
  (hf.contMDiffAt_bandMap (q := (crossingAngle a, a)) hr (mul_abs_lt hr hr3 ha)).comp
    (f := fun s => (crossingAngle s, s)) a
    (contDiff_crossingAngle.prodMk contDiff_id).contMDiff.contMDiffAt

/-- The arc passes each height once. -/
theorem arcPoint_injOn (hf : IsCircleCollar X f ε) (hr : 0 < r) (hr3 : r * 3 < 2 * ε) :
    InjOn (arcPoint f r) (Icc (-3) 3) := fun a ha b hb e =>
  ((hf.bandMap_eq_iff (q := (crossingAngle a, a)) (q' := (crossingAngle b, b)) hr
    (mul_abs_lt hr hr3 (abs_le.2 ha)) (mul_abs_lt hr hr3 (abs_le.2 hb))).1 e).1

theorem isCompact_bandArc (hf : IsCircleCollar X f ε) (hr : 0 < r) (hr3 : r * 3 < 2 * ε) :
    IsCompact (bandArc f r) :=
  isCompact_Icc.image_of_continuousOn fun _ ha =>
    (hf.contMDiffAt_arcPoint hr hr3 ((abs_le.2 ha).trans (by norm_num))
      ).continuousAt.continuousWithinAt

/-- A point of the band is on the arc exactly when it has its angle. -/
theorem bandMap_mem_bandArc_iff (hf : IsCircleCollar X f ε) (hr : 0 < r) (hr3 : r * 3 < 2 * ε)
    {q : ℝ × ℝ} (hq : |q.2| ≤ 3) :
    bandMap f r q ∈ bandArc f r ↔
      |q.2| ≤ 1 ∧ cos q.1 = cos (crossingAngle q.2) ∧ sin q.1 = sin (crossingAngle q.2) := by
  constructor
  · rintro ⟨a, ha, e⟩
    have ha' := abs_le.2 ha
    obtain ⟨h1, h2, h3⟩ := (hf.bandMap_eq_iff (q := (crossingAngle a, a)) hr
      (mul_abs_lt hr hr3 (ha'.trans (by norm_num))) (mul_abs_lt hr hr3 hq)).1 e
    simp only at h1 h2 h3
    rw [← h1]
    exact ⟨ha', h2.symm, h3.symm⟩
  · rintro ⟨h1, h2, h3⟩
    exact ⟨q.2, abs_le.1 h1, (hf.bandMap_eq_iff (q := (crossingAngle q.2, q.2)) hr
      (mul_abs_lt hr hr3 hq)
      (mul_abs_lt hr hr3 hq)).2 ⟨rfl, h2.symm, h3.symm⟩⟩

/-- The velocity of the arc does not vanish. -/
theorem mfderiv_arcPoint_ne_zero (hf : IsCircleCollar X f ε) (hr : 0 < r) (hr3 : r * 3 < 2 * ε)
    {a : ℝ} (ha : |a| ≤ 3) : mfderiv 𝓘(ℝ, ℝ) (𝓡∂ 2) (arcPoint f r) a (1 : ℝ) ≠ 0 := by
  have hq : r * |(crossingAngle a, a).2| < 2 * ε := mul_abs_lt hr hr3 ha
  have hloc := hf.isLocalDiffeomorphAt_bandMap hr hq
  have hc : HasDerivAt (fun s => (crossingAngle s, s)) (deriv crossingAngle a, (1 : ℝ)) a :=
    ((contDiff_crossingAngle.differentiable (by simp)) a).hasDerivAt.prodMk (hasDerivAt_id a)
  intro h
  have hd := ((hloc.mdifferentiableAt (by simp)).hasMFDerivAt.comp
    (f := fun s => (crossingAngle s, s)) a hc.hasFDerivAt.hasMFDerivAt).mfderiv
  have h' : mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2) (bandMap f r) (crossingAngle a, a)
      (deriv crossingAngle a, (1 : ℝ)) = 0 := by
    refine Eq.trans ?_ h
    refine Eq.trans ?_ (congrArg (fun L : ℝ →L[ℝ] _ => L 1) hd).symm
    exact (congrArg (mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2) (bandMap f r) (crossingAngle a, a))
      (one_smul ℝ (deriv crossingAngle a, (1 : ℝ)))).symm
  have h0 := (hloc.mfderivToContinuousLinearEquiv (by simp)).injective
    (Eq.trans h' (map_zero _).symm)
  exact one_ne_zero (congrArg Prod.snd h0)

/-- **Inside the band the arc is straight.** -/
theorem exists_straight_bandArc (hf : IsCircleCollar X f ε) (hr : 0 < r) (hr3 : r * 3 < 2 * ε)
    {G : Set X.carrier} {a : ℝ} (ha : |a| < 1)
    (hG : ∀ᶠ y in 𝓝 (arcPoint f r a), y ∈ G ↔ y ∈ bandArc f r) :
    ∃ (W : Disc X.carrier) (t : ℝ), W.centrePt = arcPoint f r a ∧
      IsStar G W ![fun _ => t, fun _ => t + π] := by
  have ha3 : |a| ≤ 3 := by linarith
  have hab := abs_lt.1 ha
  have hm : ∀ᶠ s in 𝓝 a, s ∈ Ioo (-1 : ℝ) 1 := Ioo_mem_nhds hab.1 hab.2
  refine Net.exists_straight_of_curve (hf.bandMap_mem_interior hr (mul_abs_lt hr hr3 ha3))
    (hm.mono fun s hs => hf.contMDiffAt_arcPoint hr hr3
      ((abs_le.2 (Ioo_subset_Icc_self hs)).trans (by norm_num)))
    (hf.mfderiv_arcPoint_ne_zero hr hr3 ha3) ?_ fun J hJ => ?_
  · filter_upwards [hm, (hf.contMDiffAt_arcPoint hr hr3 ha3).continuousAt.eventually hG]
      with s hs hGs
    exact hGs.2 (mem_image_of_mem _ (Ioo_subset_Icc_self hs))
  · obtain ⟨O, hOJ, hO, haO⟩ := _root_.mem_nhds_iff.1 hJ
    have hcl : IsClosed (arcPoint f r '' (Icc (-1) 1 \ O)) :=
      ((isCompact_Icc.diff hO).image_of_continuousOn fun s hs =>
        (hf.contMDiffAt_arcPoint hr hr3 ((abs_le.2 hs.1).trans (by norm_num))
          ).continuousAt.continuousWithinAt).isClosed
    have hna : arcPoint f r a ∉ arcPoint f r '' (Icc (-1) 1 \ O) := by
      rintro ⟨s, ⟨hs, hsO⟩, e⟩
      exact hsO (hf.arcPoint_injOn hr hr3 ⟨by linarith [hs.1], by linarith [hs.2]⟩
        ⟨by linarith, by linarith⟩ e ▸ haO)
    filter_upwards [hG, hcl.isOpen_compl.mem_nhds hna] with y hy hyn hyG
    obtain ⟨s, hs, rfl⟩ := hy.1 hyG
    exact ⟨s, hOJ (by_contra fun h => hyn (mem_image_of_mem _ ⟨hs, h⟩)), rfl⟩

/-- **At an end of the arc on an edge of the band there are three rays.** -/
theorem exists_star_bandArc_end (hf : IsCircleCollar X f ε) (hr : 0 < r) (hr3 : r * 3 < 2 * ε)
    {G : Set X.carrier} {s : ℝ} (hs : s = 1 ∨ s = -1)
    (hG : ∀ᶠ y in 𝓝 (arcPoint f r s), y ∈ G ↔
      y ∈ bandArc f r ∨ y ∈ bandMap f r '' {q | q.2 = s}) :
    ∃ (W : Disc X.carrier) (θ : Fin 3 → ℝ → ℝ), W.centrePt = arcPoint f r s ∧
      IsStar G W θ := by
  have hs1 : |s| = 1 := by rcases hs with rfl | rfl <;> simp
  set c : Plane := EuclideanSpace.single 0 2 with hc
  set Gm : Plane → X.carrier := fun z => bandMap f r (crossingAngle s + z 0, s + z 1) with hGm
  have hw : ∀ {z : Plane}, z ∈ ball (0 : Plane) (1 / 2) → |z 0| < 1 / 2 ∧ |z 1| < 1 / 2 :=
    fun {z} hz => ⟨(PiLp.norm_apply_le (p := 2) z 0).trans_lt (mem_ball_zero_iff.1 hz),
      (PiLp.norm_apply_le (p := 2) z 1).trans_lt (mem_ball_zero_iff.1 hz)⟩
  have hb : ∀ {z : Plane}, z ∈ ball (0 : Plane) (1 / 2) → |s + z 1| ≤ 3 := fun hz =>
    (abs_add_le _ _).trans (by linarith [(hw hz).2])
  have hlin : ∀ z : Plane, IsLocalDiffeomorphAt 𝓘(ℝ, Plane) 𝓘(ℝ, ℝ × ℝ) ∞
      (fun z : Plane => (crossingAngle s + z 0, s + z 1)) z := fun z => by
    let e : Plane ≃ₘ^∞⟮𝓘(ℝ, Plane), 𝓘(ℝ, ℝ × ℝ)⟯ (ℝ × ℝ) :=
      { toFun := fun z => (crossingAngle s + z 0, s + z 1)
        invFun := fun q => !₂[q.1 - crossingAngle s, q.2 - s]
        left_inv := fun z => by ext i; fin_cases i <;> simp
        right_inv := fun q => by ext <;> simp
        contMDiff_toFun := ((contDiff_const.add (by fun_prop)).prodMk
          (contDiff_const.add (by fun_prop))).contMDiff
        contMDiff_invFun := ((contDiff_piLp 2).2 fun i => by
          fin_cases i <;> simp <;> fun_prop).contMDiff }
    exact e.isLocalDiffeomorph z
  have hloc : ∀ z ∈ ball (0 : Plane) (1 / 2), IsLocalDiffeomorphAt 𝓘(ℝ, Plane) (𝓡∂ 2) ∞ Gm z :=
    fun z hz => IsLocalDiffeomorphAt.comp _ _ (hlin z)
      (hf.isLocalDiffeomorphAt_bandMap hr (mul_abs_lt hr hr3 (hb hz)))
  have hper : ∀ {x y : ℝ}, |x| < π → |y| < π → cos (crossingAngle s + x) = cos (crossingAngle s + y)
      → sin (crossingAngle s + x) = sin (crossingAngle s + y) → x = y := by
    intro x y hx hy h1 h2
    have h : cos (x - y) = 1 := by
      rw [show x - y = (crossingAngle s + x) - (crossingAngle s + y) by ring, cos_sub, h1, h2]
      linarith [cos_sq_add_sin_sq (crossingAngle s + y)]
    obtain ⟨hx1, hx2⟩ := abs_lt.1 hx
    obtain ⟨hy1, hy2⟩ := abs_lt.1 hy
    linarith [(cos_eq_one_iff_of_lt_of_lt (x := x - y) (by linarith) (by linarith)).1 h]
  have hπ := pi_gt_three
  have hinj : InjOn Gm (ball 0 (1 / 2)) := fun z hz z' hz' e => by
    obtain ⟨h1, h2, h3⟩ := (hf.bandMap_eq_iff hr (mul_abs_lt hr hr3 (hb hz))
      (mul_abs_lt hr hr3 (hb hz'))).1 e
    have h0 : z 0 = z' 0 := hper (by linarith [(hw hz).1]) (by linarith [(hw hz').1]) h2 h3
    ext i
    fin_cases i
    exacts [h0, add_left_cancel h1]
  obtain ⟨χ, hχ, hsrc, hχe⟩ := DefectTQFT.exists_planeChart (by norm_num : (1 / 2 : ℝ) ≤ 1)
    hloc hinj
  have hc2 : c 0 = 2 := by simp [hc]
  have hball : ∀ {z : Plane}, z ∈ closedBall c (1 / 4) → z - c ∈ ball (0 : Plane) (1 / 2) :=
    fun {z} hz => by
      rw [mem_ball_zero_iff, ← dist_eq_norm]
      exact lt_of_le_of_lt (mem_closedBall.1 hz) (by norm_num)
  let D : Disc X.carrier :=
    { chart := χ
      chart_mem := hχ
      centre := c
      centre_mem := show (0 : ℝ) ≤ c 0 by rw [hc2]; norm_num
      radius := 1 / 4
      radius_pos := by norm_num
      subset_target := fun z hz => by
        have h := (χ.extend (𝓡∂ 2)).map_source (x := Gm (z - c)) (by
          rw [χ.extend_source, hsrc]
          exact mem_image_of_mem _ (hball hz.1))
        rwa [hχe _ (hball hz.1), sub_add_cancel] at h
      centred := Or.inr (by rw [hc2]; norm_num) }
  have hcoord : ∀ {z}, z ∈ ball (0 : Plane) (1 / 2) → D.coord (Gm z) = z + c := hχe _
  have hcen : D.centrePt = arcPoint f r s := by
    have h0 : (0 : Plane) ∈ ball (0 : Plane) (1 / 2) := mem_ball_self (by norm_num)
    show D.coord.symm c = _
    rw [show c = D.coord (Gm 0) by rw [hcoord h0, zero_add], D.coord.left_inv]
    · simp [hGm, arcPoint]
    · rw [D.coord_source]
      exact hsrc ▸ mem_image_of_mem Gm h0
  set v : Fin 3 → Plane := ![!₂[1, 0], !₂[-1, 0], !₂[0, -s]] with hv
  have hvn : ∀ j, v j ≠ 0 := fun j h => by
    have h0 := congrArg (fun z : Plane => z 0) h
    have h1 := congrArg (fun z : Plane => z 1) h
    rcases hs with rfl | rfl <;> fin_cases j <;> simp [hv] at h0 h1
  have hvnorm : ∀ j, ‖v j‖ = 1 := fun j => by
    rcases hs with rfl | rfl <;> fin_cases j <;> simp [hv, EuclideanSpace.norm_eq]
  have hder : ∀ j, ∀ t ∈ Icc (0 : ℝ) (1 / 4),
      derivWithin (fun t : ℝ => c + t • v j) (Icc 0 (1 / 4)) t = v j := fun j t ht => by
    refine HasDerivWithinAt.derivWithin ?_ (uniqueDiffOn_Icc (by norm_num) t ht)
    simpa using (((hasDerivAt_id t).smul_const (v j)).const_add c).hasDerivWithinAt
  have h0m : (0 : ℝ) ∈ Icc (0 : ℝ) (1 / 4) := left_mem_Icc.2 (by norm_num)
  obtain ⟨U, hUn, hU⟩ : ∃ U ∈ 𝓝 D.centrePt, ∀ y ∈ U,
      y ∈ G ↔ y ∈ bandArc f r ∨ y ∈ bandMap f r '' {q | q.2 = s} :=
    ⟨_, hcen.symm ▸ hG, fun y hy => hy⟩
  have hmain : ∀ y ∈ U ∩ D.carrier,
      y ∈ G ↔ ∃ j, ∃ t ∈ Icc (0 : ℝ) (1 / 4), D.coord y = c + t • v j := by
    rintro y ⟨hyU, hys, hyb⟩
    obtain ⟨z, hz, rfl⟩ := (hsrc ▸ hys : y ∈ Gm '' ball 0 (1 / 2))
    have hz4 : ‖z‖ ≤ 1 / 4 := by
      rw [mem_preimage, hcoord hz] at hyb
      simpa [D, mem_closedBall, dist_eq_norm] using hyb
    obtain ⟨hz0, hz1⟩ := hw hz
    have hg : crossingAngle (s + z 1) = crossingAngle s := by
      obtain ⟨h1, h2⟩ := abs_lt.1 hz1
      rcases hs with rfl | rfl
      · rw [crossingAngle_of_ge (by linarith), crossingAngle_of_ge (by norm_num)]
      · rw [crossingAngle_of_le (by linarith), crossingAngle_of_le (by norm_num)]
    rw [hU _ hyU, hcoord hz]
    constructor
    · rintro (h | ⟨q, hq, e⟩)
      · obtain ⟨h1, h2, h3⟩ := (hf.bandMap_mem_bandArc_iff hr hr3 (hb hz)).1 h
        simp only at h1 h2 h3
        rw [hg] at h2 h3
        have hx0 : z 0 = 0 := hper (by linarith) (by simp [pi_pos]) (by simpa using h2)
          (by simpa using h3)
        have hn : ‖z‖ = |z 1| := by
          rw [EuclideanSpace.norm_eq, Fin.sum_univ_two, hx0]
          simp [Real.sqrt_sq_eq_abs]
        refine ⟨2, |z 1|, ⟨abs_nonneg _, hn ▸ hz4⟩, ?_⟩
        obtain ⟨h4, h5⟩ := abs_le.1 h1
        rw [add_comm]
        congr 1
        ext i
        fin_cases i
        · simp [hv, hx0]
        · rcases hs with rfl | rfl
          · simp [hv, abs_of_nonpos (show z 1 ≤ 0 by linarith)]
          · simp [hv, abs_of_nonneg (show 0 ≤ z 1 by linarith)]
      · simp only [mem_ofPred_eq] at hq
        have h := ((hf.bandMap_eq_iff hr (mul_abs_lt hr hr3 (by rw [hq, hs1]; norm_num))
          (mul_abs_lt hr hr3 (hb hz))).1 e).1
        simp only [hq] at h
        have hy1 : z 1 = 0 := by linarith
        have hn : ‖z‖ = |z 0| := by
          rw [EuclideanSpace.norm_eq, Fin.sum_univ_two, hy1]
          simp [Real.sqrt_sq_eq_abs]
        refine ⟨if 0 ≤ z 0 then 0 else 1, |z 0|, ⟨abs_nonneg _, hn ▸ hz4⟩, ?_⟩
        rw [add_comm]
        congr 1
        split_ifs with h0 <;> ext i <;> fin_cases i <;> simp [hv, hy1]
        · exact (abs_of_nonneg h0).symm
        · rw [abs_of_neg (not_le.1 h0)]; ring
    · rintro ⟨j, t, ht, e⟩
      have e' : z = t • v j := add_right_cancel (e.trans (add_comm _ _))
      fin_cases j
      · exact Or.inr ⟨_, show s + z 1 = s by simp [e', hv], rfl⟩
      · exact Or.inr ⟨_, show s + z 1 = s by simp [e', hv], rfl⟩
      · refine Or.inl ((hf.bandMap_mem_bandArc_iff hr hr3 (hb hz)).2 ?_)
        simp only
        rw [hg, show z 0 = 0 by simp [e', hv], add_zero]
        refine ⟨?_, rfl, rfl⟩
        have h1 : z 1 = -(s * t) := by simp [e', hv]; ring
        rw [h1, abs_le]
        rcases hs with rfl | rfl <;> constructor <;> linarith [ht.1, ht.2]
  obtain ⟨θ, r₀, hr₀, hr₀D, -, hstar⟩ := Net.exists_star_of_curves D (n := 3) (w := 1 / 4)
    (γ := fun (j : Fin 3) (t : ℝ) => c + t • v j) (by norm_num) (by norm_num)
    (fun j => by simp [D])
    (fun j => (contDiff_const.add (contDiff_id.smul contDiff_const)).contDiffOn)
    (fun j => by rw [hder j 0 h0m]; exact hvn j)
    (fun j i a ha e => by
      rw [hder j 0 h0m, hder i 0 h0m] at e
      have hn := congrArg norm e
      rw [norm_smul, hvnorm j, hvnorm i, Real.norm_eq_abs, abs_of_pos ha, _root_.mul_one] at hn
      rw [← hn, one_smul] at e
      have h0 := congrArg (fun z : Plane => z 0) e
      fin_cases j <;> fin_cases i <;> simp [hv] at h0 ⊢ <;> norm_num at h0)
    (fun j t ht h => hvn j ((smul_eq_zero.1 (show t • v j = 0 by
      simpa [D] using sub_eq_zero.2 h)).resolve_left ht.1.ne'))
    (fun j t ht => by
      show (0 : ℝ) ≤ (c + t • v j) 0
      fin_cases j <;> simp [hv, hc2] <;> linarith [ht.1, ht.2])
    hUn hmain
  exact ⟨D.shrink r₀ hr₀ hr₀D, θ, hcen, hstar r₀ hr₀ hr₀D le_rfl⟩

/-- **The band less the arc is a plane.** -/
theorem nonempty_homeomorph_bandFace (hf : IsCircleCollar X f ε) (hr : 0 < r)
    (hr3 : r * 3 < 2 * ε) {G : Set X.carrier}
    (hG : ∀ q : ℝ × ℝ, |q.2| < 1 → (bandMap f r q ∈ G ↔ bandMap f r q ∈ bandArc f r))
    (hedge : ∀ q : ℝ × ℝ, |q.2| = 1 → bandMap f r q ∈ G) {q : ℝ × ℝ} (hq : |q.2| < 1)
    (hqG : bandMap f r q ∉ G) :
    Nonempty (connectedComponentIn Gᶜ (bandMap f r q) ≃ₜ ℝ × ℝ) := by
  set Gm : ℝ × ℝ → X.carrier :=
    fun p => bandMap f r (crossingAngle p.2 + π * (1 + p.1), p.2) with hGm
  set S := ball (0 : ℝ × ℝ) 1 with hSdef
  have hS : ∀ {p : ℝ × ℝ}, p ∈ S ↔ |p.1| < 1 ∧ |p.2| < 1 := fun {p} => by
    simp [hSdef, Prod.norm_def]
  have hπ := pi_pos
  have hloc : ∀ p ∈ S, IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2) ∞ Gm p := fun p hp => by
    let e : (ℝ × ℝ) ≃ₘ^∞⟮𝓘(ℝ, ℝ × ℝ), 𝓘(ℝ, ℝ × ℝ)⟯ (ℝ × ℝ) :=
      { toFun := fun p => (crossingAngle p.2 + π * (1 + p.1), p.2)
        invFun := fun q => ((q.1 - crossingAngle q.2) / π - 1, q.2)
        left_inv := fun p => by ext <;> simp [hπ.ne']
        right_inv := fun q => by ext <;> simp; field_simp; ring
        contMDiff_toFun := (((contDiff_crossingAngle.comp contDiff_snd).add
          (contDiff_const.mul (contDiff_const.add contDiff_fst))).prodMk contDiff_snd).contMDiff
        contMDiff_invFun := ((((contDiff_fst.sub
          (contDiff_crossingAngle.comp contDiff_snd)).div_const π).sub contDiff_const).prodMk
            contDiff_snd).contMDiff }
    exact IsLocalDiffeomorphAt.comp _ _ (e.isLocalDiffeomorph p)
      (hf.isLocalDiffeomorphAt_bandMap hr
        (mul_abs_lt hr hr3 (by show |p.2| ≤ 3; linarith [(hS.1 hp).2])))
  have hper : ∀ {g x y : ℝ}, |x - y| < 2 * π → cos (g + x) = cos (g + y) →
      sin (g + x) = sin (g + y) → x = y := by
    intro g x y h h1 h2
    have h' : cos (x - y) = 1 := by
      rw [show x - y = (g + x) - (g + y) by ring, cos_sub, h1, h2]
      linarith [cos_sq_add_sin_sq (g + y)]
    obtain ⟨hl, hu⟩ := abs_lt.1 h
    linarith [(cos_eq_one_iff_of_lt_of_lt (x := x - y) (by linarith) hu).1 h']
  have hinj : InjOn Gm S := fun p hp p' hp' e => by
    obtain ⟨h1, h2, h3⟩ := (hf.bandMap_eq_iff hr
      (mul_abs_lt hr hr3 (by show |p.2| ≤ 3; linarith [(hS.1 hp).2]))
      (mul_abs_lt hr hr3 (by show |p'.2| ≤ 3; linarith [(hS.1 hp').2]))).1 e
    simp only at h1 h2 h3
    rw [← h1] at h2 h3
    obtain ⟨h4, h5⟩ := abs_lt.1 (hS.1 hp).1
    obtain ⟨h6, h7⟩ := abs_lt.1 (hS.1 hp').1
    have h := hper (abs_lt.2 ⟨by nlinarith, by nlinarith⟩) h2 h3
    exact Prod.ext (by simpa [hπ.ne'] using h) h1
  obtain ⟨φ, hsrc, htgt, hφ, -, -⟩ :=
    DefectTQFT.exists_openPartialHomeomorph_of_injOn (isOpen_ball (x := (0 : ℝ × ℝ)) (ε := 1))
      hloc hinj
  have hoff : ∀ p ∈ S, Gm p ∉ G := fun p hp h => by
    obtain ⟨h1, h2⟩ := hS.1 hp
    obtain ⟨-, h3, h4⟩ := (hf.bandMap_mem_bandArc_iff hr hr3
      (show |(crossingAngle p.2 + π * (1 + p.1), p.2).2| ≤ 3 by simp only; linarith)).1
        ((hG (crossingAngle p.2 + π * (1 + p.1), p.2) h2).1 h)
    obtain ⟨h5, h6⟩ := abs_lt.1 h1
    have := hper (g := crossingAngle p.2) (x := π * (1 + p.1)) (y := 0)
      (abs_lt.2 ⟨by nlinarith, by nlinarith⟩) (by simpa using h3) (by simpa using h4)
    rcases mul_eq_zero.1 this with h' | h' <;> linarith
  have hcov : ∀ p : ℝ × ℝ, |p.2| ≤ 1 → bandMap f r p ∈ Gm '' S ∨ bandMap f r p ∈ G := by
    intro p hp
    rcases hp.lt_or_eq with hp | hp
    swap
    · exact Or.inr (hedge p hp)
    set x := (p.1 - crossingAngle p.2) / (2 * π) with hx
    by_cases hfr : Int.fract x = 0
    · refine Or.inr ((hG p hp).2 ((hf.bandMap_mem_bandArc_iff hr hr3 (by linarith)).2
        ⟨hp.le, ?_⟩))
      have e : p.1 = crossingAngle p.2 + (⌊x⌋ : ℝ) * (2 * π) := by
        have h' : x = ⌊x⌋ := by have := Int.floor_add_fract x; rw [hfr] at this; linarith
        rw [← h', hx]
        field_simp
        ring
      rw [e, cos_add_int_mul_two_pi, sin_add_int_mul_two_pi]
      exact ⟨rfl, rfl⟩
    · have h0 := Int.fract_nonneg x
      have h1 := Int.fract_lt_one x
      have h0' : 0 < Int.fract x := lt_of_le_of_ne h0 (Ne.symm hfr)
      refine Or.inl ⟨(2 * Int.fract x - 1, p.2),
        hS.2 ⟨abs_lt.2 ⟨by linarith, by linarith⟩, hp⟩, ?_⟩
      have e : crossingAngle p.2 + π * (1 + (2 * Int.fract x - 1)) =
          p.1 + ((-⌊x⌋ : ℤ) : ℝ) * (2 * π) := by
        rw [Int.fract, hx]
        push_cast
        field_simp
        ring
      simp only [hGm]
      rw [e, bandMap_add_two_pi]
  have hconn : IsPreconnected (Gm '' S) := (convex_ball _ _).isPreconnected.image _
    fun p hp => (hloc p hp).contMDiffAt.continuousAt.continuousWithinAt
  have hxS : bandMap f r q ∈ Gm '' S := (hcov q hq.le).resolve_right hqG
  have hcl : IsClosed (bandSet f r 1) :=
    (hf.isCompact_bandSet hr (by linarith)).isClosed
  have heq : connectedComponentIn Gᶜ (bandMap f r q) = Gm '' S := by
    refine Subset.antisymm ?_ (hconn.subset_connectedComponentIn hxS
      (by rintro _ ⟨p, hp, rfl⟩; exact hoff p hp))
    refine isPreconnected_connectedComponentIn.subset_left_of_subset_union
      (htgt ▸ φ.open_target) hcl.isOpen_compl ?_ (fun y hy => ?_)
      ⟨_, mem_connectedComponentIn hqG, hxS⟩
    · refine disjoint_left.2 ?_
      rintro _ ⟨p, hp, rfl⟩ h
      exact h (bandMap_mem_bandSet f r (hS.1 hp).2.le)
    · by_cases hyb : y ∈ bandSet f r 1
      · obtain ⟨p, ⟨-, hp⟩, rfl⟩ := hyb
        exact Or.inl ((hcov p hp).resolve_right (connectedComponentIn_subset _ _ hy))
      · exact Or.inr hyb
  rw [heq]
  exact ⟨((φ.homeomorphOfImageSubsetSource (s := S) (t := Gm '' S) hsrc.ge
    (by rw [hφ])).symm).trans Homeomorph.unitBall.symm⟩

end IsCircleCollar

end DefectTQFT.FRS

end
