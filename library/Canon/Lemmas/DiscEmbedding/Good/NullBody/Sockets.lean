/-
Pushed sockets of the root of a capped body and its coordinates.
-/
import Canon.Lemmas.DiscEmbedding.Good.CopyBody.Coords
import Canon.Lemmas.DiscEmbedding.Good.CopyPlan
import Canon.Lemmas.DiscEmbedding.Grope.DualToriCircles
import Canon.Lemmas.DiscEmbedding.Grope.StoreyCollar

/-!
# Pushed sockets

In the coordinates of the root of a capped body the line of half `h` of a torus, pushed by a
fibre vector, is the socket `!h` pushed by the conjugate vector, turned by a half turn for
`h = true`.  When one push of a framed circle dies off a set which meets a thin tube round it in
its core alone, inside an open set containing the circle and the segment to this push, all small
pushes die there.

## Main results

* `DiscEmbedding.CappedBody.Radii.rootMap_rootTorus_eq_socket`: the coordinates.
* `DiscEmbedding.CappedBody.Radii.exists_isNullIn_socket`: null root lines give null pushes.
* `DiscEmbedding.IsTube.eventually_isNullIn_push`: one null push gives all small ones.
-/

open Set Metric Function Filter Complex Topology ComplexConjugate
open scoped Manifold ContDiff

noncomputable section

namespace DiscEmbedding

variable {EM : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM]
  {HM : Type*} [TopologicalSpace HM] {J : ModelWithCorners ℝ EM HM}
  {M : Type*} [TopologicalSpace M] [ChartedSpace HM M]

namespace CappedBody.Radii

variable {κ : Type} {B : CappedBody J M κ} {R : B.Radii} {δ : ℝ}

/-- **The coordinates of the root along the curve of half `h` are those of the socket `!h`**,
with the fibre conjugated, and turned by a half turn for `h = true`. -/
theorem rootMap_rootTorus_eq_socket (hs : R.IsSmall δ) (pq : B.Pair) (h : Bool) {z : ℂ}
    (hz : |acrossCoord h z| < 1 / 4) {w : ℂ} (hw : squareNorm w ≤ δ) :
    R.rootMap (R.rootTorus pq z, w) = B.root.socket (!h) pq
      (⟨alongCoord h z, (if h then -1 else 1) * offInv (acrossCoord h z)⟩,
        (if h then -1 else 1) * conj w) := by
  have hn : z ∈ nearCurves (1 / 4) := by
    cases h
    exacts [Or.inr hz, Or.inl hz]
  rw [rootMap_rootTorus hs pq hn hw, B.root.socket_offInv pq h hz]
  refine congrArg _ (Prod.ext rfl ?_)
  cases h <;> exact Complex.ext (by simp [negRe_re]) (by simp [negRe_im])

/-- The same over the curve itself. -/
theorem rootMap_rootTorus_line (hs : R.IsSmall δ) (pq : B.Pair) (h : Bool) (y : ℝ) {w : ℂ}
    (hw : squareNorm w ≤ δ) :
    R.rootMap (R.rootTorus pq (torusPoint h y 0), w) =
      B.root.socket (!h) pq ((y : ℂ), (if h then -1 else 1) * conj w) := by
  rw [rootMap_rootTorus_eq_socket hs pq h (by rw [acrossCoord_torusPoint]; norm_num) hw,
    alongCoord_torusPoint, acrossCoord_torusPoint, offInv_zero, mul_zero]
  rfl

/-- **Null root lines give null pushes of the sockets.** When every loop in `T` which reads the
line of half `h` of a torus at the diagonal offset `t` is null-homotopic, the socket `!h` dies in
`T` at a push `w`, and the segment of pushes up to `w` is the diagonal one up to `t`. -/
theorem exists_isNullIn_socket (hs : R.IsSmall δ) (pq : B.Pair) (h : Bool) {t : ℝ}
    (ht : t ∈ Ioc 0 δ) {T : Set M}
    (hmem : ∀ y, R.rootMap (R.rootTorus pq (torusPoint h y 0), diagPoint t) ∈ T)
    (hnull : ∀ γ : C(Circle, T), (∀ y : ℝ, (γ (Circle.exp (2 * Real.pi * y)) : M) =
      R.rootMap (R.rootTorus pq (torusPoint h y 0), diagPoint t)) → γ.Nullhomotopic) :
    ∃ w : ℂ, w ≠ 0 ∧ ‖w‖ ≤ 2 * t ∧ IsNullIn T (B.root.socket (!h) pq) 0 1 w ∧
      ∀ y : ℝ, ∀ r ∈ Icc (0 : ℝ) 1, B.root.socket (!h) pq ((y : ℂ), (r : ℂ) * w) =
        R.rootMap (R.rootTorus pq (torusPoint h y 0), diagPoint (r * t)) := by
  set w : ℂ := (if h then -1 else 1) * conj (diagPoint t) with hw
  have heq : ∀ y : ℝ, ∀ r ∈ Icc (0 : ℝ) 1,
      B.root.socket (!h) pq ((y : ℂ), (r : ℂ) * w) =
        R.rootMap (R.rootTorus pq (torusPoint h y 0), diagPoint (r * t)) := fun y r hr => by
    rw [rootMap_rootTorus_line hs pq h y (by
      rw [squareNorm_diagPoint (mul_nonneg hr.1 ht.1.le)]; nlinarith [hr.2, ht.1, ht.2])]
    refine congrArg _ (Prod.ext rfl ?_)
    show _ * w = _
    rw [hw, show diagPoint (r * t) = (r : ℂ) * diagPoint t from
      Complex.ext (by simp [diagPoint]) (by simp [diagPoint]), map_mul, conj_ofReal]
    ring
  have hnorm : ‖w‖ = ‖diagPoint t‖ := by cases h <;> simp [hw]
  refine ⟨w, ?_, ?_, ?_, heq⟩
  · refine norm_ne_zero_iff.1 (hnorm ▸ norm_ne_zero_iff.2 fun h0 => ?_)
    exact ht.1.ne' (congrArg Complex.re h0)
  · rw [hnorm]
    exact (norm_le_two_mul_squareNorm _).trans_eq (by rw [squareNorm_diagPoint ht.1.le])
  · set C := B.root.socket (!h) pq
    have hC : IsTube J circlePeriods C := B.root.isTube_socket _ _
    have h1 : ∀ y : ℝ, C ((y : ℂ), w) =
        R.rootMap (R.rootTorus pq (torusPoint h y 0), diagPoint t) := fun y => by
      simpa using heq y 1 ⟨zero_le_one, le_rfl⟩
    obtain ⟨p, hp⟩ := FundamentalGroup.exists_circleMap
      (x := (⟨C (0, w), by simpa using (h1 0) ▸ hmem 0⟩ : T))
      ⟨⟨fun s => ⟨C (((s : ℝ) : ℂ), w), h1 s ▸ hmem s⟩, Continuous.subtype_mk
        (hC.contMDiff.continuous.comp (by fun_prop)) _⟩, Subtype.ext (by simp),
        Subtype.ext (by simpa using hC.apply_add (mem_circlePeriods.2 ⟨1, rfl⟩) 0 w)⟩
    have hp' : ∀ s : ℝ, (p (Circle.exp (2 * Real.pi * s)) : M) = C ((s : ℂ), w) := fun s => by
      have he : Circle.exp (2 * Real.pi * s) = Circle.exp (2 * Real.pi * Int.fract s) := by
        rw [Circle.exp_eq_exp]
        exact ⟨⌊s⌋, by rw [Int.fract]; ring⟩
      have hfr := hp ⟨Int.fract s, Int.fract_nonneg s, (Int.fract_lt_one s).le⟩
      rw [he, hfr]
      show C (((Int.fract s : ℝ) : ℂ), w) = C ((s : ℂ), w)
      conv_rhs => rw [show (s : ℂ) = ((Int.fract s : ℝ) : ℂ) + (⌊s⌋ : ℂ) by
        rw [← ofReal_intCast, ← ofReal_add, Int.fract_add_floor]]
      exact (hC.apply_add (mem_circlePeriods.2 ⟨⌊s⌋, rfl⟩) _ w).symm
    exact ⟨p, fun s => by rw [hp', zero_add, mul_one],
      hnull p fun y => (hp' y).trans (h1 y)⟩

end CappedBody.Radii

/-- **One null push gives all small ones.** The core of the framed circle `C` lies in the open
`U`, the segment to the push `w₀` in `U` off `G₀`, and near the core `G₀` has fibre coordinate
zero. If the push by `w₀` dies in `U ∖ G₀`, so does every small push. -/
theorem IsTube.eventually_isNullIn_push {C : ℂ × ℂ → M} (hC : IsTube J circlePeriods C)
    {U G₀ : Set M} (hU : IsOpen U) (hcore : ∀ t : ℝ, C ((t : ℂ), 0) ∈ U)
    (hflat : ∃ δ > (0 : ℝ), ∀ z w : ℂ, |z.im| < δ → ‖w‖ < δ → C (z, w) ∈ G₀ → w = 0)
    {w₀ : ℂ} (hw₀ : w₀ ≠ 0) (hseg : ∀ t : ℝ, ∀ r ∈ Ioc (0 : ℝ) 1,
      C ((t : ℂ), (r : ℂ) * w₀) ∈ U \ G₀)
    (hnull : IsNullIn (U \ G₀) C 0 1 w₀) :
    ∀ᶠ w in 𝓝[≠] (0 : ℂ), IsNullIn (U \ G₀) C 0 1 w := by
  obtain ⟨δ₁, hδ₁, hin⟩ := hC.exists_forall_of_eventually (Q := fun y _ _ => y ∈ U) fun s =>
    (hC.contMDiff.continuous.continuousAt (x := ((s : ℂ), 0))).eventually_mem
      (hU.mem_nhds (hcore s))
  obtain ⟨δ₂, hδ₂, hflat⟩ := hflat
  set δ := min δ₁ δ₂
  have hδ : 0 < δ := lt_min hδ₁ hδ₂
  have hsmall : ∀ (x : ℝ) (v : ℂ), v ≠ 0 → ‖v‖ < δ → C ((x : ℂ), v) ∈ U \ G₀ := fun x v h0 hv =>
    ⟨hin x v (by simpa using hδ₁) (hv.trans_le (min_le_left _ _)),
      fun hm => h0 (hflat x v (by simpa using hδ₂) (hv.trans_le (min_le_right _ _)) hm)⟩
  have slide : ∀ g : ℝ → ℂ, ContinuousOn g (Icc 0 1) →
      (∀ s ∈ Icc (0 : ℝ) 1, ∀ x : ℝ, C ((x : ℂ), g s) ∈ U \ G₀) →
      IsNullIn (U \ G₀) C 0 1 (g 0) → IsNullIn (U \ G₀) C 0 1 (g 1) := fun g hg hm hn => by
    refine hn.of_homotopy (fun q => C ((q.2 : ℂ), g q.1))
      (hC.contMDiff.continuous.comp_continuousOn
        (ContinuousOn.prodMk (by fun_prop) (hg.comp continuousOn_fst fun q hq => hq.1)))
      (fun s hs x => hm s hs x) (fun s _ x => ?_) (fun x => by simp) fun x => by simp
    have := hC.apply_add (mem_circlePeriods.2 ⟨1, rfl⟩) (x : ℂ) (g s)
    simpa using this
  -- down the segment
  set r₀ : ℝ := min 1 (δ / (2 * ‖w₀‖)) with hr₀def
  have hn0 : 0 < ‖w₀‖ := norm_pos_iff.2 hw₀
  have hr₀ : r₀ ∈ Ioc (0 : ℝ) 1 := ⟨lt_min zero_lt_one (by positivity), min_le_left _ _⟩
  set a : ℂ := (r₀ : ℂ) * w₀ with hadef
  have ha : ‖a‖ < δ := by
    rw [hadef, norm_mul, norm_real, Real.norm_of_nonneg hr₀.1.le]
    have h1 : r₀ * ‖w₀‖ ≤ δ / (2 * ‖w₀‖) * ‖w₀‖ :=
      mul_le_mul_of_nonneg_right (min_le_right _ _) hn0.le
    rw [show δ / (2 * ‖w₀‖) * ‖w₀‖ = δ / 2 by field_simp] at h1
    linarith
  have hadie : IsNullIn (U \ G₀) C 0 1 a := by
    have := slide (fun s => (((1 - s) + s * r₀ : ℝ) : ℂ) * w₀) (by fun_prop)
      (fun s hs x => hseg x _ ⟨?_, ?_⟩) (by simpa using hnull)
    · simpa [hadef] using this
    · nlinarith [hs.1, hs.2, hr₀.1, hr₀.2]
    · nlinarith [hs.1, hs.2, hr₀.1, hr₀.2]
  -- round the punctured disc
  have hev : ∀ᶠ w in 𝓝[≠] (0 : ℂ), ‖w‖ < δ ∧ w ≠ 0 :=
    ((continuous_norm.tendsto' (0 : ℂ) 0 norm_zero).eventually (gt_mem_nhds hδ)).filter_mono
      nhdsWithin_le_nhds |>.and eventually_mem_nhdsWithin
  refine hev.mono fun w ⟨hw, hw0⟩ => ?_
  have ha0 : a ≠ 0 := mul_ne_zero (ofReal_ne_zero.2 hr₀.1.ne') hw₀
  have := slide (fun s => Complex.exp (((1 - s : ℝ) : ℂ) * log a + (s : ℂ) * log w)) (by fun_prop)
    (fun s hs x => hsmall x _ (exp_ne_zero _) ?_) (by simpa [exp_log ha0] using hadie)
  · simpa [exp_log hw0] using this
  · rw [norm_exp, add_re, re_ofReal_mul, re_ofReal_mul, log_re, log_re]
    have hmax : max ‖a‖ ‖w‖ < δ := max_lt ha hw
    have h1 := Real.log_le_log (norm_pos_iff.2 ha0) (le_max_left ‖a‖ ‖w‖)
    have h2 := Real.log_le_log (norm_pos_iff.2 hw0) (le_max_right ‖a‖ ‖w‖)
    have hpos : 0 < max ‖a‖ ‖w‖ := lt_max_of_lt_left (norm_pos_iff.2 ha0)
    calc Real.exp ((1 - s) * Real.log ‖a‖ + s * Real.log ‖w‖)
        ≤ Real.exp (Real.log (max ‖a‖ ‖w‖)) :=
          Real.exp_le_exp.2 (by nlinarith [hs.1, hs.2])
      _ = max ‖a‖ ‖w‖ := Real.exp_log hpos
      _ < δ := hmax

/-- All small pushes along one direction die. -/
theorem eventually_isNullIn_mul {C : ℂ × ℂ → M} {Y : Set M}
    (h : ∀ᶠ w in 𝓝[≠] (0 : ℂ), IsNullIn Y C 0 1 w) {d : ℂ} (hd : d ≠ 0) :
    ∀ᶠ η : ℝ in 𝓝[≠] 0, IsNullIn Y C 0 1 ((η : ℂ) * d) :=
  (tendsto_nhdsWithin_iff.2
    ⟨((by fun_prop : Continuous fun η : ℝ => (η : ℂ) * d).tendsto' 0 0 (by simp)).mono_left
      nhdsWithin_le_nhds,
      eventually_mem_nhdsWithin.mono fun η hη => mul_ne_zero (ofReal_ne_zero.2 hη) hd⟩).eventually h

end DiscEmbedding
