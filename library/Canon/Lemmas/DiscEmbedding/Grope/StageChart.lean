import Canon.Lemmas.DiscEmbedding.Grope.FlatNegligible
import Canon.Lemmas.DiscEmbedding.Grope.HoledDisc
import Canon.Lemmas.DiscEmbedding.Grope.LocalHomeomorph
import Canon.Lemmas.DiscEmbedding.Grope.StageSet
import Canon.Lemmas.DiscEmbedding.Grope.TorusLoops

/-!
# Stages are flat surfaces

A stage is flat at each point off its rim: along the disc and the torus it is a coordinate plane,
and along the two circles at the ends of a tube it is a corner, which a piecewise linear change of
two of the coordinates straightens.  A stage less its rim is connected, so one null-homotopic
meridian on each stage makes all of them negligible.

## Main results

* `DiscEmbedding.TubedDiscs.eventually_mem_stage_kept` and its companions: the stages near the
  points of the five kinds, in the coordinates of the discs and the tori.
* `DiscEmbedding.TubedDiscs.isFlatAt_stage`.
* `DiscEmbedding.TubedDiscs.isPreconnected_stage_diff_rim`.
* `DiscEmbedding.TubedDiscs.isNegligible_iUnion_stage`.
-/

open Set Metric Function Filter Complex Topology
open scoped Manifold ContDiff

noncomputable section

namespace DiscEmbedding

/-- The coordinates `(m + i w, θ + i s)` to `(ρ + i θ, u + i w)` with `m = min ρ u`, `s = ρ - u`:
the corner `min ρ u = 0`, `w = 0` becomes a coordinate plane. -/
def cornerHomeomorph : ℂ × ℂ ≃ₜ ℂ × ℂ where
  toFun p := (⟨p.1.re + max p.2.im 0, p.2.re⟩, ⟨p.1.re + max (-p.2.im) 0, p.1.im⟩)
  invFun q := (⟨min q.1.re q.2.re, q.2.im⟩, ⟨q.1.im, q.1.re - q.2.re⟩)
  left_inv p := by
    refine Prod.ext (Complex.ext ?_ rfl) (Complex.ext rfl ?_) <;>
      rcases le_total p.2.im 0 with h | h <;> simp [h]
  right_inv q := by
    refine Prod.ext (Complex.ext ?_ rfl) (Complex.ext ?_ rfl) <;>
      rcases le_total q.1.re q.2.re with h | h <;> simp [h]
  continuous_toFun := by
    simp only [Complex.mk_eq_add_mul_I]
    fun_prop
  continuous_invFun := by
    simp only [Complex.mk_eq_add_mul_I]
    fun_prop

/-- The coordinates `(ρ + i w, θ + i u)` to `(ρ + i θ, u + i w)`. -/
def middleHomeomorph : ℂ × ℂ ≃ₜ ℂ × ℂ where
  toFun p := (⟨p.1.re, p.2.re⟩, ⟨p.2.im, p.1.im⟩)
  invFun q := (⟨q.1.re, q.2.im⟩, ⟨q.1.im, q.2.re⟩)
  left_inv p := rfl
  right_inv q := rfl
  continuous_toFun := by
    simp only [Complex.mk_eq_add_mul_I]
    fun_prop
  continuous_invFun := by
    simp only [Complex.mk_eq_add_mul_I]
    fun_prop

/-- Logarithmic polar coordinates about `p` based at `p + a`. -/
def polarCoord (p : ℂ) {a : ℂ} (ha : a ≠ 0) : OpenPartialHomeomorph ℂ ℂ :=
  Complex.expOpenPartialHomeomorph.trans
    ((Homeomorph.mulLeft₀ a ha).trans (Homeomorph.addLeft p)).toOpenPartialHomeomorph

theorem polarCoord_apply (p : ℂ) {a : ℂ} (ha : a ≠ 0) (ζ : ℂ) :
    polarCoord p ha ζ = p + a * Complex.exp ζ :=
  rfl

theorem zero_mem_polarCoord_source (p : ℂ) {a : ℂ} (ha : a ≠ 0) :
    (0 : ℂ) ∈ (polarCoord p ha).source := by
  simp [polarCoord, expOpenPartialHomeomorph, Real.pi_pos]

theorem norm_polarCoord_sub (p : ℂ) {a : ℂ} (ha : a ≠ 0) (ζ : ℂ) :
    ‖polarCoord p ha ζ - p‖ = ‖a‖ * Real.exp ζ.re := by
  simp [polarCoord_apply, Complex.norm_exp]

/-- The straightened corner. -/
theorem cornerHomeomorph_fst_eq_zero (q : ℂ × ℂ) :
    q.1 = 0 ↔ (cornerHomeomorph q).2.im = 0 ∧
      ((0 ≤ (cornerHomeomorph q).1.re ∧ (cornerHomeomorph q).2.re = 0) ∨
        ((cornerHomeomorph q).1.re = 0 ∧ 0 ≤ (cornerHomeomorph q).2.re)) := by
  have h : q = cornerHomeomorph.symm (cornerHomeomorph q) :=
    (cornerHomeomorph.symm_apply_apply q).symm
  generalize cornerHomeomorph q = p at h ⊢
  subst h
  rw [Complex.ext_iff]
  show min p.1.re p.2.re = 0 ∧ p.2.im = 0 ↔ _
  rcases le_total p.1.re p.2.re with h | h <;> simp only [min_eq_left, min_eq_right, h]
  · exact ⟨fun ⟨h1, h2⟩ => ⟨h2, Or.inr ⟨h1, h1 ▸ h⟩⟩, fun ⟨h2, h3⟩ =>
      ⟨h3.elim (fun h4 => le_antisymm (h4.2 ▸ h) h4.1) And.left, h2⟩⟩
  · exact ⟨fun ⟨h1, h2⟩ => ⟨h2, Or.inl ⟨h1 ▸ h, h1⟩⟩, fun ⟨h2, h3⟩ =>
      ⟨h3.elim And.right (fun h4 => le_antisymm (h4.1 ▸ h) h4.2), h2⟩⟩

/-- The straightened middle of a tube. -/
theorem middleHomeomorph_fst_eq_zero (q : ℂ × ℂ) :
    q.1 = 0 ↔ (middleHomeomorph q).2.im = 0 ∧ (middleHomeomorph q).1.re = 0 := by
  rw [Complex.ext_iff]
  exact and_comm

/-- The reflection of the real part. -/
def negRe : ℂ ≃ₜ ℂ := Complex.conjCLE.toHomeomorph.trans (Homeomorph.neg ℂ)

theorem negRe_re (v : ℂ) : (negRe v).re = -v.re := by simp [negRe]

theorem negRe_im (v : ℂ) : (negRe v).im = v.im := by simp [negRe]

theorem le_norm_polarCoord_iff (p : ℂ) {a : ℂ} (ha : a ≠ 0) (ζ : ℂ) :
    (‖a‖ ≤ ‖polarCoord p ha ζ - p‖ ↔ 0 ≤ ζ.re) ∧ (‖polarCoord p ha ζ - p‖ = ‖a‖ ↔ ζ.re = 0) := by
  rw [norm_polarCoord_sub]
  have h := norm_pos_iff.2 ha
  exact ⟨by rw [le_mul_iff_one_le_right h, Real.one_le_exp_iff],
    by rw [mul_eq_left₀ h.ne', Real.exp_eq_one_iff]⟩

section General

variable {M : Type*} [TopologicalSpace M]

/-- A set which in coordinates agrees with a straightened model is flat. -/
theorem isFlatAt_of_straightened (e : OpenPartialHomeomorph (ℂ × ℂ) M)
    (φ : OpenPartialHomeomorph (ℂ × ℂ) (ℂ × ℂ)) {p₀ : ℂ × ℂ} (h₀ : p₀ ∈ φ.source)
    (hp : φ p₀ ∈ e.source) {C : Set M} {A : Set (ℂ × ℂ)}
    (hA : ∀ q ∈ φ.source, φ q ∈ A ↔ q.1 = 0) (hev : ∀ᶠ q in 𝓝 (φ p₀), e q ∈ C ↔ q ∈ A) :
    IsFlatAt C (e (φ p₀)) := by
  obtain ⟨O, hO, hOo, hO₀⟩ := _root_.eventually_nhds_iff.1 hev
  refine ⟨(φ.trans (OpenPartialHomeomorph.ofSet O hOo)).trans e, ?_, fun q hq => ?_⟩
  · exact ((φ.trans (OpenPartialHomeomorph.ofSet O hOo)).trans e).map_source ⟨⟨h₀, hO₀⟩, hp⟩
  · exact (hO _ hq.1.2).trans (hA _ hq.1.1)

/-- Near a point a compact piece read through a chart is its parameter set. -/
theorem eventually_mem_piece [T2Space M] {P : Type*} [TopologicalSpace P]
    (e : OpenPartialHomeomorph (ℂ × ℂ) M) {p : ℂ × ℂ} (hp : p ∈ e.source) {K : Set P}
    (hK : IsCompact K) {g : P → M} (hg : ContinuousOn g K) {ι : P → ℂ × ℂ} (hι : Continuous ι)
    (h : ∀ k ∈ K, g k = e p → ι k = p ∧ ∀ᶠ k' in 𝓝[K] k, g k' = e (ι k')) :
    ∀ᶠ q in 𝓝 p, e q ∈ g '' K → q ∈ ι '' K := by
  set O := {k : P | ∀ᶠ k' in 𝓝 k, k' ∈ K → g k' = e (ι k') ∧ ι k' ∈ e.source}
  have hO : IsOpen O := isOpen_setOfPred_eventually_nhds
  have hB : IsClosed (g '' (K \ O)) :=
    ((hK.diff hO).image_of_continuousOn (hg.mono sdiff_subset)).isClosed
  have hpB : e p ∉ g '' (K \ O) := by
    rintro ⟨k, ⟨hk, hkO⟩, hke⟩
    obtain ⟨hkp, hev⟩ := h k hk hke
    refine hkO ?_
    filter_upwards [eventually_nhdsWithin_iff.1 hev,
      hι.continuousAt.preimage_mem_nhds (e.open_source.mem_nhds (hkp.symm ▸ hp))] with k' h1 h2 h3
    exact ⟨h1 h3, h2⟩
  filter_upwards [e.open_source.mem_nhds hp,
    (e.continuousAt hp).preimage_mem_nhds (hB.isOpen_compl.mem_nhds hpB)] with q hq hqB
  rintro ⟨k, hk, hkq⟩
  by_cases hkO : k ∈ O
  · obtain ⟨h1, h2⟩ := (show ∀ᶠ k' in 𝓝 k, _ from hkO).self_of_nhds hk
    exact ⟨k, hk, e.injOn h2 hq (h1.symm.trans hkq)⟩
  · exact absurd ⟨k, ⟨hk, hkO⟩, hkq⟩ hqB

/-- Near a point deeper than `r` in the punctured plane all points lie in it. -/
theorem eventually_mem_puncturedPlane {r : ℝ} (hr : r < 1 / 4) {z₀ : ℂ}
    (h : ∀ l ∈ gaussLattice, r < ‖z₀ - l‖) : ∀ᶠ z in 𝓝 z₀, z ∈ puncturedPlane r := by
  by_cases h0 : ∃ l ∈ gaussLattice, ‖z₀ - l‖ < 1 / 2
  · obtain ⟨l₀, hl₀, hlt⟩ := h0
    filter_upwards [(continuousAt_const (y := r)).eventually_lt
      (by fun_prop : ContinuousAt (fun z : ℂ => ‖z - l₀‖) z₀) (h l₀ hl₀),
      (by fun_prop : ContinuousAt (fun z : ℂ => ‖z - l₀‖) z₀).eventually_lt continuousAt_const hlt]
      with z h1 h2 l hl
    rcases eq_or_ne l l₀ with rfl | hne
    · exact h1.le
    · have := one_le_norm_of_mem_gaussLattice (sub_mem hl₀ hl) (sub_ne_zero.2 hne.symm)
      linarith [norm_sub_le_norm_sub_add_norm_sub l₀ z l, norm_sub_rev l₀ z]
  · push Not at h0
    filter_upwards [ball_mem_nhds z₀ (by norm_num : (0 : ℝ) < 1 / 4)] with z hz l hl
    rw [mem_ball, dist_eq_norm] at hz
    linarith [h0 l hl, norm_sub_le_norm_sub_add_norm_sub z₀ z l, norm_sub_rev z₀ z]

/-- The lattice has one point in a square of half side `1/2` about each of its points. -/
theorem eq_zero_of_mem_gaussLattice_of_abs_le {l : ℂ} (hl : l ∈ gaussLattice)
    (hre : |l.re| ≤ 1 / 2) (him : |l.im| ≤ 1 / 2) : l = 0 := by
  by_contra h0
  have h1 := one_le_norm_of_mem_gaussLattice hl h0
  have h2 : ‖l‖ ≤ |l.re| + |l.im| := Complex.norm_le_abs_re_add_abs_im l
  have h3 : |l.re| = 1 / 2 ∧ |l.im| = 1 / 2 := ⟨by linarith, by linarith⟩
  obtain ⟨⟨m, hm⟩, -⟩ := mem_gaussLattice.1 hl
  rw [hm, ← Int.cast_abs] at h3
  have h4 : (2 : ℝ) * ((|m| : ℤ) : ℝ) = 1 := by linarith [h3.1]
  have h5 : (2 * |m| : ℤ) = 1 := by exact_mod_cast h4
  omega

end General

variable {EM : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM]
  {HM : Type*} [TopologicalSpace HM] {J : ModelWithCorners ℝ EM HM}
  {M : Type*} [TopologicalSpace M] [ChartedSpace HM M]

namespace TubedDiscs

variable {ι : Type*} (T : TubedDiscs J M ι) {pq : (ι × ℂ) × (ι × ℂ)}

/-- The parameters of a tube. -/
def tubeDomain : Set (ℂ × ℝ) := sphere 0 T.tubeRadius ×ˢ Icc 0 T.height

/-- A tube in the parameters of the thickened disc. -/
def tubePoint (pq : (ι × ℂ) × (ι × ℂ)) (k : ℂ × ℝ) : M :=
  T.toFun pq.1.1 (pq.1.2 + k.1, (k.2 : ℂ))

theorem tube_eq (pq : (ι × ℂ) × (ι × ℂ)) : T.tube pq = T.tubePoint pq '' T.tubeDomain := rfl

theorem continuousOn_tubePoint (h : pq ∈ T.pairs) :
    ContinuousOn (T.tubePoint pq) T.tubeDomain :=
  (T.continuousOn_toFun _).comp (by fun_prop) fun k hk => T.mk_mem_domain
    (PlumbedDiscs.add_mem_closedBall_fst h
      ((mem_sphere_zero_iff_norm.1 hk.1).trans_lt T.tubeRadius_lt_radius))
    (T.norm_ofReal_lt_radius hk.2)

/-- A tube is injectively parametrised. -/
theorem injOn_tubePoint (h : pq ∈ T.pairs) : InjOn (T.tubePoint pq) T.tubeDomain := by
  intro k hk k' hk' he
  have hm : ∀ k ∈ T.tubeDomain, (pq.1.2 + k.1, (k.2 : ℂ)) ∈
      ball pq.1.2 T.radius ×ˢ ball (0 : ℂ) T.radius := fun k hk =>
    ⟨by simpa [dist_eq_norm] using
        (mem_sphere_zero_iff_norm.1 hk.1).trans_lt T.tubeRadius_lt_radius,
      mem_ball_zero_iff.2 (T.norm_ofReal_lt_radius hk.2)⟩
  obtain ⟨h1, h2⟩ := Prod.ext_iff.1 (PlumbedDiscs.injOn_box h (hm k hk) (hm k' hk') he)
  exact Prod.ext (add_left_cancel h1) (Complex.ofReal_injective h2)

/-- The points of a torus kept by the puncture in the square about `z₀`. -/
def squareAbout (z₀ : ℂ) : Set ℂ :=
  puncturedPlane T.tubeRadius ∩ {z | |(z - z₀).re| ≤ 1 / 2 ∧ |(z - z₀).im| ≤ 1 / 2}

theorem isCompact_squareAbout (z₀ : ℂ) : IsCompact (T.squareAbout z₀) := by
  refine (isCompact_closedBall z₀ 1).of_isClosed_subset ?_ fun z hz => ?_
  · refine IsClosed.inter ?_ (IsClosed.and
      (isClosed_le (continuous_abs.comp (continuous_re.comp (continuous_id.sub continuous_const)))
        continuous_const)
      (isClosed_le (continuous_abs.comp (continuous_im.comp (continuous_id.sub continuous_const)))
        continuous_const))
    simp only [puncturedPlane, ofPred_forall]
    exact isClosed_iInter fun l => isClosed_iInter fun _ =>
      isClosed_le continuous_const (by fun_prop)
  · rw [mem_closedBall, dist_eq_norm]
    linarith [Complex.norm_le_abs_re_add_abs_im (z - z₀), hz.2.1, hz.2.2]

/-- The square about any point carries the whole punctured torus. -/
theorem punctured_eq (h : pq ∈ T.pairs) (z₀ : ℂ) :
    T.punctured pq = (fun z => T.torus pq (z, 0)) '' T.squareAbout z₀ := by
  refine Subset.antisymm ?_ (image_mono inter_subset_left)
  rintro _ ⟨z, hz, rfl⟩
  set l : ℂ := (round (z - z₀).re : ℂ) + (round (z - z₀).im : ℂ) * I
  have hl : l ∈ gaussLattice :=
    mem_gaussLattice.2 ⟨⟨round (z - z₀).re, by simp [l]⟩, round (z - z₀).im, by simp [l]⟩
  refine ⟨z - l, ⟨fun m hm => ?_, ?_, ?_⟩, ?_⟩
  · simpa [sub_sub] using hz (l + m) (add_mem hl hm)
  · rw [show (z - l - z₀).re = (z - z₀).re - round (z - z₀).re by simp [l]; ring]
    exact abs_sub_round _
  · rw [show (z - l - z₀).im = (z - z₀).im - round (z - z₀).im by simp [l]; ring]
    exact abs_sub_round _
  · have := (T.isTube_torus pq h).apply_add hl (z - l) 0
    rw [sub_add_cancel] at this
    exact this.symm

/-- All stages. -/
theorem mem_iUnion_stage_iff {y : M} : y ∈ ⋃ j, T.stage j ↔
    (∃ j, ∃ x ∈ T.kept j, T.toFun j (x, 0) = y) ∨
      ∃ pq ∈ T.pairs, y ∈ T.tube pq ∨ y ∈ T.punctured pq := by
  simp only [mem_iUnion, T.mem_stage_iff]
  constructor
  · rintro ⟨j, ⟨x, hx, rfl⟩ | ⟨pq, h, -, hy⟩⟩
    exacts [Or.inl ⟨j, x, hx, rfl⟩, Or.inr ⟨pq, h, hy⟩]
  · rintro (⟨j, x, hx, rfl⟩ | ⟨pq, h, hy⟩)
    exacts [⟨j, Or.inl ⟨x, hx, rfl⟩⟩, ⟨_, Or.inr ⟨pq, h, rfl, hy⟩⟩]

/-- The kept part of a disc in `M`. -/
def keptImage (i : ι) : Set M := (fun x => T.toFun i (x, 0)) '' T.kept i

theorem continuousOn_kept (i : ι) : ContinuousOn (fun x => T.toFun i (x, 0)) (T.kept i) :=
  (T.continuousOn_toFun i).comp (by fun_prop) fun x hx =>
    T.mk_mem_domain (T.kept_subset_closedBall i hx) (by simpa using T.radius_pos)

/-- Near a point the only pieces are those through it. -/
theorem eventually_pieces [T2Space M] [Finite ι] (y : M) :
    ∀ᶠ z in 𝓝 y, (∀ j, z ∈ T.keptImage j → y ∈ T.keptImage j) ∧
      ∀ pq ∈ T.pairs, (z ∈ T.tube pq → y ∈ T.tube pq) ∧
        (z ∈ T.punctured pq → y ∈ T.punctured pq) := by
  have key : ∀ S : Set M, IsCompact S → ∀ᶠ z in 𝓝 y, z ∈ S → y ∈ S := fun S hS => by
    by_cases hy : y ∈ S
    · exact Eventually.of_forall fun _ _ => hy
    · exact Eventually.mono (hS.isClosed.isOpen_compl.mem_nhds hy) fun z hz hzS => absurd hzS hz
  refine (eventually_all.2 fun j => key _
    ((T.isCompact_kept j).image_of_continuousOn (T.continuousOn_kept j))).and ?_
  exact (eventually_all_finset T.pairs).2 fun pq h =>
    (key _ (T.isCompact_tube h)).and (key _ (T.isCompact_punctured h))

theorem eventually_mem_kept {i : ι} {x : ℂ} (hx : ‖x‖ < 1)
    (h : ∀ pq ∈ T.pairs, pq.1.1 = i → T.tubeRadius < ‖x - pq.1.2‖) :
    ∀ᶠ x' in 𝓝 x, x' ∈ T.kept i := by
  refine ((continuous_norm.continuousAt.eventually_lt continuousAt_const hx).and
    ((eventually_all_finset T.pairs).2 fun pq hpq => ?_)).mono fun x' h' => ⟨h'.1.le, h'.2⟩
  by_cases hi : pq.1.1 = i
  · exact ((continuousAt_const (y := T.tubeRadius)).eventually_lt
      (by fun_prop : ContinuousAt (fun x' : ℂ => ‖x' - pq.1.2‖) x) (h pq hpq hi)).mono
      fun x' h' _ => h'.le
  · exact Eventually.of_forall fun _ h' => absurd h' hi

/-- Strictly inside, a point of the foot circle is kept from all other pairs. -/
theorem tubeRadius_lt_of_ne (h : pq ∈ T.pairs) {pq' : (ι × ℂ) × (ι × ℂ)} (h' : pq' ∈ T.pairs)
    (hne : pq' ≠ pq) (hi : pq'.1.1 = pq.1.1) {a : ℂ} (ha : ‖a‖ = T.tubeRadius) :
    T.tubeRadius < ‖pq.1.2 + a - pq'.1.2‖ := by
  by_contra hle
  exact hne (PlumbedDiscs.eq_of_norm_sub_lt h' h hi (x := pq.1.2 + a)
    ((not_lt.1 hle).trans_lt T.tubeRadius_lt_radius) (by simpa [ha] using T.tubeRadius_lt_radius))

theorem foot_norm_lt (h : pq ∈ T.pairs) {a : ℂ} (ha : ‖a‖ = T.tubeRadius) :
    ‖pq.1.2 + a‖ < 1 := by
  linarith [norm_add_le pq.1.2 a, (T.norm_pairs pq h).1, T.tubeRadius_lt_radius]

theorem foot_mem_kept (h : pq ∈ T.pairs) {a : ℂ} (ha : ‖a‖ = T.tubeRadius) :
    pq.1.2 + a ∈ T.kept pq.1.1 :=
  ⟨(T.foot_norm_lt h ha).le, fun pq' h' hi => by
    rcases eq_or_ne pq' pq with rfl | hne
    · simp [ha]
    · exact (T.tubeRadius_lt_of_ne h h' hne hi ha).le⟩

theorem mem_puncturedPlane_of_norm {a : ℂ} (ha : ‖a‖ = T.tubeRadius) :
    a ∈ puncturedPlane T.tubeRadius :=
  mem_puncturedPlane T.tubeRadius_pos.2.2.le ha.ge (by linarith [T.tubeRadius_pos.2.2])

variable [IsManifold J ∞ M]

/-- The thickened disc near a point of its domain, as a chart. -/
theorem exists_chart_toFun {i : ι} {p : ℂ × ℂ} (hp : p ∈ ball (0 : ℂ) 2 ×ˢ ball (0 : ℂ) T.radius) :
    ∃ e : OpenPartialHomeomorph (ℂ × ℂ) M, p ∈ e.source ∧ EqOn e (T.toFun i) e.source :=
  (exists_openPartialHomeomorph (isOpen_ball.prod isOpen_ball) (T.contMDiffOn i) hp
    (T.bijective_mfderiv i p hp) (T.mem_interior i p hp)).imp fun _ he => ⟨he.1, he.2.2⟩

/-- A torus near a point, as a chart. -/
theorem exists_chart_torus (h : pq ∈ T.pairs) (p : ℂ × ℂ) :
    ∃ e : OpenPartialHomeomorph (ℂ × ℂ) M, p ∈ e.source ∧ EqOn e (T.torus pq) e.source :=
  (exists_openPartialHomeomorph isOpen_univ (T.isTube_torus pq h).contMDiff.contMDiffOn
    (mem_univ p) ((T.isTube_torus pq h).bijective_mfderiv p)
    ((T.isTube_torus pq h).mem_interior p)).imp fun _ he => ⟨he.1, he.2.2⟩

variable [T2Space M] [Finite ι]

/-- Near a kept point off the feet the stages are the plane of the disc. -/
theorem eventually_mem_stage_kept {i : ι} {x : ℂ} (hx : ‖x‖ < 1)
    (hs : ∀ pq ∈ T.pairs, pq.1.1 = i → T.tubeRadius < ‖x - pq.1.2‖) :
    ∀ᶠ q in 𝓝 (x, (0 : ℂ)), T.toFun i q ∈ (⋃ j, T.stage j) ↔ q.2 = 0 := by
  have hxk : x ∈ T.kept i := ⟨hx.le, fun pq h hi => (hs pq h hi).le⟩
  obtain ⟨e, hp, he⟩ := T.exists_chart_toFun (i := i) (p := (x, 0))
    (T.mk_mem_domain (T.kept_subset_closedBall i hxk) (by simpa using T.radius_pos))
  suffices hev : ∀ᶠ q in 𝓝 (x, (0 : ℂ)), e q ∈ (⋃ j, T.stage j) ↔ q.2 = 0 by
    filter_upwards [hev, e.open_source.mem_nhds hp] with q h1 h2
    rwa [he h2] at h1
  have hpiece := eventually_mem_piece e hp (T.isCompact_kept i) (T.continuousOn_kept i)
    (ι := fun x => (x, 0)) (by fun_prop) fun k hk hke => by
      obtain rfl := (T.eq_of_kept hk hxk (hke.trans (he hp))).2
      refine ⟨rfl, eventually_nhdsWithin_of_eventually_nhds ?_⟩
      exact ((by fun_prop : Continuous fun k' : ℂ => (k', (0 : ℂ))).continuousAt.eventually
        (e.open_source.mem_nhds hp)).mono fun k' hk' => (he hk').symm
  filter_upwards [hpiece, e.open_source.mem_nhds hp,
    (e.continuousAt hp).eventually (T.eventually_pieces (e (x, 0))),
    continuous_fst.continuousAt.eventually (T.eventually_mem_kept hx hs)] with q h1 hq h2 h3
  constructor
  · intro hC
    rw [he hp] at h2
    obtain ⟨j, hj⟩ | ⟨pq, h, hy⟩ := T.mem_iUnion_stage_iff.1 hC
    · obtain ⟨x', hx', hje⟩ := h2.1 j hj
      obtain rfl := (T.eq_of_kept hxk hx' hje.symm).1
      obtain ⟨k, -, rfl⟩ := h1 hj
      rfl
    · have hy' := hy.imp (h2.2 pq h).1 (h2.2 pq h).2
      obtain ⟨⟨a, t⟩, hk, hae⟩ | ⟨z, hz, hze⟩ := hy'
      · obtain ⟨hi, rfl, -⟩ :=
          T.eq_of_kept_tube h hxk (mem_sphere_zero_iff_norm.1 hk.1) hk.2 hae.symm
        exact absurd (hs pq h hi.symm) (by simp [mem_sphere_zero_iff_norm.1 hk.1])
      · exact absurd hze.symm (T.kept_ne_punctured h hxk hz)
  · intro hq0
    refine T.mem_iUnion_stage_iff.2 (Or.inl ⟨i, q.1, h3, ?_⟩)
    rw [he hq, show q = (q.1, (0 : ℂ)) from Prod.ext rfl hq0]

/-- The stages are flat at kept points off the feet of the tubes. -/
theorem isFlatAt_kept {i : ι} {x : ℂ} (hx : ‖x‖ < 1)
    (hs : ∀ pq ∈ T.pairs, pq.1.1 = i → T.tubeRadius < ‖x - pq.1.2‖) :
    IsFlatAt (⋃ j, T.stage j) (T.toFun i (x, 0)) := by
  have hxk : x ∈ T.kept i := ⟨hx.le, fun pq h hi => (hs pq h hi).le⟩
  obtain ⟨e, hp, he⟩ := T.exists_chart_toFun (i := i) (p := (x, 0))
    (T.mk_mem_domain (T.kept_subset_closedBall i hxk) (by simpa using T.radius_pos))
  rw [← he hp]
  refine isFlatAt_of_straightened e (Homeomorph.prodComm ℂ ℂ).toOpenPartialHomeomorph
    (p₀ := (0, x)) (mem_univ _) hp (A := {q | q.2 = 0}) (fun q _ => Iff.rfl) ?_
  show ∀ᶠ q in 𝓝 (x, (0 : ℂ)), _
  filter_upwards [T.eventually_mem_stage_kept hx hs, e.open_source.mem_nhds hp] with q h1 h2
  rwa [he h2]

/-- Near a point inside a punctured torus the stages are the torus. -/
theorem eventually_mem_stage_punctured (h : pq ∈ T.pairs) {z₀ : ℂ}
    (hs : ∀ l ∈ gaussLattice, T.tubeRadius < ‖z₀ - l‖) :
    ∀ᶠ q in 𝓝 (z₀, (0 : ℂ)), T.torus pq q ∈ (⋃ j, T.stage j) ↔ q.2 = 0 := by
  obtain ⟨e, hp, he⟩ := T.exists_chart_torus h (z₀, 0)
  suffices hev : ∀ᶠ q in 𝓝 (z₀, (0 : ℂ)), e q ∈ (⋃ j, T.stage j) ↔ q.2 = 0 by
    filter_upwards [hev, e.open_source.mem_nhds hp] with q h1 h2
    rwa [he h2] at h1
  have hzp : T.torus pq (z₀, 0) ∈ T.punctured pq := ⟨z₀, fun l hl => (hs l hl).le, rfl⟩
  have hpiece := eventually_mem_piece e hp (T.isCompact_squareAbout z₀)
    (g := fun z => T.torus pq (z, 0))
    ((T.isTube_torus pq h).contMDiff.continuous.comp (by fun_prop)).continuousOn
    (ι := fun z => (z, 0)) (by fun_prop) fun k hk hke => by
      have hl := ((T.isTube_torus pq h).eq_iff _ _).1 ((hke.trans (he hp)).symm)
      obtain rfl := sub_eq_zero.1 (eq_zero_of_mem_gaussLattice_of_abs_le hl.2 hk.2.1 hk.2.2)
      refine ⟨rfl, eventually_nhdsWithin_of_eventually_nhds ?_⟩
      exact ((by fun_prop : Continuous fun k' : ℂ => (k', (0 : ℂ))).continuousAt.eventually
        (e.open_source.mem_nhds hp)).mono fun k' hk' => (he hk').symm
  have hopen : ∀ᶠ z in 𝓝 z₀, z ∈ puncturedPlane T.tubeRadius :=
    eventually_mem_puncturedPlane T.tubeRadius_pos.2.2 hs
  filter_upwards [hpiece, e.open_source.mem_nhds hp,
    (e.continuousAt hp).eventually (T.eventually_pieces (e (z₀, 0))),
    continuous_fst.continuousAt.eventually hopen] with q h1 hq h2 h3
  constructor
  · intro hC
    rw [he hp] at h2
    obtain ⟨j, hj⟩ | ⟨pq', h', hy⟩ := T.mem_iUnion_stage_iff.1 hC
    · obtain ⟨x', hx', hje⟩ := h2.1 j hj
      exact absurd hje (T.kept_ne_punctured h hx' fun l hl => (hs l hl).le)
    · obtain rfl := T.eq_of_mem_tube_or_punctured h' h (hy.imp (h2.2 pq' h').1 (h2.2 pq' h').2)
        (Or.inr hzp)
      rcases hy with hy | hy
      · obtain ⟨⟨a, t⟩, hk, hae⟩ := (h2.2 pq' h').1 hy
        obtain ⟨-, -, l, hl, hla⟩ := T.torus_mem_tube pq' h pq' h z₀ a t hk.2
          (mem_sphere_zero_iff_norm.1 hk.1).le hae.symm
        exact absurd (hs l hl) (by simp [hla, mem_sphere_zero_iff_norm.1 hk.1])
      · rw [T.punctured_eq h z₀] at hy
        obtain ⟨k, -, rfl⟩ := h1 hy
        rfl
  · intro hq0
    refine T.mem_iUnion_stage_iff.2 (Or.inr ⟨pq, h, Or.inr ⟨q.1, h3, ?_⟩⟩)
    show T.torus pq (q.1, 0) = e q
    rw [he hq, show q = (q.1, (0 : ℂ)) from Prod.ext rfl hq0]

/-- The stages are flat at points inside a punctured torus. -/
theorem isFlatAt_punctured (h : pq ∈ T.pairs) {z₀ : ℂ}
    (hs : ∀ l ∈ gaussLattice, T.tubeRadius < ‖z₀ - l‖) :
    IsFlatAt (⋃ j, T.stage j) (T.torus pq (z₀, 0)) := by
  obtain ⟨e, hp, he⟩ := T.exists_chart_torus h (z₀, 0)
  rw [← he hp]
  refine isFlatAt_of_straightened e (Homeomorph.prodComm ℂ ℂ).toOpenPartialHomeomorph
    (p₀ := (0, z₀)) (mem_univ _) hp (A := {q | q.2 = 0}) (fun q _ => Iff.rfl) ?_
  show ∀ᶠ q in 𝓝 (z₀, (0 : ℂ)), _
  filter_upwards [T.eventually_mem_stage_punctured h hs, e.open_source.mem_nhds hp] with q h1 h2
  rwa [he h2]

/-- Near the foot of a tube the stages are a corner of the disc and the tube. -/
theorem eventually_mem_stage_foot (h : pq ∈ T.pairs) {a : ℂ} (ha : ‖a‖ = T.tubeRadius) :
    ∀ᶠ q in 𝓝 (pq.1.2 + a, (0 : ℂ)), T.toFun pq.1.1 q ∈ (⋃ j, T.stage j) ↔
      q.2.im = 0 ∧ ((T.tubeRadius ≤ ‖q.1 - pq.1.2‖ ∧ q.2.re = 0) ∨
        (‖q.1 - pq.1.2‖ = T.tubeRadius ∧ 0 ≤ q.2.re)) := by
  have hxk := T.foot_mem_kept h ha
  have hk₀ : (a, (0 : ℝ)) ∈ T.tubeDomain :=
    ⟨mem_sphere_zero_iff_norm.2 ha, le_rfl, T.height_pos.1.le⟩
  have hy₀ : T.tubePoint pq (a, 0) = T.toFun pq.1.1 (pq.1.2 + a, 0) := by simp [tubePoint]
  obtain ⟨e, hp, he⟩ := T.exists_chart_toFun (i := pq.1.1) (p := (pq.1.2 + a, 0))
    (T.mk_mem_domain (T.kept_subset_closedBall _ hxk) (by simpa using T.radius_pos))
  rw [← he hp] at hy₀
  suffices hev : ∀ᶠ q in 𝓝 (pq.1.2 + a, (0 : ℂ)), e q ∈ (⋃ j, T.stage j) ↔
      q.2.im = 0 ∧ ((T.tubeRadius ≤ ‖q.1 - pq.1.2‖ ∧ q.2.re = 0) ∨
        (‖q.1 - pq.1.2‖ = T.tubeRadius ∧ 0 ≤ q.2.re)) by
    filter_upwards [hev, e.open_source.mem_nhds hp] with q h1 h2
    rwa [he h2] at h1
  have hkept := eventually_mem_piece e hp (T.isCompact_kept pq.1.1) (T.continuousOn_kept pq.1.1)
    (ι := fun x => (x, 0)) (by fun_prop) fun k hk hke => by
      obtain rfl := (T.eq_of_kept hk hxk (hke.trans (he hp))).2
      refine ⟨rfl, eventually_nhdsWithin_of_eventually_nhds ?_⟩
      exact ((by fun_prop : Continuous fun k' : ℂ => (k', (0 : ℂ))).continuousAt.eventually
        (e.open_source.mem_nhds hp)).mono fun k' hk' => (he hk').symm
  have htube := eventually_mem_piece e hp ((isCompact_sphere 0 T.tubeRadius).prod isCompact_Icc)
    (T.continuousOn_tubePoint h) (ι := fun k : ℂ × ℝ => (pq.1.2 + k.1, (k.2 : ℂ))) (by fun_prop)
    fun k hk hke => by
      obtain rfl := T.injOn_tubePoint h hk hk₀ (hke.trans hy₀.symm)
      refine ⟨by simp, eventually_nhdsWithin_of_eventually_nhds ?_⟩
      exact ((by fun_prop : Continuous fun k' : ℂ × ℝ =>
        (pq.1.2 + k'.1, (k'.2 : ℂ))).continuousAt.eventually
        (e.open_source.mem_nhds (by simpa using hp))).mono fun k' hk' => (he hk').symm
  have hothers : ∀ᶠ x in 𝓝 (pq.1.2 + a), ‖x‖ < 1 ∧ ∀ pq' ∈ T.pairs, pq'.1.1 = pq.1.1 → pq' ≠ pq →
      T.tubeRadius < ‖x - pq'.1.2‖ := by
    refine (continuous_norm.continuousAt.eventually_lt continuousAt_const (T.foot_norm_lt h ha)).and
      ((eventually_all_finset T.pairs).2 fun pq' h' => ?_)
    by_cases hc : pq'.1.1 = pq.1.1 ∧ pq' ≠ pq
    · exact ((continuousAt_const (y := T.tubeRadius)).eventually_lt
        (by fun_prop : ContinuousAt (fun x : ℂ => ‖x - pq'.1.2‖) (pq.1.2 + a))
        (T.tubeRadius_lt_of_ne h h' hc.2 hc.1 ha)).mono fun x hx _ _ => hx
    · exact Eventually.of_forall fun x h1 h2 => absurd ⟨h1, h2⟩ hc
  filter_upwards [hkept, htube, e.open_source.mem_nhds hp,
    (e.continuousAt hp).eventually (T.eventually_pieces (e (pq.1.2 + a, 0))),
    continuous_fst.continuousAt.eventually hothers,
    (continuous_re.comp continuous_snd).continuousAt.eventually_lt continuousAt_const
      (show ((pq.1.2 + a, (0 : ℂ)) : ℂ × ℂ).2.re < T.height by simpa using T.height_pos.1)]
    with q h1 h1' hq h2 h3 h4
  constructor
  · intro hC
    rw [he hp] at h2
    obtain ⟨j, hj⟩ | ⟨pq', h', hy⟩ := T.mem_iUnion_stage_iff.1 hC
    · obtain ⟨x', hx', hje⟩ := h2.1 j hj
      obtain rfl := (T.eq_of_kept hxk hx' hje.symm).1
      obtain ⟨k, hk, rfl⟩ := h1 hj
      exact ⟨rfl, Or.inl ⟨hk.2 pq h rfl, rfl⟩⟩
    · obtain rfl := T.eq_of_mem_tube_or_punctured h' h (hy.imp (h2.2 pq' h').1 (h2.2 pq' h').2)
        (Or.inl ⟨(a, 0), hk₀, hy₀.trans (he hp)⟩)
      rcases hy with hy | hy
      · obtain ⟨k, hk, rfl⟩ := h1' hy
        exact ⟨by simp,
          Or.inr ⟨by simpa using mem_sphere_zero_iff_norm.1 hk.1, by simpa using hk.2.1⟩⟩
      · obtain ⟨z, hz, hze⟩ := (h2.2 pq' h').2 hy
        exact absurd hze.symm (T.kept_ne_punctured h hxk hz)
  · rintro ⟨him, ⟨hx, hre⟩ | ⟨hx, hre⟩⟩
    · refine T.mem_iUnion_stage_iff.2 (Or.inl ⟨pq.1.1, q.1, ⟨h3.1.le, fun pq' h' hi => ?_⟩, ?_⟩)
      · rcases eq_or_ne pq' pq with rfl | hne
        · exact hx
        · exact (h3.2 pq' h' hi hne).le
      · rw [he hq, show q = (q.1, (0 : ℂ)) from Prod.ext rfl (Complex.ext hre him)]
    · refine T.mem_iUnion_stage_iff.2 (Or.inr ⟨pq, h, Or.inl ⟨(q.1 - pq.1.2, q.2.re),
        ⟨mem_sphere_zero_iff_norm.2 hx, hre, h4.le⟩, ?_⟩⟩)
      rw [he hq]
      exact congrArg _ (Prod.ext (add_sub_cancel _ _) (Complex.ext rfl him.symm))

/-- The stages are flat at the feet of the tubes. -/
theorem isFlatAt_foot (h : pq ∈ T.pairs) {a : ℂ} (ha : ‖a‖ = T.tubeRadius) :
    IsFlatAt (⋃ j, T.stage j) (T.toFun pq.1.1 (pq.1.2 + a, 0)) := by
  have ha0 : a ≠ 0 := norm_pos_iff.1 (ha ▸ T.tubeRadius_pos.1)
  have hxk := T.foot_mem_kept h ha
  obtain ⟨e, hp, he⟩ := T.exists_chart_toFun (i := pq.1.1) (p := (pq.1.2 + a, 0))
    (T.mk_mem_domain (T.kept_subset_closedBall _ hxk) (by simpa using T.radius_pos))
  rw [← he hp]
  set φ := cornerHomeomorph.toOpenPartialHomeomorph.trans
    ((polarCoord pq.1.2 ha0).prod (OpenPartialHomeomorph.refl ℂ))
  have hφ0 : φ 0 = (pq.1.2 + a, 0) :=
    Prod.ext (by simp [φ, cornerHomeomorph, polarCoord_apply, Complex.mk_eq_add_mul_I])
      (by simp [φ, cornerHomeomorph, Complex.mk_eq_add_mul_I])
  rw [← hφ0]
  refine isFlatAt_of_straightened e φ (p₀ := 0) ⟨mem_univ _, by
      simpa [cornerHomeomorph, Complex.mk_eq_add_mul_I] using zero_mem_polarCoord_source pq.1.2 ha0⟩
    (hφ0.symm ▸ hp) (A := {q | q.2.im = 0 ∧ ((T.tubeRadius ≤ ‖q.1 - pq.1.2‖ ∧ q.2.re = 0) ∨
      (‖q.1 - pq.1.2‖ = T.tubeRadius ∧ 0 ≤ q.2.re))}) (fun q _ => ?_) ?_
  · rw [cornerHomeomorph_fst_eq_zero, ← ha]
    show _ ∧ _ ↔ _
    rw [show (φ q).1 = polarCoord pq.1.2 ha0 (cornerHomeomorph q).1 from rfl,
      show (φ q).2 = (cornerHomeomorph q).2 from rfl,
      (le_norm_polarCoord_iff pq.1.2 ha0 _).1, (le_norm_polarCoord_iff pq.1.2 ha0 _).2]
  rw [hφ0]
  filter_upwards [T.eventually_mem_stage_foot h ha, e.open_source.mem_nhds hp] with q h1 h2
  rwa [he h2]

/-- Near a point inside a tube the stages are the tube. -/
theorem eventually_mem_stage_tube (h : pq ∈ T.pairs) {a : ℂ} {t : ℝ} (ha : ‖a‖ = T.tubeRadius)
    (ht : t ∈ Ioo 0 T.height) :
    ∀ᶠ q in 𝓝 (pq.1.2 + a, (t : ℂ)), T.toFun pq.1.1 q ∈ (⋃ j, T.stage j) ↔
      q.2.im = 0 ∧ ‖q.1 - pq.1.2‖ = T.tubeRadius := by
  have hk₀ : (a, t) ∈ T.tubeDomain := ⟨mem_sphere_zero_iff_norm.2 ha, Ioo_subset_Icc_self ht⟩
  obtain ⟨e, hp, he⟩ := T.exists_chart_toFun (i := pq.1.1) (p := (pq.1.2 + a, (t : ℂ)))
    (T.mk_mem_domain (T.kept_subset_closedBall _ (T.foot_mem_kept h ha))
      (T.norm_ofReal_lt_radius (Ioo_subset_Icc_self ht)))
  suffices hev : ∀ᶠ q in 𝓝 (pq.1.2 + a, (t : ℂ)), e q ∈ (⋃ j, T.stage j) ↔
      q.2.im = 0 ∧ ‖q.1 - pq.1.2‖ = T.tubeRadius by
    filter_upwards [hev, e.open_source.mem_nhds hp] with q h1 h2
    rwa [he h2] at h1
  have hy₀ : T.tubePoint pq (a, t) = e (pq.1.2 + a, (t : ℂ)) := (he hp).symm
  have htube := eventually_mem_piece e hp ((isCompact_sphere 0 T.tubeRadius).prod isCompact_Icc)
    (T.continuousOn_tubePoint h) (ι := fun k : ℂ × ℝ => (pq.1.2 + k.1, (k.2 : ℂ))) (by fun_prop)
    fun k hk hke => by
      obtain rfl := T.injOn_tubePoint h hk hk₀ (hke.trans hy₀.symm)
      refine ⟨rfl, eventually_nhdsWithin_of_eventually_nhds ?_⟩
      exact ((by fun_prop : Continuous fun k' : ℂ × ℝ =>
        (pq.1.2 + k'.1, (k'.2 : ℂ))).continuousAt.eventually
        (e.open_source.mem_nhds hp)).mono fun k' hk' => (he hk').symm
  filter_upwards [htube, e.open_source.mem_nhds hp,
    (e.continuousAt hp).eventually (T.eventually_pieces (e (pq.1.2 + a, (t : ℂ)))),
    (continuous_re.comp continuous_snd).continuousAt.preimage_mem_nhds
      (Ioo_mem_nhds (show 0 < ((pq.1.2 + a, (t : ℂ)) : ℂ × ℂ).2.re by simpa using ht.1)
        (show ((pq.1.2 + a, (t : ℂ)) : ℂ × ℂ).2.re < T.height by simpa using ht.2))]
    with q h1 hq h2 h4
  constructor
  · intro hC
    rw [he hp] at h2
    obtain ⟨j, hj⟩ | ⟨pq', h', hy⟩ := T.mem_iUnion_stage_iff.1 hC
    · obtain ⟨x', hx', hje⟩ := h2.1 j hj
      exact absurd (T.eq_of_kept_tube h hx' ha (Ioo_subset_Icc_self ht) hje).2.2 ht.1.ne'
    · obtain rfl := T.eq_of_mem_tube_or_punctured h' h (hy.imp (h2.2 pq' h').1 (h2.2 pq' h').2)
        (Or.inl ⟨(a, t), hk₀, rfl⟩)
      rcases hy with hy | hy
      · obtain ⟨k, hk, rfl⟩ := h1 hy
        exact ⟨by simp, by simpa using mem_sphere_zero_iff_norm.1 hk.1⟩
      · obtain ⟨z, -, hze⟩ := (h2.2 pq' h').2 hy
        exact absurd (T.torus_mem_tube pq' h pq' h z a t (Ioo_subset_Icc_self ht) ha.le hze).2.1
          ht.2.ne
  · rintro ⟨him, hx⟩
    refine T.mem_iUnion_stage_iff.2 (Or.inr ⟨pq, h, Or.inl ⟨(q.1 - pq.1.2, q.2.re),
      ⟨mem_sphere_zero_iff_norm.2 hx, h4.1.le, h4.2.le⟩, ?_⟩⟩)
    rw [he hq]
    exact congrArg _ (Prod.ext (add_sub_cancel _ _) (Complex.ext rfl him.symm))

/-- The stages are flat inside a tube. -/
theorem isFlatAt_tube (h : pq ∈ T.pairs) {a : ℂ} {t : ℝ} (ha : ‖a‖ = T.tubeRadius)
    (ht : t ∈ Ioo 0 T.height) :
    IsFlatAt (⋃ j, T.stage j) (T.toFun pq.1.1 (pq.1.2 + a, (t : ℂ))) := by
  have ha0 : a ≠ 0 := norm_pos_iff.1 (ha ▸ T.tubeRadius_pos.1)
  obtain ⟨e, hp, he⟩ := T.exists_chart_toFun (i := pq.1.1) (p := (pq.1.2 + a, (t : ℂ)))
    (T.mk_mem_domain (T.kept_subset_closedBall _ (T.foot_mem_kept h ha))
      (T.norm_ofReal_lt_radius (Ioo_subset_Icc_self ht)))
  rw [← he hp]
  set φ := middleHomeomorph.toOpenPartialHomeomorph.trans
    ((polarCoord pq.1.2 ha0).prod (OpenPartialHomeomorph.refl ℂ))
  have hφ0 : φ (0, t * I) = (pq.1.2 + a, (t : ℂ)) :=
    Prod.ext (by simp [φ, middleHomeomorph, polarCoord_apply, Complex.mk_eq_add_mul_I])
      (by simp [φ, middleHomeomorph, Complex.mk_eq_add_mul_I])
  rw [← hφ0]
  refine isFlatAt_of_straightened e φ (p₀ := (0, t * I)) ⟨mem_univ _, by
      simpa [middleHomeomorph, Complex.mk_eq_add_mul_I] using zero_mem_polarCoord_source pq.1.2 ha0⟩
    (hφ0.symm ▸ hp) (A := {q | q.2.im = 0 ∧ ‖q.1 - pq.1.2‖ = T.tubeRadius}) (fun q _ => ?_) ?_
  · rw [middleHomeomorph_fst_eq_zero, ← ha]
    show _ ∧ _ ↔ _
    rw [show (φ q).1 = polarCoord pq.1.2 ha0 (middleHomeomorph q).1 from rfl,
      show (φ q).2 = (middleHomeomorph q).2 from rfl, (le_norm_polarCoord_iff pq.1.2 ha0 _).2]
  rw [hφ0]
  filter_upwards [T.eventually_mem_stage_tube h ha ht, e.open_source.mem_nhds hp] with q h1 h2
  rwa [he h2]

/-- Near the top of a tube the stages are a corner of the torus and the tube. -/
theorem eventually_mem_stage_top (h : pq ∈ T.pairs) {a : ℂ} (ha : ‖a‖ = T.tubeRadius) :
    ∀ᶠ q in 𝓝 (a, (0 : ℂ)), T.torus pq q ∈ (⋃ j, T.stage j) ↔
      q.2.im = 0 ∧ ((T.tubeRadius ≤ ‖q.1‖ ∧ q.2.re = 0) ∨
        (‖q.1‖ = T.tubeRadius ∧ q.2.re ≤ 0)) := by
  have hap := T.mem_puncturedPlane_of_norm ha
  have hk₀ : (a, T.height) ∈ T.tubeDomain :=
    ⟨mem_sphere_zero_iff_norm.2 ha, T.height_pos.1.le, le_rfl⟩
  have hy₀ : T.tubePoint pq (a, T.height) = T.torus pq (a, 0) := by
    rw [T.torus_eq pq h a 0 ha.le (by simpa using T.tubeRadius_pos.1.le), add_zero]
    rfl
  obtain ⟨e, hp, he⟩ := T.exists_chart_torus h (a, 0)
  rw [← he hp] at hy₀
  suffices hev : ∀ᶠ q in 𝓝 (a, (0 : ℂ)), e q ∈ (⋃ j, T.stage j) ↔
      q.2.im = 0 ∧ ((T.tubeRadius ≤ ‖q.1‖ ∧ q.2.re = 0) ∨
        (‖q.1‖ = T.tubeRadius ∧ q.2.re ≤ 0)) by
    filter_upwards [hev, e.open_source.mem_nhds hp] with q h1 h2
    rwa [he h2] at h1
  have hpunct := eventually_mem_piece e hp (T.isCompact_squareAbout a)
    (g := fun z => T.torus pq (z, 0))
    ((T.isTube_torus pq h).contMDiff.continuous.comp (by fun_prop)).continuousOn
    (ι := fun z => (z, 0)) (by fun_prop) fun k hk hke => by
      have hl := ((T.isTube_torus pq h).eq_iff _ _).1 ((hke.trans (he hp)).symm)
      obtain rfl := sub_eq_zero.1 (eq_zero_of_mem_gaussLattice_of_abs_le hl.2 hk.2.1 hk.2.2)
      refine ⟨rfl, eventually_nhdsWithin_of_eventually_nhds ?_⟩
      exact ((by fun_prop : Continuous fun k' : ℂ => (k', (0 : ℂ))).continuousAt.eventually
        (e.open_source.mem_nhds hp)).mono fun k' hk' => (he hk').symm
  have htube := eventually_mem_piece e hp ((isCompact_sphere 0 T.tubeRadius).prod isCompact_Icc)
    (T.continuousOn_tubePoint h) (ι := fun k : ℂ × ℝ => (k.1, ((k.2 - T.height : ℝ) : ℂ)))
    (by fun_prop) fun k hk hke => by
      obtain rfl := T.injOn_tubePoint h hk hk₀ (hke.trans hy₀.symm)
      refine ⟨by simp, ?_⟩
      filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
        (((by fun_prop : Continuous fun k' : ℂ × ℝ =>
            (k'.1, ((k'.2 - T.height : ℝ) : ℂ))).continuousAt).preimage_mem_nhds
          (e.open_source.mem_nhds (by simpa using hp))), mem_nhdsWithin_of_mem_nhds
        ((continuous_snd (X := ℂ) (Y := ℝ)).continuousAt.preimage_mem_nhds
          (Ioo_mem_nhds (sub_lt_self T.height T.tubeRadius_pos.1)
            (lt_add_of_pos_right T.height T.tubeRadius_pos.1)))] with k' hk' hs hI
      rw [he hs, T.torus_eq pq h k'.1 _ (mem_sphere_zero_iff_norm.1 hk'.1).le (by
        rw [norm_real, Real.norm_eq_abs, abs_le]; constructor <;> linarith [hI.1, hI.2])]
      simp [tubePoint]
  have hothers : ∀ᶠ z in 𝓝 a, ∀ l ∈ gaussLattice, l ≠ 0 → T.tubeRadius ≤ ‖z - l‖ := by
    filter_upwards [continuous_norm.continuousAt.eventually_lt continuousAt_const
      (show ‖a‖ < 1 / 2 by linarith [T.tubeRadius_pos.2.2])] with z hz l hl hl0
    linarith [one_le_norm_of_mem_gaussLattice hl hl0, norm_le_norm_add_norm_sub z l,
      T.tubeRadius_pos.2.2]
  filter_upwards [hpunct, htube, e.open_source.mem_nhds hp,
    (e.continuousAt hp).eventually (T.eventually_pieces (e (a, 0))),
    continuous_fst.continuousAt.eventually hothers,
    continuous_snd.continuousAt.preimage_mem_nhds
      (ball_mem_nhds (((a, (0 : ℂ)) : ℂ × ℂ).2) (lt_min T.tubeRadius_pos.1 T.height_pos.1))]
    with q h1 h1' hq h2 h3 h4
  rw [mem_preimage, mem_ball_zero_iff, lt_min_iff] at h4
  constructor
  · intro hC
    rw [he hp] at h2
    obtain ⟨j, hj⟩ | ⟨pq', h', hy⟩ := T.mem_iUnion_stage_iff.1 hC
    · obtain ⟨x', hx', hje⟩ := h2.1 j hj
      exact absurd hje (T.kept_ne_punctured h hx' hap)
    · obtain rfl := T.eq_of_mem_tube_or_punctured h' h (hy.imp (h2.2 pq' h').1 (h2.2 pq' h').2)
        (Or.inr ⟨a, hap, rfl⟩)
      rcases hy with hy | hy
      · obtain ⟨k, hk, rfl⟩ := h1' hy
        exact ⟨by simp, Or.inr ⟨mem_sphere_zero_iff_norm.1 hk.1, by simpa using hk.2.2⟩⟩
      · rw [T.punctured_eq h a] at hy
        obtain ⟨k, hk, rfl⟩ := h1 hy
        exact ⟨rfl, Or.inl ⟨by simpa using hk.1 0 (zero_mem _), rfl⟩⟩
  · rintro ⟨him, ⟨hx, hre⟩ | ⟨hx, hre⟩⟩
    · refine T.mem_iUnion_stage_iff.2 (Or.inr ⟨pq, h, Or.inr ⟨q.1, fun l hl => ?_, ?_⟩⟩)
      · rcases eq_or_ne l 0 with rfl | hl0
        · simpa using hx
        · exact h3 l hl hl0
      · show T.torus pq (q.1, 0) = e q
        rw [he hq, show q = (q.1, (0 : ℂ)) from Prod.ext rfl (Complex.ext hre him)]
    · have hb : |q.2.re| ≤ ‖q.2‖ := Complex.abs_re_le_norm _
      refine T.mem_iUnion_stage_iff.2 (Or.inr ⟨pq, h, Or.inl ⟨(q.1, T.height + q.2.re),
        ⟨mem_sphere_zero_iff_norm.2 hx, by linarith [(abs_le.1 hb).1, h4.2], by linarith⟩, ?_⟩⟩)
      rw [he hq, show q = (q.1, (q.2.re : ℂ)) from Prod.ext rfl (Complex.ext rfl him),
        T.torus_eq pq h _ _ hx.le (by rw [norm_real]; exact hb.trans h4.1.le)]
      simp

/-- The stages are flat where the tubes meet the tori. -/
theorem isFlatAt_top (h : pq ∈ T.pairs) {a : ℂ} (ha : ‖a‖ = T.tubeRadius) :
    IsFlatAt (⋃ j, T.stage j) (T.torus pq (a, 0)) := by
  have ha0 : a ≠ 0 := norm_pos_iff.1 (ha ▸ T.tubeRadius_pos.1)
  obtain ⟨e, hp, he⟩ := T.exists_chart_torus h (a, 0)
  rw [← he hp]
  set φ := cornerHomeomorph.toOpenPartialHomeomorph.trans
    ((polarCoord 0 ha0).prod negRe.toOpenPartialHomeomorph)
  have hφ0 : φ 0 = (a, 0) :=
    Prod.ext (by simp [φ, cornerHomeomorph, polarCoord_apply, Complex.mk_eq_add_mul_I])
      (by simp [φ, cornerHomeomorph, negRe, Complex.mk_eq_add_mul_I])
  rw [← hφ0]
  refine isFlatAt_of_straightened e φ (p₀ := 0) ⟨mem_univ _, by
      simpa [cornerHomeomorph, Complex.mk_eq_add_mul_I] using zero_mem_polarCoord_source 0 ha0⟩
    (hφ0.symm ▸ hp) (A := {q | q.2.im = 0 ∧ ((T.tubeRadius ≤ ‖q.1‖ ∧ q.2.re = 0) ∨
      (‖q.1‖ = T.tubeRadius ∧ q.2.re ≤ 0))}) (fun q _ => ?_) ?_
  · rw [cornerHomeomorph_fst_eq_zero, ← ha]
    show _ ∧ _ ↔ _
    rw [show (φ q).1 = polarCoord 0 ha0 (cornerHomeomorph q).1 from rfl,
      show (φ q).2 = negRe (cornerHomeomorph q).2 from rfl,
      ← sub_zero (polarCoord 0 ha0 _), (le_norm_polarCoord_iff 0 ha0 _).1,
      (le_norm_polarCoord_iff 0 ha0 _).2, negRe_re, negRe_im, neg_eq_zero, neg_nonpos]
  rw [hφ0]
  filter_upwards [T.eventually_mem_stage_top h ha, e.open_source.mem_nhds hp] with q h1 h2
  rwa [he h2]

/-- **A stage is flat off its rim.** -/
theorem isFlatAt_stage {i : ι} {y : M} (hy : y ∈ T.stage i) (hr : y ∉ T.rim i) :
    IsFlatAt (⋃ j, T.stage j) y := by
  obtain ⟨x, hx, rfl⟩ | ⟨pq, h, -, ⟨⟨a, t⟩, ⟨ha, ht⟩, rfl⟩ | ⟨z, hz, rfl⟩⟩ := T.mem_stage_iff.1 hy
  · have hx1 : ‖x‖ < 1 := hx.1.lt_of_ne fun h1 => hr ⟨x, mem_sphere_zero_iff_norm.2 h1, rfl⟩
    by_cases hs : ∀ pq ∈ T.pairs, pq.1.1 = i → T.tubeRadius < ‖x - pq.1.2‖
    · exact T.isFlatAt_kept hx1 hs
    · push Not at hs
      obtain ⟨pq, h, rfl, hle⟩ := hs
      have := T.isFlatAt_foot h (a := x - pq.1.2) (le_antisymm hle (hx.2 pq h rfl))
      rwa [add_sub_cancel] at this
  · rw [mem_sphere_zero_iff_norm] at ha
    rcases eq_or_lt_of_le ht.1 with rfl | h0
    · simpa using T.isFlatAt_foot h ha
    rcases eq_or_lt_of_le ht.2 with rfl | h1
    · have := T.isFlatAt_top h ha
      rwa [T.torus_eq pq h a 0 ha.le (by simpa using T.tubeRadius_pos.1.le), add_zero] at this
    · exact T.isFlatAt_tube h ha ⟨h0, h1⟩
  · by_cases hs : ∀ l ∈ gaussLattice, T.tubeRadius < ‖z - l‖
    · exact T.isFlatAt_punctured h hs
    · push Not at hs
      obtain ⟨l, hl, hle⟩ := hs
      have := T.isFlatAt_top h (a := z - l) (le_antisymm hle (hz l hl))
      have h' := (T.isTube_torus pq h).apply_add hl (z - l) 0
      rw [sub_add_cancel] at h'
      show IsFlatAt _ (T.torus pq (z, 0))
      rwa [h']

omit [IsManifold J ∞ M] [T2Space M] [Finite ι] in
/-- The kept points inside a disc form a connected set. -/
theorem isPreconnected_kept_inner (i : ι) : IsPreconnected {x | x ∈ T.kept i ∧ ‖x‖ < 1} := by
  classical
  set S : Set ℂ := (fun pq : (ι × ℂ) × (ι × ℂ) => pq.1.2) '' ↑(T.pairs.filter fun pq => pq.1.1 = i)
  have hmem : ∀ {c}, c ∈ S ↔ ∃ pq ∈ T.pairs, pq.1.1 = i ∧ pq.1.2 = c := by
    intro c
    simp [S, and_assoc]
  have hset : {x | x ∈ T.kept i ∧ ‖x‖ < 1} =
      {x : ℂ | ‖x‖ < 1 ∧ ∀ c ∈ S, T.tubeRadius ≤ ‖x - c‖} := by
    ext x
    refine ⟨fun ⟨h, h1⟩ => ⟨h1, fun c hc => ?_⟩, fun ⟨h1, h⟩ => ⟨⟨h1.le, fun pq hp hi =>
      h _ (hmem.2 ⟨pq, hp, hi, rfl⟩)⟩, h1⟩⟩
    obtain ⟨pq, hp, hi, rfl⟩ := hmem.1 hc
    exact h.2 pq hp hi
  rw [hset]
  refine isPreconnected_holedDisc (Set.Finite.image _ (Finset.finite_toSet _)) T.tubeRadius_pos.1
    (fun c hc d hd hne => ?_) fun c hc => ?_
  · obtain ⟨pq, hp, hi, rfl⟩ := hmem.1 hc
    obtain ⟨pq', hp', hi', rfl⟩ := hmem.1 hd
    linarith [(T.separated _ hp _ hp').1 (hi.trans hi'.symm) fun he =>
        hne (congrArg (fun q : (ι × ℂ) × (ι × ℂ) => q.1.2) he),
      T.tubeRadius_lt_radius]
  · obtain ⟨pq, hp, -, rfl⟩ := hmem.1 hc
    linarith [(T.norm_pairs pq hp).1, T.tubeRadius_lt_radius]

omit [IsManifold J ∞ M] [T2Space M] [Finite ι] in
/-- The annulus about a puncture carries the whole punctured torus. -/
theorem punctured_eq_annulus (h : pq ∈ T.pairs) : T.punctured pq = (fun z => T.torus pq (z, 0)) ''
    {z : ℂ | T.tubeRadius ≤ ‖z‖ ∧ ‖z‖ ≤ 3 / 4} := by
  refine Subset.antisymm ?_ (image_mono fun z hz =>
    mem_puncturedPlane T.tubeRadius_pos.2.2.le hz.1 hz.2)
  rw [T.punctured_eq h 0]
  refine image_mono fun z hz => ⟨by simpa using hz.1 0 (zero_mem _), ?_⟩
  have h1 := hz.2.1
  have h2 := hz.2.2
  rw [sub_zero] at h1 h2
  refine (sq_le_sq₀ (norm_nonneg z) (by norm_num)).1 ?_
  rw [Complex.sq_norm, Complex.normSq_apply]
  nlinarith [abs_le.1 h1, abs_le.1 h2]

omit [IsManifold J ∞ M] [T2Space M] [Finite ι] in
/-- **A stage less its rim is connected.** -/
theorem isPreconnected_stage_diff_rim (i : ι) : IsPreconnected (T.stage i \ T.rim i) := by
  have hlev : (0 : ℂ) ∈ ball (0 : ℂ) T.radius := by simpa using T.radius_pos
  set K := (fun x => T.toFun i (x, 0)) '' {x | x ∈ T.kept i ∧ ‖x‖ < 1}
  have hKc : IsPreconnected K := (T.isPreconnected_kept_inner i).image _
    ((T.continuousOn_kept i).mono fun x hx => hx.1)
  have hrimK : ∀ x, x ∈ T.kept i → ‖x‖ < 1 → T.toFun i (x, 0) ∉ T.rim i := by
    rintro x hx hx1 ⟨x', hx', he⟩
    rw [mem_sphere_zero_iff_norm] at hx'
    obtain rfl := (T.eq_of_kept (T.mem_kept_of_norm_eq_one hx') hx he).2
    exact hx1.ne hx'
  have hrimT : ∀ pq ∈ T.pairs, pq.1.1 = i → ∀ y, y ∈ T.tube pq ∨ y ∈ T.punctured pq →
      y ∉ T.rim i := by
    rintro pq h rfl y hy ⟨x, hx, rfl⟩
    rw [mem_sphere_zero_iff_norm] at hx
    have hxk := T.mem_kept_of_norm_eq_one (i := pq.1.1) hx
    obtain ⟨⟨a, t⟩, ⟨ha, ht⟩, he⟩ | ⟨z, hz, he⟩ := hy
    · obtain ⟨-, rfl, -⟩ := T.eq_of_kept_tube h hxk (mem_sphere_zero_iff_norm.1 ha) ht he.symm
      exact (T.foot_norm_lt h (mem_sphere_zero_iff_norm.1 ha)).ne hx
    · exact T.kept_ne_punctured h hxk hz he.symm
  obtain ⟨y₀, hy₀⟩ : K.Nonempty := by
    refine Nonempty.image _ ?_
    by_cases hS : ∃ pq ∈ T.pairs, pq.1.1 = i
    · obtain ⟨pq, h, rfl⟩ := hS
      exact ⟨pq.1.2 + T.tubeRadius, T.foot_mem_kept h (by simp [T.tubeRadius_pos.1.le]),
        T.foot_norm_lt h (by simp [T.tubeRadius_pos.1.le])⟩
    · exact ⟨0, ⟨by simp, fun pq h hi => absurd ⟨pq, h, hi⟩ hS⟩, by simp⟩
  have hKsub : K ⊆ T.stage i \ T.rim i := by
    rintro _ ⟨x, ⟨hx, hx1⟩, rfl⟩
    exact ⟨T.mem_stage_iff.2 (Or.inl ⟨x, hx, rfl⟩), hrimK x hx hx1⟩
  have hpiece : ∀ pq ∈ T.pairs, pq.1.1 = i →
      T.tube pq ∪ T.punctured pq ⊆ T.stage i \ T.rim i := fun pq h hi y hy =>
    ⟨T.mem_stage_iff.2 (Or.inr ⟨pq, h, hi, hy⟩), hrimT pq h hi y hy⟩
  refine isPreconnected_of_forall y₀ fun y hy => ?_
  obtain ⟨x, hx, rfl⟩ | ⟨pq, h, rfl, hy'⟩ := T.mem_stage_iff.1 hy.1
  · refine ⟨K, hKsub, hy₀, ⟨x, ⟨hx, hx.1.lt_of_ne fun h1 => ?_⟩, rfl⟩, hKc⟩
    exact hy.2 ⟨x, mem_sphere_zero_iff_norm.2 h1, rfl⟩
  · refine ⟨K ∪ (T.tube pq ∪ T.punctured pq), union_subset hKsub (hpiece pq h rfl), Or.inl hy₀,
      Or.inr hy', ?_⟩
    have ha : ‖(T.tubeRadius : ℂ)‖ = T.tubeRadius := by simp [T.tubeRadius_pos.1.le]
    have htube : IsPreconnected (T.tube pq) := by
      rw [T.tube_eq]
      exact ((isPathConnected_sphere (by rw [Complex.rank_real_complex]; exact Nat.one_lt_ofNat) 0
        T.tubeRadius_pos.1.le).isConnected.isPreconnected.prod isPreconnected_Icc).image _
        (T.continuousOn_tubePoint h)
    have hpunct : IsPreconnected (T.punctured pq) := by
      rw [T.punctured_eq_annulus h]
      refine IsPreconnected.image ?_ _
        ((T.isTube_torus pq h).contMDiff.continuous.comp (by fun_prop)).continuousOn
      rw [show {z : ℂ | T.tubeRadius ≤ ‖z‖ ∧ ‖z‖ ≤ 3 / 4} =
          (fun k : ℝ × ℂ => (k.1 : ℂ) * k.2) '' (Icc T.tubeRadius (3 / 4) ×ˢ sphere 0 1) from ?_]
      · exact ((isPreconnected_Icc.prod (isPathConnected_sphere
          (by rw [Complex.rank_real_complex]; exact Nat.one_lt_ofNat) 0
          zero_le_one).isConnected.isPreconnected).image _ (by fun_prop))
      refine Subset.antisymm (fun z hz => ?_) ?_
      · have hz0 : z ≠ 0 := norm_pos_iff.1 (T.tubeRadius_pos.1.trans_le hz.1)
        refine ⟨(‖z‖, z / ‖z‖), ⟨hz, by simp [hz0]⟩, ?_⟩
        exact mul_div_cancel₀ _ (by simpa using hz0)
      · rintro _ ⟨⟨r, u⟩, ⟨hr, hu⟩, rfl⟩
        rw [mem_sphere_zero_iff_norm] at hu
        show T.tubeRadius ≤ ‖(r : ℂ) * u‖ ∧ ‖(r : ℂ) * u‖ ≤ 3 / 4
        rw [norm_mul, hu, norm_real, mul_one,
          Real.norm_of_nonneg (T.tubeRadius_pos.1.le.trans hr.1)]
        exact hr
    refine hKc.union' (?_ : (K ∩ (T.tube pq ∪ T.punctured pq)).Nonempty) (htube.union'
      (?_ : (T.tube pq ∩ T.punctured pq).Nonempty) hpunct)
    · refine ⟨T.toFun pq.1.1 (pq.1.2 + T.tubeRadius, 0),
      ⟨_, ⟨T.foot_mem_kept h ha, T.foot_norm_lt h ha⟩, rfl⟩,
      Or.inl ⟨((T.tubeRadius : ℂ), 0), ⟨mem_sphere_zero_iff_norm.2 ha, le_rfl, T.height_pos.1.le⟩,
        by simp⟩⟩
    · refine ⟨T.toFun pq.1.1 (pq.1.2 + T.tubeRadius, (T.height : ℂ)),
      ⟨((T.tubeRadius : ℂ), T.height), ⟨mem_sphere_zero_iff_norm.2 ha, T.height_pos.1.le, le_rfl⟩,
        rfl⟩, ⟨(T.tubeRadius : ℂ), T.mem_puncturedPlane_of_norm ha, ?_⟩⟩
      show T.torus pq (_, 0) = _
      rw [T.torus_eq pq h _ 0 ha.le (by simpa using T.tubeRadius_pos.1.le), add_zero]

/-- **Stages with one null meridian each are negligible.**  For discs attached to a closed set `X`,
with tubes and tori off `X`: if on each stage, off `X`, the small loops round it about one point
die in the complement of `X` and all stages, then the stages are negligible off `X`. -/
theorem isNegligible_iUnion_stage [LocallyPathConnectedSpace M] {X : Set M} (hXc : IsClosed X)
    (hX : T.StagesAttachedTo X) (htube : ∀ pq ∈ T.pairs, Disjoint (T.tube pq ∪ T.punctured pq) X)
    (hnull : ∀ i, ∃ y ∈ T.stage i \ X,
      HasNullMeridianAt (J.interior M \ X) (⋃ j, T.stage j) y) :
    IsNegligible (J.interior M \ X) (⋃ j, T.stage j) := by
  have hW : IsOpen (J.interior M \ X) :=
    (J.isOpen_interior (n := ∞) (by simp)).sdiff hXc
  have hrim : ∀ i, T.stage i \ X = T.stage i \ T.rim i := fun i => by
    rw [← T.stage_inter_eq_rim hX htube i, sdiff_self_inter]
  have hflat : ∀ i, ∀ y ∈ T.stage i \ X, IsFlatAt (⋃ j, T.stage j) y := fun i y hy =>
    T.isFlatAt_stage hy.1 ((hrim i).subset hy).2
  refine isNegligible_of_hasNullMeridianAt hW
    ((isClosed_iUnion_of_finite T.isClosed_stage).preimage continuous_subtype_val) ?_ ?_
  · rintro y ⟨hy, hyC⟩
    obtain ⟨i, hi⟩ := mem_iUnion.1 hyC
    exact hflat i y ⟨hi, hy.2⟩
  · rintro y ⟨hy, hyC⟩
    obtain ⟨i, hi⟩ := mem_iUnion.1 hyC
    obtain ⟨y₀, hy₀, h₀⟩ := hnull i
    refine hasNullMeridianAt_of_isPreconnected (S := T.stage i \ X) (W := J.interior M \ X) ?_
      (fun z hz => mem_inter ⟨T.stage_subset_interior i hz.1, hz.2⟩ (mem_iUnion.2 ⟨i, hz.1⟩)) hW
      (hflat i)
      hy₀ h₀ ⟨hi, hy.2⟩
    rw [hrim]
    exact T.isPreconnected_stage_diff_rim i

end TubedDiscs

end DiscEmbedding
