/-
Tests for links in the thickened annulus and their isotopy.
-/
import Canon.Knot.AnnularLink
import Canon.Knot.Standard
import Canon.Lemmas.Knot.AnnularIsotopy
import Canon.Lemmas.Knot.AnnulusWinding
import Canon.Lemmas.FurtherNotions.AnnularAmbient
import Canon.Lemmas.FurtherNotions.ClosedAnnulus
import Mathlib.Geometry.Manifold.Diffeomorph
import Mathlib.Geometry.Manifold.MFDeriv.NormedSpace
import Mathlib.Analysis.Calculus.ContDiff.WithLp
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Tests for annular links

Horizontal round circles about the axis with radius between `1` and `2` and height between `0`
and `1` are annular and annularly isotopic to one another; the standard unknot, and the circles
too small, too large or at a wrong height are not annular.  The winding number about the axis
separates the core from its reverse and from a small circle beside the axis, which is equivalent
to the core in space.  An isotopy of `ℝ³` that preserves the thickened annulus gives an annular
isotopy, and every annular isotopy extends to one.  Annular isotopy is an equivalence of annular
links and refines equivalence in space.

It makes no difference whether links may touch the boundary of `A × I`: such a link is isotopic in
`A × I` to an annular one, and two annular links joined by a family of such links are annularly
isotopic.
-/

namespace Knot

namespace AnnularLinkSanity

open scoped Manifold ContDiff

noncomputable section

/-- Links in `ℝ³`. -/
abbrev SpaceLink (n : ℕ) : Type := Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n

/-- The horizontal circle of radius `r` and centre `(a, 0, z)`. -/
def circleCurve (a r z : ℝ) (t : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  !₂[a + r * Real.cos t, r * Real.sin t, z]

/-- The circle is smooth in the data and the parameter. -/
theorem contDiff_circleCurve (a r z : ℝ) : ContDiff ℝ ∞ (circleCurve a r z) := by
  rw [contDiff_euclidean]
  intro i
  fin_cases i
  · exact contDiff_const.add (contDiff_const.mul Real.contDiff_cos)
  · exact contDiff_const.mul Real.contDiff_sin
  · exact contDiff_const

/-- The velocity of the circle vanishes nowhere. -/
theorem deriv_circleCurve_ne_zero {r : ℝ} (hr : 0 < r) (a z t : ℝ) :
    deriv (circleCurve a r z) t ≠ 0 := by
  intro h
  have h0 : HasDerivAt (fun s => circleCurve a r z s 0) (-(r * Real.sin t)) t := by
    simpa [circleCurve] using ((Real.hasDerivAt_cos t).const_mul r).const_add a
  have h1 : HasDerivAt (fun s => circleCurve a r z s 1) (r * Real.cos t) t := by
    simpa [circleCurve] using (Real.hasDerivAt_sin t).const_mul r
  have hd : ∀ i, HasDerivAt (fun s => circleCurve a r z s i) 0 t := by
    intro i
    have hc := ((contDiff_circleCurve a r z).differentiable (by simp) t).hasDerivAt
    rw [h, Knot.hasDerivAt_euclidean_iff] at hc
    simpa using hc i
  have e0 := h0.unique (hd 0)
  have e1 := h1.unique (hd 1)
  have hs : Real.sin t = 0 := by
    rcases mul_eq_zero.1 (neg_eq_zero.1 e0) with h' | h'
    · exact absurd h' hr.ne'
    · exact h'
  have hc : Real.cos t = 0 := (mul_eq_zero.1 e1).resolve_left hr.ne'
  have := Real.sin_sq_add_cos_sq t
  rw [hs, hc] at this
  norm_num at this

/-- The circle as a knot. -/
def circleLink (a r z : ℝ) (hr : 0 < r) : SpaceLink 1 :=
  Link.ofContDiff (fun _ => circleCurve a r z) (fun _ => contDiff_circleCurve a r z)
    (fun _ t => by simp [circleCurve, Real.cos_add_two_pi, Real.sin_add_two_pi])
    (fun _ t => deriv_circleCurve_ne_zero hr a z t)
    (fun i j s t h => by
      refine ⟨Subsingleton.elim i j, exists_int_sub_eq_of_cos_eq_of_sin_eq ?_ ?_⟩
      · have h0 := congrFun (congrArg WithLp.ofLp h) 0
        simp [circleCurve, hr.ne'] at h0
        exact h0
      · have h1 := congrFun (congrArg WithLp.ofLp h) 1
        simp [circleCurve, hr.ne'] at h1
        exact h1)

/-- The coordinates of the circle. -/
theorem circleLink_apply (a r z : ℝ) (hr : 0 < r) (i : Fin 1) (t : ℝ) :
    circleLink a r z hr i t = circleCurve a r z t :=
  rfl

/-! ### Annular links -/

/-- A horizontal circle about the axis is annular exactly when its radius is between `1` and `2`
and its height between `0` and `1`. -/
theorem isAnnular_circleLink_iff (r z : ℝ) (hr : 0 < r) :
    (circleLink 0 r z hr).IsAnnular ↔ (1 < r ∧ r < 2) ∧ 0 < z ∧ z < 1 := by
  have hn : ∀ t : ℝ, (r * Real.cos t) ^ 2 + (r * Real.sin t) ^ 2 = r ^ 2 := fun t => by
    linear_combination r ^ 2 * Real.sin_sq_add_cos_sq t
  constructor
  · intro h
    obtain ⟨⟨h1, h2⟩, h3, h4⟩ := h 0 0
    simp [circleLink_apply, circleCurve] at h1 h2 h3 h4
    refine ⟨⟨?_, ?_⟩, h3, h4⟩
    · rwa [abs_of_pos hr] at h1
    · exact lt_of_pow_lt_pow_left₀ 2 (by norm_num) (by linarith)
  · rintro ⟨⟨h1, h2⟩, h3, h4⟩ i t
    simp only [thickenedAnnulus, Set.mem_ofPred_eq, circleLink_apply, circleCurve, zero_add]
    simp [hn, h3, h4]
    constructor <;> nlinarith [abs_of_pos hr]

/-- The core circle of radius `3/2` at height `1/2`. -/
def core : SpaceLink 1 := circleLink 0 (3 / 2) (1 / 2) (by norm_num)

/-- A small circle beside the axis, inside the thickened annulus. -/
def small : SpaceLink 1 := circleLink (3 / 2) (1 / 4) (1 / 2) (by norm_num)

/-- The core and the small circle are annular. -/
theorem isAnnular_core_small : core.IsAnnular ∧ small.IsAnnular := by
  refine ⟨(isAnnular_circleLink_iff _ _ _).2 (by norm_num), fun i t => ?_⟩
  have h1 := Real.neg_one_le_cos t
  have h2 := Real.cos_le_one t
  have h3 := Real.sin_sq_add_cos_sq t
  simp only [thickenedAnnulus, Set.mem_ofPred_eq, small, circleLink_apply, circleCurve]
  simp
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · nlinarith
  · nlinarith
  · norm_num

/-- The standard unknot lies outside the interior of `A × I`. -/
theorem not_isAnnular_unknot : ¬ (unknot : SpaceLink 1).IsAnnular := by
  intro h
  obtain ⟨-, h3, -⟩ := h 0 0
  simp [unknot, unknotCurve] at h3

/-- Circles too small, too large, too low or too high are not annular. -/
theorem not_isAnnular_circleLink :
    ¬ (circleLink 0 1 (1 / 2) (by norm_num)).IsAnnular ∧
      ¬ (circleLink 0 2 (1 / 2) (by norm_num)).IsAnnular ∧
      ¬ (circleLink 0 (3 / 2) 0 (by norm_num)).IsAnnular ∧
      ¬ (circleLink 0 (3 / 2) 1 (by norm_num)).IsAnnular := by
  simp only [isAnnular_circleLink_iff]
  norm_num

/-- A circle that leaves the interior of `A × I` is not annular, though some of its points lie in
it. -/
theorem not_isAnnular_crossing :
    circleLink (3 / 2) 1 (1 / 2) (by norm_num) 0 (Real.pi / 2) ∈ thickenedAnnulus ∧
      ¬ (circleLink (3 / 2) 1 (1 / 2) (by norm_num)).IsAnnular := by
  refine ⟨by simp [thickenedAnnulus, circleLink_apply, circleCurve]; norm_num, fun h => ?_⟩
  obtain ⟨⟨-, h2⟩, -⟩ := h 0 0
  simp [circleLink_apply, circleCurve] at h2
  norm_num at h2

/-- The interior of `A × I` contains the points over both ends of a diameter of the middle circle
of `A`, and not the point over the centre. -/
theorem thickenedAnnulus_points :
    (!₂[(3 / 2 : ℝ), 0, 1 / 2] : EuclideanSpace ℝ (Fin 3)) ∈ thickenedAnnulus ∧
      (!₂[-(3 / 2 : ℝ), 0, 1 / 2] : EuclideanSpace ℝ (Fin 3)) ∈ thickenedAnnulus ∧
      (!₂[(0 : ℝ), 0, 1 / 2] : EuclideanSpace ℝ (Fin 3)) ∉ thickenedAnnulus := by
  simp [thickenedAnnulus]
  norm_num

/-- The interior of `A × I` contains no point at height `1` or below `0`. -/
theorem not_mem_thickenedAnnulus_height :
    (!₂[(3 / 2 : ℝ), 0, 1] : EuclideanSpace ℝ (Fin 3)) ∉ thickenedAnnulus ∧
      (!₂[(3 / 2 : ℝ), 0, -1] : EuclideanSpace ℝ (Fin 3)) ∉ thickenedAnnulus := by
  simp [thickenedAnnulus]

/-- Property. The empty link is annular. -/
theorem isAnnular_of_isEmpty (L : SpaceLink 0) : L.IsAnnular := fun i => i.elim0

/-! ### Annular isotopy -/

/-- Property. Both ends of an annular isotopy are annular. -/
theorem isAnnular_of_annularIsotopic {n : ℕ} {L L' : SpaceLink n} (h : L.AnnularIsotopic L') :
    L.IsAnnular ∧ L'.IsAnnular := by
  obtain ⟨σ, F, -, h0, h1, hF⟩ := h
  refine ⟨fun i t => ?_, h1 ▸ hF 1⟩
  have := hF 0 (σ.symm i) t
  rw [h0] at this
  simpa [Link.reindex, Link.sublink] using this

/-- Property. An annular link is annularly isotopic to itself, and to itself with the components
renumbered. -/
theorem annularIsotopic_reindex {n : ℕ} (L : SpaceLink n) (h : L.IsAnnular)
    (σ : Equiv.Perm (Fin n)) : L.AnnularIsotopic L ∧ L.AnnularIsotopic (L.reindex σ) := by
  refine ⟨⟨1, fun _ => L, fun i => (L.contMDiff i).comp contMDiff_snd, ?_, rfl, fun _ => h⟩,
    ⟨σ, fun _ => L.reindex σ, fun i => ((L.reindex σ).contMDiff i).comp contMDiff_snd, rfl, rfl,
      fun _ i t => h (σ i) t⟩⟩
  exact Link.ext fun i t => rfl

/-- Property. A smooth isotopy of `ℝ³` that keeps the thickened annulus in itself moves an
annular link by an annular isotopy. -/
theorem annularIsotopic_map {n : ℕ} (L : SpaceLink n) (hL : L.IsAnnular)
    (ψ : ℝ → EuclideanSpace ℝ (Fin 3) ≃ₘ⟮𝓡 3, 𝓡 3⟯ EuclideanSpace ℝ (Fin 3))
    (hψ : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓡 3) ∞
      fun p : ℝ × EuclideanSpace ℝ (Fin 3) => ψ p.1 p.2)
    (h0 : ∀ x, ψ 0 x = x) (hA : ∀ u, ∀ x ∈ thickenedAnnulus, ψ u x ∈ thickenedAnnulus) :
    L.AnnularIsotopic (L.map (ψ 1) (ψ 1).contMDiff (ψ 1).injective fun x =>
      ((ψ 1).mfderivToContinuousLinearEquiv (by simp) x).injective) := by
  refine ⟨1, fun u => L.map (ψ u) (ψ u).contMDiff (ψ u).injective fun x =>
      ((ψ u).mfderivToContinuousLinearEquiv (by simp) x).injective,
    fun i => hψ.comp (contMDiff_fst.prodMk ((L.contMDiff i).comp contMDiff_snd)),
    Link.ext fun i t => ?_, rfl, fun u i t => hA u _ (hL i t)⟩
  exact h0 _

/-- Property. Isotopy extension: a smooth isotopy of `ℝ³` that keeps the thickened annulus in itself
and fixes its boundary carries an annular link to any link annularly isotopic to it. -/
theorem exists_diffeomorph_of_annularIsotopic {n : ℕ} {L L' : SpaceLink n}
    (h : L.AnnularIsotopic L') :
    ∃ (σ : Equiv.Perm (Fin n))
      (ψ : ℝ → EuclideanSpace ℝ (Fin 3) ≃ₘ⟮𝓡 3, 𝓡 3⟯ EuclideanSpace ℝ (Fin 3)),
      (ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓡 3) ∞
        fun p : ℝ × EuclideanSpace ℝ (Fin 3) => ψ p.1 p.2) ∧
      (∀ x, ψ 0 x = x) ∧ (∀ u, ∀ x ∈ thickenedAnnulus, ψ u x ∈ thickenedAnnulus) ∧
      (∀ u, ∀ x ∈ frontier thickenedAnnulus, ψ u x = x) ∧ ∀ i t, ψ 1 (L (σ i) t) = L' i t :=
  FurtherNotions.exists_diffeomorph_of_annularIsotopic h

/-- Two horizontal circles about the axis inside the thickened annulus are annularly
isotopic. -/
theorem annularIsotopic_circleLink (r r' z z' : ℝ) (hr : 1 < r ∧ r < 2) (hr' : 1 < r' ∧ r' < 2)
    (hz : 0 < z ∧ z < 1) (hz' : 0 < z' ∧ z' < 1) :
    (circleLink 0 r z (by linarith [hr.1])).AnnularIsotopic
      (circleLink 0 r' z' (by linarith [hr'.1])) := by
  -- a smooth parameter with values in `[0, 1]`, so that the family is annular for every time
  set φ : ℝ → ℝ := fun u => (1 - Real.cos (Real.pi * u)) / 2 with hφ
  have hφ0 : φ 0 = 0 := by simp [hφ]
  have hφ1 : φ 1 = 1 := by simp [hφ]
  have hφb : ∀ u, 0 ≤ φ u ∧ φ u ≤ 1 := fun u => by
    have h1 := Real.neg_one_le_cos (Real.pi * u)
    have h2 := Real.cos_le_one (Real.pi * u)
    constructor <;> simp only [hφ] <;> linarith
  have hconv : ∀ (lo hi a b s : ℝ), lo < a ∧ a < hi → lo < b ∧ b < hi → 0 ≤ s ∧ s ≤ 1 →
      lo < a + s * (b - a) ∧ a + s * (b - a) < hi := by
    intro lo hi a b s ha hb hs
    have h := (convex_Ioo lo hi).add_smul_sub_mem (show a ∈ Set.Ioo lo hi from ha)
      (show b ∈ Set.Ioo lo hi from hb) (show s ∈ Set.Icc (0 : ℝ) 1 from hs)
    simpa using h
  have hb : ∀ u, (1 < r + φ u * (r' - r) ∧ r + φ u * (r' - r) < 2) ∧
      0 < z + φ u * (z' - z) ∧ z + φ u * (z' - z) < 1 := fun u =>
    ⟨hconv _ _ _ _ _ hr hr' (hφb u), hconv _ _ _ _ _ hz hz' (hφb u)⟩
  refine ⟨1, fun u => circleLink 0 (r + φ u * (r' - r)) (z + φ u * (z' - z))
    (by linarith [(hb u).1.1]), fun i => ?_, Link.ext fun i t => ?_, Link.ext fun i t => ?_,
    fun u => (isAnnular_circleLink_iff _ _ _).2 (hb u)⟩
  · rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod]
    refine contMDiff_iff_contDiff.2 ?_
    rw [contDiff_euclidean]
    intro j
    fin_cases j <;> simp [circleLink_apply, circleCurve, hφ] <;> fun_prop
  · simp [circleLink_apply, hφ0, Link.reindex, Link.sublink]
  · simp [circleLink_apply, hφ1]

/-- The point of the punctured plane under a point of space. -/
def planePoint (p : EuclideanSpace ℝ (Fin 3)) : ℂ := p 0 + p 1 * Complex.I

/-- The plane point is continuous. -/
theorem continuous_planePoint : Continuous planePoint := by
  unfold planePoint
  fun_prop

/-- Under a point of the thickened annulus lies a point other than the origin. -/
theorem planePoint_ne_zero {p : EuclideanSpace ℝ (Fin 3)} (hp : p ∈ thickenedAnnulus) :
    planePoint p ≠ 0 := by
  intro h
  have h0 := congrArg Complex.re h
  have h1 := congrArg Complex.im h
  simp [planePoint] at h0 h1
  have := hp.1.1
  rw [h0, h1] at this
  norm_num at this

/-- The plane point of a circle. -/
theorem planePoint_circleCurve (a r z t : ℝ) :
    planePoint (circleCurve a r z t) = a + r * Complex.exp (t * Complex.I) := by
  rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  simp [planePoint, circleCurve]
  ring

/-- The core is not annularly isotopic to its reverse. -/
theorem not_annularIsotopic_reverse : ¬ core.AnnularIsotopic core.reverse := by
  rintro ⟨σ, F, hF, h0, h1, hA⟩
  have hσ : σ = 1 := Subsingleton.elim _ _
  subst hσ
  have := Complex.eq_of_annulus_winding 1 (-1) (3 / 2) (3 / 2)
    (fun p => planePoint (F p.1 0 p.2)) (continuous_planePoint.comp (hF 0).continuous)
    (fun p => planePoint_ne_zero (hA _ _ _))
    (fun s t => by simp only [(F s).periodic 0 t])
    (fun t => by
      simp [h0, Link.reindex, Link.sublink, core, circleLink_apply, planePoint_circleCurve])
    (fun t => by
      simp [h1, Link.reverse, Link.reorient, Link.flip, core, circleLink_apply,
        planePoint_circleCurve])
  norm_num at this

/-- The core is not annularly isotopic to the small circle beside the axis, although the two
are equivalent knots in space (`equivalent_core_small`). -/
theorem not_annularIsotopic_small : ¬ core.AnnularIsotopic small := by
  rintro ⟨σ, F, hF, h0, h1, hA⟩
  have hσ : σ = 1 := Subsingleton.elim _ _
  subst hσ
  set g : ℝ × ℝ → ℂ := fun p =>
    ((3 / 2 : ℝ) : ℂ) + ((max 0 (min 1 (2 - 2 * p.1)) / 4 : ℝ) : ℂ) * Complex.exp (p.2 * Complex.I)
    with hg
  have hgc : Continuous g := by
    rw [hg]
    fun_prop
  have hfc : Continuous fun p : ℝ × ℝ => planePoint (F (2 * p.1) 0 p.2) :=
    continuous_planePoint.comp ((hF 0).continuous.comp (by fun_prop : Continuous
      fun p : ℝ × ℝ => ((2 * p.1 : ℝ), p.2)))
  have := Complex.eq_of_annulus_winding 1 0 (3 / 2) (3 / 2)
    (fun p => if p.1 ≤ 1 / 2 then planePoint (F (2 * p.1) 0 p.2) else g p)
    (Continuous.if_le hfc hgc continuous_fst continuous_const fun p hp => by
      have h : (2 : ℝ) * p.1 = 1 := by rw [hp]; norm_num
      show planePoint (F (2 * p.1) 0 p.2) = g p
      rw [h, h1]
      simp only [small, circleLink_apply, planePoint_circleCurve, hg, hp]
      norm_num)
    (fun p => by
      split_ifs
      · exact planePoint_ne_zero (hA _ _ _)
      · intro h
        have h' := congrArg Complex.re h
        simp [hg, Complex.exp_ofReal_mul_I_re] at h'
        have h2 := Real.neg_one_le_cos p.2
        have h3 : max 0 (min 1 (2 - 2 * p.1)) ≤ 1 := max_le zero_le_one (min_le_left _ _)
        have h4 : 0 ≤ max 0 (min 1 (2 - 2 * p.1)) := le_max_left _ _
        nlinarith)
    (fun s t => by
      split_ifs
      · rw [(F (2 * s)).periodic 0 t]
      · simp only [hg]
        push_cast
        rw [show ((t : ℂ) + 2 * Real.pi) * Complex.I = t * Complex.I + 2 * Real.pi * Complex.I
          by ring, Complex.exp_periodic])
    (fun t => by
      simp [h0, Link.reindex, Link.sublink, core, circleLink_apply, planePoint_circleCurve])
    (fun t => by norm_num [hg])
  norm_num at this

/-- Property. Annularly isotopic links are equivalent in space. -/
theorem equivalent_of_annularIsotopic {n : ℕ} {L L' : SpaceLink n} (h : L.AnnularIsotopic L') :
    L.Equivalent L' := by
  obtain ⟨σ, F, hF, h0, h1, -⟩ := h
  exact ⟨σ, F, hF, h0, h1⟩

/-- Property. Annular isotopy is symmetric and transitive. -/
theorem annularIsotopic_symm_trans {n : ℕ} {L L' L'' : SpaceLink n} (h : L.AnnularIsotopic L')
    (h' : L'.AnnularIsotopic L'') : L'.AnnularIsotopic L ∧ L.AnnularIsotopic L'' :=
  ⟨h.symm, h.trans h'⟩

/-- The core and the small circle are equivalent in space, so annular isotopy is finer than
equivalence even on annular knots. -/
theorem equivalent_core_small : core.Equivalent small := by
  set φ : ℝ → ℝ := fun u => (1 - Real.cos (Real.pi * u)) / 2 with hφ
  have hφ0 : φ 0 = 0 := by simp [hφ]
  have hφ1 : φ 1 = 1 := by simp [hφ]
  have hr : ∀ u, 0 < 3 / 2 - 5 / 4 * φ u := fun u => by
    have h1 := Real.neg_one_le_cos (Real.pi * u)
    simp only [hφ]
    linarith
  refine ⟨1, fun u => circleLink (3 / 2 * φ u) (3 / 2 - 5 / 4 * φ u) (1 / 2) (hr u),
    fun i => ?_, Link.ext fun i t => ?_, Link.ext fun i t => ?_⟩
  · rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod]
    refine contMDiff_iff_contDiff.2 ?_
    rw [contDiff_euclidean]
    intro j
    fin_cases j <;> simp [circleLink_apply, circleCurve, hφ] <;> fun_prop
  · simp [circleLink_apply, hφ0, core, Link.reindex, Link.sublink]
  · simp [circleLink_apply, hφ1, small]
    norm_num

/-! ### Links in `A × I` with its boundary -/

/-- The closure of the interior is `A × I` with its boundary. -/
theorem mem_closure_thickenedAnnulus (p : EuclideanSpace ℝ (Fin 3)) :
    p ∈ closure thickenedAnnulus ↔
      (1 ≤ p 0 ^ 2 + p 1 ^ 2 ∧ p 0 ^ 2 + p 1 ^ 2 ≤ 4) ∧ 0 ≤ p 2 ∧ p 2 ≤ 1 :=
  FurtherNotions.mem_closure_thickenedAnnulus

/-- Property. A link in `A × I` that may touch the boundary is isotopic in `A × I` to an annular
link: it begins a smooth family of links in `A × I` whose later members are annular. -/
theorem exists_isAnnular_of_mem_closure {n : ℕ} (L : SpaceLink n)
    (hL : ∀ i t, L i t ∈ closure thickenedAnnulus) :
    ∃ F : ℝ → SpaceLink n,
      (∀ i, ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) (𝓡 3) ∞ fun p : ℝ × ℝ => F p.1 i p.2) ∧
        F 0 = L ∧ (∀ u i t, F u i t ∈ closure thickenedAnnulus) ∧ ∀ u, 0 < u → (F u).IsAnnular :=
  FurtherNotions.exists_isAnnular_of_mem_closure L hL

/-- Property. Annular links are annularly isotopic exactly when a smooth family of links in `A × I`
that may touch the boundary leads from one to the other. -/
theorem annularIsotopic_iff_mem_closure {n : ℕ} {L L' : SpaceLink n} (hL : L.IsAnnular)
    (hL' : L'.IsAnnular) :
    L.AnnularIsotopic L' ↔ ∃ (σ : Equiv.Perm (Fin n)) (F : ℝ → SpaceLink n),
      (∀ i, ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) (𝓡 3) ∞ fun p : ℝ × ℝ => F p.1 i p.2) ∧
        F 0 = L.reindex σ ∧ F 1 = L' ∧ ∀ u i t, F u i t ∈ closure thickenedAnnulus :=
  FurtherNotions.annularIsotopic_iff_closure hL hL'

end

end AnnularLinkSanity

end Knot
