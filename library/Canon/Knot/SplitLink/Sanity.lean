/-
Tests of `Knot.Link.IsSplitLink`: the trivial links with at least two components and the Hopf
link with a distant circle are split; knots, the Hopf link and the links isotopic to it are not;
the property passes to isotopic links and does not depend on the numbers and the orientations of
the components; the sheared trivial link is split although no sphere and no plane separates its
components as they lie; a homeomorphism of `ℝ³` carries the components of a split link to the two
sides of a plane, and a link that an isotopy brings into such a position is split.  The union of two links
in disjoint balls is split, any two links have such a union, and two distant Hopf links form a
split link of which no single component can be split off by a ball.
-/
import Canon.Knot.SplitLink
import Canon.Knot.Standard
import Canon.Lemmas.Knot.SplitExamples
import Canon.Lemmas.Knot.SplitIsotopy
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Canon.Lemmas.Knot.SplitBall
import Canon.Lemmas.Knot.Isotopy
import Canon.Lemmas.Knot.TwoHopfLinks

namespace Knot.SplitLinkSanity

open scoped Manifold

/-! ### Examples -/

/-- Example.  The trivial link with `n ≥ 2` components is a split link: the ball of radius
`3 / 2` about the origin contains the first circle and misses all the others. -/
theorem isSplitLink_unlink (n : ℕ) (hn : 2 ≤ n) : (unlink n).IsSplitLink :=
  ⟨unlink n, 0, 3 / 2, {i | (i : ℕ) = 0}, Link.IsotopicB.refl _, ⟨⟨0, by omega⟩, rfl⟩,
    ⟨⟨1, by omega⟩, by simp⟩, fun i hi t => dist_unlink_zero_lt n i hi t,
    fun i hi t => lt_dist_unlink_zero n i hi t⟩

/-- Example.  The Hopf link together with a distant circle is a split link: the ball of radius
`2` about the centre `(10, 0, 0)` of the third circle contains this circle and misses the Hopf
link. -/
theorem isSplitLink_hopfWithCircle : hopfWithCircle.IsSplitLink := by
  refine ⟨hopfWithCircle, !₂[(10 : ℝ), 0, 0], 2, {2}, Link.IsotopicB.refl _, ⟨2, rfl⟩,
    ⟨0, by simp⟩, fun i hi t => ?_, fun i hi t => ?_⟩
  · rw [Set.mem_singleton_iff] at hi
    subst hi
    refine dist_lt_of_sq_lt (by norm_num) ?_
    rw [hopfWithCircle_apply]
    simp [hopfWithCircleCurve, xyCircle]
  · refine lt_dist_of_sq_lt ?_
    rw [hopfWithCircle_apply]
    have hc := Real.cos_le_one t
    have hc' := Real.neg_one_le_cos t
    have hs := sq_nonneg (Real.sin t)
    fin_cases i
    · simp [hopfWithCircleCurve, xyCircle]
      nlinarith
    · simp [hopfWithCircleCurve, xzCircle]
      nlinarith
    · exact absurd rfl hi

/-- Example.  The sheared trivial link is a split link, although no round sphere has one of its
two components inside and the other outside: the isotopy in the definition is needed. -/
theorem isSplitLink_shearedUnlink :
    shearedUnlink.IsSplitLink ∧
      ¬ ∃ (p : EuclideanSpace ℝ (Fin 3)) (r : ℝ) (S : Set (Fin 2)), S.Nonempty ∧ Sᶜ.Nonempty ∧
        (∀ i ∈ S, ∀ t, dist (shearedUnlink i t) p < r) ∧
          ∀ i ∉ S, ∀ t, r < dist (shearedUnlink i t) p := by
  refine ⟨⟨unlink 2, 0, 3 / 2, {i | (i : ℕ) = 0}, shearedUnlink_isotopic_unlink, ⟨0, rfl⟩,
    ⟨1, by simp⟩, fun i hi t => dist_unlink_zero_lt 2 i hi t,
    fun i hi t => lt_dist_unlink_zero 2 i hi t⟩, ?_⟩
  rintro ⟨p, r, S, ⟨i, hi⟩, ⟨j, hj⟩, h1, h2⟩
  exact shearedUnlink_not_separated_by_sphere p r i j (fun hij => hj (hij ▸ hi)) (h1 i hi)
    (h2 j hj)

/-- The sheared trivial link is split although no plane separates its two components as they lie
in `ℝ³`: a ball cannot be traded for a plane unless the link may be moved. -/
theorem shearedUnlink_not_separated_by_plane :
    ¬ ∃ (v : EuclideanSpace ℝ (Fin 3)) (c : ℝ) (S : Set (Fin 2)), S.Nonempty ∧ Sᶜ.Nonempty ∧
      (∀ i ∈ S, ∀ t, inner ℝ v (shearedUnlink i t) < c) ∧
        ∀ i ∉ S, ∀ t, c < inner ℝ v (shearedUnlink i t) := by
  rintro ⟨v, c, S, ⟨i, hi⟩, ⟨j, hj⟩, h1, h2⟩
  exact shearedUnlink_not_separated v c i j (fun hij => hj (hij ▸ hi)) (h1 i hi) (h2 j hj)

/-! ### Planes -/

/-- A split link is split by a plane: a homeomorphism of `ℝ³` carries some of its components to
one side of a plane and the others to the other side. -/
theorem exists_homeomorph_inner_lt_of_isSplitLink {n : ℕ}
    {L : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n}
    (h : L.IsSplitLink) :
    ∃ (g : EuclideanSpace ℝ (Fin 3) ≃ₜ EuclideanSpace ℝ (Fin 3)) (v : EuclideanSpace ℝ (Fin 3))
      (c : ℝ) (S : Set (Fin n)), v ≠ 0 ∧ S.Nonempty ∧ Sᶜ.Nonempty ∧
        (∀ i ∈ S, ∀ t, inner ℝ v (g (L i t)) < c) ∧ ∀ i ∉ S, ∀ t, c < inner ℝ v (g (L i t)) :=
  h.exists_homeomorph_inner_lt

/-- The form with a plane.  A link that an isotopy brings into a position in which a plane has
some of the components on one side and the others on the other side is a split link. -/
theorem isSplitLink_of_isotopic_of_forall_inner_lt {n : ℕ}
    {L L' : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n}
    (h : L.IsotopicB L') (v : EuclideanSpace ℝ (Fin 3)) (c : ℝ) (S : Set (Fin n))
    (hS : S.Nonempty) (hS' : Sᶜ.Nonempty) (h1 : ∀ i ∈ S, ∀ t, inner ℝ v (L' i t) < c)
    (h2 : ∀ i ∉ S, ∀ t, c < inner ℝ v (L' i t)) : L.IsSplitLink :=
  h.isSplitLink_iff.2 (Link.isSplitLink_of_forall_inner_lt v c S hS hS' h1 h2)

/-- Value.  The trivial link with `n` components is a split link exactly when `n ≥ 2`. -/
theorem isSplitLink_unlink_iff (n : ℕ) : (unlink n).IsSplitLink ↔ 2 ≤ n :=
  ⟨fun h => h.two_le, isSplitLink_unlink n⟩

/-! ### Non-examples -/

/-- The complex function `(x, y, z) ↦ (√(x² + y²) - 1) + i z` on `ℝ³`: it vanishes exactly on the
unit circle of the plane `z = 0`, and it measures how a loop winds around that circle. -/
noncomputable def circleFunction (p : EuclideanSpace ℝ (Fin 3)) : ℂ :=
  ((Real.sqrt (p 0 ^ 2 + p 1 ^ 2) - 1 : ℝ) : ℂ) + ((p 2 : ℝ) : ℂ) * Complex.I

theorem continuous_circleFunction : Continuous circleFunction := by
  have h0 : Continuous fun p : EuclideanSpace ℝ (Fin 3) => p 0 :=
    (EuclideanSpace.proj (0 : Fin 3)).continuous
  have h1 : Continuous fun p : EuclideanSpace ℝ (Fin 3) => p 1 :=
    (EuclideanSpace.proj (1 : Fin 3)).continuous
  have h2 : Continuous fun p : EuclideanSpace ℝ (Fin 3) => p 2 :=
    (EuclideanSpace.proj (2 : Fin 3)).continuous
  have hre : Continuous fun p : EuclideanSpace ℝ (Fin 3) => Real.sqrt (p 0 ^ 2 + p 1 ^ 2) - 1 :=
    (Real.continuous_sqrt.comp ((h0.pow 2).add (h1.pow 2))).sub continuous_const
  exact (Complex.continuous_ofReal.comp hre).add
    ((Complex.continuous_ofReal.comp h2).mul continuous_const)

theorem circleFunction_re (p : EuclideanSpace ℝ (Fin 3)) :
    (circleFunction p).re = Real.sqrt (p 0 ^ 2 + p 1 ^ 2) - 1 := by
  simp [circleFunction]

theorem circleFunction_im (p : EuclideanSpace ℝ (Fin 3)) : (circleFunction p).im = p 2 := by
  simp [circleFunction]

/-- The zeros of the circle function lie on the first component of the Hopf link. -/
theorem mem_range_hopfLink_of_circleFunction_eq_zero (p : EuclideanSpace ℝ (Fin 3))
    (hp : circleFunction p = 0) : p ∈ Set.range (hopfLink 0) := by
  have hre : Real.sqrt (p 0 ^ 2 + p 1 ^ 2) - 1 = 0 := by
    rw [← circleFunction_re, hp, Complex.zero_re]
  have him : p 2 = 0 := by
    rw [← circleFunction_im, hp, Complex.zero_im]
  have hsq : p 0 ^ 2 + p 1 ^ 2 = 1 := by
    have h1 : Real.sqrt (p 0 ^ 2 + p 1 ^ 2) = 1 := by linarith
    have h2 := Real.sq_sqrt (by positivity : (0 : ℝ) ≤ p 0 ^ 2 + p 1 ^ 2)
    rw [h1] at h2
    linarith
  have hnorm : ‖(⟨p 0, p 1⟩ : ℂ)‖ = 1 := by
    have h1 : ‖(⟨p 0, p 1⟩ : ℂ)‖ ^ 2 = 1 := by
      rw [Complex.sq_norm, Complex.normSq_mk]
      nlinarith
    have h2 : 0 ≤ ‖(⟨p 0, p 1⟩ : ℂ)‖ := norm_nonneg _
    nlinarith
  have hz0 : (⟨p 0, p 1⟩ : ℂ) ≠ 0 := by
    intro h0
    rw [h0, norm_zero] at hnorm
    exact zero_ne_one hnorm
  have hcos : Real.cos (Complex.arg ⟨p 0, p 1⟩) = p 0 := by
    rw [Complex.cos_arg hz0, hnorm, div_one]
  have hsin : Real.sin (Complex.arg ⟨p 0, p 1⟩) = p 1 := by
    rw [Complex.sin_arg, hnorm, div_one]
  refine ⟨Complex.arg ⟨p 0, p 1⟩, ?_⟩
  rw [hopfLink_apply, hopfCurve_zero]
  ext i
  fin_cases i
  · simpa [unknotCurve] using hcos
  · simpa [unknotCurve] using hsin
  · simpa [unknotCurve] using him.symm

/-- On the second component of the Hopf link the circle function is `t ↦ exp (i t)`: the second
component winds once around the first. -/
theorem circleFunction_hopfLink_one (t : ℝ) :
    circleFunction (hopfLink 1 t) = 1 * Complex.exp (t * Complex.I) := by
  rw [hopfLink_apply, hopfCurve_one, one_mul, Complex.exp_mul_I]
  have h1 : 0 ≤ 1 + Real.cos t := by linarith [Real.neg_one_le_cos t]
  apply Complex.ext
  · simp [circleFunction, xzCircle, Real.sqrt_sq h1, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  · simp [circleFunction, xzCircle, ← Complex.ofReal_cos, ← Complex.ofReal_sin]

/-- Non-example.  The Hopf link is not a split link. -/
theorem not_isSplitLink_hopfLink : ¬ hopfLink.IsSplitLink :=
  Link.not_isSplitLink_of_winding hopfLink continuous_circleFunction
    mem_range_hopfLink_of_circleFunction_eq_zero circleFunction_hopfLink_one

/-- The Hopf link is not equivalent to the trivial link with two components, whatever the
orientations and the numbers of the components: the trivial link is split and the Hopf link is
not. -/
theorem hopfLink_not_unorientedEquivalent_unlink :
    ¬ hopfLink.UnorientedEquivalent (unlink 2) := fun h => by
  obtain ⟨σ, ε, hσ⟩ := h.symm
  refine not_isSplitLink_hopfLink (hσ.isSplitLink_iff.1 ?_)
  refine ⟨_, (0 : EuclideanSpace ℝ (Fin 3)), 3 / 2, σ ⁻¹' {i | (i : ℕ) = 0},
    Link.IsotopicB.refl _, ⟨σ.symm 0, by simp⟩, ⟨σ.symm 1, by simp⟩,
    fun i hi t => dist_unlink_zero_lt 2 _ hi _, fun i hi t => lt_dist_unlink_zero 2 _ hi _⟩

/-- Non-example.  A link with at most one component is not a split link: a ball cannot have a
component inside and another one outside. -/
theorem not_isSplitLink_of_le_one {n : ℕ}
    (L : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n) (hn : n ≤ 1) :
    ¬ L.IsSplitLink := by
  rintro ⟨L', p, r, S, -, ⟨i, hi⟩, ⟨j, hj⟩, -, -⟩
  have hij : i = j := Fin.ext (by have := i.isLt; have := j.isLt; omega)
  exact hj (hij ▸ hi)

/-- Non-examples.  The unknot and the left-handed trefoil are not split links. -/
theorem not_isSplitLink_unknot_leftTrefoil :
    ¬ unknot.IsSplitLink ∧ ¬ leftTrefoil.IsSplitLink :=
  ⟨not_isSplitLink_of_le_one _ le_rfl, not_isSplitLink_of_le_one _ le_rfl⟩

/-- The Hopf link inside the Hopf link with a distant circle is not split, although the whole
link is: a sublink of a split link need not be split. -/
theorem not_isSplitLink_sublink_hopfWithCircle :
    hopfWithCircle.IsSplitLink ∧
      ¬ (hopfWithCircle.sublink (Fin.castLEEmb (by norm_num : 2 ≤ 3))).IsSplitLink := by
  refine ⟨isSplitLink_hopfWithCircle, ?_⟩
  rw [hopfWithCircle_sublink]
  exact not_isSplitLink_hopfLink

/-! ### Isotopy, numbering and orientation -/

/-- Property.  Isotopic links are split links together. -/
theorem isSplitLink_iff_of_isotopic {n : ℕ}
    {L L' : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n}
    (h : L.IsotopicB L') : L.IsSplitLink ↔ L'.IsSplitLink := by
  constructor
  · rintro ⟨L'', p, r, S, hiso, hS, hS', h1, h2⟩
    exact ⟨L'', p, r, S, h.symm.trans hiso, hS, hS', h1, h2⟩
  · rintro ⟨L'', p, r, S, hiso, hS, hS', h1, h2⟩
    exact ⟨L'', p, r, S, h.trans hiso, hS, hS', h1, h2⟩

/-- No link isotopic to the Hopf link is a split link. -/
theorem not_isSplitLink_of_isotopic_hopfLink
    {L : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 2}
    (h : hopfLink.IsotopicB L) : ¬ L.IsSplitLink := fun hL =>
  not_isSplitLink_hopfLink ((isSplitLink_iff_of_isotopic h).2 hL)

/-- Property.  Renumbering the components keeps a split link split: the property is one of the
link up to equivalence, whatever the numbering. -/
theorem isSplitLink_reindex {n : ℕ}
    {L : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n}
    (σ : Equiv.Perm (Fin n)) (h : L.IsSplitLink) : (L.reindex σ).IsSplitLink := by
  obtain ⟨L', p, r, S, hiso, ⟨i, hi⟩, ⟨j, hj⟩, h1, h2⟩ := h
  refine ⟨L'.reindex σ, p, r, σ ⁻¹' S, hiso.reindex σ, ⟨σ.symm i, ?_⟩, ⟨σ.symm j, ?_⟩,
    fun k hk t => ?_, fun k hk t => ?_⟩
  · simpa using hi
  · simpa using hj
  · rw [Link.reindex_apply]
    exact h1 _ hk t
  · rw [Link.reindex_apply]
    exact h2 _ hk t

/-- Property.  Reversing the orientations of some components keeps a split link split. -/
theorem isSplitLink_reorient {n : ℕ}
    {L : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n}
    (ε : Fin n → Bool) (h : L.IsSplitLink) : (L.reorient ε).IsSplitLink := by
  obtain ⟨L', p, r, S, hiso, hS, hS', h1, h2⟩ := h
  refine ⟨L'.reorient ε, p, r, S, hiso.reorient ε, hS, hS', fun k hk t => ?_,
    fun k hk t => ?_⟩
  · rw [Link.reorient_apply]
    exact h1 k hk _
  · rw [Link.reorient_apply]
    exact h2 k hk _

/-! ### Unions of links in disjoint balls -/

/-- Example of the source, in general.  The union of two links, each with at least one
component, that lie in two disjoint closed balls is a split link: a sphere about the centre of
the first ball has the whole first link inside and the whole second link outside. -/
theorem isSplitLink_append {m n : ℕ}
    (K₁ : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) m)
    (K₂ : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n)
    (hm : 0 < m) (hn : 0 < n) {p₁ p₂ : EuclideanSpace ℝ (Fin 3)} {r₁ r₂ : ℝ}
    (hd : Disjoint (Metric.closedBall p₁ r₁) (Metric.closedBall p₂ r₂))
    (h₁ : ∀ i t, K₁ i t ∈ Metric.closedBall p₁ r₁)
    (h₂ : ∀ j t, K₂ j t ∈ Metric.closedBall p₂ r₂) :
    (K₁.append K₂ fun i j s t h =>
      Set.disjoint_left.1 hd (h₁ i s) (h ▸ h₂ j t)).IsSplitLink := by
  have hr₁ : 0 ≤ r₁ := le_trans dist_nonneg (Metric.mem_closedBall.1 (h₁ ⟨0, hm⟩ 0))
  have hr₂ : 0 ≤ r₂ := le_trans dist_nonneg (Metric.mem_closedBall.1 (h₂ ⟨0, hn⟩ 0))
  obtain ⟨r, hin, hout⟩ := Link.exists_forall_dist_lt_of_disjoint_closedBall hd hr₁ hr₂
  refine ⟨_, p₁, r, Set.range (Fin.castAdd n), Link.IsotopicB.refl _, ⟨_, ⟨⟨0, hm⟩, rfl⟩⟩,
    ⟨Fin.natAdd m ⟨0, hn⟩, ?_⟩, ?_, fun k => ?_⟩
  · rintro ⟨i, hi⟩
    have := congrArg Fin.val hi
    simp at this
    omega
  · rintro _ ⟨i, rfl⟩ t
    rw [Link.append_castAdd]
    exact hin _ (h₁ i t)
  · refine Fin.addCases (fun i hk => ?_) (fun j _ t => ?_) k
    · exact absurd ⟨i, rfl⟩ hk
    · rw [Link.append_natAdd]
      exact hout _ (h₂ j t)

/-- Example of the source, in general.  Any two links of `ℝ³` that both have components have a
union that is a split link: a link whose first components form a link isotopic to the first and
whose last components form a link isotopic to the second, and which is a split link. -/
theorem exists_isSplitLink_sublink_isotopic {m n : ℕ}
    (L₁ : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) m)
    (L₂ : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n)
    (hm : 0 < m) (hn : 0 < n) :
    ∃ L : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) (m + n),
      (L.sublink (Fin.castAddEmb n)).IsotopicB L₁ ∧
        (L.sublink (Fin.natAddEmb m)).IsotopicB L₂ ∧ L.IsSplitLink := by
  obtain ⟨K₁, hK₁, hb₁⟩ := L₁.exists_isotopic_forall_mem_closedBall 0 (by norm_num : (0 : ℝ) < 3)
  obtain ⟨K₂, hK₂, hb₂⟩ :=
    L₂.exists_isotopic_forall_mem_closedBall !₂[(10 : ℝ), 0, 0] (by norm_num : (0 : ℝ) < 3)
  refine ⟨_, ?_, ?_, isSplitLink_append K₁ K₂ hm hn disjoint_closedBall_zero_ten hb₁ hb₂⟩
  · rw [Link.sublink_castAddEmb_append]
    exact hK₁.symm
  · rw [Link.sublink_natAddEmb_append]
    exact hK₂.symm

/-- Example.  Two distant Hopf links form a split link, with two components on either side of a
sphere; but no ball splits off a single component: in no link isotopic to it does a ball contain
exactly one of the four components and miss the three others, since that component and the other
circle of its Hopf link would form a split link isotopic to the Hopf link.  The set of
components inside the ball cannot be required to be a single component. -/
theorem isSplitLink_twoHopfLinks :
    twoHopfLinks.IsSplitLink ∧
      ¬ ∃ (L' : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) (2 + 2))
        (p : EuclideanSpace ℝ (Fin 3)) (r : ℝ) (i : Fin (2 + 2)), twoHopfLinks.IsotopicB L' ∧
          (∀ t, dist (L' i t) p < r) ∧ ∀ j, j ≠ i → ∀ t, r < dist (L' j t) p := by
  refine ⟨isSplitLink_append hopfLink (hopfLink.translate !₂[(10 : ℝ), 0, 0]) two_pos two_pos
    disjoint_closedBall_zero_ten hopfLink_mem_closedBall hopfLink_translate_mem_closedBall, ?_⟩
  rintro ⟨L', p, r, i, hiso, hin, hout⟩
  -- the component inside the ball and the other circle of its Hopf link form a split link
  have key : ∀ (f : Fin 2 ↪ Fin (2 + 2)) (a : Fin 2), f a = i →
      (L'.sublink f).IsSplitLink := fun f a ha => by
    obtain ⟨b, hb⟩ : ∃ b : Fin 2, b ≠ a := by
      fin_cases a
      · exact ⟨1, by decide⟩
      · exact ⟨0, by decide⟩
    refine ⟨L'.sublink f, p, r, {a}, Link.IsotopicB.refl _, ⟨a, rfl⟩, ⟨b, hb⟩,
      fun k hk t => ?_, fun k hk t => ?_⟩
    · rw [Set.mem_singleton_iff] at hk
      subst hk
      show dist (L' (f k) t) p < r
      rw [ha]
      exact hin t
    · show r < dist (L' (f k) t) p
      exact hout (f k) (fun h => hk (f.injective (h.trans ha.symm))) t
  refine Fin.addCases (motive := fun k => k = i → False) (fun a ha => ?_) (fun a ha => ?_) i rfl
  · refine not_isSplitLink_of_isotopic_hopfLink ?_ (key (Fin.castAddEmb 2) a ha)
    rw [← twoHopfLinks_sublink_castAddEmb]
    exact hiso.sublink _
  · refine not_isSplitLink_of_isotopic_hopfLink ?_ (key (Fin.natAddEmb 2) a ha)
    exact twoHopfLinks_sublink_natAddEmb_isotopic.symm.trans (hiso.sublink _)

end Knot.SplitLinkSanity
