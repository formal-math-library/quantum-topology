/-
Tests for the linking numbers of links in `ℝ³` and in the 3-sphere, the linking matrix and
algebraically split links.
-/
import Canon.Knot.LinkingNumber
import Canon.Knot.Standard
import Canon.Lemmas.Analysis.GaussLinking.CubeLinking
import Canon.Lemmas.Analysis.GaussLinking.Similarity
import Canon.Lemmas.Diagram.ProjectionCrossings
import Canon.Lemmas.Knot.Isotopy
import Canon.Lemmas.Knot.LinkingHomology
import Canon.Lemmas.Knot.LinkingIntegral
import Canon.Lemmas.Knot.LinkingJump
import Canon.Lemmas.Knot.Sphere
import Canon.Lemmas.Knot.SplitExamples
import Canon.Lemmas.Knot.StereographicLinking
import Canon.Lemmas.Knot.TubePushOff

/-!
# Tests for linking numbers

* Values: the two components of the Hopf link `t ↦ (cos t, sin t, 0)`, `t ↦ (1 + cos t, 0, sin t)`
  have linking number `-1` (the second circle passes downwards through the disc bounded by the
  first), in either order; the components of a trivial link have linking number `0`; the Hopf
  link with a distant circle, a link with three components, has linking numbers `-1`, `0`, `0`.
* The definition by a spanning disc: the linking number is the number of points, counted with
  signs, in which a disc spanned by the first component meets the second
  (`linkingNumber_eq_sum_sign_of_disc`); it is `0` when the disc misses the second component, in
  particular for two components on different sides of a plane; for the Hopf link the flat disc of
  the first circle meets the second circle once, negatively (`exists_disc_hopfLink`).
* The definition by homology: if the class of the second component in the abelianised fundamental
  group of the complement of the first is the `k`-th power of the class of a positively oriented
  meridian of the first, the linking number is `k` (`linkingNumber_eq_of_abelianization_eq`).
* Properties: the linking number is symmetric, vanishes on the diagonal, is an isotopy invariant,
  is equal to the Gauss integral divided by `4π` (nothing is lost by taking the nearest integer;
  the integral is written out in `linkingNumber_eq_integral_det`),
  changes sign when one of the two components is reversed and under the mirror image, and is read
  on the chosen components of a sublink.  In the vertical projection of the link it is the sum of
  the local writhes of the crossings at which the first component passes over the second, the sum
  of those at which the second passes over the first, and half the sum over all crossings between
  the two.
* In the 3-sphere: the linking number of the image of a link of `ℝ³` is the linking number in
  `ℝ³`; it is an isotopy invariant and does not depend on the link of `ℝ³` chosen to compute it;
  the great circle `t ↦ (e^{it}, 0)` and the parallel `t ↦ (e^{it}, e^{ikt}) / √2` of its `k` times
  twisted tube have linking number `k`, so that two fibres of the Hopf fibration have linking
  number `+1`.
* Linking matrix: entries, the matrix of the Hopf link with framings `a`, `b` and its determinant
  `a b - 1`, the matrix of the great circle with a twisted parallel, the matrix with three rows
  of the Hopf link with a distant circle, trivial links have diagonal linking matrix, relabelling
  the components permutes rows and columns.  When the framings are the linking numbers of the
  components with their parallels in a tube, every entry is the linking number of a component
  with the parallel push-off of a component (`linkingMatrix_eq_sphereLinkingNumber_parallelPair`).
  A link with three components has the linking numbers `2`, `0`, `0` and, for the framings `6`,
  `0`, `-1`, the linking matrix with the rows `(6, 2, 0)`, `(2, 0, 0)`, `(0, 0, -1)`
  (`exists_link_linkingNumber_two_zero_zero`).
* Algebraically split links: trivial links and knots are, the Hopf link is not, the great circle
  with its `k` times twisted parallel is exactly for `k = 0`; a link with four components has
  total linking number `0` and is not algebraically split.
* Total linking number: the values on the Hopf link and on trivial links; for two components it
  is the linking number, for three the sum of the three linking numbers; it does not depend on the
  order of the components.

The examples are also stated with their curves written out (`exists_link_linkingNumber_eq_neg_one`,
`exists_link_linkingNumber_eq_one`, `exists_link_linkingNumber_eq_zero`,
`exists_link_sphereLinkingNumber_eq`, `exists_link_linkingMatrix_eq`,
`exists_link_linkingNumber_two_zero_zero`).

The proofs use the properties of the Gauss linking integral only, not the lemmas on the linking
number.
-/

namespace Knot

namespace LinkingNumberSanity

open scoped Manifold ContDiff EuclideanSpace
open Metric

variable {n : ℕ}

/-! ### The linking number in `ℝ³` -/

/-- The formula of Gauss holds exactly: for two different components the linking number is the
Gauss integral divided by `4π`, the integral itself being an integer multiple of `4π`. -/
theorem linkingNumber_cast (L : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n) {i j : Fin n}
    (hij : i ≠ j) :
    (L.linkingNumber i j : ℝ) = linkingIntegral (L i) (L j) / (4 * Real.pi) := by
  obtain ⟨m, hm⟩ := L.exists_int_linkingIntegral hij
  have hpi : (4 * Real.pi) ≠ 0 := by positivity
  rw [Link.linkingNumber, if_neg hij, curveLinkingNumber, hm, mul_div_cancel_left₀ _ hpi,
    round_intCast]

/-- Two different components whose Gauss integral is `4π m` have linking number `m`. -/
theorem linkingNumber_eq_of_linkingIntegral_eq (L : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n)
    {i j : Fin n} (hij : i ≠ j) {m : ℤ} (h : linkingIntegral (L i) (L j) = 4 * Real.pi * m) :
    L.linkingNumber i j = m := by
  have hpi : (4 * Real.pi) ≠ 0 := by positivity
  have h1 := linkingNumber_cast L hij
  rw [h, mul_div_cancel_left₀ _ hpi] at h1
  exact_mod_cast h1

/-- The formula of Gauss written out: for two different components the linking number is `1 / 4π`
times the integral over `[0, 2π]²` of the mixed product of the vector `L_j(t) - L_i(s)`, from a
point of the one component to a point of the other, with its derivatives `-L_i'(s)` in `s` and
`L_j'(t)` in `t`, divided by the cube of the length of that vector. -/
theorem linkingNumber_eq_integral_det (L : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n) {i j : Fin n}
    (hij : i ≠ j) :
    (L.linkingNumber i j : ℝ) = 1 / (4 * Real.pi) *
      ∫ s in (0 : ℝ)..2 * Real.pi, ∫ t in (0 : ℝ)..2 * Real.pi,
        Matrix.det (Matrix.of ![⇑(L j t - L i s), ⇑(-deriv (L i) s), ⇑(deriv (L j) t)]) /
          ‖L j t - L i s‖ ^ 3 := by
  have hd : ∀ (k : Fin n) (s : ℝ), deriv (fun s => coords3 (L k s)) s =
      coords3 (deriv (L k) s) := fun k s =>
    (coords3.hasFDerivAt.comp_hasDerivAt s
      ((L.contDiff k).differentiable (by simp) s).hasDerivAt).deriv
  rw [linkingNumber_cast L hij, linkingIntegral, GaussLinking.gaussLinking, div_eq_inv_mul,
    one_div]
  congr 1
  refine intervalIntegral.integral_congr fun s _ => intervalIntegral.integral_congr fun t _ => ?_
  simp only [hd, GaussLinking.gaussIntegrand]
  congr 1
  · simp only [GaussLinking.det3, coords3_apply, Matrix.det_fin_three, Matrix.of_apply,
      Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      PiLp.sub_apply, PiLp.neg_apply, Prod.fst_sub, Prod.snd_sub]
    ring
  · congr 1
    rw [EuclideanSpace.norm_eq]
    congr 1
    simp only [GaussLinking.dot3, coords3_apply, Fin.sum_univ_three, Real.norm_eq_abs, sq_abs,
      PiLp.sub_apply, Prod.fst_sub, Prod.snd_sub]
    ring

/-- A component has linking number `0` with itself. -/
theorem linkingNumber_self (L : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n) (i : Fin n) :
    L.linkingNumber i i = 0 := by
  simp [Link.linkingNumber]

/-- Example: the two components of the Hopf link have linking number `-1`. -/
theorem linkingNumber_hopfLink : hopfLink.linkingNumber 0 1 = -1 :=
  linkingNumber_eq_of_linkingIntegral_eq hopfLink (by decide) (m := -1)
    (by rw [linkingIntegral_hopfLink (by decide)]; push_cast; ring)

/-- The linking number is symmetric. -/
theorem linkingNumber_symm (L : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n) (i j : Fin n) :
    L.linkingNumber i j = L.linkingNumber j i := by
  by_cases hij : i = j
  · rw [hij]
  · apply Int.cast_injective (α := ℝ)
    rw [linkingNumber_cast L hij, linkingNumber_cast L (Ne.symm hij), L.linkingIntegral_symm hij]

/-- Example: the two components of the Hopf link, in the other order, have linking
number `-1` as well. -/
theorem linkingNumber_hopfLink_swap : hopfLink.linkingNumber 1 0 = -1 := by
  rw [linkingNumber_symm, linkingNumber_hopfLink]

/-- The two components of the Hopf link do not have linking number `0`, nor `1`. -/
theorem linkingNumber_hopfLink_ne : hopfLink.linkingNumber 0 1 ≠ 0 ∧
    hopfLink.linkingNumber 0 1 ≠ 1 := by
  rw [linkingNumber_hopfLink]
  decide

/-- Example: any two components of a trivial link have linking number `0`. -/
theorem linkingNumber_unlink (n : ℕ) (i j : Fin n) : (unlink n).linkingNumber i j = 0 := by
  by_cases hij : i = j
  · rw [hij, linkingNumber_self]
  · exact linkingNumber_eq_of_linkingIntegral_eq _ hij (m := 0)
      (by rw [linkingIntegral_unlink]; simp)

/-- The linking number is an isotopy invariant. -/
theorem linkingNumber_eq_of_isotopic {L L' : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n}
    (h : L.IsotopicB L') (i j : Fin n) : L.linkingNumber i j = L'.linkingNumber i j := by
  by_cases hij : i = j
  · rw [hij, linkingNumber_self, linkingNumber_self]
  · apply Int.cast_injective (α := ℝ)
    rw [linkingNumber_cast L hij, linkingNumber_cast L' hij, h.linkingIntegral_eq hij]

/-- Reversing the orientation of exactly one of two components changes the sign of their linking
number. -/
theorem linkingNumber_reorient_of_ne (L : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n)
    {ε : Fin n → Bool} {i j : Fin n} (h : ε i ≠ ε j) :
    (L.reorient ε).linkingNumber i j = -L.linkingNumber i j := by
  have hij : i ≠ j := fun hij => h (congrArg ε hij)
  apply Int.cast_injective (α := ℝ)
  rw [Int.cast_neg, linkingNumber_cast _ hij, linkingNumber_cast L hij,
    L.linkingIntegral_reorient_of_ne h, neg_div]

/-- Reversing the orientation of all components does not change the linking numbers. -/
theorem linkingNumber_reverse (L : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n) (i j : Fin n) :
    L.reverse.linkingNumber i j = L.linkingNumber i j := by
  by_cases hij : i = j
  · rw [hij, linkingNumber_self, linkingNumber_self]
  · apply Int.cast_injective (α := ℝ)
    rw [linkingNumber_cast _ hij, linkingNumber_cast L hij, L.linkingIntegral_reverse]

/-- The mirror image has the opposite linking numbers. -/
theorem linkingNumber_mirror (L : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n) (i j : Fin n) :
    L.mirror.linkingNumber i j = -L.linkingNumber i j := by
  by_cases hij : i = j
  · rw [hij, linkingNumber_self, linkingNumber_self, neg_zero]
  · apply Int.cast_injective (α := ℝ)
    rw [Int.cast_neg, linkingNumber_cast _ hij, linkingNumber_cast L hij,
      L.linkingIntegral_mirror, neg_div]

/-- The linking numbers of a sublink are those of the chosen components. -/
theorem linkingNumber_sublink {m : ℕ} (L : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n)
    (f : Fin m ↪ Fin n) (a b : Fin m) :
    (L.sublink f).linkingNumber a b = L.linkingNumber (f a) (f b) := by
  by_cases hab : a = b
  · rw [hab, linkingNumber_self, linkingNumber_self]
  · have hf : f a ≠ f b := fun h => hab (f.injective h)
    apply Int.cast_injective (α := ℝ)
    rw [linkingNumber_cast _ hab, linkingNumber_cast L hf, L.linkingIntegral_sublink]

/-- The linking numbers of a relabelled link are those of the link, read through the
relabelling. -/
theorem linkingNumber_reindex (L : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n)
    (σ : Equiv.Perm (Fin n)) (a b : Fin n) :
    (L.reindex σ).linkingNumber a b = L.linkingNumber (σ a) (σ b) :=
  linkingNumber_sublink L σ.toEmbedding a b

/-- Example: the Hopf link with its first component reversed has linking number `+1`. -/
theorem linkingNumber_reorient_hopfLink :
    (hopfLink.reorient ![true, false]).linkingNumber 0 1 = 1 := by
  rw [linkingNumber_reorient_of_ne _ (by decide), linkingNumber_hopfLink]
  rfl

/-- Example: the mirror image of the Hopf link has linking number `+1`. -/
theorem linkingNumber_mirror_hopfLink : hopfLink.mirror.linkingNumber 0 1 = 1 := by
  rw [linkingNumber_mirror, linkingNumber_hopfLink]
  rfl

/-- The Hopf link is not isotopic to the trivial link with two components: the linking numbers
differ. -/
theorem not_isotopic_hopfLink_unlink : ¬ hopfLink.IsotopicB (unlink 2) := by
  intro h
  have h1 := linkingNumber_eq_of_isotopic h 0 1
  rw [linkingNumber_hopfLink, linkingNumber_unlink] at h1
  exact absurd h1 (by decide)

/-- The Hopf link is not isotopic to its mirror image: the linking numbers differ. -/
theorem not_isotopic_hopfLink_mirror : ¬ hopfLink.IsotopicB hopfLink.mirror := by
  intro h
  have h1 := linkingNumber_eq_of_isotopic h 0 1
  rw [linkingNumber_mirror_hopfLink, linkingNumber_hopfLink] at h1
  exact absurd h1 (by decide)

/-- The formula by crossings: if the plane diagram `D` is the vertical projection of the link `L`,
then twice the linking number of two different components is the sum of the local writhes of the
crossings of `D` between the two corresponding curves.  So each crossing between the two
components counts `+1/2` or `-1/2`, according to its local writhe. -/
theorem two_mul_linkingNumber_eq_sum_localWrithe {D : Diagram.PlaneDiagram n}
    {L : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n} (hD : D.IsProjectionOf L) {i j : Fin n}
    (hij : i ≠ j) :
    2 * L.linkingNumber i j =
      ∑ᶠ p ∈ D.crossings ∩ (Set.range (D i) ∩ Set.range (D j)), D.localWrithe p := by
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  have h := linkingNumber_cast L hij
  rw [hD.linkingIntegral_eq hij] at h
  apply Int.cast_injective (α := ℝ)
  rw [Int.cast_mul, h]
  push_cast
  field_simp
  ring

/-- The formula by overcrossings: if the plane diagram `D` is the vertical projection of the link
`L`, the linking number of two different components is the sum of the local writhes of the
crossings at which the first of the two passes over the second. -/
theorem linkingNumber_eq_sum_localWrithe_over {D : Diagram.PlaneDiagram n}
    {L : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n} (hD : D.IsProjectionOf L) {i j : Fin n}
    (hij : i ≠ j) :
    L.linkingNumber i j =
      ∑ᶠ p ∈ {p | ∃ s t, D i s = p ∧ D j t = p ∧ D.IsOver i s}, D.localWrithe p :=
  linkingNumber_eq_of_linkingIntegral_eq L hij (hD.linkingIntegral_eq_over hij)

/-- The formula by undercrossings: the linking number of two different components is also the sum
of the local writhes of the crossings at which the second of the two passes over the first. -/
theorem linkingNumber_eq_sum_localWrithe_under {D : Diagram.PlaneDiagram n}
    {L : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n} (hD : D.IsProjectionOf L) {i j : Fin n}
    (hij : i ≠ j) :
    L.linkingNumber i j =
      ∑ᶠ p ∈ {p | ∃ s t, D i s = p ∧ D j t = p ∧ D.IsOver j t}, D.localWrithe p :=
  linkingNumber_eq_of_linkingIntegral_eq L hij (hD.linkingIntegral_eq_under hij)

/-- Two components of a link whose vertical projections do not cross have linking number `0`. -/
theorem linkingNumber_eq_zero_of_crossings_inter_eq_empty {D : Diagram.PlaneDiagram n}
    {L : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n} (hD : D.IsProjectionOf L) {i j : Fin n}
    (hij : i ≠ j) (h : D.crossings ∩ (Set.range (D i) ∩ Set.range (D j)) = ∅) :
    L.linkingNumber i j = 0 := by
  have h2 := two_mul_linkingNumber_eq_sum_localWrithe hD hij
  rw [h, finsum_mem_empty] at h2
  omega

/-! ### The definition by a spanning disc -/

/-- **The definition by a spanning disc.**  Let the closed curves `H u`, for `a ≤ u ≤ b` with
`a < 0 < b`, sweep out a disc spanned by the component `L i`: the curve `H a` is `L i`, the curve
`H b` is constant, and `H` is twice continuously differentiable.  Suppose that the disc meets the
component `L j` only along the curve `H 0`, at the finitely many points `H 0 p.1 = L j p.2` for
`p ∈ S`, and transversally.  Then the linking number of `L i` and `L j` is the number of these
points counted with signs: a point counts `+1` when the outward normal `-∂H/∂u` of the curve `H 0`
in the disc, the tangent `∂H/∂s` of that curve and the tangent of `L j` form a positive frame of
`ℝ³`, and `-1` otherwise. -/
theorem linkingNumber_eq_sum_sign_of_disc (L : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n)
    {i j : Fin n} (hij : i ≠ j) {H : ℝ → ℝ → EuclideanSpace ℝ (Fin 3)} {a b x₀ y₀ : ℝ}
    (ha : a < 0) (hb : 0 < b) (hH : ContDiff ℝ 2 fun p : ℝ × ℝ => H p.1 p.2)
    (hper : ∀ u s, H u (s + 2 * Real.pi) = H u s) (hHa : H a = L i) (hHb : ∀ s, H b s = H b 0)
    (S : Finset (ℝ × ℝ))
    (hSq : ∀ p ∈ S, p.1 ∈ Set.Ioo x₀ (x₀ + 2 * Real.pi) ∧ p.2 ∈ Set.Ioo y₀ (y₀ + 2 * Real.pi))
    (hS : ∀ p ∈ S, H 0 p.1 = L j p.2)
    (honly : ∀ u ∈ Set.Icc a b, ∀ s t, H u s = L j t → u = 0 ∧
      ∃ p ∈ S, (∃ m : ℤ, s = p.1 + m * (2 * Real.pi)) ∧ ∃ k : ℤ, t = p.2 + k * (2 * Real.pi))
    (hD : ∀ p ∈ S, Matrix.det (Matrix.of ![⇑(-deriv (fun v => H v p.1) 0), ⇑(deriv (H 0) p.1),
      ⇑(deriv (L j) p.2)]) ≠ 0) :
    (L.linkingNumber i j : ℝ) = ∑ p ∈ S, Real.sign (Matrix.det (Matrix.of
      ![⇑(-deriv (fun v => H v p.1) 0), ⇑(deriv (H 0) p.1), ⇑(deriv (L j) p.2)])) := by
  have hL : ContDiff ℝ 2 fun p : ℝ × ℝ => L j p.2 :=
    ((L.contDiff j).of_le ENat.LEInfty.out).comp contDiff_snd
  have htp : ∀ p : ℝ × ℝ, tripleProduct (deriv (H 0) p.1) (deriv (L j) p.2)
      (deriv (fun v => H v p.1) 0 - deriv (fun _ : ℝ => L j p.2) 0) =
      -Matrix.det (Matrix.of ![⇑(-deriv (fun v => H v p.1) 0), ⇑(deriv (H 0) p.1),
        ⇑(deriv (L j) p.2)]) := by
    intro p
    rw [deriv_const, sub_zero, tripleProduct]
    simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val, PiLp.neg_apply]
    ring
  have key := linkingIntegral_sub_eq_of_crossings (g₁ := H) (g₂ := fun _ => L j) ha hb hH hL hper
    (fun _ t => L.periodic j t) S hSq hS honly
    (fun p hp => by rw [htp p]; exact neg_ne_zero.2 (hD p hp))
  have hconst : linkingIntegral (fun _ => H b 0) (L j) = 0 :=
    GaussLinking.gaussLinking_const_left (2 * Real.pi) (fun t => coords3 (L j t))
      (coords3 (H b 0))
  simp only [htp, Real.sign_neg, Finset.sum_neg_distrib] at key
  rw [show H b = fun _ => H b 0 from funext hHb, hconst, hHa] at key
  have hpi : (4 * Real.pi) ≠ 0 := by positivity
  rw [linkingNumber_cast L hij, div_eq_iff hpi]
  linarith

/-- A component that bounds a disc disjoint from another component has linking number `0` with
it: if the closed curves `H u`, for `0 ≤ u ≤ 1`, shrink the component `L i = H 0` to the constant
curve `H 1` without meeting `L j`, then the linking number of `L i` and `L j` is `0`. -/
theorem linkingNumber_eq_zero_of_shrinks (L : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n)
    {i j : Fin n} {H : ℝ → ℝ → EuclideanSpace ℝ (Fin 3)}
    (hH : ContDiff ℝ 2 fun p : ℝ × ℝ => H p.1 p.2)
    (hper : ∀ u s, H u (s + 2 * Real.pi) = H u s) (h0 : H 0 = L i) (h1 : ∀ s, H 1 s = H 1 0)
    (hne : ∀ u ∈ Set.Icc (0 : ℝ) 1, ∀ s t, H u s ≠ L j t) : L.linkingNumber i j = 0 := by
  by_cases hij : i = j
  · rw [hij, linkingNumber_self]
  · refine linkingNumber_eq_of_linkingIntegral_eq L hij (m := 0) ?_
    have hL : ContDiff ℝ 2 fun p : ℝ × ℝ => L j p.2 :=
      ((L.contDiff j).of_le ENat.LEInfty.out).comp contDiff_snd
    have key := linkingIntegral_eq_of_disjoint_on_uIcc (g₁ := H) (g₂ := fun _ => L j) hH hL hper
      (fun _ t => L.periodic j t) (u := 0) (u' := 1)
      (fun v hv s t => hne v (by rwa [Set.uIcc_of_le zero_le_one] at hv) s t)
    have hconst : linkingIntegral (fun _ => H 1 0) (L j) = 0 :=
      GaussLinking.gaussLinking_const_left (2 * Real.pi) (fun t => coords3 (L j t))
        (coords3 (H 1 0))
    rw [h0] at key
    rw [key, show H 1 = fun _ => H 1 0 from funext h1, hconst]
    simp

/-- Two components on different sides of a plane have linking number `0`. -/
theorem linkingNumber_eq_zero_of_inner_lt (L : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n)
    {i j : Fin n} (v : EuclideanSpace ℝ (Fin 3)) (c : ℝ) (hi : ∀ s, inner ℝ v (L i s) < c)
    (hj : ∀ t, c < inner ℝ v (L j t)) : L.linkingNumber i j = 0 := by
  refine linkingNumber_eq_zero_of_shrinks L
    (H := fun u s => (1 - u) • L i s + u • L i 0) ?_ (fun u s => ?_) ?_ (fun s => ?_)
    (fun u hu s t h => ?_)
  · have hLi : ContDiff ℝ 2 fun p : ℝ × ℝ => L i p.2 :=
      ((L.contDiff i).of_le ENat.LEInfty.out).comp contDiff_snd
    exact ((contDiff_const.sub contDiff_fst).smul hLi).add (contDiff_fst.smul contDiff_const)
  · simp only [L.periodic i s]
  · funext s
    simp
  · simp
  · have h1 : inner ℝ v ((1 - u) • L i s + u • L i 0) < c := by
      rw [inner_add_right, inner_smul_right, inner_smul_right]
      rcases hu.2.eq_or_lt with h1 | h1
      · rw [h1]
        linarith [hi 0]
      · nlinarith [mul_pos (sub_pos.2 h1) (sub_pos.2 (hi s)),
          mul_nonneg hu.1 (sub_nonneg.2 (hi 0).le)]
    rw [h] at h1
    exact lt_irrefl _ (h1.trans (hj t))

/-- Example of the definition by a spanning disc, for the Hopf link `t ↦ (cos t, sin t, 0)`,
`t ↦ (1 + cos t, 0, sin t)`.  The circles `H u` of the plane `z = 0`, with centre
`(-(u + 2/3)/2, 0, 0)` and radius `1/3 - u`, sweep out the flat disc bounded by the first
component, from that component at `u = -2/3` to the point `(-1/2, 0, 0)` at `u = 1/3`.  The disc
meets the second component only in the origin, a point of the circle `H 0`, for the parameters
`s = 0` and `t = π` modulo `2π`.  There the outward normal of `H 0` in the disc is `(3/2, 0, 0)`,
the tangent of `H 0` is `(0, 1/3, 0)` and the tangent of the second component is `(0, 0, -1)`:
their determinant is `-1/2`, the second circle passes downwards through the disc, and the linking
number is the sign `-1` of this frame. -/
theorem exists_disc_hopfLink :
    ∃ H : ℝ → ℝ → EuclideanSpace ℝ (Fin 3),
      (∀ u s, H u s = !₂[(1 / 3 - u) * Real.cos s - (u + 2 / 3) / 2, (1 / 3 - u) * Real.sin s, 0]) ∧
      H (-(2 / 3)) = hopfLink 0 ∧ (∀ s, H (1 / 3) s = !₂[-(1 / 2), 0, 0]) ∧
      (∀ u ∈ Set.Icc (-(2 / 3) : ℝ) (1 / 3), ∀ s t, H u s = hopfLink 1 t →
        u = 0 ∧ (∃ m : ℤ, s = 0 + m * (2 * Real.pi)) ∧ ∃ k : ℤ, t = Real.pi + k * (2 * Real.pi)) ∧
      H 0 0 = hopfLink 1 Real.pi ∧
      Matrix.det (Matrix.of ![⇑(-deriv (fun v => H v 0) 0), ⇑(deriv (H 0) 0),
        ⇑(deriv (hopfLink 1) Real.pi)]) = -(1 / 2) ∧
      (hopfLink.linkingNumber 0 1 : ℝ) = Real.sign (Matrix.det (Matrix.of
        ![⇑(-deriv (fun v => H v 0) 0), ⇑(deriv (H 0) 0), ⇑(deriv (hopfLink 1) Real.pi)])) := by
  let e : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single (0 : Fin 3) (1 : ℝ)
  let H : ℝ → ℝ → EuclideanSpace ℝ (Fin 3) :=
    fun u s => (1 / 3 - u) • xyCircle 0 s - ((u + 2 / 3) / 2) • e
  have hform : ∀ u s, H u s =
      !₂[(1 / 3 - u) * Real.cos s - (u + 2 / 3) / 2, (1 / 3 - u) * Real.sin s, 0] := by
    intro u s
    ext k
    fin_cases k <;> simp [H, e, xyCircle]
  have hL0 : ∀ s, hopfLink 0 s = xyCircle 0 s := fun s => by
    change hopfCurve 0 s = _
    rw [hopfCurve_zero, unknotCurve_eq_xyCircle]
  have hL1 : ∀ t, hopfLink 1 t = xzCircle 1 t := fun t => by
    change hopfCurve 1 t = _
    rw [hopfCurve_one]
  have hL1' : (hopfLink 1 : ℝ → EuclideanSpace ℝ (Fin 3)) = xzCircle 1 := funext hL1
  have hHa : H (-(2 / 3)) = hopfLink 0 := by
    funext s
    rw [hL0]
    simp only [H]
    norm_num
  have hHb : ∀ s, H (1 / 3) s = !₂[-(1 / 2), 0, 0] := by
    intro s
    rw [hform]
    norm_num
  have honly : ∀ u ∈ Set.Icc (-(2 / 3) : ℝ) (1 / 3), ∀ s t, H u s = hopfLink 1 t →
      u = 0 ∧ (∃ m : ℤ, s = 0 + m * (2 * Real.pi)) ∧
        ∃ k : ℤ, t = Real.pi + k * (2 * Real.pi) := by
    intro u hu s t h
    rw [hform, hL1] at h
    have h0 : (1 / 3 - u) * Real.cos s - (u + 2 / 3) / 2 = 1 + Real.cos t :=
      congrFun (congrArg WithLp.ofLp h) 0
    have h1 : (1 / 3 - u) * Real.sin s = 0 := congrFun (congrArg WithLp.ofLp h) 1
    have h2 : 0 = Real.sin t := congrFun (congrArg WithLp.ofLp h) 2
    have hcs := Real.cos_le_one s
    have hcs' := Real.neg_one_le_cos s
    -- the second circle is met where `cos t = -1`
    have hct : Real.cos t = -1 := by
      rcases Real.sin_eq_zero_iff_cos_eq.1 h2.symm with hc | hc
      · rw [hc] at h0
        nlinarith [hu.1, hu.2,
          mul_le_mul_of_nonneg_left hcs (by linarith [hu.2] : (0 : ℝ) ≤ 1 / 3 - u)]
      · exact hc
    rw [hct] at h0
    have hu3 : u ≠ 1 / 3 := by
      intro hu3
      rw [hu3] at h0
      norm_num at h0
    have hss : Real.sin s = 0 := by
      rcases mul_eq_zero.1 h1 with h | h
      · exact absurd (by linarith : u = 1 / 3) hu3
      · exact h
    have hcs1 : Real.cos s = 1 := by
      rcases Real.sin_eq_zero_iff_cos_eq.1 hss with hc | hc
      · exact hc
      · rw [hc] at h0
        linarith [hu.2]
    rw [hcs1] at h0
    refine ⟨by linarith, ?_, ?_⟩
    · obtain ⟨m, hm⟩ := (Real.cos_eq_one_iff s).1 hcs1
      exact ⟨m, by rw [← hm]; ring⟩
    · have : Real.cos (t - Real.pi) = 1 := by rw [Real.cos_sub_pi, hct, neg_neg]
      obtain ⟨k, hk⟩ := (Real.cos_eq_one_iff _).1 this
      exact ⟨k, by linarith⟩
  have hH00 : H 0 0 = hopfLink 1 Real.pi := by
    rw [hform, hL1]
    ext k
    fin_cases k
    · simp [xzCircle]
      norm_num
    · simp [xzCircle]
    · simp [xzCircle]
  -- the three vectors of the frame at the point of intersection
  have hdu : deriv (fun v => H v 0) 0 = !₂[-(3 / 2), 0, 0] := by
    have h1 : HasDerivAt (fun v : ℝ => (1 / 3 - v) • xyCircle 0 0) (-xyCircle 0 0) 0 := by
      have := ((hasDerivAt_id (0 : ℝ)).const_sub (1 / 3)).smul_const (xyCircle 0 0)
      simpa using this
    have h2 : HasDerivAt (fun v : ℝ => ((v + 2 / 3) / 2) • e) ((1 / 2 : ℝ) • e) 0 := by
      have := (((hasDerivAt_id (0 : ℝ)).add_const (2 / 3)).div_const 2).smul_const e
      simpa using this
    have h3 : HasDerivAt (fun v => H v 0) (-xyCircle 0 0 - (1 / 2 : ℝ) • e) 0 := h1.sub h2
    rw [h3.deriv]
    ext k
    fin_cases k
    · simp [e, xyCircle]
      norm_num
    · simp [e, xyCircle]
    · simp [e, xyCircle]
  have hds : deriv (H 0) 0 = !₂[0, 1 / 3, 0] := by
    have h1 := (hasDerivAt_xyCircle 0 0).const_smul (1 / 3 - 0 : ℝ)
    have h2 := h1.sub_const (((0 + 2 / 3 : ℝ) / 2) • e)
    have h3 : HasDerivAt (H 0) ((1 / 3 - 0 : ℝ) • !₂[-Real.sin 0, Real.cos 0, 0]) 0 := h2
    rw [h3.deriv]
    ext k
    fin_cases k <;> simp
  have hdt : deriv (hopfLink 1) Real.pi = !₂[0, 0, -1] := by
    rw [hL1', (hasDerivAt_xzCircle 1 Real.pi).deriv]
    simp
  have hdet : Matrix.det (Matrix.of ![⇑(-deriv (fun v => H v 0) 0), ⇑(deriv (H 0) 0),
      ⇑(deriv (hopfLink 1) Real.pi)]) = -(1 / 2) := by
    rw [hdu, hds, hdt, Matrix.det_fin_three]
    simp
    norm_num
  refine ⟨H, hform, hHa, hHb, honly, hH00, hdet, ?_⟩
  have hcont : ContDiff ℝ 2 fun p : ℝ × ℝ => H p.1 p.2 :=
    ((contDiff_const.sub contDiff_fst).smul
      (((contDiff_xyCircle 0).of_le ENat.LEInfty.out).comp contDiff_snd)).sub
      (((contDiff_fst.add contDiff_const).div_const 2).smul contDiff_const)
  have key := linkingNumber_eq_sum_sign_of_disc hopfLink (i := 0) (j := 1) (by decide)
    (H := H) (a := -(2 / 3)) (b := 1 / 3) (x₀ := -Real.pi) (y₀ := 0) (by norm_num) (by norm_num)
    hcont (fun u s => by simp only [H, periodic_xyCircle 0 s]) hHa
    (fun s => by rw [hHb, hHb]) {((0 : ℝ), Real.pi)}
    (fun p hp => by
      rw [Finset.mem_singleton.1 hp]
      constructor <;> constructor <;> linarith [Real.pi_pos])
    (fun p hp => by rw [Finset.mem_singleton.1 hp]; exact hH00)
    (fun u hu s t h => by
      obtain ⟨h0, hm, hk⟩ := honly u hu s t h
      exact ⟨h0, (0, Real.pi), Finset.mem_singleton_self _, hm, hk⟩)
    (fun p hp => by
      rw [Finset.mem_singleton.1 hp, hdet]
      norm_num)
  rw [key, Finset.sum_singleton]

/-! ### Examples with explicit curves in `ℝ³` -/

/-- Example with explicit curves: there is a link in `ℝ³` whose two components are the circles
`t ↦ (cos t, sin t, 0)` and `t ↦ (1 + cos t, 0, sin t)`.  The second circle passes downwards
through the disc spanned by the first, and the linking number of the two is `-1`, in either
order. -/
theorem exists_link_linkingNumber_eq_neg_one :
    ∃ L : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 2,
      (∀ t, L 0 t = !₂[Real.cos t, Real.sin t, 0]) ∧
        (∀ t, L 1 t = !₂[1 + Real.cos t, 0, Real.sin t]) ∧
          L.linkingNumber 0 1 = -1 ∧ L.linkingNumber 1 0 = -1 :=
  ⟨hopfLink, fun t => (show hopfCurve 0 t = _ from if_pos rfl),
    fun t => (show hopfCurve 1 t = _ from if_neg (by decide)), linkingNumber_hopfLink,
    linkingNumber_hopfLink_swap⟩

/-- Example with explicit curves: when the second of the two circles is run through in the other
direction, `t ↦ (1 + cos t, 0, -sin t)`, it passes upwards through the disc spanned by the first
circle `t ↦ (cos t, sin t, 0)`, and the linking number is `+1`. -/
theorem exists_link_linkingNumber_eq_one :
    ∃ L : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 2,
      (∀ t, L 0 t = !₂[Real.cos t, Real.sin t, 0]) ∧
        (∀ t, L 1 t = !₂[1 + Real.cos t, 0, -Real.sin t]) ∧ L.linkingNumber 0 1 = 1 := by
  refine ⟨hopfLink.reorient ![false, true], fun t => (show hopfCurve 0 t = _ from if_pos rfl),
    fun t => ?_, ?_⟩
  · have h : (hopfLink.reorient ![false, true]) 1 t = hopfCurve 1 (-t) := rfl
    rw [h, hopfCurve, if_neg (by decide), Real.cos_neg, Real.sin_neg]
  · rw [linkingNumber_reorient_of_ne _ (by decide), linkingNumber_hopfLink]
    rfl

/-- Example with explicit curves: the unit circles of the plane `z = 0` with centres `(0, 0, 0)`
and `(3, 0, 0)` form a link, and their linking number is `0`. -/
theorem exists_link_linkingNumber_eq_zero :
    ∃ L : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 2,
      (∀ t, L 0 t = !₂[Real.cos t, Real.sin t, 0]) ∧
        (∀ t, L 1 t = !₂[3 + Real.cos t, Real.sin t, 0]) ∧ L.linkingNumber 0 1 = 0 := by
  refine ⟨unlink 2, fun t => ?_, fun t => ?_, linkingNumber_unlink 2 0 1⟩
  · have h : unlink 2 0 t = unlinkCurve ((0 : Fin 2) : ℕ) t := rfl
    rw [h, unlinkCurve]
    simp
  · have h : unlink 2 1 t = unlinkCurve ((1 : Fin 2) : ℕ) t := rfl
    rw [h, unlinkCurve]
    simp

/-- Example with three components: the Hopf link `t ↦ (cos t, sin t, 0)`,
`t ↦ (1 + cos t, 0, sin t)` together with the distant circle `t ↦ (10 + cos t, sin t, 0)`.  The
first two components have linking number `-1`, and the third has linking number `0` with each of
them. -/
theorem linkingNumber_hopfWithCircle :
    hopfWithCircle.linkingNumber 0 1 = -1 ∧ hopfWithCircle.linkingNumber 0 2 = 0 ∧
      hopfWithCircle.linkingNumber 1 2 = 0 := by
  refine ⟨?_, ?_, ?_⟩
  · have h := linkingNumber_sublink hopfWithCircle (Fin.castLEEmb (by norm_num : 2 ≤ 3)) 0 1
    rw [hopfWithCircle_sublink, linkingNumber_hopfLink] at h
    exact h.symm
  · refine linkingNumber_eq_zero_of_inner_lt _ (EuclideanSpace.single 0 (1 : ℝ)) 5
      (fun s => ?_) (fun t => ?_)
    · rw [EuclideanSpace.inner_single_left, hopfWithCircle_apply]
      have hc := Real.cos_le_one s
      simp [hopfWithCircleCurve, xyCircle]
      linarith
    · rw [EuclideanSpace.inner_single_left, hopfWithCircle_apply]
      have hc := Real.neg_one_le_cos t
      simp [hopfWithCircleCurve, xyCircle]
      linarith
  · refine linkingNumber_eq_zero_of_inner_lt _ (EuclideanSpace.single 0 (1 : ℝ)) 5
      (fun s => ?_) (fun t => ?_)
    · rw [EuclideanSpace.inner_single_left, hopfWithCircle_apply]
      have hc := Real.cos_le_one s
      simp [hopfWithCircleCurve, xzCircle]
      linarith
    · rw [EuclideanSpace.inner_single_left, hopfWithCircle_apply]
      have hc := Real.neg_one_le_cos t
      simp [hopfWithCircleCurve, xyCircle]
      linarith

/-! ### The total linking number -/

/-- For a link with two components the total linking number is their linking number. -/
theorem totalLinkingNumber_fin_two (L : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 2) :
    L.totalLinkingNumber = L.linkingNumber 0 1 := by
  simp [Link.totalLinkingNumber, Fin.sum_univ_two]

/-- For a link with three components the total linking number is the sum of the linking numbers
of the three pairs of components. -/
theorem totalLinkingNumber_fin_three (L : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 3) :
    L.totalLinkingNumber = L.linkingNumber 0 1 + L.linkingNumber 0 2 + L.linkingNumber 1 2 := by
  simp [Link.totalLinkingNumber, Fin.sum_univ_three]

/-- A knot has total linking number `0`. -/
theorem totalLinkingNumber_fin_one (L : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1) :
    L.totalLinkingNumber = 0 := by
  simp [Link.totalLinkingNumber]

/-- Example: the Hopf link has total linking number `-1`. -/
theorem totalLinkingNumber_hopfLink : hopfLink.totalLinkingNumber = -1 := by
  rw [totalLinkingNumber_fin_two, linkingNumber_hopfLink]

/-- Example: the Hopf link with a distant circle has total linking number `-1`. -/
theorem totalLinkingNumber_hopfWithCircle : hopfWithCircle.totalLinkingNumber = -1 := by
  obtain ⟨h01, h02, h12⟩ := linkingNumber_hopfWithCircle
  rw [totalLinkingNumber_fin_three, h01, h02, h12]
  rfl

/-- Example: a trivial link has total linking number `0`. -/
theorem totalLinkingNumber_unlink (n : ℕ) : (unlink n).totalLinkingNumber = 0 := by
  simp [Link.totalLinkingNumber, linkingNumber_unlink]

/-- Each unordered pair of components is counted once: twice the total linking number is the sum
of the linking numbers over all ordered pairs of components. -/
theorem two_mul_totalLinkingNumber (L : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n) :
    2 * L.totalLinkingNumber = ∑ i, ∑ j, L.linkingNumber i j := by
  have h1 : ∀ i j : Fin n, L.linkingNumber i j =
      (if i < j then L.linkingNumber i j else 0) + (if j < i then L.linkingNumber j i else 0) := by
    intro i j
    rcases lt_trichotomy i j with h | h | h
    · simp [h, not_lt_of_gt h]
    · simp [h, linkingNumber_self]
    · simp [h, not_lt_of_gt h, linkingNumber_symm L i j]
  have h2 : ∑ i, ∑ j, L.linkingNumber i j =
      (∑ i, ∑ j, if i < j then L.linkingNumber i j else 0)
        + ∑ i, ∑ j, if j < i then L.linkingNumber j i else 0 := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ => h1 i j
  rw [h2, Finset.sum_comm (f := fun i j => if j < i then L.linkingNumber j i else 0)]
  simp only [Link.totalLinkingNumber]
  ring

/-- The total linking number is an isotopy invariant. -/
theorem totalLinkingNumber_eq_of_isotopic {L L' : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n}
    (h : L.IsotopicB L') : L.totalLinkingNumber = L'.totalLinkingNumber := by
  simp only [Link.totalLinkingNumber, linkingNumber_eq_of_isotopic h]

/-- The mirror image has the opposite total linking number. -/
theorem totalLinkingNumber_mirror (L : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n) :
    L.mirror.totalLinkingNumber = -L.totalLinkingNumber := by
  simp only [Link.totalLinkingNumber, linkingNumber_mirror, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  split_ifs <;> simp

/-- Reversing the orientation of all components does not change the total linking number. -/
theorem totalLinkingNumber_reverse (L : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n) :
    L.reverse.totalLinkingNumber = L.totalLinkingNumber := by
  simp only [Link.totalLinkingNumber, linkingNumber_reverse]

/-- The total linking number does not depend on the order of the components. -/
theorem totalLinkingNumber_reindex (L : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n)
    (σ : Equiv.Perm (Fin n)) : (L.reindex σ).totalLinkingNumber = L.totalLinkingNumber := by
  have h := two_mul_totalLinkingNumber (L.reindex σ)
  simp only [linkingNumber_reindex] at h
  rw [Equiv.sum_comp σ fun i => ∑ j, L.linkingNumber i (σ j)] at h
  have h' : ∀ i, ∑ j, L.linkingNumber i (σ j) = ∑ j, L.linkingNumber i j :=
    fun i => Equiv.sum_comp σ fun j => L.linkingNumber i j
  simp only [h'] at h
  rw [← two_mul_totalLinkingNumber L] at h
  exact mul_left_cancel₀ two_ne_zero h

/-! ### The linking number in the 3-sphere -/

/-- The link of `ℝ³` used to compute a linking number in the 3-sphere does not matter. -/
theorem sphereLinkingNumber_eq_of_isotopic_toSphere
    {L : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n}
    {k : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n} (h : L.IsotopicB k.toSphere) (i j : Fin n) :
    L.sphereLinkingNumber i j = k.linkingNumber i j :=
  linkingNumber_eq_of_isotopic (Link.isotopic_of_isotopic_toSphere_both
    (Classical.choose_spec L.exists_isotopic_toSphere) h) i j

/-- On the image in the 3-sphere of a link of `ℝ³` the linking number is the one of `ℝ³`. -/
theorem sphereLinkingNumber_toSphere (k : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n)
    (i j : Fin n) : k.toSphere.sphereLinkingNumber i j = k.linkingNumber i j :=
  sphereLinkingNumber_eq_of_isotopic_toSphere (Link.IsotopicB.refl _) i j

/-- Example: the image of the Hopf link in the 3-sphere has linking number `-1`. -/
theorem sphereLinkingNumber_hopfLink : hopfLink.toSphere.sphereLinkingNumber 0 1 = -1 := by
  rw [sphereLinkingNumber_toSphere, linkingNumber_hopfLink]

/-- The image in the 3-sphere of the mirror image of a link of `ℝ³` has the opposite linking
numbers: reading a link of the 3-sphere through a chart of the opposite orientation changes the
sign of every linking number. -/
theorem sphereLinkingNumber_toSphere_mirror (k : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n)
    (i j : Fin n) :
    k.mirror.toSphere.sphereLinkingNumber i j = -k.toSphere.sphereLinkingNumber i j := by
  rw [sphereLinkingNumber_toSphere, sphereLinkingNumber_toSphere, linkingNumber_mirror]

/-- Example: the image of a trivial link in the 3-sphere has linking numbers `0`. -/
theorem sphereLinkingNumber_unlink (n : ℕ) (i j : Fin n) :
    (unlink n).toSphere.sphereLinkingNumber i j = 0 := by
  rw [sphereLinkingNumber_toSphere, linkingNumber_unlink]

/-- The linking number in the 3-sphere is an isotopy invariant. -/
theorem sphereLinkingNumber_eq_of_isotopic
    {L L' : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n} (h : L.IsotopicB L')
    (i j : Fin n) : L.sphereLinkingNumber i j = L'.sphereLinkingNumber i j := by
  obtain ⟨k, hk⟩ := L'.exists_isotopic_toSphere
  rw [sphereLinkingNumber_eq_of_isotopic_toSphere (h.trans hk),
    sphereLinkingNumber_eq_of_isotopic_toSphere hk]

/-- The linking number in the 3-sphere is symmetric. -/
theorem sphereLinkingNumber_symm (L : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n)
    (i j : Fin n) : L.sphereLinkingNumber i j = L.sphereLinkingNumber j i := by
  obtain ⟨k, hk⟩ := L.exists_isotopic_toSphere
  rw [sphereLinkingNumber_eq_of_isotopic_toSphere hk,
    sphereLinkingNumber_eq_of_isotopic_toSphere hk, linkingNumber_symm]

/-- In the 3-sphere too a component has linking number `0` with itself. -/
theorem sphereLinkingNumber_self (L : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n)
    (i : Fin n) : L.sphereLinkingNumber i i = 0 := by
  obtain ⟨k, hk⟩ := L.exists_isotopic_toSphere
  rw [sphereLinkingNumber_eq_of_isotopic_toSphere hk, linkingNumber_self]

/-- The images in the 3-sphere of the Hopf link and of the trivial link with two components are
not isotopic. -/
theorem not_isotopic_toSphere_hopfLink_unlink :
    ¬ hopfLink.toSphere.IsotopicB (unlink 2).toSphere := by
  intro h
  have h1 := sphereLinkingNumber_eq_of_isotopic h 0 1
  rw [sphereLinkingNumber_hopfLink, sphereLinkingNumber_unlink] at h1
  exact absurd h1 (by decide)

/-- Example: the great circle `t ↦ (e^{it}, 0)` of the 3-sphere and the parallel
`t ↦ (e^{it}, e^{ikt}) / √2` of its `k` times twisted tube have linking number `k`. -/
theorem sphereLinkingNumber_corePair_tube (k : ℤ) :
    ((SphereTube.tube k).corePair 0).sphereLinkingNumber 0 1 = k := by
  obtain ⟨k₀, hk₀, hI⟩ := SphereTube.exists_toSphere_eq_corePair_tube k
  rw [sphereLinkingNumber_eq_of_isotopic_toSphere (Link.IsotopicB.of_eq hk₀.symm),
    linkingNumber_eq_of_linkingIntegral_eq k₀ (by decide) hI]

/-- Example: the fibres `t ↦ (e^{it}, 0)` and `t ↦ (e^{it}, e^{it}) / √2` of the Hopf fibration
have linking number `+1`, not `-1`: this fixes the orientation of the 3-sphere. -/
theorem sphereLinkingNumber_hopf_fibres :
    ((SphereTube.tube 1).corePair 0).sphereLinkingNumber 0 1 = 1 :=
  sphereLinkingNumber_corePair_tube 1

/-- The great circle and the parallel of its untwisted tube are not linked, while every other
parallel is linked with the great circle. -/
theorem sphereLinkingNumber_corePair_tube_eq_zero_iff (k : ℤ) :
    ((SphereTube.tube k).corePair 0).sphereLinkingNumber 0 1 = 0 ↔ k = 0 := by
  rw [sphereLinkingNumber_corePair_tube]

/-- Every link of the 3-sphere whose components are the great circle `t ↦ (cos t, sin t, 0, 0)` and
the curve `t ↦ (cos t, sin t, cos (k t), sin (k t)) / √2` has linking number `k`. -/
theorem sphereLinkingNumber_of_greatCircle_parallel (k : ℤ)
    (L : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 2)
    (h0 : ∀ t, (L 0 t : EuclideanSpace ℝ (Fin 4)) = !₂[Real.cos t, Real.sin t, 0, 0])
    (h1 : ∀ t, (L 1 t : EuclideanSpace ℝ (Fin 4)) =
      (√2)⁻¹ • !₂[Real.cos t, Real.sin t, Real.cos (k * t), Real.sin (k * t)]) :
    L.sphereLinkingNumber 0 1 = k := by
  obtain ⟨k₀, hk₀, hI⟩ := L.exists_toSphere_eq_of_greatCircle_parallel k h0 h1
  rw [sphereLinkingNumber_eq_of_isotopic_toSphere (Link.IsotopicB.of_eq hk₀.symm),
    linkingNumber_eq_of_linkingIntegral_eq k₀ (by decide) hI]

/-- Example with explicit curves in the 3-sphere: for every integer `k` there is a link whose
components are the great circle `t ↦ (cos t, sin t, 0, 0)` and the curve
`t ↦ (cos t, sin t, cos (k t), sin (k t)) / √2`, and their linking number is `k`.  For `k = 1` the
two curves are the fibres `t ↦ e^{it} (1, 0)` and `t ↦ e^{it} (1, 1) / √2` of the Hopf fibration. -/
theorem exists_link_sphereLinkingNumber_eq (k : ℤ) :
    ∃ L : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 2,
      (∀ t, (L 0 t : EuclideanSpace ℝ (Fin 4)) = !₂[Real.cos t, Real.sin t, 0, 0]) ∧
        (∀ t, (L 1 t : EuclideanSpace ℝ (Fin 4)) =
          (√2)⁻¹ • !₂[Real.cos t, Real.sin t, Real.cos (k * t), Real.sin (k * t)]) ∧
          L.sphereLinkingNumber 0 1 = k := by
  refine ⟨(SphereTube.tube k).corePair 0, fun t => ?_, fun t => ?_,
    sphereLinkingNumber_corePair_tube k⟩
  · rw [Tube.corePair_zero]
    exact SphereTube.coe_greatCircle 0 t
  · rw [Tube.corePair_one]
    exact SphereTube.tubeFun_one k t

/-- The linking numbers of a sublink of a link in the 3-sphere are those of the chosen
components. -/
theorem sphereLinkingNumber_sublink {m : ℕ}
    (L : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n) (f : Fin m ↪ Fin n)
    (a b : Fin m) : (L.sublink f).sphereLinkingNumber a b = L.sphereLinkingNumber (f a) (f b) := by
  obtain ⟨k, hk⟩ := L.exists_isotopic_toSphere
  have h : (L.sublink f).IsotopicB (k.sublink f).toSphere := hk.sublink f
  rw [sphereLinkingNumber_eq_of_isotopic_toSphere h,
    sphereLinkingNumber_eq_of_isotopic_toSphere hk, linkingNumber_sublink]

/-- The linking numbers of a relabelled link in the 3-sphere are those of the link, read through
the relabelling. -/
theorem sphereLinkingNumber_reindex
    (L : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n) (σ : Equiv.Perm (Fin n))
    (a b : Fin n) : (L.reindex σ).sphereLinkingNumber a b = L.sphereLinkingNumber (σ a) (σ b) :=
  sphereLinkingNumber_sublink L σ.toEmbedding a b

/-- In the 3-sphere too, reversing the orientation of exactly one of two components changes the
sign of their linking number. -/
theorem sphereLinkingNumber_reorient_of_ne
    (L : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n) {ε : Fin n → Bool} {i j : Fin n}
    (h : ε i ≠ ε j) : (L.reorient ε).sphereLinkingNumber i j = -L.sphereLinkingNumber i j := by
  obtain ⟨k, hk⟩ := L.exists_isotopic_toSphere
  have h' : (L.reorient ε).IsotopicB (k.reorient ε).toSphere := hk.reorient ε
  rw [sphereLinkingNumber_eq_of_isotopic_toSphere h',
    sphereLinkingNumber_eq_of_isotopic_toSphere hk, linkingNumber_reorient_of_ne k h]

/-- In the 3-sphere too, reversing the orientation of all components does not change the linking
numbers. -/
theorem sphereLinkingNumber_reverse
    (L : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n) (i j : Fin n) :
    L.reverse.sphereLinkingNumber i j = L.sphereLinkingNumber i j := by
  obtain ⟨k, hk⟩ := L.exists_isotopic_toSphere
  have h' : L.reverse.IsotopicB k.reverse.toSphere := hk.reverse
  rw [sphereLinkingNumber_eq_of_isotopic_toSphere h',
    sphereLinkingNumber_eq_of_isotopic_toSphere hk, linkingNumber_reverse]

/-- A component of a link in the 3-sphere has the same linking number with the parallel
`t ↦ T j (t, 1)` of another component, taken in a tube `T` of the link, as with that component:
pushing a component off itself inside its tube does not change its linking numbers with the
other components. -/
theorem sphereLinkingNumber_parallelPair_of_ne
    {L : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n} (T : Tube L) {i j : Fin n}
    (h : i ≠ j) : (T.parallelPair i j).sphereLinkingNumber 0 1 = L.sphereLinkingNumber i j := by
  obtain ⟨e, h0, h1, hiso⟩ := T.exists_parallelPair_isotopic_sublink h
  rw [sphereLinkingNumber_eq_of_isotopic hiso 0 1, sphereLinkingNumber_sublink, h0, h1]

/-! ### The linking matrix -/

/-- The diagonal entries of the linking matrix are the framings. -/
theorem linkingMatrix_apply_self (L : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n)
    (f : Fin n → ℤ) (i : Fin n) : L.linkingMatrix f i i = f i := by
  simp [Link.linkingMatrix]

/-- The entries of the linking matrix off the diagonal are the linking numbers. -/
theorem linkingMatrix_apply_of_ne (L : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n)
    (f : Fin n → ℤ) {i j : Fin n} (hij : i ≠ j) :
    L.linkingMatrix f i j = L.sphereLinkingNumber i j := by
  simp [Link.linkingMatrix, hij]

/-- The linking matrix is symmetric. -/
theorem linkingMatrix_isSymm (L : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n)
    (f : Fin n → ℤ) : (L.linkingMatrix f).IsSymm := by
  refine Matrix.IsSymm.ext fun i j => ?_
  by_cases hij : i = j
  · rw [hij]
  · rw [linkingMatrix_apply_of_ne _ _ hij, linkingMatrix_apply_of_ne _ _ (Ne.symm hij),
      sphereLinkingNumber_symm]

/-- The linking matrix through parallel push-offs: let the framing `f i` of each component of a
link in the 3-sphere be its linking number with its parallel `t ↦ T i (t, 1)` in a tube `T`.
Then every entry of the linking matrix, on and off the diagonal, is a linking number: the entry
`(i, j)` is the linking number of the `i`-th component with the parallel push-off of the `j`-th
component, the second component of `T.parallelPair i j`. -/
theorem linkingMatrix_eq_sphereLinkingNumber_parallelPair
    {L : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n} (T : Tube L) (f : Fin n → ℤ)
    (hf : ∀ i, (T.corePair i).sphereLinkingNumber 0 1 = f i) (i j : Fin n) :
    L.linkingMatrix f i j = (T.parallelPair i j).sphereLinkingNumber 0 1 := by
  by_cases h : i = j
  · subst h
    rw [linkingMatrix_apply_self, T.parallelPair_self, hf]
  · rw [linkingMatrix_apply_of_ne L f h, sphereLinkingNumber_parallelPair_of_ne T h]

/-- The linking matrix of a link with two components, with framings `a` and `b`. -/
theorem linkingMatrix_fin_two (L : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 2)
    (a b : ℤ) :
    L.linkingMatrix ![a, b] =
      !![a, L.sphereLinkingNumber 0 1; L.sphereLinkingNumber 0 1, b] := by
  ext i j
  fin_cases i <;> fin_cases j
  · simpa using linkingMatrix_apply_self L ![a, b] 0
  · simpa using linkingMatrix_apply_of_ne L ![a, b] (i := 0) (j := 1) (by decide)
  · simpa using (linkingMatrix_apply_of_ne L ![a, b] (i := 1) (j := 0) (by decide)).trans
      (sphereLinkingNumber_symm L 1 0)
  · simpa using linkingMatrix_apply_self L ![a, b] 1

/-- Example: the linking matrix of the Hopf link with framings `a` and `b`. -/
theorem linkingMatrix_hopfLink (a b : ℤ) :
    hopfLink.toSphere.linkingMatrix ![a, b] = !![a, -1; -1, b] := by
  rw [linkingMatrix_fin_two, sphereLinkingNumber_hopfLink]

/-- Example: the linking matrix of the Hopf link with framings `a` and `b` has determinant
`a b - 1`. -/
theorem det_linkingMatrix_hopfLink (a b : ℤ) :
    (hopfLink.toSphere.linkingMatrix ![a, b]).det = a * b - 1 := by
  rw [linkingMatrix_hopfLink, Matrix.det_fin_two_of]
  ring

/-- Example: the linking matrix of the great circle and the parallel of its `k` times twisted
tube, with framings `a` and `b`. -/
theorem linkingMatrix_corePair_tube (k a b : ℤ) :
    ((SphereTube.tube k).corePair 0).linkingMatrix ![a, b] = !![a, k; k, b] := by
  rw [linkingMatrix_fin_two, sphereLinkingNumber_corePair_tube]

/-- Example: the linking matrix of a trivial link is the diagonal matrix of the framings. -/
theorem linkingMatrix_unlink (n : ℕ) (f : Fin n → ℤ) :
    (unlink n).toSphere.linkingMatrix f = Matrix.diagonal f := by
  ext i j
  by_cases hij : i = j
  · subst hij
    rw [linkingMatrix_apply_self, Matrix.diagonal_apply_eq]
  · rw [linkingMatrix_apply_of_ne _ _ hij, sphereLinkingNumber_unlink,
      Matrix.diagonal_apply_ne _ hij]

/-- Example with three components: the linking matrix of the Hopf link with a distant circle,
with framings `a`, `b` and `c`. -/
theorem linkingMatrix_hopfWithCircle (a b c : ℤ) :
    hopfWithCircle.toSphere.linkingMatrix ![a, b, c] = !![a, -1, 0; -1, b, 0; 0, 0, c] := by
  obtain ⟨h01, h02, h12⟩ := linkingNumber_hopfWithCircle
  have h10 := (linkingNumber_symm hopfWithCircle 1 0).trans h01
  have h20 := (linkingNumber_symm hopfWithCircle 2 0).trans h02
  have h21 := (linkingNumber_symm hopfWithCircle 2 1).trans h12
  ext i j
  fin_cases i <;> fin_cases j
  · simpa using linkingMatrix_apply_self hopfWithCircle.toSphere ![a, b, c] 0
  · simpa [sphereLinkingNumber_toSphere, h01] using
      linkingMatrix_apply_of_ne hopfWithCircle.toSphere ![a, b, c] (i := 0) (j := 1) (by decide)
  · simpa [sphereLinkingNumber_toSphere, h02] using
      linkingMatrix_apply_of_ne hopfWithCircle.toSphere ![a, b, c] (i := 0) (j := 2) (by decide)
  · simpa [sphereLinkingNumber_toSphere, h10] using
      linkingMatrix_apply_of_ne hopfWithCircle.toSphere ![a, b, c] (i := 1) (j := 0) (by decide)
  · simpa using linkingMatrix_apply_self hopfWithCircle.toSphere ![a, b, c] 1
  · simpa [sphereLinkingNumber_toSphere, h12] using
      linkingMatrix_apply_of_ne hopfWithCircle.toSphere ![a, b, c] (i := 1) (j := 2) (by decide)
  · simpa [sphereLinkingNumber_toSphere, h20] using
      linkingMatrix_apply_of_ne hopfWithCircle.toSphere ![a, b, c] (i := 2) (j := 0) (by decide)
  · simpa [sphereLinkingNumber_toSphere, h21] using
      linkingMatrix_apply_of_ne hopfWithCircle.toSphere ![a, b, c] (i := 2) (j := 1) (by decide)
  · simpa using linkingMatrix_apply_self hopfWithCircle.toSphere ![a, b, c] 2

/-- The linking matrix of a framed link is an isotopy invariant of the link. -/
theorem linkingMatrix_eq_of_isotopic
    {L L' : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n} (h : L.IsotopicB L')
    (f : Fin n → ℤ) : L.linkingMatrix f = L'.linkingMatrix f := by
  ext i j
  simp only [Link.linkingMatrix, Matrix.of_apply, sphereLinkingNumber_eq_of_isotopic h]

/-- Relabelling the components permutes the rows and the columns of the linking matrix. -/
theorem linkingMatrix_reindex (L : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n)
    (σ : Equiv.Perm (Fin n)) (f : Fin n → ℤ) :
    (L.reindex σ).linkingMatrix (f ∘ σ) = (L.linkingMatrix f).submatrix σ σ := by
  ext i j
  by_cases hij : i = j
  · subst hij
    rw [linkingMatrix_apply_self, Matrix.submatrix_apply, linkingMatrix_apply_self]
    rfl
  · have hσ : σ i ≠ σ j := fun h => hij (σ.injective h)
    rw [linkingMatrix_apply_of_ne _ _ hij, Matrix.submatrix_apply,
      linkingMatrix_apply_of_ne _ _ hσ, sphereLinkingNumber_reindex]

/-! ### Algebraically split links -/

/-- Example: trivial links are algebraically split. -/
theorem isAlgebraicallySplit_unlink (n : ℕ) : (unlink n).toSphere.IsAlgebraicallySplit :=
  fun i j _ => sphereLinkingNumber_unlink n i j

/-- The Hopf link is not algebraically split. -/
theorem not_isAlgebraicallySplit_hopfLink : ¬ hopfLink.toSphere.IsAlgebraicallySplit := by
  intro h
  have h1 := h 0 1 (by decide)
  rw [sphereLinkingNumber_hopfLink] at h1
  exact absurd h1 (by decide)

/-- The Hopf link with a distant circle is not algebraically split, although its third component
has linking number `0` with the other two. -/
theorem not_isAlgebraicallySplit_hopfWithCircle :
    ¬ hopfWithCircle.toSphere.IsAlgebraicallySplit := by
  intro h
  have h1 := h 0 1 (by decide)
  rw [sphereLinkingNumber_toSphere, linkingNumber_hopfWithCircle.1] at h1
  exact absurd h1 (by decide)

/-- Every knot is algebraically split: it has no pair of different components. -/
theorem isAlgebraicallySplit_fin_one
    (K : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1) : K.IsAlgebraicallySplit :=
  fun i j hij => absurd (Subsingleton.elim i j) hij

/-- A link is algebraically split exactly when its linking matrix, for any framings, is
diagonal. -/
theorem isAlgebraicallySplit_iff_linkingMatrix
    (L : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n) (f : Fin n → ℤ) :
    L.IsAlgebraicallySplit ↔ L.linkingMatrix f = Matrix.diagonal f := by
  constructor
  · intro h
    ext i j
    by_cases hij : i = j
    · subst hij
      rw [linkingMatrix_apply_self, Matrix.diagonal_apply_eq]
    · rw [linkingMatrix_apply_of_ne _ _ hij, h i j hij, Matrix.diagonal_apply_ne _ hij]
  · intro h i j hij
    rw [← linkingMatrix_apply_of_ne L f hij, h, Matrix.diagonal_apply_ne _ hij]

/-- Being algebraically split is an isotopy invariant. -/
theorem isAlgebraicallySplit_iff_of_isotopic
    {L L' : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n} (h : L.IsotopicB L') :
    L.IsAlgebraicallySplit ↔ L'.IsAlgebraicallySplit := by
  simp only [Link.IsAlgebraicallySplit, sphereLinkingNumber_eq_of_isotopic h]

/-- The image in the 3-sphere of a link of `ℝ³` is algebraically split exactly when the linking
numbers of its pairs of different components in `ℝ³` vanish. -/
theorem isAlgebraicallySplit_toSphere (k : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n) :
    k.toSphere.IsAlgebraicallySplit ↔ ∀ i j, i ≠ j → k.linkingNumber i j = 0 := by
  simp only [Link.IsAlgebraicallySplit, sphereLinkingNumber_toSphere]

/-- Reversing all components does not affect being algebraically split. -/
theorem isAlgebraicallySplit_reverse_iff
    (L : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n) :
    L.reverse.IsAlgebraicallySplit ↔ L.IsAlgebraicallySplit := by
  simp only [Link.IsAlgebraicallySplit, sphereLinkingNumber_reverse]

/-- Relabelling the components does not affect being algebraically split. -/
theorem isAlgebraicallySplit_reindex_iff
    (L : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n) (σ : Equiv.Perm (Fin n)) :
    (L.reindex σ).IsAlgebraicallySplit ↔ L.IsAlgebraicallySplit := by
  simp only [Link.IsAlgebraicallySplit, sphereLinkingNumber_reindex]
  refine ⟨fun h i j hij => ?_, fun h i j hij => h _ _ (σ.injective.ne hij)⟩
  simpa using h (σ.symm i) (σ.symm j) (σ.symm.injective.ne hij)

/-- A link with two components is algebraically split exactly when its two components have
linking number `0`. -/
theorem isAlgebraicallySplit_fin_two
    (L : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 2) :
    L.IsAlgebraicallySplit ↔ L.sphereLinkingNumber 0 1 = 0 := by
  constructor
  · exact fun h => h 0 1 (by decide)
  · intro h i j hij
    fin_cases i <;> fin_cases j
    · exact absurd rfl hij
    · exact h
    · exact (sphereLinkingNumber_symm L 1 0).trans h
    · exact absurd rfl hij

/-- Example: the great circle and the parallel of its `k` times twisted tube form an
algebraically split link exactly for `k = 0`. -/
theorem isAlgebraicallySplit_corePair_tube_iff (k : ℤ) :
    ((SphereTube.tube k).corePair 0).IsAlgebraicallySplit ↔ k = 0 := by
  rw [isAlgebraicallySplit_fin_two, sphereLinkingNumber_corePair_tube]

/-- Example with explicit curves: for every integer `k` there is a link of the 3-sphere whose
components are the great circle `t ↦ (cos t, sin t, 0, 0)` and the curve
`t ↦ (cos t, sin t, cos (k t), sin (k t)) / √2`; with framings `a` and `b` its linking matrix has
the rows `(a, k)` and `(k, b)`, and the link is algebraically split exactly when `k = 0`. -/
theorem exists_link_linkingMatrix_eq (k : ℤ) :
    ∃ L : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 2,
      (∀ t, (L 0 t : EuclideanSpace ℝ (Fin 4)) = !₂[Real.cos t, Real.sin t, 0, 0]) ∧
        (∀ t, (L 1 t : EuclideanSpace ℝ (Fin 4)) =
          (√2)⁻¹ • !₂[Real.cos t, Real.sin t, Real.cos (k * t), Real.sin (k * t)]) ∧
          (∀ a b : ℤ, L.linkingMatrix ![a, b] = !![a, k; k, b]) ∧
            (L.IsAlgebraicallySplit ↔ k = 0) := by
  obtain ⟨L, h0, h1, h⟩ := exists_link_sphereLinkingNumber_eq k
  refine ⟨L, h0, h1, fun a b => ?_, ?_⟩
  · rw [linkingMatrix_fin_two, h]
  · rw [isAlgebraicallySplit_fin_two, h]

/-- Example with three components and explicit curves: the unit circle `t ↦ (cos t, sin t, 0)`,
the curve `t ↦ (cos t, sin t, cos 2t) / (√2 - sin 2t)`, which winds twice around it, and the
distant circle `t ↦ (10 + cos t, sin t, 0)`.  The linking numbers are `2`, `0`, `0`; with the
framings `6`, `0`, `-1` the linking matrix of the image in the 3-sphere has the rows `(6, 2, 0)`,
`(2, 0, 0)`, `(0, 0, -1)`, and the link is not algebraically split. -/
theorem exists_link_linkingNumber_two_zero_zero :
    ∃ L : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 3,
      (∀ t, L 0 t = !₂[Real.cos t, Real.sin t, 0]) ∧
      (∀ t, L 1 t =
        (√2 - Real.sin (2 * t))⁻¹ • !₂[Real.cos t, Real.sin t, Real.cos (2 * t)]) ∧
      (∀ t, L 2 t = !₂[10 + Real.cos t, Real.sin t, 0]) ∧
      L.linkingNumber 0 1 = 2 ∧ L.linkingNumber 0 2 = 0 ∧ L.linkingNumber 1 2 = 0 ∧
      L.toSphere.linkingMatrix ![6, 0, -1] = !![6, 2, 0; 2, 0, 0; 0, 0, -1] ∧
      ¬ L.toSphere.IsAlgebraicallySplit := by
  -- the first two components: the stereographic images of the great circle and of the parallel
  -- of its twice twisted tube
  obtain ⟨k₀, hk₀, hI⟩ := SphereTube.exists_toSphere_eq_corePair_tube 2
  have hproj : ∀ i t, k₀ i t =
      stereoProj (((SphereTube.tube 2).corePair 0 i t : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
        EuclideanSpace ℝ (Fin 4)) := by
    intro i t
    rw [← hk₀, Link.toSphere_apply, stereoProj_stereoInv]
  have h0 : ∀ t, k₀ 0 t = !₂[Real.cos t, Real.sin t, 0] := by
    intro t
    rw [hproj, Tube.corePair_zero, SphereTube.coe_greatCircle]
    ext i
    fin_cases i <;> simp [stereoProj]
  have hden : ∀ x : ℝ, 0 < √2 - Real.sin x := GaussLinking.sqrt_two_sub_sin_pos
  have h1 : ∀ t, k₀ 1 t =
      (√2 - Real.sin (2 * t))⁻¹ • !₂[Real.cos t, Real.sin t, Real.cos (2 * t)] := by
    intro t
    have e : (((SphereTube.tube 2).corePair 0 1 t : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
        EuclideanSpace ℝ (Fin 4)) =
        (√2)⁻¹ • !₂[Real.cos t, Real.sin t, Real.cos (2 * t), Real.sin (2 * t)] := by
      rw [Tube.corePair_one]
      have := SphereTube.tubeFun_one 2 t
      push_cast at this
      exact this
    rw [hproj, e]
    have h2 : (√2 : ℝ) ≠ 0 := by positivity
    have hd : √2 - Real.sin (2 * t) ≠ 0 := (hden _).ne'
    have hd' : 1 - (√2)⁻¹ * Real.sin (2 * t) ≠ 0 := by
      intro h
      apply hd
      field_simp at h
      linarith
    ext i
    fin_cases i <;> simp [stereoProj] <;> field_simp
  -- the first coordinates: at most `5` on the first two components, at least `9` on the third
  have hx0 : ∀ t, k₀ 0 t 0 < 5 := by
    intro t
    rw [h0]
    simp only [Matrix.cons_val_zero]
    linarith [Real.cos_le_one t]
  have hx1 : ∀ t, k₀ 1 t 0 < 5 := by
    intro t
    rw [h1]
    simp only [PiLp.smul_apply, Matrix.cons_val_zero, smul_eq_mul]
    have hd := hden (2 * t)
    have hs : Real.sin (2 * t) ≤ 1 := Real.sin_le_one _
    have h2 : (1.4 : ℝ) < √2 := by
      rw [show (1.4 : ℝ) = √(1.4 ^ 2) by rw [Real.sqrt_sq (by norm_num)]]
      exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    rw [inv_mul_lt_iff₀ hd]
    nlinarith [Real.cos_le_one t]
  let γ : Fin 3 → ℝ → EuclideanSpace ℝ (Fin 3) := ![k₀ 0, k₀ 1, xyCircle 10]
  have hfar : ∀ (i : Fin 2) (s t : ℝ), k₀ i s ≠ xyCircle 10 t := by
    intro i s t h
    have hc : k₀ i s 0 = 10 + Real.cos t := by rw [h]; rfl
    have := Real.neg_one_le_cos t
    fin_cases i
    · have := hx0 s
      simp only [Fin.zero_eta] at hc
      linarith
    · have := hx1 s
      simp only [Fin.mk_one] at hc
      linarith
  have hinj : ∀ i j s t, γ i s = γ j t → i = j ∧ ∃ k : ℤ, s - t = k * (2 * Real.pi) := by
    intro i j s t h
    fin_cases i <;> fin_cases j
    · exact ⟨rfl, (k₀.injective (i := 0) (j := 0) h).2⟩
    · exact absurd (k₀.injective (i := 0) (j := 1) h).1 (by decide)
    · exact absurd h (hfar 0 s t)
    · exact absurd (k₀.injective (i := 1) (j := 0) h).1 (by decide)
    · exact ⟨rfl, (k₀.injective (i := 1) (j := 1) h).2⟩
    · exact absurd h (hfar 1 s t)
    · exact absurd h.symm (hfar 0 t s)
    · exact absurd h.symm (hfar 1 t s)
    · exact ⟨rfl, xyCircle_injective (c := 10) h⟩
  let L : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 3 := Link.ofContDiff γ
    (fun i => by
      fin_cases i
      · exact k₀.contDiff 0
      · exact k₀.contDiff 1
      · exact contDiff_xyCircle 10)
    (fun i => by
      fin_cases i
      · exact k₀.periodic 0
      · exact k₀.periodic 1
      · exact periodic_xyCircle 10)
    (fun i t => by
      fin_cases i
      · exact k₀.deriv_ne_zero 0 t
      · exact k₀.deriv_ne_zero 1 t
      · exact deriv_xyCircle_ne_zero 10 t)
    hinj
  have h01 : L.linkingNumber 0 1 = 2 :=
    linkingNumber_eq_of_linkingIntegral_eq L (by decide) hI
  have hsep : ∀ i : Fin 2, L.linkingNumber (Fin.castSucc i) 2 = 0 := by
    intro i
    refine linkingNumber_eq_zero_of_inner_lt L (EuclideanSpace.single 0 (1 : ℝ)) 5
      (fun s => ?_) (fun t => ?_)
    · rw [EuclideanSpace.inner_single_left]
      simp only [map_one, one_mul]
      fin_cases i
      · exact hx0 s
      · exact hx1 s
    · rw [EuclideanSpace.inner_single_left]
      simp only [map_one, one_mul]
      change 5 < xyCircle 10 t 0
      rw [xyCircle_apply_zero]
      linarith [Real.neg_one_le_cos t]
  have h02 : L.linkingNumber 0 2 = 0 := hsep 0
  have h12 : L.linkingNumber 1 2 = 0 := hsep 1
  have h10 := (linkingNumber_symm L 1 0).trans h01
  have h20 := (linkingNumber_symm L 2 0).trans h02
  have h21 := (linkingNumber_symm L 2 1).trans h12
  refine ⟨L, h0, h1, fun t => rfl, h01, h02, h12, ?_, fun h => ?_⟩
  · ext i j
    fin_cases i <;> fin_cases j
    · simpa using linkingMatrix_apply_self L.toSphere ![6, 0, -1] 0
    · simpa [sphereLinkingNumber_toSphere, h01] using
        linkingMatrix_apply_of_ne L.toSphere ![6, 0, -1] (i := 0) (j := 1) (by decide)
    · simpa [sphereLinkingNumber_toSphere, h02] using
        linkingMatrix_apply_of_ne L.toSphere ![6, 0, -1] (i := 0) (j := 2) (by decide)
    · simpa [sphereLinkingNumber_toSphere, h10] using
        linkingMatrix_apply_of_ne L.toSphere ![6, 0, -1] (i := 1) (j := 0) (by decide)
    · simpa using linkingMatrix_apply_self L.toSphere ![6, 0, -1] 1
    · simpa [sphereLinkingNumber_toSphere, h12] using
        linkingMatrix_apply_of_ne L.toSphere ![6, 0, -1] (i := 1) (j := 2) (by decide)
    · simpa [sphereLinkingNumber_toSphere, h20] using
        linkingMatrix_apply_of_ne L.toSphere ![6, 0, -1] (i := 2) (j := 0) (by decide)
    · simpa [sphereLinkingNumber_toSphere, h21] using
        linkingMatrix_apply_of_ne L.toSphere ![6, 0, -1] (i := 2) (j := 1) (by decide)
    · simpa using linkingMatrix_apply_self L.toSphere ![6, 0, -1] 2
  · have h' := h 0 1 (by decide)
    rw [sphereLinkingNumber_toSphere, h01] at h'
    exact absurd h' (by decide)

/-- Reversing the orientation of some components does not change whether a link is algebraically
split. -/
theorem isAlgebraicallySplit_reorient
    (L : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n) (ε : Fin n → Bool) :
    (L.reorient ε).IsAlgebraicallySplit ↔ L.IsAlgebraicallySplit := by
  have key : ∀ i j, (L.reorient ε).sphereLinkingNumber i j = 0 ↔ L.sphereLinkingNumber i j = 0 := by
    intro i j
    obtain ⟨k, hk⟩ := L.exists_isotopic_toSphere
    have h' : (L.reorient ε).IsotopicB (k.reorient ε).toSphere := hk.reorient ε
    rw [sphereLinkingNumber_eq_of_isotopic_toSphere h',
      sphereLinkingNumber_eq_of_isotopic_toSphere hk]
    by_cases hε : ε i = ε j
    · by_cases hij : i = j
      · rw [hij, linkingNumber_self, linkingNumber_self]
      · have h1 : ((k.reorient ε).linkingNumber i j : ℝ) = (k.linkingNumber i j : ℝ) := by
          rw [linkingNumber_cast _ hij, linkingNumber_cast k hij, k.linkingIntegral_reorient, hε]
          cases ε j <;> simp
        rw [Int.cast_injective h1]
    · rw [linkingNumber_reorient_of_ne k hε, neg_eq_zero]
  simp only [Link.IsAlgebraicallySplit, key]

/-- Total linking number `0` does not make a link algebraically split.  Example with four
components and explicit curves: the Hopf link `t ↦ (cos t, sin t, 0)`, `t ↦ (1 + cos t, 0, sin t)`
together with its translate by `(10, 0, 0)`, the second circle of the translate being reversed.
The two circles of the Hopf link have linking number `-1`, those of the translate `+1`, and
circles of different pairs, which lie on different sides of the plane `x = 5`, have linking
number `0`: the total linking number is `0`, and the link is not algebraically split. -/
theorem exists_link_totalLinkingNumber_eq_zero_not_isAlgebraicallySplit :
    ∃ L : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 4,
      (∀ t, L 0 t = !₂[Real.cos t, Real.sin t, 0]) ∧
      (∀ t, L 1 t = !₂[1 + Real.cos t, 0, Real.sin t]) ∧
      (∀ t, L 2 t = !₂[10 + Real.cos t, Real.sin t, 0]) ∧
      (∀ t, L 3 t = !₂[11 + Real.cos t, 0, -Real.sin t]) ∧
      L.linkingNumber 0 1 = -1 ∧ L.linkingNumber 2 3 = 1 ∧
      L.linkingNumber 0 2 = 0 ∧ L.linkingNumber 0 3 = 0 ∧ L.linkingNumber 1 2 = 0 ∧
      L.linkingNumber 1 3 = 0 ∧ L.totalLinkingNumber = 0 ∧
      ¬ L.toSphere.IsAlgebraicallySplit := by
  -- the four circles, the last one not yet reversed
  let γ : Fin 4 → ℝ → EuclideanSpace ℝ (Fin 3) :=
    ![xyCircle 0, xzCircle 1, xyCircle 10, xzCircle 11]
  have hx : ∀ (i : Fin 4) (s : ℝ), γ i s 0 = (![0, 1, 10, 11] : Fin 4 → ℝ) i + Real.cos s := by
    intro i s
    fin_cases i <;> rfl
  have hxy : ∀ (c : ℝ) (s t : ℝ), xyCircle c s ≠ xzCircle (c + 1) t := by
    intro c s t h
    have h0 : c + Real.cos s = c + 1 + Real.cos t := congrFun (congrArg WithLp.ofLp h) 0
    have h1 : Real.sin s = 0 := congrFun (congrArg WithLp.ofLp h) 1
    have h2 : 0 = Real.sin t := congrFun (congrArg WithLp.ofLp h) 2
    have hs := Real.sin_sq_add_cos_sq s
    have ht := Real.sin_sq_add_cos_sq t
    rw [h1] at hs
    rw [← h2] at ht
    have hcs : Real.cos s = 1 + Real.cos t := by linarith
    rw [hcs] at hs
    nlinarith
  have h11 : ∀ s t : ℝ, xyCircle 10 s ≠ xzCircle 11 t := by
    intro s t
    have h := hxy 10 s t
    norm_num at h
    exact h
  have hfar : ∀ (i j : Fin 4) (s t : ℝ), γ i s = γ j t →
      |(![0, 1, 10, 11] : Fin 4 → ℝ) i - (![0, 1, 10, 11] : Fin 4 → ℝ) j| ≤ 2 := by
    intro i j s t h
    have h0 := congrFun (congrArg WithLp.ofLp h) 0
    change γ i s 0 = γ j t 0 at h0
    rw [hx, hx] at h0
    rw [abs_le]
    constructor <;> linarith [Real.neg_one_le_cos s, Real.cos_le_one s, Real.neg_one_le_cos t,
      Real.cos_le_one t]
  have hinj : ∀ i j s t, γ i s = γ j t → i = j ∧ ∃ k : ℤ, s - t = k * (2 * Real.pi) := by
    intro i j s t h
    have hf := hfar i j s t h
    fin_cases i <;> fin_cases j
    · exact ⟨rfl, xyCircle_injective (c := 0) h⟩
    · exact absurd h (xyCircle_zero_ne_xzCircle_one s t)
    · norm_num at hf
    · norm_num at hf
    · exact absurd h.symm (xyCircle_zero_ne_xzCircle_one t s)
    · exact ⟨rfl, xzCircle_injective (c := 1) h⟩
    · norm_num at hf
    · norm_num at hf
    · norm_num at hf
    · norm_num at hf
    · exact ⟨rfl, xyCircle_injective (c := 10) h⟩
    · exact absurd h (h11 s t)
    · norm_num at hf
    · norm_num at hf
    · exact absurd h.symm (h11 t s)
    · exact ⟨rfl, xzCircle_injective (c := 11) h⟩
  let L₀ : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 4 := Link.ofContDiff γ
    (fun i => by
      fin_cases i
      · exact contDiff_xyCircle 0
      · exact contDiff_xzCircle 1
      · exact contDiff_xyCircle 10
      · exact contDiff_xzCircle 11)
    (fun i => by
      fin_cases i
      · exact periodic_xyCircle 0
      · exact periodic_xzCircle 1
      · exact periodic_xyCircle 10
      · exact periodic_xzCircle 11)
    (fun i t => by
      fin_cases i
      · exact deriv_xyCircle_ne_zero 0 t
      · exact deriv_xzCircle_ne_zero 1 t
      · exact deriv_xyCircle_ne_zero 10 t
      · exact deriv_xzCircle_ne_zero 11 t)
    hinj
  let ε : Fin 4 → Bool := ![false, false, false, true]
  let L : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 4 := L₀.reorient ε
  have hL : ∀ (i : Fin 4) (s : ℝ), L i s 0 = (![0, 1, 10, 11] : Fin 4 → ℝ) i +
      Real.cos s := by
    intro i s
    fin_cases i
    · exact hx 0 s
    · exact hx 1 s
    · exact hx 2 s
    · change γ 3 (-s) 0 = _
      rw [hx, Real.cos_neg]
      rfl
  -- components of different pairs are separated by the plane `x = 5`
  have hsep : ∀ i j : Fin 4, (![0, 1, 10, 11] : Fin 4 → ℝ) i ≤ 1 →
      10 ≤ (![0, 1, 10, 11] : Fin 4 → ℝ) j → L.linkingNumber i j = 0 := by
    intro i j hi hj
    refine linkingNumber_eq_zero_of_inner_lt L (EuclideanSpace.single 0 (1 : ℝ)) 5
      (fun s => ?_) (fun t => ?_)
    · rw [EuclideanSpace.inner_single_left, hL]
      simp only [map_one, one_mul]
      linarith [Real.cos_le_one s]
    · rw [EuclideanSpace.inner_single_left, hL]
      simp only [map_one, one_mul]
      linarith [Real.neg_one_le_cos t]
  have h01 : L.linkingNumber 0 1 = -1 := by
    have hsub : L.sublink (Fin.castLEEmb (by norm_num : 2 ≤ 4)) = hopfLink := by
      refine Link.ext fun i t => ?_
      fin_cases i
      · change xyCircle 0 t = hopfCurve 0 t
        rw [hopfCurve_zero, unknotCurve_eq_xyCircle]
      · change xzCircle 1 t = hopfCurve 1 t
        rw [hopfCurve_one]
    have h := linkingNumber_sublink L (Fin.castLEEmb (by norm_num : 2 ≤ 4)) 0 1
    rw [hsub, linkingNumber_hopfLink] at h
    exact h.symm
  have h23 : L.linkingNumber 2 3 = 1 := by
    have h := linkingNumber_reorient_of_ne L₀ (ε := ε) (i := 2) (j := 3) (by decide)
    have h' : L₀.linkingNumber 2 3 = -1 := by
      refine linkingNumber_eq_of_linkingIntegral_eq L₀ (by decide) (m := -1) ?_
      have e2 : L₀ 2 = fun s => xyCircle 0 s + EuclideanSpace.single 0 (10 : ℝ) := by
        funext s
        change xyCircle 10 s = _
        ext k
        fin_cases k <;> simp [xyCircle]
        ring
      have e3 : L₀ 3 = fun s => xzCircle 1 s + EuclideanSpace.single 0 (10 : ℝ) := by
        funext s
        change xzCircle 11 s = _
        ext k
        fin_cases k <;> simp [xzCircle]
        ring
      have hadd : linkingIntegral (L₀ 2) (L₀ 3) = linkingIntegral (xyCircle 0) (xzCircle 1) := by
        rw [e2, e3]
        unfold linkingIntegral
        simp only [map_add]
        exact GaussLinking.gaussLinking_add_const _ _ _ _
      rw [hadd, ← unknotCurve_eq_xyCircle, ← hopfCurve_zero, ← hopfCurve_one,
        linkingIntegral_hopfCurve (by decide)]
      push_cast
      ring
    change L.linkingNumber 2 3 = -L₀.linkingNumber 2 3 at h
    rw [h, h']
    rfl
  have h02 := hsep 0 2 (by simp) (by simp)
  have h03 := hsep 0 3 (by simp) (by simp; norm_num)
  have h12 := hsep 1 2 (by simp) (by simp)
  have h13 := hsep 1 3 (by simp) (by simp; norm_num)
  refine ⟨L, fun t => ?_, fun t => ?_, fun t => ?_, fun t => ?_, h01, h23, h02, h03, h12, h13,
    ?_, ?_⟩
  · change xyCircle 0 t = _
    simp [xyCircle]
  · change xzCircle 1 t = _
    simp [xzCircle]
  · change xyCircle 10 t = _
    simp [xyCircle]
  · change xzCircle 11 (-t) = _
    simp [xzCircle]
  · have : L.totalLinkingNumber = L.linkingNumber 0 1 + L.linkingNumber 0 2 +
        L.linkingNumber 0 3 + L.linkingNumber 1 2 + L.linkingNumber 1 3 +
        L.linkingNumber 2 3 := by
      simp [Link.totalLinkingNumber, Fin.sum_univ_four]
      ring
    rw [this, h01, h02, h03, h12, h13, h23]
    rfl
  · intro h
    have h1 := h 0 1 (by decide)
    rw [sphereLinkingNumber_toSphere, h01] at h1
    exact absurd h1 (by decide)

/-- The definition by homology.  Let `F` be a tube around the component `L i`: a map of class
`C²` on `ℝ × ℂ`, periodic in the first variable, injective up to the period, with `F (s, 0) = L i s`
and with positive frame (core direction, the two directions of the disc) at the origin, so that the
meridian `θ ↦ F (0, e^{iθ})` is positively oriented.  If, in the abelianisation of the fundamental
group of the complement of `L i` at a point `b`, the class of the loop `L j` is the `k`-th power of
the class of the meridian, then the linking number of `L i` and `L j` is `k`. -/
theorem linkingNumber_eq_of_abelianization_eq (L : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n)
    {i j : Fin n} (hij : i ≠ j) {F : ℝ × ℂ → EuclideanSpace ℝ (Fin 3)} (hF : ContDiff ℝ 2 F)
    (hper : ∀ t w, F (t + 2 * Real.pi, w) = F (t, w))
    (hinj : ∀ s t w w', F (s, w) = F (t, w') → w = w' ∧ ∃ m : ℤ, s - t = m * (2 * Real.pi))
    (hcore : ∀ s, F (s, 0) = L i s)
    (hD : 0 < Matrix.det (Matrix.of ![⇑(fderiv ℝ F (0, 0) (1, 0)), ⇑(fderiv ℝ F (0, 0) (0, 1)),
      ⇑(fderiv ℝ F (0, 0) (0, Complex.I))]))
    {b : ↥(Set.range (L i))ᶜ} (p q : Path b b)
    (hp : ∀ s : unitInterval, (p s : EuclideanSpace ℝ (Fin 3)) = L j (2 * Real.pi * s))
    (hq : ∀ s : unitInterval, (q s : EuclideanSpace ℝ (Fin 3)) =
      F (0, Complex.exp ((2 * Real.pi * s : ℝ) * Complex.I)))
    {k : ℤ} (h : Abelianization.of (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk p)) =
      Abelianization.of (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk q)) ^ k) :
    L.linkingNumber i j = k := by
  have hK : ContDiff ℝ 1 (L i) := (L.contDiff i).of_le ENat.LEInfty.out
  have hγ : ContDiff ℝ 1 (L j) := (L.contDiff j).of_le ENat.LEInfty.out
  have hexp : ContDiff ℝ 1 fun θ : ℝ => ((0 : ℝ), Complex.exp (θ * Complex.I)) :=
    contDiff_const.prodMk ((Complex.ofRealCLM.contDiff.mul contDiff_const).cexp)
  have hδ : ContDiff ℝ 1 fun θ : ℝ => F (0, Complex.exp (θ * Complex.I)) :=
    (hF.of_le (by norm_num)).comp hexp
  have hneγ : ∀ u t, L i u ≠ L j t := fun u t he => hij (L.injective he).1
  have hneδ : ∀ (u t : ℝ), L i u ≠ F (0, Complex.exp ((t : ℂ) * Complex.I)) := by
    intro u t he
    rw [← hcore] at he
    exact Complex.exp_ne_zero _ (hinj _ _ _ _ he).1.symm
  have key := linkingIntegral_eq_zsmul_of_abelianization_eq hK (L.periodic i) hγ hδ hneγ hneδ p q
    hp (fun s => by rw [hq]) h
  have hdet : GaussLinking.det3 (coords3 (fderiv ℝ F (0, 0) (1, 0)))
      (coords3 (fderiv ℝ F (0, 0) (0, 1))) (coords3 (fderiv ℝ F (0, 0) (0, Complex.I))) =
      Matrix.det (Matrix.of ![⇑(fderiv ℝ F (0, 0) (1, 0)), ⇑(fderiv ℝ F (0, 0) (0, 1)),
        ⇑(fderiv ℝ F (0, 0) (0, Complex.I))]) := by
    simp only [GaussLinking.det3, coords3_apply, Matrix.det_fin_three, Matrix.of_apply,
      Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    ring
  have hmer := linkingIntegral_core_meridian hF hper hinj (by rw [hdet]; exact hD.ne')
  rw [hdet, Real.sign_of_pos hD, mul_one] at hmer
  have hcore' : (fun s => F (s, 0)) = L i := funext hcore
  rw [hcore'] at hmer
  refine linkingNumber_eq_of_linkingIntegral_eq L hij ?_
  rw [key, hmer]
  ring

end LinkingNumberSanity

end Knot
