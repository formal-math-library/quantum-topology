/-
Tests of quasi-alternating links.
-/
import Canon.Knot.QuasiAlternating
import Canon.Knot.Standard.Sanity
import Canon.Knot.Determinant.Sanity
import Canon.LinkPoly.Determinant.Sanity
import Canon.Lemmas.Diagram.Descending
import Canon.Lemmas.Diagram.ExistsLink
import Canon.Lemmas.Diagram.HopfProjection
import Canon.Lemmas.Diagram.Orientable
import Canon.Lemmas.Diagram.PlaneTrefoil
import Canon.Lemmas.Diagram.PresentsComponents
import Canon.Lemmas.Diagram.PresentsNatural
import Canon.Lemmas.Diagram.PresentsReorient
import Canon.Diagram.Montesinos
import Canon.Lemmas.Knot.TwistKnotJones
import Canon.Lemmas.LinkPoly.JonesTableNat
import Mathlib.NumberTheory.Zsqrtd.GaussianInt

/-!
# Tests for quasi-alternating links

* The class is the smallest one with the two closure rules.  It consists of links with at least
  one component and nonzero determinant, so the rule may be stated without asking that the two
  determinants be nonzero; its only members of determinant `1` are the unknots, so the pretzel
  knot of `(-2, 3, 5)` is outside.
* It is a class of unoriented link types: it is unchanged by isotopy, by reversing any of the
  components and by renumbering them.
* The unknot, the Hopf link with all its orientations and both trefoils belong to it; the links
  of determinant `0`, among them the unlinks with several components and every link with the
  diagram of two circles lying one over the other, and the link without components do not.
-/

namespace Knot

open scoped Manifold

namespace QuasiAlternatingSanity

open Diagram LaurentPolynomial

variable {n : ℕ} {L L' : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n}

/-! ### The determinant of a diagram -/

/-- A determinant of a link with a component is the determinant of each of its diagrams. -/
theorem determinant_eq {P : PD} {o : P.Orientation} {d : ℕ} (hn : 0 < n)
    (hP : P.IsDiagramOf o L) (hd : IsDeterminant L d) : LinkPoly.determinant P o = d :=
  (LinkPoly.DeterminantSanity.determinant_eq_of_isDeterminant hn hP.toSphere).2 L d
    (Link.IsotopicB.refl _) hd

/-- The number of one-circle states of a code, each counted with `i` to the number of its
`B`-smoothings: a Gaussian integer whose absolute value is the determinant. -/
def gaussStateSum (P : PD) : GaussianInt :=
  ∑ s : P.State, if P.numCircles s ≤ 1 then
    ⟨0, 1⟩ ^ (Finset.univ.filter fun c => s c = true).card else 0

/-- The determinant of an oriented diagram is the absolute value of `gaussStateSum`, which does
not see the orientation. -/
theorem determinant_eq_norm_gaussStateSum (P : PD) (o : P.Orientation) :
    LinkPoly.determinant P o = ‖GaussianInt.toComplex (gaussStateSum P)‖ := by
  have hx : ((Units.mk0 Complex.I Complex.I_ne_zero : ℂˣ) : ℂ) ^ 2 = -1 := by
    rw [Units.val_mk0, Complex.I_sq]
  rw [← LinkPoly.DeterminantSanity.norm_eval₂_jones_of_sq_eq_neg_one P o _ hx,
    LinkPoly.JonesSanity.eval₂_jones, LinkPoly.jonesAt, Units.val_inv_eq_inv_val, Units.val_mk0,
    Complex.inv_I]
  simp only [norm_mul, norm_pow, norm_neg, norm_one, Complex.norm_I, one_pow, one_mul]
  rw [gaussStateSum, map_sum]
  congr 1
  refine Finset.sum_congr rfl fun s _ => ?_
  have hI : GaussianInt.toComplex ⟨0, 1⟩ = Complex.I := by simp [GaussianInt.toComplex_def]
  rw [show (-Complex.I - -Complex.I) = (0 : ℂ) by ring]
  split_ifs with h
  · rw [show P.numCircles s - 1 = 0 by omega, pow_zero, mul_one, map_pow, hI]
  · rw [zero_pow (by omega), mul_zero, map_zero]

/-- The determinant of a link is computed by `gaussStateSum` on any of its diagrams, however
directed. -/
theorem isDeterminant_of_gaussStateSum {P : PD} {o : P.Orientation} (hn : 0 < n)
    (hP : P.IsDiagramOf o L) {d : ℕ} {z : GaussianInt} (hz : gaussStateSum P = z)
    (hd : ‖GaussianInt.toComplex z‖ = d) : IsDeterminant L d := by
  obtain ⟨d', hd', -⟩ := DeterminantSanity.existsUnique_isDeterminant L
  have h := determinant_eq hn hP hd'
  rw [determinant_eq_norm_gaussStateSum, hz, hd] at h
  rwa [Nat.cast_inj.1 h]

/-- A link with a diagram with a crossing has a component. -/
theorem pos_of_isDiagramOf {P : PD} {o : P.Orientation} (hP : P.IsDiagramOf o L)
    (c : P.Crossing) : 0 < n := by
  obtain ⟨D, ⟨comp, par, -⟩, -⟩ := hP
  exact Fin.pos (comp (c, 0))

/-! ### The class -/

/-- The standard unknot is quasi-alternating. -/
theorem isQuasiAlternating_unknot : unknot.IsQuasiAlternating :=
  .unknot (Link.IsotopicB.refl _)

/-- **The class is the smallest**: it is contained in every class closed under the two rules. -/
theorem le_of_closed (S : ∀ {n : ℕ}, Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n → Prop)
    (hU : ∀ K : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1, K.IsotopicB unknot → S K)
    (hS : ∀ {n n₀ n₁ : ℕ} (L : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n)
      (L₀ : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n₀)
      (L₁ : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n₁) (P : PD) (c : P.Crossing) (d₀ d₁ : ℕ),
      (∃ o, P.IsDiagramOf o L) → (∃ o, (P.resolve c false).IsDiagramOf o L₀) →
      (∃ o, (P.resolve c true).IsDiagramOf o L₁) → S L₀ → S L₁ → IsDeterminant L₀ d₀ →
      IsDeterminant L₁ d₁ → d₀ ≠ 0 → d₁ ≠ 0 → IsDeterminant L (d₀ + d₁) → S L)
    (h : L.IsQuasiAlternating) : S L := by
  induction h with
  | unknot hK => exact hU _ hK
  | smoothing c hP h₀ h₁ _ _ hd₀ hd₁ hne₀ hne₁ hd ih₀ ih₁ =>
    exact hS _ _ _ _ c _ _ ⟨_, hP⟩ ⟨_, h₀⟩ ⟨_, h₁⟩ ih₀ ih₁ hd₀ hd₁ hne₀ hne₁ hd

/-- A quasi-alternating link has a component. -/
theorem IsQuasiAlternating.pos (h : L.IsQuasiAlternating) : 0 < n := by
  cases h with
  | unknot hK => exact one_pos
  | smoothing c hP => exact pos_of_isDiagramOf hP c

/-- **The determinant of a quasi-alternating link is not zero.** -/
theorem IsQuasiAlternating.determinant_ne_zero (h : L.IsQuasiAlternating) {d : ℕ}
    (hd : IsDeterminant L d) : d ≠ 0 := by
  cases h with
  | unknot hK =>
    rw [(DeterminantSanity.isDeterminant_iff_of_isotopic_unknot hK.symm d).1 hd]
    exact one_ne_zero
  | smoothing c hP h₀ h₁ hL₀ hL₁ hd₀ hd₁ hne₀ hne₁ hsum =>
    rw [(DeterminantSanity.existsUnique_isDeterminant L).unique hd hsum]
    omega

/-- **The rule without nonzero determinants.**  A link with a crossing whose smoothings give
quasi-alternating links, with determinants adding up to its own, is quasi-alternating. -/
theorem isQuasiAlternating_of_determinant_add {n₀ n₁ : ℕ}
    {L₀ : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n₀}
    {L₁ : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n₁} {P : PD} {o : P.Orientation}
    (c : P.Crossing) {o₀ : (P.resolve c false).Orientation}
    {o₁ : (P.resolve c true).Orientation} {d₀ d₁ : ℕ} (hP : P.IsDiagramOf o L)
    (h₀ : (P.resolve c false).IsDiagramOf o₀ L₀) (h₁ : (P.resolve c true).IsDiagramOf o₁ L₁)
    (hL₀ : L₀.IsQuasiAlternating) (hL₁ : L₁.IsQuasiAlternating) (hd₀ : IsDeterminant L₀ d₀)
    (hd₁ : IsDeterminant L₁ d₁) (hd : IsDeterminant L (d₀ + d₁)) : L.IsQuasiAlternating :=
  .smoothing c hP h₀ h₁ hL₀ hL₁ hd₀ hd₁ (IsQuasiAlternating.determinant_ne_zero hL₀ hd₀)
    (IsQuasiAlternating.determinant_ne_zero hL₁ hd₁) hd

/-- A quasi-alternating link of determinant `1` is an unknot. -/
theorem IsQuasiAlternating.isotopicB_unknot (h : L.IsQuasiAlternating) (hd : IsDeterminant L 1) :
    ∃ e : n = 1, (e ▸ L : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1).IsotopicB unknot := by
  cases h with
  | unknot hK => exact ⟨rfl, hK⟩
  | smoothing c hP h₀ h₁ hL₀ hL₁ hd₀ hd₁ hne₀ hne₁ hsum =>
    have := (DeterminantSanity.existsUnique_isDeterminant L).unique hd hsum
    omega

/-! ### Unoriented link types -/

/-- The class does not change under isotopy. -/
theorem IsQuasiAlternating.of_isotopic (h : L.IsQuasiAlternating) (hi : L.IsotopicB L') :
    L'.IsQuasiAlternating := by
  cases h with
  | unknot hK => exact .unknot (hi.symm.trans hK)
  | smoothing c hP h₀ h₁ hL₀ hL₁ hd₀ hd₁ hne₀ hne₁ hsum =>
    exact .smoothing c (hP.of_isotopic hi) h₀ h₁ hL₀ hL₁ hd₀ hd₁ hne₀ hne₁
      ((DeterminantSanity.isDeterminant_iff_of_isotopic hi _).1 hsum)

/-- Two links with one code for a diagram, however directed, have the same determinant. -/
theorem isDeterminant_congr {P : PD} {o o' : P.Orientation} (hn : 0 < n)
    (hP : P.IsDiagramOf o L) (hP' : P.IsDiagramOf o' L') {d : ℕ} (hd : IsDeterminant L d) :
    IsDeterminant L' d :=
  isDeterminant_of_gaussStateSum hn hP' rfl
    ((determinant_eq_norm_gaussStateSum P o).symm.trans (determinant_eq hn hP hd))

/-- Reversing a knot component of the unknot gives an unknot. -/
theorem isotopicB_unknot_reorient {K : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1}
    (hK : K.IsUnknot) (ε : Fin 1 → Bool) : (K.reorient ε).IsUnknot := by
  cases h : ε 0
  · obtain rfl : ε = fun _ => false := funext fun i => Subsingleton.elim i 0 ▸ h
    exact hK
  · obtain rfl : ε = fun _ => true := funext fun i => Subsingleton.elim i 0 ▸ h
    exact (Standard.Sanity.isUnknot_reverse_iff K).2 hK

/-- **The class does not see the directions of the components.** -/
theorem IsQuasiAlternating.reorient (h : L.IsQuasiAlternating) (ε : Fin n → Bool) :
    (L.reorient ε).IsQuasiAlternating := by
  cases h with
  | unknot hK => exact .unknot (isotopicB_unknot_reorient hK ε)
  | smoothing c hP h₀ h₁ hL₀ hL₁ hd₀ hd₁ hne₀ hne₁ hsum =>
    have hn := pos_of_isDiagramOf hP c
    obtain ⟨D, ⟨comp, par, hm⟩, hD⟩ := id hP
    obtain ⟨o', ho⟩ := hm.exists_orientation_reorient ε
    have hP' : _ := (⟨D.reorient ε, ⟨comp, _, hm.reorient ε ho⟩, hD.reorient ε⟩ :
      PD.IsDiagramOf _ o' (L.reorient ε))
    exact .smoothing c hP' h₀ h₁ hL₀ hL₁ hd₀ hd₁ hne₀ hne₁ (isDeterminant_congr hn hP hP' hsum)

/-- The class does not see the numbering of the components. -/
theorem IsQuasiAlternating.reindex (h : L.IsQuasiAlternating) (σ : Equiv.Perm (Fin n)) :
    (L.reindex σ).IsQuasiAlternating := by
  cases h with
  | unknot hK =>
    obtain rfl : σ = Equiv.refl _ := Equiv.ext fun i => Subsingleton.elim _ _
    exact .unknot hK
  | smoothing c hP h₀ h₁ hL₀ hL₁ hd₀ hd₁ hne₀ hne₁ hsum =>
    exact .smoothing c (hP.reindex σ) h₀ h₁ hL₀ hL₁ hd₀ hd₁ hne₀ hne₁
      (isDeterminant_congr (pos_of_isDiagramOf hP c) hP (hP.reindex σ) hsum)

/-! ### Links outside the class -/

/-- A link with determinant `0` is not quasi-alternating. -/
theorem not_isQuasiAlternating_of_isDeterminant_zero (hd : IsDeterminant L 0) :
    ¬L.IsQuasiAlternating := fun h => IsQuasiAlternating.determinant_ne_zero h hd rfl

/-- The trivial link of two concentric circles is not quasi-alternating. -/
theorem not_isQuasiAlternating_annulusLink : ¬annulusLink.IsQuasiAlternating :=
  not_isQuasiAlternating_of_isDeterminant_zero
    ((DeterminantSanity.isDeterminant_annulusLink_iff 0).2 rfl)

/-- The trivial links with two or more components are not quasi-alternating. -/
theorem not_isQuasiAlternating_trivialLink (k : ℕ) :
    ¬(trivialLink (k + 2)).IsQuasiAlternating := by
  obtain ⟨P, o, hP⟩ := PD.exists_isDiagramOf_link (trivialLink (k + 2))
  obtain ⟨d, hd, -⟩ := DeterminantSanity.existsUnique_isDeterminant (trivialLink (k + 2))
  have h := determinant_eq (Nat.succ_pos _) hP hd
  rw [LinkPoly.DeterminantSanity.determinant_of_isDiagramOfSphere_trivialLink k hP.toSphere] at h
  exact not_isQuasiAlternating_of_isDeterminant_zero
    (Nat.cast_eq_zero.1 h.symm ▸ hd)

/-- The link without components, of determinant `1`, is not quasi-alternating. -/
theorem not_isQuasiAlternating_empty (L : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 0) :
    ¬L.IsQuasiAlternating := fun h => (IsQuasiAlternating.pos h).false

/-- Two circles, one lying over the other, with two crossings: every link with this diagram has
determinant `0` and is not quasi-alternating, although both smoothings of a crossing give
unknots. -/
theorem not_isQuasiAlternating_overlappingCircles {o}
    (hP : (Example.hopfCode.crossingChange (0 : Fin 2)).IsDiagramOf o L) :
    ¬L.IsQuasiAlternating :=
  not_isQuasiAlternating_of_isDeterminant_zero
    (isDeterminant_of_gaussStateSum (pos_of_isDiagramOf hP (0 : Fin 2)) hP
      (z := 0) (by decide) (by simp))

/-! ### Examples -/

/-- A code of a knot with one or two crossings and some direction is a diagram of a link that is
an unknot, quasi-alternating of determinant `1`. -/
theorem exists_unknot_of_code {P : PD} (hc : P.numCrossings ≤ 2) (hk : P.numComponentsB = 1) :
    ∃ (o : P.Orientation) (K : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1),
      P.IsDiagramOf o K ∧ K.IsQuasiAlternating ∧ IsDeterminant K 1 := by
  obtain ⟨o⟩ := P.nonempty_orientation
  obtain ⟨k, K, hK⟩ := PD.exists_isDiagramOf P o
  obtain rfl : k = 1 := hK.numComponents_eq.symm.trans hk
  obtain ⟨D, hD, hDc⟩ := hK.exists_crossingNumber_eq
  have hu : K.IsotopicB unknot := hD.isotopic_unknot_of_crossingNumber_le_two (hDc ▸ hc)
  exact ⟨_, K, hK, .unknot hu,
    (DeterminantSanity.isDeterminant_iff_of_isotopic_unknot hu.symm 1).2 rfl⟩

/-- The standard Hopf link, with all orientations of its components, is quasi-alternating:
`2 = 1 + 1`. -/
theorem isQuasiAlternating_hopfLink (ε : Fin 2 → Bool) :
    (hopfLink.reorient ε).IsQuasiAlternating ∧ IsDeterminant hopfLink 2 := by
  have hd : IsDeterminant hopfLink 2 :=
    isDeterminant_of_gaussStateSum two_pos PD.isDiagramOf_hopfCode_hopfLink
      (z := ⟨0, 2⟩) (by decide) (by simp [GaussianInt.toComplex_def])
  refine ⟨IsQuasiAlternating.reorient ?_ ε, hd⟩
  obtain ⟨o₀, K₀, h₀, q₀, e₀⟩ := exists_unknot_of_code
    (P := Example.hopfCode.resolve (0 : Fin 2) false) (by decide) (by decide)
  obtain ⟨o₁, K₁, h₁, q₁, e₁⟩ := exists_unknot_of_code
    (P := Example.hopfCode.resolve (0 : Fin 2) true) (by decide) (by decide)
  exact Link.IsQuasiAlternating.smoothing (P := Example.hopfCode) (0 : Fin 2)
    PD.isDiagramOf_hopfCode_hopfLink h₀ h₁ q₀ q₁ e₀ e₁ one_ne_zero
    one_ne_zero hd

/-- A code of a link of determinant `2` whose first crossing has two knots for smoothings is a
diagram of a quasi-alternating link. -/
theorem exists_two_of_code {P : PD} (c : P.Crossing) {z : GaussianInt}
    (hz : gaussStateSum P = z) (hz' : ‖GaussianInt.toComplex z‖ = 2)
    (hc : ∀ b, (P.resolve c b).numCrossings ≤ 2 ∧ (P.resolve c b).numComponentsB = 1) :
    ∃ (k : ℕ) (o : P.Orientation) (K : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) k),
      P.IsDiagramOf o K ∧ K.IsQuasiAlternating ∧ IsDeterminant K 2 := by
  obtain ⟨o⟩ := P.nonempty_orientation
  obtain ⟨k, K, hK⟩ := PD.exists_isDiagramOf P o
  have hd : IsDeterminant K 2 :=
    isDeterminant_of_gaussStateSum (pos_of_isDiagramOf hK c) hK hz (by simpa using hz')
  obtain ⟨o₀, K₀, h₀, q₀, e₀⟩ := exists_unknot_of_code (hc false).1 (hc false).2
  obtain ⟨o₁, K₁, h₁, q₁, e₁⟩ := exists_unknot_of_code (hc true).1 (hc true).2
  exact ⟨k, _, K, hK, .smoothing c hK h₀ h₁ q₀ q₁ e₀ e₁ one_ne_zero one_ne_zero hd, hd⟩

/-- The left-handed trefoil is quasi-alternating: its determinant `3` is the sum of those of the
unknot and of the Hopf link. -/
theorem isQuasiAlternating_leftTrefoil :
    leftTrefoil.IsQuasiAlternating ∧ IsDeterminant leftTrefoil 3 := by
  have hd : IsDeterminant leftTrefoil 3 :=
    isDeterminant_of_gaussStateSum one_pos PD.isDiagramOf_trefoilCode_leftTrefoil
      (z := ⟨-3, 0⟩) (by decide) (by simp [GaussianInt.toComplex_def])
  refine ⟨?_, hd⟩
  obtain ⟨o₀, K₀, h₀, q₀, e₀⟩ := exists_unknot_of_code
    (P := (Example.trefoilCode true).resolve (0 : Fin 3) false) (by decide) (by decide)
  obtain ⟨k, o₁, K₁, h₁, q₁, e₁⟩ := exists_two_of_code
    (P := (Example.trefoilCode true).resolve (0 : Fin 3) true) (0 : Fin 2)
    (z := ⟨0, 2⟩) (by decide) (by simp [GaussianInt.toComplex_def]) (by decide)
  exact Link.IsQuasiAlternating.smoothing (P := Example.trefoilCode true) (0 : Fin 3)
    PD.isDiagramOf_trefoilCode_leftTrefoil h₀ h₁ q₀ q₁ e₀ e₁
    one_ne_zero two_ne_zero hd

/-- The right-handed trefoil, the mirror image of the left-handed one, is quasi-alternating:
at a crossing of the mirrored diagram the two smoothings change places. -/
theorem isQuasiAlternating_rightTrefoil :
    rightTrefoil.IsQuasiAlternating ∧ IsDeterminant rightTrefoil 3 := by
  have hP := PD.isDiagramOf_trefoilCode_leftTrefoil.mirror
  have hd : IsDeterminant rightTrefoil 3 :=
    isDeterminant_of_gaussStateSum one_pos hP (z := ⟨0, 3⟩) (by decide)
      (by simp [GaussianInt.toComplex_def])
  refine ⟨?_, hd⟩
  obtain ⟨k, o₀, K₀, h₀, q₀, e₀⟩ := exists_two_of_code
    (P := (Example.trefoilCode true).mirror.resolve (0 : Fin 3) false) (0 : Fin 2)
    (z := ⟨0, 2⟩) (by decide) (by simp [GaussianInt.toComplex_def]) (by decide)
  obtain ⟨o₁, K₁, h₁, q₁, e₁⟩ := exists_unknot_of_code
    (P := (Example.trefoilCode true).mirror.resolve (0 : Fin 3) true) (by decide) (by decide)
  exact Link.IsQuasiAlternating.smoothing (P := (Example.trefoilCode true).mirror) (0 : Fin 3)
    hP h₀ h₁ q₀ q₁ e₀ e₁ two_ne_zero one_ne_zero hd

/-- The pretzel knot of `(-2, 3, 5)` exists and is not quasi-alternating: its determinant is `1`,
and it is not the unknot, its Jones polynomial at `t ^ (1 / 2) = 2` in `ℤ/101` being `15`. -/
theorem exists_knot_not_isQuasiAlternating :
    ∃ K : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1,
      IsDeterminant K 1 ∧ ¬K.IsQuasiAlternating := by
  obtain ⟨o⟩ := (Diagram.pretzel [-2, 3, 5]).nonempty_orientation
  obtain ⟨k, K, hK⟩ := PD.exists_isDiagramOf (Diagram.pretzel [-2, 3, 5]) o
  obtain rfl : k = 1 := hK.numComponents_eq.symm.trans (by decide +kernel)
  let E : List (ℕ × ℕ) := [(1, 1), (5, 2), (2, 1), (1, 2), (9, 3), (0, 0), (0, 3), (4, 0), (3, 1),
    (0, 2), (5, 1), (3, 2), (4, 1), (2, 0), (2, 3), (4, 2), (1, 3), (3, 0), (3, 3), (9, 0), (6, 1),
    (2, 2), (0, 1), (6, 2), (7, 1), (5, 0), (5, 3), (7, 2), (8, 1), (6, 0), (6, 3), (8, 2), (9, 1),
    (7, 0), (7, 3), (9, 2), (4, 3), (8, 0), (8, 3), (1, 0)]
  let O : List Bool := [true, true, false, false, false, false, true, true, false, true, true,
    false, false, true, true, false, false, true, true, false, true, false, false, true, true,
    false, false, true, true, false, false, true, true, false, false, true, true, false, false,
    true]
  let x : GaussianIntˣ := ⟨⟨0, 1⟩, ⟨0, -1⟩, by decide, by decide⟩
  have h101 : ∀ o, LinkPoly.jonesAt TwistKnotJones.two (Diagram.pretzel [-2, 3, 5]) o = 15 :=
    LinkPoly.jonesAt_eq_of_natTables TwistKnotJones.two _ E O 15 (by decide +kernel)
  have hi : ∀ o, LinkPoly.jonesAt x (Diagram.pretzel [-2, 3, 5]) o = 1 :=
    LinkPoly.jonesAt_eq_of_natTables x _ E O 1 (by decide +kernel)
  obtain ⟨d, hd, -⟩ := DeterminantSanity.existsUnique_isDeterminant K
  have hdet := determinant_eq one_pos hK hd
  have key : LinkPoly.determinant (Diagram.pretzel [-2, 3, 5]) o = 1 := by
    rw [← LinkPoly.DeterminantSanity.norm_eval₂_jones_of_sq_eq_neg_one _ o
      (Units.map (GaussianInt.toComplex : GaussianInt →* ℂ) x)
      (by simp [x, GaussianInt.toComplex_def]), LinkPoly.JonesSanity.eval₂_jones,
      ← LinkPoly.map_jonesAt GaussianInt.toComplex, hi, map_one, norm_one]
  obtain rfl : d = 1 := by exact_mod_cast hdet.symm.trans key
  refine ⟨K, hd, fun h => ?_⟩
  obtain ⟨e, hu⟩ := IsQuasiAlternating.isotopicB_unknot h hd
  cases e
  have h1 := TwistKnotJones.jonesAt_of_isDiagramOfSphere_unknot (hK.of_isotopic hu).toSphere
  rw [h101] at h1
  exact absurd h1 (by decide)

end QuasiAlternatingSanity

end Knot
