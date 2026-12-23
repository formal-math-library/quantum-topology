/-
Tests for the skein module of crossing changes.
-/
import Canon.Homfly.Polynomial.Sanity
import Canon.Knot.CrossingChangeSkeinModule
import Canon.Lemmas.Homfly.SkeinTripleValues
import Canon.Lemmas.Knot.CrossingChangeSkeinModule
import Canon.Lemmas.Knot.CrossingChangeSum
import Canon.Lemmas.SkeinInduction.KinkBall

/-!
# Tests for the skein module of crossing changes

The links `L₊` and `L₋` of a skein triple differ by a crossing change, the relation is symmetric
and never relates a link to itself, and it occurs only in dimension three.  The curl gives a
crossing change between two trivial links, and some crossing change of the 3-sphere joins links
that are not equivalent.

In the skein module the classes of links span, equivalent links and links that differ by a
crossing change have the same class, and the module has the universal property of the quotient.
The number of components is a linear map to the free module on the natural numbers; so no class
of a link vanishes and links with different numbers of components have different classes.  For
the 3-sphere this map is an isomorphism: every link is a trivial link in the module, for example
the Hopf link and the left-handed trefoil.  In a manifold of another dimension there are no
relations.

The last section is about a disjoint union `M ⊕ M'` of two manifolds.  Two links that differ by
a crossing change agree outside the ball of the crossing, so a crossing change keeps every
component in its summand, and the number of components in `M'` is a linear map on the skein
module.  In two copies of `ℝ³` a link with two components in the first copy and a link with one
component in each copy have different classes.
-/

namespace Knot.CrossingChangeSkeinModuleSanity

open scoped Manifold ContDiff

open Knot Homfly

/-! ### Crossing changes -/

section CrossingChange

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

/-- The links `L₊` and `L₋` of a skein triple of an oriented manifold differ by a crossing
change. -/
theorem isCrossingChange_of_isSkeinTriple [IsManifold I ∞ M] {o : Manifold.Orientation I M}
    {n m : ℕ} {Lp Lm : Link I M n} {L0 : Link I M m} (h : IsSkeinTriple o Lp Lm L0) :
    IsCrossingChange Lp Lm :=
  h.isCrossingChange

/-- Neither link of a pair is marked as the positive one: the relation is symmetric. -/
theorem isCrossingChange_comm [T2Space M] {n : ℕ} {Lp Lm : Link I M n} :
    IsCrossingChange Lp Lm ↔ IsCrossingChange Lm Lp :=
  ⟨IsCrossingChange.symm, IsCrossingChange.symm⟩

/-- A link does not differ from itself by a crossing change. -/
theorem not_isCrossingChange_self {n : ℕ} (L : Link I M n) : ¬ IsCrossingChange L L :=
  fun h => h.ne rfl

/-- A crossing change exists only in a manifold of dimension three. -/
theorem finrank_eq_three_of_isCrossingChange {n : ℕ} {Lp Lm : Link I M n}
    (h : IsCrossingChange Lp Lm) : Module.finrank ℝ E = 3 :=
  h.finrank_eq

/-- A link without components has no crossing to change. -/
theorem not_isCrossingChange_zero (Lp Lm : Link I M 0) : ¬ IsCrossingChange Lp Lm := by
  rintro ⟨φ, -, -, -, ⟨i, -⟩, -⟩
  exact i.elim0

end CrossingChange

/-- **The curl.**  For every `n` there are two links of the 3-sphere that differ by a crossing
change and are both trivial links with `n + 1` components: a curl and the curl with its crossing
changed. -/
theorem exists_isCrossingChange_unlink (n : ℕ) :
    ∃ Kp Km : Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) (n + 1),
      IsCrossingChange Kp Km ∧ Kp.IsotopicB (unlink (n + 1)).toSphere ∧
        Km.IsotopicB (unlink (n + 1)).toSphere := by
  obtain ⟨Kp, Km, K0, hT, hp, hm, -⟩ := exists_isSkeinTriple_unlink_ball n
  exact ⟨Kp.toSphere, Km.toSphere, hT.toSphere.isCrossingChange,
    Link.isotopic_toSphere_iff.2 hp, Link.isotopic_toSphere_iff.2 hm⟩

/-- **A crossing change that changes the link.**  Some crossing change of the 3-sphere joins two
links that are not equivalent. -/
theorem exists_isCrossingChange_not_equivalent :
    ∃ (n : ℕ) (Kp Km : Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) (n + 1)),
      IsCrossingChange Kp Km ∧ ¬ Kp.Equivalent Km := by
  obtain ⟨n, m, Kp, Km, K0, hT, hne⟩ := exists_isSkeinTriple_polynomial_ne
  exact ⟨n, Kp, Km, hT.isCrossingChange, fun h => hne (polynomial_eq_of_equivalent h)⟩

/-! ### The skein module -/

section Module

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  (R : Type*) [CommRing R]

/-- Equivalent oriented links have the same class. -/
theorem mk_eq_of_equivalent {n : ℕ} {K K' : Link I M n} (h : K.Equivalent K') :
    CrossingChangeSkeinModule.mk R K = CrossingChangeSkeinModule.mk R K' :=
  CrossingChangeSkeinModule.mk_eq_of_equivalent R h

/-- **The relation `L₊ = L₋`**: two links that differ by a crossing change have the same
class. -/
theorem mk_eq_of_isCrossingChange {n : ℕ} {Lp Lm : Link I M n} (h : IsCrossingChange Lp Lm) :
    CrossingChangeSkeinModule.mk R Lp = CrossingChangeSkeinModule.mk R Lm :=
  CrossingChangeSkeinModule.mk_eq_of_isCrossingChange R h

/-- The links `L₊` and `L₋` of a skein triple of an oriented manifold have the same class. -/
theorem mk_eq_of_isSkeinTriple [IsManifold I ∞ M] {o : Manifold.Orientation I M} {n m : ℕ}
    {Lp Lm : Link I M n} {L0 : Link I M m} (h : IsSkeinTriple o Lp Lm L0) :
    CrossingChangeSkeinModule.mk R Lp = CrossingChangeSkeinModule.mk R Lm :=
  CrossingChangeSkeinModule.mk_eq_of_isCrossingChange R h.isCrossingChange

/-- The classes of the oriented links span the skein module. -/
theorem span_range_mk :
    Submodule.span R {x : CrossingChangeSkeinModule I M R | ∃ (n : ℕ) (K : Link I M n),
      x = CrossingChangeSkeinModule.mk R K} = ⊤ :=
  CrossingChangeSkeinModule.span_range_mk R

/-- **The universal property.**  A function on oriented links with values in an `R`-module that
is constant on classes of equivalent links and takes the same value on two links that differ by
a crossing change factors through the classes of links by exactly one linear map. -/
theorem existsUnique_lift {N : Type*} [AddCommGroup N] [Module R N]
    (g : (n : ℕ) → Link I M n → N)
    (hg : ∀ (n : ℕ) (K K' : Link I M n), K.Equivalent K' → g n K = g n K')
    (hcc : ∀ (n : ℕ) (Lp Lm : Link I M n), IsCrossingChange Lp Lm → g n Lp = g n Lm) :
    ∃! φ : CrossingChangeSkeinModule I M R →ₗ[R] N, ∀ (n : ℕ) (K : Link I M n),
      φ (CrossingChangeSkeinModule.mk R K) = g n K := by
  obtain ⟨φ, hφ⟩ := CrossingChangeSkeinModule.exists_lift R g hg hcc
  exact ⟨φ, hφ, fun ψ hψ =>
    CrossingChangeSkeinModule.hom_ext R fun n K => (hψ n K).trans (hφ n K).symm⟩

/-- **The number of components.**  There is a linear map of the skein module to the free module
on the natural numbers that sends the class of every link with `n` components to the generator
`n`. -/
theorem exists_count :
    ∃ F : CrossingChangeSkeinModule I M R →ₗ[R] (ℕ →₀ R), ∀ (n : ℕ) (K : Link I M n),
      F (CrossingChangeSkeinModule.mk R K) = Finsupp.single n 1 :=
  CrossingChangeSkeinModule.exists_count R

/-- Over a nontrivial ring the class of a link is not zero. -/
theorem mk_ne_zero [Nontrivial R] {n : ℕ} (K : Link I M n) :
    CrossingChangeSkeinModule.mk R K ≠ 0 := by
  obtain ⟨F, hF⟩ := CrossingChangeSkeinModule.exists_count (I := I) (M := M) R
  intro h
  have h1 := hF n K
  rw [h, map_zero] at h1
  exact Finsupp.single_ne_zero.2 one_ne_zero h1.symm

/-- Over a nontrivial ring two links with different numbers of components have different
classes. -/
theorem mk_ne_mk_of_ne [Nontrivial R] {n m : ℕ} (hnm : n ≠ m) (K : Link I M n)
    (K' : Link I M m) :
    CrossingChangeSkeinModule.mk R K ≠ CrossingChangeSkeinModule.mk R K' := by
  obtain ⟨F, hF⟩ := CrossingChangeSkeinModule.exists_count (I := I) (M := M) R
  intro h
  have h1 := hF n K
  rw [h, hF m K'] at h1
  exact hnm ((Finsupp.single_left_injective (one_ne_zero (α := R))) h1).symm

/-- **No relations in other dimensions.**  In a manifold whose dimension is not three, two links
have the same class, over a nontrivial ring, exactly when they are equivalent. -/
theorem mk_eq_mk_iff_of_finrank_ne [Nontrivial R] (hE : Module.finrank ℝ E ≠ 3) {n : ℕ}
    {K K' : Link I M n} :
    CrossingChangeSkeinModule.mk R K = CrossingChangeSkeinModule.mk R K' ↔ K.Equivalent K' :=
  CrossingChangeSkeinModule.mk_eq_mk_iff_of_finrank_ne R hE

end Module

/-! ### The 3-sphere -/

section Sphere

variable (R : Type*) [CommRing R]

/-- **Every link of the 3-sphere is a trivial link in the skein module**: the class of an
oriented link with `n` components is the class of the trivial link with `n` components. -/
theorem mk_eq_mk_unlink (n : ℕ)
    (K : Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n) :
    CrossingChangeSkeinModule.mk R K = CrossingChangeSkeinModule.mk R (unlink n).toSphere :=
  CrossingChangeSkeinModule.mk_eq_mk_unlink R n K

/-- **The skein module of the 3-sphere.**  It is the free module on the numbers of components:
there is a linear isomorphism with the free module on the natural numbers which sends the class
of every oriented link with `n` components to the generator `n`. -/
theorem exists_linearEquiv_finsupp :
    ∃ e : CrossingChangeSkeinModule (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) R
        ≃ₗ[R] (ℕ →₀ R),
      ∀ (n : ℕ) (K : Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n),
        e (CrossingChangeSkeinModule.mk R K) = Finsupp.single n 1 :=
  CrossingChangeSkeinModule.exists_linearEquiv_finsupp R

/-- Two links of the 3-sphere have the same class, over a nontrivial ring, exactly when they
have the same number of components. -/
theorem mk_eq_mk_iff [Nontrivial R] {n m : ℕ}
    (K : Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n)
    (K' : Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m) :
    CrossingChangeSkeinModule.mk R K = CrossingChangeSkeinModule.mk R K' ↔ n = m := by
  constructor
  · intro h
    by_contra hnm
    exact mk_ne_mk_of_ne R hnm K K' h
  · rintro rfl
    rw [mk_eq_mk_unlink R n K, mk_eq_mk_unlink R n K']

/-- The Hopf link has the class of the trivial link with two components, although the two links
are not equivalent. -/
theorem mk_hopfLink :
    CrossingChangeSkeinModule.mk R hopfLink.toSphere =
        CrossingChangeSkeinModule.mk R (unlink 2).toSphere ∧
      ¬ hopfLink.toSphere.Equivalent (unlink 2).toSphere :=
  ⟨mk_eq_mk_unlink R 2 _, fun h =>
    polynomial_hopfLink_ne_unlink_two (polynomial_eq_of_equivalent h)⟩

/-- The left-handed trefoil has the class of the unknot, although it is not equivalent to the
unknot. -/
theorem mk_leftTrefoil :
    CrossingChangeSkeinModule.mk R leftTrefoil.toSphere =
        CrossingChangeSkeinModule.mk R unknot.toSphere ∧
      ¬ leftTrefoil.toSphere.Equivalent unknot.toSphere := by
  refine ⟨?_, fun h =>
    PolynomialSanity.polynomial_leftTrefoil_ne_unknot (polynomial_eq_of_equivalent h)⟩
  rw [mk_eq_mk_unlink R 1 leftTrefoil.toSphere, mk_eq_mk_unlink R 1 unknot.toSphere]

end Sphere

/-! ### A disjoint union of two manifolds -/

section Sum

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {M' : Type*} [TopologicalSpace M'] [ChartedSpace H M'] (R : Type*) [CommRing R]

/-- **A crossing change keeps every component in its summand.**  If two links of a disjoint
union `M ⊕ M'` differ by a crossing change, a component of the one lies in `M'` exactly when the
component of the other with the same number does: the two links agree outside the ball of the
crossing, and the ball lies in one summand. -/
theorem isRight_eq_of_isCrossingChange {n : ℕ} {Lp Lm : Link I (M ⊕ M') n}
    (h : IsCrossingChange Lp Lm) (k : Fin n) (s t : ℝ) :
    (Lp k s).isRight = (Lm k t).isRight := by
  rw [Lp.isRight_apply k s 0, Lm.isRight_apply k t 0]
  exact h.isRight_eq k

/-- **The number of components in the second summand.**  There is a linear map of the skein
module of a disjoint union `M ⊕ M'` to the free module on the natural numbers which sends the
class of every oriented link to the generator numbered by the number of its components that lie
in `M'`, those whose point at the parameter `0` is in `M'`. -/
theorem exists_rightCount :
    ∃ F : CrossingChangeSkeinModule I (M ⊕ M') R →ₗ[R] (ℕ →₀ R),
      ∀ (n : ℕ) (K : Link I (M ⊕ M') n),
        F (CrossingChangeSkeinModule.mk R K) =
          Finsupp.single (Finset.univ.filter fun i => (K i 0).isRight = true).card 1 :=
  CrossingChangeSkeinModule.exists_rightCount R

/-- Two links of a disjoint union `M ⊕ M'` that do not have the same number of components in
`M'` have different classes, over a nontrivial ring. -/
theorem mk_ne_mk_of_card_isRight_ne [Nontrivial R] {n m : ℕ} (K : Link I (M ⊕ M') n)
    (K' : Link I (M ⊕ M') m)
    (h : (Finset.univ.filter fun i => (K i 0).isRight = true).card ≠
      (Finset.univ.filter fun i => (K' i 0).isRight = true).card) :
    CrossingChangeSkeinModule.mk R K ≠ CrossingChangeSkeinModule.mk R K' := by
  obtain ⟨F, hF⟩ := CrossingChangeSkeinModule.exists_rightCount (I := I) (M := M) (M' := M') R
  intro e
  have h1 := hF n K
  rw [e, hF] at h1
  exact h (Finsupp.single_left_injective (one_ne_zero (α := R)) h1).symm

/-- **Two links with two components and different classes.**  In two copies of `ℝ³` there are
a link with two components in the first copy and a link with one component in each copy, and
two such links have different classes over a nontrivial ring, although both have two
components: a crossing change does not move a component to the other copy.  In the 3-sphere two
links with the same number of components have the same class. -/
theorem exists_mk_ne_mk_of_two_components [Nontrivial R] :
    ∃ K K' : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3) ⊕ EuclideanSpace ℝ (Fin 3)) 2,
      (K 0 0).isRight = false ∧ (K 1 0).isRight = false ∧ (K' 0 0).isRight = false ∧
        (K' 1 0).isRight = true ∧
          CrossingChangeSkeinModule.mk R K ≠ CrossingChangeSkeinModule.mk R K' := by
  refine ⟨(unlink 2).sumOf ![false, false], (unlink 2).sumOf ![false, true], rfl, rfl, rfl, rfl,
    mk_ne_mk_of_card_isRight_ne R _ _ ?_⟩
  rw [Link.card_filter_isRight_sumOf, Link.card_filter_isRight_sumOf]
  decide

end Sum

end Knot.CrossingChangeSkeinModuleSanity
