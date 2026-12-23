/-
Tests for the HOMFLYPT skein module of an oriented 3-manifold.
-/
import Canon.Homfly.Invariant
import Canon.Homfly.Invariant.Sanity
import Canon.Homfly.SkeinModule
import Canon.Homfly.Witnesses.HopfValue
import Canon.Lemmas.Homfly.SkeinModule
import Canon.Lemmas.Homfly.SkeinModuleEuclidean
import Canon.Lemmas.Knot.SkeinTriple.Mirror
import Canon.Lemmas.Knot.SphereEquivalence
import Canon.Lemmas.Knot.TrefoilKnotted
import Canon.Lemmas.Skein.EmptyClass
import Mathlib.Algebra.Polynomial.Laurent
import Mathlib.Algebra.Ring.Rat
import Mathlib.LinearAlgebra.Basis.Basic
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Tests for the HOMFLYPT skein module of an oriented 3-manifold

`Homfly.SkeinModule o` is the value of the quotient `Homfly.SkeinModule.Over o R v z` at the ring
`ℤ[v, v⁻¹, z, z⁻¹]` and its two variables.  The first section tests the quotient in any oriented
manifold and over any commutative ring; the second tests the skein triples and the trivial knots
of the 3-sphere against the skein triples of diagrams; the third computes the quotient for the
3-sphere, where `v` and `z` can be given rational values; the last section reads the results in
`Homfly.SkeinModule` itself.
-/

namespace Homfly

namespace SkeinModuleSanity

open scoped Manifold ContDiff

open Knot Finsupp

/-! ### The classes of links and the relations between them, in any oriented manifold -/

section Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] (o : Manifold.Orientation I M) (R : Type*) [CommRing R] (v : Rˣ) (z : R)

/-- `Homfly.SkeinModule.Over.mk` takes the same value on equivalent oriented links. -/
theorem mk_eq_of_equivalent {n : ℕ} {K K' : Knot.Link I M n} (h : K.Equivalent K') :
    SkeinModule.Over.mk o R v z K = SkeinModule.Over.mk o R v z K' :=
  SkeinModule.Over.mk_eq_of_equivalent o R v z h

/-- The class of a multiple of a generator. -/
theorem mk_single {n : ℕ} (K : Knot.Link I M n) (c : R) :
    (Submodule.Quotient.mk (single (LinkClass.of K) c) : SkeinModule.Over o R v z) =
      c • SkeinModule.Over.mk o R v z K :=
  SkeinModule.Over.mk_single o R v z K c

/-- The skein relation `v⁻¹ L₊ - v L₋ = z L₀` holds in `Homfly.SkeinModule.Over` for the classes
`Homfly.SkeinModule.Over.mk` of three links which form a skein triple in a coordinate ball. -/
theorem mk_skein {n m : ℕ} {Kp Km : Knot.Link I M n} {K0 : Knot.Link I M m}
    (h : Knot.IsSkeinTriple o Kp Km K0) :
    ((v⁻¹ : Rˣ) : R) • SkeinModule.Over.mk o R v z Kp - (v : R) • SkeinModule.Over.mk o R v z Km =
      z • SkeinModule.Over.mk o R v z K0 :=
  SkeinModule.Over.mk_skein o R v z h

/-- The relation `v⁻¹ ∅ - v ∅ = z T₁` between the classes `Homfly.SkeinModule.Over.mk` of the empty
link and of any trivial knot `T₁` holds in `Homfly.SkeinModule.Over`. -/
theorem mk_trivialKnot (K : Knot.Link I M 0) {T : Knot.Link I M 1} (h : Knot.IsTrivialKnot o T) :
    ((v⁻¹ : Rˣ) : R) • SkeinModule.Over.mk o R v z K - (v : R) • SkeinModule.Over.mk o R v z K =
      z • SkeinModule.Over.mk o R v z T :=
  SkeinModule.Over.mk_trivialKnot o R v z K h

/-- The classes `Homfly.SkeinModule.Over.mk` of the oriented links span
`Homfly.SkeinModule.Over`. -/
theorem span_range_mk :
    Submodule.span R {x : SkeinModule.Over o R v z | ∃ (n : ℕ) (K : Knot.Link I M n),
      x = SkeinModule.Over.mk o R v z K} = ⊤ :=
  SkeinModule.Over.span_range_mk o R v z

/-- The universal property of `Homfly.SkeinModule.Over`: a function on oriented links with values in
an `R`-module that is constant on classes of equivalent links and satisfies the skein relation
for the skein triples and the relation of the empty link for the trivial knots factors through
`Homfly.SkeinModule.Over.mk` by a linear map. -/
theorem exists_lift {N : Type*} [AddCommGroup N] [Module R N]
    (g : (n : ℕ) → Knot.Link I M n → N)
    (hg : ∀ (n : ℕ) (K K' : Knot.Link I M n), K.Equivalent K' → g n K = g n K')
    (hskein : ∀ (n m : ℕ) (Kp Km : Knot.Link I M n) (K0 : Knot.Link I M m),
      Knot.IsSkeinTriple o Kp Km K0 →
        ((v⁻¹ : Rˣ) : R) • g n Kp - (v : R) • g n Km = z • g m K0)
    (hempty : ∀ (K : Knot.Link I M 0) (T : Knot.Link I M 1), Knot.IsTrivialKnot o T →
      ((v⁻¹ : Rˣ) : R) • g 0 K - (v : R) • g 0 K = z • g 1 T) :
    ∃ φ : SkeinModule.Over o R v z →ₗ[R] N, ∀ (n : ℕ) (K : Knot.Link I M n),
      φ (SkeinModule.Over.mk o R v z K) = g n K :=
  SkeinModule.Over.exists_lift o R v z g hg hskein hempty

/-- A linear map out of `Homfly.SkeinModule.Over` is determined by its values on the classes
`Homfly.SkeinModule.Over.mk` of links. -/
theorem lift_unique {N : Type*} [AddCommGroup N] [Module R N]
    (φ ψ : SkeinModule.Over o R v z →ₗ[R] N)
    (h : ∀ (n : ℕ) (K : Knot.Link I M n),
      φ (SkeinModule.Over.mk o R v z K) = ψ (SkeinModule.Over.mk o R v z K)) : φ = ψ := by
  have h1 : (⊤ : Submodule R (SkeinModule.Over o R v z)) ≤ LinearMap.eqLocus φ ψ := by
    rw [← span_range_mk o R v z, Submodule.span_le]
    rintro x ⟨n, K, rfl⟩
    exact h n K
  exact LinearMap.ext fun x => h1 Submodule.mem_top

/-- For `z = v⁻¹ - v` there is a linear functional on `Homfly.SkeinModule.Over` with value `1` on
the class `Homfly.SkeinModule.Over.mk` of every link, in every oriented manifold: the relations
have coefficient sum zero. -/
theorem exists_augmentation :
    ∃ ε : SkeinModule.Over o R v (((v⁻¹ : Rˣ) : R) - (v : R)) →ₗ[R] R, ∀ (n : ℕ)
      (K : Knot.Link I M n), ε (SkeinModule.Over.mk o R v (((v⁻¹ : Rˣ) : R) - (v : R)) K) = 1 :=
  exists_lift o R v _ (fun _ _ => (1 : R)) (fun _ _ _ _ => rfl)
    (fun _ _ _ _ _ _ => by simp only [smul_eq_mul]; ring)
    (fun _ _ _ => by simp only [smul_eq_mul]; ring)

/-- Over a nontrivial ring and for `z = v⁻¹ - v`, no class `Homfly.SkeinModule.Over.mk` of a link is
zero in `Homfly.SkeinModule.Over`, in any oriented manifold. -/
theorem mk_ne_zero [Nontrivial R] {n : ℕ} (K : Knot.Link I M n) :
    SkeinModule.Over.mk o R v (((v⁻¹ : Rˣ) : R) - (v : R)) K ≠ 0 := by
  obtain ⟨ε, hε⟩ := exists_augmentation o R v
  intro h
  have h1 := hε n K
  rw [h, map_zero] at h1
  exact zero_ne_one h1

/-- The three links of a skein triple have components: `L₊` and `L₋` at least one, which passes
through the ball, and `L₀` at least one. -/
theorem isSkeinTriple_pos {n m : ℕ} {Kp Km : Knot.Link I M n} {K0 : Knot.Link I M m}
    (h : Knot.IsSkeinTriple o Kp Km K0) : 0 < n ∧ 0 < m := by
  refine ⟨?_, h.pos⟩
  obtain ⟨-, -, ⟨i, -⟩, -⟩ := h
  exact i.pos

/-- The links `L₊` and `L₋` of a skein triple are different: they pass through the centre of the
ball at different heights.  So no pair `(K, K)` is the pair `(L₊, L₋)` of a skein triple. -/
theorem isSkeinTriple_ne {n m : ℕ} {Kp Km : Knot.Link I M n} {K0 : Knot.Link I M m}
    (h : Knot.IsSkeinTriple o Kp Km K0) : Kp ≠ Km :=
  h.ne

/-- Reversing the orientation of a Hausdorff manifold exchanges the positive and the negative
crossing: `(L₊, L₋, L₀)` is a skein triple for the reversed orientation exactly when
`(L₋, L₊, L₀)` is a skein triple for the orientation. -/
theorem isSkeinTriple_neg_iff [T2Space M] {n m : ℕ} {Kp Km : Knot.Link I M n}
    {K0 : Knot.Link I M m} :
    Knot.IsSkeinTriple (-o) Kp Km K0 ↔ Knot.IsSkeinTriple o Km Kp K0 :=
  Knot.isSkeinTriple_neg_iff

/-- The trivial knots are the same for an orientation and for the reversed orientation. -/
theorem isTrivialKnot_neg_iff {T : Knot.Link I M 1} :
    Knot.IsTrivialKnot (-o) T ↔ Knot.IsTrivialKnot o T :=
  Knot.isTrivialKnot_neg_iff

/-- The skein expressions `Homfly.SkeinModule.relators` of a Hausdorff manifold with the reversed
orientation, for `v` and `z`, are the negatives of the skein expressions of the manifold for
`v⁻¹` and `-z`. -/
theorem neg_mem_relators_neg [T2Space M] {x : LinkClass I M →₀ R}
    (hx : x ∈ SkeinModule.relators (-o) R v z) : -x ∈ SkeinModule.relators o R v⁻¹ (-z) := by
  rcases hx with ⟨n, m, Kp, Km, K0, h, rfl⟩ | ⟨K, T, h, rfl⟩
  · refine Or.inl ⟨n, m, Km, Kp, K0, Knot.IsSkeinTriple.of_neg h, ?_⟩
    rw [inv_inv]
    simp only [neg_smul]
    abel
  · refine Or.inr ⟨K, T, Knot.IsTrivialKnot.of_neg h, ?_⟩
    rw [inv_inv]
    simp only [neg_smul]
    abel

/-- Mirror symmetry: `Homfly.SkeinModule.Over` of a Hausdorff manifold with the reversed
orientation, for `v` and `z`, is `Homfly.SkeinModule.Over` of the manifold for `v⁻¹` and `-z`, by a
linear isomorphism which sends the class of every oriented link to its class. -/
theorem exists_negEquiv [T2Space M] :
    ∃ e : SkeinModule.Over (-o) R v z ≃ₗ[R] SkeinModule.Over o R v⁻¹ (-z),
      ∀ (n : ℕ) (K : Knot.Link I M n),
        e (SkeinModule.Over.mk (-o) R v z K) = SkeinModule.Over.mk o R v⁻¹ (-z) K := by
  have hspan : Submodule.span R (SkeinModule.relators (-o) R v z) =
      Submodule.span R (SkeinModule.relators o R v⁻¹ (-z)) := by
    apply le_antisymm
    · rw [Submodule.span_le]
      intro x hx
      have h := Submodule.subset_span (R := R) (neg_mem_relators_neg o R v z hx)
      simpa using Submodule.neg_mem _ h
    · rw [Submodule.span_le]
      intro x hx
      have hx' : x ∈ SkeinModule.relators (-(-o)) R v⁻¹ (-z) := by
        rw [Manifold.Orientation.neg_neg]
        exact hx
      have h := Submodule.subset_span (R := R) (neg_mem_relators_neg (-o) R v⁻¹ (-z) hx')
      rw [inv_inv, neg_neg] at h
      simpa using Submodule.neg_mem _ h
  exact ⟨Submodule.quotEquivOfEq _ _ hspan, fun n K => Submodule.quotEquivOfEq_mk _ _ _ _⟩

/-- In a Hausdorff manifold, a skein triple `(L₊, L₋, L₀)` for the reversed orientation gives the
relation `v⁻¹ L₋ - v L₊ = z L₀` in `Homfly.SkeinModule.Over` for the orientation: the crossing
which is positive for one orientation of the manifold is negative for the other. -/
theorem mk_skein_of_neg [T2Space M] {n m : ℕ} {Kp Km : Knot.Link I M n} {K0 : Knot.Link I M m}
    (h : Knot.IsSkeinTriple (-o) Kp Km K0) :
    ((v⁻¹ : Rˣ) : R) • SkeinModule.Over.mk o R v z Km -
        (v : R) • SkeinModule.Over.mk o R v z Kp =
      z • SkeinModule.Over.mk o R v z K0 :=
  mk_skein o R v z ((isSkeinTriple_neg_iff o).1 h)

/-- In a manifold whose dimension is not three there are no coordinate balls, hence no skein
triples and no trivial knots: `Homfly.SkeinModule.relators` is empty. -/
theorem relators_eq_empty (hE : Module.finrank ℝ E ≠ 3) : SkeinModule.relators o R v z = ∅ := by
  refine Set.eq_empty_of_forall_notMem fun x hx => ?_
  rcases hx with ⟨n, m, Kp, Km, K0, ⟨φ, hφ, -⟩, -⟩ | ⟨K, T, ⟨φ, hφ, -⟩, -⟩
  · exact hE hφ.finrank_eq
  · exact hE hφ.finrank_eq

/-- In a manifold whose dimension is not three, and over a nontrivial ring, two oriented links
have the same class `Homfly.SkeinModule.Over.mk` only if they have the same isotopy class: the
module is the free module on the isotopy classes. -/
theorem mk_eq_mk_iff_of_finrank_ne [Nontrivial R] (hE : Module.finrank ℝ E ≠ 3) {n n' : ℕ}
    (K : Knot.Link I M n) (K' : Knot.Link I M n') :
    SkeinModule.Over.mk o R v z K = SkeinModule.Over.mk o R v z K' ↔
      LinkClass.of K = LinkClass.of K' := by
  constructor
  · intro h
    have h1 : single (LinkClass.of K) (1 : R) - single (LinkClass.of K') 1 ∈
        Submodule.span R (SkeinModule.relators o R v z) := by
      rw [← Submodule.Quotient.mk_eq_zero, Submodule.Quotient.mk_sub, sub_eq_zero]
      exact h
    rw [relators_eq_empty o R v z hE, Submodule.span_empty, Submodule.mem_bot,
      sub_eq_zero] at h1
    exact (single_left_injective (one_ne_zero (α := R))) h1
  · intro h
    unfold SkeinModule.Over.mk
    rw [h]

end Manifold

/-! ### Skein triples and trivial knots of the 3-sphere -/

section Triples

/-- Three links which form a skein triple in a coordinate ball of the 3-sphere form a skein
triple of oriented links in the sense of diagrams: they have diagrams which differ at one
crossing, positive for `L₊`, negative for `L₋` and smoothed for `L₀`. -/
theorem isLinkSkeinTriple_of_isSkeinTriple {n m : ℕ}
    {Kp Km : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n}
    {K0 : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m}
    (h : Knot.IsSkeinTriple (Manifold.sphereOrientation 3) Kp Km K0) :
    Diagram.IsLinkSkeinTriple Kp Km K0 :=
  h.isLinkSkeinTriple

/-- A skein triple in a coordinate ball of `ℝ³` is a skein triple in a coordinate ball of the
3-sphere. -/
theorem isSkeinTriple_toSphere {n m : ℕ}
    {Kp Km : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n}
    {K0 : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) m}
    (h : Knot.IsSkeinTriple (Manifold.Orientation.euclidean 3) Kp Km K0) :
    Knot.IsSkeinTriple (Manifold.sphereOrientation 3) Kp.toSphere Km.toSphere K0.toSphere :=
  h.toSphere

/-- The curl: for every `n` there is a skein triple in a coordinate ball of the 3-sphere whose
links `L₊` and `L₋` are isotopic to the trivial link with `n + 1` components and whose link `L₀`
is isotopic to the trivial link with `n + 2` components. -/
theorem exists_isSkeinTriple_unlink (n : ℕ) :
    ∃ (Kp Km : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) (n + 1))
      (K0 : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) (n + 2)),
      Knot.IsSkeinTriple (Manifold.sphereOrientation 3) Kp Km K0 ∧
        Kp.IsotopicB (unlink (n + 1)).toSphere ∧ Km.IsotopicB (unlink (n + 1)).toSphere ∧
        K0.IsotopicB (unlink (n + 2)).toSphere := by
  obtain ⟨Kp, Km, K0, hT, hp, hm, h0⟩ := Knot.exists_isSkeinTriple_unlink_ball n
  exact ⟨_, _, _, hT.toSphere, Link.isotopic_toSphere_iff.2 hp, Link.isotopic_toSphere_iff.2 hm,
    Link.isotopic_toSphere_iff.2 h0⟩

/-- The standard unknot is a trivial knot of the 3-sphere. -/
theorem isTrivialKnot_unknot :
    Knot.IsTrivialKnot (Manifold.sphereOrientation 3) unknot.toSphere :=
  Knot.isTrivialKnot_unknot_toSphere

/-- Every trivial knot of the 3-sphere is isotopic to the standard unknot: the relations
`v⁻¹ ∅ - v ∅ - z T₁` of the 3-sphere, one for each trivial knot, all have the same class of
`T₁`. -/
theorem isotopic_unknot_of_isTrivialKnot
    {T : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}
    (h : Knot.IsTrivialKnot (Manifold.sphereOrientation 3) T) : T.IsotopicB unknot.toSphere :=
  h.isotopic_unknot_toSphere

/-- The left-handed trefoil is not a trivial knot of the 3-sphere. -/
theorem not_isTrivialKnot_leftTrefoil :
    ¬ Knot.IsTrivialKnot (Manifold.sphereOrientation 3) leftTrefoil.toSphere := fun h =>
  not_isotopic_leftTrefoil_unknot (Link.isotopic_toSphere_iff.1 h.isotopic_unknot_toSphere)

/-- The skein expressions `Homfly.SkeinModule.relators` of the 3-sphere are skein expressions of
diagrams: each is `v⁻¹ L₊ - v L₋ - z L₀` for three links which form a skein triple of oriented
link diagrams, or `v⁻¹ ∅ - v ∅ - z T₁` for a knot `T₁` isotopic to the standard unknot. -/
theorem relators_sphere (R : Type*) [CommRing R] (v : Rˣ) (z : R)
    {x : LinkClass (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) →₀ R}
    (hx : x ∈ SkeinModule.relators (Manifold.sphereOrientation 3) R v z) :
    (∃ (n m : ℕ) (Kp Km : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n)
        (K0 : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m),
        Diagram.IsLinkSkeinTriple Kp Km K0 ∧
          x = ((v⁻¹ : Rˣ) : R) • single (LinkClass.of Kp) 1 -
            (v : R) • single (LinkClass.of Km) 1 - z • single (LinkClass.of K0) 1) ∨
      ∃ T : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1,
        T.IsotopicB unknot.toSphere ∧
          x = ((v⁻¹ : Rˣ) : R) • single (LinkClass.of (unlink 0).toSphere) 1 -
            (v : R) • single (LinkClass.of (unlink 0).toSphere) 1 -
              z • single (LinkClass.of T) 1 := by
  rcases hx with ⟨n, m, Kp, Km, K0, h, rfl⟩ | ⟨K, T, h, rfl⟩
  · exact Or.inl ⟨n, m, Kp, Km, K0, h.isLinkSkeinTriple, rfl⟩
  · have hK : K = (unlink 0).toSphere := Link.ext fun i => i.elim0
    subst hK
    exact Or.inr ⟨T, h.isotopic_unknot_toSphere, rfl⟩

end Triples

/-! ### The quotient for the 3-sphere, over any commutative ring -/

variable (R : Type*) [CommRing R] (v : Rˣ) (z : R)

/-- The relation `v⁻¹ ∅ - v ∅ = z T₁` between the classes `Homfly.SkeinModule.Over.mk` of the empty
link and of the standard unknot holds in `Homfly.SkeinModule.Over` for the 3-sphere. -/
theorem mk_empty :
    ((v⁻¹ : Rˣ) : R) •
          SkeinModule.Over.mk (Manifold.sphereOrientation 3) R v z (unlink 0).toSphere -
        (v : R) • SkeinModule.Over.mk (Manifold.sphereOrientation 3) R v z (unlink 0).toSphere =
      z • SkeinModule.Over.mk (Manifold.sphereOrientation 3) R v z unknot.toSphere :=
  mk_trivialKnot _ R v z _ isTrivialKnot_unknot

/-- Every trivial knot of the 3-sphere has the class `Homfly.SkeinModule.Over.mk` of the standard
unknot: the relations `v⁻¹ ∅ - v ∅ = z T₁`, one for each trivial knot `T₁`, are one relation. -/
theorem mk_eq_mk_unknot_of_isTrivialKnot
    {T : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}
    (h : Knot.IsTrivialKnot (Manifold.sphereOrientation 3) T) :
    SkeinModule.Over.mk (Manifold.sphereOrientation 3) R v z T =
      SkeinModule.Over.mk (Manifold.sphereOrientation 3) R v z unknot.toSphere :=
  mk_eq_of_equivalent _ R v z (isotopic_unknot_of_isTrivialKnot h).equivalent

/-- The trivial link with one component is the unknot. -/
theorem unlink_one : unlink 1 = unknot := by
  refine Link.ext fun i t => ?_
  have hi : i = 0 := Subsingleton.elim i 0
  subst hi
  show unlinkCurve ((0 : Fin 1) : ℕ) t = unknotCurve t
  rw [Fin.val_zero, unlinkCurve_zero]

/-- In `Homfly.SkeinModule.Over` for the 3-sphere the classes of the trivial links satisfy
`z Oₙ₊₁ = (v⁻¹ - v) Oₙ` for every `n`, the empty link `O₀` included. -/
theorem mk_unlink_succ (n : ℕ) :
    z • SkeinModule.Over.mk (Manifold.sphereOrientation 3) R v z (unlink (n + 1)).toSphere =
      (((v⁻¹ : Rˣ) : R) - (v : R)) •
        SkeinModule.Over.mk (Manifold.sphereOrientation 3) R v z (unlink n).toSphere := by
  cases n with
  | zero =>
    rw [zero_add, unlink_one, sub_smul]
    exact (mk_empty R v z).symm
  | succ n =>
    obtain ⟨Kp, Km, K0, hT, hp, hm, h0⟩ := exists_isSkeinTriple_unlink n
    have e := mk_skein _ R v z hT
    rw [mk_eq_of_equivalent _ R v z hp.equivalent, mk_eq_of_equivalent _ R v z hm.equivalent,
      mk_eq_of_equivalent _ R v z h0.equivalent] at e
    rw [sub_smul]
    exact e.symm

/-- In `Homfly.SkeinModule.Over` for the 3-sphere the class of the trivial link with `n` components
satisfies `zⁿ Oₙ = (v⁻¹ - v)ⁿ ∅`. -/
theorem mk_unlink (n : ℕ) :
    z ^ n • SkeinModule.Over.mk (Manifold.sphereOrientation 3) R v z (unlink n).toSphere =
      (((v⁻¹ : Rˣ) : R) - (v : R)) ^ n •
        SkeinModule.Over.mk (Manifold.sphereOrientation 3) R v z (unlink 0).toSphere := by
  induction n with
  | zero => rw [pow_zero, pow_zero]
  | succ n ih =>
    rw [pow_succ, mul_smul, mk_unlink_succ, smul_comm, ih, pow_succ, mul_smul, smul_comm]

/-- Over the rational numbers, with `v = 2` and `z = -3 / 2`, the class of the unknot in
`Homfly.SkeinModule.Over` for the 3-sphere is the class of the empty link, and it is not zero. -/
theorem mk_unknot_rat (v : ℚˣ) (hv : (v : ℚ) = 2) :
    SkeinModule.Over.mk (Manifold.sphereOrientation 3) ℚ v (-3 / 2) unknot.toSphere =
        SkeinModule.Over.mk (Manifold.sphereOrientation 3) ℚ v (-3 / 2) (unlink 0).toSphere ∧
      SkeinModule.Over.mk (Manifold.sphereOrientation 3) ℚ v (-3 / 2) unknot.toSphere ≠ 0 := by
  have h2 : ((v⁻¹ : ℚˣ) : ℚ) - (v : ℚ) = -3 / 2 := by
    rw [Units.val_inv_eq_inv_val, hv]
    norm_num
  constructor
  · have h1 := mk_empty ℚ v (-3 / 2)
    rw [← sub_smul, h2] at h1
    have h3 := congrArg (fun x => (-2 / 3 : ℚ) • x) h1
    simp only [smul_smul] at h3
    norm_num at h3
    exact h3.symm
  · have h1 := mk_ne_zero (Manifold.sphereOrientation 3) ℚ v unknot.toSphere
    rwa [h2] at h1

/-- Over the rational numbers, with `v = 2` and `z = -3 / 2`, the class `Homfly.SkeinModule.Over.mk`
of the empty link is not zero in `Homfly.SkeinModule.Over` for the 3-sphere. -/
theorem mk_empty_ne_zero_rat (v : ℚˣ) (hv : (v : ℚ) = 2) :
    SkeinModule.Over.mk (Manifold.sphereOrientation 3) ℚ v (-3 / 2) (unlink 0).toSphere ≠ 0 := by
  have h2 : ((v⁻¹ : ℚˣ) : ℚ) - (v : ℚ) = -3 / 2 := by
    rw [Units.val_inv_eq_inv_val, hv]
    norm_num
  have h1 := mk_ne_zero (Manifold.sphereOrientation 3) ℚ v (unlink 0).toSphere
  rwa [h2] at h1

/-- Over the rational numbers, with `v = 2` and `z = -3 / 2`, the class `Homfly.SkeinModule.Over.mk`
of the trivial link with two components is the class of the unknot in `Homfly.SkeinModule.Over`
for the 3-sphere. -/
theorem mk_unlink_two_rat (v : ℚˣ) (hv : (v : ℚ) = 2) :
    SkeinModule.Over.mk (Manifold.sphereOrientation 3) ℚ v (-3 / 2) (unlink 2).toSphere =
      SkeinModule.Over.mk (Manifold.sphereOrientation 3) ℚ v (-3 / 2) unknot.toSphere := by
  have h2 : ((v⁻¹ : ℚˣ) : ℚ) - (v : ℚ) = -3 / 2 := by
    rw [Units.val_inv_eq_inv_val, hv]
    norm_num
  have h1 := mk_unlink_succ ℚ v (-3 / 2) 1
  rw [h2, unlink_one] at h1
  have h3 := congrArg (fun x => (-2 / 3 : ℚ) • x) h1
  simp only [smul_smul] at h3
  norm_num at h3
  exact h3

/-! ### The skein module of the 3-sphere and the HOMFLY polynomial -/

/-- A function with `Homfly.IsHomflyPolynomial` for the parameters `v⁻¹` and `z` extends to a
linear functional on `Homfly.SkeinModule.Over` for the 3-sphere with parameters `v` and `z`: it
takes the value `P(K)` on the class of a link `K` with at least one component and any value `e`
with `(v⁻¹ - v) e = z` on the class of the empty link. -/
theorem exists_functional_of_isHomflyPolynomial
    {P : (n : ℕ) → Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) (n + 1) → R}
    (h : IsHomflyPolynomial v⁻¹ z P) (e : R) (he : (((v⁻¹ : Rˣ) : R) - (v : R)) * e = z) :
    ∃ φ : SkeinModule.Over (Manifold.sphereOrientation 3) R v z →ₗ[R] R,
      φ (SkeinModule.Over.mk (Manifold.sphereOrientation 3) R v z (unlink 0).toSphere) = e ∧
        ∀ (n : ℕ)
          (K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) (n + 1)),
          φ (SkeinModule.Over.mk (Manifold.sphereOrientation 3) R v z K) = P n K := by
  obtain ⟨h1, h2, h3, -⟩ := h
  rw [inv_inv] at h3
  let g : (n : ℕ) → Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n → R :=
    fun n => match n with
      | 0 => fun _ => e
      | n + 1 => fun K => P n K
  have hg : ∀ (n : ℕ)
      (K K' : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n),
      K.Equivalent K' → g n K = g n K' := by
    intro n
    cases n with
    | zero => exact fun _ _ _ => rfl
    | succ n => exact h1 n
  have hskein : ∀ (n m : ℕ)
      (Kp Km : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n)
      (K0 : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m),
      Knot.IsSkeinTriple (Manifold.sphereOrientation 3) Kp Km K0 →
        ((v⁻¹ : Rˣ) : R) • g n Kp - (v : R) • g n Km = z • g m K0 := by
    intro n m Kp Km K0 hK
    obtain ⟨hn, hm⟩ := isSkeinTriple_pos _ hK
    cases n with
    | zero => exact absurd hn (lt_irrefl 0)
    | succ n =>
      cases m with
      | zero => exact absurd hm (lt_irrefl 0)
      | succ m => exact h3 n m Kp Km K0 hK
  obtain ⟨φ, hφ⟩ := exists_lift (Manifold.sphereOrientation 3) R v z g hg hskein (by
    intro K T hT
    show ((v⁻¹ : Rˣ) : R) • e - (v : R) • e = z • P 0 T
    rw [h1 0 T _ hT.isotopic_unknot_toSphere.equivalent, h2, smul_eq_mul, smul_eq_mul,
      smul_eq_mul, mul_one, ← sub_mul, he])
  exact ⟨φ, hφ 0 _, fun n K => hφ (n + 1) K⟩

/-! ### Freeness, and the class of a knot -/

/-- If `z` is invertible and `P` is a function with `Homfly.IsHomflyPolynomial` for the
parameters `v⁻¹` and `z`, the class `Homfly.SkeinModule.Over.mk` of every link `K` of the 3-sphere
with at least one component is `P(K)` times the class of the unknot. -/
theorem mk_eq_smul_mk_unknot (hz : IsUnit z)
    {P : (n : ℕ) → Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) (n + 1) → R}
    (hP : IsHomflyPolynomial v⁻¹ z P) (n : ℕ)
    (K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) (n + 1)) :
    SkeinModule.Over.mk (Manifold.sphereOrientation 3) R v z K =
      P n K • SkeinModule.Over.mk (Manifold.sphereOrientation 3) R v z unknot.toSphere :=
  SkeinModule.Over.mk_eq_smul_mk_unknot hz hP n K

/-- When `z` is invertible, `Homfly.SkeinModule.Over` for the 3-sphere is free of rank one, over
every commutative ring: it has a basis whose only element is the class
`Homfly.SkeinModule.Over.mk` of the empty link. -/
theorem exists_basis_mk_empty (hz : IsUnit z) :
    ∃ b : Module.Basis (Fin 1) R (SkeinModule.Over (Manifold.sphereOrientation 3) R v z),
      b 0 = SkeinModule.Over.mk (Manifold.sphereOrientation 3) R v z (unlink 0).toSphere := by
  obtain ⟨z', hz'⟩ := hz.exists_right_inv
  have hδ : z * (z' * (((v⁻¹ : Rˣ) : R) - (v : R))) =
      ((v⁻¹ : Rˣ) : R) - (((v⁻¹)⁻¹ : Rˣ) : R) := by
    rw [inv_inv]
    linear_combination (((v⁻¹ : Rˣ) : R) - (v : R)) * hz'
  obtain ⟨P, hP⟩ := InvariantSanity.exists_isHomflyPolynomial hz.isRegular.left hδ
  exact SkeinModule.Over.exists_basis z' hz' hP

/-- When `z` is invertible, the skein relation `v⁻¹ L₊ - v L₋ = z L₀` holds in
`Homfly.SkeinModule.Over` for the 3-sphere for the classes of three links which form a skein
triple of diagrams: they have diagrams that differ at one crossing, positive for `L₊`, negative
for `L₋` and smoothed for `L₀`. -/
theorem mk_skein_of_isLinkSkeinTriple (hz : IsUnit z) {n m : ℕ}
    {Kp Km : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n}
    {K0 : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m}
    (h : Diagram.IsLinkSkeinTriple Kp Km K0) :
    ((v⁻¹ : Rˣ) : R) • SkeinModule.Over.mk (Manifold.sphereOrientation 3) R v z Kp -
        (v : R) • SkeinModule.Over.mk (Manifold.sphereOrientation 3) R v z Km =
      z • SkeinModule.Over.mk (Manifold.sphereOrientation 3) R v z K0 := by
  obtain ⟨z', hz'⟩ := hz.exists_right_inv
  have hδ : z * (z' * (((v⁻¹ : Rˣ) : R) - (v : R))) =
      ((v⁻¹ : Rˣ) : R) - (((v⁻¹)⁻¹ : Rˣ) : R) := by
    rw [inv_inv]
    linear_combination (((v⁻¹ : Rˣ) : R) - (v : R)) * hz'
  obtain ⟨P, hP⟩ := InvariantSanity.exists_isHomflyPolynomial hz.isRegular.left hδ
  have hn : n ≠ 0 := by
    rintro rfl
    obtain ⟨Pd, -, -, ⟨c, -⟩, ⟨L, -, D, ⟨comp, -, -⟩, -⟩, -, -⟩ := h
    exact (comp (c, 0)).elim0
  have hm : m ≠ 0 := by
    rintro rfl
    obtain ⟨Pd, Md, Zd, hT, -, -, hZ⟩ := h
    have h4 := hZ.numComponents_eq
    have h5 := hT.numComponents_pos
    omega
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm
  have e := hP.linkSkein h
  rw [inv_inv] at e
  rw [mk_eq_smul_mk_unknot R v z hz hP n Kp, mk_eq_smul_mk_unknot R v z hz hP n Km,
    mk_eq_smul_mk_unknot R v z hz hP m K0, smul_smul, smul_smul, smul_smul, ← sub_smul, e]

/-- The inclusion of `ℝ³` in the 3-sphere induces a linear isomorphism of the skein modules,
over every ring and for every `v` and `z`: there is a linear equivalence from
`Homfly.SkeinModule.Over` for `ℝ³` to `Homfly.SkeinModule.Over` for the 3-sphere which sends the
class of every link `K` of `ℝ³` to the class of `K` seen in the 3-sphere. -/
theorem exists_linearEquiv_toSphere :
    ∃ e : SkeinModule.Over (Manifold.Orientation.euclidean 3) R v z ≃ₗ[R]
        SkeinModule.Over (Manifold.sphereOrientation 3) R v z,
      ∀ (n : ℕ) (K : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n),
        e (SkeinModule.Over.mk (Manifold.Orientation.euclidean 3) R v z K) =
          SkeinModule.Over.mk (Manifold.sphereOrientation 3) R v z K.toSphere :=
  SkeinModule.Over.exists_linearEquiv_toSphere R v z

/-! ### The HOMFLYPT skein module, over `ℤ[v, v⁻¹, z, z⁻¹]` -/

section Laurent

open LaurentPolynomial

section Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] (o : Manifold.Orientation I M)

/-- The skein relation `v⁻¹ L₊ - v L₋ = z L₀` holds in `Homfly.SkeinModule` between the classes
`Homfly.SkeinModule.mk` of the links of a skein triple of any oriented manifold, with `v⁻¹`, `v`
and `z` written as Laurent monomials. -/
theorem skeinModule_mk_skein {n m : ℕ} {Kp Km : Knot.Link I M n} {K0 : Knot.Link I M m}
    (h : Knot.IsSkeinTriple o Kp Km K0) :
    (C (T (-1)) : LaurentPolynomial (LaurentPolynomial ℤ)) • SkeinModule.mk o Kp -
        (C (T 1) : LaurentPolynomial (LaurentPolynomial ℤ)) • SkeinModule.mk o Km =
      (T 1 : LaurentPolynomial (LaurentPolynomial ℤ)) • SkeinModule.mk o K0 :=
  mk_skein o _ laurentV (T 1) h

/-- The relation `v⁻¹ ∅ - v ∅ = z T₁` between the classes `Homfly.SkeinModule.mk` of the empty
link and of a trivial knot `T₁` holds in `Homfly.SkeinModule`, in any oriented manifold. -/
theorem skeinModule_mk_trivialKnot (K : Knot.Link I M 0) {T₁ : Knot.Link I M 1}
    (h : Knot.IsTrivialKnot o T₁) :
    (C (T (-1)) : LaurentPolynomial (LaurentPolynomial ℤ)) • SkeinModule.mk o K -
        (C (T 1) : LaurentPolynomial (LaurentPolynomial ℤ)) • SkeinModule.mk o K =
      (T 1 : LaurentPolynomial (LaurentPolynomial ℤ)) • SkeinModule.mk o T₁ :=
  mk_trivialKnot o _ laurentV (T 1) K h

/-- Equivalent oriented links have the same class `Homfly.SkeinModule.mk`. -/
theorem skeinModule_mk_eq_of_equivalent {n : ℕ} {K K' : Knot.Link I M n}
    (h : K.Equivalent K') : SkeinModule.mk o K = SkeinModule.mk o K' :=
  mk_eq_of_equivalent o _ laurentV (T 1) h

end Manifold

/-- The relation `v⁻¹ ∅ - v ∅ = z T₁` between the classes `Homfly.SkeinModule.mk` of the empty
link and of the standard unknot holds in `Homfly.SkeinModule` for the 3-sphere. -/
theorem skeinModule_mk_empty :
    (C (T (-1)) : LaurentPolynomial (LaurentPolynomial ℤ)) •
          SkeinModule.mk (Manifold.sphereOrientation 3) (unlink 0).toSphere -
        (C (T 1) : LaurentPolynomial (LaurentPolynomial ℤ)) •
          SkeinModule.mk (Manifold.sphereOrientation 3) (unlink 0).toSphere =
      (T 1 : LaurentPolynomial (LaurentPolynomial ℤ)) •
        SkeinModule.mk (Manifold.sphereOrientation 3) unknot.toSphere :=
  mk_empty _ laurentV (T 1)

/-- `Homfly.SkeinModule` for the 3-sphere is free of rank one: it has a basis whose only element
is the class `Homfly.SkeinModule.mk` of the empty link. -/
theorem skeinModule_exists_basis :
    ∃ b : Module.Basis (Fin 1) (LaurentPolynomial (LaurentPolynomial ℤ))
        (SkeinModule (Manifold.sphereOrientation 3)),
      b 0 = SkeinModule.mk (Manifold.sphereOrientation 3) (unlink 0).toSphere :=
  exists_basis_mk_empty _ laurentV (T 1) (isUnit_T 1)

/-- The class `Homfly.SkeinModule.mk` of the empty link is not zero in `Homfly.SkeinModule` for
the 3-sphere. -/
theorem skeinModule_mk_empty_ne_zero :
    SkeinModule.mk (Manifold.sphereOrientation 3) (unlink 0).toSphere ≠ 0 := by
  obtain ⟨b, hb⟩ := skeinModule_exists_basis
  rw [← hb]
  exact b.ne_zero 0

/-- In `Homfly.SkeinModule` for the 3-sphere the class of the trivial knot is `(v⁻¹ - v) z⁻¹`
times the class of the empty link. -/
theorem skeinModule_mk_unknot :
    SkeinModule.mk (Manifold.sphereOrientation 3) unknot.toSphere =
      ((C (T (-1)) - C (T 1)) * T (-1) : LaurentPolynomial (LaurentPolynomial ℤ)) •
        SkeinModule.mk (Manifold.sphereOrientation 3) (unlink 0).toSphere := by
  have hz : (T (-1) : LaurentPolynomial (LaurentPolynomial ℤ)) * T 1 = 1 := by
    rw [← T_add, neg_add_cancel, T_zero]
  have h := congrArg (fun t => (T (-1) : LaurentPolynomial (LaurentPolynomial ℤ)) • t)
    skeinModule_mk_empty
  simp only [smul_smul, hz, one_smul] at h
  rw [← h, ← sub_smul, smul_smul, mul_comm]

/-- In `Homfly.SkeinModule` for the 3-sphere the class of every oriented link `K` with at least
one component is `P(K)` times the class of the trivial knot, for every function `P` with
`Homfly.IsHomflyPolynomial` for the relation `v⁻¹ P(L₊) - v P(L₋) = z P(L₀)` over
`ℤ[v, v⁻¹, z, z⁻¹]`; and such a function exists. -/
theorem skeinModule_mk_eq_smul_mk_unknot :
    (∃ P, IsHomflyPolynomial (Units.mkOfMulEqOne (C (T (-1))) (C (T 1))
      (by rw [← map_mul, ← T_add, neg_add_cancel, T_zero, map_one]) :
        (LaurentPolynomial (LaurentPolynomial ℤ))ˣ) (T 1) P) ∧
    ∀ P, IsHomflyPolynomial (Units.mkOfMulEqOne (C (T (-1))) (C (T 1))
      (by rw [← map_mul, ← T_add, neg_add_cancel, T_zero, map_one]) :
        (LaurentPolynomial (LaurentPolynomial ℤ))ˣ) (T 1) P → ∀ (n : ℕ)
      (K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) (n + 1)),
      SkeinModule.mk (Manifold.sphereOrientation 3) K =
        P n K • SkeinModule.mk (Manifold.sphereOrientation 3) unknot.toSphere := by
  have hu : (Units.mkOfMulEqOne (C (T (-1))) (C (T 1))
      (by rw [← map_mul, ← T_add, neg_add_cancel, T_zero, map_one]) :
        (LaurentPolynomial (LaurentPolynomial ℤ))ˣ) = laurentV⁻¹ := Units.ext rfl
  rw [hu]
  have hz : (T 1 : LaurentPolynomial (LaurentPolynomial ℤ)) * T (-1) = 1 := by
    rw [← T_add, add_neg_cancel, T_zero]
  refine ⟨InvariantSanity.exists_isHomflyPolynomial (z := T 1)
    (δ := T (-1) * (((laurentV⁻¹ : (LaurentPolynomial (LaurentPolynomial ℤ))ˣ) :
      LaurentPolynomial (LaurentPolynomial ℤ)) -
      (((laurentV⁻¹)⁻¹ : (LaurentPolynomial (LaurentPolynomial ℤ))ˣ) :
        LaurentPolynomial (LaurentPolynomial ℤ)))) (isUnit_T 1).isRegular.left (by
      linear_combination (((laurentV⁻¹ : (LaurentPolynomial (LaurentPolynomial ℤ))ˣ) :
        LaurentPolynomial (LaurentPolynomial ℤ)) -
        (((laurentV⁻¹)⁻¹ : (LaurentPolynomial (LaurentPolynomial ℤ))ˣ) :
          LaurentPolynomial (LaurentPolynomial ℤ))) * hz), fun P hP n K => ?_⟩
  exact mk_eq_smul_mk_unknot _ laurentV (T 1) (isUnit_T 1) hP n K

/-- The skein relation `v⁻¹ L₊ - v L₋ = z L₀` holds in `Homfly.SkeinModule` for the 3-sphere
between the classes of three links which form a skein triple of diagrams: the relations of the
module, which are read in coordinate balls, give the relations read on diagrams. -/
theorem skeinModule_mk_skein_of_isLinkSkeinTriple {n m : ℕ}
    {Kp Km : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n}
    {K0 : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m}
    (h : Diagram.IsLinkSkeinTriple Kp Km K0) :
    (C (T (-1)) : LaurentPolynomial (LaurentPolynomial ℤ)) •
          SkeinModule.mk (Manifold.sphereOrientation 3) Kp -
        (C (T 1) : LaurentPolynomial (LaurentPolynomial ℤ)) •
          SkeinModule.mk (Manifold.sphereOrientation 3) Km =
      (T 1 : LaurentPolynomial (LaurentPolynomial ℤ)) •
        SkeinModule.mk (Manifold.sphereOrientation 3) K0 :=
  mk_skein_of_isLinkSkeinTriple _ laurentV (T 1) (isUnit_T 1) h

/-- The ring homomorphism from `ℤ[v, v⁻¹, z, z⁻¹]` to the rational numbers with `v ↦ 2` and
`z ↦ 1`. -/
noncomputable def evalRat : LaurentPolynomial (LaurentPolynomial ℤ) →+* ℚ :=
  eval₂ (eval₂ (Int.castRingHom ℚ) (Units.mk0 2 two_ne_zero)) 1

/-- Multiples of the class of the trivial knot in `Homfly.SkeinModule` for the 3-sphere are equal
only for equal coefficients: the module has no torsion. -/
theorem skeinModule_smul_mk_unknot_injective {x y : LaurentPolynomial (LaurentPolynomial ℤ)}
    (h : x • SkeinModule.mk (Manifold.sphereOrientation 3) unknot.toSphere =
      y • SkeinModule.mk (Manifold.sphereOrientation 3) unknot.toSphere) : x = y := by
  obtain ⟨b, hb⟩ := skeinModule_exists_basis
  rw [skeinModule_mk_unknot, ← hb, smul_smul, smul_smul] at h
  have h' := congrArg (fun t => b.repr t 0) h
  simp only [map_smul, Module.Basis.repr_self, Finsupp.smul_apply, Finsupp.single_eq_same,
    smul_eq_mul, mul_one] at h'
  refine mul_right_cancel₀ (fun hc => ?_) h'
  have := congrArg evalRat hc
  simp only [evalRat, map_sub, map_mul, map_zero, eval₂_C, eval₂_T] at this
  norm_num at this

/-- The class `Homfly.SkeinModule.mk` of the trivial knot is not zero in `Homfly.SkeinModule` for
the 3-sphere. -/
theorem skeinModule_mk_unknot_ne_zero :
    SkeinModule.mk (Manifold.sphereOrientation 3) unknot.toSphere ≠ 0 := by
  intro h
  have h1 : (1 : LaurentPolynomial (LaurentPolynomial ℤ)) •
        SkeinModule.mk (Manifold.sphereOrientation 3) unknot.toSphere =
      (0 : LaurentPolynomial (LaurentPolynomial ℤ)) •
        SkeinModule.mk (Manifold.sphereOrientation 3) unknot.toSphere := by
    rw [one_smul, zero_smul, h]
  exact one_ne_zero (skeinModule_smul_mk_unknot_injective h1)

/- That the classes of the left-handed
trefoil and of the trivial knot are different is not proved here, nor shown to be false. -/

/-- Three knots isotopic to the trivial knot do not form a skein triple in a coordinate ball of
the 3-sphere: the relation `v⁻¹ T₁ - v T₁ = z T₁` fails in `Homfly.SkeinModule`. -/
theorem not_isSkeinTriple_unknot
    {Kp Km K0 : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}
    (hp : Kp.IsotopicB unknot.toSphere) (hm : Km.IsotopicB unknot.toSphere)
    (h0 : K0.IsotopicB unknot.toSphere) :
    ¬ Knot.IsSkeinTriple (Manifold.sphereOrientation 3) Kp Km K0 := by
  intro h
  have e := skeinModule_mk_skein _ h
  rw [skeinModule_mk_eq_of_equivalent _ hp.equivalent,
    skeinModule_mk_eq_of_equivalent _ hm.equivalent,
    skeinModule_mk_eq_of_equivalent _ h0.equivalent, ← sub_smul] at e
  have := congrArg evalRat (skeinModule_smul_mk_unknot_injective e)
  simp only [evalRat, map_sub, eval₂_C, eval₂_T] at this
  norm_num at this

/-- In `Homfly.SkeinModule` for the 3-sphere the class of the standard Hopf link, whose linking
number is `-1`, is `v⁻² (v⁻¹ - v) z⁻¹ - v⁻¹ z` times the class of the trivial knot. -/
theorem skeinModule_mk_hopfLink :
    SkeinModule.mk (Manifold.sphereOrientation 3) hopfLink.toSphere =
      (C (T (-2)) * ((C (T (-1)) - C (T 1)) * T (-1)) - C (T (-1)) * T 1 :
        LaurentPolynomial (LaurentPolynomial ℤ)) •
          SkeinModule.mk (Manifold.sphereOrientation 3) unknot.toSphere := by
  obtain ⟨⟨P, hP⟩, hK⟩ := skeinModule_mk_eq_smul_mk_unknot
  have hz : (T 1 : LaurentPolynomial (LaurentPolynomial ℤ)) * T (-1) = 1 := by
    rw [← T_add, add_neg_cancel, T_zero]
  have hv : (C (T (-1)) : LaurentPolynomial (LaurentPolynomial ℤ)) ^ 2 = C (T (-2)) := by
    rw [← map_pow, T_pow]
    rfl
  rw [hK P hP 1, hopfLink_value (δ := (C (T (-1)) - C (T 1)) * T (-1))
    (by
      show T 1 * ((C (T (-1)) - C (T 1)) * T (-1)) =
        (C (T (-1)) : LaurentPolynomial (LaurentPolynomial ℤ)) - C (T 1)
      linear_combination ((C (T (-1)) : LaurentPolynomial (LaurentPolynomial ℤ)) - C (T 1)) * hz)
    hP]
  show (((C (T (-1)) : LaurentPolynomial (LaurentPolynomial ℤ)) ^ 2 *
    ((C (T (-1)) - C (T 1)) * T (-1)) - C (T (-1)) * T 1) • _) = _
  rw [hv]

/-- In `Homfly.SkeinModule` for the 3-sphere the class of the mirror image of the standard Hopf
link, whose linking number is `1`, is `v z + v² (v⁻¹ - v) z⁻¹` times the class of the trivial
knot. -/
theorem skeinModule_mk_hopfLink_mirror :
    SkeinModule.mk (Manifold.sphereOrientation 3) hopfLink.mirror.toSphere =
      (C (T 1) * T 1 + C (T 2) * ((C (T (-1)) - C (T 1)) * T (-1)) :
        LaurentPolynomial (LaurentPolynomial ℤ)) •
          SkeinModule.mk (Manifold.sphereOrientation 3) unknot.toSphere := by
  obtain ⟨⟨P, hP⟩, hK⟩ := skeinModule_mk_eq_smul_mk_unknot
  have hz : (T 1 : LaurentPolynomial (LaurentPolynomial ℤ)) * T (-1) = 1 := by
    rw [← T_add, add_neg_cancel, T_zero]
  have hv : (C (T 1) : LaurentPolynomial (LaurentPolynomial ℤ)) ^ 2 = C (T 2) := by
    rw [← map_pow, T_pow]
    rfl
  rw [hK P hP 1, hopfLink_mirror_value (δ := (C (T (-1)) - C (T 1)) * T (-1))
    (by
      show T 1 * ((C (T (-1)) - C (T 1)) * T (-1)) =
        (C (T (-1)) : LaurentPolynomial (LaurentPolynomial ℤ)) - C (T 1)
      linear_combination ((C (T (-1)) : LaurentPolynomial (LaurentPolynomial ℤ)) - C (T 1)) * hz)
    hP]
  show ((C (T 1) * T 1 + (C (T 1) : LaurentPolynomial (LaurentPolynomial ℤ)) ^ 2 *
    ((C (T (-1)) - C (T 1)) * T (-1))) • _) = _
  rw [hv]

/-- `Homfly.SkeinModule` for the 3-sphere tells the Hopf link from its mirror image, which is the
Hopf link with one component reversed: the module is a module of oriented links. -/
theorem skeinModule_mk_hopfLink_ne_mk_mirror :
    SkeinModule.mk (Manifold.sphereOrientation 3) hopfLink.toSphere ≠
      SkeinModule.mk (Manifold.sphereOrientation 3) hopfLink.mirror.toSphere := by
  intro h
  rw [skeinModule_mk_hopfLink, skeinModule_mk_hopfLink_mirror] at h
  have := congrArg evalRat (skeinModule_smul_mk_unknot_injective h)
  simp only [evalRat, map_add, map_sub, map_mul, eval₂_C, eval₂_T] at this
  norm_num at this

/-- `Homfly.SkeinModule` for `ℝ³` is free of rank one: it has a basis whose only element is the
class `Homfly.SkeinModule.mk` of the empty link. -/
theorem skeinModule_exists_basis_euclidean :
    ∃ b : Module.Basis (Fin 1) (LaurentPolynomial (LaurentPolynomial ℤ))
        (SkeinModule (Manifold.Orientation.euclidean 3)),
      b 0 = SkeinModule.mk (Manifold.Orientation.euclidean 3) (unlink 0) := by
  obtain ⟨⟨P, hP⟩, -⟩ := skeinModule_mk_eq_smul_mk_unknot
  exact SkeinModule.exists_basis_euclidean hP

/-- The inclusion of `ℝ³` in the 3-sphere induces a linear isomorphism from `Homfly.SkeinModule`
for `ℝ³` to `Homfly.SkeinModule` for the 3-sphere, which sends the class of every link `K` of `ℝ³`
to the class of `K` seen in the 3-sphere. -/
theorem skeinModule_exists_linearEquiv_toSphere :
    ∃ e : SkeinModule (Manifold.Orientation.euclidean 3)
        ≃ₗ[LaurentPolynomial (LaurentPolynomial ℤ)] SkeinModule (Manifold.sphereOrientation 3),
      ∀ (n : ℕ) (K : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n),
        e (SkeinModule.mk (Manifold.Orientation.euclidean 3) K) =
          SkeinModule.mk (Manifold.sphereOrientation 3) K.toSphere :=
  SkeinModule.exists_linearEquiv_toSphere

end Laurent

end SkeinModuleSanity

end Homfly
