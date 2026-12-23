/-
Tests for the cup product pairing of a closed oriented manifold and for its intersection form.
-/
import Canon.Bordism.Lagrangian
import Canon.AlgebraicTopology.CupProduct
import Canon.Bordism.IntersectionFormModTorsion
import Canon.Bordism.Reverse
import Canon.Bordism.Witnesses.Interval
import Canon.Lemmas.Bordism.Lagrangian
import Canon.Lemmas.AlgebraicTopology.CochainCup
import Canon.Lemmas.AlgebraicTopology.CochainCupComm
import Canon.Lemmas.Bordism.TorusIntersectionForm
import Canon.Lemmas.Manifold.FundamentalCycleClosed
import Canon.Lemmas.SingularCohomology.One
import Canon.Manifold.FundamentalCycle.Sanity
import Mathlib.Algebra.Module.Torsion.Basic
import Mathlib.LinearAlgebra.Quotient.Bilinear

/-!
# Tests for the cup product pairing and the intersection form

Tests for `BordismB.ClosedOrientedManifold.IsCupPairing`, the pairing `(a, b) ↦ ⟨a ∪ b, [M]⟩` of
the cohomology of degree `p` with the cohomology of degree `q` of a closed oriented manifold of
dimension `p + q`.

## The pairing in all degrees

* The pairing is well defined and exists as soon as a fundamental cycle does, for every ring of
  coefficients (`exists_bilinMap_of_boundary_eq_zero`, `exists_isCupPairing_iff`); it depends
  only on the class of the fundamental cycle (`IsCupPairing.eq_of_homologous`).  A closed
  oriented manifold has a fundamental cycle, unique up to boundaries, so it has exactly one cup
  product pairing in each pair of degrees (`existsUnique_isCupPairing`).
* It is the cup product of cohomology classes evaluated on a fundamental cycle
  (`IsCupPairing.exists_eq_of_mk_eq_cupProduct`); pairing with the unit class is the evaluation
  on a fundamental cycle (`IsCupPairing.exists_apply_mk_one`), and the pairing in the degrees
  `p` and `q` is the cup product followed by the pairing with the unit class
  (`IsCupPairing.apply_cupProduct_mk_one`).
* The source's Exercise 47, `a · b = (-1) ^ (p q) b · a`
  (`IsCupPairing.exists_apply_eq_neg_one_pow_mul`), with both pairings named on 3-manifolds in
  the degrees `1` and `2` and on surfaces in the degrees `2` and `0`
  (`IsCupPairing.apply_comm_of_three`, `IsCupPairing.apply_comm_of_two_zero`).
* The first half of the source's Exercise 48, for every commutative ring: the pairing passes to
  the cohomology modulo torsion (`IsCupPairing.exists_torsion_quotient`).
* Reversing the orientation changes its sign (`isCupPairing_reverse_iff`).
* A ring homomorphism of coefficients carries one pairing to another, with the same values on
  the images of the cocycles (`IsCupPairing.exists_map`).
* The empty manifold has the zero pairing (`isCupPairing_empty`).
* Dimension zero: the positive point has exactly one pairing, the multiplication of
  `R = H⁰(point; R)` (`isCupPairing_point_iff`, `isCupPairing_point_iff_mul`,
  `existsUnique_isCupPairing_point`); the negative point has minus it
  (`isCupPairing_negPoint_iff`); the zero form is not the pairing of the point, and the pairings
  of the two points differ when `2 ≠ 0` (`not_isCupPairing_point_zero`,
  `not_isCupPairing_negPoint_of_point`).
* The torus `ℝ² / ℤ²` with its standard orientation: in the degrees `1` and `1` a bilinear map
  is the pairing exactly when it is `φ(a) ψ(b) - φ(b) ψ(a)` on cocycles, where `a` and `b` are
  the lower and the left side of the unit square (`isCupPairing_flatTorus_iff`); the zero map
  and, when `2 ≠ 0`, the negative of the pairing are not the pairing
  (`not_isCupPairing_flatTorus_zero_and_neg`); in the degrees `2` and `0` the product of the
  two winding classes pairs to `1` with the unit class
  (`IsCupPairing.flatTorus_apply_cupProduct`).
* The spheres: for `q ≥ 1` the first cohomology of the sphere of dimension `1 + q` vanishes, so
  its pairing in the degrees `1` and `q` is the zero map (`isCupPairing_sphere_iff`).

## The middle degree

* The symmetry of the source, in every dimension `2k` and for every ring of coefficients: the
  pairing in the degrees `k` and `k` satisfies `β(a, b) = (-1) ^ k β(b, a)`
  (`IsCupPairing.apply_eq_neg_one_pow_mul_apply`), so it is symmetric for `k` even and
  skew-symmetric for `k` odd (`IsCupPairing.apply_comm_of_even`,
  `IsCupPairing.apply_eq_neg_of_odd`).
* Surfaces: the pairing in the degrees `1` and `1` vanishes on the diagonal for integral or real
  coefficients, so a form that does not is not the pairing
  (`IsCupPairing.apply_self_of_surface`, `not_isCupPairing_of_apply_self_ne_zero`); on a
  disjoint union it is the orthogonal sum (`IsCupPairing.exists_sum`).
* The torus `ℝ² / ℤ²` with its standard orientation: the unit square cut along its diagonal is
  a fundamental cycle, and the resulting pairing in the degrees `1` and `1` is
  `φ(a) ψ(b) - φ(b) ψ(a)` on cocycles (`exists_isCupPairing_flatTorus`); on the classes of the
  two winding cocycles it is the hyperbolic form with matrix `[[0, 1], [-1, 0]]`
  (`exists_isCupPairing_flatTorus_hyperbolic`), and with the opposite orientation it is the form
  with matrix `[[0, -1], [1, 0]]` (`exists_isCupPairing_flatTorus_reverse`).  The two winding
  classes are a symplectic basis of the first cohomology, so this form is unimodular
  (`exists_isCupPairing_flatTorus_symplecticBasis`); over a field every line is Lagrangian for
  it, and the zero subspace and the whole space are not
  (`exists_isCupPairing_flatTorus_isLagrangian`).

## The middle degree, further tests

* For every fundamental cycle `z`, the pairing in the middle degree is the form whose value on
  the classes of two cocycles `φ` and `ψ` is `⟨φ ∪ ψ, z⟩`
  (`isCupPairing_middle_iff_of_isFundamentalCycle`); for a closed oriented 4-manifold and
  integral coefficients see `isCupPairing_four_int_iff` and `IsCupPairing.apply_comm_of_four`.
* The torus `ℝ² / ℤ²`: on the two winding classes the pairing has the matrix `[[0, 1], [-1, 0]]`
  (`IsCupPairing.flatTorus_apply_windingClass`), these classes are a symplectic basis, and a
  class that pairs to zero with every class is zero (`IsCupPairing.flatTorus_eq_smul_add_smul`,
  `IsCupPairing.flatTorus_eq_zero_of_forall_apply_eq_zero`); when `2 ≠ 0` neither the opposite
  nor the transposed form is the pairing (`not_isCupPairing_flatTorus`).
-/

namespace BordismB

namespace ClosedOrientedManifold

open scoped Manifold
open AlgebraicTopology CategoryTheory Simplicial Opposite Module

section Pairing

variable {X : Type} [TopologicalSpace X] (R : Type*) [CommRing R]

/-- The value of a cochain with values in `R` on an integral chain, as a linear map of the
cochain. -/
noncomputable def chainEval {n : ℕ} (z : singularChain X n) : singularCochain X R n →ₗ[R] R where
  toFun θ := Finsupp.linearCombination ℤ θ z
  map_add' θ θ' := by
    simp only [Finsupp.linearCombination_apply, Finsupp.sum, Pi.add_apply, smul_add,
      Finset.sum_add_distrib]
  map_smul' r θ := by
    simp only [Finsupp.linearCombination_apply, Finsupp.sum, Pi.smul_apply, RingHom.id_apply,
      Finset.smul_sum]
    exact Finset.sum_congr rfl fun σ _ => smul_comm _ _ _

/-- The pairing `(φ, ψ) ↦ ⟨φ ∪ ψ, z⟩` of singular cocycles of degrees `p` and `q`. -/
noncomputable def cupPairing {p q : ℕ} (z : singularChain X (p + q)) :
    singularCocyclesB R X R p →ₗ[R] singularCocyclesB R X R q →ₗ[R] R :=
  ((cochainCup (S := TopCat.toSSet.obj (TopCat.of X)) (LinearMap.mul R R) p q).compr₂
    (chainEval R z)).domRestrict₁₂ _ _

theorem cupPairing_apply {p q : ℕ} (z : singularChain X (p + q)) (φ : singularCocyclesB R X R p)
    (ψ : singularCocyclesB R X R q) :
    cupPairing R z φ ψ =
      Finsupp.linearCombination ℤ (cochainCup (LinearMap.mul R R) p q φ.1 ψ.1) z :=
  rfl

variable {R}

/-- A coboundary vanishes on a cycle. -/
theorem linearCombination_eq_zero_of_mem_singularCoboundaries {n : ℕ}
    {θ : singularCochain X R n} (hθ : θ ∈ singularCoboundariesB R X R n) {z : singularChain X n}
    (hz : singularChainBoundary X n z = 0) : Finsupp.linearCombination ℤ θ z = 0 := by
  cases n with
  | zero =>
    rw [mem_singularCoboundaries_zero.mp hθ, Finsupp.linearCombination_zero,
      LinearMap.zero_apply]
  | succ n =>
    obtain ⟨χ, rfl⟩ := mem_singularCoboundaries_succ.mp hθ
    rw [linearCombination_singularCoboundary_eq, hz, map_zero]

/-- A cocycle vanishes on a boundary. -/
theorem linearCombination_singularChainBoundary_eq_zero {n : ℕ}
    {θ : singularCochain X R n} (hθ : θ ∈ singularCocyclesB R X R n)
    (w : singularChain X (n + 1)) :
    Finsupp.linearCombination ℤ θ (singularChainBoundary X (n + 1) w) = 0 := by
  rw [← linearCombination_singularCoboundary_eq (R := R), mem_singularCocycles.1 hθ,
    Finsupp.linearCombination_zero, LinearMap.zero_apply]

/-- **The cup product pairing is well defined**: for a cycle `z` of dimension `p + q`, the
values `⟨φ ∪ ψ, z⟩` on cocycles of degrees `p` and `q` depend only on the classes of `φ` and
`ψ`, and are the values of a bilinear map on the cohomology of degrees `p` and `q`. -/
theorem exists_bilinMap_of_boundary_eq_zero {p q : ℕ} {z : singularChain X (p + q)}
    (hz : singularChainBoundary X (p + q) z = 0) :
    ∃ β : singularCohomologyB R X R p →ₗ[R] singularCohomologyB R X R q →ₗ[R] R,
      ∀ (φ : singularCocyclesB R X R p) (ψ : singularCocyclesB R X R q),
        β (Submodule.Quotient.mk φ) (Submodule.Quotient.mk ψ) =
          Finsupp.linearCombination ℤ (cochainCup (LinearMap.mul R R) p q φ.1 ψ.1) z := by
  have hN : (singularCoboundariesB R X R p).submoduleOf (singularCocyclesB R X R p) ≤
      LinearMap.ker (cupPairing R z) := fun φ hφ =>
    LinearMap.mem_ker.2 (LinearMap.ext fun ψ =>
      linearCombination_eq_zero_of_mem_singularCoboundaries
        (cochainCup_mem_singularCoboundaries_left (LinearMap.mul R R) hφ ψ.2) hz)
  have hN' : (singularCoboundariesB R X R q).submoduleOf (singularCocyclesB R X R q) ≤
      LinearMap.ker (cupPairing R z).flip := fun φ hφ =>
    LinearMap.mem_ker.2 (LinearMap.ext fun ψ =>
      linearCombination_eq_zero_of_mem_singularCoboundaries
        (cochainCup_mem_singularCoboundaries_right (LinearMap.mul R R) ψ.2 hφ) hz)
  exact ⟨(cupPairing R z).liftQ₂ _ _ hN hN', fun φ ψ => rfl⟩

/-- The case of equal degrees: for a cycle `z` of dimension `2k`, the values `⟨φ ∪ ψ, z⟩` on
`k`-cocycles are the values of a bilinear form on the cohomology of degree `k`. -/
theorem exists_bilinForm_of_boundary_eq_zero {k : ℕ} {z : singularChain X (k + k)}
    (hz : singularChainBoundary X (k + k) z = 0) :
    ∃ β : LinearMap.BilinForm R (singularCohomologyB R X R k),
      ∀ φ ψ : singularCocyclesB R X R k,
        β (Submodule.Quotient.mk φ) (Submodule.Quotient.mk ψ) =
          Finsupp.linearCombination ℤ (cochainCup (LinearMap.mul R R) k k φ.1 ψ.1) z :=
  exists_bilinMap_of_boundary_eq_zero hz

/-- The product of two singular cocycles in the other order, on a homologous cycle: for cocycles
`φ` and `ψ` of degrees `p` and `q`, a cycle `z` of dimension `n = p + q` and a chain `z'` which
differs from `z` by a boundary, `⟨φ ⌣ ψ, z⟩ = (-1) ^ (p q) ⟨ψ ⌣ φ, z'⟩`. -/
theorem linearCombination_cochainCupAux_comm {p q n : ℕ}
    (hn : n = p + q) {z z' : singularChain X n} (hz : singularChainBoundary X n z = 0)
    (hzz' : ∃ w : singularChain X (n + 1), z' - z = singularChainBoundary X (n + 1) w)
    {φ : singularCochain X R p} {ψ : singularCochain X R q}
    (hφ : φ ∈ singularCocyclesB R X R p) (hψ : ψ ∈ singularCocyclesB R X R q) :
    Finsupp.linearCombination ℤ (cochainCupAux (LinearMap.mul R R) p q n φ ψ) z =
      (-1) ^ (p * q) *
        Finsupp.linearCombination ℤ (cochainCupAux (LinearMap.mul R R) q p n ψ φ) z' := by
  subst hn
  obtain ⟨w, hw⟩ := hzz'
  have h0 : chainEval R z (cochainCupAux (LinearMap.mul R R) p q (p + q) φ ψ -
      (-1 : ℤ) ^ (p * q) • cochainCupAux (LinearMap.mul R R).flip q p (p + q) ψ φ) = 0 :=
    linearCombination_eq_zero_of_mem_singularCoboundaries
      (cochainCupAux_sub_mem_singularCoboundaries (LinearMap.mul R R) hφ hψ) hz
  rw [LinearMap.flip_mul, map_sub, map_zsmul, sub_eq_zero, zsmul_eq_mul] at h0
  have hcocycle : ∀ (N : ℕ) (_ : N = q + p),
      cochainCupAux (LinearMap.mul R R) q p N ψ φ ∈ singularCocyclesB R X R N := by
    intro N hN
    subst hN
    exact cochainCup_mem_singularCocycles (LinearMap.mul R R) hψ hφ
  have h1 := linearCombination_singularChainBoundary_eq_zero
    (hcocycle (p + q) (Nat.add_comm p q)) w
  rw [← hw, map_sub, sub_eq_zero] at h1
  refine h0.trans ?_
  rw [h1]
  push_cast
  rfl

end Pairing

section General

variable {p q : ℕ} {M : ClosedOrientedManifold (p + q)} {R : Type*} [CommRing R]

/-- **The cup product pairing exists as soon as a fundamental cycle does**, in all degrees and
for every ring of coefficients: the value `⟨φ ∪ ψ, z⟩` depends only on the classes of the
cocycles. -/
theorem exists_isCupPairing_iff :
    (∃ β, M.IsCupPairing R β) ↔
      ∃ z : singularChain M.carrier (p + q), Manifold.IsFundamentalCycle M.orientation z := by
  constructor
  · rintro ⟨β, z, hz, -⟩
    exact ⟨z, hz⟩
  · rintro ⟨z, hz⟩
    obtain ⟨β, hβ⟩ := exists_bilinMap_of_boundary_eq_zero (R := R) hz.boundary_eq_zero
    exact ⟨β, z, hz, hβ⟩

/-- The cup product pairing depends only on the class of the fundamental cycle: if any two
fundamental cycles of `M` differ by a boundary, as they do on a closed manifold, then `M` has at
most one cup product pairing in the degrees `p` and `q`. -/
theorem IsCupPairing.eq_of_homologous
    (hom : ∀ z z' : singularChain M.carrier (p + q),
      Manifold.IsFundamentalCycle M.orientation z → Manifold.IsFundamentalCycle M.orientation z' →
        ∃ w : singularChain M.carrier (p + q + 1),
          z' - z = singularChainBoundary M.carrier (p + q + 1) w)
    {β β' : singularCohomologyB R M.carrier R p →ₗ[R] singularCohomologyB R M.carrier R q →ₗ[R] R}
    (h : M.IsCupPairing R β) (h' : M.IsCupPairing R β') : β = β' := by
  obtain ⟨z, hz, hβ⟩ := h
  obtain ⟨z', hz', hβ'⟩ := h'
  obtain ⟨w, hw⟩ := hom z z' hz hz'
  refine LinearMap.ext fun a => LinearMap.ext fun b => ?_
  obtain ⟨φ, rfl⟩ := singularCohomologyB.exists_mk_eq a
  obtain ⟨ψ, rfl⟩ := singularCohomologyB.exists_mk_eq b
  have h0 := linearCombination_singularChainBoundary_eq_zero
    (cochainCup_mem_singularCocycles (LinearMap.mul R R) φ.2 ψ.2) w
  rw [← hw, map_sub, sub_eq_zero] at h0
  exact (hβ φ ψ).trans (h0.symm.trans (hβ' φ ψ).symm)

/-- **A closed oriented manifold has exactly one cup product pairing** in each pair of
complementary degrees, for every ring of coefficients: it has a fundamental cycle, and two
fundamental cycles differ by a boundary, on which the cup product of two cocycles vanishes.  So
the choice of the fundamental cycle in `IsCupPairing` does not matter. -/
theorem existsUnique_isCupPairing (M : ClosedOrientedManifold (p + q)) (R : Type*)
    [CommRing R] : ∃! β, M.IsCupPairing R β := by
  obtain ⟨z, hz⟩ := Manifold.exists_isFundamentalCycle_of_compactSpace M.orientation
    finrank_euclideanSpace_fin
  obtain ⟨β, hβ⟩ := (exists_isCupPairing_iff (R := R)).2 ⟨z, hz⟩
  refine ⟨β, hβ, fun β' hβ' => IsCupPairing.eq_of_homologous (fun z z' hz hz' => ?_)
    hβ' hβ⟩
  obtain ⟨w, hw⟩ := hz.exists_boundary_eq_sub hz'
  exact ⟨w, hw.symm⟩

/-- **The pairing modulo torsion** (the first half of the source's Exercise 48), for every
commutative ring of coefficients: the cup product pairing vanishes on the torsion classes, so it
passes to a pairing of the cohomology groups modulo their torsion submodules, whose value on the
classes of two cocycles `φ` and `ψ` is `⟨φ ∪ ψ, z⟩` for a fundamental cycle `z`. -/
theorem IsCupPairing.exists_torsion_quotient
    {β : singularCohomologyB R M.carrier R p →ₗ[R] singularCohomologyB R M.carrier R q →ₗ[R] R}
    (h : M.IsCupPairing R β) :
    ∃ (z : singularChain M.carrier (p + q))
      (β' : (singularCohomologyB R M.carrier R p ⧸
          Submodule.torsion R (singularCohomologyB R M.carrier R p)) →ₗ[R]
        (singularCohomologyB R M.carrier R q ⧸
          Submodule.torsion R (singularCohomologyB R M.carrier R q)) →ₗ[R] R),
      Manifold.IsFundamentalCycle M.orientation z ∧
      (∀ (a : singularCohomologyB R M.carrier R p) (b : singularCohomologyB R M.carrier R q),
        β' (Submodule.Quotient.mk a) (Submodule.Quotient.mk b) = β a b) ∧
      ∀ (φ : singularCocyclesB R M.carrier R p) (ψ : singularCocyclesB R M.carrier R q),
        β' (Submodule.Quotient.mk (Submodule.Quotient.mk φ))
            (Submodule.Quotient.mk (Submodule.Quotient.mk ψ)) =
          Finsupp.linearCombination ℤ (cochainCup (LinearMap.mul R R) p q φ.1 ψ.1) z := by
  obtain ⟨z, hz, hβ⟩ := h
  have h1 : Submodule.torsion R (singularCohomologyB R M.carrier R p) ≤ LinearMap.ker β := by
    intro a ha
    obtain ⟨r, hr⟩ := (Submodule.mem_torsion_iff a).1 ha
    refine LinearMap.mem_ker.2 (LinearMap.ext fun b => ?_)
    have h0 : (r : R) * β a b = 0 := by
      rw [← smul_eq_mul, ← LinearMap.smul_apply, ← map_smul]
      rw [show (r : R) • a = 0 from hr, map_zero, LinearMap.zero_apply]
    exact (mul_left_mem_nonZeroDivisors_eq_zero_iff r.2).1 h0
  have h2 : Submodule.torsion R (singularCohomologyB R M.carrier R q) ≤
      LinearMap.ker β.flip := by
    intro b hb
    obtain ⟨r, hr⟩ := (Submodule.mem_torsion_iff b).1 hb
    refine LinearMap.mem_ker.2 (LinearMap.ext fun a => ?_)
    have h0 : (r : R) * β a b = 0 := by
      rw [← smul_eq_mul, ← map_smul]
      rw [show (r : R) • b = 0 from hr, map_zero]
    exact (mul_left_mem_nonZeroDivisors_eq_zero_iff r.2).1 h0
  exact ⟨z, β.liftQ₂ _ _ h1 h2, hz, fun a b => rfl, fun φ ψ => hβ φ ψ⟩

/-- Reversing the orientation changes the sign of the cup product pairing. -/
theorem isCupPairing_reverse_iff
    (β : singularCohomologyB R M.carrier R p →ₗ[R] singularCohomologyB R M.carrier R q →ₗ[R] R) :
    M.reverse.IsCupPairing R β ↔ M.IsCupPairing R (-β) := by
  have key : ∀ (o : Manifold.Orientation (𝓡 (p + q)) M.carrier)
      (γ γ' : singularCohomologyB R M.carrier R p →ₗ[R]
        singularCohomologyB R M.carrier R q →ₗ[R] R),
      (∀ a b, γ' a b = -γ a b) →
      (∃ z : singularChain M.carrier (p + q), Manifold.IsFundamentalCycle (-o) z ∧
        ∀ (φ : singularCocyclesB R M.carrier R p) (ψ : singularCocyclesB R M.carrier R q),
          γ (Submodule.Quotient.mk φ) (Submodule.Quotient.mk ψ) =
            Finsupp.linearCombination ℤ (cochainCup (LinearMap.mul R R) p q φ.1 ψ.1) z) →
      ∃ z : singularChain M.carrier (p + q), Manifold.IsFundamentalCycle o z ∧
        ∀ (φ : singularCocyclesB R M.carrier R p) (ψ : singularCocyclesB R M.carrier R q),
          γ' (Submodule.Quotient.mk φ) (Submodule.Quotient.mk ψ) =
            Finsupp.linearCombination ℤ (cochainCup (LinearMap.mul R R) p q φ.1 ψ.1) z := by
    rintro o γ γ' hγγ' ⟨z, hz, hγ⟩
    refine ⟨-z, Manifold.isFundamentalCycle_neg_iff.1 hz, fun φ ψ => ?_⟩
    refine (hγγ' _ _).trans ?_
    rw [hγ, map_neg]
  constructor
  · exact key M.orientation β (-β) fun a b => rfl
  · intro h
    refine key (-M.orientation) (-β) β (fun a b => (neg_neg (β a b)).symm) ?_
    rwa [Manifold.Orientation.neg_neg]

/-- **Change of coefficients**: along a ring homomorphism `f : R → R'`, a cup product pairing
with coefficients in `R` goes to one with coefficients in `R'`: every `R`-valued cocycle `φ`
gives the `R'`-valued cocycle `f ∘ φ`, and the value of the second pairing on the classes of
`f ∘ φ` and `f ∘ ψ` is the image under `f` of the value of the first on the classes of `φ` and
`ψ`.  For the integers inside the real numbers: on integral classes the real pairing takes the
integer values of the integral one. -/
theorem IsCupPairing.exists_map {R' : Type*} [CommRing R'] (f : R →+* R')
    {β : singularCohomologyB R M.carrier R p →ₗ[R] singularCohomologyB R M.carrier R q →ₗ[R] R}
    (h : M.IsCupPairing R β) :
    ∃ β' : singularCohomologyB R' M.carrier R' p →ₗ[R']
        singularCohomologyB R' M.carrier R' q →ₗ[R'] R',
      M.IsCupPairing R' β' ∧
        ∀ (φ : singularCocyclesB R M.carrier R p) (ψ : singularCocyclesB R M.carrier R q),
          ∃ (φ' : singularCocyclesB R' M.carrier R' p) (ψ' : singularCocyclesB R' M.carrier R' q),
            (∀ σ, φ'.1 σ = f (φ.1 σ)) ∧ (∀ σ, ψ'.1 σ = f (ψ.1 σ)) ∧
              β' (Submodule.Quotient.mk φ') (Submodule.Quotient.mk ψ') =
                f (β (Submodule.Quotient.mk φ) (Submodule.Quotient.mk ψ)) := by
  obtain ⟨z, hz, hβ⟩ := h
  obtain ⟨β', hβ'⟩ := exists_bilinMap_of_boundary_eq_zero (R := R') hz.boundary_eq_zero
  have hcocycle : ∀ {n : ℕ} (φ : singularCocyclesB R M.carrier R n),
      (fun σ => f (φ.1 σ)) ∈ singularCocyclesB R' M.carrier R' n := by
    intro n φ
    rw [mem_singularCocycles_iff]
    funext σ
    have h0 := congrFun (mem_singularCocycles_iff.1 φ.2) σ
    rw [singularCoboundary_apply_eq_sum] at h0 ⊢
    simp only [Pi.zero_apply] at h0 ⊢
    rw [← map_zero f, ← h0, map_sum]
    exact Finset.sum_congr rfl fun i _ => (map_zsmul f _ _).symm
  refine ⟨β', ⟨z, hz, hβ'⟩, fun φ ψ => ⟨⟨_, hcocycle φ⟩, ⟨_, hcocycle ψ⟩, fun σ => rfl,
    fun σ => rfl, ?_⟩⟩
  rw [hβ', hβ, Finsupp.linearCombination_apply, Finsupp.linearCombination_apply, Finsupp.sum,
    Finsupp.sum, map_sum]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [map_zsmul, cochainCup_apply, cochainCup_apply, LinearMap.mul_apply', LinearMap.mul_apply',
    map_mul]

/-- The empty manifold of dimension `p + q`: its cohomology is zero, and the zero map, the only
bilinear map there is, is its cup product pairing. -/
theorem isCupPairing_empty (p q : ℕ)
    (β : singularCohomologyB R (empty (p + q)).carrier R p →ₗ[R]
      singularCohomologyB R (empty (p + q)).carrier R q →ₗ[R] R) :
    (empty (p + q)).IsCupPairing R β ∧ β = 0 := by
  have hempty : IsEmpty ((TopCat.toSSet.obj (TopCat.of (empty (p + q)).carrier)) _⦋p⦌) :=
    isEmpty_singularSimplex p
  have hsub : Subsingleton (singularCohomologyB R (empty (p + q)).carrier R p) := by
    unfold singularCohomologyB
    infer_instance
  have hβ : β = 0 := LinearMap.ext fun a => by
    rw [Subsingleton.elim a 0, map_zero]
    rfl
  refine ⟨⟨0, ⟨?_, ?_, fun x => isEmptyElim x⟩, fun φ ψ => ?_⟩, hβ⟩
  · exact finrank_euclideanSpace_fin
  · rw [map_zero]
    exact Submodule.zero_mem _
  · rw [hβ, map_zero]
    rfl

/-- **The pairing is the cup product evaluated on the fundamental class**, `a · b = ⟨a ∪ b, [M]⟩`
with the cup product `AlgebraicTopology.cupProductB` of cohomology classes: there is a fundamental
cycle `z` of `M` such that `β(a, b)` is the value on `z` of every cocycle whose class is the cup
product of `a` and `b`. -/
theorem IsCupPairing.exists_eq_of_mk_eq_cupProduct
    {β : singularCohomologyB R M.carrier R p →ₗ[R] singularCohomologyB R M.carrier R q →ₗ[R] R}
    (h : M.IsCupPairing R β) :
    ∃ z : singularChain M.carrier (p + q), Manifold.IsFundamentalCycle M.orientation z ∧
      ∀ (a : singularCohomologyB R M.carrier R p) (b : singularCohomologyB R M.carrier R q)
        (θ : singularCocyclesB R M.carrier R (p + q)),
        Submodule.Quotient.mk θ = cupProductB (LinearMap.mul R R) a b →
          β a b = Finsupp.linearCombination ℤ θ.1 z := by
  obtain ⟨z, hz, hβ⟩ := h
  refine ⟨z, hz, fun a b θ hθ => ?_⟩
  obtain ⟨φ, rfl⟩ := singularCohomologyB.exists_mk_eq a
  obtain ⟨ψ, rfl⟩ := singularCohomologyB.exists_mk_eq b
  rw [hβ]
  have h1 : cupProductB (LinearMap.mul R R)
      (Submodule.Quotient.mk φ : singularCohomologyB R M.carrier R p)
      (Submodule.Quotient.mk ψ : singularCohomologyB R M.carrier R q) =
      Submodule.Quotient.mk ⟨cochainCup (LinearMap.mul R R) p q φ.1 ψ.1,
        cochainCup_mem_singularCocycles _ φ.2 ψ.2⟩ := rfl
  rw [h1] at hθ
  have h2 := (Submodule.Quotient.eq _).1 hθ
  have h3 : chainEval R z (θ.1 - cochainCup (LinearMap.mul R R) p q φ.1 ψ.1) = 0 :=
    linearCombination_eq_zero_of_mem_singularCoboundaries h2 hz.boundary_eq_zero
  rw [map_sub, sub_eq_zero] at h3
  exact h3.symm

/-- **Pairing with the unit class is evaluation on the fundamental class**: in the degrees `n`
and `0`, the value of the cup product pairing on the class of an `n`-cocycle `φ` and the class
of the constant `0`-cocycle `1` is the value `⟨φ, z⟩` of `φ` on a fundamental cycle. -/
theorem IsCupPairing.exists_apply_mk_one {n : ℕ} {N : ClosedOrientedManifold (n + 0)}
    {β : singularCohomologyB R N.carrier R n →ₗ[R] singularCohomologyB R N.carrier R 0 →ₗ[R] R}
    (h : N.IsCupPairing (p := n) (q := 0) R β) :
    ∃ z : singularChain N.carrier n, Manifold.IsFundamentalCycle N.orientation z ∧
      ∀ (φ : singularCocyclesB R N.carrier R n) (u : singularCocyclesB R N.carrier R 0),
        (∀ x, u.1 x = 1) →
          β (Submodule.Quotient.mk φ) (Submodule.Quotient.mk u) =
            Finsupp.linearCombination ℤ φ.1 z := by
  obtain ⟨z, hz, hβ⟩ := h
  refine ⟨z, hz, fun φ u hu => ?_⟩
  have hfront : frontFace n (n + 0) = 𝟙 _ := simplexHom_ext_val _ _ fun i => by
    rw [frontFace_val]
    have : i.val < n + 1 := i.isLt
    show min i.val (n + 0) = i.val
    omega
  have key : cochainCup (LinearMap.mul R R) n 0 φ.1 u.1 = φ.1 := by
    funext σ
    rw [cochainCup_apply, hfront, hu]
    simp
  rw [hβ, key]

/-- **The pairing is the cup product followed by the evaluation on the fundamental class**,
`a · b = ⟨a ∪ b, [M]⟩`: the cup product pairing of `M` in the degrees `p` and `q` is the cup
product `AlgebraicTopology.cupProductB` of cohomology classes followed by the pairing, in the
degrees `p + q` and `0`, with the class of the constant `0`-cocycle `1`. -/
theorem IsCupPairing.apply_cupProduct_mk_one
    {β : singularCohomologyB R M.carrier R p →ₗ[R] singularCohomologyB R M.carrier R q →ₗ[R] R}
    {β' : singularCohomologyB R M.carrier R (p + q) →ₗ[R]
      singularCohomologyB R M.carrier R 0 →ₗ[R] R}
    (h : M.IsCupPairing R β) (h' : M.IsCupPairing (p := p + q) (q := 0) R β')
    (a : singularCohomologyB R M.carrier R p) (b : singularCohomologyB R M.carrier R q)
    (u : singularCocyclesB R M.carrier R 0) (hu : ∀ x, u.1 x = 1) :
    β' (cupProductB (LinearMap.mul R R) a b) (Submodule.Quotient.mk u) = β a b := by
  obtain ⟨z, hz, hβ⟩ := h.exists_eq_of_mk_eq_cupProduct
  obtain ⟨z', hz', hβ'⟩ := h'.exists_apply_mk_one
  obtain ⟨θ, hθ⟩ := singularCohomologyB.exists_mk_eq (cupProductB (LinearMap.mul R R) a b)
  obtain ⟨w, hw⟩ := hz.exists_boundary_eq_sub hz'
  have h0 := linearCombination_singularChainBoundary_eq_zero θ.2 w
  rw [hw, map_sub, sub_eq_zero] at h0
  rw [← hθ, hβ' θ u hu, hβ a b θ hθ]
  exact h0

/-- **Graded symmetry of the cup product pairing** (the source's Exercise 47,
`a · b = (-1) ^ (p q) b · a`), in all degrees and for every ring of coefficients: there is a
fundamental cycle `z` of `M` such that the value of the pairing on the classes of a `p`-cocycle
`φ` and a `q`-cocycle `ψ` is `(-1) ^ (p q)` times the value on `z` of the product of `ψ` and `φ`
in this order, the cochain of degree `p + q` with value `ψ(front q-face) φ(back p-face)` on a
singular simplex. -/
theorem IsCupPairing.exists_apply_eq_neg_one_pow_mul
    {β : singularCohomologyB R M.carrier R p →ₗ[R] singularCohomologyB R M.carrier R q →ₗ[R] R}
    (h : M.IsCupPairing R β) :
    ∃ z : singularChain M.carrier (p + q), Manifold.IsFundamentalCycle M.orientation z ∧
      ∀ (φ : singularCocyclesB R M.carrier R p) (ψ : singularCocyclesB R M.carrier R q),
        β (Submodule.Quotient.mk φ) (Submodule.Quotient.mk ψ) =
          (-1) ^ (p * q) * Finsupp.linearCombination ℤ
            (fun s : (TopCat.toSSet.obj (TopCat.of M.carrier)) _⦋p + q⦌ =>
              ψ.1 ((TopCat.toSSet.obj (TopCat.of M.carrier)).map (frontFace q (p + q)).op s) *
                φ.1 ((TopCat.toSSet.obj (TopCat.of M.carrier)).map (backFace p (p + q)).op s))
            z := by
  obtain ⟨z, hz, hβ⟩ := h
  refine ⟨z, hz, fun φ ψ => ?_⟩
  have h0 : chainEval R z (cochainCupAux (LinearMap.mul R R) p q (p + q) φ.1 ψ.1 -
      (-1 : ℤ) ^ (p * q) • cochainCupAux (LinearMap.mul R R).flip q p (p + q) ψ.1 φ.1) = 0 :=
    linearCombination_eq_zero_of_mem_singularCoboundaries
      (cochainCupAux_sub_mem_singularCoboundaries (LinearMap.mul R R) φ.2 ψ.2) hz.boundary_eq_zero
  rw [LinearMap.flip_mul, map_sub, map_zsmul, sub_eq_zero, zsmul_eq_mul] at h0
  rw [hβ φ ψ]
  refine h0.trans ?_
  push_cast
  rfl

/-- **Graded symmetry on a closed oriented 3-manifold** (the source's Exercise 47 for `n = 3`):
the pairing of `H¹` with `H²` and the pairing of `H²` with `H¹` have the same values,
`a · b = (-1) ^ (1 · 2) b · a = b · a`. -/
theorem IsCupPairing.apply_comm_of_three {N : ClosedOrientedManifold 3}
    {β : singularCohomologyB R N.carrier R 1 →ₗ[R] singularCohomologyB R N.carrier R 2 →ₗ[R] R}
    {β' : singularCohomologyB R N.carrier R 2 →ₗ[R] singularCohomologyB R N.carrier R 1 →ₗ[R] R}
    (h : N.IsCupPairing (p := 1) (q := 2) R β) (h' : N.IsCupPairing (p := 2) (q := 1) R β')
    (a : singularCohomologyB R N.carrier R 1) (b : singularCohomologyB R N.carrier R 2) :
    β a b = β' b a := by
  obtain ⟨z, hz, hβ⟩ := h
  obtain ⟨z', hz', hβ'⟩ := h'
  obtain ⟨φ, rfl⟩ := singularCohomologyB.exists_mk_eq a
  obtain ⟨ψ, rfl⟩ := singularCohomologyB.exists_mk_eq b
  obtain ⟨w, hw⟩ := hz.exists_boundary_eq_sub hz'
  rw [hβ, hβ', cochainCup_eq_cochainCupAux, cochainCup_eq_cochainCupAux]
  have key := linearCombination_cochainCupAux_comm (R := R) (p := 1) (q := 2) (n := 3) rfl
    hz.boundary_eq_zero ⟨w, hw.symm⟩ φ.2 ψ.2
  rw [show ((-1 : R) ^ (1 * 2)) = 1 by norm_num, one_mul] at key
  exact key

/-- **Graded symmetry on a closed oriented surface in the degrees `2` and `0`**: the pairing of
`H²` with `H⁰` and the pairing of `H⁰` with `H²` have the same values. -/
theorem IsCupPairing.apply_comm_of_two_zero {S : ClosedOrientedManifold 2}
    {β : singularCohomologyB R S.carrier R 2 →ₗ[R] singularCohomologyB R S.carrier R 0 →ₗ[R] R}
    {β' : singularCohomologyB R S.carrier R 0 →ₗ[R] singularCohomologyB R S.carrier R 2 →ₗ[R] R}
    (h : S.IsCupPairing (p := 2) (q := 0) R β) (h' : S.IsCupPairing (p := 0) (q := 2) R β')
    (a : singularCohomologyB R S.carrier R 2) (b : singularCohomologyB R S.carrier R 0) :
    β a b = β' b a := by
  obtain ⟨z, hz, hβ⟩ := h
  obtain ⟨z', hz', hβ'⟩ := h'
  obtain ⟨φ, rfl⟩ := singularCohomologyB.exists_mk_eq a
  obtain ⟨ψ, rfl⟩ := singularCohomologyB.exists_mk_eq b
  obtain ⟨w, hw⟩ := hz.exists_boundary_eq_sub hz'
  rw [hβ, hβ', cochainCup_eq_cochainCupAux, cochainCup_eq_cochainCupAux]
  have key := linearCombination_cochainCupAux_comm (R := R) (p := 2) (q := 0) (n := 2) rfl
    hz.boundary_eq_zero ⟨w, hw.symm⟩ φ.2 ψ.2
  rw [show ((-1 : R) ^ (2 * 0)) = 1 by norm_num, one_mul] at key
  exact key

end General

section Middle

variable {k : ℕ} {M : ClosedOrientedManifold (k + k)} {R : Type*} [CommRing R]

/-- **The symmetry of the pairing in the middle degree** (the source's Exercise 47 for
`p = q = k`): for a closed oriented manifold of dimension `2k` and every ring of coefficients,
the cup product pairing `β` in the degrees `k` and `k` satisfies `β(a, b) = (-1) ^ k β(b, a)`.
The cup product of two `k`-cocycles is commutative up to the sign `(-1) ^ (k k)` and a
coboundary, and a coboundary vanishes on a fundamental cycle. -/
theorem IsCupPairing.apply_eq_neg_one_pow_mul_apply
    {β : LinearMap.BilinForm R (singularCohomologyB R M.carrier R k)}
    (h : M.IsCupPairing (p := k) (q := k) R β) (a b : singularCohomologyB R M.carrier R k) :
    β a b = (-1) ^ k * β b a := by
  obtain ⟨z, hz, hβ⟩ := h
  obtain ⟨φ, rfl⟩ := singularCohomologyB.exists_mk_eq a
  obtain ⟨ψ, rfl⟩ := singularCohomologyB.exists_mk_eq b
  have h0 : chainEval R z (cochainCup (LinearMap.mul R R) k k φ.1 ψ.1 -
      (-1 : ℤ) ^ (k * k) • cochainCup (LinearMap.mul R R).flip k k ψ.1 φ.1) = 0 :=
    linearCombination_eq_zero_of_mem_singularCoboundaries
      (cochainCup_sub_mem_singularCoboundaries (LinearMap.mul R R) φ.2 ψ.2) hz.boundary_eq_zero
  have hsign : (-1 : ℤ) ^ (k * k) = (-1) ^ k := by
    rcases Nat.even_or_odd k with hk | hk
    · rw [(hk.mul_right k).neg_one_pow, hk.neg_one_pow]
    · rw [(hk.mul hk).neg_one_pow, hk.neg_one_pow]
  rw [LinearMap.flip_mul, map_sub, map_zsmul, sub_eq_zero, hsign, zsmul_eq_mul] at h0
  rw [hβ φ ψ, hβ ψ φ]
  refine h0.trans ?_
  push_cast
  rfl

/-- For `k` even, that is in dimension `4ℓ`, the cup product pairing in the degrees `k` and `k`,
the intersection form, is symmetric (the source's Case 2). -/
theorem IsCupPairing.apply_comm_of_even (hk : Even k)
    {β : LinearMap.BilinForm R (singularCohomologyB R M.carrier R k)}
    (h : M.IsCupPairing (p := k) (q := k) R β) (a b : singularCohomologyB R M.carrier R k) :
    β a b = β b a := by
  rw [h.apply_eq_neg_one_pow_mul_apply a b, hk.neg_one_pow, one_mul]

/-- For `k` odd, that is in dimension `4ℓ + 2`, the cup product pairing in the degrees `k` and
`k`, the intersection form, is skew-symmetric (the source's Case 1). -/
theorem IsCupPairing.apply_eq_neg_of_odd (hk : Odd k)
    {β : LinearMap.BilinForm R (singularCohomologyB R M.carrier R k)}
    (h : M.IsCupPairing (p := k) (q := k) R β) (a b : singularCohomologyB R M.carrier R k) :
    β a b = -β b a := by
  rw [h.apply_eq_neg_one_pow_mul_apply a b, hk.neg_one_pow, neg_one_mul]

end Middle

section Surface

variable {S S' : ClosedOrientedManifold 2} {R : Type*} [CommRing R]

/-- With coefficients in the integers or in the real numbers, the cup product pairing of a closed
oriented surface in the degrees `1` and `1`, its intersection form, vanishes on the diagonal. -/
theorem IsCupPairing.apply_self_of_surface [NoZeroDivisors R] [CharZero R]
    {β : LinearMap.BilinForm R (singularCohomologyB R S.carrier R 1)}
    (h : S.IsCupPairing (p := 1) (q := 1) R β) (a : singularCohomologyB R S.carrier R 1) :
    β a a = 0 :=
  IsCupPairing.isAlt h a

/-- A form which does not vanish on the diagonal, for instance a positive definite one on a
non-zero cohomology, is not the cup product pairing of a surface in the degrees `1` and `1`. -/
theorem not_isCupPairing_of_apply_self_ne_zero [NoZeroDivisors R] [CharZero R]
    {β : LinearMap.BilinForm R (singularCohomologyB R S.carrier R 1)}
    {a : singularCohomologyB R S.carrier R 1} (ha : β a a ≠ 0) :
    ¬ S.IsCupPairing (p := 1) (q := 1) R β :=
  fun h => ha (h.apply_self_of_surface a)

/-- The cup product pairing in the degrees `1` and `1` of a disjoint union of two surfaces is
the orthogonal sum of their pairings, under the restrictions to the two pieces. -/
theorem IsCupPairing.exists_sum
    {β₁ : LinearMap.BilinForm R (singularCohomologyB R S.carrier R 1)}
    {β₂ : LinearMap.BilinForm R (singularCohomologyB R S'.carrier R 1)}
    (h₁ : S.IsCupPairing (p := 1) (q := 1) R β₁) (h₂ : S'.IsCupPairing (p := 1) (q := 1) R β₂) :
    ∃ β : LinearMap.BilinForm R (singularCohomologyB R (S.sum S').carrier R 1),
      (S.sum S').IsCupPairing (p := 1) (q := 1) R β ∧
        ∀ a b, β a b =
          β₁ (singularCohomologyB.map R R 1 (⟨Sum.inl, continuous_inl⟩ : C(S.carrier, _)) a)
              (singularCohomologyB.map R R 1 (⟨Sum.inl, continuous_inl⟩ : C(S.carrier, _)) b) +
            β₂ (singularCohomologyB.map R R 1 (⟨Sum.inr, continuous_inr⟩ : C(S'.carrier, _)) a)
              (singularCohomologyB.map R R 1 (⟨Sum.inr, continuous_inr⟩ : C(S'.carrier, _)) b) := by
  obtain ⟨z₁, hz₁, hβ₁⟩ := h₁
  obtain ⟨z₂, hz₂, hβ₂⟩ := h₂
  exact ⟨singularCohomologyB.sumForm β₁ β₂,
    ⟨_, hz₁.sum hz₂, singularCohomologyB.sumForm_mk_mk hβ₁ hβ₂⟩, fun a b => rfl⟩

end Surface

end ClosedOrientedManifold

section Point

open scoped Manifold
open AlgebraicTopology CategoryTheory Simplicial Opposite Module

variable {R : Type*} [CommRing R]

/-- The fundamental cycles of the point `ℝ⁰` with its standard orientation are the point with
coefficient `1`. -/
theorem isFundamentalCycle_euclidean_zero_iff
    (p : (TopCat.toSSet.obj (TopCat.of (EuclideanSpace ℝ (Fin 0)))) _⦋0⦌)
    (z : singularChain (EuclideanSpace ℝ (Fin 0)) 0) :
    Manifold.IsFundamentalCycle (Manifold.Orientation.euclidean 0) z ↔ z = Finsupp.single p 1 := by
  have ho : Manifold.Orientation.euclidean 0 = Manifold.Orientation.ofModel (𝓡 0)
      ((EuclideanSpace.basisFun (Fin 0) ℝ).toBasis.reindex
        (finCongr (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 0)).symm)).orientation :=
    congrArg (Manifold.Orientation.ofModel (𝓡 0)) (Basis.orientation_reindex _ _).symm
  rw [ho]
  exact Manifold.isFundamentalCycle_of_subsingleton_iff _ p z

/-- The value of the cup product of two `0`-cochains of the point on the point. -/
theorem cochainCup_euclidean_zero_apply (φ ψ : singularCochain (EuclideanSpace ℝ (Fin 0)) R 0)
    (p : (TopCat.toSSet.obj (TopCat.of (EuclideanSpace ℝ (Fin 0)))) _⦋0⦌) :
    Finsupp.linearCombination ℤ (cochainCup (LinearMap.mul R R) 0 0 φ ψ) (Finsupp.single p 1) =
      φ p * ψ p := by
  have hs : Subsingleton ((TopCat.toSSet.obj (TopCat.of (EuclideanSpace ℝ (Fin 0)))) _⦋0⦌) :=
    Manifold.subsingleton_singularSimplex (E := EuclideanSpace ℝ (Fin 0)) 0
  rw [Finsupp.linearCombination_single, one_smul, cochainCup_apply, LinearMap.mul_apply',
    Subsingleton.elim ((TopCat.toSSet.obj (TopCat.of (EuclideanSpace ℝ (Fin 0)))).map
      (frontFace 0 (0 + 0)).op p) p,
    Subsingleton.elim ((TopCat.toSSet.obj (TopCat.of (EuclideanSpace ℝ (Fin 0)))).map
      (backFace 0 (0 + 0)).op p) p]

/-- The positive and the negative point of the library are the one-point manifold `ℝ⁰` with its
standard orientation and with the opposite one, the manifolds of the tests that follow. -/
theorem point_eq_and_negPoint_eq :
    point = ⟨EuclideanSpace ℝ (Fin 0), Manifold.Orientation.euclidean 0⟩ ∧
      negPoint = ⟨EuclideanSpace ℝ (Fin 0), -Manifold.Orientation.euclidean 0⟩ :=
  ⟨rfl, rfl⟩

/-- **The positive point**, the manifold `ℝ⁰` of dimension `0 = 0 + 0` with its standard
orientation.  The cocycles of degree `0` of the point are the functions on its only singular
`0`-simplex `p`, and a form on `H⁰` is the cup product pairing in the degrees `0` and `0`, the
intersection form of the point, exactly when its value on the classes of two cocycles is the
product of their values. -/
theorem isCupPairing_point_iff
    (β : LinearMap.BilinForm R (singularCohomologyB R (EuclideanSpace ℝ (Fin 0)) R 0))
    (p : (TopCat.toSSet.obj (TopCat.of (EuclideanSpace ℝ (Fin 0)))) _⦋0⦌) :
    (⟨EuclideanSpace ℝ (Fin 0), Manifold.Orientation.euclidean 0⟩ :
        ClosedOrientedManifold 0).IsCupPairing (p := 0) (q := 0) R β ↔
      ∀ φ ψ : singularCocyclesB R (EuclideanSpace ℝ (Fin 0)) R 0,
        β (Submodule.Quotient.mk φ) (Submodule.Quotient.mk ψ) = φ.1 p * ψ.1 p := by
  constructor
  · rintro ⟨z, hz, hβ⟩ φ ψ
    rw [hβ, (isFundamentalCycle_euclidean_zero_iff p z).1 hz]
    exact cochainCup_euclidean_zero_apply φ.1 ψ.1 p
  · intro h
    refine ⟨Finsupp.single p 1, (isFundamentalCycle_euclidean_zero_iff p _).2 rfl, fun φ ψ => ?_⟩
    rw [h]
    exact (cochainCup_euclidean_zero_apply φ.1 ψ.1 p).symm

/-- **The negative point**, the manifold `ℝ⁰` with the opposite of its standard orientation: its
cup product pairing is minus the product of the values. -/
theorem isCupPairing_negPoint_iff
    (β : LinearMap.BilinForm R (singularCohomologyB R (EuclideanSpace ℝ (Fin 0)) R 0))
    (p : (TopCat.toSSet.obj (TopCat.of (EuclideanSpace ℝ (Fin 0)))) _⦋0⦌) :
    (⟨EuclideanSpace ℝ (Fin 0), -Manifold.Orientation.euclidean 0⟩ :
        ClosedOrientedManifold 0).IsCupPairing (p := 0) (q := 0) R β ↔
      ∀ φ ψ : singularCocyclesB R (EuclideanSpace ℝ (Fin 0)) R 0,
        β (Submodule.Quotient.mk φ) (Submodule.Quotient.mk ψ) = -(φ.1 p * ψ.1 p) := by
  have h1 : (⟨EuclideanSpace ℝ (Fin 0), -Manifold.Orientation.euclidean 0⟩ :
        ClosedOrientedManifold 0).IsCupPairing (p := 0) (q := 0) R β ↔
      (⟨EuclideanSpace ℝ (Fin 0), Manifold.Orientation.euclidean 0⟩ :
        ClosedOrientedManifold 0).IsCupPairing (p := 0) (q := 0) R (-β) :=
    ClosedOrientedManifold.isCupPairing_reverse_iff
      (M := ⟨EuclideanSpace ℝ (Fin 0), Manifold.Orientation.euclidean 0⟩) (p := 0) (q := 0) β
  rw [h1, isCupPairing_point_iff (-β) p]
  refine forall₂_congr fun φ ψ => ?_
  exact neg_eq_iff_eq_neg

/-- **The positive point, under `H⁰(point; R) = R`**: the cup product pairing of the point is
the multiplication of `R`, a symmetric unimodular form. -/
theorem isCupPairing_point_iff_mul
    (β : LinearMap.BilinForm R (singularCohomologyB R (EuclideanSpace ℝ (Fin 0)) R 0)) :
    (⟨EuclideanSpace ℝ (Fin 0), Manifold.Orientation.euclidean 0⟩ :
        ClosedOrientedManifold 0).IsCupPairing (p := 0) (q := 0) R β ↔
      ∀ a b : singularCohomologyB R (EuclideanSpace ℝ (Fin 0)) R 0, β a b =
        singularCohomologyZeroEquivOfPathConnected R (EuclideanSpace ℝ (Fin 0)) R a *
          singularCohomologyZeroEquivOfPathConnected R (EuclideanSpace ℝ (Fin 0)) R b := by
  rw [isCupPairing_point_iff β (SingularSimplex.vertexAt (0 : EuclideanSpace ℝ (Fin 0)))]
  have key : ∀ φ : singularCocyclesB R (EuclideanSpace ℝ (Fin 0)) R 0,
      singularCohomologyZeroEquivOfPathConnected R (EuclideanSpace ℝ (Fin 0)) R
        (Submodule.Quotient.mk φ) = φ.1 (SingularSimplex.vertexAt 0) :=
    fun φ => singularCohomologyZeroEquivOfPathConnected_mk φ 0
  constructor
  · intro h a b
    obtain ⟨φ, rfl⟩ := singularCohomologyB.exists_mk_eq a
    obtain ⟨ψ, rfl⟩ := singularCohomologyB.exists_mk_eq b
    rw [key, key]
    exact h φ ψ
  · intro h φ ψ
    exact (h _ _).trans (congrArg₂ (· * ·) (key φ) (key ψ))

/-- The positive point has exactly one cup product pairing. -/
theorem existsUnique_isCupPairing_point :
    ∃! β : LinearMap.BilinForm R (singularCohomologyB R (EuclideanSpace ℝ (Fin 0)) R 0),
      (⟨EuclideanSpace ℝ (Fin 0), Manifold.Orientation.euclidean 0⟩ :
        ClosedOrientedManifold 0).IsCupPairing (p := 0) (q := 0) R β := by
  obtain ⟨β, hβ⟩ := (ClosedOrientedManifold.exists_isCupPairing_iff
    (M := ⟨EuclideanSpace ℝ (Fin 0), Manifold.Orientation.euclidean 0⟩) (p := 0) (q := 0)
    (R := R)).2
      ⟨Finsupp.single (SingularSimplex.vertexAt (0 : EuclideanSpace ℝ (Fin 0))) 1,
        (isFundamentalCycle_euclidean_zero_iff _ _).2 rfl⟩
  refine ⟨β, hβ, fun β' hβ' => LinearMap.ext fun a => LinearMap.ext fun b => ?_⟩
  exact ((isCupPairing_point_iff_mul β').1 hβ' a b).trans
    ((isCupPairing_point_iff_mul β).1 hβ a b).symm

/-- The zero form is not the cup product pairing of the point. -/
theorem not_isCupPairing_point_zero [Nontrivial R] :
    ¬ (⟨EuclideanSpace ℝ (Fin 0), Manifold.Orientation.euclidean 0⟩ :
        ClosedOrientedManifold 0).IsCupPairing (p := 0) (q := 0) R
      (0 : LinearMap.BilinForm R (singularCohomologyB R (EuclideanSpace ℝ (Fin 0)) R 0)) := by
  intro h
  have h1 := (isCupPairing_point_iff_mul _).1 h
    ((singularCohomologyZeroEquivOfPathConnected R (EuclideanSpace ℝ (Fin 0)) R).symm 1)
    ((singularCohomologyZeroEquivOfPathConnected R (EuclideanSpace ℝ (Fin 0)) R).symm 1)
  rw [LinearEquiv.apply_symm_apply, mul_one] at h1
  exact zero_ne_one h1

/-- The orientation matters: when `2 ≠ 0` in `R`, the cup product pairing of the positive point
is not the cup product pairing of the negative point. -/
theorem not_isCupPairing_negPoint_of_point (h2 : (2 : R) ≠ 0)
    {β : LinearMap.BilinForm R (singularCohomologyB R (EuclideanSpace ℝ (Fin 0)) R 0)}
    (h : (⟨EuclideanSpace ℝ (Fin 0), Manifold.Orientation.euclidean 0⟩ :
      ClosedOrientedManifold 0).IsCupPairing (p := 0) (q := 0) R β) :
    ¬ (⟨EuclideanSpace ℝ (Fin 0), -Manifold.Orientation.euclidean 0⟩ :
      ClosedOrientedManifold 0).IsCupPairing (p := 0) (q := 0) R β := by
  intro h'
  have h1 := (isCupPairing_point_iff β (SingularSimplex.vertexAt 0)).1 h
  have h3 := (isCupPairing_negPoint_iff β (SingularSimplex.vertexAt 0)).1 h'
  have hone : (fun _ => (1 : R)) ∈ singularCocyclesB R (EuclideanSpace ℝ (Fin 0)) R 0 :=
    mem_singularCocycles_zero_iff.2 fun _ _ _ => rfl
  have h4 := (h1 ⟨_, hone⟩ ⟨_, hone⟩).symm.trans (h3 ⟨_, hone⟩ ⟨_, hone⟩)
  apply h2
  simp only [mul_one] at h4
  linear_combination h4

end Point

section Torus

open scoped Manifold
open AlgebraicTopology CategoryTheory Simplicial Opposite Module Manifold.FlatTorus

variable {R : Type*} [CommRing R]

/-- **The torus.**  The torus of the tests that follow is `ℝ² / ℤ²` with its standard
orientation, and the two singular `1`-simplices on which cocycles are evaluated are the images
in the torus of the lower side, from `(0, 0)` to `(1, 0)`, and of the left side, from `(0, 0)`
to `(0, 1)`, of the unit square.  This torus has a cup product pairing in the degrees `1` and
`1`, its intersection form, whose value on the classes of two singular `1`-cocycles `φ` and `ψ`
is `φ(a) ψ(b) - φ(b) ψ(a)`, where `a` and `b` are the lower side and the left side: the pairing
of the fundamental cycle given by the square cut along its diagonal. -/
theorem exists_isCupPairing_flatTorus :
    flatTorus = ⟨Manifold.FlatTorus 2, Manifold.FlatTorus.orientation 2⟩ ∧
      lowerSide = SingularSimplex.seg (projMap 2) !₂[(0 : ℝ), 0] !₂[(1 : ℝ), 0] ∧
      leftSide = SingularSimplex.seg (projMap 2) !₂[(0 : ℝ), 0] !₂[(0 : ℝ), 1] ∧
      ∃ β : LinearMap.BilinForm R (singularCohomologyB R (Manifold.FlatTorus 2) R 1),
        flatTorus.IsCupPairing (p := 1) (q := 1) R β ∧
        ∀ φ ψ : singularCocyclesB R (Manifold.FlatTorus 2) R 1,
          β (Submodule.Quotient.mk φ) (Submodule.Quotient.mk ψ) =
            φ.1 lowerSide * ψ.1 leftSide - φ.1 leftSide * ψ.1 lowerSide := by
  obtain ⟨β, hβ⟩ := ClosedOrientedManifold.exists_bilinForm_of_boundary_eq_zero (R := R) (k := 1)
    Manifold.FlatTorus.singularChainBoundary_fundamentalCycle
  refine ⟨rfl, rfl, rfl, β, ⟨Manifold.FlatTorus.fundamentalCycle,
    Manifold.FlatTorus.isFundamentalCycle_fundamentalCycle, hβ⟩, fun φ ψ => ?_⟩
  rw [hβ]
  exact Manifold.FlatTorus.linearCombination_cochainCup_fundamentalCycle φ.1 ψ.1

/-- **The torus has a hyperbolic intersection form.**  There are `1`-cocycles `φ₁` and `φ₂` of
the torus `ℝ² / ℤ²`, the winding numbers in the two directions, with values `(1, 0)` and
`(0, 1)` on the lower side and on the left side of the unit square, and a cup product pairing in
the degrees `1` and `1` of the torus with its standard orientation whose matrix on their classes
is `[[0, 1], [-1, 0]]`. -/
theorem exists_isCupPairing_flatTorus_hyperbolic :
    ∃ (β : LinearMap.BilinForm R (singularCohomologyB R (Manifold.FlatTorus 2) R 1))
      (φ₁ φ₂ : singularCocyclesB R (Manifold.FlatTorus 2) R 1),
      flatTorus.IsCupPairing (p := 1) (q := 1) R β ∧
      φ₁.1 lowerSide = 1 ∧ φ₁.1 leftSide = 0 ∧ φ₂.1 lowerSide = 0 ∧ φ₂.1 leftSide = 1 ∧
      β (Submodule.Quotient.mk φ₁) (Submodule.Quotient.mk φ₂) = 1 ∧
      β (Submodule.Quotient.mk φ₂) (Submodule.Quotient.mk φ₁) = -1 ∧
      β (Submodule.Quotient.mk φ₁) (Submodule.Quotient.mk φ₁) = 0 ∧
      β (Submodule.Quotient.mk φ₂) (Submodule.Quotient.mk φ₂) = 0 := by
  obtain ⟨-, -, -, β, hβ, h⟩ := exists_isCupPairing_flatTorus (R := R)
  have h1 : (windingCocycleOne R).1 lowerSide = 1 := windingCocycleOne_lower R
  have h2 : (windingCocycleOne R).1 leftSide = 0 := windingCocycleOne_left R
  have h3 : (windingCocycleTwo R).1 lowerSide = 0 := windingCocycleTwo_lower R
  have h4 : (windingCocycleTwo R).1 leftSide = 1 := windingCocycleTwo_left R
  refine ⟨β, windingCocycleOne R, windingCocycleTwo R, hβ, h1, h2, h3, h4, ?_, ?_, ?_, ?_⟩
  · rw [h, h1, h2, h3, h4]
    ring
  · rw [h, h1, h2, h3, h4]
    ring
  · rw [h, h1, h2]
    ring
  · rw [h, h3, h4]
    ring

/-- **The torus with the opposite orientation**: a cup product pairing in the degrees `1` and
`1` of the torus with the opposite of its standard orientation has the matrix
`[[0, -1], [1, 0]]` on the classes of the two winding cocycles. -/
theorem exists_isCupPairing_flatTorus_reverse :
    ∃ (β : LinearMap.BilinForm R (singularCohomologyB R (Manifold.FlatTorus 2) R 1))
      (φ₁ φ₂ : singularCocyclesB R (Manifold.FlatTorus 2) R 1),
      flatTorus.reverse.IsCupPairing (p := 1) (q := 1) R β ∧
      φ₁.1 lowerSide = 1 ∧ φ₁.1 leftSide = 0 ∧ φ₂.1 lowerSide = 0 ∧ φ₂.1 leftSide = 1 ∧
      β (Submodule.Quotient.mk φ₁) (Submodule.Quotient.mk φ₂) = -1 ∧
      β (Submodule.Quotient.mk φ₂) (Submodule.Quotient.mk φ₁) = 1 := by
  obtain ⟨β, φ₁, φ₂, hβ, h1, h2, h3, h4, h5, h6, -, -⟩ :=
    exists_isCupPairing_flatTorus_hyperbolic (R := R)
  refine ⟨-β, φ₁, φ₂, ?_, h1, h2, h3, h4, ?_, ?_⟩
  · have h : flatTorus.reverse.IsCupPairing (p := 1) (q := 1) R (-β) ↔
        flatTorus.IsCupPairing (p := 1) (q := 1) R (- -β) :=
      ClosedOrientedManifold.isCupPairing_reverse_iff (M := flatTorus) (p := 1) (q := 1) (-β)
    have e : - -β = β := neg_neg β
    exact h.2 (e.symm ▸ hβ)
  · exact congrArg Neg.neg h5
  · exact (congrArg Neg.neg h6).trans (neg_neg 1)

/-- **The torus is the hyperbolic plane.**  The classes `x` and `y` of the two winding cocycles
of the torus `ℝ² / ℤ²`, with values `(1, 0)` and `(0, 1)` on the lower side and on the left side
of the unit square, are a symplectic basis of its first cohomology for a cup product pairing
`β` in the degrees `1` and `1`: `β(x, y) = 1`, `β(x, x) = β(y, y) = 0`, and every class `v` is
`β(v, y) x + β(x, v) y`.  So this pairing, the intersection form of the torus, is unimodular,
for every ring of coefficients. -/
theorem exists_isCupPairing_flatTorus_symplecticBasis :
    ∃ (β : LinearMap.BilinForm R (singularCohomologyB R (Manifold.FlatTorus 2) R 1))
      (φ₁ φ₂ : singularCocyclesB R (Manifold.FlatTorus 2) R 1)
      (x y : singularCohomologyB R (Manifold.FlatTorus 2) R 1),
      flatTorus.IsCupPairing (p := 1) (q := 1) R β ∧
      x = Submodule.Quotient.mk φ₁ ∧ y = Submodule.Quotient.mk φ₂ ∧
      φ₁.1 lowerSide = 1 ∧ φ₁.1 leftSide = 0 ∧ φ₂.1 lowerSide = 0 ∧ φ₂.1 leftSide = 1 ∧
      β x y = 1 ∧ β x x = 0 ∧ β y y = 0 ∧ ∀ v, v = β v y • x + β x v • y :=
  ⟨periodForm R, windingCocycleOne R, windingCocycleTwo R, windingClassOne R, windingClassTwo R,
    isIntersectionForm_flatTorus_periodForm R, rfl, rfl, windingCocycleOne_lower R,
    windingCocycleOne_left R, windingCocycleTwo_lower R, windingCocycleTwo_left R,
    periodForm_windingClassOne_windingClassTwo R, periodForm_self R _, periodForm_self R _,
    eq_periodForm_smul_add_periodForm_smul R⟩

/-- **The Lagrangian subspaces of the torus.**  With coefficients in a field, the torus
`ℝ² / ℤ²` has a cup product pairing in the degrees `1` and `1`, with a hyperbolic pair, for
which the line spanned by any non-zero class of degree one is Lagrangian, while the zero
subspace and the whole first cohomology are not. -/
theorem exists_isCupPairing_flatTorus_isLagrangian {K : Type*} [Field K] :
    ∃ (β : LinearMap.BilinForm K (singularCohomologyB K (Manifold.FlatTorus 2) K 1))
      (x y : singularCohomologyB K (Manifold.FlatTorus 2) K 1),
      flatTorus.IsCupPairing (p := 1) (q := 1) K β ∧ β x y = 1 ∧
      (∀ u : singularCohomologyB K (Manifold.FlatTorus 2) K 1, u ≠ 0 →
        β.IsLagrangianB (Submodule.span K {u})) ∧
      ¬ β.IsLagrangianB ⊥ ∧ ¬ β.IsLagrangianB ⊤ :=
  ⟨periodForm K, windingClassOne K, windingClassTwo K, isIntersectionForm_flatTorus_periodForm K,
    periodForm_windingClassOne_windingClassTwo K,
    fun _ hu => isLagrangian_periodForm_span_singleton hu, not_isLagrangian_periodForm_bot K,
    not_isLagrangian_periodForm_top K⟩

/-- **The cup product pairing of the torus in the degrees `1` and `1`.**  A bilinear map on the
first cohomology of the torus `ℝ² / ℤ²` with its standard orientation is its cup product pairing
exactly when its value on the classes of two `1`-cocycles `φ` and `ψ` is
`φ(a) ψ(b) - φ(b) ψ(a)`, where `a` and `b` are the lower side and the left side of the unit
square.  The order of the two factors matters: the transposed map has the opposite values. -/
theorem isCupPairing_flatTorus_iff
    (β : singularCohomologyB R (Manifold.FlatTorus 2) R 1 →ₗ[R]
      singularCohomologyB R (Manifold.FlatTorus 2) R 1 →ₗ[R] R) :
    (⟨Manifold.FlatTorus 2, Manifold.FlatTorus.orientation 2⟩ :
        ClosedOrientedManifold 2).IsCupPairing (p := 1) (q := 1) R β ↔
      ∀ φ ψ : singularCocyclesB R (Manifold.FlatTorus 2) R 1,
        β (Submodule.Quotient.mk φ) (Submodule.Quotient.mk ψ) =
          φ.1 lowerSide * ψ.1 leftSide - φ.1 leftSide * ψ.1 lowerSide := by
  obtain ⟨-, -, -, β₀, hβ₀, h₀⟩ := exists_isCupPairing_flatTorus (R := R)
  constructor
  · intro h φ ψ
    have e : β = β₀ :=
      (ClosedOrientedManifold.existsUnique_isCupPairing (p := 1) (q := 1) flatTorus R).unique
        h hβ₀
    rw [e]
    exact h₀ φ ψ
  · intro h
    have e : β = β₀ := LinearMap.ext fun a => LinearMap.ext fun b => by
      obtain ⟨φ, rfl⟩ := singularCohomologyB.exists_mk_eq a
      obtain ⟨ψ, rfl⟩ := singularCohomologyB.exists_mk_eq b
      rw [h, h₀]
    rw [e]
    exact hβ₀

/-- The zero map is not the cup product pairing of the torus in the degrees `1` and `1`, and
when `2 ≠ 0` in `R` the negative of the pairing, the pairing of the torus with the opposite
orientation, is not the pairing of the torus. -/
theorem not_isCupPairing_flatTorus_zero_and_neg [Nontrivial R] :
    ¬ (⟨Manifold.FlatTorus 2, Manifold.FlatTorus.orientation 2⟩ :
        ClosedOrientedManifold 2).IsCupPairing (p := 1) (q := 1) R 0 ∧
      ((2 : R) ≠ 0 → ∀ β : singularCohomologyB R (Manifold.FlatTorus 2) R 1 →ₗ[R]
          singularCohomologyB R (Manifold.FlatTorus 2) R 1 →ₗ[R] R,
        (⟨Manifold.FlatTorus 2, Manifold.FlatTorus.orientation 2⟩ :
          ClosedOrientedManifold 2).IsCupPairing (p := 1) (q := 1) R β →
        ¬ (⟨Manifold.FlatTorus 2, Manifold.FlatTorus.orientation 2⟩ :
          ClosedOrientedManifold 2).IsCupPairing (p := 1) (q := 1) R (-β)) := by
  have h1 : (windingCocycleOne R).1 lowerSide = 1 := windingCocycleOne_lower R
  have h2 : (windingCocycleOne R).1 leftSide = 0 := windingCocycleOne_left R
  have h3 : (windingCocycleTwo R).1 lowerSide = 0 := windingCocycleTwo_lower R
  have h4 : (windingCocycleTwo R).1 leftSide = 1 := windingCocycleTwo_left R
  refine ⟨fun h => ?_, fun h2' β h h' => ?_⟩
  · have h0 : (0 : R) = (windingCocycleOne R).1 lowerSide * (windingCocycleTwo R).1 leftSide -
        (windingCocycleOne R).1 leftSide * (windingCocycleTwo R).1 lowerSide :=
      (isCupPairing_flatTorus_iff 0).1 h (windingCocycleOne R) (windingCocycleTwo R)
    rw [h1, h2, h3, h4] at h0
    norm_num at h0
  · have h0 := (isCupPairing_flatTorus_iff β).1 h (windingCocycleOne R) (windingCocycleTwo R)
    have h0' : -(β (Submodule.Quotient.mk (windingCocycleOne R))
          (Submodule.Quotient.mk (windingCocycleTwo R))) =
        (windingCocycleOne R).1 lowerSide * (windingCocycleTwo R).1 leftSide -
          (windingCocycleOne R).1 leftSide * (windingCocycleTwo R).1 lowerSide :=
      (isCupPairing_flatTorus_iff (-β)).1 h' (windingCocycleOne R) (windingCocycleTwo R)
    rw [h0, h1, h2, h3, h4] at h0'
    apply h2'
    linear_combination -h0'

/-- **The top class of the torus.**  In the degrees `2` and `0`, the cup product pairing of the
torus `ℝ² / ℤ²` takes the value `1` on the cup product `x ∪ y` of the classes of the two winding
cocycles and the class of the constant cocycle `1`, and the value `-1` on `y ∪ x`: the class
`x ∪ y` of degree two evaluates to `1` on the fundamental class of the torus. -/
theorem IsCupPairing.flatTorus_apply_cupProduct
    {β : singularCohomologyB R (Manifold.FlatTorus 2) R 2 →ₗ[R]
      singularCohomologyB R (Manifold.FlatTorus 2) R 0 →ₗ[R] R}
    (h : (⟨Manifold.FlatTorus 2, Manifold.FlatTorus.orientation 2⟩ :
      ClosedOrientedManifold 2).IsCupPairing (p := 2) (q := 0) R β)
    (u : singularCocyclesB R (Manifold.FlatTorus 2) R 0) (hu : ∀ x, u.1 x = 1) :
    β (cupProductB (LinearMap.mul R R) (Submodule.Quotient.mk (windingCocycleOne R))
        (Submodule.Quotient.mk (windingCocycleTwo R))) (Submodule.Quotient.mk u) = 1 ∧
      β (cupProductB (LinearMap.mul R R) (Submodule.Quotient.mk (windingCocycleTwo R))
        (Submodule.Quotient.mk (windingCocycleOne R))) (Submodule.Quotient.mk u) = -1 := by
  obtain ⟨-, -, -, β₀, hβ₀, h₀⟩ := exists_isCupPairing_flatTorus (R := R)
  have h1 : (windingCocycleOne R).1 lowerSide = 1 := windingCocycleOne_lower R
  have h2 : (windingCocycleOne R).1 leftSide = 0 := windingCocycleOne_left R
  have h3 : (windingCocycleTwo R).1 lowerSide = 0 := windingCocycleTwo_lower R
  have h4 : (windingCocycleTwo R).1 leftSide = 1 := windingCocycleTwo_left R
  have hβ₀' : (⟨Manifold.FlatTorus 2, Manifold.FlatTorus.orientation 2⟩ :
      ClosedOrientedManifold 2).IsCupPairing (p := 1) (q := 1) R β₀ := hβ₀
  have key := fun a b => ClosedOrientedManifold.IsCupPairing.apply_cupProduct_mk_one
    (M := ⟨Manifold.FlatTorus 2, Manifold.FlatTorus.orientation 2⟩) (p := 1) (q := 1)
    (β := β₀) (β' := β) hβ₀' h a b u hu
  constructor
  · refine (key _ _).trans ((h₀ _ _).trans ?_)
    rw [h1, h2, h3, h4]
    ring
  · refine (key _ _).trans ((h₀ _ _).trans ?_)
    rw [h1, h2, h3, h4]
    ring

end Torus

section Sphere

open scoped Manifold
open AlgebraicTopology

variable {R : Type*} [CommRing R]

/-- **The spheres.**  For `q ≥ 1` the first cohomology of the sphere of dimension `1 + q`, with
its standard orientation, vanishes, so a bilinear map is its cup product pairing in the degrees
`1` and `q` exactly when it is zero.  For `q = 1` this is the intersection form of the closed
surface of genus zero. -/
theorem isCupPairing_sphere_iff {q : ℕ} (hq : 1 ≤ q)
    (β : singularCohomologyB R (Metric.sphere (0 : EuclideanSpace ℝ (Fin (1 + q + 1))) 1) R 1 →ₗ[R]
      singularCohomologyB R (Metric.sphere (0 : EuclideanSpace ℝ (Fin (1 + q + 1))) 1) R q →ₗ[R]
        R) :
    (⟨Metric.sphere (0 : EuclideanSpace ℝ (Fin (1 + q + 1))) 1,
        Manifold.sphereOrientation (1 + q)⟩ :
        ClosedOrientedManifold (1 + q)).IsCupPairing (p := 1) (q := q) R β ↔ β = 0 := by
  have hsub : Subsingleton
      (singularCohomologyB R (Metric.sphere (0 : EuclideanSpace ℝ (Fin (1 + q + 1))) 1) R 1) :=
    subsingleton_singularCohomology_one_sphere R R (by omega)
  have h0 : ∀ β' : singularCohomologyB R
      (Metric.sphere (0 : EuclideanSpace ℝ (Fin (1 + q + 1))) 1) R 1 →ₗ[R]
      singularCohomologyB R (Metric.sphere (0 : EuclideanSpace ℝ (Fin (1 + q + 1))) 1) R q →ₗ[R]
        R, β' = 0 :=
    fun β' => LinearMap.ext fun a => by rw [Subsingleton.elim a 0, map_zero, map_zero]
  obtain ⟨β₀, hβ₀⟩ := (ClosedOrientedManifold.existsUnique_isCupPairing (p := 1) (q := q)
    ⟨Metric.sphere (0 : EuclideanSpace ℝ (Fin (1 + q + 1))) 1,
      Manifold.sphereOrientation (1 + q)⟩ R).exists
  refine ⟨fun _ => h0 β, fun _ => ?_⟩
  rw [h0 β, ← h0 β₀]
  exact hβ₀

end Sphere

namespace ClosedOrientedManifold

open scoped Manifold
open AlgebraicTopology CategoryTheory Simplicial Opposite Module Manifold.FlatTorus

section IntersectionForm

variable {k : ℕ} {M : ClosedOrientedManifold (k + k)} {R : Type*} [CommRing R]
  {β : LinearMap.BilinForm R (singularCohomologyB R M.carrier R k)}

/-- **The formula of the source, for every fundamental cycle**: if `z` is a fundamental cycle of
`M`, a form `β` on the cohomology of degree `k` is the intersection form of `M` exactly when its
value on the classes of two `k`-cocycles `φ` and `ψ` is `⟨φ ∪ ψ, z⟩`.  The fundamental cycle of
the definition may be any one. -/
theorem isCupPairing_middle_iff_of_isFundamentalCycle {z : singularChain M.carrier (k + k)}
    (hz : Manifold.IsFundamentalCycle M.orientation z)
    (β : LinearMap.BilinForm R (singularCohomologyB R M.carrier R k)) :
    M.IsCupPairing R β ↔ ∀ φ ψ : singularCocyclesB R M.carrier R k,
      β (Submodule.Quotient.mk φ) (Submodule.Quotient.mk ψ) =
        Finsupp.linearCombination ℤ (cochainCup (LinearMap.mul R R) k k φ.1 ψ.1) z := by
  refine ⟨fun h => ?_, fun h => ⟨z, hz, h⟩⟩
  obtain ⟨β', hβ'⟩ := exists_bilinForm_of_boundary_eq_zero (R := R) hz.boundary_eq_zero
  rw [(existsUnique_isCupPairing M R).unique h ⟨z, hz, hβ'⟩]
  exact hβ'

/-- **The form of the source.**  For a closed oriented 4-manifold `X` with a fundamental cycle
`z`, a form `Q` on the second integral cohomology is the intersection form exactly when
`Q(a, b) = ⟨a ∪ b, [X]⟩`: its value on the classes of two integral `2`-cocycles is the value
of their cup product on `z`. -/
theorem isCupPairing_four_int_iff {X : ClosedOrientedManifold (2 + 2)}
    {z : singularChain X.carrier (2 + 2)} (hz : Manifold.IsFundamentalCycle X.orientation z)
    (Q : LinearMap.BilinForm ℤ (singularCohomologyB ℤ X.carrier ℤ 2)) :
    X.IsCupPairing ℤ Q ↔ ∀ φ ψ : singularCocyclesB ℤ X.carrier ℤ 2,
      Q (Submodule.Quotient.mk φ) (Submodule.Quotient.mk ψ) =
        Finsupp.linearCombination ℤ (cochainCup (LinearMap.mul ℤ ℤ) 2 2 φ.1 ψ.1) z :=
  isCupPairing_middle_iff_of_isFundamentalCycle hz Q

/-- **The intersection form of a closed oriented 4-manifold is symmetric**, as in the source. -/
theorem IsCupPairing.apply_comm_of_four {X : ClosedOrientedManifold (2 + 2)}
    {Q : LinearMap.BilinForm R (singularCohomologyB R X.carrier R 2)}
    (h : X.IsCupPairing R Q) (a b : singularCohomologyB R X.carrier R 2) :
    Q a b = Q b a :=
  IsCupPairing.apply_comm_of_even ⟨1, rfl⟩ h a b

end IntersectionForm

section IntersectionFormTorus

variable {R : Type*} [CommRing R]

/-- The intersection form of the torus `ℝ² / ℤ²` is the form of the two periods. -/
theorem IsCupPairing.flatTorus_eq_periodForm
    {β : LinearMap.BilinForm R (singularCohomologyB R (Manifold.FlatTorus 2) R 1)}
    (h : (⟨Manifold.FlatTorus 2, Manifold.FlatTorus.orientation 2⟩ :
      ClosedOrientedManifold 2).IsCupPairing (p := 1) (q := 1) R β) :
    β = periodForm R :=
  (existsUnique_isCupPairing (p := 1) (q := 1) flatTorus R).unique h
    (isIntersectionForm_flatTorus_periodForm R)

/-- **The torus is the hyperbolic plane.**  On the classes `x` and `y` of the two winding
cocycles of the torus `ℝ² / ℤ²`, the intersection form has the matrix `[[0, 1], [-1, 0]]`:
`β(x, y) = 1`, `β(y, x) = -1` and `β(x, x) = β(y, y) = 0`. -/
theorem IsCupPairing.flatTorus_apply_windingClass
    {β : LinearMap.BilinForm R (singularCohomologyB R (Manifold.FlatTorus 2) R 1)}
    (h : (⟨Manifold.FlatTorus 2, Manifold.FlatTorus.orientation 2⟩ :
      ClosedOrientedManifold 2).IsCupPairing (p := 1) (q := 1) R β) :
    β (windingClassOne R) (windingClassTwo R) = 1 ∧
      β (windingClassTwo R) (windingClassOne R) = -1 ∧
      β (windingClassOne R) (windingClassOne R) = 0 ∧
      β (windingClassTwo R) (windingClassTwo R) = 0 := by
  rw [h.flatTorus_eq_periodForm]
  exact ⟨periodForm_windingClassOne_windingClassTwo R,
    periodForm_windingClassTwo_windingClassOne R, periodForm_self R _, periodForm_self R _⟩

/-- **The two winding classes are a symplectic basis** of the first cohomology of the torus for
its intersection form `β`: every class `v` is `β(v, y) x + β(x, v) y`. -/
theorem IsCupPairing.flatTorus_eq_smul_add_smul
    {β : LinearMap.BilinForm R (singularCohomologyB R (Manifold.FlatTorus 2) R 1)}
    (h : (⟨Manifold.FlatTorus 2, Manifold.FlatTorus.orientation 2⟩ :
      ClosedOrientedManifold 2).IsCupPairing (p := 1) (q := 1) R β)
    (v : singularCohomologyB R (Manifold.FlatTorus 2) R 1) :
    v = β v (windingClassTwo R) • windingClassOne R +
      β (windingClassOne R) v • windingClassTwo R := by
  rw [h.flatTorus_eq_periodForm]
  exact eq_periodForm_smul_add_periodForm_smul R v

/-- **The intersection form of the torus is non-degenerate**, for every ring of coefficients: a
class that pairs to zero with every class is zero. -/
theorem IsCupPairing.flatTorus_eq_zero_of_forall_apply_eq_zero
    {β : LinearMap.BilinForm R (singularCohomologyB R (Manifold.FlatTorus 2) R 1)}
    (h : (⟨Manifold.FlatTorus 2, Manifold.FlatTorus.orientation 2⟩ :
      ClosedOrientedManifold 2).IsCupPairing (p := 1) (q := 1) R β)
    {v : singularCohomologyB R (Manifold.FlatTorus 2) R 1} (hv : ∀ w, β v w = 0) : v = 0 := by
  have h1 : β (windingClassOne R) v = 0 := by
    rw [IsCupPairing.apply_eq_neg_apply h, hv, neg_zero]
  rw [h.flatTorus_eq_smul_add_smul v, hv, h1, zero_smul, zero_smul, add_zero]

/-- The zero form is not the intersection form of the torus and, when `2 ≠ 0` in `R`, neither
the opposite of the intersection form, the form of the torus with the opposite orientation, nor
its transpose is the intersection form of the torus. -/
theorem not_isCupPairing_flatTorus [Nontrivial R] :
    ¬ (⟨Manifold.FlatTorus 2, Manifold.FlatTorus.orientation 2⟩ :
        ClosedOrientedManifold 2).IsCupPairing (p := 1) (q := 1) R 0 ∧
      ((2 : R) ≠ 0 →
        ∀ β : LinearMap.BilinForm R (singularCohomologyB R (Manifold.FlatTorus 2) R 1),
        (⟨Manifold.FlatTorus 2, Manifold.FlatTorus.orientation 2⟩ :
          ClosedOrientedManifold 2).IsCupPairing (p := 1) (q := 1) R β →
        ¬ (⟨Manifold.FlatTorus 2, Manifold.FlatTorus.orientation 2⟩ :
          ClosedOrientedManifold 2).IsCupPairing (p := 1) (q := 1) R (-β) ∧
        ¬ (⟨Manifold.FlatTorus 2, Manifold.FlatTorus.orientation 2⟩ :
          ClosedOrientedManifold 2).IsCupPairing (p := 1) (q := 1) R β.flip) := by
  refine ⟨fun h => ?_, fun h2 β h => ⟨fun h' => ?_, fun h' => ?_⟩⟩
  · have h0 := (IsCupPairing.flatTorus_apply_windingClass h).1
    rw [LinearMap.zero_apply, LinearMap.zero_apply] at h0
    exact zero_ne_one h0
  · have h0 := (IsCupPairing.flatTorus_apply_windingClass h).1
    have h1 := (IsCupPairing.flatTorus_apply_windingClass h').1
    rw [LinearMap.neg_apply, LinearMap.neg_apply, h0] at h1
    apply h2
    linear_combination -h1
  · have h0 := (IsCupPairing.flatTorus_apply_windingClass h).2.1
    have h1 : β (windingClassTwo R) (windingClassOne R) = 1 :=
      (IsCupPairing.flatTorus_apply_windingClass h').1
    rw [h0] at h1
    apply h2
    linear_combination -h1

end IntersectionFormTorus

end ClosedOrientedManifold

end BordismB
