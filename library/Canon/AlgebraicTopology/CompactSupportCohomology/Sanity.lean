import Canon.AlgebraicTopology.CompactSupportCohomology
import Canon.AlgebraicTopology.RelativeCohomology.Sanity
import Canon.Lemmas.RelativeCohomology.ComplRestrict
import Canon.Lemmas.SingularCohomology.Zero

/-!
# Tests for cohomology with compact supports

* The canonical maps `H^q(X, X − K; A) → H_c^q(X; A)` are compatible with the homomorphisms
  `H^q(X, X − K; A) → H^q(X, X − L; A)` for `K ⊆ L` (`ι_complRestrict`), so that a cocycle
  vanishing outside a compact set has one class, whatever the compact set (`ι_mk_eq`).
* Every class comes from a compact set (`exists_ι_eq`), and a class from `K` vanishes exactly
  when it vanishes relative to the complement of a larger compact set (`ι_eq_zero_iff`).
* The universal property of a colimit (`existsUnique_lift`).
* On a compact space the cohomology with compact supports is the cohomology
  (`bijective_ι_top`, `nonempty_linearEquiv_of_compactSpace`).
* On a path-connected space that is not compact it vanishes in degree `0`
  (`subsingleton_zero_of_noncompactSpace`); on the real line it vanishes in degree `0`, where
  the cohomology does not, and does not vanish in degree `1`, where the cohomology does
  (`subsingleton_zero_real`, `not_subsingleton_one_real`); so it is not the singular cohomology
  of the real line (`not_nonempty_linearEquiv_real`).
-/

namespace AlgebraicTopology.CompactSupportCohomologySanity

universe u v w

open TopologicalSpace

variable {R : Type w} [CommRing R] {X : Type u} [TopologicalSpace X]
  {A : Type v} [AddCommGroup A] [Module R A]

open Classical in
/-- The canonical maps to the cohomology with compact supports are compatible with the
homomorphisms `H^q(X, X − K; A) → H^q(X, X − L; A)` for `K ⊆ L`. -/
theorem ι_complRestrict (q : ℕ) {K L : Compacts X} (h : K ≤ L)
    (c : relativeCohomology R X A (↑K)ᶜ q) :
    compactSupportCohomology.ι R A q L
        (relativeCohomology.complRestrict R A q (SetLike.coe_subset_coe.2 h) c) =
      compactSupportCohomology.ι R A q K c :=
  Module.DirectLimit.of_f (hij := h)

/-- A cocycle that vanishes on the simplices outside a compact set `K` has the same class with
compact supports as a cocycle vanishing outside `K` and as one vanishing outside a larger
compact set `L`. -/
theorem ι_mk_eq (q : ℕ) {K L : Compacts X} (h : K ≤ L) (φ : singularCochain X A q)
    (hK : φ ∈ relativeCocycles R X A (↑K)ᶜ q) (hL : φ ∈ relativeCocycles R X A (↑L)ᶜ q) :
    compactSupportCohomology.ι R A q L (Submodule.Quotient.mk ⟨φ, hL⟩) =
      compactSupportCohomology.ι R A q K (Submodule.Quotient.mk ⟨φ, hK⟩) := by
  rw [← ι_complRestrict q h, relativeCohomology.complRestrict_mk]

open Classical in
/-- Every class with compact supports comes from a compact set. -/
theorem exists_ι_eq (q : ℕ) (z : compactSupportCohomology R X A q) :
    ∃ (K : Compacts X) (c : relativeCohomology R X A (↑K)ᶜ q),
      compactSupportCohomology.ι R A q K c = z :=
  Module.DirectLimit.exists_of z

open Classical in
/-- A class of `H^q(X, X − K; A)` vanishes in the cohomology with compact supports exactly when
it vanishes in `H^q(X, X − L; A)` for a compact set `L ⊇ K`. -/
theorem ι_eq_zero_iff (q : ℕ) {K : Compacts X} (c : relativeCohomology R X A (↑K)ᶜ q) :
    compactSupportCohomology.ι R A q K c = 0 ↔
      ∃ (L : Compacts X) (h : K ≤ L),
        relativeCohomology.complRestrict R A q (SetLike.coe_subset_coe.2 h) c = 0 := by
  constructor
  · intro h
    exact Module.DirectLimit.of.zero_exact h
  · rintro ⟨L, h, h0⟩
    rw [← ι_complRestrict q h, h0, map_zero]

open Classical in
/-- The universal property of the colimit: a family of homomorphisms from the groups
`H^q(X, X − K; A)` to a module `P`, compatible with the homomorphisms of the system, factors
through the cohomology with compact supports in exactly one way. -/
theorem existsUnique_lift (q : ℕ) {P : Type (max u v)} [AddCommGroup P] [Module R P]
    (g : ∀ K : Compacts X, relativeCohomology R X A (↑K)ᶜ q →ₗ[R] P)
    (hg : ∀ (K L : Compacts X) (h : K ≤ L) (c : relativeCohomology R X A (↑K)ᶜ q),
      g L (relativeCohomology.complRestrict R A q (SetLike.coe_subset_coe.2 h) c) = g K c) :
    ∃! F : compactSupportCohomology R X A q →ₗ[R] P,
      ∀ (K : Compacts X) (c : relativeCohomology R X A (↑K)ᶜ q),
        F (compactSupportCohomology.ι R A q K c) = g K c := by
  refine ⟨Module.DirectLimit.lift R (Compacts X) _ _ g hg,
    fun K c => Module.DirectLimit.lift_of g hg c, fun F hF => ?_⟩
  refine LinearMap.ext fun z => ?_
  obtain ⟨K, c, rfl⟩ := exists_ι_eq q z
  exact (hF K c).trans (Module.DirectLimit.lift_of g hg c).symm

open Classical in
/-- On a compact space the whole space is the largest compact set, and the canonical map
`H^q(X, X − X; A) → H_c^q(X; A)` is bijective. -/
theorem bijective_ι_top [CompactSpace X] (q : ℕ) :
    Function.Bijective (compactSupportCohomology.ι R A q (⊤ : Compacts X)) :=
  Module.DirectLimit.bijective_of_of_isTop fun _ => le_top

/-- On a compact space the cohomology with compact supports is the singular cohomology. -/
theorem nonempty_linearEquiv_of_compactSpace [CompactSpace X] (q : ℕ) :
    Nonempty (compactSupportCohomology R X A q ≃ₗ[R] singularCohomologyB R X A q) := by
  have e := LinearEquiv.ofBijective (compactSupportCohomology.ι R A q (⊤ : Compacts X))
    (bijective_ι_top q)
  have hset : (((⊤ : Compacts X) : Set X))ᶜ = ∅ := by
    rw [Compacts.coe_top, Set.compl_univ]
  rw [hset] at e
  obtain ⟨e', -⟩ := RelativeCohomologyTest.relativeCohomology_empty_equiv R X A q
  exact ⟨e.symm.trans e'⟩

open Classical in
/-- On a path-connected space that is not compact, the cohomology with compact supports
vanishes in degree `0`. -/
theorem subsingleton_zero_of_noncompactSpace [PathConnectedSpace X] [NoncompactSpace X] :
    Subsingleton (compactSupportCohomology R X A 0) :=
  relativeCohomology.subsingleton_directLimit_complRestrict_zero R A

/-- The cohomology with compact supports of the real line vanishes in degree `0`, whereas its
singular cohomology in degree `0` is the module of coefficients. -/
theorem subsingleton_zero_real (R : Type w) [CommRing R] (A : Type v) [AddCommGroup A]
    [Module R A] : Subsingleton (compactSupportCohomology R ℝ A 0) :=
  subsingleton_zero_of_noncompactSpace

open Classical in
/-- The cohomology with compact supports of the real line does not vanish in degree `1`, for
coefficients that are not zero. -/
theorem not_subsingleton_one_real (R : Type w) [CommRing R] (A : Type v) [AddCommGroup A]
    [Module R A] [Nontrivial A] : ¬ Subsingleton (compactSupportCohomology R ℝ A 1) :=
  relativeCohomology.not_subsingleton_directLimit_complRestrict_one_real R A

/-- On a space that is not compact the cohomology with compact supports is another module than
the singular cohomology: on the real line, in degree `0`, the former vanishes and the latter is
the module of coefficients. -/
theorem not_nonempty_linearEquiv_real (R : Type w) [CommRing R] (A : Type v) [AddCommGroup A]
    [Module R A] [Nontrivial A] :
    ¬ Nonempty (compactSupportCohomology R ℝ A 0 ≃ₗ[R] singularCohomologyB R ℝ A 0) := by
  rintro ⟨e⟩
  have h := subsingleton_zero_real R A
  have hA : Subsingleton A :=
    (e.trans (singularCohomologyZeroEquivOfPathConnected R ℝ A)).symm.toEquiv.subsingleton
  exact not_subsingleton A hA

end AlgebraicTopology.CompactSupportCohomologySanity
