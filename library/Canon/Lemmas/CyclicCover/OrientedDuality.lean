/-
Milnor duality for an infinite cyclic covering of the complement of a locally flat closed subset
of a compact manifold, when the complement is oriented.
-/
import Canon.Lemmas.Covering.FiniteCoveringManifold
import Canon.Lemmas.CyclicCover.ComplementDuality
import Canon.Lemmas.CyclicCover.FiniteChart
import Canon.Lemmas.CyclicCover.WangFiniteRat
import Canon.Lemmas.Duality.Oriented.PairingCohomology
import Canon.Lemmas.TopManifold.BoundaryGluing

/-!
# Milnor duality for an infinite cyclic covering of an oriented complement

Let `Z` be a closed subset of a compact Hausdorff manifold `M` of dimension `n ≠ 0` whose
complement carries an orientation `O` on chains (`AlgebraicTopology.IsOrientation`), and let
`p : E → Zᶜ` be a quotient covering map for an action of the integers on a path connected space
`E`, with deck transformation `t : y ↦ 1 +ᵥ y`.  Suppose that a power of `t - 1` kills the
homology of `E` near `Z` (`CyclicCovering.IsShiftNilpotentNear`).

The space `E` is a Hausdorff manifold, oriented by the pull-back of `O`, and `t` preserves this
orientation; so Poincaré duality for `E`
(`AlgebraicTopology.Oriented.exists_cohomologyCupPairing_of_isLocalHomeomorph`) is the duality
that Milnor's theorem for an infinite cyclic covering of a complement
(`Canon.Lemmas.CyclicCover.ComplementDuality`) asks for.

* `CyclicCovering.associated_toLaurent_charpoly_of_isOrientation`,
  `CyclicCovering.subsingleton_homology_rat_of_isOrientation`: if the rational homology of `E` is
  finite dimensional and `t - 1` is bijective on it in positive degrees, then for `q, q' ≥ 1`
  with `q + q' + 1 = n` the characteristic polynomial of `t` on `H_q'(E; ℚ)` is that of `t` on
  `H_q(E; ℚ)` with the variable inverted, up to a unit of `ℚ[T;T⁻¹]`, and `H_(n-1)(E; ℚ)`
  vanishes if `n ≥ 2`.
* `CyclicCovering.exists_finite_and_associated_charpoly_of_hasFlatChartAt`,
  `CyclicCovering.subsingleton_homology_rat_of_hasFlatChartAt`: the same conclusions, with the
  finiteness, when `Z` has a flat chart at each of its points and `Zᶜ` has the first integral
  homology and the higher rational homology of a circle: then the Wang sequence gives the
  finiteness and the bijectivity of `t - 1`.
* `TopManifold.paracompactSpace_compl_of_forall_exists_chart`: the complement of a closed subset
  of a compact Hausdorff manifold is paracompact.
-/

open Set CategoryTheory AlgebraicTopology Polynomial LaurentPolynomial Submodule

/-- The complement of a closed subset of a compact Hausdorff space in which every point lies in
the source of a chart with values in `ℝⁿ` is paracompact: it is locally compact, Hausdorff and
second countable. -/
theorem TopManifold.paracompactSpace_compl_of_forall_exists_chart {M : Type*}
    [TopologicalSpace M] [T2Space M] [CompactSpace M] {n : ℕ}
    (hM : ∀ x : M, ∃ Φ : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin n)), x ∈ Φ.source)
    {Z : Set M} (hZ : IsClosed Z) : ParacompactSpace ↥Zᶜ := by
  have := TopManifold.secondCountableTopology_of_forall_exists_chart hM
  have := hZ.isOpen_compl.locallyCompactSpace
  infer_instance

namespace CyclicCovering

variable {M : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M] {Z : Set M} {n : ℕ}
  {O : singularChain ↥Zᶜ n → ↥Zᶜ → Prop} {E : Type} [TopologicalSpace E] [AddAction ℤ E]
  [PathConnectedSpace E] {p : E → ↥Zᶜ}

section Finite

variable [ParacompactSpace ↥Zᶜ] (hp : IsAddQuotientCoveringMap p ℤ)
  [∀ q, Module.Finite ℚ (((singularHomologyFunctor (ModuleCat.{0} ℚ) q).obj
    (ModuleCat.of ℚ ℚ)).obj (TopCat.of E))]

include hp in
/-- **The characteristic polynomials of the deck transformation on the homology of an infinite
cyclic covering of an oriented complement.**  Let `Z` be a subset of a compact Hausdorff space
`M` whose complement is paracompact and carries an orientation `O` of dimension `n ≠ 0`, and
`p : E → Zᶜ` a quotient covering map for an action of the integers on a path connected space
`E`, with deck transformation `t`.  Suppose that the rational homology of `E` is finite
dimensional, that `t - 1` is bijective on it in positive degrees, and that a power of `t - 1`
kills the homology of `E` near `Z`.  Then for `q, q' ≥ 1` with `q + q' + 1 = n` the
characteristic polynomial of `t` on the homology of degree `q'` is that of `t` on the homology of
degree `q` with the variable inverted, up to a unit of the ring of Laurent polynomials. -/
theorem associated_toLaurent_charpoly_of_isOrientation (hn : n ≠ 0) (hO : IsOrientation O)
    (hT : ∀ q, 1 ≤ q → Function.Bijective
      fun z : ((singularHomologyFunctor (ModuleCat.{0} ℚ) q).obj (ModuleCat.of ℚ ℚ)).obj
          (TopCat.of E) =>
        (((singularHomologyFunctor (ModuleCat.{0} ℚ) q).obj (ModuleCat.of ℚ ℚ)).map
          (TopCat.ofHom (deck hp 1))).hom z - z)
    {m : ℕ} (hgerm : IsShiftNilpotentNear hp (Subtype.val : ↥Zᶜ → M) Z m)
    {q q' : ℕ} (hq : 1 ≤ q) (hq' : 1 ≤ q') (hqn : q + q' + 1 = n) :
    Associated
      (toLaurent (LinearMap.charpoly
        (((singularHomologyFunctor (ModuleCat.{0} ℚ) q').obj (ModuleCat.of ℚ ℚ)).map
          (TopCat.ofHom (deck hp 1))).hom))
      (invert (toLaurent (LinearMap.charpoly
        (((singularHomologyFunctor (ModuleCat.{0} ℚ) q).obj (ModuleCat.of ℚ ℚ)).map
          (TopCat.ofHom (deck hp 1))).hom))) := by
  have := hp.isCoveringMap.t2Space
  have := hp.toContinuousConstVAdd
  obtain ⟨P, hPi, hPs, hPT⟩ := Oriented.exists_cohomologyCupPairing_of_isLocalHomeomorph hn hO
    hp.isCoveringMap.isLocalHomeomorph
  exact associated_toLaurent_charpoly_of_isShiftNilpotentNear hp (Homeomorph.vadd (1 : ℤ))
    (fun _ => rfl) hPi hPs (hPT _ fun _ => hp.map_vadd 1) hgerm hT hq hq' hqn

include hp in
/-- **The homology of degree `n - 1` of an infinite cyclic covering of an oriented complement
vanishes.**  Let `Z` be a subset of a compact Hausdorff space `M` whose complement is paracompact
and carries an orientation `O` of dimension `n`, and `p : E → Zᶜ` a quotient covering map for an
action of the integers on a path connected space `E`, with deck transformation `t`.  Suppose
that the rational homology of `E` is finite dimensional, that `t - 1` is bijective on it in
positive degrees, and that a power of `t - 1` kills the homology of `E` near `Z`.  Then the
rational homology of `E` of degree `q ≥ 1` with `q + 1 = n` vanishes. -/
theorem subsingleton_homology_rat_of_isOrientation (hO : IsOrientation O)
    (hT : ∀ q, 1 ≤ q → Function.Bijective
      fun z : ((singularHomologyFunctor (ModuleCat.{0} ℚ) q).obj (ModuleCat.of ℚ ℚ)).obj
          (TopCat.of E) =>
        (((singularHomologyFunctor (ModuleCat.{0} ℚ) q).obj (ModuleCat.of ℚ ℚ)).map
          (TopCat.ofHom (deck hp 1))).hom z - z)
    {m : ℕ} (hgerm : IsShiftNilpotentNear hp (Subtype.val : ↥Zᶜ → M) Z m)
    {q : ℕ} (hq : 1 ≤ q) (hqn : q + 1 = n) :
    Subsingleton (((singularHomologyFunctor (ModuleCat.{0} ℚ) q).obj (ModuleCat.of ℚ ℚ)).obj
      (TopCat.of E)) := by
  have := hp.isCoveringMap.t2Space
  have := hp.toContinuousConstVAdd
  obtain ⟨P, hPi, hPs, hPT⟩ := Oriented.exists_cohomologyCupPairing_of_isLocalHomeomorph
    (n := n) (by omega) hO hp.isCoveringMap.isLocalHomeomorph
  exact subsingleton_homology_rat_of_isShiftNilpotentNear hp (Homeomorph.vadd (1 : ℤ))
    (fun _ => rfl) hPi hPs (hPT _ fun _ => hp.map_vadd 1) hgerm hT hq hqn

end Finite

section Flat

variable {k : ℕ}

/-- **Milnor duality for an infinite cyclic covering of the complement of a locally flat closed
subset whose complement is an oriented homology circle.**  Let `M` be a compact Hausdorff
manifold of dimension `n ≠ 0` and `Z` a closed subset with a flat chart of dimension `k` at each
of its points, whose complement carries an orientation `O`, has first integral homology `ℤ` and
vanishing rational homology in the degrees `≥ 2`.  Let `p : E → Zᶜ` be a quotient covering map
for an action of the integers on a path connected space `E`, with deck transformation `t`, such
that a power of `t - 1` kills the homology of `E` near `Z`.  Then for `q, q' ≥ 1` with
`q + q' + 1 = n` the rational homology groups of `E` of degrees `q` and `q'` are finite
dimensional, and the characteristic polynomial of `t` on the homology of degree `q'` is that of
`t` on the homology of degree `q` with the variable inverted, up to a unit of the ring of Laurent
polynomials. -/
theorem exists_finite_and_associated_charpoly_of_hasFlatChartAt
    (hM : ∀ x : M, ∃ Φ : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin n)), x ∈ Φ.source)
    (hZ : IsClosed Z) (hflat : ∀ x ∈ Z, TopManifold.HasFlatChartAt n k Z x) (hn : n ≠ 0)
    (hO : IsOrientation O)
    (h₁ : Nonempty ((((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
      (ModuleCat.of ℤ ℤ)).obj (TopCat.of ↥Zᶜ)) ≃+ ℤ))
    (h₂ : ∀ i, 2 ≤ i → Subsingleton (((singularHomologyFunctor (ModuleCat.{0} ℚ) i).obj
      (ModuleCat.of ℚ ℚ)).obj (TopCat.of ↥Zᶜ)))
    (hp : IsAddQuotientCoveringMap p ℤ) {m : ℕ}
    (hgerm : IsShiftNilpotentNear hp (Subtype.val : ↥Zᶜ → M) Z m)
    {q q' : ℕ} (hq : 1 ≤ q) (hq' : 1 ≤ q') (hqn : q + q' + 1 = n) :
    ∃ (_ : Module.Finite ℚ (((singularHomologyFunctor (ModuleCat.{0} ℚ) q).obj
        (ModuleCat.of ℚ ℚ)).obj (TopCat.of E)))
      (_ : Module.Finite ℚ (((singularHomologyFunctor (ModuleCat.{0} ℚ) q').obj
        (ModuleCat.of ℚ ℚ)).obj (TopCat.of E))),
      Associated
        (toLaurent (LinearMap.charpoly
          (((singularHomologyFunctor (ModuleCat.{0} ℚ) q').obj (ModuleCat.of ℚ ℚ)).map
            (TopCat.ofHom (deck hp 1))).hom))
        (invert (toLaurent (LinearMap.charpoly
          (((singularHomologyFunctor (ModuleCat.{0} ℚ) q).obj (ModuleCat.of ℚ ℚ)).map
            (TopCat.ofHom (deck hp 1))).hom))) := by
  have := TopManifold.paracompactSpace_compl_of_forall_exists_chart hM hZ
  have hfin : ∀ i, Module.Finite ℚ (((singularHomologyFunctor (ModuleCat.{0} ℚ) i).obj
      (ModuleCat.of ℚ ℚ)).obj (TopCat.of E)) := fun i =>
    finite_homology_rat_of_subsingleton_rat hp h₁ i (h₂ i)
      (isShiftFG_top_of_hasFlatChartAt hZ hM hflat hp i)
  exact ⟨_, _, associated_toLaurent_charpoly_of_isOrientation hp hn hO
    (fun i hi => bijective_vadd_sub_rat_of_subsingleton_rat hp h₁ hi (h₂ i)
      (h₂ (i + 1) (by omega))) hgerm hq hq' hqn⟩

/-- **The homology of degree `n - 1` of an infinite cyclic covering of the complement of a
locally flat closed subset whose complement is an oriented homology circle vanishes.**  Let `M`
be a compact Hausdorff manifold of dimension `n` and `Z` a closed subset with a flat chart of
dimension `k` at each of its points, whose complement carries an orientation `O`, has first
integral homology `ℤ` and vanishing rational homology in the degrees `≥ 2`.  Let `p : E → Zᶜ` be
a quotient covering map for an action of the integers on a path connected space `E`, with deck
transformation `t`, such that a power of `t - 1` kills the homology of `E` near `Z`.  Then the
rational homology of `E` of degree `q ≥ 1` with `q + 1 = n` vanishes. -/
theorem subsingleton_homology_rat_of_hasFlatChartAt
    (hM : ∀ x : M, ∃ Φ : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin n)), x ∈ Φ.source)
    (hZ : IsClosed Z) (hflat : ∀ x ∈ Z, TopManifold.HasFlatChartAt n k Z x)
    (hO : IsOrientation O)
    (h₁ : Nonempty ((((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
      (ModuleCat.of ℤ ℤ)).obj (TopCat.of ↥Zᶜ)) ≃+ ℤ))
    (h₂ : ∀ i, 2 ≤ i → Subsingleton (((singularHomologyFunctor (ModuleCat.{0} ℚ) i).obj
      (ModuleCat.of ℚ ℚ)).obj (TopCat.of ↥Zᶜ)))
    (hp : IsAddQuotientCoveringMap p ℤ) {m : ℕ}
    (hgerm : IsShiftNilpotentNear hp (Subtype.val : ↥Zᶜ → M) Z m)
    {q : ℕ} (hq : 1 ≤ q) (hqn : q + 1 = n) :
    Subsingleton (((singularHomologyFunctor (ModuleCat.{0} ℚ) q).obj (ModuleCat.of ℚ ℚ)).obj
      (TopCat.of E)) := by
  have := TopManifold.paracompactSpace_compl_of_forall_exists_chart hM hZ
  have hfin : ∀ i, Module.Finite ℚ (((singularHomologyFunctor (ModuleCat.{0} ℚ) i).obj
      (ModuleCat.of ℚ ℚ)).obj (TopCat.of E)) := fun i =>
    finite_homology_rat_of_subsingleton_rat hp h₁ i (h₂ i)
      (isShiftFG_top_of_hasFlatChartAt hZ hM hflat hp i)
  exact subsingleton_homology_rat_of_isOrientation hp hO
    (fun i hi => bijective_vadd_sub_rat_of_subsingleton_rat hp h₁ hi (h₂ i)
      (h₂ (i + 1) (by omega))) hgerm hq hqn

end Flat

end CyclicCovering
