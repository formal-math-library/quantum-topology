/-
Milnor duality for an infinite cyclic covering of the complement of a compact set near which a
power of `t - 1` kills the homology.
-/
import Canon.Lemmas.CyclicCover.GermCohomology
import Canon.Lemmas.Duality.KroneckerBridge
import Canon.Lemmas.Duality.MilnorDuality
import Canon.Lemmas.Duality.MilnorShift.Cover

/-!
# Milnor duality for an infinite cyclic covering of a complement

Let `Z` be a subset of a compact Hausdorff space `M` with paracompact complement, and let
`p : E → Zᶜ` be a quotient covering map for an action of the integers on a path connected space
`E`, with deck transformation `t : y ↦ 1 +ᵥ y`.  Suppose that

* `E` carries a duality of dimension `n`, invariant under `t`: bilinear pairings of the rational
  cohomology of degree `j` and the cohomology with compact support of degree `q`, for
  `j + q = n`, which identify the former with the dual of the latter (Poincaré duality, when
  `Zᶜ` is an oriented `n`-manifold);
* the rational (co)homology of `E` is finite dimensional and `t - 1` is bijective on it in
  positive degrees (the Wang sequence, when `Zᶜ` has the homology of a circle);
* a power of `t - 1` kills the homology of `E` near `Z`
  (`CyclicCovering.IsShiftNilpotentNear`; a circle action near `Z`, when `Z` is a locally flat
  submanifold of codimension two).

Then, by Milnor's duality theorem for a space with a shift
(`AlgebraicTopology.MilnorShift.ShiftData.exists_pairing_singularCohomologyB`):

* `CyclicCovering.exists_pairing_and_subsingleton_singularCohomologyB_of_isShiftNilpotentNear`:
  for `q, q' ≥ 1` with `q + q' + 1 = n` the rational cohomology groups of `E` of degrees `q` and
  `q'` are in perfect duality, by a pairing invariant under `t`, and the rational cohomology of
  `E` of degree `n - 1 ≥ 1` vanishes;
* `CyclicCovering.associated_toLaurent_charpoly_of_isShiftNilpotentNear`: for such `q` and `q'`
  the characteristic polynomial of `t` on `H_q'(E; ℚ)` is that of `t` on `H_q(E; ℚ)` with the
  variable inverted, up to a unit of `ℚ[T;T⁻¹]`;
* `CyclicCovering.subsingleton_homology_rat_of_isShiftNilpotentNear`: `H_(n-1)(E; ℚ)` vanishes.
-/

open Set CategoryTheory AlgebraicTopology Polynomial LaurentPolynomial Submodule

namespace CyclicCovering

variable {M : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M] {Z : Set M}
  [ParacompactSpace ↥Zᶜ] {E : Type} [TopologicalSpace E] [AddAction ℤ E] [PathConnectedSpace E]
  {p : E → ↥Zᶜ} (hp : IsAddQuotientCoveringMap p ℤ) {n : ℕ} (f : E ≃ₜ E)
  (hf : ∀ x, f x = (1 : ℤ) +ᵥ x)
  {P : ∀ j q, j + q = n → singularCohomologyB ℚ E ℚ j →ₗ[ℚ]
    Subquotient (compactSupportCocycles (univ : Set E) q)
      (compactSupportCoboundaries univ q) →ₗ[ℚ] ℚ}
  (hPi : ∀ j q h, Function.Injective (P j q h)) (hPs : ∀ j q h, Function.Surjective (P j q h))
  (hPT : ∀ j q h x y, P j q h (singularCohomologyB.map ℚ ℚ j (f : C(E, E)) x)
    (compactSupportCohomologyMap q f y) = P j q h x y)
  {m : ℕ} (hgerm : IsShiftNilpotentNear hp (Subtype.val : ↥Zᶜ → M) Z m)

include f hf hPi hPs hPT hgerm in
/-- **Milnor duality for an infinite cyclic covering of a complement.**  Let `Z` be a subset of
a compact Hausdorff space `M` with paracompact complement and `p : E → Zᶜ` a quotient covering
map for an action of the integers on a path connected space `E`, with deck transformation `t`.
Suppose that `E` carries a duality `P` of dimension `n` invariant under `t`, that the rational
cohomology of `E` is finite dimensional, that `t - 1` is bijective on it in positive degrees, and
that a power of `t - 1` kills the homology of `E` near `Z`.  Then for `q, q' ≥ 1` with
`q + q' + 1 = n` there is a bilinear pairing of the rational cohomology groups of `E` of degrees
`q` and `q'`, non-degenerate on both sides and invariant under the pull-back along `t`; and the
rational cohomology of `E` of degree `n - 1 ≥ 1` vanishes. -/
theorem exists_pairing_and_subsingleton_singularCohomologyB_of_isShiftNilpotentNear
    (hfin : ∀ q, Module.Finite ℚ (singularCohomologyB ℚ E ℚ q))
    (hT : ∀ q, 1 ≤ q → Function.Bijective
      (singularCohomologyB.map ℚ ℚ q (deck hp 1) - 1 :
        Module.End ℚ (singularCohomologyB ℚ E ℚ q))) :
    (∀ q q' : ℕ, 1 ≤ q → 1 ≤ q' → q + q' + 1 = n →
      ∃ β : singularCohomologyB ℚ E ℚ q →ₗ[ℚ] singularCohomologyB ℚ E ℚ q' →ₗ[ℚ] ℚ,
        Function.Injective β ∧ Function.Injective β.flip ∧
        ∀ x y, β (singularCohomologyB.map ℚ ℚ q (deck hp 1) x)
          (singularCohomologyB.map ℚ ℚ q' (deck hp 1) y) = β x y) ∧
      ∀ q : ℕ, 1 ≤ q → q + 1 = n → Subsingleton (singularCohomologyB ℚ E ℚ q) := by
  obtain ⟨h, hh⟩ := exists_isHeight hp
  obtain rfl : f = (MilnorShift.ShiftData.ofCover hp hh).τ := Homeomorph.ext hf
  have hcoker := fun q (ψ : singularCochain E ℚ q) hψ =>
    hgerm.exists_mem_sub_mem_singularCoboundaries
      (C := (MilnorShift.ShiftData.ofCover hp hh).proper ℚ ℚ)
      (fun _ _ => MilnorShift.ShiftData.mem_proper_ofCover hp hh) q (ψ := ψ) hψ
  have hker := fun q (φ : singularCochain E ℚ q) hφ hφ' =>
    hgerm.pow_sub_one_mem_coboundariesOf
      (C := (MilnorShift.ShiftData.ofCover hp hh).proper ℚ ℚ)
      (fun _ _ => MilnorShift.ShiftData.mem_proper_ofCover hp hh) q (φ := φ) hφ hφ'
  exact ⟨fun q q' hq hq' hqn =>
    (MilnorShift.ShiftData.ofCover hp hh).exists_pairing_singularCohomologyB hPi hPs hPT
      (MilnorShift.ShiftData.bounded_ofCover hp hh) hfin hT hcoker hker hq hq' hqn,
    fun q hq hqn =>
      (MilnorShift.ShiftData.ofCover hp hh).subsingleton_singularCohomologyB hPs hPT
        (MilnorShift.ShiftData.bounded_ofCover hp hh) hfin hT hcoker hker
        (LinearMap.ext fun c => singularCohomologyB.map_zero_apply_of_pathConnected ℚ ℚ _ c)
        hq hqn⟩

variable [∀ q, Module.Finite ℚ (((singularHomologyFunctor (ModuleCat.{0} ℚ) q).obj
    (ModuleCat.of ℚ ℚ)).obj (TopCat.of E))]
  (hT : ∀ q, 1 ≤ q → Function.Bijective
    fun z : ((singularHomologyFunctor (ModuleCat.{0} ℚ) q).obj (ModuleCat.of ℚ ℚ)).obj
        (TopCat.of E) =>
      (((singularHomologyFunctor (ModuleCat.{0} ℚ) q).obj (ModuleCat.of ℚ ℚ)).map
        (TopCat.ofHom (deck hp 1))).hom z - z)

include f hf hPi hPs hPT hgerm hT in
/-- **The characteristic polynomials of the deck transformation on the homology of an infinite
cyclic covering of a complement.**  Let `Z` be a subset of a compact Hausdorff space `M` with
paracompact complement and `p : E → Zᶜ` a quotient covering map for an action of the integers on
a path connected space `E`, with deck transformation `t`.  Suppose that `E` carries a duality `P`
of dimension `n` invariant under `t`, that the rational homology of `E` is finite dimensional,
that `t - 1` is bijective on it in positive degrees, and that a power of `t - 1` kills the
homology of `E` near `Z`.  Then for `q, q' ≥ 1` with `q + q' + 1 = n` the characteristic
polynomial of `t` on the rational homology of degree `q'` is that of `t` on the rational homology
of degree `q` with the variable inverted, up to a unit of `ℚ[T;T⁻¹]`. -/
theorem associated_toLaurent_charpoly_of_isShiftNilpotentNear {q q' : ℕ} (hq : 1 ≤ q)
    (hq' : 1 ≤ q') (hqn : q + q' + 1 = n) :
    Associated
      (toLaurent (LinearMap.charpoly
        (((singularHomologyFunctor (ModuleCat.{0} ℚ) q').obj (ModuleCat.of ℚ ℚ)).map
          (TopCat.ofHom (deck hp 1))).hom))
      (invert (toLaurent (LinearMap.charpoly
        (((singularHomologyFunctor (ModuleCat.{0} ℚ) q).obj (ModuleCat.of ℚ ℚ)).map
          (TopCat.ofHom (deck hp 1))).hom))) := by
  obtain ⟨β, hβ, hβ', h⟩ :=
    (exists_pairing_and_subsingleton_singularCohomologyB_of_isShiftNilpotentNear hp f hf hPi hPs
      hPT hgerm (fun q => finite_singularCohomologyB_rat q)
      (fun q hq => bijective_singularCohomologyB_map_sub_one q _ (hT q hq))).1 q q' hq hq' hqn
  exact associated_toLaurent_charpoly_singularHomology_map (deck hp 1) q q' β hβ hβ' h

include f hf hPi hPs hPT hgerm hT in
/-- **The rational homology of degree `n - 1` of an infinite cyclic covering of a complement
vanishes**, under the hypotheses of
`CyclicCovering.associated_toLaurent_charpoly_of_isShiftNilpotentNear`. -/
theorem subsingleton_homology_rat_of_isShiftNilpotentNear {q : ℕ} (hq : 1 ≤ q)
    (hqn : q + 1 = n) :
    Subsingleton (((singularHomologyFunctor (ModuleCat.{0} ℚ) q).obj (ModuleCat.of ℚ ℚ)).obj
      (TopCat.of E)) :=
  haveI := (exists_pairing_and_subsingleton_singularCohomologyB_of_isShiftNilpotentNear hp f hf
    hPi hPs hPT hgerm (fun q => finite_singularCohomologyB_rat q)
    (fun q hq => bijective_singularCohomologyB_map_sub_one q _ (hT q hq))).2 q hq hqn
  subsingleton_singularHomology_rat q

end CyclicCovering
