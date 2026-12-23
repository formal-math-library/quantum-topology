/-
Milnor duality for an infinite cyclic covering of the complement of a locally flat sphere of
codimension two.
-/
import Canon.Lemmas.CyclicCover.GermSphere
import Canon.Lemmas.CyclicCover.OrientedDuality
import Canon.Lemmas.FoxMilnor.CoverChart

/-!
# Milnor duality for the infinite cyclic covering of a sphere complement

Let `Z` be the image of an injective continuous map `γ` from the standard `k`-sphere to the
standard `(k + 2)`-sphere, with a flat chart at each of its points, and let `p : E → Zᶜ` be a
quotient covering map for an action of the integers on a path connected space `E`, with deck
transformation `t : y ↦ 1 +ᵥ y`.

* `CyclicCovering.exists_finite_and_associated_charpoly_compl_range_sphere`: for `q, q' ≥ 1` with
  `q + q' + 1 = k + 2` the rational homology groups of `E` of degrees `q` and `q'` are finite
  dimensional, and the characteristic polynomial of `t` on `H_q'(E; ℚ)` is that of `t` on
  `H_q(E; ℚ)` with the variable inverted, up to a unit of `ℚ[T;T⁻¹]`.
* `CyclicCovering.subsingleton_homology_rat_compl_range_sphere`: `H_(k+1)(E; ℚ)` vanishes.

These are the instances of Milnor duality for an infinite cyclic covering of the complement of a
locally flat closed subset whose complement is an oriented homology circle
(`Canon.Lemmas.CyclicCover.OrientedDuality`):

* the complement of `Z` is oriented by the stereographic projection from a point of `Z`
  (`FoxMilnor.complChart`), an open embedding into `ℝ^(k+2)`;
* the complement of `Z` has the homology of a circle
  (`SingularHomology.nonempty_singularHomology_compl_range_sphere_linearEquiv`,
  `SingularHomology.subsingleton_singularHomology_compl_range_sphere`);
* a power of `t - 1` kills the homology of `E` near `Z`, by the circle action near `Z`
  (`CyclicCovering.exists_isShiftNilpotentNear_range`).
-/

open Set Metric CategoryTheory AlgebraicTopology Polynomial LaurentPolynomial

namespace CyclicCovering

variable {k : ℕ} {E : Type} [TopologicalSpace E] [AddAction ℤ E] [PathConnectedSpace E]
  {γ : C(sphere (0 : EuclideanSpace ℝ (Fin (k + 1))) 1,
    sphere (0 : EuclideanSpace ℝ (Fin (k + 2 + 1))) 1)}
  {p : E → ↥(range γ)ᶜ}

/-- The inputs of Milnor duality for the complement of the image `Z` of an injective continuous
map from the standard `k`-sphere to the standard `(k + 2)`-sphere: the `(k + 2)`-sphere has
charts with values in `ℝ^(k+2)`, the complement of `Z` carries an orientation, its first integral
homology is infinite cyclic, and its rational homology vanishes in the degrees `≥ 2`. -/
theorem exists_isOrientation_compl_range_sphere (hγ : Function.Injective γ) :
    (∀ x : sphere (0 : EuclideanSpace ℝ (Fin (k + 2 + 1))) 1,
      ∃ Φ : OpenPartialHomeomorph (sphere (0 : EuclideanSpace ℝ (Fin (k + 2 + 1))) 1)
        (EuclideanSpace ℝ (Fin (k + 2))), x ∈ Φ.source) ∧
    (∃ O : singularChain ↥(range γ)ᶜ (k + 2) → ↥(range γ)ᶜ → Prop, IsOrientation O) ∧
    Nonempty ((((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj (ModuleCat.of ℤ ℤ)).obj
      (TopCat.of ↥(range γ)ᶜ)) ≃+ ℤ) ∧
    ∀ i, 2 ≤ i → Subsingleton (((singularHomologyFunctor (ModuleCat.{0} ℚ) i).obj
      (ModuleCat.of ℚ ℚ)).obj (TopCat.of ↥(range γ)ᶜ)) := by
  obtain ⟨x₀⟩ : Nonempty (sphere (0 : EuclideanSpace ℝ (Fin (k + 1))) 1) :=
    (NormedSpace.sphere_nonempty.2 zero_le_one).to_subtype
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin (k + 2 + 1))) = k + 2 + 1) :=
    ⟨finrank_euclideanSpace_fin⟩
  obtain ⟨l⟩ := SingularHomology.nonempty_singularHomology_compl_range_sphere_linearEquiv
    (ModuleCat.of ℤ ℤ) (Homeomorph.refl _) γ hγ (i := 1) one_ne_zero (by omega)
  exact ⟨fun x => ⟨chartAt (EuclideanSpace ℝ (Fin (k + 2))) x, mem_chart_source _ x⟩,
    ⟨_, isOrientation_of_isLocalHomeomorph (FoxMilnor.isOpenEmbedding_complChart
      (isCompact_range γ.continuous).isClosed (mem_range_self x₀)).isLocalHomeomorph⟩,
    ⟨l.toAddEquiv⟩, fun i hi =>
      SingularHomology.subsingleton_singularHomology_compl_range_sphere (ModuleCat.of ℚ ℚ)
        (Homeomorph.refl _) γ hγ (i := i) (by omega) (by omega)⟩

/-- **The characteristic polynomials of the deck transformation on the homology of an infinite
cyclic covering of the complement of a locally flat sphere of codimension two.**  Let `Z` be the
image of an injective continuous map from the standard `k`-sphere to the standard
`(k + 2)`-sphere, with a flat chart at each of its points, and `p : E → Zᶜ` a quotient covering
map for an action of the integers on a path connected space `E`, with deck transformation `t`.
Then for `q, q' ≥ 1` with `q + q' + 1 = k + 2` the rational homology groups of `E` of degrees `q`
and `q'` are finite dimensional, and the characteristic polynomial of `t` on the homology of
degree `q'` is that of `t` on the homology of degree `q` with the variable inverted, up to a unit
of `ℚ[T;T⁻¹]`. -/
theorem exists_finite_and_associated_charpoly_compl_range_sphere (hγ : Function.Injective γ)
    (hflat : ∀ x ∈ range γ, TopManifold.HasFlatChartAt (k + 2) k (range γ) x)
    (hp : IsAddQuotientCoveringMap p ℤ) {q q' : ℕ} (hq : 1 ≤ q) (hq' : 1 ≤ q')
    (hqk : q + q' + 1 = k + 2) :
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
  obtain ⟨hM, ⟨O, hO⟩, h₁, h₂⟩ := exists_isOrientation_compl_range_sphere hγ
  obtain ⟨m, hm⟩ := exists_isShiftNilpotentNear_range (Homeomorph.refl _) γ hγ hflat hp
  exact exists_finite_and_associated_charpoly_of_hasFlatChartAt hM
    (isCompact_range γ.continuous).isClosed hflat (by omega) hO h₁ h₂ hp hm hq hq' hqk

/-- **The rational homology of degree `k + 1` of an infinite cyclic covering of the complement
of a locally flat `k`-sphere in the `(k + 2)`-sphere vanishes.**  Let `Z` be the image of an
injective continuous map from the standard `k`-sphere to the standard `(k + 2)`-sphere, with a
flat chart at each of its points, and `p : E → Zᶜ` a quotient covering map for an action of the
integers on a path connected space `E`.  Then the rational homology of `E` of degree `k + 1`
vanishes. -/
theorem subsingleton_homology_rat_compl_range_sphere (hγ : Function.Injective γ)
    (hflat : ∀ x ∈ range γ, TopManifold.HasFlatChartAt (k + 2) k (range γ) x)
    (hp : IsAddQuotientCoveringMap p ℤ) :
    Subsingleton (((singularHomologyFunctor (ModuleCat.{0} ℚ) (k + 1)).obj
      (ModuleCat.of ℚ ℚ)).obj (TopCat.of E)) := by
  obtain ⟨hM, ⟨O, hO⟩, h₁, h₂⟩ := exists_isOrientation_compl_range_sphere hγ
  obtain ⟨m, hm⟩ := exists_isShiftNilpotentNear_range (Homeomorph.refl _) γ hγ hflat hp
  exact subsingleton_homology_rat_of_hasFlatChartAt hM (isCompact_range γ.continuous).isClosed
    hflat hO h₁ h₂ hp hm (by omega) rfl

end CyclicCovering
