/-
The invariant of a pair exists, is unique and depends on the class of the 4-manifold only.
-/
import Canon.Bridge.Proofs.Manifold.FundamentalCycleRelUnique
import Canon.Bridge.Proofs.ReshetikhinTuraev.TorusBundleInvariant
import Canon.Lemmas.Bordism.SignatureInvariance
import Canon.Lemmas.Manifold.Orientation.OpensTop
import Canon.Lemmas.Manifold.SignatureDiffeomorph
import Canon.ReshetikhinTuraev.PairInvariant

/-!
# The invariant of a pair `(M, [W])`

A compact oriented 4-manifold has exactly one signature, so a closed oriented 3-manifold `M` with
a compact oriented 4-manifold `W` that it bounds has exactly one invariant for every modular
category over `ℂ` and every square root of its dimension.  The invariant depends on `W` only
through its class: if the closed manifold `W ∪ -W'` bounds, the pairs `(M, W)` and `(M, W')`
have the same invariant.

## Main results

* `Checks.ReshetikhinTuraev.existsUnique_isSignature`
* `Checks.ReshetikhinTuraev.existsUnique_isPairInvariant`
* `Checks.ReshetikhinTuraev.isPairInvariant_iff_of_isCobordant`
-/

open CategoryTheory MonoidalCategory AlgebraicTopology Manifold
open scoped Manifold ContDiff

noncomputable section

namespace Checks.ReshetikhinTuraev

section Signature

variable {W : Type} [TopologicalSpace W] [T2Space W] [CompactSpace W]
  [ChartedSpace (EuclideanHalfSpace 4) W] [IsManifold (𝓡∂ 4) 1 W]

/-- A compact oriented 4-manifold, with or without boundary, has exactly one signature. -/
theorem existsUnique_isSignature (o : Manifold.Orientation (𝓡∂ 4) W) :
    ∃! s : ℤ, IsSignature 1 o s := by
  have := secondCountableTopology_of_halfSpace (M := W) 4
  obtain ⟨z, hz⟩ := exists_isFundamentalCycle_halfSpace (m := 2) o
  obtain ⟨s, hs⟩ := exists_isSignature_of_isFundamentalCycle (k := 1) hz
  refine ⟨s, hs, fun s' hs' => ?_⟩
  obtain ⟨μ, Q, hμ, hQ, rfl⟩ := isSignature_iff_exists_sigPos_sub_sigNeg.1 hs
  obtain ⟨μ', Q', hμ', hQ', rfl⟩ := isSignature_iff_exists_sigPos_sub_sigNeg.1 hs'
  obtain ⟨v, hv, w, hw⟩ := IsFundamentalCycle.exists_boundary_eq_sub_sub_halfSpace (m := 2) hμ' hμ
  have hQQ : Q' = Q := by
    ext x
    obtain ⟨φ, rfl⟩ := Submodule.Quotient.mk_surjective _ x
    have hφ : singularCoboundary ℝ W ℝ (2 * 1 + 2 * 1)
        (cochainCup (LinearMap.mul ℝ ℝ) (2 * 1) (2 * 1) φ.1 φ.1) = 0 :=
      mem_singularCocycles.1 (cochainCup_mem_singularCocycles (LinearMap.mul ℝ ℝ) φ.2.2 φ.2.2)
    have h1 : Finsupp.linearCombination ℤ
        (cochainCup (LinearMap.mul ℝ ℝ) (2 * 1) (2 * 1) φ.1 φ.1)
        (singularChainBoundary W (2 * 1 + 2 * 1 + 1) w) = 0 := by
      rw [IntersectionForm.linearCombination_singularChainBoundary_real, hφ,
        Finsupp.linearCombination_zero, LinearMap.zero_apply]
    have h2 : Finsupp.linearCombination ℤ
        (cochainCup (LinearMap.mul ℝ ℝ) (2 * 1) (2 * 1) φ.1 φ.1) v = 0 :=
      IntersectionForm.linearCombination_eq_zero_of_mem_singularChainsIn (fun σ hσ => by
        rw [cochainCup_apply, IntersectionForm.apply_eq_zero_of_mem_relativeCochains φ.2.1 _
          fun s => by
            rw [IntersectionForm.toMap_map]
            exact hσ _, map_zero, LinearMap.zero_apply]) hv
    have h3 : singularChainBoundary W (2 * 1 + 2 * 1 + 1) w = μ' - μ - v := hw
    rw [h3, map_sub, map_sub, h2, sub_zero, sub_eq_zero] at h1
    rw [hQ, hQ', h1]
  rw [hQQ]

end Signature

variable {C : Type*} [Category C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
  [BraidedCategory C] [RightRigidCategory C] {θ : 𝟭 C ≅ 𝟭 C} {D : ℂ}

/-- **The invariant of a pair exists and is unique**: a closed oriented 3-manifold with a compact
oriented 4-manifold that it bounds has exactly one invariant, for every modular category over the
complex numbers and every square root of its dimension. -/
theorem existsUnique_isPairInvariant (hmod : TensorCat.IsModular ℂ θ)
    (hD : D ^ 2 = TensorCat.premodularDim ℂ θ) (M : BordismB.ClosedOrientedManifold 3)
    {W : Type} [TopologicalSpace W] [T2Space W] [CompactSpace W]
    [ChartedSpace (EuclideanHalfSpace 4) W] [IsManifold (𝓡∂ 4) 1 W]
    {oW : Manifold.Orientation (𝓡∂ 4) W} {j : M.carrier → W} (hj : M.orientation.IsBoundary j oW) :
    ∃! z : ℂ, ReshetikhinTuraev.IsPairInvariant ℂ θ D M.orientation j oW z := by
  obtain ⟨τ, hτ, hτu⟩ := ReshetikhinTuraev.existsUnique_isInvariant hmod hD M
  obtain ⟨s, hs, hsu⟩ := existsUnique_isSignature oW
  have := hmod.2.1
  refine ⟨_, ⟨hj, s, τ, Fintype.ofFinite _, hs, hτ, rfl⟩, ?_⟩
  rintro _ ⟨-, s', τ', i, hs', hτ', rfl⟩
  obtain rfl := hsu s' hs'
  obtain rfl := hτu τ' hτ'
  congr!

/-- **The invariant of a pair depends on the class of the 4-manifold only.**  Let two compact
oriented 4-manifolds with the same boundary be given, and let the closed 4-manifold made of the
first and of the second with the opposite orientation bound, component by component.  Then a
scalar is the invariant of the pair of the 3-manifold and the first if and only if it is that of
the pair with the second. -/
theorem isPairInvariant_iff_of_isCobordant {k : Type*} [Field k] {C : Type*} [Category C]
    [MonoidalCategory C] [BraidedCategory C] [RightRigidCategory C] [Preadditive C] [Linear k C]
    (θ : 𝟭 C ≅ 𝟭 C) (D : k) (M : BordismB.ClosedOrientedManifold 3)
    {W W' : BordismB.Bounding (𝓡 3) M.carrier M.orientation} (h : W.IsCobordant W' id)
    {j : M.carrier → W.carrier} {j' : M.carrier → W'.carrier}
    (hj : M.orientation.IsBoundary j W.orientation)
    (hj' : M.orientation.IsBoundary j' W'.orientation) (z : k) :
    ReshetikhinTuraev.IsPairInvariant k θ D M.orientation j W.orientation z ↔
      ReshetikhinTuraev.IsPairInvariant k θ D M.orientation j' W'.orientation z := by
  have hs (s : ℤ) : IsSignature 1 W.orientation s ↔ IsSignature 1 W'.orientation s := by
    have h1 := BordismB.Bounding.IsCobordant.isSignature_iff (U := ⊤) (U' := ⊤)
      finrank_euclideanSpace_fin (Homeomorph.refl M.carrier) h isClosed_univ isClosed_univ
      (fun _ => ⟨fun _ => trivial, fun _ => trivial⟩) (s := s)
    refine ⟨fun hs => ?_, fun hs => ?_⟩
    · exact (h1.1 (hs.map_diffeomorph _ W.orientation.preserves_diffeomorphOpensTop rfl)
        ).map_diffeomorph _ W'.orientation.preserves_diffeomorphOpensTop.diffeomorph_symm rfl
    · exact (h1.2 (hs.map_diffeomorph _ W'.orientation.preserves_diffeomorphOpensTop rfl)
        ).map_diffeomorph _ W.orientation.preserves_diffeomorphOpensTop.diffeomorph_symm rfl
  simp only [ReshetikhinTuraev.IsPairInvariant, hj, hj', hs]

end Checks.ReshetikhinTuraev
