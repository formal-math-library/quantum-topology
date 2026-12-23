/-
Bounding pairs with torsion twisted homology have vanishing Casson–Gordon signature.
-/
import Canon.Lemmas.CassonGordon.SliceExterior.RootCover
import Canon.Lemmas.CassonGordon.SliceExterior.TwistedVanishing
import Canon.Lemmas.CassonGordon.Twisted.BoundingPairForm
import Canon.Lemmas.Manifold.SignatureTorsion

/-!
# Bounding pairs with vanishing signature invariant

If the twisted homology of the manifold of a bounding pair is torsion in degrees one and two and
its integral two-cycles are torsion, the empty matrix is a twisted intersection matrix, the
signature is zero and so is the signature invariant.  This is so for a root cover of prime power
degree of a homology circle with the degree of the root as the second component of the cocycle.

## Main results

* `Knot.IsCassonGordonBoundingPair.isCassonGordonSignature_zero`.
* `Knot.IsCassonGordonBoundingPair.isCassonGordonSignature_zero_of_rootCover`.
-/

open scoped Manifold ContDiff LaurentPolynomial
open CategoryTheory Simplicial Opposite AlgebraicTopology Metric Function
open Knot.IsZeroSurgeryOfLift (chainClass)
open SingularHomology (integralH1)

noncomputable section

namespace Knot

namespace CassonGordon

/-- One nonzero scalar carries a finitely generated submodule into `B`, when each of its elements
is carried there by one. -/
theorem exists_forall_smul_mem_of_fg {R M : Type*} [CommRing R] [IsDomain R] [AddCommGroup M]
    [Module R M] {G B : Submodule R M} (hG : G.FG)
    (h : ∀ g ∈ G, ∃ s : R, s ≠ 0 ∧ s • g ∈ B) :
    ∃ ρ : R, ρ ≠ 0 ∧ ∀ c ∈ G ⊔ B, ρ • c ∈ B := by
  classical
  obtain ⟨t, rfl⟩ := hG
  choose s hs hsB using fun g : t => h g (Submodule.subset_span g.2)
  refine ⟨∏ g, s g, Finset.prod_ne_zero_iff.2 fun g _ => hs g, fun c hc => ?_⟩
  have hle : Submodule.span R (t : Set M) ⊔ B ≤ B.comap (LinearMap.lsmul R M (∏ g, s g)) := by
    refine sup_le (Submodule.span_le.2 fun g hg => ?_) fun b hb => B.smul_mem _ hb
    rw [SetLike.mem_coe, Submodule.mem_comap, LinearMap.lsmul_apply,
      ← Finset.prod_erase_mul _ _ (Finset.mem_univ (⟨g, hg⟩ : t)), mul_smul]
    exact B.smul_mem _ (hsB ⟨g, hg⟩)
  exact hle hc

end CassonGordon

open _root_.Knot.CassonGordon IsCassonGordonSignature

namespace IsCassonGordonBoundingPair

variable {n m : ℕ} {M : Type}
  [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
  {K : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}
  {o : Manifold.Orientation (𝓡 3) M} {p : M → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1}
  (hc : IsSmoothCyclicBranchedCover n K o p)
  {χ : integralH1 M →+ ZMod m}
  {W : Type} [TopologicalSpace W] [ChartedSpace (EuclideanHalfSpace 4) W]
  [IsManifold (𝓡∂ 4) ∞ W] {oW : Manifold.Orientation (𝓡∂ 4) W} {r : ℕ} {z : singularChain W 4}
  {a : singularCochain W (ZMod m × ℤ) 1} (h : IsCassonGordonBoundingPair K o p χ oW r z a)
include hc h

/-- **A bounding pair with torsion twisted homology and torsion two-cycles gives the signature
invariant zero.** -/
theorem isCassonGordonSignature_zero (hn : IsPrimePow n) (hm : IsPrimePow m)
    (h₁ : ∃ ρ : ℂ[T;T⁻¹], ρ ≠ 0 ∧ ∀ c : (TopCat.toSSet.obj (TopCat.of W)) _⦋1⦌ →₀ ℂ[T;T⁻¹],
      twistedBoundary (multiplier a) 1 c = 0 →
        ρ • c ∈ LinearMap.range (twistedBoundary (multiplier a) 2))
    (h₂ : ∃ ρ : ℂ[T;T⁻¹], ρ ≠ 0 ∧ ∀ c : (TopCat.toSSet.obj (TopCat.of W)) _⦋2⦌ →₀ ℂ[T;T⁻¹],
      twistedBoundary (multiplier a) 2 c = 0 →
        ρ • c ∈ LinearMap.range (twistedBoundary (multiplier a) 3))
    (htors : ∀ c : singularChain W 2, singularChainBoundary W 2 c = 0 →
      ∃ (j : ℤ) (B : singularChain W 3), j ≠ 0 ∧ singularChainBoundary W 3 B = j • c)
    (ζ₀ : Circle) : IsCassonGordonSignature K o p χ ζ₀ 0 := by
  obtain ⟨hm0, -, hT, hK, ha, N, _, _, _, oN, f, μ, d, g, zN, b, -, -, -, -, -, hz, -⟩ := id h
  have : NeZero m := ⟨hm0.ne'⟩
  have : IsManifold (𝓡∂ 4) 1 W := IsManifold.of_le (n := ∞) (by simp)
  set S := (𝓡∂ 4).boundary W
  have : CompactSpace S :=
    isCompact_iff_compactSpace.1 (((𝓡∂ 4).isClosed_boundary (n := 1) one_ne_zero).isCompact)
  have haS : (fun e => a (singularSimplexMap 1 (subsetInclusion S) e)) ∈
      singularCocyclesB ℤ S (ZMod m × ℤ) 1 :=
    (singularCocycleMap ℤ (ZMod m × ℤ) 1 (subsetInclusion S) ⟨a, ha⟩).2
  have hS : ∀ i ≤ 1, ∃ ρ : ℂ[T;T⁻¹], ρ ≠ 0 ∧
      ∀ c : (TopCat.toSSet.obj (TopCat.of S)) _⦋i⦌ →₀ ℂ[T;T⁻¹],
      twistedBoundary (multiplier fun e => a (singularSimplexMap 1 (subsetInclusion S) e)) i c = 0 →
        ρ • c ∈ LinearMap.range (twistedBoundary
          (multiplier fun e => a (singularSimplexMap 1 (subsetInclusion S) e)) (i + 1)) :=
    fun i hi => by
      obtain ⟨G, hG, hGker, hle⟩ :=
        exists_fg_twisted_cycles convexModel_boundary_halfSpace haS i
      obtain ⟨ρ, hρ, hρc⟩ := exists_forall_smul_mem_of_fg hG fun g hg =>
        exists_smul_mem_range_boundary hn hm hc h hi (hGker hg)
      exact ⟨ρ, hρ, fun c hc' => hρc c (hle hc')⟩
  obtain ⟨ρ₀, hρ₀, hS₀⟩ := hS 0 zero_le_one
  have hmatrix : IsTwistedIntersectionMatrix oW a z (0 : Matrix (Fin 0) (Fin 0) ℂ[T;T⁻¹]) :=
    ⟨hT, hK, hz, isBasisMatrix_zero_of_torsion (convexModel_manifold (𝓡∂ 4)) ha h₁ h₂
      ⟨ρ₀, hρ₀, fun c => hS₀ c rfl⟩ (hS 1 le_rfl) z⟩
  have hsig : ∀ B : Matrix (Fin 0) (Fin 0) ℂ, hermitianSignature B = 0 := fun B => by
    simp [hermitianSignature, Matrix.charpoly]
  refine ⟨W, _, _, ‹_›, oW, r, z, a, 0, 0, 0, h, hmatrix,
    Manifold.isSignature_zero_of_torsion_cycles hz htors, 0,
    ⟨_, 0, 0, Circle.exp_arg ζ₀, Filter.Eventually.of_forall fun _ => hsig _,
      Filter.Eventually.of_forall fun _ => hsig _, by simp⟩, by simp⟩

/-- **A bounding pair whose manifold is a root cover of a homology circle gives the signature
invariant zero.** -/
theorem isCassonGordonSignature_zero_of_rootCover (hn : IsPrimePow n) (hm : IsPrimePow m)
    {X : Type} [TopologicalSpace X] [T2Space X] [CompactSpace X] [PathConnectedSpace X]
    {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (hX : ∀ x : X, ∃ (C : Set V), Convex ℝ C ∧ ∃ Φ : OpenPartialHomeomorph X C, x ∈ Φ.source)
    {u : C(X, Circle)} (hu : Bijective (integralH1.map u))
    (hX₂ : ∀ k, 2 ≤ k → Subsingleton (((singularHomologyFunctor (ModuleCat.{0} ℤ) k).obj
      (ModuleCat.of ℤ ℤ)).obj (TopCat.of X)))
    {q : C(W, X)} {v : C(W, Circle)} (hv : ∀ w, v w ^ n = u (q w))
    (hW : Bijective fun w => (⟨(q w, v w), hv w⟩ : {y : X × Circle // y.2 ^ n = u y.1}))
    (d₀ : integralH1 Circle ≃+ ℤ)
    (had : ∀ c : singularChain W 1, singularChainBoundary W 1 c = 0 →
      (Finsupp.linearCombination ℤ a c).2 = d₀ (integralH1.map v (chainClass c)))
    (ζ₀ : Circle) : IsCassonGordonSignature K o p χ ζ₀ 0 := by
  obtain ⟨hm0, -, hT, hK, ha, -⟩ := id h
  have : NeZero m := ⟨hm0.ne'⟩
  have : NeZero n := ⟨hn.ne_zero⟩
  obtain ⟨l, α, hl, -, hlm⟩ := (isPrimePow_nat_iff m).1 hm
  obtain ⟨l', e, hl', -, hle⟩ := (isPrimePow_nat_iff n).1 hn
  exact h.isCassonGordonSignature_zero hc hn hm
    (exists_smul_mem_range_twistedBoundary_of_rootCover hX hu hX₂ hv hW ha d₀ had hl hlm.symm 0)
    (exists_smul_mem_range_twistedBoundary_of_rootCover hX hu hX₂ hv hW ha d₀ had hl hlm.symm 1)
    (fun c hc' => exists_zsmul_eq_boundary_of_rootCover hX hu hX₂ hv hW hl' hle.symm hc') ζ₀

end IsCassonGordonBoundingPair

end Knot
