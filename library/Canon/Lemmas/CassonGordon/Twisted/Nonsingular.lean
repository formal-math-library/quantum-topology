/-
Twisted intersection matrices are nonsingular.
-/
import Canon.Lemmas.CassonGordon.Twisted.RootsOfUnity
import Canon.Lemmas.Knot.IntersectionMatrixBasis
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv

/-!
# Nonsingularity of twisted intersection matrices

Let `(X, S)` be a compact pair with collar and push off `S`, the complement of `S` an oriented
manifold with fundamental chains given by `z`, and let the twisted homology of `S` in degrees at
most one be torsion.  At a generic root of unity the values of a basis are a basis of the twisted
relative cohomology and their intersection numbers are nondegenerate, so the determinant of a
twisted intersection matrix is not zero.

## Main results

* `Knot.CassonGordon.exists_forall_root_nondegenerate`: nondegeneracy at generic roots of unity.
* `Knot.CassonGordon.det_ne_zero_of_torsion`.
-/

open CategoryTheory Simplicial Opposite AlgebraicTopology SingularSimplex
open scoped LaurentPolynomial

noncomputable section

namespace Knot.CassonGordon

open IsTwistedIntersectionMatrix (twistedCocycles twistedCoboundaries twistedPairing)

variable {X : Type} [TopologicalSpace X] [T2Space X] [CompactSpace X] {m : ℕ} [NeZero m]
  {a : singularCochain X (ZMod m × ℤ) 1} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  (hX : ∀ x : X, ∃ (C : Set F), Convex ℝ C ∧ ∃ Φ : OpenPartialHomeomorph X C, x ∈ Φ.source)
  {S : Set X} [CompactSpace S]
  (hS : ∀ x : S, ∃ (C : Set F), Convex ℝ C ∧ ∃ Φ : OpenPartialHomeomorph S C, x ∈ Φ.source)
  {N : Set X} (hSN : S ⊆ N) (H : C(unitInterval × N, N)) (h0 : ∀ x, H (0, x) = x)
  (h1 : ∀ x, (H (1, x) : X) ∈ S) (hfix : ∀ t (x : N), (x : X) ∈ S → H (t, x) = x)
  (P : C(unitInterval × X, X)) (hP0 : ∀ x, P (0, x) = x) (hP1 : ∀ x, P (1, x) ∉ S)
  {O : singularChain (Sᶜ : Set X) 4 → (Sᶜ : Set X) → Prop} (hO : IsOrientation O)
  {z : singularChain X 4} (hzS : singularChainBoundary X 4 z ∈ singularChainsIn X S 3)
  (hz : ∀ K : Set (Sᶜ : Set X), IsCompact K → ∃ c, IsOrientedFundamentalChain O K c ∧
    HomologousRel (Subtype.val '' K)ᶜ z (singularChainPush 4 (subsetInclusion Sᶜ) c))
  (htor : ∀ n ≤ 1, ∀ c ∈ LinearMap.ker
    (twistedBoundary (multiplier fun e => a (singularSimplexMap 1 (subsetInclusion S) e)) n),
    ∃ s : ℂ[T;T⁻¹], s ≠ 0 ∧ s • c ∈ LinearMap.range
      (twistedBoundary (multiplier fun e => a (singularSimplexMap 1 (subsetInclusion S) e)) (n + 1)))
include hX hS hSN h0 h1 hfix hP0 hP1 hO hzS hz htor

omit [CompactSpace X] in
/-- **Nondegeneracy at generic roots of unity.**  Away from finitely many points a twisted
relative cocycle at a root of unity that is orthogonal to all is a relative coboundary. -/
theorem exists_forall_root_nondegenerate (ha : a ∈ singularCocyclesB ℤ X (ZMod m × ℤ) 1) :
    ∃ s : ℂ[T;T⁻¹], s ≠ 0 ∧ ∀ (N₀ : ℕ) [NeZero N₀], evalUnit (rootUnit N₀) s ≠ 0 →
      ∀ φ ∈ relativeTwistedCocycles (evalMultiplier a (rootUnit N₀)) S 2,
        (∀ ψ ∈ relativeTwistedCocycles (evalMultiplier a (rootUnit N₀)) S 2,
          twistedCupValue (evalMultiplier a (rootUnit N₀)) z φ ψ = 0) →
        φ ∈ relativeTwistedCoboundaries (evalMultiplier a (rootUnit N₀)) S 1 := by
  classical
  have haS : (fun e => a (singularSimplexMap 1 (subsetInclusion S) e)) ∈
      singularCocyclesB ℤ S (ZMod m × ℤ) 1 :=
    (singularCocycleMap ℤ (ZMod m × ℤ) 1 (subsetInclusion S) ⟨a, ha⟩).2
  obtain ⟨s, hs, hvan⟩ := exists_forall_twistedDifferential_eq hS haS htor
  refine ⟨s, hs, fun N₀ _ hN φ hφ hpair => ?_⟩
  have hred : reduceCocycle N₀ a ∈ singularCocyclesB ℤ X (ZMod m × ZMod N₀) 1 :=
    comp_mem_singularCocycles ha ((AddMonoidHom.fst _ _).prod
      ((Int.castAddHom (ZMod N₀)).comp (AddMonoidHom.snd _ _)))
  have := locallyPathConnectedSpace_of_convexModel hX
  obtain ⟨E, _, _, p, b, hq, hp, -⟩ := exists_isCocycleCover hred (exists_primitive_near hX hred)
  have hc : IsCoveringMap p := hq.toMultiplicative.isCoveringMap
  have : T2Space E := hc.t2Space
  rw [evalMultiplier_rootUnit] at hφ hpair ⊢
  refine hp.mem_relativeTwistedCoboundaries_of_forall_twistedCupValue _ hc
    (isCompact_iff_compactSpace.2 ‹_›).isClosed hSN H h0 h1 hfix P hP0 hP1 hO hzS hz
    (fun ν hν => ?_) hφ hpair
  have h := hvan (rootUnit N₀) hN ν
  have hmul : evalMultiplier (fun e => a (singularSimplexMap 1 (subsetInclusion S) e))
      (rootUnit N₀) = fun e => charMultiplier (rootCharacter m N₀) (reduceCocycle N₀ a)
        (singularSimplexMap 1 (subsetInclusion S) e) := evalMultiplier_rootUnit N₀ _
  rw [hmul] at h
  exact h hν

/-- **A twisted intersection matrix is nonsingular** when the twisted homology of the boundary in
degrees at most one is torsion. -/
theorem det_ne_zero_of_torsion {k : ℕ} {A : Matrix (Fin k) (Fin k) ℂ[T;T⁻¹]}
    (hA : IsTwistedIntersectionMatrix.IsBasisMatrix S a z A) : A.det ≠ 0 := by
  classical
  obtain ⟨-, ha, φ, hφ, hAφ, hspan, hind⟩ := hA
  obtain ⟨s₁, hs₁, hbasis⟩ := exists_specialisation hX ha hS hφ hspan hind
  obtain ⟨s₂, hs₂, hnon⟩ := exists_forall_root_nondegenerate hX hS hSN H h0 h1 hfix P hP0 hP1 hO
    hzS hz htor ha
  obtain ⟨M, hM⟩ := exists_evalUnit_root_ne_zero (mul_ne_zero hs₁ hs₂)
  rw [map_mul, mul_ne_zero_iff] at hM
  intro hdet
  set ζ := rootUnit (M + 1)
  obtain ⟨hind', hspan'⟩ := hbasis ζ hM.1
  obtain ⟨c, hc0, hcA⟩ := Matrix.exists_vecMul_eq_zero_iff.2
    (show (A.map (evalUnit ζ)).det = 0 by rw [← RingHom.mapMatrix_apply, ← RingHom.map_det, hdet,
      map_zero])
  set Φ := ∑ i, LaurentPolynomial.C (c i) • φ i with hΦ
  have hev : evalCochain ζ Φ = ∑ i, c i • evalCochain ζ (φ i) := funext fun σ => by
    simp [hΦ, evalCochain, Finset.sum_apply, map_sum]
  have hφP : ∀ i, φ i ∈ relativeTwistedCocycles (multiplier a) S 2 := fun i =>
    ⟨restrictCochain_eq_zero_iff.2 (hφ i).1,
      (twistedDifferential_monomial a (φ i)).trans (hφ i).2⟩
  have hφe : ∀ i, evalCochain ζ (φ i) ∈ relativeTwistedCocycles (evalMultiplier a ζ) S 2 :=
    fun i => ⟨funext fun τ => (congrArg (evalUnit ζ) (congrFun (hφP i).1 τ)).trans (map_zero _),
      (twistedDifferential_map (evalUnit ζ) _ _ (φ i)).trans (funext fun σ => by
        rw [show twistedDifferential (multiplier a) 2 (φ i) = 0 from (hφP i).2, Pi.zero_apply,
          map_zero]
        rfl)⟩
  have hΦc : Φ ∈ IsTwistedIntersectionMatrix.cocyclesModule S a :=
    Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (hφ i)
  refine hc0 (hind' c (hnon (M + 1) hM.2 _ (Submodule.sum_mem _ fun i _ =>
    Submodule.smul_mem _ _ (hφe i)) fun ψ hψ => ?_))
  obtain ⟨d, η, hη, he⟩ := hspan' ψ hψ
  set Ψ := ∑ j, LaurentPolynomial.C (d j) • φ j
  set η' : singularCochain X ℂ[T;T⁻¹] 1 := fun σ => LaurentPolynomial.C (η σ)
  have hη'c : evalCochain ζ η' = η := funext fun σ => evalUnit_C ζ _
  have hψe : evalCochain ζ (Ψ + IsTwistedIntersectionMatrix.twistedCoboundary a η') = ψ := by
    funext σ
    have h := congrFun (twistedDifferential_map (evalUnit ζ) (multiplier a) 1 η') σ
    rw [show (fun σ => evalUnit ζ (η' σ)) = η from hη'c, twistedDifferential_monomial, he] at h
    simp only [Pi.sub_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, evalCochain] at h
    simp only [evalCochain, Ψ, Pi.add_apply, map_add, Finset.sum_apply, map_sum, Pi.smul_apply,
      smul_eq_mul, map_mul, evalUnit_C, ← h]
    ring
  rw [← hev, ← hψe, ← evalUnit_twistedPairing]
  have h2 := IsTwistedIntersectionMatrix.twistedPairing_sum_right (a := a) (z := z) Finset.univ
    (fun _ : Fin 2 => (1 : ℂ[T;T⁻¹])) Φ ![Ψ, IsTwistedIntersectionMatrix.twistedCoboundary a η']
  simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, one_smul,
    ← IsTwistedIntersectionMatrix.conjugateHom_apply, map_one, one_mul] at h2
  rw [h2, IsTwistedIntersectionMatrix.twistedPairing_twistedCoboundary_right ha hzS hΦc.1 hΦc.2,
    add_zero, IsTwistedIntersectionMatrix.twistedPairing_sum_left]
  simp only [Ψ, IsTwistedIntersectionMatrix.twistedPairing_sum_right, ← hAφ, map_sum, map_mul,
    evalUnit_C, IsTwistedIntersectionMatrix.conjugate_C, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun j _ => ?_
  calc ∑ i, c i * ((starRingEnd ℂ) (d j) * evalUnit ζ (A i j))
      = (starRingEnd ℂ) (d j) * Matrix.vecMul c (A.map (evalUnit ζ)) j := by
        simp only [Matrix.vecMul, dotProduct, Matrix.map_apply, Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ => by ring
    _ = 0 := by rw [hcA, Pi.zero_apply, mul_zero]

end Knot.CassonGordon
