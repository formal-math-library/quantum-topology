/-
The twisted intersection form of a bounding pair.
-/
import Canon.Lemmas.CassonGordon.Acyclicity.Acyclic
import Canon.Lemmas.CassonGordon.RationalSphere.Basic
import Canon.Lemmas.CassonGordon.Twisted.BoundaryModel
import Canon.Lemmas.CassonGordon.Twisted.CollarPush
import Canon.Lemmas.CassonGordon.Twisted.Components
import Canon.Lemmas.CassonGordon.Twisted.InteriorChain
import Canon.Lemmas.CassonGordon.Twisted.Nonsingular
import Canon.Lemmas.Knot.AveragedSignature
import Canon.Knot.CassonGordonSignature

/-!
# The twisted intersection form of a bounding pair

For a cyclic cover of prime power degree and a character of prime power order the twisted
homology of the boundary of a bounding pair is torsion, as the boundary is made of copies of the
zero surgery; so the twisted intersection matrices of the pair are nonsingular, and hermitian at
all unit complex numbers.

## Main results

* `Knot.IsCassonGordonBoundingPair.exists_smul_mem_range_boundary`: the boundary is acyclic.
* `Knot.IsCassonGordonBoundingPair.det_ne_zero_and_isHermitian`.
-/

open scoped Manifold ContDiff LaurentPolynomial
open CategoryTheory Simplicial Opposite AlgebraicTopology Metric

noncomputable section

namespace Knot.IsCassonGordonBoundingPair

open Knot.CassonGordon

/-- **The twisted homology of the boundary of a bounding pair is torsion** in degrees zero and
one, as the boundary is made of copies of the surgery. -/
theorem exists_smul_mem_range_boundary {n m : ℕ} (hn : IsPrimePow n) (hm : IsPrimePow m) {M : Type}
    [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
    {K : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}
    {o : Manifold.Orientation (𝓡 3) M} {p : M → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1}
    (hc : IsSmoothCyclicBranchedCover n K o p)
    {χ : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj (ModuleCat.of ℤ (ULift.{0} ℤ))).obj
      (TopCat.of M) →+ ZMod m}
    {W : Type} [TopologicalSpace W] [ChartedSpace (EuclideanHalfSpace 4) W]
    [IsManifold (𝓡∂ 4) ∞ W] {oW : Manifold.Orientation (𝓡∂ 4) W} {r : ℕ} {z : singularChain W 4}
    {a : singularCochain W (ZMod m × ℤ) 1} (h : IsCassonGordonBoundingPair K o p χ oW r z a)
    {i : ℕ} (hi : i ≤ 1)
    {c : (TopCat.toSSet.obj (TopCat.of ((𝓡∂ 4).boundary W))) _⦋i⦌ →₀ ℂ[T;T⁻¹]}
    (hker : c ∈ LinearMap.ker (twistedBoundary
      (multiplier fun e => a (singularSimplexMap 1 (subsetInclusion ((𝓡∂ 4).boundary W)) e)) i)) :
    ∃ s : ℂ[T;T⁻¹], s ≠ 0 ∧ s • c ∈ LinearMap.range (twistedBoundary
      (multiplier fun e => a (singularSimplexMap 1 (subsetInclusion ((𝓡∂ 4).boundary W)) e))
        (i + 1)) := by
  obtain ⟨hm0, -, hT, -, ha, N, _, _, _, oN, f, μ, d, g, zN, b, hN, hd, hinj, hrange, -, -, -, -,
    -, hval⟩ := h
  obtain ⟨l, α, hl, -, hlm⟩ := (isPrimePow_nat_iff m).1 hm
  have : NeZero m := ⟨hm0.ne'⟩
  set S := (𝓡∂ 4).boundary W
  obtain ⟨-, _, _, _, -, hψ, -⟩ := id hN
  have : T2Space N := hψ.1
  have : CompactSpace N := hψ.2.1
  let gS : Fin r → C(N, S) := fun j => ⟨fun x => ⟨g j x, hrange ▸ Set.mem_range_self (j, x)⟩,
    (g j).continuous.subtype_mk _⟩
  refine exists_smul_mem_range_of_components gS
    (fun x y hxy => hinj (congrArg Subtype.val hxy))
    (fun x => (hrange.ge x.2).imp fun _ hy => Subtype.ext hy) _ i (fun j c hc' => ?_) hker
  have haj : (fun e => a (singularSimplexMap 1 (g j) e)) ∈
      singularCocyclesB ℤ N (ZMod m × ℤ) 1 :=
    (singularCocycleMap ℤ (ZMod m × ℤ) 1 (g j) ⟨a, ha⟩).2
  have hsub : (fun e => multiplier (fun e => a (singularSimplexMap 1 (subsetInclusion S) e))
      (singularSimplexMap 1 (gS j) e)) =
      multiplier fun e => a (singularSimplexMap 1 (g j) e) := funext fun e =>
    congrArg (fun σ => IsTwistedIntersectionMatrix.monomial (a σ))
      (singularSimplexMap_comp 1 (subsetInclusion S) (gS j) e).symm
  rw [hsub] at hc' ⊢
  have := (hc.isRationalHomologySphere hn).2.2.2.2.2
  have htors : ∀ x : SingularHomology.integralH1 M, ∃ k : ℤ, k ≠ 0 ∧ k • x = 0 := fun x =>
    ⟨addOrderOf x, Int.natCast_ne_zero.2 (addOrderOf_pos x).ne',
      by rw [natCast_zsmul, addOrderOf_nsmul_eq_zero]⟩
  have had : ∀ c : singularChain ↥((p ⁻¹' K.carrier)ᶜ) 1, singularChainBoundary _ 1 c = 0 →
      (Finsupp.linearCombination ℤ (fun e => a (singularSimplexMap 1 (g j) e))
        (IsZeroSurgeryOfLift.chainImage f c)).2 =
        d (IsZeroSurgeryOfLift.chainClass (IsZeroSurgeryOfLift.chainImage f c)) := fun c hc0 => by
    refine Eq.trans ?_ (congrArg Prod.snd (hval j c hc0))
    refine congrArg Prod.snd ((Finsupp.linearCombination_mapDomain (R := ℤ) (v' := a)
      (singularSimplexMap 1 (g j)) _).symm.trans ?_)
    rw [IsZeroSurgeryOfLift.chainImage, IsZeroSurgeryOfLift.chainImage, ← Finsupp.mapDomain_comp]
    rfl
  rcases Nat.le_one_iff_eq_zero_or_eq_one.1 hi with rfl | rfl
  · obtain ⟨s, hs, hsc⟩ :=
      hc.exists_smul_mem_range_twistedBoundary_zero hN htors hd had
    exact ⟨s, hs, hsc c⟩
  · obtain ⟨s, hs, hsc⟩ :=
      hc.exists_smul_mem_range_twistedBoundary_one hN htors hd haj had hl hlm.symm
    exact ⟨s, hs, hsc c (LinearMap.mem_ker.1 hc')⟩


/-- **The twisted intersection form of a bounding pair is nonsingular and hermitian.** -/
theorem det_ne_zero_and_isHermitian {n m : ℕ} (hn : IsPrimePow n) (hm : IsPrimePow m) {M : Type}
    [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
    {K : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}
    {o : Manifold.Orientation (𝓡 3) M} {p : M → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1}
    (hc : IsSmoothCyclicBranchedCover n K o p)
    {χ : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj (ModuleCat.of ℤ (ULift.{0} ℤ))).obj
      (TopCat.of M) →+ ZMod m}
    {W : Type} [TopologicalSpace W] [ChartedSpace (EuclideanHalfSpace 4) W]
    [IsManifold (𝓡∂ 4) ∞ W] {oW : Manifold.Orientation (𝓡∂ 4) W} {r : ℕ} {z : singularChain W 4}
    {a : singularCochain W (ZMod m × ℤ) 1} (h : IsCassonGordonBoundingPair K o p χ oW r z a)
    {k : ℕ} {A : Matrix (Fin k) (Fin k) ℂ[T;T⁻¹]}
    (hA : IsTwistedIntersectionMatrix oW a z A) :
    A.det ≠ 0 ∧ ∀ ζ : Circle,
      (A.map (LaurentPolynomial.eval₂ (RingHom.id ℂ) (Circle.toUnits ζ))).IsHermitian := by
  have h₀ := h
  obtain ⟨hm0, -, hT, hK, ha, N, _, _, _, oN, f, μ, d, g, zN, b, -, -, -, -, -, hz, -⟩ := h
  have : NeZero m := ⟨hm0.ne'⟩
  have : IsManifold (𝓡∂ 4) 1 W := IsManifold.of_le (n := ∞) (by simp)
  set S := (𝓡∂ 4).boundary W
  have : CompactSpace S :=
    isCompact_iff_compactSpace.1 (((𝓡∂ 4).isClosed_boundary (n := 1) one_ne_zero).isCompact)
  have hzS : singularChainBoundary W 4 z ∈ singularChainsIn W S 3 := hz.2.1
  refine ⟨?_, fun ζ =>
    IsTwistedIntersectionMatrix.isHermitian_map_eval
      (IsTwistedIntersectionMatrix.isHermitian hzS hA.2.2.2) ζ⟩
  obtain ⟨U, hSU, H, P, -, h0, h1, hfix, hP0, hP1⟩ := exists_boundary_deformation (m := 3) W
  obtain ⟨O, hO, hcyc⟩ := exists_orientation_interior_restrict (by norm_num) hz
  refine det_ne_zero_of_torsion (convexModel_manifold (𝓡∂ 4)) convexModel_boundary_halfSpace hSU
    H h0 h1 hfix P hP0 hP1 hO hzS hcyc ?_ hA.2.2.2
  exact fun i hi c hker => exists_smul_mem_range_boundary hn hm hc h₀ hi hker

end Knot.IsCassonGordonBoundingPair
