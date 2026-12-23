/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheorems.SnakeGraph.Specialisation
import Canon.Lemmas.FurtherTheorems.UpperClusterAlgebra.Surface
import Canon.Lemmas.StatementNotions.UpperClusterAlgebra.InitialSeed
import Canon.MarkedSurface.BandGraph.Proofs.AtSeed

/-!
# The bangles are a basis without coefficients

With the boundary segments as coefficients the exchange matrix has full rank and the bangles are a
basis. Setting the coefficients to one, one after the other, keeps them a basis, since at each step
the cluster algebra is its upper cluster algebra.

## Main results

* `FurtherTheorems.SnakeGraph.bangles_basis_of_subsingleton`
-/

open Set Function Cluster ClusterAlgebra MarkedSurface
open scoped Manifold ContDiff Classical

noncomputable section

namespace FurtherTheorems.SnakeGraph

variable {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) ∞ S] [T2Space S] [CompactSpace S] [ConnectedSpace S]
  [Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 2)]
  {o : Manifold.Orientation (𝓡∂ 2) S} {M : Finset S} {n : ℕ} {T : Fin n → Arc (𝓡∂ 2) M}

/-- The values `a` of the arcs are the cluster variables and the values `u` of the loops the loop
elements at the seed `S₀`. -/
def IsElementFamily {P F : Type*} [CoefficientSemifield P] [Field F] [Algebra (MonoidAlgebra ℤ P) F]
    (R : Realisation o T) (S₀ : SemifieldSeed P F (Fin n)) (a : Arc (𝓡∂ 2) M → F)
    (u : EssentialLoop (𝓡∂ 2) M → F) : Prop :=
  (∃ φ, IsClusterArcCorrespondence T S₀ φ ∧ ∀ z, a (φ z).arc = z.1) ∧
    ∀ ℓ, ∃ ζ, ℓ.IsParametrisation ζ ∧ IsLoopElement R S₀ ζ 0 (u ℓ)

variable {Q K P F : Type*} [CoefficientSemifield Q] [Field K] [Algebra (MonoidAlgebra ℤ Q) K]
  [CoefficientSemifield P] [Field F] [Algebra (MonoidAlgebra ℤ P) F]
  {S₁ : SemifieldSeed Q K (Fin n)} {S₀ : SemifieldSeed P F (Fin n)}

/-- **The element of a curve at two seeds** is the value of one Laurent polynomial in the cluster
and the coefficients, up to a coefficient. -/
theorem exists_polynomial (hS : IsBordered o M) (hbd : ∀ p ∈ M, p ∈ (𝓡∂ 2).boundary S)
    (hT : Injective T) (hTri : IsIdealTriangulation (range T)) {R : Realisation o T}
    (hB₁ : S₁.B = R.matrix) (hB₀ : S₀.B = R.matrix) {a₁ : Arc (𝓡∂ 2) M → K}
    {u₁ : EssentialLoop (𝓡∂ 2) M → K} (h₁ : IsElementFamily R S₁ a₁ u₁)
    {a₀ : Arc (𝓡∂ 2) M → F} {u₀ : EssentialLoop (𝓡∂ 2) M → F} (h₀ : IsElementFamily R S₀ a₀ u₀)
    (c : CurveClass (𝓡∂ 2) M) :
    ∃ (G : AddMonoidAlgebra ℤ ((Fin n → ℤ) × (Fin n → ℤ))) (q : Q) (p : P),
      Sum.elim a₁ u₁ c = SemifieldSeed.coeff q * S₁.laurentEval G ∧
      Sum.elim a₀ u₀ c = SemifieldSeed.coeff p * S₀.laurentEval G := by
  obtain ⟨⟨φ₁, hφ₁, ha₁⟩, hu₁⟩ := h₁
  obtain ⟨⟨φ₀, hφ₀, ha₀⟩, hu₀⟩ := h₀
  have hT₁ := hφ₁.apply_arc hbd ha₁
  have hT₀ := hφ₀.apply_arc hbd ha₀
  rcases c with γ | ℓ
  · by_cases hγ : γ ∈ range T
    · obtain ⟨i, rfl⟩ := hγ
      refine ⟨AddMonoidAlgebra.single (fun j => if j = i then 1 else 0, 0) 1, 1, 1, ?_, ?_⟩ <;>
        simp [SemifieldSeed.laurentEval_single, SemifieldSeed.monomial, hT₁, hT₀, apply_ite,
          Finset.prod_ite_eq']
    · obtain ⟨d, c, hc⟩ := exists_isCrossingSequence (R := R) hγ
      obtain ⟨Pmin, hmin, -⟩ := c.existsUnique_isMinimalMatching (hc.one_le hγ)
      choose! J hJ using fun Q hQ => (c.existsUnique_isHeightSet (P := Q) hmin hQ).exists
      obtain ⟨q, hq⟩ :=
        exists_eq_coeff_mul_snakeNumerator hS hbd R hB₁ hφ₁ ha₁ hγ hc hmin hJ
      obtain ⟨p, hp⟩ :=
        exists_eq_coeff_mul_snakeNumerator hS hbd R hB₀ hφ₀ ha₀ hγ hc hmin hJ
      exact ⟨_, q, p, hq, hp⟩
  · obtain ⟨d, c, hc⟩ := EssentialLoop.exists_runsAround R ℓ
    obtain ⟨Pmin, hmin, -⟩ := c.existsUnique_isMinimalMatching hc.1.1
    choose! J hJ using fun Q (hQ : Q ∈ c.goodMatchings) =>
      (c.existsUnique_isHeightSet hmin (show c.IsPerfectMatching Q by
        simpa [CrossingPath.perfectMatchings] using (Finset.mem_filter.1 hQ).1)).exists
    obtain ⟨ζ₁, hζ₁, hℓ₁⟩ := hu₁ ℓ
    obtain ⟨ζ₀, hζ₀, hℓ₀⟩ := hu₀ ℓ
    obtain ⟨q, hq⟩ := hℓ₁.exists_eq_coeff_mul_loopNumerator hζ₁ hS hbd hT hTri hB₁ hc hmin hJ
    obtain ⟨p, hp⟩ := hℓ₀.exists_eq_coeff_mul_loopNumerator hζ₀ hS hbd hT hTri hB₀ hc hmin hJ
    exact ⟨_, q, p, hq, hp⟩

/-- **The bangles stay a basis** when the coefficients are replaced by their images and one element
generates the kernel. -/
theorem bangles_basis_of_specialisation (hS : IsBordered o M)
    (hbd : ∀ p ∈ M, p ∈ (𝓡∂ 2).boundary S) (hM : 2 ≤ M.card) (hT : Injective T)
    (hTri : IsIdealTriangulation (range T)) {R : Realisation o T} (hB₁ : S₁.B = R.matrix)
    (hB₀ : S₀.B = R.matrix) {a₁ : Arc (𝓡∂ 2) M → K} {u₁ : EssentialLoop (𝓡∂ 2) M → K}
    (h₁ : IsElementFamily R S₁ a₁ u₁) {a₀ : Arc (𝓡∂ 2) M → F} {u₀ : EssentialLoop (𝓡∂ 2) M → F}
    (h₀ : IsElementFamily R S₀ a₀ u₀) {π : Q →* P} (hy : ∀ j, S₀.y j = π (S₁.y j))
    (hπ : ∀ a b, π (a + b) = π a + π b) (hs : Surjective π) {t : Q} (h1 : π t = 1)
    (ht : ∀ p, π p = 1 → ∃ j : ℤ, t ^ j = p)
    (hb : LinearIndependent (MonoidAlgebra ℤ Q) (CompatibleCollection.bangleProd a₁ u₁))
    (hspan : Submodule.span (MonoidAlgebra ℤ Q) (range (CompatibleCollection.bangleProd a₁ u₁)) =
      S₁.clusterAlgebra.toSubmodule) :
    LinearIndependent (MonoidAlgebra ℤ P) (CompatibleCollection.bangleProd a₀ u₀) ∧
      Submodule.span (MonoidAlgebra ℤ P) (range (CompatibleCollection.bangleProd a₀ u₀)) =
        S₀.clusterAlgebra.toSubmodule := by
  choose G q p hq hp using exists_polynomial hS hbd hT hTri hB₁ hB₀ h₁ h₀
  let E : CompatibleCollection (𝓡∂ 2) M → AddMonoidAlgebra ℤ ((Fin n → ℤ) × (Fin n → ℤ)) :=
    fun μ => μ.1.prod fun c k => G c ^ k
  have hE₁ : (fun μ => S₁.laurentEval (E μ)) = fun μ => SemifieldSeed.coeff
      (μ.1.prod fun c k => q c ^ k)⁻¹ * CompatibleCollection.bangleProd a₁ u₁ μ := by
    funext μ
    rw [CompatibleCollection.bangleProd, finsuppProd_eq_coeff_mul μ.1 hq, ← mul_assoc, ← map_mul,
      inv_mul_cancel, map_one, one_mul]
  have hE₀ : CompatibleCollection.bangleProd a₀ u₀ = fun μ => SemifieldSeed.coeff
      (μ.1.prod fun c k => p c ^ k) * S₀.laurentEval (E μ) := funext fun μ =>
    finsuppProd_eq_coeff_mul μ.1 hp
  have hU : ∀ z, (∀ S', S₁.Reachable S' → z ∈ S'.laurentRing) → z ∈ S₁.clusterAlgebra := by
    intro z hz
    rw [UpperClusterAlgebra.clusterAlgebra_eq_upperClusterAlgebra hbd hM R hB₁]
    exact StatementNotions.UpperClusterAlgebra.mem_upperClusterAlgebra_iff.2 hz
  obtain ⟨hli, hsp⟩ := isBasis_laurentEval (hB₀.trans hB₁.symm) hy hπ hs h1 ht hU (G := E)
    (by rw [hE₁]; exact SemifieldSeed.linearIndependent_coeff_mul hb _)
    (by rw [hE₁, SemifieldSeed.span_coeff_mul_eq]; exact hspan)
  rw [hE₀]
  exact ⟨SemifieldSeed.linearIndependent_coeff_mul hli _,
    (SemifieldSeed.span_coeff_mul_eq _).trans hsp⟩

/-- Every seed of the triangulation has elements of the arcs and loops. -/
theorem exists_isElementFamily (hS : IsBordered o M) (hbd : ∀ p ∈ M, p ∈ (𝓡∂ 2).boundary S)
    (hT : Injective T) (hTri : IsIdealTriangulation (range T)) {R : Realisation o T}
    (hB₀ : S₀.B = R.matrix) : ∃ a u, IsElementFamily R S₀ a u := by
  obtain ⟨φ, hφ⟩ := FurtherTheory.MarkedSurface.exists_isClusterArcCorrespondence hS ⟨R, hB₀.symm⟩
  have hb := hφ.bijective_arc hbd
  have hu : ∀ ℓ : EssentialLoop (𝓡∂ 2) M, ∃ z, ∃ ζ, ℓ.IsParametrisation ζ ∧
      IsLoopElement R S₀ ζ 0 z := fun ℓ =>
    let ⟨_, _, hc⟩ := EssentialLoop.exists_runsAround R ℓ
    (existsUnique_isLoopElement hS hbd hT hTri R hB₀ hc).exists
  choose u hu using hu
  exact ⟨fun γ => ((Equiv.ofBijective _ hb).symm γ).1, u, ⟨φ, hφ, fun z =>
    congrArg Subtype.val ((Equiv.ofBijective _ hb).symm_apply_apply z)⟩, hu⟩

/-- **The bangles are a basis without coefficients.** -/
theorem bangles_basis_of_subsingleton [Subsingleton P] (hS : IsBordered o M)
    (hbd : ∀ p ∈ M, p ∈ (𝓡∂ 2).boundary S) (hM : 2 ≤ M.card) (hT : Injective T)
    (hTri : IsIdealTriangulation (range T)) {R : Realisation o T} (hB₀ : S₀.B = R.matrix)
    {a : Arc (𝓡∂ 2) M → F} {u : EssentialLoop (𝓡∂ 2) M → F} (h : IsElementFamily R S₀ a u) :
    LinearIndependent (MonoidAlgebra ℤ P) (CompatibleCollection.bangleProd a u) ∧
      Submodule.span (MonoidAlgebra ℤ P) (range (CompatibleCollection.bangleProd a u)) =
        S₀.clusterAlgebra.toSubmodule := by
  -- the seeds with the first `k` boundary segments as coefficients
  let A : ∀ k ≤ R.segmentCount, SemifieldSeed (FreeTropicalSemifield (Fin k))
      (AmbientField (FreeTropicalSemifield (Fin k)) (Fin n)) (Fin n) := fun k hk =>
    StatementNotions.initialSeed (fun j => ∏ i, FreeTropicalSemifield.generator i ^
      R.labelMatrix (Sum.inr (Fin.castLE hk i)) j) R.matrix (hB₀ ▸ S₀.skewSymmetrizable)
  have key : ∀ k hk a u, IsElementFamily R (A k hk) a u →
      LinearIndependent (MonoidAlgebra ℤ (FreeTropicalSemifield (Fin k)))
          (CompatibleCollection.bangleProd a u) ∧
        Submodule.span (MonoidAlgebra ℤ (FreeTropicalSemifield (Fin k)))
          (range (CompatibleCollection.bangleProd a u)) = (A k hk).clusterAlgebra.toSubmodule := by
    intro k hk
    induction hk using Nat.decreasingInduction with
    | self =>
      rintro a u ⟨⟨φ, hφ, ha⟩, hu⟩
      obtain ⟨-, -, hb⟩ := bangles_basis_at hS hbd hM hT hTri R
        (gen := FreeTropicalSemifield.generator) ⟨MulEquiv.refl _, fun _ => rfl, fun _ _ => rfl⟩
        (S₀ := A _ le_rfl) (C := Matrix.of fun s j => R.labelMatrix (Sum.inr s) j) rfl
        (fun j => rfl) (by
          refine Eq.trans ?_ ((R.rank_labelMatrix hbd).trans (Fintype.card_fin n))
          congr 2
          ext (i | s) j
          exacts [(R.labelMatrix_inl (R.not_isFolded_of_boundary hbd) i j).symm, rfl])
      exact (hb φ a u hφ ha hu).2.2.2
    | of_succ k hk ih =>
      intro a u h
      obtain ⟨a₁, u₁, h₁⟩ := exists_isElementFamily (S₀ := A (k + 1) hk) hS hbd hT hTri rfl
      obtain ⟨hb, hspan⟩ := ih a₁ u₁ h₁
      have hy : ∀ j, (A k (Nat.le_of_succ_le hk)).y j = dropLast k ((A (k + 1) hk).y j) := fun j =>
        (dropLast_prod fun i => R.labelMatrix (Sum.inr (Fin.castLE hk i)) j).symm
      exact bangles_basis_of_specialisation hS hbd hM hT hTri rfl rfl h₁ h (π := dropLast k)
        hy dropLast_add (dropLast_surjective k)
        (dropLast_generator_last k) (fun p hp => ⟨_, zpow_generator_last_eq hp⟩) hb hspan
  obtain ⟨a₁, u₁, h₁⟩ := exists_isElementFamily (S₀ := A 0 (Nat.zero_le _)) hS hbd hT hTri rfl
  obtain ⟨hb, hspan⟩ := key 0 (Nat.zero_le _) a₁ u₁ h₁
  exact bangles_basis_of_specialisation hS hbd hM hT hTri rfl hB₀ h₁ h (π := 1)
    (fun _ => Subsingleton.elim _ _) (fun _ _ => Subsingleton.elim _ _)
    (fun p => ⟨1, Subsingleton.elim _ _⟩) (t := 1) (Subsingleton.elim _ _)
    (fun p _ => ⟨0, Subsingleton.elim _ _⟩) hb hspan

end FurtherTheorems.SnakeGraph

end
