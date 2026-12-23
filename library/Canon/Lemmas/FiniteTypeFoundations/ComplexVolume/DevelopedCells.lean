/-
The cocycle of an equivariant map on a closed chain of lifted tetrahedra.
-/
import Canon.Lemmas.FiniteTypeFoundations.ComplexVolume.CellPeriod
import Canon.Lemmas.Gauge.CheegerChernSimons.ChainCocycleBoundary

/-!
# The cocycle on lifted tetrahedra is an integral

Let a chain of tetrahedra of the completed space be closed in the coinvariants and let `F` be
equivariant and in one coset of `N` on each horoball. The boundary term of the cocycle is left
invariant and vanishes on simplices in horoballs, so it is a function of the boundary in the
coinvariants and is zero. The cocycle of the developed relative chain is thus the signed sum of the
integrals of the cubic density over the tetrahedra.

## Main results

* `FiniteTypeFoundations.boundaryTerm_eq_zero`: the vanishing of invariant boundary terms.
* `FiniteTypeFoundations.chainCocycle_push_eq_sum_integral`: the value of the cocycle.
-/

open Finsupp SingularSubdivision MeasureTheory CuspChains Hyperbolic Hyperbolic.UpperHalfSpace
  Gauge
open scoped Manifold ContDiff Matrix.Norms.L2Operator Real
open Matrix

set_option maxSynthPendingDepth 3

noncomputable section

namespace FiniteTypeFoundations

variable {G P : Type*} [Group G] [MulAction G UpperHalfSpace] [MulAction G P]
  [ContinuousConstSMul G UpperHalfSpace]

/-- **An invariant term of the boundary vanishes on closed chains.** -/
theorem boundaryTerm_eq_zero {m : ℕ} {A : Type*} [AddCommGroup A]
    (B : BallSystem G UpperHalfSpace P) (D : SChain UpperHalfSpace (m + 1) →ₗ[ℤ] A)
    (hinv : ∀ (g : G) (τ : C(Splx (m + 1), UpperHalfSpace)),
      D (Finsupp.single (g • τ) 1) = D (Finsupp.single τ 1))
    (hball : ∀ (τ : C(Splx (m + 1), UpperHalfSpace)) p, Set.range τ ⊆ B.ball p →
      D (Finsupp.single τ 1) = 0)
    (c : SChain B.Hat (m + 2))
    (hc : mapDomain (Quotient.mk'' : C(Splx (m + 1), B.Hat) →
      MulAction.orbitRel.Quotient G C(Splx (m + 1), B.Hat)) (sbdry B.Hat (m + 1) c) = 0) :
    D (sbdry UpperHalfSpace (m + 1)
      (B.project (ContinuousMap.id _) (m + 2) (B.toRelative (m + 2) c))) = 0 := by
  classical
  let V : B.Simplex (m + 1) → A := fun s => match s with
    | .inl τ => D (Finsupp.single τ.1 1)
    | .inr _ => 0
  have hV : ∀ (g : G) s, V (g • s) = V s := fun g s => by
    rcases s with τ | p
    · exact hinv g τ.1
    · exact absurd p.2 (Nat.succ_ne_zero m)
  have hred : ∀ z : SChain UpperHalfSpace (m + 1),
      D z = linearCombination ℤ V (B.reduceChain (m + 1) z) := fun z => by
    suffices h : D = linearCombination ℤ V ∘ₗ B.reduceChain (m + 1) from LinearMap.congr_fun h z
    refine schain_hom_ext fun τ => ?_
    simp only [LinearMap.comp_apply, BallSystem.reduceChain, linearCombination_single, one_smul]
    by_cases h : ∀ p, ¬ Set.range τ ⊆ B.ball p
    · rw [B.reduce_of_forall h, linearCombination_single, one_smul]
    · obtain ⟨p, hp⟩ := not_forall_not.1 h
      rw [B.reduce_succ_of_subset hp, map_zero]
      exact hball τ p hp
  have hbd : ∀ r : B.Simplex (m + 2) →₀ ℤ, B.reduceChain (m + 1)
      (sbdry UpperHalfSpace (m + 1) (B.project (ContinuousMap.id _) (m + 2) r)) =
        linearCombination ℤ (B.boundary (m + 1)) r := fun r => by
    induction r using Finsupp.induction_linear with
    | zero => simp
    | add r r' hr hr' => simp only [map_add, hr, hr']
    | single s k =>
      rw [← Finsupp.smul_single_one s k, map_smul, map_smul, map_smul, map_smul]
      refine congrArg (k • ·) ?_
      rcases s with τ | p
      · simp only [BallSystem.project, linearCombination_single, one_smul, ContinuousMap.id_comp]
        rfl
      · exact absurd p.2 (Nat.succ_ne_zero _)
  rw [hred, hbd, B.boundary_toRelative]
  set Ψ : SChain B.Hat (m + 1) →ₗ[ℤ] A := linearCombination ℤ V ∘ₗ B.toRelative (m + 1)
  have hΨ : ∀ (g : G) (τ : C(Splx (m + 1), B.Hat)),
      Ψ (Finsupp.single (g • τ) 1) = Ψ (Finsupp.single τ 1) := fun g τ => by
    have e : Finsupp.single (g • τ) (1 : ℤ) =
        push (B.translate g) (m + 1) (Finsupp.single τ 1) := by
      rw [push_single]
      rfl
    simp only [Ψ, LinearMap.comp_apply, e, B.toRelative_smul, linearCombination_mapDomain]
    congr 1
    exact congrArg (linearCombination ℤ) (funext fun s => hV g s)
  show Ψ (sbdry B.Hat (m + 1) c) = 0
  have hfac : Ψ = linearCombination ℤ
      (fun q : MulAction.orbitRel.Quotient G C(Splx (m + 1), B.Hat) =>
        Ψ (Finsupp.single q.out 1)) ∘ₗ lmapDomain ℤ ℤ Quotient.mk'' := by
    refine schain_hom_ext fun τ => ?_
    simp only [LinearMap.comp_apply, lmapDomain_apply, mapDomain_single, linearCombination_single,
      one_smul]
    obtain ⟨g, hg⟩ : (Quotient.mk'' τ : MulAction.orbitRel.Quotient G _).out ∈
        MulAction.orbit G τ := MulAction.orbitRel_apply.1 (Quotient.mk_out τ)
    rw [← hg, hΨ]
  rw [hfac, LinearMap.comp_apply, lmapDomain_apply, hc, map_zero]

/-- **The cocycle on a closed chain of lifted tetrahedra.** -/
theorem chainCocycle_push_eq_sum_integral (B : BallSystem G UpperHalfSpace P)
    (ρ : G →* SpecialLinearGroup (Fin 3) ℂ)
    (F : C(UpperHalfSpace, SpecialLinearGroup (Fin 3) ℂ))
    (hF : ContDiffOn ℝ ∞ (matrixEntries F) {x | 0 < x.2})
    (hFρ : ∀ (g : G) x, F (g • x) = ρ g * F x)
    (a : P → SpecialLinearGroup (Fin 3) ℂ)
    (ha : ∀ p, ∀ x ∈ B.ball p, (a p)⁻¹ * F x ∈ Ptolemy.unipotentSubgroup 3)
    {ι : Type*} [Fintype ι] (L : ι → C(Splx 3, B.Hat)) (ε : ι → ℤ)
    (hL : ∀ t, ∀ x : Splx 3, (∀ e, x ≠ stdSimplex.vertex e) → L t x ∈ Set.range B.incl)
    {Ω : ι → Set (Fin 4 → ℝ)} {Λ : ι → (Fin 4 → ℝ) → ℂ × ℝ} (hΩ : ∀ t, IsOpen (Ω t))
    (hΛ : ∀ t, ContDiffOn ℝ ∞ (Λ t) (Ω t)) (hpos : ∀ t, ∀ y ∈ Ω t, 0 < (Λ t y).2)
    (hval : ∀ t x y, L t x = B.incl y → x.1 ∈ Ω t ∧ Λ t x.1 = coords y)
    (hcyc : mapDomain (Quotient.mk'' : C(Splx 2, B.Hat) →
      MulAction.orbitRel.Quotient G C(Splx 2, B.Hat))
        (sbdry B.Hat 2 (∑ t, Finsupp.single (L t) (ε t))) = 0) :
    chainCocycle 3 (push F 3 (B.project (ContinuousMap.id _) 3
        (B.toRelative 3 (∑ t, Finsupp.single (L t) (ε t))))) =
      ((∑ t, (ε t : ℂ) * ∫ x in interior (Manifold.affineSimplex 3),
          ((cellJacobian (Λ t ∘ Manifold.barycentric) x).det : ℂ) *
            cubicDensity F (Λ t (Manifold.barycentric x)) : ℂ) :
        ℂ ⧸ AddSubgroup.zmultiples (4 * π ^ 2 : ℂ)) := by
  choose d hd hint using fun t =>
    exists_period_eq_integral B F hF a ha (L t) (hL t) (hΩ t) (hΛ t) (hpos t) (hval t)
  obtain ⟨D, hDinv, hDcoset, hD⟩ := exists_chainCocycleBoundary 3
  have hsum : Manifold.toSChain 3 (∑ t, ε t • d t) = push (slInclusion 3) 3 (push F 3
      (B.project (ContinuousMap.id _) 3 (B.toRelative 3 (∑ t, Finsupp.single (L t) (ε t))))) := by
    simp only [map_sum]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [map_smul, hd t, ← Finsupp.smul_single_one (L t) (ε t)]
    simp only [map_smul]
  have hzero : D (sbdry _ 2 (push F 3 (B.project (ContinuousMap.id _) 3
      (B.toRelative 3 (∑ t, Finsupp.single (L t) (ε t)))))) = 0 := by
    rw [← push_sbdry]
    refine boundaryTerm_eq_zero (m := 1) B (D.toIntLinearMap ∘ₗ push F 2) (fun g τ => ?_)
      (fun τ p hp => ?_) _ hcyc
    · show D (push F 2 (Finsupp.single (g • τ) 1)) = D (push F 2 (Finsupp.single τ 1))
      rw [push_single, push_single, ← hDinv (ρ g) (Finsupp.single (F.comp τ) 1), push_single]
      exact congrArg (fun s => D (Finsupp.single s 1)) (ContinuousMap.ext fun t => hFρ g (τ t))
    · show D (push F 2 (Finsupp.single τ 1)) = 0
      rw [push_single]
      exact hDcoset _ (a p) fun t => ha p _ (hp ⟨t, rfl⟩)
  rw [hD _ _ hsum, hzero, add_zero]
  refine congrArg _ ?_
  rw [map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [map_zsmul, ← hint t, zsmul_eq_mul]
  ring

end FiniteTypeFoundations

end
