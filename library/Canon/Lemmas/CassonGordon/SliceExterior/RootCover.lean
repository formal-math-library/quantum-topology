/-
Homology and twisted homology of root covers of homology circles.
-/
import Canon.Lemmas.CassonGordon.SliceExterior.CoverHomology
import Canon.Lemmas.CassonGordon.SliceExterior.CoverPhase
import Canon.Lemmas.CassonGordon.SliceExterior.CoverTorsion

/-!
# Root covers of homology circles

Let `X` be compact, path connected, modelled on convex sets, with `H₁` carried isomorphically to
that of the circle by `u` and no homology above degree one, and `W` the cover of `X` by the
`n`-th roots of `u`, `n` a power of a prime, with the projection `r` and the root `v`.  The
integral cycles of `W` of degree two are torsion, `H₁ W` is mapped onto that of the circle with
finite kernel, and for a cocycle with values in `ℤ/m × ℤ`, `m` a prime power, whose second
component is the degree of `v`, the twisted homology is torsion.

## Main results

* `Knot.CassonGordon.exists_smul_mem_range_twistedBoundary_of_rootCover`,
  `Knot.CassonGordon.exists_smul_mem_range_twistedBoundary_zero_of_rootCover`: twisted homology.
* `Knot.CassonGordon.exists_zsmul_eq_boundary_of_rootCover`: two-cycles.
* `Knot.CassonGordon.surjective_map_root`, `Knot.CassonGordon.finite_ker_map_root`: first
  homology.
-/

open CategoryTheory Simplicial Opposite AlgebraicTopology SingularSimplex Topology Function
open Knot.IsZeroSurgeryOfLift (chainClass)
open Knot.IsTwistedIntersectionMatrix (monomial)
open SingularHomology (integralH1)
open scoped LaurentPolynomial

noncomputable section

namespace Knot.CassonGordon

variable {X W : Type} [TopologicalSpace X] [TopologicalSpace W] {V : Type} [NormedAddCommGroup V]
  [NormedSpace ℝ V]
  (hX : ∀ x : X, ∃ (C : Set V), Convex ℝ C ∧ ∃ Φ : OpenPartialHomeomorph X C, x ∈ Φ.source)
  [T2Space X] [CompactSpace X] [PathConnectedSpace X] [T2Space W] [CompactSpace W]
  {u : C(X, Circle)} (hu : Bijective (integralH1.map u))
  (h₂ : ∀ k, 2 ≤ k → Subsingleton (((singularHomologyFunctor (ModuleCat.{0} ℤ) k).obj
    (ModuleCat.of ℤ ℤ)).obj (TopCat.of X)))
  {n : ℕ} {r : C(W, X)} {v : C(W, Circle)} (hv : ∀ w, v w ^ n = u (r w))
  (hW : Bijective fun w => (⟨(r w, v w), hv w⟩ : {q : X × Circle // q.2 ^ n = u q.1}))

include hu in
omit [T2Space X] [CompactSpace X] [PathConnectedSpace X] in
/-- The first homology of a space carried isomorphically to that of the circle is infinite
cyclic, also with the coefficient module `ℤ`. -/
theorem nonempty_homologyOne_addEquiv_int :
    Nonempty ((((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj (ModuleCat.of ℤ ℤ)).obj
      (TopCat.of X)) ≃+ ℤ) :=
  ⟨(((((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).mapIso
      (ULift.moduleEquiv (R := ℤ) (M := ℤ)).toModuleIso).app
        (TopCat.of X)).toLinearEquiv.symm).trans ((LinearEquiv.ofBijective _ hu).trans
      (Hurewicz.circleHomologyOneEquiv (coeffEquiv.{0} ℤ)))).toAddEquiv⟩

include hu hv hW

omit [CompactSpace X] [T2Space W] in
/-- The root maps first homology onto that of the circle. -/
theorem surjective_map_root [NeZero n] : Surjective (integralH1.map v) := fun c => by
  have := pathConnectedSpace_rootCover hv hW hu.2
  obtain ⟨w⟩ : Nonempty W := inferInstance
  obtain ⟨Γ, hΓ⟩ := exists_loop_phaseCochain_root_eq hv hW hu.2 w
    (Hurewicz.circleHomologyOneEquiv (coeffEquiv.{0} ℤ) c)
  refine ⟨chainClass (Finsupp.single (ofPath Γ) 1),
    (Hurewicz.circleHomologyOneEquiv (coeffEquiv.{0} ℤ)).injective ?_⟩
  rw [circleHomologyOneEquiv_map_chainClass_ofPath, hΓ]

variable {m : ℕ} {a : singularCochain W (ZMod m × ℤ) 1}
  (ha : a ∈ singularCocyclesB ℤ W (ZMod m × ℤ) 1) (d₀ : integralH1 Circle ≃+ ℤ)
  (had : ∀ c : singularChain W 1, singularChainBoundary W 1 c = 0 →
    (Finsupp.linearCombination ℤ a c).2 = d₀ (integralH1.map v (chainClass c)))
include had

omit [T2Space X] [CompactSpace X] [PathConnectedSpace X] [T2Space W] [CompactSpace W] hu hv hW in
/-- The second component of the cocycle is a unit times the winding number of the root. -/
theorem exists_unit_snd_apply_ofPath : ∃ s : ℤ, IsUnit s ∧
    ∀ {x : W} (Γ : Path x x), (a (ofPath Γ)).2 = s * phaseCochain v (ofPath Γ) := by
  let ε := Hurewicz.circleHomologyOneEquiv (coeffEquiv.{0} ℤ)
  have hmul : ∀ c, d₀ c = d₀ (ε.symm 1) * ε c := fun c => by
    conv_lhs => rw [← ε.symm_apply_apply c, ← mul_one (ε c), ← smul_eq_mul, map_zsmul]
    rw [map_zsmul, smul_eq_mul, mul_comm]
  refine ⟨d₀ (ε.symm 1), ?_, fun {x} Γ => ?_⟩
  · obtain ⟨c, hc⟩ := d₀.surjective 1
    exact IsUnit.of_mul_eq_one _ ((hmul c).symm.trans hc)
  · rw [← circleHomologyOneEquiv_map_chainClass_ofPath, ← hmul,
      ← had _ (singularChainBoundary_ofPath Γ), Finsupp.linearCombination_single, one_smul]

omit [CompactSpace X] [T2Space W] in
/-- The twisted `0`-chains of the root cover are killed by one nonzero polynomial. -/
theorem exists_smul_mem_range_twistedBoundary_zero_of_rootCover [NeZero n] [NeZero m] :
    ∃ ρ : ℂ[T;T⁻¹], ρ ≠ 0 ∧ ∀ c : (TopCat.toSSet.obj (TopCat.of W)) _⦋0⦌ →₀ ℂ[T;T⁻¹],
      ρ • c ∈ LinearMap.range (twistedBoundary (multiplier a) 1) := by
  obtain ⟨s, hs, hval⟩ := exists_unit_snd_apply_ofPath d₀ had
  have := pathConnectedSpace_rootCover hv hW hu.2
  obtain ⟨w⟩ : Nonempty W := inferInstance
  obtain ⟨Γ, hΓ⟩ := exists_loop_phaseCochain_root_eq hv hW hu.2 w 1
  refine ⟨monomial (a (ofPath Γ)) - 1, ?_, smul_mem_range_twistedBoundary_zero a Γ⟩
  exact monomial_sub_one_ne_zero (a (ofPath Γ)).1 (by rw [hval, hΓ, mul_one]; exact hs.ne_zero)

include hX h₂ ha in
/-- **The twisted homology of the root cover is torsion** in positive degrees. -/
theorem exists_smul_mem_range_twistedBoundary_of_rootCover [NeZero n] {l α : ℕ} (hl : l.Prime)
    (hm : m = l ^ α) (k : ℕ) :
    ∃ ρ : ℂ[T;T⁻¹], ρ ≠ 0 ∧ ∀ c : (TopCat.toSSet.obj (TopCat.of W)) _⦋k + 1⦌ →₀ ℂ[T;T⁻¹],
      twistedBoundary (multiplier a) (k + 1) c = 0 →
        ρ • c ∈ LinearMap.range (twistedBoundary (multiplier a) (k + 2)) := by
  obtain ⟨s, hs, hval⟩ := exists_unit_snd_apply_ofPath d₀ had
  have := pathConnectedSpace_rootCover hv hW hu.2
  obtain ⟨w⟩ : Nonempty W := inferInstance
  obtain ⟨γ, hγ⟩ := exists_loop_phaseCochain_eq hu.2 (r w) 1
  obtain ⟨Γ, hΓ⟩ := exists_loop_phaseCochain_root_eq hv hW hu.2 w s
  refine exists_smul_mem_range_twistedBoundary_of_homologyCircle hX
    (nonempty_homologyOne_addEquiv_int hu) h₂ (phaseCochain_mem u) hγ
    (isCoveringMap_rootProjection hv hW) ha (Γ₀ := Γ)
    (by rw [hval, hΓ, Int.isUnit_mul_self hs]) (fun x Δ => ?_)
    (fun x y Δ h h0 => eq_of_phaseCochain_eq_mul hv hW Δ h (h0.trans (mul_zero _).symm)) hl hm k
  rw [hval, phaseCochain_map_eq_mul hv, mul_eq_zero, mul_eq_zero,
    or_iff_right hs.ne_zero, or_iff_right (Int.natCast_ne_zero.2 (NeZero.ne n))]

omit ha had

include hX h₂ in
omit [CompactSpace X] [PathConnectedSpace X] in
/-- **The two-cycles of the root cover are torsion.** -/
theorem exists_zsmul_eq_boundary_of_rootCover {p e : ℕ} (hp : p.Prime) (hn : n = p ^ e)
    {z : singularChain W 2} (hz : singularChainBoundary W 2 z = 0) :
    ∃ (j : ℤ) (B : singularChain W 3), j ≠ 0 ∧ singularChainBoundary W 3 B = j • z := by
  have : Fact p.Prime := ⟨hp⟩
  have : NeZero n := ⟨hn ▸ pow_ne_zero _ hp.ne_zero⟩
  have hr := isCoveringMap_rootProjection hv hW
  obtain ⟨G, hG, hfib, hGn, hfree⟩ := exists_rootDeck hv hW
  obtain ⟨l⟩ := nonempty_homologyOne_addEquiv_int hu
  subst hn
  refine exists_zsmul_eq_boundary_of_primePowerCover (convexModel_of_isLocalHomeomorph hX
    hr.isLocalHomeomorph) hr (surjective_rootProjection hv hW) G hG hfib hGn hfree 0
    (fun x hx => l.injective ?_) (h₂ 2 le_rfl) hz
  have h := congrArg l hx
  rw [map_nsmul, map_zero] at h
  exact ((smul_eq_zero.1 h).resolve_left hp.ne_zero).trans (map_zero l).symm

end Knot.CassonGordon
