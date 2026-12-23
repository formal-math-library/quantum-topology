/-
Tests for the Wess–Zumino terms.
-/
import Canon.Geometry.Manifold.LieGroup.WessZumino
import Canon.Lemmas.Geometry.Manifold.ChainIntegralPush
import Canon.Lemmas.Geometry.Manifold.ChainLocallyConstant
import Canon.Lemmas.Geometry.Manifold.LieGroup.LatitudeSphere
import Canon.Lemmas.Manifold.RealFundamentalClass
import Canon.Lemmas.Manifold.RealFundamentalClass.Basic
import Mathlib.Analysis.Real.Pi.Irrational

/-!
# Tests for the Wess–Zumino terms

* The three-form of a trace form is `(1/24π²) τ (A ∧ A ∧ A)` for `A = f⁻¹ df`, and it is linear in
  the invariant form.
* On `SU(2)`, the unit quaternions, it has integral periods, its integral over a smooth cycle is
  `-1` for a suitable cycle, and half of it does not have integral periods.
* The term of a character agrees with the integral over a filling, is `(1/n) (∫_W Φ - ⟨c, W⟩)`
  where `n` copies bound, changes along a homotopy by the integral of the pull-back over the
  cylinder, and exists for `SU(2)`.
* No term depends on the smooth fundamental cycle of the surface.
* The semisimple term does not depend on the filling or on the cocycle of the class, its `n`-fold
  multiple is the integral over the filling, and it agrees with the terms of the characters with
  that class and with the simply connected term.
* All fillings of a map have the same order. The identity of a closed two-dimensional group, such
  as a torus, has no filling; a latitude sphere in `SU(2)` has fillings, all of order one.
* The simply connected term is the integral over every filling, for a three-manifold with boundary
  the surface it is the integral of the pull-back, and it is zero on a constant map.
* All three give `-(a - sin a cos a) / π` on the latitude sphere of angle `a` in `SU(2)` at level
  one, so `1/2` on the equator.
-/

noncomputable section

namespace LieGroup.WessZuminoSanity

universe u v w

open CategoryTheory Metric
open scoped Manifold ContDiff Real Quaternion Matrix.Norms.L2Operator

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type u} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]
  {S : Type v} [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]
  [IsManifold (𝓡 2) ∞ S]

/-! ### The three-form -/

/-- The three-form is `(1/24π²) τ (A ∧ A ∧ A)` for the one-form `A = f⁻¹ df` with values in the
algebra. -/
theorem wessZuminoThreeForm_eq_trace_cube [BoundarylessManifold I G] {R : Type*} [NormedRing R]
    [NormedAlgebra ℝ R] (f : G →* R) (hf : ContMDiff I 𝓘(ℝ, R) ∞ f) (τ : R →L[ℝ] ℝ)
    (hτ : ∀ a b, τ (a * b) = τ (b * a)) (A : (g : G) → TangentSpace I g [⋀^Fin 1]→L[ℝ] R)
    (hA : ∀ (g : G) (x : TangentSpace I g), A g ![x] = f g⁻¹ * mvfderiv I f g x)
    (g : G) (u v w : TangentSpace I g) :
    (pullbackTraceForm I f hf τ hτ).wessZuminoThreeForm g ![u, v, w] = (24 * π ^ 2)⁻¹ *
      τ (Manifold.wedgeOne I (ContinuousLinearMap.mul ℝ R) A
        (Manifold.wedgeOne I (ContinuousLinearMap.mul ℝ R) A A) g ![u, v, w]) := by
  rw [wessZuminoThreeForm_pullbackTraceForm_apply, Manifold.wedgeOne_apply_two,
    Manifold.wedgeOne_apply_one, Manifold.wedgeOne_apply_one, Manifold.wedgeOne_apply_one,
    hA, hA, hA]
  set a := f g⁻¹ * mvfderiv I f g u
  set b := f g⁻¹ * mvfderiv I f g v
  set c := f g⁻¹ * mvfderiv I f g w
  simp only [ContinuousLinearMap.mul_apply']
  have r1 : τ (b * (a * c)) = τ (a * (c * b)) := by rw [hτ, mul_assoc]
  have r2 : τ (b * (c * a)) = τ (a * (b * c)) := by rw [← mul_assoc, hτ]
  have r3 : τ (c * (a * b)) = τ (a * (b * c)) := by rw [hτ, mul_assoc]
  have r4 : τ (c * (b * a)) = τ (a * (c * b)) := by rw [← mul_assoc, hτ]
  simp only [mul_sub, map_sub, map_add, r1, r2, r3, r4]
  field_simp
  ring

/-- The three-form is linear in the invariant form. -/
theorem wessZuminoThreeForm_smul (r : ℝ) (P : InvariantQuadraticForm I G) :
    (r • P).wessZuminoThreeForm = r • P.wessZuminoThreeForm := by
  funext g
  ext v
  have h : ∀ x y : E, (r • P).trCLM x y = r * P.trCLM x y := fun _ _ => rfl
  show (48 * π ^ 2)⁻¹ * Manifold.wedgeOne I (r • P).trCLM (leftMaurerCartan I)
      (Manifold.wedgeOne I (lieBracketCLM I G) (leftMaurerCartan I) (leftMaurerCartan I)) g v =
    r * ((48 * π ^ 2)⁻¹ * Manifold.wedgeOne I P.trCLM (leftMaurerCartan I)
      (Manifold.wedgeOne I (lieBracketCLM I G) (leftMaurerCartan I) (leftMaurerCartan I)) g v)
  rw [Manifold.wedgeOne_apply, Manifold.wedgeOne_apply, ← mul_assoc, mul_comm r, mul_assoc]
  simp only [h, Finset.mul_sum, zsmul_eq_mul]
  exact Finset.sum_congr rfl fun i _ => by ring

/-! ### Chains -/

omit [FiniteDimensional ℝ E] [Group G] [LieGroup I ∞ G] [IsManifold (𝓡 2) ∞ S] in
/-- The image of an image. -/
theorem pushChain_comp {E' H' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
    [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'} {M : Type w} [TopologicalSpace M]
    [ChartedSpace H' M] {ι : S → M} (hι : ContMDiff (𝓡 2) J ∞ ι) {f : M → G}
    (hf : ContMDiff J I ∞ f) {g : S → G} (hg : ContMDiff (𝓡 2) I ∞ g) (h : g = f ∘ ι) (k : ℕ)
    (c : Manifold.SmoothSimplex (𝓡 2) S k →₀ ℤ) :
    Manifold.pushChain hf k (Manifold.pushChain hι k c) = Manifold.pushChain hg k c := by
  subst h
  exact (Finsupp.mapDomain_comp (f := Manifold.SmoothSimplex.map hι)
    (g := Manifold.SmoothSimplex.map hf)).symm

/-- An integer has class zero. -/
theorem coe_intCast_eq_zero (n : ℤ) : ((n : ℝ) : AddCircle (1 : ℝ)) = 0 :=
  (AddCircle.coe_eq_zero_iff (1 : ℝ)).2 ⟨n, by simp⟩

/-- Two numbers that differ by an integer have the same class. -/
theorem coe_eq_coe_of_sub_eq {x y : ℝ} {n : ℤ} (h : x - y = n) :
    (x : AddCircle (1 : ℝ)) = (y : AddCircle (1 : ℝ)) := by
  rw [← sub_eq_zero, ← AddCircle.coe_sub, h, coe_intCast_eq_zero]

omit [FiniteDimensional ℝ E] in
/-- Two cocycles of one class differ by a coboundary. -/
theorem exists_eq_add_coboundary {c c' : Manifold.smoothCocycles I G 2}
    (h : Manifold.smoothCohomology.mk c = Manifold.smoothCohomology.mk c') :
    ∃ ψ : (Manifold.SmoothSimplex I G 2 →₀ ℤ) →ₗ[ℤ] ℤ,
      ∀ B, c.1 B = c'.1 B + ψ (Manifold.chainBoundary 2 B) := by
  have h1 := (Submodule.Quotient.eq _).1 h
  rw [Submodule.submoduleOf, Submodule.mem_comap, Submodule.subtype_apply,
      Manifold.smoothCoboundaries, LinearMap.mem_range] at h1
  obtain ⟨ψ, hψ⟩ := h1
  refine ⟨ψ, fun B => ?_⟩
  have h2 := LinearMap.congr_fun hψ B
  simp only [LinearMap.lcomp_apply', LinearMap.comp_apply, Submodule.coe_sub,
    LinearMap.sub_apply] at h2
  linarith

/-! ### The term of a differential character -/

section Character

variable [CompactSpace G] [CompactSpace S] [T2Space S] {N : ℕ}
  (ρ : G →* Matrix.unitaryGroup (Fin N) ℂ)
  (hρ : ContMDiff I 𝓘(ℝ, Matrix (Fin N) (Fin N) ℂ) ∞
    fun g => (ρ g : Matrix (Fin N) (Fin N) ℂ))
  (k : ℤ) (φ : Manifold.smoothCohomology I G 2) (α : Manifold.differentialCharacters I G 2)
  (hα : Manifold.HasCharacteristicPair α
    ((k : ℝ) • unitaryTraceForm I ρ hρ).wessZuminoThreeForm φ)
  (o : Manifold.Orientation (𝓡 2) S) {g : S → G} (hg : ContMDiff (𝓡 2) I ∞ g)

/-- Where the image of the cycle bounds, the term is `∫_W Φ` modulo one. -/
theorem character_eq_filling (W : WessZuminoFilling o hg 1) :
    differentialCharacterWessZuminoTerm ρ hρ k φ α hα o hg W.cycle W.isFundamentalCycle =
      ((Manifold.chainIntegral I ((k : ℝ) • unitaryTraceForm I ρ hρ).wessZuminoThreeForm
        W.chain : ℝ) : AddCircle (1 : ℝ)) := by
  obtain ⟨T, c, -, hT, hB⟩ := hα
  refine (hT _ _).trans ?_
  rw [hB, W.boundary_chain, one_smul]
  exact coe_eq_coe_of_sub_eq (n := -c.1 W.chain) (by push_cast; ring)

/-- **Torsion**: where `n` copies of the image of the cycle bound, the term is
`(1/n) (∫_W Φ - ⟨c, W⟩)` modulo one for every cocycle `c` of the class. -/
theorem character_eq_torsion (c : Manifold.smoothCocycles I G 2)
    (hc : Manifold.smoothCohomology.mk c = φ) {n : ℕ} (W : WessZuminoFilling o hg n) :
    differentialCharacterWessZuminoTerm ρ hρ k φ α hα o hg W.cycle W.isFundamentalCycle =
      (((Manifold.chainIntegral I ((k : ℝ) • unitaryTraceForm I ρ hρ).wessZuminoThreeForm
        W.chain - (c.1 W.chain : ℝ)) / n : ℝ) : AddCircle (1 : ℝ)) := by
  obtain ⟨T, c₀, hc₀, hT, hB⟩ := hα
  obtain ⟨ψ, hψ⟩ := exists_eq_add_coboundary (hc.trans hc₀.symm)
  refine (hT _ _).trans ?_
  have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast W.isLeast_order.1.1.ne'
  refine coe_eq_coe_of_sub_eq (n := ψ (Manifold.pushChain hg 2 W.cycle)) ?_
  rw [hψ, hB, W.boundary_chain, map_nsmul, map_nsmul, nsmul_eq_mul, nsmul_eq_mul]
  push_cast
  field_simp
  ring

/-- The `n`-fold multiple of the term is `∫_W Φ` modulo one. -/
theorem character_nsmul_eq_filling {n : ℕ} (W : WessZuminoFilling o hg n) :
    n • differentialCharacterWessZuminoTerm ρ hρ k φ α hα o hg W.cycle W.isFundamentalCycle =
      ((Manifold.chainIntegral I ((k : ℝ) • unitaryTraceForm I ρ hρ).wessZuminoThreeForm
        W.chain : ℝ) : AddCircle (1 : ℝ)) := by
  obtain ⟨T, c, -, hT, hB⟩ := hα
  refine (congrArg (n • ·) (hT _ _)).trans ?_
  rw [hB, W.boundary_chain, ← AddCircle.coe_nsmul, map_nsmul, nsmul_eq_mul]
  exact coe_eq_coe_of_sub_eq (n := -c.1 W.chain) (by push_cast; ring)

/-- **Differences within a homotopy class**: if a chain `z` of a manifold `M` has boundary the
difference of two copies of the cycle, as `Σ × I` has, and a map of `M` restricts to the two
maps, the terms differ by the integral of the pull-back over `z`. -/
theorem character_sub_eq_cylinder {E' H' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
    [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'} {M : Type w} [TopologicalSpace M]
    [ChartedSpace H' M] [IsManifold J ∞ M] {ι₀ ι₁ : S → M} (hι₀ : ContMDiff (𝓡 2) J ∞ ι₀)
    (hι₁ : ContMDiff (𝓡 2) J ∞ ι₁) {gh : M → G} (hgh : ContMDiff J I ∞ gh) {g' : S → G}
    (hg' : ContMDiff (𝓡 2) I ∞ g') (h₀ : g = gh ∘ ι₀) (h₁ : g' = gh ∘ ι₁)
    (σ : Manifold.SmoothSimplex (𝓡 2) S 2 →₀ ℤ)
    (hσ : Manifold.IsFundamentalCycle o (Manifold.toSingularChain 2 σ))
    (z : Manifold.SmoothSimplex J M 3 →₀ ℤ)
    (hz : Manifold.chainBoundary 2 z =
      Manifold.pushChain hι₁ 2 σ - Manifold.pushChain hι₀ 2 σ) :
    differentialCharacterWessZuminoTerm ρ hρ k φ α hα o hg' σ hσ -
        differentialCharacterWessZuminoTerm ρ hρ k φ α hα o hg σ hσ =
      ((Manifold.chainIntegral J (Manifold.pullback J I gh
        ((k : ℝ) • unitaryTraceForm I ρ hρ).wessZuminoThreeForm) z : ℝ) :
          AddCircle (1 : ℝ)) := by
  obtain ⟨T, c, -, hT, hB⟩ := hα
  refine (congrArg₂ (· - ·) (hT _ _) (hT _ _)).trans ?_
  rw [← AddCircle.coe_sub, ← Manifold.chainIntegral_pushChain hgh, hB,
    Manifold.chainBoundary_pushChain, hz, map_sub, pushChain_comp hι₁ hgh hg' h₁,
    pushChain_comp hι₀ hgh hg h₀, map_sub]
  exact coe_eq_coe_of_sub_eq (n := -c.1 (Manifold.pushChain hgh 3 z)) (by push_cast; ring)

/-- A change of the fundamental cycle by the boundary of a smooth chain does not change the
term. -/
theorem character_eq_of_homologous (σ σ' : Manifold.SmoothSimplex (𝓡 2) S 2 →₀ ℤ)
    (hσ : Manifold.IsFundamentalCycle o (Manifold.toSingularChain 2 σ))
    (hσ' : Manifold.IsFundamentalCycle o (Manifold.toSingularChain 2 σ'))
    (b : Manifold.SmoothSimplex (𝓡 2) S 3 →₀ ℤ) (hb : σ' = σ + Manifold.chainBoundary 2 b) :
    differentialCharacterWessZuminoTerm ρ hρ k φ α hα o hg σ' hσ' =
      differentialCharacterWessZuminoTerm ρ hρ k φ α hα o hg σ hσ := by
  obtain ⟨T, c, -, hT, hB⟩ := hα
  refine (hT _ _).trans (Eq.trans ?_ (hT _ _).symm)
  have h := hB (Manifold.pushChain hg 3 b)
  rw [Manifold.chainIntegral_pushChain_eq_zero hg (by simp),
    Manifold.chainBoundary_pushChain] at h
  rw [hb, map_add, map_add]
  exact coe_eq_coe_of_sub_eq (n := -c.1 (Manifold.pushChain hg 3 b)) (by push_cast; linarith)

end Character

/-! ### The semisimple term -/

section Semisimple

variable [LieGroup I (minSmoothness ℝ 3) G] [CompactSpace G]
  [LieAlgebra.IsSemisimple ℝ (GroupLieAlgebra I G)] [CompactSpace S] [T2Space S]
  {N : ℕ} (ρ : G →* Matrix.unitaryGroup (Fin N) ℂ)
  (hρ : ContMDiff I 𝓘(ℝ, Matrix (Fin N) (Fin N) ℂ) ∞ fun g => (ρ g : Matrix (Fin N) (Fin N) ℂ))
  (k : ℤ) (φ : Manifold.smoothCohomology I G 2)
  (hφ : Manifold.HasRealImage φ ((k : ℝ) • unitaryTraceForm I ρ hρ).wessZuminoThreeForm)
  (o : Manifold.Orientation (𝓡 2) S) {g : S → G} (hg : ContMDiff (𝓡 2) I ∞ g)

/-- The term does not depend on the filling of a fundamental cycle or on the cocycle of the
class. -/
theorem semisimple_eq_of_cycle_eq (c c' : Manifold.smoothCocycles I G 2)
    (hc : Manifold.smoothCohomology.mk c = φ) (hc' : Manifold.smoothCohomology.mk c' = φ) {n : ℕ}
    (W W' : WessZuminoFilling o hg n) (he : W'.cycle = W.cycle) :
    semisimpleWessZuminoTerm ρ hρ k φ hφ c' hc' o hg W' =
      semisimpleWessZuminoTerm ρ hρ k φ hφ c hc o hg W := by
  obtain ⟨c₀, hc₀, hI⟩ := hφ
  obtain ⟨ψ, hψ⟩ := exists_eq_add_coboundary (hc.trans hc₀.symm)
  obtain ⟨ψ', hψ'⟩ := exists_eq_add_coboundary (hc'.trans hc₀.symm)
  have hz : Manifold.chainBoundary 2 (W'.chain - W.chain) = 0 := by
    rw [map_sub, W'.boundary_chain, W.boundary_chain, he, sub_self]
  have hI' := hI _ hz
  rw [map_sub, map_sub] at hI'
  push_cast at hI'
  have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast W.isLeast_order.1.1.ne'
  refine coe_eq_coe_of_sub_eq (n := ψ (Manifold.pushChain hg 2 W.cycle) -
    ψ' (Manifold.pushChain hg 2 W.cycle)) ?_
  rw [hψ, hψ', W'.boundary_chain, W.boundary_chain, he, map_nsmul, map_nsmul]
  push_cast
  rw [nsmul_eq_mul, nsmul_eq_mul]
  push_cast
  field_simp
  linarith

/-- The term is the value on the image of the cycle of every character with the pair. -/
theorem semisimple_eq_character (α : Manifold.differentialCharacters I G 2)
    (hα : Manifold.HasCharacteristicPair α
      ((k : ℝ) • unitaryTraceForm I ρ hρ).wessZuminoThreeForm φ)
    (c : Manifold.smoothCocycles I G 2) (hc : Manifold.smoothCohomology.mk c = φ) {n : ℕ}
    (W : WessZuminoFilling o hg n) :
    semisimpleWessZuminoTerm ρ hρ k φ hφ c hc o hg W =
      α.1 (pushFundamentalCycle hg W.cycle W.isFundamentalCycle) := by
  obtain ⟨T, c₀, hc₀, hT, hB⟩ := hα
  obtain ⟨ψ, hψ⟩ := exists_eq_add_coboundary (hc.trans hc₀.symm)
  refine Eq.trans ?_ (hT _ _).symm
  have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast W.isLeast_order.1.1.ne'
  refine coe_eq_coe_of_sub_eq (n := -ψ (Manifold.pushChain hg 2 W.cycle)) ?_
  rw [hψ, hB, W.boundary_chain, map_nsmul, map_nsmul, nsmul_eq_mul, nsmul_eq_mul]
  push_cast
  field_simp
  ring

/-- **Semisimple groups**: the term of a character is the semisimple term. -/
theorem character_eq_semisimple (α : Manifold.differentialCharacters I G 2)
    (hα : Manifold.HasCharacteristicPair α
      ((k : ℝ) • unitaryTraceForm I ρ hρ).wessZuminoThreeForm φ)
    (c : Manifold.smoothCocycles I G 2) (hc : Manifold.smoothCohomology.mk c = φ) {n : ℕ}
    (W : WessZuminoFilling o hg n) :
    semisimpleWessZuminoTerm ρ hρ k φ hφ c hc o hg W =
      differentialCharacterWessZuminoTerm ρ hρ k φ α hα o hg W.cycle W.isFundamentalCycle :=
  semisimple_eq_character ρ hρ k φ hφ o hg α hα c hc W

/-- A change of the fundamental cycle by the boundary of a smooth chain, with any filling of the
new cycle and any cocycle of the class, does not change the term. -/
theorem semisimple_eq_of_homologous (c c' : Manifold.smoothCocycles I G 2)
    (hc : Manifold.smoothCohomology.mk c = φ) (hc' : Manifold.smoothCohomology.mk c' = φ) {n : ℕ}
    (W W' : WessZuminoFilling o hg n) (b : Manifold.SmoothSimplex (𝓡 2) S 3 →₀ ℤ)
    (hb : W'.cycle = W.cycle + Manifold.chainBoundary 2 b) :
    semisimpleWessZuminoTerm ρ hρ k φ hφ c' hc' o hg W' =
      semisimpleWessZuminoTerm ρ hρ k φ hφ c hc o hg W := by
  obtain ⟨c₀, hc₀, hI⟩ := hφ
  obtain ⟨ψ, hψ⟩ := exists_eq_add_coboundary (hc.trans hc₀.symm)
  obtain ⟨ψ', hψ'⟩ := exists_eq_add_coboundary (hc'.trans hc₀.symm)
  have hz : Manifold.chainBoundary 2
      (W'.chain - W.chain - n • Manifold.pushChain hg 3 b) = 0 := by
    rw [map_sub, map_sub, map_nsmul, Manifold.chainBoundary_pushChain, W'.boundary_chain,
      W.boundary_chain, hb, map_add, nsmul_add, add_sub_cancel_left, sub_self]
  have hI' := hI _ hz
  rw [map_sub, map_sub, map_nsmul, map_sub, map_sub, map_nsmul,
    Manifold.chainIntegral_pushChain_eq_zero hg (by simp), nsmul_zero, sub_zero,
    nsmul_eq_mul] at hI'
  push_cast at hI'
  have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast W.isLeast_order.1.1.ne'
  refine coe_eq_coe_of_sub_eq (n := ψ (Manifold.pushChain hg 2 W.cycle) -
    ψ' (Manifold.pushChain hg 2 W'.cycle) - c₀.1 (Manifold.pushChain hg 3 b)) ?_
  rw [hψ, hψ', W'.boundary_chain, W.boundary_chain, map_nsmul, map_nsmul, nsmul_eq_mul,
    nsmul_eq_mul]
  push_cast
  field_simp
  linarith

/-- The `n`-fold multiple of the term is the integral over the filling, modulo one. -/
theorem nsmul_semisimple (c : Manifold.smoothCocycles I G 2)
    (hc : Manifold.smoothCohomology.mk c = φ) {n : ℕ} (W : WessZuminoFilling o hg n) :
    n • semisimpleWessZuminoTerm ρ hρ k φ hφ c hc o hg W =
      ((Manifold.chainIntegral I ((k : ℝ) • unitaryTraceForm I ρ hρ).wessZuminoThreeForm
        W.chain : ℝ) : AddCircle (1 : ℝ)) := by
  have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast W.isLeast_order.1.1.ne'
  rw [semisimpleWessZuminoTerm, ← AddCircle.coe_nsmul, nsmul_eq_mul]
  refine coe_eq_coe_of_sub_eq (n := -c.1 W.chain) ?_
  push_cast
  field_simp
  ring

end Semisimple

omit [FiniteDimensional ℝ E] in
/-- A singular integral cocycle gives a cocycle on smooth chains. -/
theorem comp_toSingularChain_mem_smoothCocycles (k : ℕ)
    (ψ : AlgebraicTopology.singularChain G (k + 1) →ₗ[ℤ] ℤ)
    (hψ : ∀ b, ψ (AlgebraicTopology.singularChainBoundary G (k + 2) b) = 0) :
    ψ ∘ₗ Manifold.toSingularChain (k + 1) ∈ Manifold.smoothCocycles I G k := by
  rw [Manifold.smoothCocycles, LinearMap.mem_ker]
  refine LinearMap.ext fun B => ?_
  show ψ (Manifold.toSingularChain (k + 1) (Manifold.chainBoundary (k + 1) B)) = 0
  rw [← Manifold.singularChainBoundary_toSingularChain]
  exact hψ _

/-! ### The choice of the fundamental cycle -/

section Cycles

variable {S₀ : Type} [TopologicalSpace S₀] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S₀]
  [IsManifold (𝓡 2) ∞ S₀] [CompactSpace S₀] [T2Space S₀] (o : Manifold.Orientation (𝓡 2) S₀)

/-- Any two smooth fundamental cycles of a closed oriented surface are smoothly homologous. -/
theorem exists_eq_add_chainBoundary {σ σ' : Manifold.SmoothSimplex (𝓡 2) S₀ 2 →₀ ℤ}
    (hσ : Manifold.IsFundamentalCycle o (Manifold.toSingularChain 2 σ))
    (hσ' : Manifold.IsFundamentalCycle o (Manifold.toSingularChain 2 σ')) :
    ∃ b : Manifold.SmoothSimplex (𝓡 2) S₀ 3 →₀ ℤ, σ' = σ + Manifold.chainBoundary 2 b := by
  obtain ⟨b, hb⟩ := Manifold.SmoothFundamentalCycle.exists_chainBoundary_eq_sub ⟨σ, hσ⟩ ⟨σ', hσ'⟩
  exact ⟨b, by rw [hb, add_sub_cancel]⟩

variable {g : S₀ → G} (hg : ContMDiff (𝓡 2) I ∞ g)

/-- **Well-definedness**: `⟨g^*α, [Σ]⟩` does not depend on the smooth fundamental cycle that
represents `[Σ]`. -/
theorem character_eq_of_isFundamentalCycle [CompactSpace G] {N : ℕ}
    (ρ : G →* Matrix.unitaryGroup (Fin N) ℂ)
    (hρ : ContMDiff I 𝓘(ℝ, Matrix (Fin N) (Fin N) ℂ) ∞
      fun g => (ρ g : Matrix (Fin N) (Fin N) ℂ))
    (k : ℤ) (φ : Manifold.smoothCohomology I G 2) (α : Manifold.differentialCharacters I G 2)
    (hα : Manifold.HasCharacteristicPair α
      ((k : ℝ) • unitaryTraceForm I ρ hρ).wessZuminoThreeForm φ)
    (σ σ' : Manifold.SmoothSimplex (𝓡 2) S₀ 2 →₀ ℤ)
    (hσ : Manifold.IsFundamentalCycle o (Manifold.toSingularChain 2 σ))
    (hσ' : Manifold.IsFundamentalCycle o (Manifold.toSingularChain 2 σ')) :
    differentialCharacterWessZuminoTerm ρ hρ k φ α hα o hg σ' hσ' =
      differentialCharacterWessZuminoTerm ρ hρ k φ α hα o hg σ hσ := by
  obtain ⟨b, hb⟩ := exists_eq_add_chainBoundary o hσ hσ'
  exact character_eq_of_homologous ρ hρ k φ α hα o hg σ σ' hσ hσ' b hb

/-- **Well-definedness**: the semisimple term does not depend on the fundamental cycle, the
filling or the cocycle of the class. -/
theorem semisimple_eq_of_filling [LieGroup I (minSmoothness ℝ 3) G] [CompactSpace G]
    [LieAlgebra.IsSemisimple ℝ (GroupLieAlgebra I G)] {N : ℕ}
    (ρ : G →* Matrix.unitaryGroup (Fin N) ℂ)
    (hρ : ContMDiff I 𝓘(ℝ, Matrix (Fin N) (Fin N) ℂ) ∞
      fun g => (ρ g : Matrix (Fin N) (Fin N) ℂ)) (k : ℤ)
    (φ : Manifold.smoothCohomology I G 2)
    (hφ : Manifold.HasRealImage φ ((k : ℝ) • unitaryTraceForm I ρ hρ).wessZuminoThreeForm)
    (c c' : Manifold.smoothCocycles I G 2)
    (hc : Manifold.smoothCohomology.mk c = φ) (hc' : Manifold.smoothCohomology.mk c' = φ) {n : ℕ}
    (W W' : WessZuminoFilling o hg n) :
    semisimpleWessZuminoTerm ρ hρ k φ hφ c' hc' o hg W' =
      semisimpleWessZuminoTerm ρ hρ k φ hφ c hc o hg W := by
  obtain ⟨b, hb⟩ := exists_eq_add_chainBoundary o W.isFundamentalCycle W'.isFundamentalCycle
  exact semisimple_eq_of_homologous ρ hρ k φ hφ o hg c c' hc hc' W W' b hb

end Cycles

/-! ### Fillings and the simply connected term -/

section SimplyConnected

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]
  {S : Type} [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]
  [IsManifold (𝓡 2) ∞ S] [CompactSpace S] [T2Space S] (o : Manifold.Orientation (𝓡 2) S)
  {g : S → G} (hg : ContMDiff (𝓡 2) I ∞ g)

omit [FiniteDimensional ℝ E] in
/-- The order of a filling is determined by the map. -/
theorem filling_order_eq {m n : ℕ} (W : WessZuminoFilling o hg m)
    (W' : WessZuminoFilling o hg n) : m = n := by
  obtain ⟨b, hb⟩ := exists_eq_add_chainBoundary o W.isFundamentalCycle W'.isFundamentalCycle
  have h : Manifold.pushChain hg 2 W'.cycle =
      Manifold.pushChain hg 2 W.cycle + Manifold.chainBoundary 2 (Manifold.pushChain hg 3 b) := by
    rw [hb, map_add, Manifold.chainBoundary_pushChain]
  refine le_antisymm
    (W.isLeast_order.2 ⟨W'.isLeast_order.1.1, W'.chain - n • Manifold.pushChain hg 3 b, ?_⟩)
    (W'.isLeast_order.2 ⟨W.isLeast_order.1.1, W.chain + m • Manifold.pushChain hg 3 b, ?_⟩)
  · rw [map_sub, map_nsmul, W'.boundary_chain, h, nsmul_add, add_sub_cancel_right]
  · rw [map_add, map_nsmul, W.boundary_chain, h, nsmul_add]

/-- **A map without fillings**: the identity of a closed Lie group of dimension two, such as a
torus, since no multiple of the fundamental cycle bounds. -/
theorem isEmpty_filling_id {T : Type} [TopologicalSpace T]
    [ChartedSpace (EuclideanSpace ℝ (Fin 2)) T] [Group T] [LieGroup (𝓡 2) ∞ T] [CompactSpace T]
    [T2Space T] (o : Manifold.Orientation (𝓡 2) T) (n : ℕ) :
    IsEmpty (WessZuminoFilling o (contMDiff_id (I := 𝓡 2) (M := T)) n) := by
  refine ⟨fun W => W.isFundamentalCycle.zsmul_ne_boundary (N := n)
    (by exact_mod_cast W.isLeast_order.1.1.ne') (Manifold.toSingularChain 3 W.chain) ?_⟩
  have h : Manifold.pushChain (contMDiff_id (I := 𝓡 2) (M := T)) 2 W.cycle = W.cycle :=
    Finsupp.mapDomain_id
  rw [Manifold.singularChainBoundary_toSingularChain, W.boundary_chain, h, map_nsmul,
    natCast_zsmul]

variable [T2Space G] [CompactSpace G] [SimplyConnectedSpace G] (P : InvariantQuadraticForm I G)
  (hP : Manifold.HasIntegralPeriods I P.wessZuminoThreeForm) (k : ℤ)

/-- **Well-definedness**: every filling of the map, whatever its fundamental cycle, computes the
term. -/
theorem simplyConnected_eq_filling (W : WessZuminoFilling o hg 1) :
    simplyConnectedWessZuminoTerm P hP k o hg =
      ((k * Manifold.chainIntegral I P.wessZuminoThreeForm W.chain : ℝ) : AddCircle (1 : ℝ)) := by
  let W' := (WessZuminoFilling.nonempty_of_simplyConnected o hg).some
  obtain ⟨b, hb⟩ := exists_eq_add_chainBoundary o W.isFundamentalCycle W'.isFundamentalCycle
  have hz : Manifold.chainBoundary 2
      (W'.chain - W.chain - Manifold.pushChain hg 3 b) = 0 := by
    rw [map_sub, map_sub, Manifold.chainBoundary_pushChain, W'.boundary_chain, W.boundary_chain,
      one_smul, one_smul, hb, map_add, add_sub_cancel_left, sub_self]
  obtain ⟨n, hn⟩ := hP _ hz
  rw [map_sub, map_sub,
    Manifold.chainIntegral_pushChain_eq_zero hg (by simp) P.wessZuminoThreeForm b, sub_zero] at hn
  refine coe_eq_coe_of_sub_eq (n := k * n) ?_
  push_cast
  rw [← hn]
  ring

/-- **The definition for a three-manifold**: if a manifold `M` with a map `ι` of `Σ` has a
chain `z` with `∂z = ι_* σ`, as a manifold with boundary `Σ` has, and `ĝ ι = g`, the term is
`k ∫_z ĝ^* Φ`. -/
theorem simplyConnected_eq_manifold {E' H' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
    [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'} {M : Type w} [TopologicalSpace M]
    [ChartedSpace H' M] [IsManifold J ∞ M] {ι : S → M} (hι : ContMDiff (𝓡 2) J ∞ ι) {gh : M → G}
    (hgh : ContMDiff J I ∞ gh) (hext : g = gh ∘ ι) (σ : Manifold.SmoothSimplex (𝓡 2) S 2 →₀ ℤ)
    (hσ : Manifold.IsFundamentalCycle o (Manifold.toSingularChain 2 σ))
    (z : Manifold.SmoothSimplex J M 3 →₀ ℤ)
    (hz : Manifold.chainBoundary 2 z = Manifold.pushChain hι 2 σ) :
    simplyConnectedWessZuminoTerm P hP k o hg =
      ((k * Manifold.chainIntegral J (Manifold.pullback J I gh P.wessZuminoThreeForm) z : ℝ) :
        AddCircle (1 : ℝ)) := by
  have h : Manifold.chainBoundary 2 (Manifold.pushChain hgh 3 z) =
      1 • Manifold.pushChain hg 2 σ := by
    rw [Manifold.chainBoundary_pushChain, hz, pushChain_comp hι hgh hg hext, one_smul]
  rw [simplyConnected_eq_filling o hg P hP k ⟨σ, hσ, _, h, ⟨one_pos, _, h⟩, fun _ hm => hm.1⟩,
    Manifold.chainIntegral_pushChain]

/-- A map that is constant on each component has term zero. -/
theorem simplyConnected_of_isLocallyConstant (hc : IsLocallyConstant g) :
    simplyConnectedWessZuminoTerm P hP k o hg = 0 := by
  obtain ⟨y⟩ := Manifold.SmoothFundamentalCycle.nonempty_surface o
  have h : Manifold.chainBoundary 2 (0 : Manifold.SmoothSimplex I G 3 →₀ ℤ) =
      1 • Manifold.pushChain hg 2 y.chain := by
    rw [map_zero, Manifold.pushChain_two_eq_zero_of_isLocallyConstant hg hc
      (chainBoundary_eq_zero_of_isFundamentalCycle y.isFundamentalCycle), smul_zero]
  rw [simplyConnected_eq_filling o hg P hP k
    ⟨y.chain, y.isFundamentalCycle, 0, h, ⟨one_pos, 0, h⟩, fun _ hm => hm.1⟩, map_zero, mul_zero,
    AddCircle.coe_zero]

/-- For a simply connected group the semisimple term is the simply connected term at level one. -/
theorem semisimple_eq_simplyConnected [LieGroup I (minSmoothness ℝ 3) G]
    [LieAlgebra.IsSemisimple ℝ (GroupLieAlgebra I G)] {N : ℕ}
    (ρ : G →* Matrix.unitaryGroup (Fin N) ℂ)
    (hρ : ContMDiff I 𝓘(ℝ, Matrix (Fin N) (Fin N) ℂ) ∞
      fun g => (ρ g : Matrix (Fin N) (Fin N) ℂ))
    (φ : Manifold.smoothCohomology I G 2)
    (hφ : Manifold.HasRealImage φ ((k : ℝ) • unitaryTraceForm I ρ hρ).wessZuminoThreeForm)
    (hP : Manifold.HasIntegralPeriods I ((k : ℝ) • unitaryTraceForm I ρ hρ).wessZuminoThreeForm)
    (c : Manifold.smoothCocycles I G 2) (hc : Manifold.smoothCohomology.mk c = φ)
    (W : WessZuminoFilling o hg 1) :
    semisimpleWessZuminoTerm ρ hρ k φ hφ c hc o hg W =
      simplyConnectedWessZuminoTerm ((k : ℝ) • unitaryTraceForm I ρ hρ) hP 1 o hg := by
  rw [simplyConnected_eq_filling o hg _ hP 1 W]
  exact coe_eq_coe_of_sub_eq (n := -c.1 W.chain) (by push_cast; ring)

end SimplyConnected

/-! ### The group `SU(2)` -/

section SU2

open Quaternion

attribute [local instance] fact_finrank_eq_three_add_one lieGroup_infty_unitSphere
  lieGroup_three_unitSphere Quaternion.simplyConnectedSpace_sphere isSimple_groupLieAlgebra

/-- The latitude ball as a filling. -/
def latitudeFilling (a : ℝ) :
    WessZuminoFilling (Manifold.sphereOrientation 2) (contMDiff_latitudeMap a) 1 where
  cycle := sphereCycle
  isFundamentalCycle := isFundamentalCycle_sphereCycle
  chain := Finsupp.single (latitudeBall a) 1
  boundary_chain := by rw [one_smul, chainBoundary_latitudeBall]
  isLeast_order := ⟨⟨one_pos, _, by rw [one_smul, chainBoundary_latitudeBall]⟩, fun _ h => h.1⟩

/-- The periods of the three-form of `SU(2)` are integers and one of them is `-1`. -/
theorem unitTrace_periods :
    Manifold.HasIntegralPeriods (𝓡 3) unitTrace.wessZuminoThreeForm ∧
      ∃ z : Manifold.SmoothSimplex (𝓡 3) (sphere (0 : ℍ[ℝ]) 1) 3 →₀ ℤ, Manifold.chainBoundary 2 z =
          0 ∧
        Manifold.chainIntegral (𝓡 3) unitTrace.wessZuminoThreeForm z = -1 := by
  refine ⟨hasIntegralPeriods_unitTrace, Finsupp.single (latitudeBall π) 1, ?_, ?_⟩
  · rw [chainBoundary_latitudeBall]
    have h : ∀ j : Fin 4, (sphereFace j).map (contMDiff_latitudeMap π) =
        (sphereFace 0).map (contMDiff_latitudeMap π) := fun j => by
      refine Subtype.ext (funext fun t => Subtype.ext ?_)
      show Real.cos π • (1 : ℍ[ℝ]) + Real.sin π • _ = Real.cos π • (1 : ℍ[ℝ]) + Real.sin π • _
      simp
    rw [sphereCycle, map_sum]
    simp only [map_smul, Manifold.pushChain_single, h, ← Finset.sum_smul]
    simp [Fin.sum_univ_four]
  · rw [chainIntegral_latitudeBall]
    simp [Real.pi_ne_zero]

/-- Half of the normalised trace form does not have integral periods. -/
theorem not_hasIntegralPeriods_half :
    ¬ Manifold.HasIntegralPeriods (𝓡 3) ((1 / 2 : ℝ) • unitTrace).wessZuminoThreeForm := by
  intro h
  obtain ⟨-, z, hz, hv⟩ := unitTrace_periods
  obtain ⟨n, hn⟩ := h z hz
  rw [wessZuminoThreeForm_smul, Manifold.chainIntegral_const_smul, hv] at hn
  have h2 : ((2 * n : ℤ) : ℝ) = ((-1 : ℤ) : ℝ) := by push_cast; linarith
  have h3 : 2 * n = -1 := by exact_mod_cast h2
  omega

/-- There is a character with curvature the three-form at level one, and its class is not
zero. -/
theorem exists_character_unitTrace :
    ∃ (α : Manifold.differentialCharacters (𝓡 3) (sphere (0 : ℍ[ℝ]) 1) 2)
      (φ : Manifold.smoothCohomology (𝓡 3) (sphere (0 : ℍ[ℝ]) 1) 2),
      Manifold.HasCharacteristicPair α
        (((1 : ℤ) : ℝ) • unitTrace).wessZuminoThreeForm φ ∧
        Manifold.HasRealImage φ unitTrace.wessZuminoThreeForm ∧ φ ≠ 0 := by
  obtain ⟨α, φ, h1, h2⟩ := exists_hasCharacteristicPair_unitTrace
  refine ⟨α, φ, by rwa [Int.cast_one, one_smul], h2, fun h0 => ?_⟩
  obtain ⟨c, hc, hI⟩ := h2
  obtain ⟨ψ, hψ⟩ := exists_eq_add_coboundary
    (show Manifold.smoothCohomology.mk c = Manifold.smoothCohomology.mk 0 from
      (hc.trans h0).trans (Submodule.Quotient.mk_zero _).symm)
  obtain ⟨-, z, hz, hv⟩ := unitTrace_periods
  have := hI z hz
  rw [hv, hψ, hz, map_zero] at this
  norm_num at this

/-- A latitude sphere has fillings, and all of them have order one. -/
theorem nonempty_filling_latitude_iff (a : ℝ) (n : ℕ) :
    Nonempty (WessZuminoFilling (Manifold.sphereOrientation 2) (contMDiff_latitudeMap a) n) ↔
      n = 1 :=
  ⟨fun ⟨W⟩ => filling_order_eq _ _ W (latitudeFilling a), fun h => h ▸ ⟨latitudeFilling a⟩⟩

/-- The simply connected term of a latitude sphere. -/
theorem simplyConnected_latitude (a : ℝ) (k : ℤ) :
    simplyConnectedWessZuminoTerm unitTrace hasIntegralPeriods_unitTrace k
        (Manifold.sphereOrientation 2) (contMDiff_latitudeMap a) =
      ((k * -((a - Real.sin a * Real.cos a) / π) : ℝ) : AddCircle (1 : ℝ)) := by
  rw [simplyConnected_eq_filling _ _ _ _ _ (latitudeFilling a)]
  exact congrArg (fun x : ℝ => ((k * x : ℝ) : AddCircle (1 : ℝ))) (chainIntegral_latitudeBall a)

/-- At level one the equator has the term `1/2`, which is not zero. -/
theorem simplyConnected_equator :
    simplyConnectedWessZuminoTerm unitTrace hasIntegralPeriods_unitTrace 1
        (Manifold.sphereOrientation 2) (contMDiff_latitudeMap (π / 2)) =
      ((1 / 2 : ℝ) : AddCircle (1 : ℝ)) ∧
      ((1 / 2 : ℝ) : AddCircle (1 : ℝ)) ≠ 0 := by
  refine ⟨?_, fun h => ?_⟩
  · rw [simplyConnected_latitude]
    refine coe_eq_coe_of_sub_eq (n := -1) ?_
    rw [Real.sin_pi_div_two, Real.cos_pi_div_two]
    field_simp
    push_cast
    ring
  · obtain ⟨n, hn⟩ := (AddCircle.coe_eq_zero_iff (1 : ℝ)).1 h
    have h2 : ((2 * n : ℤ) : ℝ) = ((1 : ℤ) : ℝ) := by
      simp only [zsmul_eq_mul, mul_one] at hn
      push_cast
      linarith
    have h3 : 2 * n = 1 := by exact_mod_cast h2
    omega

/-- At the angle `π/4` the term at level one is not its negative. -/
theorem simplyConnected_quarter :
    simplyConnectedWessZuminoTerm unitTrace hasIntegralPeriods_unitTrace 1
        (Manifold.sphereOrientation 2) (contMDiff_latitudeMap (π / 4)) =
      ((1 / (2 * π) - 1 / 4 : ℝ) : AddCircle (1 : ℝ)) ∧
      ((1 / (2 * π) - 1 / 4 : ℝ) : AddCircle (1 : ℝ)) ≠
        -((1 / (2 * π) - 1 / 4 : ℝ) : AddCircle (1 : ℝ)) := by
  refine ⟨?_, fun h => ?_⟩
  · rw [simplyConnected_latitude]
    refine congrArg (fun x : ℝ => (x : AddCircle (1 : ℝ))) ?_
    rw [Real.sin_pi_div_four, Real.cos_pi_div_four]
    have h2 : √2 * √2 = 2 := Real.mul_self_sqrt (by norm_num)
    field_simp
    push_cast
    linear_combination 4 * h2
  · rw [eq_neg_iff_add_eq_zero, ← AddCircle.coe_add, AddCircle.coe_eq_zero_iff] at h
    obtain ⟨n, hn⟩ := h
    rw [zsmul_eq_mul, mul_one] at hn
    refine irrational_pi ⟨1 / ((n : ℚ) + 1 / 2), ?_⟩
    have h1 : (n : ℝ) + 1 / 2 = 1 / π := by
      rw [hn]
      field_simp
      ring
    push_cast
    rw [h1, one_div_one_div]

/-- Every character with the pair of level one gives the latitude sphere the same value. -/
theorem character_latitude (a : ℝ)
    (α : Manifold.differentialCharacters (𝓡 3) (sphere (0 : ℍ[ℝ]) 1) 2)
    (φ : Manifold.smoothCohomology (𝓡 3) (sphere (0 : ℍ[ℝ]) 1) 2)
    (hα : Manifold.HasCharacteristicPair α
      (((1 : ℤ) : ℝ) • unitTrace).wessZuminoThreeForm φ) :
    differentialCharacterWessZuminoTerm unitaryHom contMDiff_unitaryHom 1 φ α hα
        (Manifold.sphereOrientation 2) (contMDiff_latitudeMap a) sphereCycle
        isFundamentalCycle_sphereCycle =
      ((-((a - Real.sin a * Real.cos a) / π) : ℝ) : AddCircle (1 : ℝ)) := by
  refine (character_eq_filling unitaryHom contMDiff_unitaryHom 1 φ α hα _ _
    (latitudeFilling a)).trans ?_
  refine congrArg (fun x : ℝ => (x : AddCircle (1 : ℝ))) ?_
  show Manifold.chainIntegral (𝓡 3) (((1 : ℤ) : ℝ) • unitTrace).wessZuminoThreeForm
    (Finsupp.single (latitudeBall a) 1) = _
  rw [Int.cast_one, one_smul, chainIntegral_latitudeBall]

/-- At level `k` every character with the pair gives the latitude sphere `k` times that value. -/
theorem character_latitude_level (a : ℝ) (k : ℤ)
    (α : Manifold.differentialCharacters (𝓡 3) (sphere (0 : ℍ[ℝ]) 1) 2)
    (φ : Manifold.smoothCohomology (𝓡 3) (sphere (0 : ℍ[ℝ]) 1) 2)
    (hα : Manifold.HasCharacteristicPair α
      ((k : ℝ) • unitTrace).wessZuminoThreeForm φ) :
    differentialCharacterWessZuminoTerm unitaryHom contMDiff_unitaryHom k φ α hα
        (Manifold.sphereOrientation 2) (contMDiff_latitudeMap a) sphereCycle
        isFundamentalCycle_sphereCycle =
      ((k * -((a - Real.sin a * Real.cos a) / π) : ℝ) : AddCircle (1 : ℝ)) := by
  refine (character_eq_filling unitaryHom contMDiff_unitaryHom k φ α hα _ _
    (latitudeFilling a)).trans ?_
  refine congrArg (fun x : ℝ => (x : AddCircle (1 : ℝ))) ?_
  show Manifold.chainIntegral (𝓡 3) ((k : ℝ) • unitTrace).wessZuminoThreeForm
    (Finsupp.single (latitudeBall a) 1) = _
  rw [wessZuminoThreeForm_smul, Manifold.chainIntegral_const_smul, chainIntegral_latitudeBall]

/-- The semisimple term of a latitude sphere, for every filling and every class with the three-form
as real image. -/
theorem semisimple_latitude (a : ℝ)
    (φ : Manifold.smoothCohomology (𝓡 3) (sphere (0 : ℍ[ℝ]) 1) 2)
    (hφ : Manifold.HasRealImage φ (((1 : ℤ) : ℝ) • unitTrace).wessZuminoThreeForm)
    (c : Manifold.smoothCocycles (𝓡 3) (sphere (0 : ℍ[ℝ]) 1) 2)
    (hc : Manifold.smoothCohomology.mk c = φ)
    (W : WessZuminoFilling (Manifold.sphereOrientation 2) (contMDiff_latitudeMap a) 1) :
    semisimpleWessZuminoTerm unitaryHom contMDiff_unitaryHom 1 φ hφ c hc
        (Manifold.sphereOrientation 2) (contMDiff_latitudeMap a) W =
      ((-((a - Real.sin a * Real.cos a) / π) : ℝ) : AddCircle (1 : ℝ)) := by
  have h1 : (((1 : ℤ) : ℝ) • unitTrace).wessZuminoThreeForm = unitTrace.wessZuminoThreeForm := by
    rw [Int.cast_one, one_smul]
  have hP : Manifold.HasIntegralPeriods (𝓡 3) (((1 : ℤ) : ℝ) • unitTrace).wessZuminoThreeForm :=
    h1 ▸ hasIntegralPeriods_unitTrace
  refine (semisimple_eq_simplyConnected _ _ 1 unitaryHom contMDiff_unitaryHom φ hφ hP c hc W).trans
    ((simplyConnected_eq_filling _ _ _ hP 1 (latitudeFilling a)).trans ?_)
  refine congrArg (fun x : ℝ => (x : AddCircle (1 : ℝ))) ?_
  show ((1 : ℤ) : ℝ) * Manifold.chainIntegral (𝓡 3)
    (((1 : ℤ) : ℝ) • unitTrace).wessZuminoThreeForm (Finsupp.single (latitudeBall a) 1) = _
  rw [h1, chainIntegral_latitudeBall, Int.cast_one, one_mul]

/-- At level zero, with the zero class, the semisimple term of every latitude sphere vanishes. -/
theorem semisimple_latitude_level_zero (a : ℝ)
    (hφ : Manifold.HasRealImage (0 : Manifold.smoothCohomology (𝓡 3) (sphere (0 : ℍ[ℝ]) 1) 2)
      (((0 : ℤ) : ℝ) • unitTrace).wessZuminoThreeForm)
    (W : WessZuminoFilling (Manifold.sphereOrientation 2) (contMDiff_latitudeMap a) 1) :
    semisimpleWessZuminoTerm unitaryHom contMDiff_unitaryHom 0 0 hφ 0 rfl
        (Manifold.sphereOrientation 2) (contMDiff_latitudeMap a) W = 0 := by
  have h0 : (((0 : ℤ) : ℝ) • unitTrace).wessZuminoThreeForm = 0 := by
    rw [Int.cast_zero]
    exact (wessZuminoThreeForm_smul (0 : ℝ) unitTrace).trans (zero_smul ℝ _)
  show (((Manifold.chainIntegral (𝓡 3) (((0 : ℤ) : ℝ) • unitTrace).wessZuminoThreeForm W.chain -
    (((0 : Manifold.smoothCocycles (𝓡 3) (sphere (0 : ℍ[ℝ]) 1) 2).1 W.chain : ℤ) : ℝ)) /
      ((1 : ℕ) : ℝ) : ℝ) : AddCircle (1 : ℝ)) = 0
  rw [h0, Manifold.chainIntegral_zero]
  simp

/-- On `SU(2)` there are a class and a character with the pair of level one, and with them the
term of a latitude sphere has the value of the integral over the ball. -/
theorem exists_character_latitude (a : ℝ) :
    ∃ (φ : Manifold.smoothCohomology (𝓡 3) (sphere (0 : ℍ[ℝ]) 1) 2)
      (α : Manifold.differentialCharacters (𝓡 3) (sphere (0 : ℍ[ℝ]) 1) 2)
      (hα : Manifold.HasCharacteristicPair α
        (((1 : ℤ) : ℝ) • unitTrace).wessZuminoThreeForm φ),
      differentialCharacterWessZuminoTerm unitaryHom contMDiff_unitaryHom 1 φ α hα
          (Manifold.sphereOrientation 2) (contMDiff_latitudeMap a) sphereCycle
          isFundamentalCycle_sphereCycle =
        ((-((a - Real.sin a * Real.cos a) / π) : ℝ) : AddCircle (1 : ℝ)) := by
  obtain ⟨α, φ, hα, -, -⟩ := exists_character_unitTrace
  exact ⟨φ, α, hα, character_latitude a α φ hα⟩

/-- On `SU(2)` there are a class with the real image of the three-form and a cocycle of it, and
with them the semisimple term of a latitude sphere, filled by the latitude ball, has that value. -/
theorem exists_semisimple_latitude (a : ℝ) :
    ∃ (φ : Manifold.smoothCohomology (𝓡 3) (sphere (0 : ℍ[ℝ]) 1) 2)
      (hφ : Manifold.HasRealImage φ (((1 : ℤ) : ℝ) • unitTrace).wessZuminoThreeForm)
      (c : Manifold.smoothCocycles (𝓡 3) (sphere (0 : ℍ[ℝ]) 1) 2)
      (hc : Manifold.smoothCohomology.mk c = φ),
      φ ≠ 0 ∧ semisimpleWessZuminoTerm unitaryHom contMDiff_unitaryHom 1 φ hφ c hc
          (Manifold.sphereOrientation 2) (contMDiff_latitudeMap a) (latitudeFilling a) =
        ((-((a - Real.sin a * Real.cos a) / π) : ℝ) : AddCircle (1 : ℝ)) := by
  obtain ⟨-, φ, -, hφ₀, hne⟩ := exists_character_unitTrace
  have hφ : Manifold.HasRealImage φ (((1 : ℤ) : ℝ) • unitTrace).wessZuminoThreeForm := by
    rw [Int.cast_one, one_smul]
    exact hφ₀
  obtain ⟨c, hc, -⟩ := id hφ₀
  exact ⟨φ, hφ, c, hc, hne, semisimple_latitude a φ hφ c hc (latitudeFilling a)⟩

end SU2

end LieGroup.WessZuminoSanity

end
