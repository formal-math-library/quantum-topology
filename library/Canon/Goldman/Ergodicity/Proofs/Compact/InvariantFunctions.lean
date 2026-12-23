/-
Functions in finite dimensional translation invariant spaces fixed by a closed subgroup.
-/
import Canon.Lemmas.Topology.CompactGroupSeparation
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Topology.ContinuousMap.StoneWeierstrass

/-!
# A closed subgroup is detected by countably many representations

In a compact group of matrices the polynomials in the entries of degree at most `k` form a finite
dimensional space invariant under translations, and together they are dense.  So a closed proper
subgroup fixes a vector, not fixed by the group, in one of countably many representations: the
average over the subgroup of a polynomial close to a function separating two of its cosets.

## Main results

* `Goldman.CompactErgodicity.exists_detecting_representations`: the countably many
  representations.
-/

open MeasureTheory Matrix
open scoped Pointwise

noncomputable section

namespace Goldman.CompactErgodicity

variable {Q : Type*} [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q]

/-- A finite dimensional invariant space of functions is a matrix representation in which a
function gives a vector with the same stabiliser. -/
theorem exists_matrix_representation (V : Submodule ℝ C(Q, ℝ)) [FiniteDimensional ℝ V]
    (hV : ∀ a, ∀ f ∈ V, CompactGroup.translate a f ∈ V) :
    ∃ (d : ℕ) (σ : Q →* Matrix (Fin d) (Fin d) ℂ), Continuous σ ∧
      ∀ f ∈ V, ∃ v : Fin d → ℂ, ∀ g, σ g *ᵥ v = v ↔ CompactGroup.translate g f = f := by
  let b := Module.finBasis ℝ V
  let T : Q →* Module.End ℝ V :=
    { toFun := fun g => (CompactGroup.translate g).toLinearMap.restrict (hV g)
      map_one' := LinearMap.ext fun f => Subtype.ext (CompactGroup.translate_one _)
      map_mul' := fun g h => LinearMap.ext fun f => Subtype.ext
        (CompactGroup.translate_mul g h _) }
  let σ : Q →* Matrix (Fin (Module.finrank ℝ V)) (Fin (Module.finrank ℝ V)) ℂ :=
    (Complex.ofRealHom.mapMatrix.toMonoidHom).comp
      ((LinearMap.toMatrixAlgEquiv b).toMonoidHom.comp T)
  refine ⟨_, σ, continuous_matrix fun i j => ?_, fun f hf =>
    ⟨fun i => (b.repr ⟨f, hf⟩ i : ℂ), fun g => ?_⟩⟩
  · show Continuous fun g => ((LinearMap.toMatrixAlgEquiv b (T g) i j : ℝ) : ℂ)
    simp only [LinearMap.toMatrixAlgEquiv_apply]
    exact Complex.continuous_ofReal.comp ((b.coord i).continuous_of_finiteDimensional.comp
      ((CompactGroup.continuous_translate _).subtype_mk _))
  · have h : σ g *ᵥ (fun i => (b.repr ⟨f, hf⟩ i : ℂ)) =
        fun i => (b.repr (T g ⟨f, hf⟩) i : ℂ) := by
      funext i
      show ((LinearMap.toMatrix b b (T g)).map Complex.ofRealHom *ᵥ
        (Complex.ofRealHom ∘ b.repr ⟨f, hf⟩)) i = _
      rw [← RingHom.map_mulVec, LinearMap.toMatrix_mulVec_repr]
      rfl
    rw [h, funext_iff]
    simp only [Complex.ofReal_inj]
    refine (Finsupp.ext_iff.symm.trans b.repr.injective.eq_iff).trans ?_
    exact Subtype.ext_iff

variable [CompactSpace Q] [T2Space Q]

omit [T2Space Q] in
/-- Averaging over a closed subgroup in a finite dimensional invariant space. -/
theorem exists_fixed_average (H : Subgroup Q) (hH : IsClosed (H : Set Q))
    (V : Submodule ℝ C(Q, ℝ)) [FiniteDimensional ℝ V]
    (hV : ∀ a, ∀ f ∈ V, CompactGroup.translate a f ∈ V) {p : C(Q, ℝ)} (hp : p ∈ V) :
    ∃ q ∈ V, (∀ h ∈ H, CompactGroup.translate h q = q) ∧
      ∀ (x : Q) (c ε : ℝ), (∀ h ∈ H, |p (h * x) - c| ≤ ε) → |q x - c| ≤ ε := by
  have : CompactSpace H := isCompact_iff_compactSpace.mp hH.isCompact
  let : MeasurableSpace H := borel H
  have : BorelSpace H := ⟨rfl⟩
  let μ : Measure H := Measure.haarMeasure ⊤
  have : IsProbabilityMeasure μ := ⟨by simpa using Measure.haarMeasure_self (K₀ := ⊤) (G := H)⟩
  have : CompleteSpace V := FiniteDimensional.complete ℝ V
  let F : H → V := fun h => ⟨CompactGroup.translate (h : Q) p, hV _ _ hp⟩
  have hF : Continuous F :=
    ((CompactGroup.continuous_translate p).comp continuous_subtype_val).subtype_mk _
  have hFi : Integrable F μ := hF.integrable_of_hasCompactSupport (.of_compactSpace _)
  let j : V →L[ℝ] C(Q, ℝ) := V.subtypeL
  have hint : ((∫ h, F h ∂μ : V) : C(Q, ℝ)) = ∫ h, CompactGroup.translate (h : Q) p ∂μ :=
    (j.integral_comp_comm (𝕜 := ℝ) hFi).symm
  have hPi : Integrable (fun h : H => CompactGroup.translate (h : Q) p) μ :=
    ((CompactGroup.continuous_translate p).comp
      continuous_subtype_val).integrable_of_hasCompactSupport (.of_compactSpace _)
  refine ⟨(∫ h, F h ∂μ : V), (∫ h, F h ∂μ).2, fun k hk => ?_, fun x c ε hx => ?_⟩
  · rw [hint, ← (CompactGroup.translate k).integral_comp_comm (𝕜 := ℝ) hPi]
    simp_rw [← CompactGroup.translate_mul]
    exact integral_mul_left_eq_self (fun h : H => CompactGroup.translate (h : Q) p) ⟨k, hk⟩
  · have he : ((∫ h, F h ∂μ : V) : C(Q, ℝ)) x = ∫ h : H, p ((h : Q)⁻¹ * x) ∂μ := by
      rw [hint, ContinuousMap.integral_apply hPi]
      rfl
    have hi : Integrable (fun h : H => p ((h : Q)⁻¹ * x)) μ :=
      (show Continuous fun h : H => p ((h : Q)⁻¹ * x) by fun_prop).integrable_of_hasCompactSupport
        (.of_compactSpace _)
    rw [he, ← Real.norm_eq_abs]
    calc ‖(∫ h : H, p ((h : Q)⁻¹ * x) ∂μ) - c‖
        = ‖∫ h : H, (p ((h : Q)⁻¹ * x) - c) ∂μ‖ := by
          rw [integral_sub hi (integrable_const c), integral_const, probReal_univ, one_smul]
      _ ≤ ∫ _, ε ∂μ := norm_integral_le_of_norm_le (integrable_const ε)
          (.of_forall fun h => hx _ (H.inv_mem h.2))
      _ = ε := by rw [integral_const, probReal_univ, one_smul]

/-- **Detecting proper closed subgroups.** A compact group of matrices has countably many matrix
representations such that every closed subgroup other than the group fixes, in one of them, a
vector that the group does not fix. -/
theorem exists_detecting_representations {n : Type*} [Fintype n] [DecidableEq n]
    {ι : Q →* Matrix n n ℂ} (hι : Continuous ι) (hinj : Function.Injective ι) :
    ∃ (d : ℕ → ℕ) (σ : ∀ k, Q →* Matrix (Fin (d k)) (Fin (d k)) ℂ), (∀ k, Continuous (σ k)) ∧
      ∀ H : Subgroup Q, IsClosed (H : Set Q) → H ≠ ⊤ →
        ∃ k v, (∀ h ∈ H, σ k h *ᵥ v = v) ∧ ∃ g, σ k g *ᵥ v ≠ v := by
  -- the polynomials of degree at most one in the entries, and those of degree at most `k`
  let L : (Matrix n n ℂ →ₗ[ℝ] ℝ) × ℝ →ₗ[ℝ] C(Q, ℝ) :=
    { toFun := fun p => ⟨fun x => p.1 (ι x) + p.2,
        (p.1.continuous_of_finiteDimensional.comp hι).add continuous_const⟩
      map_add' := fun p q => ContinuousMap.ext fun x => by
        simp only [Prod.fst_add, Prod.snd_add, LinearMap.add_apply, ContinuousMap.coe_mk,
          ContinuousMap.add_apply]
        ring
      map_smul' := fun c p => ContinuousMap.ext fun x => by simp [mul_add] }
  let V₀ : Submodule ℝ C(Q, ℝ) := LinearMap.range L
  have h1 : (1 : Submodule ℝ C(Q, ℝ)) ≤ V₀ := Submodule.one_le.2 ⟨(0, 1), by ext x; simp [L]⟩
  have hfg : ∀ k, FiniteDimensional ℝ ↥(V₀ ^ k) := fun k =>
    Module.Finite.iff_fg.2 ((Module.Finite.iff_fg.1 inferInstance).pow k)
  have hinv₀ : ∀ a, ∀ f ∈ V₀, CompactGroup.translate a f ∈ V₀ := by
    rintro a _ ⟨⟨l, r⟩, rfl⟩
    exact ⟨(l.comp (LinearMap.mulLeft ℝ (ι a⁻¹)), r), by ext x; simp [L]⟩
  have hinv : ∀ k a, ∀ f ∈ V₀ ^ k, CompactGroup.translate a f ∈ V₀ ^ k := by
    intro k a f hf
    let φ : C(Q, ℝ) →ₐ[ℝ] C(Q, ℝ) :=
      ContinuousMap.compRightAlgHom ℝ ℝ ⟨fun x => a⁻¹ * x, by fun_prop⟩
    have h : (V₀ ^ k).map φ.toLinearMap ≤ V₀ ^ k := by
      rw [Submodule.map_pow]
      refine pow_le_pow_left' ?_ k
      rintro _ ⟨g, hg, rfl⟩
      exact hinv₀ a g hg
    exact h ⟨f, hf, rfl⟩
  choose d σ hσ hvec using fun k =>
    have := hfg k
    exists_matrix_representation (V₀ ^ k) (hinv k)
  refine ⟨d, σ, hσ, fun H hH hne => ?_⟩
  obtain ⟨x, hx⟩ : ∃ x, x ∉ H := by
    by_contra! h
    exact hne ((Subgroup.eq_top_iff' H).2 h)
  -- a polynomial separating two cosets
  have hdisj : Disjoint (H : Set Q) ((· * x) '' (H : Set Q)) := Set.disjoint_left.2 <| by
    rintro _ hy ⟨h, hh, rfl⟩
    exact hx ((H.mul_mem_cancel_left hh).1 hy)
  obtain ⟨u, hu0, hu1, -⟩ := exists_continuous_zero_one_of_isClosed hH
    (hH.isCompact.image (continuous_mul_const x)).isClosed hdisj
  have hsep : (Algebra.adjoin ℝ (V₀ : Set C(Q, ℝ))).SeparatesPoints := by
    intro y z hyz
    obtain ⟨l, hl⟩ : ∃ l : Matrix n n ℂ →ₗ[ℝ] ℝ, l (ι y - ι z) ≠ 0 := by
      by_contra! h
      exact hyz (hinj (sub_eq_zero.1 ((Module.forall_dual_apply_eq_zero_iff ℝ _).1 h)))
    refine ⟨_, ⟨_, Algebra.subset_adjoin ⟨(l, 0), rfl⟩, rfl⟩, ?_⟩
    simpa [L, sub_eq_zero] using hl
  obtain ⟨⟨p, hp⟩, hpu⟩ := ContinuousMap.exists_mem_subalgebra_near_continuousMap_of_separatesPoints
    _ hsep u (1 / 4) (by norm_num)
  obtain ⟨k, hk⟩ : ∃ k, p ∈ V₀ ^ k := by
    clear hpu
    have hmono : ∀ i j : ℕ, i ≤ j → V₀ ^ i ≤ V₀ ^ j := fun i j h => pow_le_pow_right' h1 h
    induction hp using Algebra.adjoin_induction with
    | mem f hf => exact ⟨1, by rwa [pow_one]⟩
    | algebraMap r => exact ⟨0, by rw [pow_zero]; exact Submodule.algebraMap_mem r⟩
    | add f g _ _ hf hg =>
      obtain ⟨⟨i, hi⟩, j, hj⟩ := And.intro hf hg
      exact ⟨max i j, add_mem (hmono _ _ (le_max_left i j) hi) (hmono _ _ (le_max_right i j) hj)⟩
    | mul f g _ _ hf hg =>
      obtain ⟨⟨i, hi⟩, j, hj⟩ := And.intro hf hg
      exact ⟨i + j, pow_add V₀ i j ▸ Submodule.mul_mem_mul hi hj⟩
  have := hfg k
  obtain ⟨q, hq, hfix, hval⟩ := exists_fixed_average H hH (V₀ ^ k) (hinv k) hk
  obtain ⟨v, hv⟩ := hvec k q hq
  refine ⟨k, v, fun h hh => (hv h).2 (hfix h hh), x⁻¹, fun hg => ?_⟩
  have hnear : ∀ y, |p y - u y| ≤ 1 / 4 := fun y => by
    simpa [Real.norm_eq_abs] using
      ((p - u).norm_coe_le_norm y).trans hpu.le
  have hA : |q 1 - 0| ≤ 1 / 4 := hval 1 0 _ fun h hh => by
    simpa [hu0 (show h ∈ (H : Set Q) from hh)] using hnear h
  have hB : |q x - 1| ≤ 1 / 4 := hval x 1 _ fun h hh => by
    simpa [hu1 ⟨h, hh, rfl⟩] using hnear (h * x)
  have he : q x = q 1 := by simpa using DFunLike.congr_fun ((hv x⁻¹).1 hg) 1
  rw [he] at hB
  linarith [(abs_le.1 hA).2, (abs_le.1 hB).1]

end Goldman.CompactErgodicity
