import Canon.Lemmas.Analysis.Complex.QuasiPolynomial
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
# Derivations of vector valued quasipolynomials

A derivation of quasipolynomials acts coordinatewise on the maps into a finite-dimensional space
with quasipolynomial coordinates, commutes with linear maps and obeys the Leibniz rule for
bilinear maps.

## Main results

* `Complex.QuasiPolynomial.exists_hasDerivation`: maps with a finite-dimensional span of
  translates.
* `Complex.QuasiPolynomial.HasDerivation.bilin`: the Leibniz rule.
* `Complex.QuasiPolynomial.HasDerivation.exists_coeff`: the coefficients of an eigenmap.
-/

noncomputable section

open Module Polynomial

namespace Complex.QuasiPolynomial

open AddMonoidAlgebra

/-- The function of a quasipolynomial as a sum over a set containing its exponents. -/
theorem eval_eq_sum (a : QuasiPolynomial) {s : Finset ℂ} (hs : a.coeff.support ⊆ s) (u : ℂ) :
    eval a u = ∑ μ ∈ s, exp (μ * u) * (a.coeff μ).eval u := by
  have h : a = ∑ μ ∈ s, single μ (a.coeff μ) := by
    refine coeff_inj.mp ?_
    rw [AddMonoidAlgebra.coeff_sum]
    simp only [coeff_single]
    rw [← Finsupp.sum_of_support_subset _ hs (fun μ p ↦ Finsupp.single μ p) (by simp),
      Finsupp.sum_single]
  conv_lhs => rw [h]
  rw [map_sum, Finset.sum_apply]
  exact Finset.sum_congr rfl fun μ _ ↦ by rw [eval_single, mul_comm]

variable {E F G : Type*} [AddCommGroup E] [Module ℂ E] [AddCommGroup F] [Module ℂ F]
  [AddCommGroup G] [Module ℂ G] {l : ℂ →+ ℂ} {ε : ℂ}

/-- Every coordinate of `f` is a quasipolynomial and the derivation sends it to the same
coordinate of `f'`. -/
def HasDerivation (l : ℂ →+ ℂ) (ε : ℂ) (f f' : ℂ → E) : Prop :=
  ∀ φ : E →ₗ[ℂ] ℂ, ∃ a : QuasiPolynomial,
    eval a = φ ∘ f ∧ eval (derivationOf l ε a) = φ ∘ f'

namespace HasDerivation

variable {f f' f'' f₁ f₁' : ℂ → E} {w w' : ℂ → F}

/-- The image under the derivation is unique. -/
theorem unique (h : HasDerivation l ε f f') (h' : HasDerivation l ε f f'') : f' = f'' := by
  refine funext fun u ↦ sub_eq_zero.mp ((forall_dual_apply_eq_zero_iff ℂ _).mp fun φ ↦ ?_)
  obtain ⟨a, ha, ha'⟩ := h φ
  obtain ⟨b, hb, hb'⟩ := h' φ
  rw [eval_injective (ha.trans hb.symm), hb'] at ha'
  rw [map_sub, sub_eq_zero]
  exact (congrFun ha' u).symm

theorem map (h : HasDerivation l ε f f') (L : E →ₗ[ℂ] F) :
    HasDerivation l ε (fun u ↦ L (f u)) fun u ↦ L (f' u) :=
  fun φ ↦ h (φ ∘ₗ L)

theorem add (h : HasDerivation l ε f f') (h₁ : HasDerivation l ε f₁ f₁') :
    HasDerivation l ε (fun u ↦ f u + f₁ u) fun u ↦ f' u + f₁' u := fun φ ↦ by
  obtain ⟨a, ha, ha'⟩ := h φ
  obtain ⟨b, hb, hb'⟩ := h₁ φ
  refine ⟨a + b, ?_, ?_⟩
  · rw [map_add, ha, hb]
    funext u
    simp
  · rw [map_add, map_add, ha', hb']
    funext u
    simp

theorem const (l : ℂ →+ ℂ) (ε : ℂ) (v : E) :
    HasDerivation l ε (fun _ ↦ v) fun _ ↦ 0 := fun φ ↦ by
  refine ⟨single 0 (Polynomial.C (φ v)), ?_, ?_⟩
  · funext u; simp
  · funext u; simp

/-- The Leibniz rule. -/
theorem bilin [FiniteDimensional ℂ E] (h : HasDerivation l ε f f') (h₁ : HasDerivation l ε w w')
    (B : E →ₗ[ℂ] F →ₗ[ℂ] G) :
    HasDerivation l ε (fun u ↦ B (f u) (w u)) fun u ↦ B (f' u) (w u) + B (f u) (w' u) := by
  intro φ
  let b := finBasis ℂ E
  choose a ha ha' using fun i ↦ h (b.coord i)
  choose c hc hc' using fun i ↦ h₁ (φ ∘ₗ B (b i))
  have hexp : ∀ x y, φ (B x y) = ∑ i, b.coord i x * φ (B (b i) y) := fun x y ↦ by
    conv_lhs => rw [← b.sum_repr x]
    simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul,
      Basis.coord_apply]
  refine ⟨∑ i, a i * c i, funext fun u ↦ ?_, funext fun u ↦ ?_⟩
  · rw [Function.comp_apply, hexp]
    simp only [map_sum, map_mul, Finset.sum_apply, Pi.mul_apply, ha, hc, Function.comp_apply,
      LinearMap.comp_apply]
  · rw [Function.comp_apply, map_add, hexp, hexp, ← Finset.sum_add_distrib]
    simp only [map_sum, Derivation.leibniz, smul_eq_mul, map_add, map_mul, Finset.sum_apply,
      Pi.add_apply, Pi.mul_apply, ha, ha', hc, hc', Function.comp_apply, LinearMap.comp_apply]
    exact Finset.sum_congr rfl fun i _ ↦ by ring

theorem shift (h : HasDerivation l ε f f') (y : ℂ) :
    HasDerivation l ε (fun u ↦ f (u + y)) fun u ↦ f' (u + y) := fun φ ↦ by
  obtain ⟨a, ha, ha'⟩ := h φ
  refine ⟨QuasiPolynomial.shift y a, ?_, ?_⟩
  · funext u; rw [eval_shift, ha]; rfl
  · funext u; rw [derivationOf_shift, eval_shift, ha']; rfl

theorem reflect (h : HasDerivation l ε f f') :
    HasDerivation l ε (fun u ↦ f (-u)) fun u ↦ -f' (-u) := fun φ ↦ by
  obtain ⟨a, ha, ha'⟩ := h φ
  refine ⟨QuasiPolynomial.reflect a, ?_, ?_⟩
  · funext u; rw [eval_reflect, ha]; rfl
  · funext u; simp [derivationOf_reflect, eval_reflect, ha']

/-- The scalar function of a quasipolynomial. -/
theorem of_eval (l : ℂ →+ ℂ) (ε : ℂ) (a : QuasiPolynomial) :
    HasDerivation l ε (eval a) (eval (derivationOf l ε a)) := fun φ ↦ by
  have hφ : ∀ x, φ x = φ 1 * x := fun x ↦ by
    rw [mul_comm, ← smul_eq_mul, ← map_smul, smul_eq_mul, mul_one]
  refine ⟨φ 1 • a, ?_, ?_⟩
  · funext u; rw [map_smul, Pi.smul_apply, smul_eq_mul, Function.comp_apply, ← hφ]
  · funext u
    rw [Derivation.map_smul, map_smul, Pi.smul_apply, smul_eq_mul, Function.comp_apply, ← hφ]

/-- The coefficients of a map which the derivation sends to its composite with a linear map. -/
theorem exists_coeff [FiniteDimensional ℂ E] {T : E →ₗ[ℂ] E}
    (h : HasDerivation l ε f fun u ↦ T (f u)) :
    ∃ (s : Finset ℂ) (d : ℕ) (v : ℂ → ℕ → E), (∀ μ i, d ≤ i → v μ i = 0) ∧
      (∀ u, f u = ∑ μ ∈ s, exp (μ * u) • ∑ i ∈ Finset.range d, u ^ i • v μ i) ∧
      ∀ μ i, T (v μ i) = l μ • v μ i + (ε * (i + 1)) • v μ (i + 1) := by
  classical
  let b := finBasis ℂ E
  choose a ha ha' using fun j ↦ h (b.coord j)
  let s : Finset ℂ := Finset.univ.biUnion fun j ↦ (a j).coeff.support
  let d : ℕ := (s.sup fun μ ↦ Finset.univ.sup fun j ↦ ((a j).coeff μ).natDegree) + 1
  let v : ℂ → ℕ → E := fun μ i ↦ ∑ j, ((a j).coeff μ).coeff i • b j
  have hsupp : ∀ j, (a j).coeff.support ⊆ s := fun j ↦
    Finset.subset_biUnion_of_mem (fun j ↦ (a j).coeff.support) (Finset.mem_univ j)
  have hdeg : ∀ μ j, ((a j).coeff μ).natDegree < d := fun μ j ↦ by
    by_cases hμ : μ ∈ s
    · exact Nat.lt_succ_of_le (le_trans
        (Finset.le_sup (f := fun j ↦ ((a j).coeff μ).natDegree) (Finset.mem_univ j))
        (Finset.le_sup (f := fun μ ↦ Finset.univ.sup fun j ↦ ((a j).coeff μ).natDegree) hμ))
    · rw [Finsupp.notMem_support_iff.mp fun h' ↦ hμ (hsupp j h'), natDegree_zero]
      exact Nat.succ_pos _
  have hv : ∀ φ : E →ₗ[ℂ] ℂ, ∀ μ i,
      φ (v μ i) = ((∑ j, φ (b j) • a j : QuasiPolynomial).coeff μ).coeff i := fun φ μ i ↦ by
    simp only [v, map_sum, map_smul, smul_eq_mul, AddMonoidAlgebra.coeff_sum,
      AddMonoidAlgebra.coeff_smul, Finsupp.finsetSum_apply, Finsupp.smul_apply,
      Polynomial.finsetSum_coeff, Polynomial.coeff_smul]
    exact Finset.sum_congr rfl fun j _ ↦ mul_comm _ _
  have hφ : ∀ (φ : E →ₗ[ℂ] ℂ) x, ∑ j, φ (b j) * b.coord j x = φ x := fun φ x ↦ by
    conv_rhs => rw [← b.sum_repr x]
    simp only [map_sum, map_smul, smul_eq_mul, Basis.coord_apply, mul_comm]
  refine ⟨s, d, v, fun μ i hi ↦ ?_, fun u ↦ ?_, fun μ i ↦ ?_⟩
  · refine Finset.sum_eq_zero fun j _ ↦ ?_
    rw [coeff_eq_zero_of_natDegree_lt ((hdeg μ j).trans_le hi), zero_smul]
  · conv_lhs => rw [← b.sum_repr (f u)]
    simp only [v, Finset.smul_sum]
    rw [Finset.sum_congr rfl fun μ _ ↦ Finset.sum_comm, Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have h1 := congrFun (ha j) u
    rw [eval_eq_sum _ (hsupp j)] at h1
    rw [← Basis.coord_apply, ← Function.comp_apply (f := b.coord j), ← h1, Finset.sum_smul]
    refine Finset.sum_congr rfl fun μ _ ↦ ?_
    rw [eval_eq_sum_range' (hdeg μ j), Finset.mul_sum, Finset.sum_smul]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [smul_smul, smul_smul]; ring_nf
  · refine sub_eq_zero.mp ((forall_dual_apply_eq_zero_iff ℂ _).mp fun φ ↦ ?_)
    have heval : ∀ ψ : E →ₗ[ℂ] ℂ, eval (∑ j, ψ (b j) • a j) = ψ ∘ f := fun ψ ↦ funext fun u ↦ by
      simp only [map_sum, map_smul, Finset.sum_apply, Pi.smul_apply, ha, Function.comp_apply,
        smul_eq_mul, hφ]
    have hδ : (∑ j, (φ ∘ₗ T) (b j) • a j) = derivationOf l ε (∑ j, φ (b j) • a j) := by
      refine eval_injective (funext fun u ↦ ?_)
      rw [heval]
      simp only [map_sum, Derivation.map_smul, map_smul, Finset.sum_apply, Pi.smul_apply, ha',
        Function.comp_apply, smul_eq_mul, hφ, LinearMap.comp_apply]
    rw [map_sub, map_add, map_smul, map_smul, ← LinearMap.comp_apply φ T, hv (φ ∘ₗ T), hv φ,
      hv φ, hδ, coeff_derivationOf, Polynomial.coeff_add, Polynomial.coeff_smul,
      Polynomial.coeff_smul, coeff_derivative]
    simp only [smul_eq_mul]
    ring

end HasDerivation

/-- The image under a derivation is continuous. -/
theorem HasDerivation.continuous_image {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [FiniteDimensional ℂ E] {f f' : ℂ → E} (h : HasDerivation l ε f f') : Continuous f' := by
  have hsum : f' = fun u ↦ ∑ j, (finBasis ℂ E).coord j (f' u) • finBasis ℂ E j := funext fun u ↦
    ((finBasis ℂ E).sum_repr (f' u)).symm
  rw [hsum]
  refine continuous_finsetSum _ fun j _ ↦ Continuous.smul ?_ continuous_const
  obtain ⟨a, -, ha'⟩ := h ((finBasis ℂ E).coord j)
  exact (congrArg Continuous ha').mp (differentiable_eval _).continuous

/-- A differentiable map whose translates span a finite-dimensional space has an image under
every derivation. -/
theorem exists_hasDerivation {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [FiniteDimensional ℂ E] (l : ℂ →+ ℂ) (ε : ℂ) {f : ℂ → E} (hf : Differentiable ℂ f)
    [FiniteDimensional ℂ (Submodule.span ℂ (Set.range fun b u ↦ f (u + b)))] :
    ∃ f' : ℂ → E, HasDerivation l ε f f' := by
  let b := finBasis ℂ E
  have hex : ∀ j, ∃ a, eval a = fun u ↦ b.coord j (f u) := fun j ↦ by
    have : FiniteDimensional ℂ
        (Submodule.span ℂ (Set.range fun c u ↦ b.coord j (f (u + c)))) := by
      have heq : Submodule.span ℂ (Set.range fun c u ↦ b.coord j (f (u + c))) =
          (Submodule.span ℂ (Set.range fun c u ↦ f (u + c))).map ((b.coord j).compLeft ℂ) := by
        rw [Submodule.map_span, ← Set.range_comp]
        rfl
      rw [heq]
      infer_instance
    exact exists_eval_eq ((b.coord j).toContinuousLinearMap.differentiable.comp hf)
  choose a ha using hex
  refine ⟨fun u ↦ ∑ j, eval (derivationOf l ε (a j)) u • b j, fun φ ↦
    ⟨∑ j, φ (b j) • a j, funext fun u ↦ ?_, funext fun u ↦ ?_⟩⟩
  · simp only [map_sum, map_smul, Finset.sum_apply, Pi.smul_apply, ha, Function.comp_apply,
      smul_eq_mul]
    conv_rhs => rw [← b.sum_repr (f u)]
    simp only [map_sum, map_smul, smul_eq_mul, Basis.coord_apply, mul_comm]
  · simp only [map_sum, Derivation.map_smul, map_smul, Finset.sum_apply, Pi.smul_apply,
      Function.comp_apply, smul_eq_mul]
    exact Finset.sum_congr rfl fun j _ ↦ mul_comm _ _

end Complex.QuasiPolynomial
