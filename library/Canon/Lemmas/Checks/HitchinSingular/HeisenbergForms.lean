/-
Products of twisted holomorphic forms at a representation in a Heisenberg group.
-/
import Canon.Lemmas.FurtherTheory.Faithful.GenusTwo.Szego.Moduli
import Canon.Lemmas.FurtherTheory.Faithful.Ricci.TwistedForm
import Canon.Lemmas.FurtherTheory.Faithful.VectorField.Independence
import Canon.Lemmas.FurtherProofs.LaszloVacuum.Heisenberg.Representation

/-!
# Twisted forms at a Heisenberg representation

For every central value of the relator the surface group of genus at least two has an irreducible
representation with values in the group of two matrices that commute up to a primitive root of
unity.  Its adjoint bundle is a sum of flat line bundles, so every twisted holomorphic form but zero
has a product with another one that has a trace other than zero.

## Main results

* `HitchinSingular.exists_tuple_mem_closure`: the representation.
* `HitchinSingular.exists_trace_mul_ne_zero`: the products.
-/

open Complex FurtherTheory.Faithful FlatConnection LowDimensionalTopology.TwistedHodge Matrix
open QuantumRep.SUn Set
open UpperHalfPlane (upperHalfPlaneSet isOpen_upperHalfPlaneSet)
open scoped MatrixGroups Matrix.Norms.L2Operator commutatorElement

noncomputable section

namespace HitchinSingular

variable {g n : ℕ} {d : ZMod n} {ω : ℂ} {A B : specialUnitaryGroup (Fin n) ℂ}

/-- **Heisenberg representations** exist for every central value of the relator. -/
theorem exists_tuple_mem_closure (hg : 2 ≤ g) (hn : 0 < n) (d : ZMod n) :
    ∃ (ω : ℂ) (A B : specialUnitaryGroup (Fin n) ℂ) (ρ : IrreducibleRep g n d),
      IsHeisenbergPair ω A B ∧ ∀ x, tuple ρ x ∈ Submonoid.closure {A, B} := by
  have : NeZero n := ⟨hn.ne'⟩
  have : Nontrivial (Fin g) := Fin.nontrivial_iff_two_le.2 hg
  obtain ⟨i₀, i₁, hi⟩ := exists_pair_ne (Fin g)
  obtain ⟨ω, A, B, h⟩ := LaszloVacuum.exists_isHeisenbergPair hn
  set ζ : ℂ := exp ((2 * Real.pi * d.val / n : ℝ) * I) with hζ
  obtain ⟨m, -, hm⟩ := h.isPrimitiveRoot.eq_pow_of_pow_eq_one (ξ := ζ) (by
    rw [hζ, ← Complex.exp_nat_mul, Complex.exp_eq_one_iff]
    have h0 : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hn.ne'
    refine ⟨d.val, ?_⟩
    push_cast
    field_simp)
  have hAB : ⁅A, B ^ m⁆ = (specialUnitaryCentre n d).1 := by
    rw [commutatorElement_def, mul_inv_eq_iff_eq_mul, mul_inv_eq_iff_eq_mul, mul_assoc]
    refine Subtype.ext ?_
    rw [Submonoid.coe_mul, SubmonoidClass.coe_pow, h.mul_pow_eq, hm]
    change _ = ζ • (1 : Matrix (Fin n) (Fin n) ℂ) * (B.1 ^ m * A.1)
    rw [smul_mul_assoc, one_mul]
  let a : Tuple g n := fun x =>
    if x = (i₀, 0) then A else if x = (i₀, 1) then B ^ m else if x = (i₁, 0) then B else 1
  obtain ⟨ρ, hρ⟩ := exists_tuple_eq (a := a) (d := d) ⟨h.pos, fun W hW => h.isIrreducible.2 W
    fun x => by
      fin_cases x
      · simpa [a] using hW (i₀, 0)
      · simpa [a, hi.symm] using hW (i₁, 0)⟩ (by
    rw [mk_surfaceWord, Goldman.commutatorPrefix_self, map_list_prod, List.map_ofFn,
      List.ofFn_eq_map, List.prod_map_eq_pow_single i₀ _ fun i hi' _ => ?_,
      List.count_eq_one_of_mem (List.nodup_finRange g) (List.mem_finRange i₀), pow_one, ← hAB]
    · simp [a, map_commutatorElement]
    · simp [a, map_commutatorElement, hi'])
  have hA : A ∈ Submonoid.closure {A, B} := Submonoid.subset_closure (by simp)
  have hB : B ∈ Submonoid.closure {A, B} := Submonoid.subset_closure (by simp)
  refine ⟨ω, A, B, ρ, h, fun x => ?_⟩
  rw [hρ]
  simp only [a]
  split_ifs
  exacts [hA, pow_mem hB m, hB, one_mem _]

/-- The products of powers of a Heisenberg pair commute with its group up to phases. -/
theorem exists_circle_mul_eq (h : IsHeisenbergPair ω A B) (j k : ℕ)
    {U : specialUnitaryGroup (Fin n) ℂ} (hU : U ∈ Submonoid.closure {A, B}) :
    ∃ v : Circle, U.1 * (A.1 ^ j * B.1 ^ k) = (v : ℂ) • (A.1 ^ j * B.1 ^ k * U.1) := by
  obtain ⟨u, hu⟩ : ∃ u : Circle, (u : ℂ) = ω := ⟨⟨ω, mem_sphere_zero_iff_norm.2
    (Complex.norm_eq_one_of_pow_eq_one h.isPrimitiveRoot.pow_eq_one h.pos.ne')⟩, rfl⟩
  induction hU using Submonoid.closure_induction with
  | mem U hU =>
    obtain rfl | rfl := hU
    · refine ⟨u ^ k, ?_⟩
      rw [← mul_assoc, ← pow_succ', pow_succ, mul_assoc, h.mul_pow_eq, mul_smul_comm, mul_assoc,
        Circle.coe_pow, hu]
    · refine ⟨(u ^ j)⁻¹, ?_⟩
      rw [Circle.coe_inv, Circle.coe_pow, hu, mul_assoc, ← pow_succ, pow_succ', ← mul_assoc,
        ← mul_assoc, h.pow_mul_eq, smul_mul_assoc, smul_smul,
        inv_mul_cancel₀ (pow_ne_zero j (h.isPrimitiveRoot.ne_zero h.pos.ne')), one_smul]
  | one => exact ⟨1, by simp⟩
  | mul U V _ _ hU hV =>
    obtain ⟨v, hv⟩ := hU
    obtain ⟨w, hw⟩ := hV
    refine ⟨v * w, ?_⟩
    rw [Submonoid.coe_mul, mul_assoc, hw, mul_smul_comm, ← mul_assoc, hv, smul_mul_assoc,
      smul_smul, mul_assoc _ U.1, Circle.coe_mul, mul_comm (w : ℂ)]

/-- **Products of twisted forms**: at a Heisenberg representation every twisted holomorphic form
but zero has a product with another one whose trace is not zero. -/
theorem exists_trace_mul_ne_zero (hg : 2 ≤ g) {h : SurfaceGroupExtension g →* SL(2, ℝ)}
    (hh : IsTeichmullerPoint h) (hAB : IsHeisenbergPair ω A B) {ρ : IrreducibleRep g n d}
    (hρ : ∀ x, tuple ρ x ∈ Submonoid.closure {A, B}) {f : ℂ → Matrix (Fin n) (Fin n) ℂ}
    (hf : IsAdjointDifferential h ρ f) {z₀ : ℂ} (hz₀ : z₀ ∈ upperHalfPlaneSet) (hne : f z₀ ≠ 0) :
    ∃ f', IsAdjointDifferential h ρ f' ∧ ∃ z ∈ upperHalfPlaneSet, (f' z * f z).trace ≠ 0 := by
  have hc := isProperCocompact_markingHom hg hh
  obtain ⟨j, hj, k, hk, hjk, h1⟩ : ∃ j < n, ∃ k < n, ¬(j = 0 ∧ k = 0) ∧
      (f z₀ * star (A.1 ^ j * B.1 ^ k)).trace ≠ 0 := by
    by_contra hn
    refine hne (LaszloVacuum.eq_zero_of_trace_eq_zero hAB (hf.2.1 ⟨z₀, hz₀⟩)
      fun j hj k hk hjk => ?_)
    by_contra h1
    exact hn ⟨j, hj, k, hk, hjk, h1⟩
  set S := A.1 ^ j * B.1 ^ k
  have hS : S.trace = 0 := by
    obtain rfl | hk0 := k.eq_zero_or_pos
    · exact hAB.trace_eq_zero_right (fun h0 => hjk ⟨Nat.eq_zero_of_dvd_of_lt h0 hj, rfl⟩) 0
    · exact hAB.trace_eq_zero_left j fun h0 => hk0.ne' (Nat.eq_zero_of_dvd_of_lt h0 hk)
  choose v hv using fun x => exists_circle_mul_eq hAB j k (hρ x)
  change ∀ x, (tuple ρ x).1 * S = (v x : ℂ) • (S * (tuple ρ x).1) at hv
  clear_value S
  have hU : ∀ x, ρ.holonomy (FreeGroup.of x) = (tuple ρ x).1 := fun x => (values_tuple ρ x).symm
  have hT : ∀ x, ρ.holonomy (FreeGroup.of x) * star S * star (ρ.holonomy (FreeGroup.of x)) =
      (((v x)⁻¹ : Circle) : ℂ) • star S := fun x => by
    have h2 := congrArg (fun M => star (M * star (tuple ρ x).1)) (hv x)
    simp only [smul_mul_assoc, mul_assoc S, su_mul_star, mul_one, star_mul, star_star,
      star_smul] at h2
    rw [hU, mul_assoc, h2, Circle.coe_inv_eq_conj, Complex.star_def]
  let F : RelatorGroup g →* Circle := PresentedGroup.toGroup (f := fun x => (v x)⁻¹) (by
    rintro _ rfl
    exact Relator.map_surfaceWord_eq_one _)
  have hF : ∀ x, F (PresentedGroup.of x) = (v x)⁻¹ := fun x => PresentedGroup.toGroup.of _
  have hF1 : F ≠ 1 := fun h0 => by
    obtain ⟨μ, hμ⟩ := exists_eq_smul_one (isIrreducible_tuple ρ) (Y := S) fun x => by
      have h2 := hF x
      rw [h0, MonoidHom.one_apply, eq_comm, inv_eq_one] at h2
      rw [hv, h2, Circle.coe_one, one_smul]
    rw [hμ, star_smul, star_one, mul_smul_comm, mul_one, trace_smul,
      hf.2.1 ⟨z₀, hz₀⟩, smul_zero] at h1
    exact h1 rfl
  have hfin : Module.finrank ℂ (differentials (markingHom h)) = g := finrank_differentials hc
  have := Module.nontrivial_of_finrank_pos (R := ℂ) (M := differentials (markingHom h)) (by lia)
  obtain ⟨ω₀, hω₀⟩ := exists_ne (0 : differentials (markingHom h))
  obtain ⟨ω₁, hω⟩ := exists_linearIndependent_pair_of_one_lt_finrank (R := ℂ) (by lia) hω₀
  have : Countable (RelatorGroup g) := (PresentedGroup.mk_surjective _).countable
  obtain ⟨ψ, ⟨hψ, hψF, -⟩, z₁, hz₁, hψz⟩ := exists_mem_phaseForms_ne_zero hc
    (eq_one_of_moebius_markingHom hg hh) (countable_setOf_not_isGeneral hω 1) hF1
  refine ⟨fun z => ψ z • star S, isAdjointDifferential_of_moebius (hψ.smul_const _)
    (fun z _ => by rw [trace_smul, star_eq_conjTranspose, trace_conjTranspose, hS, star_zero,
      smul_zero]) fun x z hz => ?_, ?_⟩
  · have h2 := hψF (PresentedGroup.of x) z hz
    rw [markingHom_of hg hh, hF] at h2
    rw [mul_smul_comm, smul_mul_assoc, hT, smul_smul, smul_smul, mul_comm (deriv _ _), h2,
      mul_comm]
  · by_contra! hn
    have hφ : DifferentiableOn ℂ (fun z => (f z * star S).trace) upperHalfPlaneSet := by
      simp only [Matrix.trace, diag_apply, Matrix.mul_apply]
      exact DifferentiableOn.fun_sum fun i _ => DifferentiableOn.fun_sum fun j _ =>
        (hf.1 i j).mul_const _
    rcases (hψ.analyticOnNhd isOpen_upperHalfPlaneSet).eq_zero_or_eq_zero_of_mul_eq_zero
      (hφ.analyticOnNhd isOpen_upperHalfPlaneSet) (fun z hz => by
        rw [← smul_eq_mul, ← trace_smul, ← mul_smul_comm, trace_mul_comm]
        exact hn z hz) convex_upperHalfPlaneSet.isPreconnected with h2 | h2
    exacts [hψz (h2 z₁ hz₁), h1 (h2 z₀ hz₀)]

end HitchinSingular

end
