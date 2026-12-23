import Mathlib.Analysis.CStarAlgebra.GelfandNaimarkSegal
import Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.Normed.Module.HahnBanach

/-!
# Norming representations of C*-algebras

Every element of a unital C*-algebra `A ≠ 0` attains its norm in some representation on a Hilbert
space: a positive functional with `f 1 = 1` and `f (a* a) = ‖a‖²` exists by Hahn–Banach, and the
Gelfand–Naimark–Segal representation of `f` does it.
-/

noncomputable section

open scoped ComplexOrder InnerProductSpace

universe u

namespace CStarAlgebra

variable {A : Type u} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A] [Nontrivial A]

/-- A nonnegative element `a` has a norm-one functional `f` with `f 1 = 1` and `f a = ‖a‖`. -/
theorem exists_dual_map_one_map_eq_norm {a : A} (ha : 0 ≤ a) :
    ∃ f : StrongDual ℂ A, ‖f‖ ≤ 1 ∧ f 1 = 1 ∧ f a = (‖a‖ : ℂ) := by
  let φ : ℂ × ℂ →ₗ[ℂ] A :=
    (LinearMap.toSpanSingleton ℂ A 1).coprod (LinearMap.toSpanSingleton ℂ A a)
  let g : ℂ × ℂ →ₗ[ℂ] ℂ := LinearMap.id.coprod ((‖a‖ : ℂ) • LinearMap.id)
  have hmem : (‖a‖ : ℂ) ∈ spectrum ℂ a := by
    have := spectrum.algebraMap_mem ℂ (CStarAlgebra.norm_mem_spectrum_of_nonneg ha)
    simpa using this
  have hle : ∀ v, ‖g v‖ ≤ ‖φ v‖ := by
    rintro ⟨x, y⟩
    have hφ : φ (x, y) = algebraMap ℂ A x + y • a := by
      simp [φ, Algebra.algebraMap_eq_smul_one]
    have hg : g (x, y) = x + (‖a‖ : ℂ) * y := by simp [g]
    rw [hφ, hg]
    refine spectrum.norm_le_norm_of_mem ?_
    rw [← spectrum.singleton_add_eq]
    refine Set.add_mem_add rfl ?_
    rcases eq_or_ne y 0 with rfl | hy
    · simp [spectrum.zero_eq]
    · rw [mul_comm, show y • a = Units.mk0 y hy • a from rfl, spectrum.unit_smul_eq_smul]
      exact ⟨_, hmem, rfl⟩
  have hker : LinearMap.ker φ ≤ LinearMap.ker g := fun v hv => by
    rw [LinearMap.mem_ker] at *
    exact norm_le_zero_iff.1 ((hle v).trans_eq (by rw [hv, norm_zero]))
  let f₀ : LinearMap.range φ →ₗ[ℂ] ℂ :=
    (Submodule.liftQ _ g hker) ∘ₗ φ.quotKerEquivRange.symm.toLinearMap
  have hf₀ : ∀ v, f₀ ⟨φ v, LinearMap.mem_range_self φ v⟩ = g v := by
    intro v
    change Submodule.liftQ _ g hker (φ.quotKerEquivRange.symm _) = g v
    rw [LinearMap.quotKerEquivRange_symm_apply_image φ v]
    rfl
  have hb : ∀ w, ‖f₀ w‖ ≤ 1 * ‖w‖ := by
    rintro ⟨w, v, rfl⟩
    rw [hf₀, one_mul]
    exact hle v
  obtain ⟨f, hf, hnorm⟩ := exists_extension_norm_eq _ (f₀.mkContinuous 1 hb)
  refine ⟨f, hnorm.le.trans (LinearMap.mkContinuous_norm_le _ zero_le_one hb), ?_, ?_⟩
  · have h1 := hf ⟨φ (1, 0), LinearMap.mem_range_self φ _⟩
    rw [LinearMap.mkContinuous_apply, hf₀] at h1
    simpa [φ, g] using h1
  · have h1 := hf ⟨φ (0, 1), LinearMap.mem_range_self φ _⟩
    rw [LinearMap.mkContinuous_apply, hf₀] at h1
    simpa [φ, g] using h1

/-- A functional of norm at most one with `f 1 = 1` is positive. -/
theorem dual_map_nonneg {f : StrongDual ℂ A} (hf : ‖f‖ ≤ 1) (hf1 : f 1 = 1) {h : A}
    (hh : 0 ≤ h) : 0 ≤ f h := by
  have hb : ∀ x : A, ‖f x‖ ≤ ‖x‖ := fun x =>
    (f.le_opNorm x).trans ((mul_le_mul_of_nonneg_right hf (norm_nonneg x)).trans_eq (one_mul _))
  have hsa : IsSelfAdjoint h := IsSelfAdjoint.of_nonneg hh
  have key : ∀ t : ℝ, ((f h).im + t) ^ 2 ≤ ‖h‖ ^ 2 + t ^ 2 := by
    intro t
    set s : A := algebraMap ℂ A ((t : ℂ) * Complex.I) with hs_def
    have hf' : f (h + s) = f h + (t : ℂ) * Complex.I := by
      rw [map_add, hs_def, Algebra.algebraMap_eq_smul_one, map_smul, hf1, smul_eq_mul, mul_one]
    have h2 := CStarRing.norm_star_mul_self (x := h + s)
    have hs : star (h + s) * (h + s) = h * h + algebraMap ℂ A ((t : ℂ) ^ 2) := by
      have hstar : star s = -s := by
        rw [hs_def, ← algebraMap_star_comm, ← map_neg]
        congr 1
        simp
      have hss : s * s = -algebraMap ℂ A ((t : ℂ) ^ 2) := by
        rw [hs_def, ← map_mul, ← map_neg]
        congr 1
        rw [mul_mul_mul_comm, Complex.I_mul_I, sq]
        ring
      rw [star_add, hsa.star_eq, hstar, add_mul, mul_add, mul_add, neg_mul, neg_mul,
        show s * h = h * s from Algebra.commutes _ h, hss]
      abel
    rw [hs] at h2
    have h1 : ((f h).im + t) ^ 2 ≤ ‖f (h + s)‖ ^ 2 := by
      rw [hf']
      refine (sq_le_sq).2 ?_
      rw [abs_norm]
      simpa using Complex.abs_im_le_norm (f h + (t : ℂ) * Complex.I)
    refine h1.trans ((pow_le_pow_left₀ (norm_nonneg _) (hb _) 2).trans ?_)
    rw [sq, ← h2]
    refine (norm_add_le _ _).trans (add_le_add ((norm_mul_le h h).trans_eq (sq ‖h‖).symm) ?_)
    rw [norm_algebraMap']
    simp
  have him : (f h).im = 0 := by
    by_contra hne
    obtain ⟨t, ht⟩ : ∃ t, 2 * (f h).im * t = ‖h‖ ^ 2 + 1 :=
      ⟨(‖h‖ ^ 2 + 1) / (2 * (f h).im), by field_simp⟩
    nlinarith [key t, sq_nonneg ((f h).im)]
  have hre : 0 ≤ (f h).re := by
    have h1 : ‖algebraMap ℝ A ‖h‖ - h‖ ≤ ‖h‖ := by
      refine (CStarAlgebra.norm_le_iff_le_algebraMap _ (norm_nonneg h)
        (sub_nonneg.2 (IsSelfAdjoint.le_algebraMap_norm_self hsa))).2 (sub_le_self _ hh)
    have h2 := (Complex.abs_re_le_norm _).trans ((hb _).trans h1)
    rw [map_sub, show algebraMap ℝ A ‖h‖ = (‖h‖ : ℂ) • (1 : A) by
      rw [IsScalarTower.algebraMap_apply ℝ ℂ A, Algebra.algebraMap_eq_smul_one]; rfl,
      map_smul, hf1] at h2
    simp only [smul_eq_mul, mul_one, Complex.sub_re, Complex.ofReal_re] at h2
    linarith [le_abs_self (‖h‖ - (f h).re)]
  exact Complex.nonneg_iff.2 ⟨hre, him.symm⟩

/-- Every element of a nonzero unital C*-algebra attains its norm in a representation on a Hilbert
space. -/
theorem exists_representation_norm_eq (a : A) :
    ∃ (H : Type u) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℂ H) (_ : CompleteSpace H)
      (π : A →⋆ₐ[ℂ] (H →L[ℂ] H)), ‖π a‖ = ‖a‖ := by
  obtain ⟨f, hf, hf1, hfa⟩ := exists_dual_map_one_map_eq_norm (star_mul_self_nonneg a)
  let F : A →ₚ[ℂ] ℂ :=
    PositiveLinearMap.mk₀ f.toLinearMap fun h hh => dual_map_nonneg hf hf1 hh
  have hF : ∀ x, F x = f x := fun _ => rfl
  refine ⟨F.GNS, inferInstance, inferInstance, inferInstance, F.gnsStarAlgHom, ?_⟩
  refine le_antisymm (NonUnitalStarAlgHom.norm_apply_le F.gnsStarAlgHom a) ?_
  set ξ : F.GNS := UniformSpace.Completion.coe' (α := F.PreGNS) (F.toPreGNS 1) with hξ
  have hξn : ‖ξ‖ = 1 := by
    rw [hξ, UniformSpace.Completion.norm_coe, PositiveLinearMap.preGNS_norm_def]
    simp [hF, hf1]
  have h1 : ‖F.gnsStarAlgHom a ξ‖ = ‖a‖ := by
    rw [hξ]
    change ‖F.gnsNonUnitalStarAlgHom a (UniformSpace.Completion.coe' (α := F.PreGNS) (F.toPreGNS 1))‖ = _
    rw [PositiveLinearMap.gnsNonUnitalStarAlgHom_apply_coe, UniformSpace.Completion.norm_coe,
      PositiveLinearMap.preGNS_norm_def]
    simp [hF, hfa, CStarRing.norm_star_mul_self]
  exact h1 ▸ ((F.gnsStarAlgHom a).le_opNorm ξ).trans_eq (by rw [hξn, mul_one])

end CStarAlgebra
