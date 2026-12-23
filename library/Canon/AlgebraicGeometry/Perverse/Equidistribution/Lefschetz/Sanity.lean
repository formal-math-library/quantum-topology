import Canon.AlgebraicGeometry.Perverse.Equidistribution.Lefschetz
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.RingTheory.SimpleModule.Basic
import Mathlib.Topology.Algebra.InfiniteSum.NatInt

universe u v

open CategoryTheory Filter Topology

noncomputable section

namespace AlgebraicGeometry.LefschetzPencil

variable {X T D B : Scheme.{u}} (f : X ⟶ T) (ι : D ⟶ X) (p : T ⟶ B)

/-- A smooth pencil, smooth on `D'`, with `D'` smooth over the base, has no exceptional point.
Catalogue: rt-def-exceptional-fibre-lefschetz-pencil. -/
theorem exceptionalPoints_eq_empty_of_smooth [Smooth f] [Smooth (ι ≫ f)] [Smooth (ι ≫ f ≫ p)] :
    exceptionalPoints f ι p = ∅ := by
  simp only [exceptionalPoints, Scheme.Hom.smoothLocus_eq_top, TopologicalSpace.Opens.coe_top,
    Set.compl_univ, Set.image_empty, Set.union_empty]

/-- Type (c): the image in `𝔖` of a singular point of `D'` (a point where `D' → B` is not smooth)
is exceptional.
Catalogue: rt-def-exceptional-fibre-lefschetz-pencil. -/
theorem mem_exceptionalPoints_of_not_mem_smoothLocus_base [LocallyOfFinitePresentation f]
    [LocallyOfFinitePresentation (ι ≫ f)] [LocallyOfFinitePresentation (ι ≫ f ≫ p)] (x : D)
    (hx : x ∉ (ι ≫ f ≫ p).smoothLocus) : ι x ∈ exceptionalPoints f ι p :=
  Or.inr ⟨x, hx, rfl⟩

/-- The exceptional fibre over an exceptional value is nonempty: it contains an exceptional point.
Catalogue: rt-def-exceptional-fibre-lefschetz-pencil. -/
theorem nonempty_exceptionalFibre [LocallyOfFinitePresentation f]
    [LocallyOfFinitePresentation (ι ≫ f)] [LocallyOfFinitePresentation (ι ≫ f ≫ p)]
    (t : exceptionalValues f ι p) : Nonempty (exceptionalFibre f ι p t) := by
  obtain ⟨x, -, hxt⟩ := t.2
  have hx : x ∈ Set.range (f.fiberι t.1) := by
    rw [Scheme.Hom.range_fiberι]
    exact hxt
  obtain ⟨z, -⟩ := hx
  exact ⟨z⟩

/-- Type (a): the value `f(x)` at a critical point `x` of `f` is exceptional.
Catalogue: rt-def-exceptional-fibre-lefschetz-pencil. -/
theorem mem_exceptionalValues_of_not_mem_smoothLocus [LocallyOfFinitePresentation f]
    [LocallyOfFinitePresentation (ι ≫ f)] [LocallyOfFinitePresentation (ι ≫ f ≫ p)] (x : X)
    (hx : x ∉ f.smoothLocus) : f x ∈ exceptionalValues f ι p :=
  ⟨x, Or.inl (Or.inl hx), rfl⟩

end AlgebraicGeometry.LefschetzPencil

namespace EquidistributionDatum

/-- The trivial representation on `ℂ` is irreducible. -/
theorem trivial_isIrreducible (G : Type*) [Group G] :
    (Representation.trivial ℂ G ℂ).IsIrreducible where
  exists_pair_ne := ⟨⊥, ⊤, fun h => bot_ne_top (congrArg Subrepresentation.toSubmodule h)⟩
  eq_bot_or_eq_top σ := (eq_bot_or_eq_top σ.toSubmodule).imp
    (fun h => Subrepresentation.toSubmodule_injective h)
    (fun h => Subrepresentation.toSubmodule_injective h)

/-- `det(1 - a) = 1 - a` on the line `ℂ`. -/
theorem det_one_sub_smul_one (a : ℂ) : LinearMap.det (1 - a • (1 : Module.End ℂ ℂ)) = 1 - a := by
  rw [show (1 : Module.End ℂ ℂ) - a • 1 = (1 - a) • 1 by rw [sub_smul, one_smul],
    LinearMap.det_smul, map_one, Module.finrank_self, pow_one, mul_one]

variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

/-- Under (C), `ζ_S(s) = ∏_v (1 - N_v^{-s})⁻¹` (the trivial character) continues with a simple pole
at `s = 1` (`ω_1 = ω₁`).
Catalogue: rt-def-conditions-equidistribution-x-v. -/
theorem ConditionC.order_one_eq_neg_one (D : EquidistributionDatum.{u, v} G)
    (hC : D.ConditionC) : ∃ F : ℂ → ℂ,
      (∀ s : ℂ, 1 < s.re → HasProd (fun v => (1 - (D.absNorm v : ℂ) ^ (-s))⁻¹) (F s)) ∧
      meromorphicOrderAt F 1 = ((-1 : ℤ) : WithTop ℤ) := by
  obtain ⟨F, hF, -, hO⟩ := hC ℂ (Representation.trivial ℂ G ℂ) (Module.finBasis ℂ ℂ)
    (trivial_isIrreducible G)
    (fun _ => by
      show LinearMap.toMatrix _ _ (1 : Module.End ℂ ℂ) ∈ _
      rw [LinearMap.toMatrix_one]
      exact one_mem _)
    (by
      show Continuous fun _ : G => LinearMap.toMatrix _ _ (1 : Module.End ℂ ℂ)
      exact continuous_const)
  refine ⟨F, fun s hs => ?_, ?_⟩
  · have e : (fun v => (LinearMap.det (1 - ((D.absNorm v : ℂ) ^ (-s)) •
        Representation.trivial ℂ G ℂ (Quotient.out (D.x v))))⁻¹) =
        fun v => (1 - (D.absNorm v : ℂ) ^ (-s))⁻¹ :=
      funext fun v => congrArg Inv.inv (det_one_sub_smul_one _)
    exact e ▸ hF s hs
  · have h := hO 1 (by simp)
    have hlt := h.2.1.mpr fun g => by
      rw [sub_self, zero_mul, Complex.cpow_zero, one_smul]
      rfl
    have h1 := h.1
    generalize meromorphicOrderAt F 1 = o at h1 hlt ⊢
    induction o using WithTop.recTopCoe with
    | top => exact absurd hlt (by simp)
    | coe n =>
      have a : (-1 : ℤ) ≤ n := WithTop.coe_le_coe.mp h1
      have b : n < 0 := by exact_mod_cast hlt
      rw [show n = -1 by omega]

/-- Under (C), `ζ_S(s)` has neither zero nor pole at `s = 1 + iπ/log q`, where
`ω_s = ω₁ · (-1)^deg` is a unitary twist of `ω₁` other than `ω₁` (non-vanishing on `Re s = 1`).
Catalogue: rt-def-conditions-equidistribution-x-v. -/
theorem ConditionC.order_twist_eq_zero (D : EquidistributionDatum.{u, v} G)
    (hC : D.ConditionC) : ∃ F : ℂ → ℂ,
      (∀ s : ℂ, 1 < s.re → HasProd (fun v => (1 - (D.absNorm v : ℂ) ^ (-s))⁻¹) (F s)) ∧
      meromorphicOrderAt F (1 + ((Real.pi / Real.log D.q : ℝ) : ℂ) * Complex.I) = 0 := by
  obtain ⟨F, hF, -, hO⟩ := hC ℂ (Representation.trivial ℂ G ℂ) (Module.finBasis ℂ ℂ)
    (trivial_isIrreducible G)
    (fun _ => by
      show LinearMap.toMatrix _ _ (1 : Module.End ℂ ℂ) ∈ _
      rw [LinearMap.toMatrix_one]
      exact one_mem _)
    (by
      show Continuous fun _ : G => LinearMap.toMatrix _ _ (1 : Module.End ℂ ℂ)
      exact continuous_const)
  refine ⟨F, fun s hs => ?_, ?_⟩
  · have e : (fun v => (LinearMap.det (1 - ((D.absNorm v : ℂ) ^ (-s)) •
        Representation.trivial ℂ G ℂ (Quotient.out (D.x v))))⁻¹) =
        fun v => (1 - (D.absNorm v : ℂ) ^ (-s))⁻¹ :=
      funext fun v => congrArg Inv.inv (det_one_sub_smul_one _)
    exact e ▸ hF s hs
  · have hre : (1 + ((Real.pi / Real.log D.q : ℝ) : ℂ) * Complex.I).re = 1 := by simp
    have h := hO _ hre.ge
    have hq0 : (0 : ℝ) < D.q := zero_lt_one.trans D.one_lt_q
    have hq : (Real.log D.q : ℂ) ≠ 0 := by exact_mod_cast (Real.log_pos D.one_lt_q).ne'
    have hnp : ¬ meromorphicOrderAt F (1 + ((Real.pi / Real.log D.q : ℝ) : ℂ) * Complex.I) < 0 := by
      intro hlt
      obtain ⟨g, hg⟩ := D.surjective_deg (Multiplicative.ofAdd 1)
      have hpole := LinearMap.congr_fun (h.2.1.mp hlt g) 1
      rw [hg] at hpole
      have key : (D.q : ℂ) ^ ((1 + ((Real.pi / Real.log D.q : ℝ) : ℂ) * Complex.I - 1) *
          ((Multiplicative.toAdd (Multiplicative.ofAdd (1 : ℤ)) : ℤ) : ℂ)) = -1 := by
        rw [Complex.cpow_def_of_ne_zero (by exact_mod_cast hq0.ne'),
          ← Complex.ofReal_log hq0.le]
        have : (Real.log D.q : ℂ) * ((1 + ((Real.pi / Real.log D.q : ℝ) : ℂ) * Complex.I - 1) *
            ((Multiplicative.toAdd (Multiplicative.ofAdd (1 : ℤ)) : ℤ) : ℂ)) =
            Real.pi * Complex.I := by
          simp only [toAdd_ofAdd, Int.cast_one, mul_one, add_sub_cancel_left,
            Complex.ofReal_div]
          field_simp
        rw [this, Complex.exp_pi_mul_I]
      rw [key] at hpole
      have : (1 : ℂ) = -1 := by simpa using hpole
      norm_num at this
    exact le_antisymm (h.2.2 hre) (not_lt.mp hnp)

/-- The data on `G = ℤ` (`deg = id`, `G° = 1`, `q = 2`, `S = ℕ`) with every `x_v` the
class of `1`, of degree `1`. -/
def degreeOne : EquidistributionDatum.{0, 0} (Multiplicative ℤ) where
  deg := MonoidHom.id _
  surjective_deg := Function.surjective_id
  isOpen_ker := isOpen_discrete _
  isCompact_ker :=
    ((Set.finite_singleton (1 : Multiplicative ℤ)).subset fun _ hg =>
      Set.mem_singleton_iff.mpr (MonoidHom.mem_ker.mp hg)).isCompact
  q := 2
  one_lt_q := one_lt_two
  S := ℕ
  countable_S := inferInstance
  infinite_S := inferInstance
  x _ := ConjClasses.mk (Multiplicative.ofAdd 1)

/-- Non-instance: with every `x_v` of degree `1` (`N_v = 2`), (C) fails: at `s = 2` the Euler
product of the trivial character is `∏_v 4/3`, which diverges.
Catalogue: rt-def-conditions-equidistribution-x-v. -/
theorem not_conditionC_degreeOne : ¬ degreeOne.ConditionC := by
  intro hC
  obtain ⟨F, hF, -, -⟩ := hC ℂ (Representation.trivial ℂ _ ℂ) (Module.finBasis ℂ ℂ)
    (trivial_isIrreducible _)
    (fun _ => by
      show LinearMap.toMatrix _ _ (1 : Module.End ℂ ℂ) ∈ _
      rw [LinearMap.toMatrix_one]
      exact one_mem _)
    (by
      show Continuous fun _ : Multiplicative ℤ => LinearMap.toMatrix _ _ (1 : Module.End ℂ ℂ)
      exact continuous_const)
  have hN : degreeOne.absNorm (0 : ℕ) = 2 := by
    show (2 : ℝ) ^ (1 : ℤ) = 2
    norm_num
  set c : ℂ := (LinearMap.det (1 - ((degreeOne.absNorm (0 : ℕ) : ℂ) ^ (-(2 : ℂ))) •
    (1 : Module.End ℂ ℂ)))⁻¹ with hc
  have hc' : c = ((4 / 3 : ℝ) : ℂ) := by
    rw [hc, det_one_sub_smul_one, hN, Complex.cpow_neg]
    push_cast
    norm_num
  have h := (hF 2 (by norm_num)).tendsto_prod_nat
  have h' : Tendsto (fun n : ℕ => c ^ n) atTop (𝓝 (F 2)) := by
    refine h.congr fun n => ?_
    calc _ = ∏ _i ∈ Finset.range n, c := Finset.prod_congr rfl fun _ _ => rfl
      _ = c ^ n := by simp
  have h'' := h'.norm
  simp only [norm_pow] at h''
  have hc1 : 1 < ‖c‖ := by
    rw [hc', Complex.norm_real, Real.norm_eq_abs]
    norm_num
  exact not_tendsto_atTop_of_tendsto_nhds h'' (tendsto_pow_atTop_atTop_of_one_lt hc1)

end EquidistributionDatum
