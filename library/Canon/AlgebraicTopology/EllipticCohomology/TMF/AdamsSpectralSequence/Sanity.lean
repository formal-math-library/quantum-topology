import Canon.AlgebraicTopology.EllipticCohomology.TMF.AdamsSpectralSequence
import Canon.Lemmas.ComplementaryLemmas.Spectrum.FiniteComplex
import Canon.Lemmas.ComplementaryLemmas.Steenrod.MilnorAction
import Canon.Lemmas.ComplementaryLemmas.SteenrodAlgebra.Bigraded
import Canon.Lemmas.ComplementaryLemmas.SteenrodAlgebra.Grading
import Canon.Lemmas.ComplementaryLemmas.SteenrodAlgebra.ReducedPowerModule
import Mathlib.RingTheory.Polynomial.Basic

namespace SteenrodAlgebra.TMFAdamsSanity

open CategoryTheory Opposite MonoidalCategory Pretriangulated

/-- `ε(Qᵢ) = 0` for every Milnor primitive at `p = 2`. -/
theorem augmentation_milnorPrimitive (i : ℕ) : augmentation 2 (milnorPrimitive 2 i) = 0 := by
  induction i with
  | zero =>
    unfold milnorPrimitive augmentation bockstein
    rw [RingQuot.liftAlgHom_mkAlgHom_apply, FreeAlgebra.lift_ι_apply]
    simp
  | succ k ih => rw [milnorPrimitive, map_sub, map_mul, map_mul, ih]; simp

/-- `ε(Sqⁿ) = 0` for `n > 0`. -/
theorem augmentation_power_two {n : ℕ} (hn : 0 < n) : augmentation 2 (power 2 n) = 0 := by
  unfold augmentation power
  rw [RingQuot.liftAlgHom_mkAlgHom_apply, FreeAlgebra.lift_ι_apply]
  simp only [Generator.power.injEq, hn.ne', ↓reduceIte]

/-- `Qᵢ ∈ A(2)` for `i ≤ 2`. -/
theorem milnorPrimitive_mem_aTwo : ∀ i : ℕ, i ≤ 2 → milnorPrimitive 2 i ∈ finiteSubalgebra 2 2
  | 0, _ => by unfold finiteSubalgebra; exact Algebra.subset_adjoin (Set.mem_insert _ _)
  | i + 1, h => by
    have hg : powerGenerator 2 i ∈ finiteSubalgebra 2 2 := by
      unfold finiteSubalgebra
      exact Algebra.subset_adjoin (Set.mem_insert_of_mem _ ⟨⟨i, by omega⟩, rfl⟩)
    have hq := milnorPrimitive_mem_aTwo i (by omega)
    rw [milnorPrimitive]
    exact sub_mem (mul_mem hg hq) (mul_mem hq hg)

/-- The class `[1]` of `A//B` is nonzero over a nontrivial `k` (the counit sends it to
`1`). -/
theorem hopfQuotient_mk_one_ne_zero {k R : Type*} [CommRing k] [Nontrivial k] [Ring R]
    [Algebra k R] (B : Subalgebra k R) (ε : R →ₐ[k] k) :
    (Submodule.Quotient.mk 1 : B.HopfQuotient ε) ≠ 0 := by
  intro h
  have hle : B.hopfQuotientIdeal ε ≤ RingHom.ker (ε : R →+* k) :=
    Submodule.span_le.mpr fun b hb => RingHom.mem_ker.2 hb.2
  have h1 := RingHom.mem_ker.1 (hle ((Submodule.Quotient.mk_eq_zero _).1 h))
  rw [map_one] at h1
  exact one_ne_zero h1

/-- In `A(2)//E(2)`, each Milnor primitive `Q₀, Q₁, Q₂` kills the bottom class `[1]`. -/
theorem doubleAOne_milnorPrimitive_smul_one (i : Fin 3) :
    (⟨milnorPrimitive 2 i, milnorPrimitive_mem_aTwo i (Nat.lt_succ_iff.mp i.isLt)⟩ :
      finiteSubalgebra 2 2) • (Submodule.Quotient.mk 1 : DoubleAOne) = 0 := by
  rw [← Submodule.Quotient.mk_smul, smul_eq_mul, mul_one, Submodule.Quotient.mk_eq_zero]
  unfold Subalgebra.hopfQuotientIdeal
  exact Submodule.subset_span ⟨(show milnorPrimitive 2 i ∈ exteriorSubalgebra 2 2 by
    unfold exteriorSubalgebra; exact Algebra.subset_adjoin ⟨i, rfl⟩),
    augmentation_milnorPrimitive i⟩

/-- In the cohomological grading of `A(2)//E(2)`, the class `Sq²·[1]` lies in degree `2`. -/
theorem doubleAOne_sq_two_mem_grading_two :
    (Submodule.Quotient.mk (aTwoSq 1) : DoubleAOne) ∈ DoubleAOne.grading 2 := by
  unfold DoubleAOne.grading Subalgebra.hopfQuotientGrading
  rw [if_pos (by norm_num)]
  refine AddSubgroup.mem_map.2 ⟨aTwoSq 1, ?_, rfl⟩
  show power 2 (2 ^ 1) ∈ homogeneous 2 (2 : ℤ).toNat
  exact Submodule.subset_span ⟨[Generator.power 2], by decide, by simp [power]⟩

open ComplementaryLemmas.Steenrod in
/-- On the element `ξ₁^{2^j}` of Milnor's dual, `Sqⁿ` has the value `1` for `n = 2^j`, and
it vanishes for all other `n > 0`. -/
theorem square_xi_one_pow (j n : ℕ) : square n (DualTwo.xi 1 ^ 2 ^ j) =
    if n = 0 then DualTwo.xi 1 ^ 2 ^ j else if n = 2 ^ j then 1 else 0 := by
  have h : total (DualTwo.xi 1) = Polynomial.C (DualTwo.xi 1) + Polynomial.X := by
    simp [total, DualTwo.xi, milnorXi]
  rw [square_apply, map_pow, h, add_pow_char_pow, ← map_pow, Polynomial.coeff_add,
    Polynomial.coeff_C, Polynomial.coeff_X_pow]
  have := Nat.two_pow_pos j
  split_ifs <;> first | omega | simp

open ComplementaryLemmas.Steenrod in
/-- The Steenrod operations of positive degree vanish on `1`. -/
theorem square_one {n : ℕ} (hn : n ≠ 0) : square n 1 = 0 := by
  rw [square_apply, map_one, Polynomial.coeff_one, if_neg hn]

open ComplementaryLemmas.Steenrod in
/-- On the element `ξ₁²` of Milnor's dual `Sq²` has the value `1`, and the Milnor
primitives `Q₀, Q₁, Q₂` vanish on `1` and on `ξ₁²`. -/
theorem action_xi_one_sq : action (power 2 2) (DualTwo.xi 1 ^ 2) = 1 ∧ ∀ i : Fin 3,
    action (milnorPrimitive 2 i) 1 = 0 ∧ action (milnorPrimitive 2 i) (DualTwo.xi 1 ^ 2) = 0 := by
  have hs (n : ℕ) := square_xi_one_pow 1 n
  rw [pow_one] at hs
  have hb : action (bockstein 2) = square 1 := by simp [action, bockstein]
  have h2 : action (powerGenerator 2 0) = square 2 := action_power 2
  have h4 : action (powerGenerator 2 1) = square 4 := action_power 4
  refine ⟨by rw [action_power, hs]; rfl, fun i => ?_⟩
  fin_cases i <;> simp [milnorPrimitive, hb, h2, h4, hs, square_one]

open ComplementaryLemmas.Steenrod in
/-- On `ξ₁²` the algebra `E(2)` acts through the augmentation. -/
theorem action_xi_one_sq_of_mem {b : SteenrodAlgebra 2} (hb : b ∈ exteriorSubalgebra 2 2) :
    action b (DualTwo.xi 1 ^ 2) = augmentation 2 b • DualTwo.xi 1 ^ 2 := by
  induction hb using Algebra.adjoin_induction with
  | mem x hx =>
    obtain ⟨i, rfl⟩ := hx
    rw [(action_xi_one_sq.2 i).2, augmentation_milnorPrimitive, zero_smul]
  | algebraMap r => rw [AlgHom.commutes, AlgHom.commutes]; rfl
  | add x y _ _ hx hy => rw [map_add, map_add, add_smul, LinearMap.add_apply, hx, hy]
  | mul x y _ _ hx hy =>
    rw [map_mul, map_mul, mul_smul, Module.End.mul_apply, hy, map_smul, hx, smul_comm]

open ComplementaryLemmas.Steenrod in
/-- The class `Sq²·[1]` of `A(2)//E(2)` is not zero: on `ξ₁²` the augmentation ideal of `E(2)`
vanishes, and `Sq²` does not. -/
theorem doubleAOne_sq_two_ne_zero : (Submodule.Quotient.mk (aTwoSq 1) : DoubleAOne) ≠ 0 := by
  intro h
  have key (a : finiteSubalgebra 2 2) (ha : (Submodule.Quotient.mk a : DoubleAOne) = 0) :
      action (a : SteenrodAlgebra 2) (DualTwo.xi 1 ^ 2) = 0 := by
    have hm := (Submodule.Quotient.mk_eq_zero _).1 ha
    clear ha
    induction hm using Submodule.span_induction with
    | mem x hx =>
      exact (action_xi_one_sq_of_mem hx.1).trans ((congrArg (· • _) hx.2).trans (zero_smul _ _))
    | zero => simp
    | add x y _ _ hx hy =>
      rw [Subalgebra.coe_add, map_add, LinearMap.add_apply, hx, hy, add_zero]
    | smul r x _ hx =>
      rw [smul_eq_mul, Subalgebra.coe_mul, map_mul, Module.End.mul_apply, hx, map_zero]
  exact one_ne_zero (action_xi_one_sq.1.symm.trans (key _ h))

open ComplementaryLemmas.Steenrod in
/-- The class `Sq²·[1]` of `A//E(2) ≅ H^*(BP⟨2⟩)` is not zero. -/
theorem exteriorQuotient_sq_two_ne_zero :
    (Submodule.Quotient.mk (power 2 2) :
      (exteriorSubalgebra 2 2).HopfQuotient (augmentation 2)) ≠ 0 := by
  intro h
  have key (a : SteenrodAlgebra 2) (ha : (Submodule.Quotient.mk a :
      (exteriorSubalgebra 2 2).HopfQuotient (augmentation 2)) = 0) :
      action a (DualTwo.xi 1 ^ 2) = 0 := by
    have hm := (Submodule.Quotient.mk_eq_zero _).1 ha
    clear ha
    induction hm using Submodule.span_induction with
    | mem x hx => rw [action_xi_one_sq_of_mem hx.1, hx.2, zero_smul]
    | zero => simp
    | add x y _ _ hx hy => rw [map_add, LinearMap.add_apply, hx, hy, add_zero]
    | smul r x _ hx => rw [smul_eq_mul, map_mul, Module.End.mul_apply, hx, map_zero]
  exact one_ne_zero (action_xi_one_sq.1.symm.trans (key _ h))

section cohomology

open SpectrumCohomology

open ComplementaryLemmas in
/-- An example of mod `p` cohomology, in bigraded vector spaces. -/
noncomputable def bigradedCohomology (p : ℕ) [Fact p.Prime] :
    SpectrumCohomology p (Bigraded p) where
  H := Bigraded.em p (SteenrodAlgebra p)
  unit := Bigraded.unit _
  homotopy_eq_zero _ hk f := Bigraded.homotopy_eq_zero _ hk f
  homotopy_zero := Bigraded.homotopy_zero _
  p_smul_unit := Bigraded.p_smul_unit _
  unit_ne_zero := Bigraded.unit_ne_zero _
  operation n := AddMonoidHom.mk' (fun a => Bigraded.operation _ n a) fun a b =>
    (congrArg (Bigraded.operation _ n) (Submodule.coe_add a b)).trans
      (Bigraded.operation_add _ n (a : SteenrodAlgebra p) b)
  operation_injective n a b h := Subtype.ext (Bigraded.operation_injective n h)
  operation_one a ha := (congrArg (Bigraded.operation _ 0) ha).trans
    (Bigraded.operation_one _ Nat.cast_zero)
  operation_mul {m n k} h a b c hc :=
    (congrArg (Bigraded.operation (SteenrodAlgebra p) k) hc).trans
      (Bigraded.operation_mul (SteenrodAlgebra p) (m := m) (n := n) (by exact_mod_cast h)
        (a : SteenrodAlgebra p) (b : SteenrodAlgebra p))

universe u

variable {p : ℕ} [Fact p.Prime] {C : Type (u + 1)} [Category.{u} C] [Preadditive C] [HasShift C ℤ]
  [MonoidalCategory C] (S : SpectrumCohomology p C)

/-- `H⁰(S; 𝔽_p) ≅ 𝔽_p` for the sphere spectrum `S`. -/
theorem cohomology_sphere_zero : Nonempty (S.cohomology (𝟙_ C) 0 ≃+ ZMod p) := by
  have hp : p • S.unit = 0 := S.p_smul_unit
  have ho : addOrderOf S.unit = p := addOrderOf_eq_prime hp S.unit_ne_zero
  let f : ZMod p →+ (𝟙_ C ⟶ S.H) := ZMod.lift p ⟨zmultiplesHom _ S.unit, by simpa using hp⟩
  have hf : Function.Bijective f := by
    refine ⟨(ZMod.lift_injective _).2 fun m hm => ?_, fun x => ?_⟩
    · rw [ZMod.intCast_zmod_eq_zero_iff_dvd, ← ho, addOrderOf_dvd_iff_zsmul_eq_zero]
      exact hm
    · obtain ⟨m, rfl⟩ := S.homotopy_zero x
      exact ⟨(m : ℤ), (ZMod.lift_coe _ _ _).trans (natCast_zsmul _ _)⟩
  exact ⟨((AddEquiv.ofBijective f hf).trans
    (AddEquiv.mk' (ShiftedHom.homEquiv 0 rfl) fun _ _ => ShiftedHom.mk₀_add 0 rfl _ _)).symm⟩

/-- The action of the Steenrod algebra is natural: `a · (x ∘ f) = (a · x) ∘ f`. -/
theorem act_comp {X Y : C} (f : X ⟶ Y) {k : ℕ} (a : homogeneous p k) {n m : ℤ} (h : k + n = m)
    (x : S.cohomology Y n) :
    act a h (f ≫ x : S.cohomology X n) = (f ≫ act a h x : S.cohomology X m) :=
  Category.assoc _ _ _

/-- The unit of the Steenrod algebra acts as the identity. -/
theorem act_one {X : C} {n : ℤ} (x : S.cohomology X n) (a : homogeneous p 0)
    (ha : (a : SteenrodAlgebra p) = 1) : act a (by simp) x = x := by
  rw [act, S.operation_one a ha]
  exact ShiftedHom.comp_mk₀_id x _ _

/-- The action of a product: `(a b) · x = a · (b · x)`. -/
theorem act_mul {X : C} {i j k : ℕ} (a : homogeneous p i) (b : homogeneous p j)
    (c : homogeneous p k) (hc : (c : SteenrodAlgebra p) = a * b) (hk : i + j = k) {l m n : ℤ}
    (hm : j + l = m) (hn : i + m = n) (x : S.cohomology X l) :
    act c (by omega) x = act a hn (act b hm x) := by
  rw [act, S.operation_mul hk a b c hc]
  exact (ShiftedHom.comp_assoc x (S.operation j b) (S.operation i a) hm (by exact_mod_cast hk)
    (by omega)).symm

/-- The action is additive in the cohomology class. -/
theorem act_add {X : C} {k : ℕ} (a : homogeneous p k) {n m : ℤ} (h : k + n = m)
    (x y : S.cohomology X n) : act a h (x + y) = act a h x + act a h y :=
  ShiftedHom.add_comp x y _ h

/-- A Steenrod operation that kills all cohomology classes of degree `0` is zero. -/
theorem eq_zero_of_act_eq_zero {k : ℕ} (a : homogeneous p k)
    (ha : ∀ (X : C) (x : S.cohomology X 0), act a (add_zero (k : ℤ)) x = 0) : a = 0 := by
  refine S.operation_injective k ?_
  rw [map_zero, ← ha S.H (ShiftedHom.mk₀ 0 rfl (𝟙 S.H))]
  exact (ShiftedHom.mk₀_id_comp 0 rfl (S.operation k a)).symm

variable [∀ n : ℤ, (shiftFunctor C n).Additive]

/-- The action is additive in the operation. -/
theorem add_act {X : C} {k : ℕ} (a b : homogeneous p k) {n m : ℤ} (h : k + n = m)
    (x : S.cohomology X n) : act (a + b) h x = act a h x + act b h x := by
  rw [act, map_add]
  exact ShiftedHom.comp_add x _ _ h

/-- `Hⁿ(S; 𝔽_p) = 0` for the sphere spectrum `S` and `n ≠ 0`. -/
theorem cohomology_sphere_eq_zero {n : ℤ} (hn : n ≠ 0) (x : S.cohomology (𝟙_ C) n) : x = 0 := by
  have h := S.homotopy_eq_zero (-n) (neg_ne_zero.2 hn)
    (x⟦-n⟧' ≫ (shiftFunctorCompIsoId C n (-n) (add_neg_cancel n)).hom.app S.H)
  refine (shiftFunctor C (-n)).map_injective ?_
  rw [Functor.map_zero, ← cancel_mono ((shiftFunctorCompIsoId C n (-n)
    (add_neg_cancel n)).hom.app S.H), Limits.zero_comp]
  exact h

/-- The cohomology groups are vector spaces over `𝔽_p`. -/
theorem p_smul_cohomology {X : C} {n : ℤ} (x : S.cohomology X n) : p • x = 0 := by
  let a : homogeneous p 0 := ⟨1, Submodule.subset_span ⟨[], by simp, by simp⟩⟩
  have ha : p • a = 0 := by
    rw [← Nat.cast_smul_eq_nsmul (ZMod p), ZMod.natCast_self, zero_smul]
  have h (k : ℕ) : act (k • a) (by simp) x = k • x := by
    induction k with
    | zero => rw [zero_smul, zero_smul, act, map_zero]; exact ShiftedHom.comp_zero _ x _
    | succ k ih => rw [succ_nsmul, succ_nsmul, add_act, ih, act_one S x a rfl]
  rw [← h p, ha, act, map_zero]
  exact ShiftedHom.comp_zero _ x _

end cohomology

/-- The degree of a power operation. -/
theorem power_mem_homogeneous (p : ℕ) [Fact p.Prime] (i : ℕ) :
    power p i ∈ homogeneous p ((Generator.power i).degree p) :=
  Submodule.subset_span ⟨[.power i], by simp, by simp [power]⟩

/-- `Qᵢ` has the degree `2^{i+1} - 1`. -/
theorem milnorPrimitive_mem_homogeneous : ∀ i : ℕ,
    milnorPrimitive 2 i ∈ homogeneous 2 (2 ^ (i + 1) - 1)
  | 0 => Submodule.subset_span ⟨[.bockstein], by simp [Generator.degree],
      by simp [milnorPrimitive, bockstein]⟩
  | i + 1 => by
    have hg : powerGenerator 2 i ∈ homogeneous 2 (2 ^ (i + 1)) := by
      have h := power_mem_homogeneous 2 (2 ^ (i + 1))
      simpa [powerGenerator, Generator.degree] using h
    have hq := milnorPrimitive_mem_homogeneous i
    have hm := (ComplementaryLemmas.SteenrodGrading.gradedMonoid 2).mul_mem
    have h₁ := Nat.one_le_two_pow (n := i + 1)
    have h₂ : 2 ^ (i + 1 + 1) - 1 = 2 ^ (i + 1) + (2 ^ (i + 1) - 1) := by
      rw [pow_succ 2 (i + 1)]
      omega
    rw [milnorPrimitive, h₂]
    exact sub_mem (hm hg hq) (add_comm (2 ^ (i + 1)) _ ▸ hm hq hg)

section finite

open SpectrumCohomology

variable {C : Type*} [Category C] [Limits.HasZeroObject C] [HasShift C ℤ] [Preadditive C]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C] [MonoidalCategory C]

/-- The class `[1]` of `A(2)//E(2)` has degree `0`. -/
theorem doubleAOne_one_mem_grading_zero :
    (Submodule.Quotient.mk 1 : DoubleAOne) ∈ DoubleAOne.grading 0 := by
  unfold DoubleAOne.grading Subalgebra.hopfQuotientGrading
  rw [if_pos le_rfl]
  exact AddSubgroup.mem_map.2 ⟨1, Submodule.subset_span ⟨[], by decide, by simp⟩, rfl⟩

/-- Every `Φ = Φ(A(1))` has a class `x ∈ H⁰(Φ; 𝔽₂)` with `Sq²x ≠ 0`. -/
theorem doubleAOneSpectrum_exists_sq_two_ne_zero (S : SpectrumCohomology 2 C)
    (Φ : S.DoubleAOneSpectrum) : ∃ x : S.cohomology Φ.obj 0,
      act (⟨power 2 2, power_mem_homogeneous 2 2⟩ : homogeneous 2 2) (add_zero _) x ≠ 0 := by
  refine ⟨(Φ.iso 0).symm ⟨_, doubleAOne_one_mem_grading_zero⟩,
    fun h => doubleAOne_sq_two_ne_zero ?_⟩
  have h₁ := Φ.iso_act (aTwoSq 1) (power_mem_homogeneous 2 2) (add_zero _)
    ((Φ.iso 0).symm ⟨_, doubleAOne_one_mem_grading_zero⟩)
  rw [AddEquiv.apply_symm_apply, ← Submodule.Quotient.mk_smul, smul_eq_mul, mul_one] at h₁
  exact h₁.symm.trans ((congrArg (fun y => (Φ.iso _ y : DoubleAOne)) h).trans
    (congrArg Subtype.val (map_zero (Φ.iso _))))

/-- The operation `P¹` at the prime `3`, of degree `4`. -/
def powerOne : homogeneous 3 4 := ⟨power 3 1, power_mem_homogeneous 3 1⟩

/-- Every `Ψ` has a class `x ∈ H⁰(Ψ; 𝔽₃)` with `P¹P¹x ≠ 0`. -/
theorem psiSpectrum_exists_power_power_ne_zero (S : SpectrumCohomology 3 C) (Ψ : S.PsiSpectrum) :
    ∃ x : S.cohomology Ψ.obj 0,
      act powerOne (show 4 + 4 = (8 : ℤ) by norm_num) (act powerOne (add_zero 4) x) ≠ 0 := by
  have h₀ : (1 : reducedPowerSubalgebra 3 0) ∈
      cohomologicalGrading (R := reducedPowerSubalgebra 3 0)
        (fun n => (homogeneous 3 n).comap (reducedPowerSubalgebra 3 0).val.toLinearMap) 0 := by
    unfold cohomologicalGrading
    rw [if_pos le_rfl]
    exact Submodule.subset_span ⟨[], by decide, by simp⟩
  let P : reducedPowerSubalgebra 3 0 :=
    ⟨power 3 1, by unfold reducedPowerSubalgebra; exact Algebra.subset_adjoin ⟨0, by simp⟩⟩
  refine ⟨(Ψ.iso 0).symm ⟨1, h₀⟩, fun h =>
    ComplementaryLemmas.ReducedPowerModule.power_one_mul_power_one_ne_zero ?_⟩
  have h₁ := Ψ.iso_act P powerOne.2 (show 4 + 4 = (8 : ℤ) by norm_num)
    (act powerOne (add_zero 4) ((Ψ.iso 0).symm ⟨1, h₀⟩))
  have h₂ := Ψ.iso_act P powerOne.2 (add_zero 4) ((Ψ.iso 0).symm ⟨1, h₀⟩)
  rw [AddEquiv.apply_symm_apply, smul_eq_mul, mul_one] at h₂
  exact congrArg Subtype.val ((congrArg (P * ·) h₂).symm.trans (h₁.symm.trans
    ((congrArg (fun y => (Ψ.iso 8 y : reducedPowerSubalgebra 3 0)) h).trans
      (congrArg Subtype.val (map_zero (Ψ.iso 8))))))

/-- If the stable homotopy groups of spheres are finitely generated, then a homotopy class of `Φ` or
`Ψ` that is divisible by all powers of `p` is zero. So `Φ ∨ Hℚ` and `Ψ ∨ Hℚ`, which have the same
mod `p` cohomology as `Φ` and `Ψ`, do not qualify. -/
theorem finiteRealization_eq_zero_of_forall_dvd {p : ℕ} [Fact p.Prime]
    (hS : ∀ k n : ℤ, IsNoetherian ℤ ((𝟙_ C)⟦k⟧ ⟶ (𝟙_ C)⟦n⟧)) {S : SpectrumCohomology p C}
    {l : List ℤ} {B : Subalgebra (ZMod p) (SteenrodAlgebra p)} {M : Type*} [AddCommGroup M]
    [Module B M] {𝓜 : ℤ → AddSubgroup M} (X : S.FiniteRealization l B M 𝓜) {k : ℤ}
    (x : (𝟙_ C)⟦k⟧ ⟶ X.obj) (hx : ∀ m : ℕ, ∃ y, p ^ m • y = x) : x = 0 :=
  ComplementaryLemmas.FiniteComplex.eq_zero_of_isLocalizationAt X.isLocalization
    (ComplementaryLemmas.FiniteComplex.isNoetherian_of_hasCells hS k l X.hasCells) x hx

end finite

section bottom

open SpectrumCohomology

variable {C : Type*} [Category C] [Preadditive C] [HasShift C ℤ] [MonoidalCategory C]
  {S : SpectrumCohomology 2 C} {B : Subalgebra (ZMod 2) (SteenrodAlgebra 2)}
  (X : S.Realization ⊤ (B.HopfQuotient (augmentation 2))
    (B.hopfQuotientGrading (augmentation 2) (homogeneous 2)))

/-- For `H^*(X) ≅ A//B`, the class in `H⁰(X)` that corresponds to `[1]`. -/
noncomputable def bottomClass : S.cohomology X.obj 0 :=
  (X.iso 0).symm ⟨Submodule.Quotient.mk 1, by
    unfold Subalgebra.hopfQuotientGrading
    rw [if_pos le_rfl]
    exact AddSubgroup.mem_map.2 ⟨1, Submodule.subset_span ⟨[], by decide, by simp⟩, rfl⟩⟩

/-- A Steenrod operation `a` kills the bottom class if and only if `a` is zero in `A//B`. -/
theorem act_bottomClass_eq_zero_iff {k : ℕ} (a : homogeneous 2 k) :
    act a (add_zero _) (bottomClass X) = 0 ↔
      (Submodule.Quotient.mk (a : SteenrodAlgebra 2) : B.HopfQuotient (augmentation 2)) = 0 := by
  have h := X.iso_act ⟨a, Algebra.mem_top⟩ a.2 (add_zero _) (bottomClass X)
  rw [bottomClass, AddEquiv.apply_symm_apply] at h
  have h₁ := h.trans (congrArg Submodule.Quotient.mk (mul_one (a : SteenrodAlgebra 2)))
  refine ⟨fun h₀ => h₁.symm.trans ?_, fun h₀ => (X.iso k).injective
    ((Subtype.ext (h₁.trans h₀)).trans (map_zero _).symm)⟩
  exact congrArg Subtype.val ((congrArg (X.iso k) h₀).trans (map_zero _))

end bottom

/-- The ring `ℤ_(2)[v₁, v₂]`. -/
abbrev TwoVariables : Type :=
  MvPolynomial (Fin 2) (Localization.AtPrime (Ideal.span {((2 : ℕ) : ℤ)}))

/-- An element of `ℤ_(2)[v₁, v₂]` that is divisible by all powers of `2` is zero. -/
theorem twoVariables_eq_zero_of_forall_dvd (f : TwoVariables)
    (hf : ∀ m : ℕ, (2 ^ m : TwoVariables) ∣ f) : f = 0 := by
  have h2 : Ideal.span {(2 : TwoVariables)} ≠ ⊤ := by
    rw [Ne, Ideal.span_singleton_eq_top]
    intro h
    have h' : MvPolynomial.constantCoeff (2 : TwoVariables) = algebraMap ℤ _ 2 :=
      (map_ofNat _ 2).trans (map_ofNat _ 2).symm
    exact (IsLocalization.AtPrime.isUnit_to_map_iff _ (Ideal.span {((2 : ℕ) : ℤ)}) _).1
      (h' ▸ h.map MvPolynomial.constantCoeff) (Ideal.mem_span_singleton_self _)
  have h := Ideal.iInf_pow_eq_bot_of_isDomain (Ideal.span {(2 : TwoVariables)}) h2
  refine (Submodule.mem_bot TwoVariables).1 (h ▸ (Submodule.mem_iInf _).2 fun m => ?_)
  rw [Ideal.span_singleton_pow]
  exact Ideal.mem_span_singleton.2 (hf m)

section lawsonNaumann

open SpectrumCohomology

attribute [local instance] LawsonNaumann.monObj

variable {C : Type*} [Category C] [Preadditive C] [HasShift C ℤ] [MonoidalCategory C]
  [BraidedCategory C] [∀ X : C, (tensorRight X).CommShift ℤ] {S : SpectrumCohomology 2 C}
  (L : S.LawsonNaumann)

/-- A homotopy class of `tmf₁(3)` that is divisible by all powers of `2` is zero. So
`tmf₁(3) × Hℚ`, which has the same mod 2 cohomology as `tmf₁(3)`, does not qualify. -/
theorem lawsonNaumann_eq_zero_of_forall_dvd {n : ℤ} (x : (𝟙_ C)⟦n⟧ ⟶ L.tmfOneThree)
    (hx : ∀ m : ℕ, ∃ y, 2 ^ m • y = x) : x = 0 := by
  refine (L.homotopy.iso n).injective (Subtype.ext ?_)
  rw [map_zero]
  refine twoVariables_eq_zero_of_forall_dvd _ fun m => ?_
  obtain ⟨y, rfl⟩ := hx m
  exact ⟨L.homotopy.iso n y, by rw [map_nsmul, AddSubgroup.coe_nsmul, nsmul_eq_mul]; push_cast; rfl⟩

/-- The same for `BP⟨2⟩`. -/
theorem lawsonNaumann_bp_eq_zero_of_forall_dvd {n : ℤ} (x : (𝟙_ C)⟦n⟧ ⟶ L.bp.obj)
    (hx : ∀ m : ℕ, ∃ y, 2 ^ m • y = x) : x = 0 := by
  have h := lawsonNaumann_eq_zero_of_forall_dvd L (x ≫ L.equiv.inv) fun m => by
    obtain ⟨y, rfl⟩ := hx m
    exact ⟨y ≫ L.equiv.inv, (Preadditive.nsmul_comp _ _ _).symm⟩
  rwa [← cancel_mono L.equiv.inv, Limits.zero_comp]

/-- The same for `tmf`. -/
theorem lawsonNaumann_tmf_eq_zero_of_forall_dvd {n : ℤ} (x : (𝟙_ C)⟦n⟧ ⟶ L.tmf.obj)
    (hx : ∀ m : ℕ, ∃ y, 2 ^ m • y = x) : x = 0 :=
  ComplementaryLemmas.FiniteComplex.eq_zero_of_forall_dvd (fun q hq => (L.tmf.isLocal _ q hq).1)
    (L.tmf_finiteType.exists_finset n) x hx

/-- The homotopy of `tmf₁(3)` has no zero divisors. -/
theorem lawsonNaumann_homotopyProduct_ne_zero {m n k : ℤ} (h : m + n = k)
    {x : (𝟙_ C)⟦m⟧ ⟶ L.tmfOneThree} {y : (𝟙_ C)⟦n⟧ ⟶ L.tmfOneThree} (hx : x ≠ 0) (hy : y ≠ 0) :
    ComplementaryLemmas.homotopyProduct h x y ≠ 0 := by
  intro h₀
  have h₁ := L.homotopy.iso_mul h x y
  rw [h₀, map_zero] at h₁
  obtain h₂ | h₂ := mul_eq_zero.1 h₁.symm
  · exact hx ((L.homotopy.iso m).injective ((Subtype.ext h₂).trans (map_zero _).symm))
  · exact hy ((L.homotopy.iso n).injective ((Subtype.ext h₂).trans (map_zero _).symm))

/-- The homotopy of `tmf₁(3)` is zero in odd degrees, since `v₁` and `v₂` have the degrees `2` and
`6`. -/
theorem lawsonNaumann_odd {n : ℤ} (hn : Odd n) (x : (𝟙_ C)⟦n⟧ ⟶ L.tmfOneThree) : x = 0 := by
  refine (L.homotopy.iso n).injective (Subtype.ext ?_)
  rw [map_zero]
  have h := (L.homotopy.iso n x).2
  refine MvPolynomial.ext _ _ fun d => ?_
  by_contra hd
  have hw := (MvPolynomial.mem_weightedHomogeneousSubmodule _ _ _ _).1 h hd
  rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (by simp), Fin.sum_univ_two] at hw
  obtain ⟨m, rfl⟩ := hn
  simp at hw
  omega

/-- The generators `Sq¹, Sq², Sq⁴` of `A(2)` kill the class `[1]` in `H⁰(tmf)`, and the Milnor
primitives `Q₀, Q₁, Q₂` kill the class `[1]` in `H⁰(BP⟨2⟩)`, where `Sq²[1] ≠ 0`. -/
theorem lawsonNaumann_bottomClass :
    (∀ j : Fin 3, act (⟨_, power_mem_homogeneous 2 (2 ^ (j : ℕ))⟩ : homogeneous 2 _) (add_zero _)
      (bottomClass L.tmf) = 0) ∧
    (∀ i : Fin 3, act (⟨_, milnorPrimitive_mem_homogeneous i⟩ : homogeneous 2 _) (add_zero _)
      (bottomClass L.bp) = 0) ∧
    act (⟨_, power_mem_homogeneous 2 2⟩ : homogeneous 2 _) (add_zero _) (bottomClass L.bp) ≠ 0 := by
  refine ⟨fun j => ?_, fun i => ?_, fun h => ?_⟩
  · rw [act_bottomClass_eq_zero_iff, Submodule.Quotient.mk_eq_zero]
    unfold Subalgebra.hopfQuotientIdeal
    exact Submodule.subset_span ⟨(aTwoSq j).2, augmentation_power_two (Nat.two_pow_pos _)⟩
  · rw [act_bottomClass_eq_zero_iff, Submodule.Quotient.mk_eq_zero]
    unfold Subalgebra.hopfQuotientIdeal exteriorSubalgebra
    exact Submodule.subset_span ⟨Algebra.subset_adjoin ⟨i, rfl⟩, augmentation_milnorPrimitive i⟩
  · exact exteriorQuotient_sq_two_ne_zero ((act_bottomClass_eq_zero_iff L.bp _).1 h)

end lawsonNaumann

section cofiber

variable {C : Type*} [Category C] [Limits.HasZeroObject C] [HasShift C ℤ] [Preadditive C]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C]

/-- The chosen cofibre triangle `X → Y → C_f → X[1]` is distinguished (with the chosen sign of
the connecting map). -/
theorem cofiber_triangle_distinguished {X Y : C} (f : X ⟶ Y) :
    Triangle.mk f (cofiberπ f) (cofiberδ f) ∈ distTriang C :=
  (distinguished_cocone_triangle f).choose_spec.choose_spec.choose_spec

/-- The cofibre of an identity is zero. -/
theorem isZero_cofiber_id (X : C) : Limits.IsZero (cofiber (𝟙 X)) :=
  (Triangle.isZero₃_iff_isIso₁ _ (cofiber_triangle_distinguished (𝟙 X))).2
    (inferInstanceAs (IsIso (𝟙 X)))

variable [MonoidalCategory C] [MonoidalPreadditive C]

/-- `X/𝟙 = X ⊗ C_𝟙` is zero: the cofibre of the identity of the unit is. -/
theorem isZero_smashCofiber_id (X : C) : Limits.IsZero (smashCofiber X (𝟙 (𝟙_ C))) := by
  rw [smashCofiber, Limits.IsZero.iff_id_eq_zero, ← MonoidalCategory.whiskerLeft_id,
    (isZero_cofiber_id (𝟙_ C)).eq_of_src (𝟙 _) 0, MonoidalPreadditive.whiskerLeft_zero]

/-- If `X` is zero, then so is `X/f = X ⊗ C_f` for every `f : Y → 𝟙`. -/
theorem isZero_smashCofiber_of_isZero {X : C} (hX : Limits.IsZero X) {Y : C} (f : Y ⟶ 𝟙_ C) :
    Limits.IsZero (smashCofiber X f) := by
  rw [smashCofiber, Limits.IsZero.iff_id_eq_zero, ← MonoidalCategory.id_whiskerRight,
    hX.eq_of_src (𝟙 X) 0, MonoidalPreadditive.zero_whiskerRight]

end cofiber

/-- In `M_{2^j}`, each generator `Sq^{2^k}` with `k ≠ j` kills `[1]` (for example `Sq²[1] = 0` in
`M₁`). -/
theorem minimalModule_sq_smul_one_of_ne (j k : Fin 3) (hk : k ≠ j) :
    aTwoSq k • (Submodule.Quotient.mk 1 : MinimalModule j) = 0 := by
  rw [← Submodule.Quotient.mk_smul, smul_eq_mul, mul_one, Submodule.Quotient.mk_eq_zero]
  unfold minimalModuleIdeal
  exact Submodule.subset_span (Or.inl ⟨k, hk, rfl⟩)

/-- In `M_{2^j}`, the augmentation ideal of `A(2)` kills the top class `Sq^{2^j}·[1]`. -/
theorem minimalModule_augIdeal_smul_top (j : Fin 3) (a : finiteSubalgebra 2 2)
    (ha : augmentation 2 a = 0) :
    a • aTwoSq j • (Submodule.Quotient.mk 1 : MinimalModule j) = 0 := by
  rw [← Submodule.Quotient.mk_smul, ← Submodule.Quotient.mk_smul, smul_eq_mul, smul_eq_mul,
    mul_one, Submodule.Quotient.mk_eq_zero]
  unfold minimalModuleIdeal
  exact Submodule.subset_span (Or.inr ⟨a, ha, rfl⟩)

/-- `M_{2^j}` is not zero: the class `[1]` is nonzero, since the defining ideal lies in the kernel
of the augmentation. -/
theorem minimalModule_one_ne_zero (j : Fin 3) :
    (Submodule.Quotient.mk 1 : MinimalModule j) ≠ 0 := by
  intro h
  have hle : minimalModuleIdeal (R := finiteSubalgebra 2 2) aTwoSq
      ((augmentation 2).comp (finiteSubalgebra 2 2).val) j ≤
      RingHom.ker (((augmentation 2).comp (finiteSubalgebra 2 2).val) :
        finiteSubalgebra 2 2 →+* ZMod 2) := by
    refine Submodule.span_le.mpr ?_
    rintro x (⟨k, -, rfl⟩ | ⟨a, ha, rfl⟩)
    · exact augmentation_power_two (Nat.two_pow_pos _)
    · show ((augmentation 2).comp (finiteSubalgebra 2 2).val) (a * aTwoSq j) = 0
      rw [map_mul, ha, zero_mul]
  have h1 := RingHom.mem_ker.1 (hle ((Submodule.Quotient.mk_eq_zero _).1 h))
  rw [map_one] at h1
  exact one_ne_zero h1

open ComplementaryLemmas.Steenrod in
/-- In `M_{2^j}` the top class `Sq^{2^j}·[1]` is not zero: on the element `ξ₁^{2^j}` of Milnor's
dual the other generators of `A(2)` vanish, and `Sq^{2^j}` does not. -/
theorem minimalModule_top_ne_zero (j : Fin 3) :
    aTwoSq j • (Submodule.Quotient.mk 1 : MinimalModule j) ≠ 0 := by
  have hone (a : SteenrodAlgebra 2) (ha : a ∈ finiteSubalgebra 2 2) :
      action a 1 = augmentation 2 a • 1 := by
    induction ha using Algebra.adjoin_induction with
    | mem x hx =>
      obtain rfl | ⟨i, rfl⟩ := hx
      · have h₀ : augmentation 2 (bockstein 2) = 0 := augmentation_milnorPrimitive 0
        rw [h₀, zero_smul, ← square_one one_ne_zero]
        simp [action, bockstein]
      · have hi : powerGenerator 2 i = power 2 (2 ^ ((i : ℕ) + 1)) := by simp [powerGenerator]
        beta_reduce
        rw [hi, action_power, square_one (Nat.two_pow_pos _).ne',
          augmentation_power_two (Nat.two_pow_pos _), zero_smul]
    | algebraMap r => rw [AlgHom.commutes, AlgHom.commutes]; rfl
    | add x y _ _ hx hy => rw [map_add, map_add, add_smul, LinearMap.add_apply, hx, hy]
    | mul x y _ _ hx hy =>
      rw [map_mul, map_mul, mul_smul, Module.End.mul_apply, hy, map_smul, hx, smul_comm]
  have htop : action (aTwoSq j : SteenrodAlgebra 2) (DualTwo.xi 1 ^ 2 ^ (j : ℕ)) = 1 :=
    (congrArg (fun f => f (DualTwo.xi 1 ^ 2 ^ (j : ℕ))) (action_power _)).trans
      ((square_xi_one_pow _ _).trans ((if_neg (Nat.two_pow_pos _).ne').trans (if_pos rfl)))
  rw [← Submodule.Quotient.mk_smul, smul_eq_mul, mul_one]
  intro h
  have key (a : finiteSubalgebra 2 2) (ha : (Submodule.Quotient.mk a : MinimalModule j) = 0) :
      action (a : SteenrodAlgebra 2) (DualTwo.xi 1 ^ 2 ^ (j : ℕ)) = 0 := by
    have hm := (Submodule.Quotient.mk_eq_zero _).1 ha
    clear ha
    induction hm using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨k, hk, rfl⟩ | ⟨a, ha, rfl⟩ := hx
      · have hk' : 2 ^ (k : ℕ) ≠ 2 ^ (j : ℕ) := fun h =>
          hk (Fin.ext (Nat.pow_right_injective le_rfl h))
        exact (congrFun (congrArg _ (action_power _)) _).trans ((square_xi_one_pow _ _).trans
          ((if_neg (Nat.two_pow_pos _).ne').trans (if_neg hk')))
      · rw [Subalgebra.coe_mul, map_mul, Module.End.mul_apply, htop]
        exact (hone a a.2).trans ((congrArg (· • _) ha).trans (zero_smul _ _))
    | zero => simp
    | add x y _ _ hx hy =>
      rw [Subalgebra.coe_add, map_add, LinearMap.add_apply, hx, hy, add_zero]
    | smul r x _ hx =>
      rw [smul_eq_mul, Subalgebra.coe_mul, map_mul, Module.End.mul_apply, hx, map_zero]
  exact one_ne_zero (htop.symm.trans (key _ h))

end SteenrodAlgebra.TMFAdamsSanity
