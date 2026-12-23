import Mathlib.Algebra.DualNumber
import Mathlib.RingTheory.AdjoinRoot
import Canon.AlgebraicTopology.EllipticCohomology.TMF.ModuleAdamsSpectralSequence

noncomputable section

namespace SteenrodAlgebra.ModuleAdamsSanity

universe u v

open CategoryTheory Opposite MonoidalCategory Limits Pretriangulated
open scoped MonObj SteenrodAlgebra

/-- `ξ_{i+1} ∈ A_*` at `p = 3`. -/
abbrev xi (i : ℕ) : DualOdd 3 ℕ :=
  algebraMap (MvPolynomial ℕ (ZMod 3)) (DualOdd 3 ℕ) (MvPolynomial.X i)

/-- The quotient map `A_* → A_*/(ξ_{i+1}^{3^{h i}}, τ_j : j ∉ T)`. -/
abbrev mkQ {h : ℕ → ℕ} {T : Set ℕ} : DualOdd 3 ℕ →+* DualOdd.ProfileQuotient 3 h T :=
  RingQuot.mkRingHom _

/-- In a profile quotient, `ξ_{i+1}^{3^{h i}} = 0`. -/
theorem mk_xi_pow (h : ℕ → ℕ) (T : Set ℕ) (i : ℕ) :
    (mkQ (xi i) : DualOdd.ProfileQuotient 3 h T) ^ 3 ^ h i = 0 := by
  simpa [map_pow] using RingQuot.mkRingHom_rel (DualOdd.ProfileRel.xi (p := 3) (h := h) (T := T) i)

/-- In a profile quotient with `h 0 = 1`, `ξ₁² ≠ 0`: the map to `𝔽₃[X]/(X³)`, `ξ₁ ↦ X`, all other
generators `↦ 0`, respects the relations. -/
theorem mk_xi_zero_sq_ne_zero (h : ℕ → ℕ) (T : Set ℕ) (h0 : h 0 = 1) :
    (mkQ (xi 0) : DualOdd.ProfileQuotient 3 h T) ^ 2 ≠ 0 := by
  intro hz
  let R := MvPolynomial ℕ (ZMod 3)
  let B := AdjoinRoot (Polynomial.X ^ 3 : Polynomial (ZMod 3))
  let _ : Algebra R B := (MvPolynomial.aeval (R := ZMod 3) fun i : ℕ =>
    if i = 0 then AdjoinRoot.root (Polynomial.X ^ 3 : Polynomial (ZMod 3)) else 0).toRingHom
      |>.toAlgebra
  have hX : ∀ i, algebraMap R B (MvPolynomial.X i) =
      if i = 0 then AdjoinRoot.root (Polynomial.X ^ 3 : Polynomial (ZMod 3)) else 0 :=
    fun i => MvPolynomial.aeval_X _ _
  let f : DualOdd 3 ℕ →ₐ[R] B := ExteriorAlgebra.lift R ⟨0, fun _ => by simp⟩
  have hroot : AdjoinRoot.root (Polynomial.X ^ 3 : Polynomial (ZMod 3)) ^ 3 = 0 := by
    rw [← AdjoinRoot.mk_X, ← map_pow, AdjoinRoot.mk_self]
  have hf : ∀ ⦃x y⦄, DualOdd.ProfileRel 3 h T x y → f.toRingHom x = f.toRingHom y := by
    rintro _ _ (⟨i⟩ | ⟨j, hj⟩)
    · rw [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, AlgHom.commutes, map_zero, map_pow, hX]
      by_cases hi : i = 0
      · subst hi; rw [if_pos rfl, h0, pow_one, hroot]
      · rw [if_neg hi]; exact zero_pow (pow_ne_zero _ (by norm_num))
    · rw [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, map_zero]
      simp [f, DualOdd.tau]
  have hx : f.toRingHom (xi 0) = AdjoinRoot.root (Polynomial.X ^ 3 : Polynomial (ZMod 3)) := by
    rw [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, AlgHom.commutes, hX, if_pos rfl]
  have key := congrArg (RingQuot.lift ⟨f.toRingHom, hf⟩) hz
  rw [map_pow, mkQ, RingQuot.lift_mkRingHom_apply, map_zero, hx, ← AdjoinRoot.mk_X, ← map_pow,
    AdjoinRoot.mk_eq_zero, Polynomial.X_pow_dvd_iff] at key
  simpa using key 2 (by norm_num)

/-- In a profile quotient with `j ∈ T`, `τ_j ≠ 0`: the map to the dual numbers `𝔽₃[ε]`, `τ_j ↦ ε`,
all other generators `↦ 0`, respects the relations. -/
theorem mk_tau_ne_zero (h : ℕ → ℕ) (T : Set ℕ) (j : ℕ) (hj : j ∈ T) :
    (mkQ (DualOdd.tau 3 j) : DualOdd.ProfileQuotient 3 h T) ≠ 0 := by
  intro hz
  let R := MvPolynomial ℕ (ZMod 3)
  let _ : Algebra R (DualNumber (ZMod 3)) :=
    (MvPolynomial.aeval (R := ZMod 3) fun _ : ℕ => (0 : DualNumber (ZMod 3))).toRingHom.toAlgebra
  have hX : ∀ i, algebraMap R (DualNumber (ZMod 3)) (MvPolynomial.X i) = 0 :=
    fun i => MvPolynomial.aeval_X _ _
  let g : (ℕ →₀ R) →ₗ[R] DualNumber (ZMod 3) := (Finsupp.lapply j).smulRight DualNumber.eps
  have hg : ∀ m, g m * g m = 0 := fun m => by
    simp only [g, LinearMap.smulRight_apply]
    rw [smul_mul_smul_comm, DualNumber.eps_mul_eps, smul_zero]
  let f : DualOdd 3 ℕ →ₐ[R] DualNumber (ZMod 3) := ExteriorAlgebra.lift R ⟨g, hg⟩
  have hf : ∀ ⦃x y⦄, DualOdd.ProfileRel 3 h T x y → f.toRingHom x = f.toRingHom y := by
    rintro _ _ (⟨i⟩ | ⟨k, hk⟩)
    · rw [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, AlgHom.commutes, map_zero, map_pow, hX]
      exact zero_pow (pow_ne_zero _ (by norm_num))
    · have hkj : k ≠ j := fun e => hk (e ▸ hj)
      rw [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, map_zero]
      simp [f, g, DualOdd.tau, hkj]
  have key := congrArg (RingQuot.lift ⟨f.toRingHom, hf⟩) hz
  rw [mkQ, RingQuot.lift_mkRingHom_apply, map_zero] at key
  have hε : f.toRingHom (DualOdd.tau 3 j) = DualNumber.eps := by
    rw [AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
    simp [f, g, DualOdd.tau]
  have := congrArg TrivSqZeroExt.snd (hε.symm.trans key)
  simp at this

/-- In `P(0)_* = 𝔽₃[ξ₁]/(ξ₁³)`, `ξ₁³ = 0`. -/
theorem reducedPowerQuotient_xi_cube :
    (mkQ (xi 0) : DualOdd.reducedPowerQuotient 3 0) ^ 3 = 0 := by
  simpa using mk_xi_pow (fun i => 0 + 1 - i) ∅ 0

/-- In `P(0)_* = 𝔽₃[ξ₁]/(ξ₁³)`, `ξ₁² ≠ 0`. -/
theorem reducedPowerQuotient_xi_sq_ne_zero :
    (mkQ (xi 0) : DualOdd.reducedPowerQuotient 3 0) ^ 2 ≠ 0 :=
  mk_xi_zero_sq_ne_zero _ _ (by norm_num)

/-- In `P(0)_*`, `τ₀ = 0`: `P(0)_*` has no exterior part. -/
theorem reducedPowerQuotient_tau_zero :
    (mkQ (DualOdd.tau 3 0) : DualOdd.reducedPowerQuotient 3 0) = 0 :=
  (RingQuot.mkRingHom_rel (DualOdd.ProfileRel.tau 0 (by simp))).trans (map_zero _)

/-- In `E(1)_* = E(τ₀, τ₁)`, `τ₁ ≠ 0`. -/
theorem exteriorQuotient_tau_one_ne_zero :
    (mkQ (DualOdd.tau 3 1) : DualOdd.exteriorQuotient 3 1) ≠ 0 :=
  mk_tau_ne_zero _ _ 1 (by simp)

/-- In `E(1)_* = E(τ₀, τ₁)`, `ξ₁ = 0`. -/
theorem exteriorQuotient_xi_zero : (mkQ (xi 0) : DualOdd.exteriorQuotient 3 1) = 0 := by
  simpa using mk_xi_pow (fun _ => 0) {j | j ≤ 1} 0

/-- In `A(1)_* = 𝔽₃[ξ₁]/(ξ₁³) ⊗ E(τ₀, τ₁)`, `ξ₁³ = 0`. -/
theorem finiteQuotient_xi_cube : (mkQ (xi 0) : DualOdd.finiteQuotient 3 1) ^ 3 = 0 := by
  simpa using mk_xi_pow (fun i => 1 - i) {j | j ≤ 1} 0

/-- In `A(1)_*`, `ξ₁² ≠ 0`. -/
theorem finiteQuotient_xi_sq_ne_zero : (mkQ (xi 0) : DualOdd.finiteQuotient 3 1) ^ 2 ≠ 0 :=
  mk_xi_zero_sq_ne_zero _ _ (by norm_num)

/-- In `A(1)_*`, `τ₁ ≠ 0`. -/
theorem finiteQuotient_tau_one_ne_zero :
    (mkQ (DualOdd.tau 3 1) : DualOdd.finiteQuotient 3 1) ≠ 0 :=
  mk_tau_ne_zero _ _ 1 (by simp)

/-- In `Λ_* = P(0)_*`, `ξ₁² ≠ 0`. -/
theorem lambda_xi_sq_ne_zero : (mkQ (xi 0) : Λ_*) ^ 2 ≠ 0 :=
  mk_xi_zero_sq_ne_zero _ _ (by norm_num)

/-- In `Λ_* = P(0)_*`, `τ₀ = 0`. -/
theorem lambda_tau_zero : (mkQ (DualOdd.tau 3 0) : Λ_*) = 0 :=
  (RingQuot.mkRingHom_rel (DualOdd.ProfileRel.tau 0 (by simp))).trans (map_zero _)

section TMFModule

variable {C : Type u} [Category.{v} C] [Preadditive C] [HasShift C ℤ] [MonoidalCategory C]
  [MonoidalPreadditive C] [BraidedCategory C] {p : ℕ}

/-- `π_0 H` has exponent `p`. -/
theorem eilenbergMacLaneAlgebra_p_smul (H : EilenbergMacLaneAlgebra p C) (f : 𝟙_ C ⟶ H.obj) :
    p • f = 0 := by
  obtain ⟨m, rfl⟩ := H.homotopy_zero f
  rw [smul_comm, H.p_smul_one, smul_zero]

/-- `H` is not a zero object: its unit is nonzero. -/
theorem eilenbergMacLaneAlgebra_not_isZero (H : EilenbergMacLaneAlgebra p C) : ¬ IsZero H.obj :=
  fun hz => H.one_ne_zero (hz.eq_of_tgt _ _)

/-- `H^tmf_n(tmf) = 0` for `n ≠ 0`. -/
theorem moduleHomology_unit_subsingleton (H : EilenbergMacLaneAlgebra p C) (n : ℤ) (hn : n ≠ 0) :
    Subsingleton (H.moduleHomology (𝟙_ C) n) := by
  have h0 : ∀ x : (𝟙_ C)⟦n⟧ ⟶ H.obj ⊗ 𝟙_ C, x = 0 := fun x => by
    simpa using congrArg (· ≫ (ρ_ H.obj).inv) (H.homotopy_eq_zero n hn (x ≫ (ρ_ H.obj).hom))
  exact ⟨fun x y => (h0 x).trans (h0 y).symm⟩

/-- `[tmf⟦0⟧, H ∧_tmf tmf]` is cyclic of order `p`, generated by the unit class. -/
theorem unit_hom_zero (H : EilenbergMacLaneAlgebra p C) :
    ∃ e : (𝟙_ C)⟦(0 : ℤ)⟧ ⟶ H.obj ⊗ 𝟙_ C, (∀ x, ∃ m : ℕ, x = m • e) ∧ p • e = 0 ∧ e ≠ 0 := by
  refine ⟨(shiftFunctorZero C ℤ).hom.app (𝟙_ C) ≫ η[H.obj] ≫ (ρ_ H.obj).inv, fun x => ?_, ?_, ?_⟩
  · obtain ⟨m, hm⟩ := H.homotopy_zero ((shiftFunctorZero C ℤ).inv.app (𝟙_ C) ≫ x ≫ (ρ_ H.obj).hom)
    refine ⟨m, ?_⟩
    calc x = (shiftFunctorZero C ℤ).hom.app (𝟙_ C) ≫
          ((shiftFunctorZero C ℤ).inv.app (𝟙_ C) ≫ x ≫ (ρ_ H.obj).hom) ≫ (ρ_ H.obj).inv := by
          simp
      _ = _ := by rw [hm, Preadditive.nsmul_comp, Preadditive.comp_nsmul]
  · rw [← Preadditive.comp_nsmul, ← Preadditive.nsmul_comp, H.p_smul_one, zero_comp, comp_zero]
  · intro he
    apply H.one_ne_zero
    simpa using congrArg (fun g => (shiftFunctorZero C ℤ).inv.app (𝟙_ C) ≫ g ≫ (ρ_ H.obj).hom) he

/-- `H^tmf_0(tmf) = 𝔽_p`: it is cyclic of order `p`, generated by the unit class. -/
theorem moduleHomology_unit_zero (H : EilenbergMacLaneAlgebra p C) :
    ∃ e : H.moduleHomology (𝟙_ C) 0, (∀ x, ∃ m : ℕ, x = m • e) ∧ p • e = 0 ∧ e ≠ 0 :=
  unit_hom_zero H

/-- `H^tmf_n(X)` is an `𝔽_p`-vector space: `p • x = 0`, since `x = (μ ∧ 1) ∘ (η ∧ 1 ∧ 1) ∘ x` and
`∧_tmf` is additive, so `p • x` factors through `(p • η) ∧ 1 ∧ 1 = 0`. -/
theorem moduleHomology_p_smul (H : EilenbergMacLaneAlgebra p C) (X : C) (n : ℤ)
    (x : H.moduleHomology X n) : p • x = 0 := by
  change (𝟙_ C)⟦n⟧ ⟶ H.obj ⊗ X at x
  change p • x = 0
  have key : (λ_ (H.obj ⊗ X)).inv ≫ η[H.obj] ▷ (H.obj ⊗ X) ≫ (α_ _ _ _).inv ≫ μ[H.obj] ▷ X =
      𝟙 _ := by
    rw [whiskerRight_tensor]
    simp only [leftUnitor_tensor_inv, Category.assoc, Iso.hom_inv_id_assoc]
    rw [← comp_whiskerRight, ← comp_whiskerRight, MonObj.one_mul]
    simp
  have hsm : (p • η[H.obj]) ▷ (H.obj ⊗ X) = p • (η[H.obj] ▷ (H.obj ⊗ X)) :=
    (tensorRight (H.obj ⊗ X)).map_nsmul
  calc p • x = p • (x ≫ (λ_ (H.obj ⊗ X)).inv ≫ η[H.obj] ▷ (H.obj ⊗ X) ≫ (α_ _ _ _).inv ≫
        μ[H.obj] ▷ X) := by rw [key, Category.comp_id]
    _ = x ≫ (λ_ (H.obj ⊗ X)).inv ≫ (p • η[H.obj]) ▷ (H.obj ⊗ X) ≫ (α_ _ _ _).inv ≫
        μ[H.obj] ▷ X := by
      rw [hsm, Preadditive.nsmul_comp, Preadditive.comp_nsmul, Preadditive.comp_nsmul]
    _ = 0 := by rw [H.p_smul_one]; simp

/-- The counit `A^tmf_n → π_n H`, composition with `μ : H ∧_tmf H → H`, is split by the left unit
`η ∧ 1`. -/
theorem dualSteenrod_counit_surjective (H : EilenbergMacLaneAlgebra p C) (n : ℤ)
    (f : (𝟙_ C)⟦n⟧ ⟶ H.obj) :
    ∃ x : H.dualSteenrod n, (x : (𝟙_ C)⟦n⟧ ⟶ H.obj ⊗ H.obj) ≫ μ[H.obj] = f :=
  ⟨f ≫ (λ_ H.obj).inv ≫ η[H.obj] ▷ H.obj, by simp⟩

/-- `A^tmf_0 ≠ 0`: the unit class `1 ∧ 1` is nonzero, since `μ` sends it to the unit of `H`. -/
theorem dualSteenrod_zero_nontrivial (H : EilenbergMacLaneAlgebra p C) :
    Nontrivial (H.dualSteenrod 0) := by
  obtain ⟨x, hx⟩ := dualSteenrod_counit_surjective H 0
    ((shiftFunctorZero C ℤ).hom.app (𝟙_ C) ≫ η[H.obj])
  refine ⟨⟨x, 0, fun h => H.one_ne_zero ?_⟩⟩
  have h1 : (shiftFunctorZero C ℤ).hom.app (𝟙_ C) ≫ η[H.obj] = 0 :=
    hx.symm.trans ((congrArg (fun g : (𝟙_ C)⟦(0 : ℤ)⟧ ⟶ H.obj ⊗ H.obj => g ≫ μ[H.obj]) h).trans
      zero_comp)
  simpa using congrArg ((shiftFunctorZero C ℤ).inv.app (𝟙_ C) ≫ ·) h1

/-- `Γ_* = A^tmf_*` maps onto `π_* H` by `μ`. -/
theorem gamma_counit_surjective (H : EilenbergMacLaneAlgebra p C) (n : ℤ)
    (f : (𝟙_ C)⟦n⟧ ⟶ H.obj) :
    ∃ x : Γ_*[H] n, (x : (𝟙_ C)⟦n⟧ ⟶ H.obj ⊗ H.obj) ≫ μ[H.obj] = f :=
  dualSteenrod_counit_surjective H n f

variable [Fact p.Prime] [HasZeroObject C] [∀ n : ℤ, (shiftFunctor C n).Additive]
  [Pretriangulated C]

/-- The Baker–Lazarev spectral sequence vanishes in negative filtration: `E_r^{s,t} = 0` for
`s < 0`. -/
theorem moduleAdamsResolution_page_subsingleton {H : EilenbergMacLaneAlgebra p C} {X : C}
    (A : H.ModuleAdamsResolution X) (r : ℕ+) (s t : ℤ) (hs : s < 0) :
    Subsingleton (A.page r s t) := by
  have hK : IsZero ((A.K s)⟦s - t⟧) := (shiftFunctor C (s - t)).map_isZero
    (Triangle.isZero₃_of_isIso₁ _ (A.distinguished s (s + 1) rfl) (A.isIso_of_neg s (s + 1) rfl hs))
  refine ⟨fun x y => ?_⟩
  obtain ⟨⟨x, hx⟩, rfl⟩ := QuotientAddGroup.mk_surjective x
  obtain ⟨⟨y, hy⟩, rfl⟩ := QuotientAddGroup.mk_surjective y
  obtain rfl : x = y := hK.eq_of_tgt x y
  rfl

/-- The `E₁`-page of the Baker–Lazarev spectral sequence is `E_1^{s,t} = π_{t-s}(K_s)`
`= [tmf, K_s⟦s - t⟧]`: at `r = 1` there are no cycle or boundary conditions. -/
theorem moduleAdamsResolution_page_one {H : EilenbergMacLaneAlgebra p C} {X : C}
    (A : H.ModuleAdamsResolution X) (s t : ℤ) :
    Nonempty (A.page 1 s t ≅ AddCommGrpCat.of ((𝟙_ C) ⟶ (A.K s)⟦s - t⟧)) := by
  let E := A.exactCouple (preadditiveCoyoneda.obj (op (𝟙_ C)))
  let Z := (E.imageIter 0 (s + 1) (s - t + 1)).comap
    (E.k s (s + 1) rfl (s - t) (s - t + 1) rfl).hom
  let B := (E.kernelIter 0 s (s - t)).map (E.j s (s - t)).hom
  have hZ : Z = ⊤ := rfl
  have hB : B = ⊥ := AddSubgroup.map_bot _
  have e : (Z ⧸ B.addSubgroupOf Z) ≃+ E.E s (s - t) :=
    (QuotientAddGroup.quotientAddEquivOfEq (by rw [hB, AddSubgroup.bot_addSubgroupOf])).trans
      (QuotientAddGroup.quotientBot.trans
        ((AddEquiv.addSubgroupCongr hZ).trans AddSubgroup.topEquiv))
  exact ⟨e.toAddCommGrpIso⟩

/-- In a tmf-module Adams resolution, each `K_s` (`s ≥ 0`) is a retract of `H ∧_tmf K_s` along the
unit `η ∧ 1` of `H`. -/
theorem moduleAdamsResolution_retract {H : EilenbergMacLaneAlgebra p C} {X : C}
    (A : H.ModuleAdamsResolution X) (s : ℤ) (hs : 0 ≤ s) :
    ∃ q : H.obj ⊗ A.K s ⟶ A.K s, (λ_ (A.K s)).inv ≫ η[H.obj] ▷ A.K s ≫ q = 𝟙 _ := by
  rw [← A.unitH_eq]
  exact A.injective s hs

end TMFModule

section VOne

variable {C : Type u} [Category.{v} C] [HasZeroObject C] [HasShift C ℤ] [Preadditive C]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C] [MonoidalCategory C]

/-- `Q₁ = P¹β - βP¹` has degree `5`. -/
theorem milnorPrimitive_one_mem : milnorPrimitive 3 1 ∈ homogeneous 3 5 := by
  have h1 : power 3 1 * bockstein 3 ∈ homogeneous 3 5 :=
    Submodule.subset_span ⟨[.power 1, .bockstein], by decide, by simp [power, bockstein]⟩
  have h2 : bockstein 3 * power 3 1 ∈ homogeneous 3 5 :=
    Submodule.subset_span ⟨[.bockstein, .power 1], by decide, by simp [power, bockstein]⟩
  show power 3 1 * bockstein 3 - bockstein 3 * power 3 1 ∈ homogeneous 3 5
  exact Submodule.sub_mem _ h1 h2

/-- `H^*(V(1)) = E(1)`: there is a nonzero class `x ∈ H⁰(V(1); 𝔽₃)`, the bottom cell, and the class
`Q₁x ∈ H⁵(V(1); 𝔽₃)` corresponds to the element `Q₁ = [P¹, β]` of `E(1)`. -/
theorem smithTodaVOne_exists_milnorPrimitive (S : SpectrumCohomology 3 C) (V : S.SmithTodaVOne) :
    ∃ x : S.cohomology V.obj 0, x ≠ 0 ∧
      ((V.iso 5 (SpectrumCohomology.act ⟨_, milnorPrimitive_one_mem⟩ (add_zero 5) x) :
        exteriorSubalgebra 3 1) : SteenrodAlgebra 3) = milnorPrimitive 3 1 := by
  have h₀ : (1 : exteriorSubalgebra 3 1) ∈ exteriorOneGrading 0 := by
    unfold exteriorOneGrading cohomologicalGrading
    rw [if_pos le_rfl]
    show (1 : SteenrodAlgebra 3) ∈ homogeneous 3 (0 : ℤ).toNat
    exact Submodule.subset_span ⟨[], by decide, by simp⟩
  refine ⟨(V.iso 0).symm ⟨1, h₀⟩, fun h => ?_, ?_⟩
  · have h₁ := congrArg Subtype.val ((AddEquiv.symm_apply_eq _).1 h)
    have h₂ := congrArg
      (fun x : exteriorSubalgebra 3 1 => augmentation 3 (x : SteenrodAlgebra 3)) h₁
    simp at h₂
  · let Q : exteriorSubalgebra 3 1 :=
      ⟨milnorPrimitive 3 1, by unfold exteriorSubalgebra; exact Algebra.subset_adjoin ⟨1, rfl⟩⟩
    have h := V.iso_act Q milnorPrimitive_one_mem (add_zero 5) ((V.iso 0).symm ⟨1, h₀⟩)
    rw [AddEquiv.apply_symm_apply, smul_eq_mul, mul_one] at h
    exact congrArg Subtype.val h

/-- `V(1)` is the cofibre of `v₁`: the composite `Σ⁴ S/3 --v₁--> S/3 → V(1)` is zero. -/
theorem smithTodaVOne_v₁_comp_incl (S : SpectrumCohomology 3 C) (V : S.SmithTodaVOne) :
    V.v₁ ≫ V.incl = 0 :=
  comp_distTriang_mor_zero₁₂ _ V.distinguished

end VOne

end SteenrodAlgebra.ModuleAdamsSanity

end
