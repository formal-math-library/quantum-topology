import Canon.AlgebraicGeometry.Adic.BdRCrystalline
import Mathlib.Algebra.MvPolynomial.Derivation
import Mathlib.Algebra.Polynomial.Derivation
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.ExteriorPower.Basic
import Mathlib.RingTheory.Derivation.Lie
import Mathlib.RingTheory.Unramified.Basic

noncomputable section

open CategoryTheory Limits TensorProduct Algebra.TensorProduct Polynomial

universe u

namespace BdRCrystallineSanity

/-- Completion along the unit ideal is zero. -/
theorem subsingleton_adicCompletion_of_eq_top {R M : Type*} [CommRing R] [AddCommGroup M]
    [Module R M] (I : Ideal R) (hI : I = ⊤) : Subsingleton (AdicCompletion I M) := by
  subst hI
  refine ⟨fun x y => AdicCompletion.ext fun n => ?_⟩
  obtain ⟨a, ha⟩ := Submodule.Quotient.mk_surjective (p := _) (x.val n)
  obtain ⟨b, hb⟩ := Submodule.Quotient.mk_surjective (p := _) (y.val n)
  rw [← ha, ← hb, Submodule.Quotient.eq, Ideal.top_pow, Submodule.top_smul]
  exact Submodule.mem_top

/-- `∂/∂log X = X d/dX` on `ℤ[X]`. -/
abbrev logDerivation : Derivation ℤ ℤ[X] ℤ[X] := Polynomial.mkDerivation ℤ X

/-- `X_i ∂/∂X_i` on `ℤ[X₀, X₁]`. -/
abbrev planeDerivation (i : Fin 2) :
    Derivation ℤ (MvPolynomial (Fin 2) ℤ) (MvPolynomial (Fin 2) ℤ) :=
  MvPolynomial.mkDerivation ℤ (Pi.single i (MvPolynomial.X i))

/-- `ℤ[X] → ℤ[X₀, X₁]`, `X ↦ X₀`. -/
abbrev lineToPlane : ℤ[X] →ₐ[ℤ] MvPolynomial (Fin 2) ℤ := Polynomial.aeval (MvPolynomial.X
    0)

/-- `X₀ ∂/∂X₀` and `X₁ ∂/∂X₁` commute. -/
theorem planeDerivation_commute (a b : Fin 2) :
    Commute (planeDerivation a).toLinearMap (planeDerivation b).toLinearMap := by
  have h : ⁅planeDerivation a, planeDerivation b⁆ = 0 := MvPolynomial.derivation_ext fun i => by
    rw [Derivation.commutator_apply, MvPolynomial.mkDerivation_X, MvPolynomial.mkDerivation_X]
    fin_cases a <;> fin_cases b <;> fin_cases i <;>
      simp [MvPolynomial.mkDerivation_X]
  refine LinearMap.ext fun x => ?_
  have hx := congrArg (fun D : Derivation ℤ _ _ => D x) h
  simp only [Derivation.commutator_apply, Derivation.zero_apply] at hx
  exact sub_eq_zero.1 hx

/-- `X₀ ∂/∂X₀` restricts to `X ∂/∂X` along `X ↦ X₀`. -/
theorem planeDerivation_zero_lineToPlane (x : ℤ[X]) :
    planeDerivation 0 (lineToPlane x) = lineToPlane (logDerivation x) := by
  induction x using Polynomial.induction_on' with
  | add p q hp hq => simp only [map_add, hp, hq]
  | monomial n a =>
    simp [← Polynomial.smul_X_eq_monomial, Derivation.leibniz_pow, MvPolynomial.mkDerivation_X,
      Polynomial.mkDerivation_X]

/-- `X₁ ∂/∂X₁` kills the image of `ℤ[X]`. -/
theorem planeDerivation_one_lineToPlane (x : ℤ[X]) : planeDerivation 1 (lineToPlane x) = 0 := by
  induction x using Polynomial.induction_on' with
  | add p q hp hq => simp only [map_add, hp, hq, add_zero]
  | monomial n a =>
    simp [← Polynomial.smul_X_eq_monomial, Derivation.leibniz_pow, MvPolynomial.mkDerivation_X]

/-- The sum law for `X ↦ X₀` and `{X} ⊆ {X, Y}`: `X_v ∂/∂X_v` on the image of `ℤ[X]` is
`X ∂/∂X` for `v = 0` and zero for `v = 1`. -/
theorem planeDerivation_lineToPlane_sum (v : Fin 2) (x : ℤ[X]) :
    planeDerivation v (lineToPlane x) = lineToPlane (∑ _u ∈ Finset.univ.filter
      (fun u : Fin 1 => Fin.castSucc u = v), logDerivation x) := by
  revert v
  refine Fin.forall_fin_two.2 ⟨?_, ?_⟩
  · rw [show Finset.univ.filter (fun u : Fin 1 => Fin.castSucc u = 0) = Finset.univ by decide,
      Fin.sum_univ_one]
    exact planeDerivation_zero_lineToPlane x
  · rw [show Finset.univ.filter (fun u : Fin 1 => Fin.castSucc u = 1) = ∅ by decide,
      Finset.sum_empty, map_zero]
    exact planeDerivation_one_lineToPlane x

/-- `ℤ[X₀, X₁] → ℤ[X₀, X₁]`, `X₀, X₁ ↦ X₀`: two units with the same image. -/
abbrev diagonal : MvPolynomial (Fin 2) ℤ →ₐ[ℤ] MvPolynomial (Fin 2) ℤ :=
  MvPolynomial.aeval fun _ => MvPolynomial.X 0

/-- `X₀ ∂/∂X₀ ∘ diagonal = diagonal ∘ (X₀ ∂/∂X₀ + X₁ ∂/∂X₁)`. -/
theorem planeDerivation_zero_diagonal (x : MvPolynomial (Fin 2) ℤ) :
    planeDerivation 0 (diagonal x) = diagonal (planeDerivation 0 x + planeDerivation 1 x) := by
  induction x using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp only [map_add, hp, hq]; ring
  | mul_X p n hp =>
    rw [map_mul, MvPolynomial.aeval_X, Derivation.leibniz, hp, Derivation.leibniz,
      Derivation.leibniz]
    fin_cases n <;> simp [MvPolynomial.mkDerivation_X] <;> ring

/-- `X₁ ∂/∂X₁` kills the image of `diagonal`. -/
theorem planeDerivation_one_diagonal (x : MvPolynomial (Fin 2) ℤ) :
    planeDerivation 1 (diagonal x) = 0 := by
  induction x using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp only [map_add, hp, hq, add_zero]
  | mul_X p n hp =>
    rw [map_mul, MvPolynomial.aeval_X, Derivation.leibniz, hp]
    simp [MvPolynomial.mkDerivation_X]

/-- The sum law for `diagonal` and the non-injective `{X₀, X₁} → {X₀, X₁}`, `u ↦ X₀`. -/
theorem diagonal_derivation_sum (v : Fin 2) (x : MvPolynomial (Fin 2) ℤ) :
    planeDerivation v (diagonal x) = diagonal (∑ u ∈ Finset.univ.filter
      (fun u : Fin 2 => (fun _ : Fin 2 => (0 : Fin 2)) u = v), planeDerivation u x) := by
  revert v
  refine Fin.forall_fin_two.2 ⟨?_, ?_⟩
  · rw [show Finset.univ.filter (fun u : Fin 2 => (fun _ : Fin 2 => (0 : Fin 2)) u = 0) =
      Finset.univ by decide, Fin.sum_univ_two]
    exact planeDerivation_zero_diagonal x
  · rw [show Finset.univ.filter (fun u : Fin 2 => (fun _ : Fin 2 => (0 : Fin 2)) u = 1) = ∅ by
      decide, Finset.sum_empty, map_zero]
    exact planeDerivation_one_diagonal x

/-- A `B`-module tensored with a zero module is zero. -/
theorem subsingleton_tensorProduct_left {B M N : Type u} [CommRing B] [AddCommGroup M]
    [Module B M] [AddCommGroup N] [Module B N] [Subsingleton M] :
    Subsingleton (M ⊗[B] N) := by
  refine ⟨fun x y => ?_⟩
  have h0 : ∀ z : M ⊗[B] N, z = 0 := fun z => by
    induction z using TensorProduct.induction_on with
    | zero => rfl
    | tmul m n => rw [Subsingleton.elim m 0, TensorProduct.zero_tmul]
    | add a b ha hb => rw [ha, hb, add_zero]
  rw [h0 x, h0 y]

/-- In an `I`-adic completion, `1 + x` is a unit for `x ∈ I`: the geometric series
`∑ (-x)ⁱ` converges (no finite generation of `I` needed). -/
theorem isUnit_one_add_of_mem {A : Type u} [CommRing A] (I : Ideal A) {x : A} (hx : x ∈ I) :
    IsUnit (1 + AdicCompletion.of I A x) := by
  have hx' : -x ∈ I := I.neg_mem_iff.2 hx
  let c : AdicCompletion.AdicCauchySequence I A :=
    ⟨fun n => ∑ i ∈ Finset.range n, (-x) ^ i, fun {m n} hmn => by
      simp only [smul_eq_mul, Ideal.mul_top, SModEq.sub_mem]
      rw [← add_tsub_cancel_of_le hmn, Finset.sum_range_add, sub_add_cancel_left, neg_mem_iff]
      exact Submodule.sum_mem _ fun i _ => by
        rw [pow_add]; exact Ideal.mul_mem_right _ _ (Ideal.pow_mem_pow hx' m)⟩
  refine isUnit_iff_exists_inv.2 ⟨AdicCompletion.mkₐ I c, AdicCompletion.ext_evalₐ fun n => ?_⟩
  rw [map_mul, map_add, map_one, AdicCompletion.evalₐ_of, AdicCompletion.evalₐ_mkₐ,
    ← map_one (Ideal.Quotient.mk (I ^ n)), ← map_add, ← map_mul, Ideal.Quotient.eq]
  change (1 + x) * ∑ i ∈ Finset.range n, (-x) ^ i - 1 ∈ I ^ n
  rw [← sub_neg_eq_add, mul_neg_geom_sum, sub_sub_cancel_left, neg_mem_iff]
  exact Ideal.pow_mem_pow hx' n

/-- `⋀^(n+1) B⁰ = 0`. -/
theorem subsingleton_exteriorPower_fin_zero (B : Type u) [CommRing B] (n : ℕ) :
    Subsingleton (⋀[B]^(n + 1) (Fin 0 → B)) := by
  refine ⟨fun x y => ?_⟩
  have h0 : ∀ z : ⋀[B]^(n + 1) (Fin 0 → B), z = 0 := fun z => by
    have hz : z ∈ Submodule.span B (Set.range (exteriorPower.ιMulti B (n + 1))) := by
      rw [exteriorPower.ιMulti_span]; trivial
    induction hz using Submodule.span_induction with
    | mem _ hm =>
      obtain ⟨m, rfl⟩ := hm
      exact (exteriorPower.ιMulti B (n + 1)).map_coord_zero 0 (Subsingleton.elim _ _)
    | zero => rfl
    | add _ _ _ _ ha hb => rw [ha, hb, add_zero]
    | smul _ _ _ ha => rw [ha, smul_zero]
  rw [h0 x, h0 y]

/-- Extension by zero commutes with a functor preserving zero morphisms:
`F(K.extend e) ≅ (F K).extend e`. -/
theorem nonempty_mapHomologicalComplex_extend_iso {ι ι' : Type*} {c : ComplexShape ι}
    {c' : ComplexShape ι'} {C D : Type*} [Category* C] [Category* D] [HasZeroMorphisms C]
    [HasZeroMorphisms D] [HasZeroObject C] [HasZeroObject D] (F : C ⥤ D)
    [F.PreservesZeroMorphisms] (K : HomologicalComplex C c) (e : c.Embedding c') :
    Nonempty ((F.mapHomologicalComplex c').obj (K.extend e) ≅
      ((F.mapHomologicalComplex c).obj K).extend e) := by
  let φ : ∀ a : Option ι, F.obj (HomologicalComplex.extend.X K a) ≅
      HomologicalComplex.extend.X ((F.mapHomologicalComplex c).obj K) a := fun a =>
    match a with
    | some _ => Iso.refl _
    | none => IsZero.iso (F.map_isZero (HomologicalComplex.extend.isZero_X K rfl))
        (HomologicalComplex.extend.isZero_X _ rfl)
  refine ⟨HomologicalComplex.Hom.isoOfComponents (fun i' => φ (e.r i')) fun i' j' _ => ?_⟩
  change (φ (e.r i')).hom ≫ HomologicalComplex.extend.d _ (e.r i') (e.r j') =
    F.map (HomologicalComplex.extend.d K (e.r i') (e.r j')) ≫ (φ (e.r j')).hom
  generalize e.r i' = a
  generalize e.r j' = b
  cases a with
  | none => exact (F.map_isZero (HomologicalComplex.extend.isZero_X K
      (rfl : (none : Option ι) = none))).eq_of_src _ _
  | some a =>
    cases b with
    | none => exact (HomologicalComplex.extend.isZero_X ((F.mapHomologicalComplex c).obj K)
        rfl).eq_of_tgt _ _
    | some b =>
      change 𝟙 _ ≫ F.map (K.d a b) = F.map (K.d a b) ≫ 𝟙 _
      rw [Category.comp_id, Category.id_comp]

variable (S₁ : Type u) {S₂ S₃ : Type u} [CommRing S₁] [CommRing S₂] [CommRing S₃]
  [Algebra S₁ S₂] [Algebra S₁ S₃]

/-- The image of `ℤ ⊗ ℤ` in `ℚ ⊗_ℚ ℚ` is the prime subring (not all of
`ℚ ⊗_ℚ ℚ`). -/
theorem ringOfDefinitionImage_bot :
    ringOfDefinitionImage ℚ (⊥ : Subring ℚ) (⊥ : Subring ℚ) = Subring.closure ∅ := by
  rw [Subring.closure_empty]
  refine le_antisymm (Subring.closure_le.2 ?_) bot_le
  rintro _ ⟨a, ha, b, hb, rfl⟩
  obtain ⟨m, rfl⟩ := Subring.mem_bot.1 ha
  obtain ⟨n, rfl⟩ := Subring.mem_bot.1 hb
  refine Subring.mem_bot.2 ⟨m * n, ?_⟩
  rw [Int.cast_mul, Algebra.TensorProduct.intCast_def, Algebra.TensorProduct.intCast_def',
    Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]

/-- If `p` is a unit on the image of the rings of definition (they are unbounded), the
completed tensor product is zero: the `p`-adic completion kills it. -/
theorem completed_subsingleton_of_isUnit (p : ℕ) (S₂₀ : Subring S₂) (S₃₀ : Subring S₃)
    (h : IsUnit (p : ringOfDefinitionImage S₁ S₂₀ S₃₀)) :
    Subsingleton (Completed S₁ p S₂₀ S₃₀) := by
  have := subsingleton_adicCompletion_of_eq_top (M := ringOfDefinitionImage S₁ S₂₀ S₃₀) _
    (Ideal.span_singleton_eq_top.2 h)
  have h01 : (0 : AdicCompletion (Ideal.span {(p : ringOfDefinitionImage S₁ S₂₀ S₃₀)})
      (ringOfDefinitionImage S₁ S₂₀ S₃₀)) = 1 := Subsingleton.elim _ _
  exact subsingleton_of_zero_eq_one
    (by simpa only [map_zero, map_one] using congrArg (algebraMap _ (Completed S₁ p S₂₀
        S₃₀)) h01)

/-- `p` is invertible in `S₂ ⊗̂_{S₁} S₃`. -/
theorem isUnit_natCast_completed (p : ℕ) (S₂₀ : Subring S₂) (S₃₀ : Subring S₃) :
    IsUnit (p : Completed S₁ p S₂₀ S₃₀) := by
  simpa only [map_natCast] using IsLocalization.Away.algebraMap_isUnit (S := Completed S₁ p
      S₂₀ S₃₀)
    (p : AdicCompletion (Ideal.span {(p : ringOfDefinitionImage S₁ S₂₀ S₃₀)})
      (ringOfDefinitionImage S₁ S₂₀ S₃₀))

/-- `ℚ ⊗̂_ℚ ℚ` formed with the unbounded ⸢rings of definition⸣ `ℚ ⊆ ℚ` is the zero
ring. -/
theorem completed_rat_top_subsingleton :
    Subsingleton (Completed ℚ 2 (⊤ : Subring ℚ) (⊤ : Subring ℚ)) := by
  refine completed_subsingleton_of_isUnit ℚ 2 ⊤ ⊤ (isUnit_iff_exists_inv.2
    ⟨⟨(1 / 2 : ℚ) ⊗ₜ[ℚ] (1 : ℚ), Subring.subset_closure ⟨1 / 2, trivial, 1, trivial,
        rfl⟩⟩, ?_⟩)
  apply Subtype.ext
  change ((2 : ℕ) : ℚ ⊗[ℚ] ℚ) * ((1 / 2 : ℚ) ⊗ₜ[ℚ] (1 : ℚ)) = 1
  rw [Algebra.TensorProduct.natCast_def, Algebra.TensorProduct.tmul_mul_tmul,
    Algebra.TensorProduct.one_def]
  norm_num

/-- `ℤ ⊗̂_ℤ ℤ` with the rings of definition `ℤ`, at `p = 2`, is `ℚ₂`, not the zero
ring: `2ᵏ` is
nonzero in `ℤ/2ᵏ⁺¹`, so `2` is not nilpotent in the `2`-adic completion. -/
theorem completed_int_two_nontrivial :
    Nontrivial (Completed ℤ 2 (⊤ : Subring ℤ) (⊤ : Subring ℤ)) := by
  set R := ringOfDefinitionImage ℤ (⊤ : Subring ℤ) (⊤ : Subring ℤ)
  let ψ : R →+* ℤ := (Algebra.TensorProduct.lid ℤ ℤ).toRingHom.comp R.subtype
  have h2 : ∀ k : ℕ, (2 : AdicCompletion (Ideal.span {((2 : ℕ) : R)}) R) ^ k ≠ 0 := by
    intro k hk
    have h := congrArg (AdicCompletion.evalₐ (Ideal.span {((2 : ℕ) : R)}) (k + 1)) hk
    rw [map_pow, map_zero, map_ofNat, ← map_ofNat (Ideal.Quotient.mk _), ← map_pow,
      Ideal.Quotient.eq_zero_iff_mem, Ideal.span_singleton_pow, Ideal.mem_span_singleton'] at h
    obtain ⟨b, hb⟩ := h
    have hψ := congrArg ψ hb
    rw [map_mul, map_pow, map_pow, map_natCast, map_ofNat] at hψ
    have : ψ b * 2 = 1 :=
      mul_left_cancel₀ (pow_ne_zero k (two_ne_zero : (2 : ℤ) ≠ 0)) (by linear_combination hψ)
    omega
  refine nontrivial_of_ne 1 0 fun h => ?_
  rw [← map_one (algebraMap (AdicCompletion (Ideal.span {((2 : ℕ) : R)}) R) _)] at h
  obtain ⟨⟨m, ⟨k, rfl⟩⟩, hm⟩ := (IsLocalization.map_eq_zero_iff (Submonoid.powers
    ((2 : ℕ) : AdicCompletion (Ideal.span {((2 : ℕ) : R)}) R)) _ _).1 h
  rw [mul_one] at hm
  exact h2 k (by simpa only [Nat.cast_ofNat] using hm)

/-- The intermediate thickening along an injective `μ` is `S₂ ⊗̂_{S₁} S₃` itself. -/
theorem kernelCompletion_algebraMap_bijective {p : ℕ} {S₂₀ : Subring S₂} {S₃₀ : Subring
    S₃}
    {R : Type u} [CommRing R] [Algebra S₁ R] (f : S₂ →ₐ[S₁] R) (g : S₃ →ₐ[S₁] R)
    (μ : Completed S₁ p S₂₀ S₃₀ →+* R)
    (hμ : ∀ a ∈ S₂₀, ∀ b ∈ S₃₀, ∀ hab : a ⊗ₜ[S₁] b ∈
        ringOfDefinitionImage S₁ S₂₀ S₃₀,
      μ (algebraMap (ringOfDefinitionImage S₁ S₂₀ S₃₀) _ ⟨a ⊗ₜ b, hab⟩) = f a * g
          b)
    (hinj : Function.Injective μ) :
    Function.Bijective
      (algebraMap (Completed S₁ p S₂₀ S₃₀) (Completed.KernelCompletion S₁ f g μ hμ))
          := by
  have hk : RingHom.ker μ = ⊥ := (RingHom.injective_iff_ker_eq_bot μ).1 hinj
  unfold Algebra.TensorProduct.Completed.KernelCompletion
  rw [hk]
  have e : ⇑(algebraMap (Completed S₁ p S₂₀ S₃₀)
      (AdicCompletion (⊥ : Ideal (Completed S₁ p S₂₀ S₃₀)) (Completed S₁ p S₂₀
          S₃₀))) =
      AdicCompletion.of (⊥ : Ideal (Completed S₁ p S₂₀ S₃₀)) (Completed S₁ p S₂₀
          S₃₀) := by
    funext x
    simp only [AdicCompletion.algebraMap_apply, Algebra.algebraMap_self, RingHom.id_apply]
  rw [e]
  exact AdicCompletion.of_bijective (⊥ : Ideal (Completed S₁ p S₂₀ S₃₀)) _

/-- The intermediate thickening maps to `R`, extending the multiplication map `μ`. -/
theorem kernelCompletion_exists_toRing {p : ℕ} {S₂₀ : Subring S₂} {S₃₀ : Subring S₃}
    {R : Type u} [CommRing R] [Algebra S₁ R] (f : S₂ →ₐ[S₁] R) (g : S₃ →ₐ[S₁] R)
    (μ : Completed S₁ p S₂₀ S₃₀ →+* R)
    (hμ : ∀ a ∈ S₂₀, ∀ b ∈ S₃₀, ∀ hab : a ⊗ₜ[S₁] b ∈
        ringOfDefinitionImage S₁ S₂₀ S₃₀,
      μ (algebraMap (ringOfDefinitionImage S₁ S₂₀ S₃₀) _ ⟨a ⊗ₜ b, hab⟩) = f a * g
          b) :
    ∃ ψ : Completed.KernelCompletion S₁ f g μ hμ →+* R, ∀ x, ψ (algebraMap _ _ x) = μ x
        :=
  ⟨(RingHom.kerLift μ).comp (AdicCompletion.evalOneₐ (RingHom.ker μ)).toRingHom, fun x => by
    simp only [AlgHom.toRingHom_eq_coe, AdicCompletion.algebraMap_apply, Algebra.algebraMap_self,
      RingHom.id_apply, RingHom.coe_comp, RingHom.coe_coe, Function.comp_apply,
      AdicCompletion.evalOneₐ_of, RingHom.kerLift_mk]⟩

/-- The intermediate thickening is complete along `ker μ`: `1 + x` is a unit for `x ∈ ker μ`
(false for `S₂ ⊗̂_{S₁} S₃` itself: there `1 + x` may be a non-unit). -/
theorem isUnit_one_add_kernelCompletion {p : ℕ} {S₂₀ : Subring S₂} {S₃₀ : Subring S₃}
    {R : Type u} [CommRing R] [Algebra S₁ R] (f : S₂ →ₐ[S₁] R) (g : S₃ →ₐ[S₁] R)
    (μ : Completed S₁ p S₂₀ S₃₀ →+* R)
    (hμ : ∀ a ∈ S₂₀, ∀ b ∈ S₃₀, ∀ hab : a ⊗ₜ[S₁] b ∈ ringOfDefinitionImage S₁ S₂₀ S₃₀,
      μ (algebraMap (ringOfDefinitionImage S₁ S₂₀ S₃₀) _ ⟨a ⊗ₜ b, hab⟩) = f a * g b)
    (x : Completed S₁ p S₂₀ S₃₀) (hx : x ∈ RingHom.ker μ) :
    IsUnit (1 + algebraMap _ (Completed.KernelCompletion S₁ f g μ hμ) x) := by
  rw [AdicCompletion.algebraMap_apply, Algebra.algebraMap_self, RingHom.id_apply]
  exact isUnit_one_add_of_mem _ hx

/-- Over a ring of definition on which `ϖ` is a unit, `A₀⟨X⟩ = 0`. -/
theorem restricted_subsingleton_of_isUnit {A₀ : Type u} [CommRing A₀] {ϖ : A₀} (h : IsUnit
    ϖ)
    (σ : Type) : Subsingleton (MvPolynomial.Restricted A₀ ϖ σ) :=
  subsingleton_adicCompletion_of_eq_top _ (Ideal.span_singleton_eq_top.2 (h.map MvPolynomial.C))

/-- For the discrete topology (`ϖ = 0`), restricted power series are polynomials. -/
theorem restricted_zero_ringEquiv (A₀ : Type u) [CommRing A₀] (σ : Type) :
    Nonempty (MvPolynomial.Restricted A₀ 0 σ ≃+* MvPolynomial σ A₀) := by
  have h : Ideal.span {(MvPolynomial.C (0 : A₀) : MvPolynomial σ A₀)} = ⊥ := by simp
  unfold MvPolynomial.Restricted
  rw [h]
  exact ⟨(AdicCompletion.ofAlgEquiv (⊥ : Ideal (MvPolynomial σ A₀))).symm.toRingEquiv⟩

/-- `ℤ⟨X⟩` for the discrete topology on `ℤ` is `ℤ[X]`. -/
theorem restricted_int_zero :
    Nonempty (MvPolynomial.Restricted ℤ 0 (Fin 1) ≃+* MvPolynomial (Fin 1) ℤ) :=
  restricted_zero_ringEquiv ℤ (Fin 1)

/-- `A₀⟨X₁, …, X_m⟩` is topologically of finite type over `A₀`. -/
theorem isTopologicallyOfFiniteType_restricted (A₀ : Type u) [CommRing A₀] (ϖ : A₀) (m : ℕ)
    :
    Algebra.IsTopologicallyOfFiniteType A₀ ϖ (MvPolynomial.Restricted A₀ ϖ (Fin m)) :=
  ⟨m, AlgHom.id A₀ _, fun x => ⟨x, rfl⟩⟩

/-- `ℤ⟨X⟩` (`2`-adic) is topologically of finite type over `(ℤ, 2)`. -/
theorem isTopologicallyOfFiniteType_int :
    Algebra.IsTopologicallyOfFiniteType ℤ 2 (MvPolynomial.Restricted ℤ 2 (Fin 1)) :=
  isTopologicallyOfFiniteType_restricted ℤ 2 1

/-- Quotients of topologically finite type algebras are topologically of finite type. -/
theorem IsTopologicallyOfFiniteType.of_surjective {A₀ : Type u} [CommRing A₀] {ϖ : A₀}
    {R₀ R₁ : Type u} [CommRing R₀] [CommRing R₁] [Algebra A₀ R₀] [Algebra A₀ R₁]
    (h : Algebra.IsTopologicallyOfFiniteType A₀ ϖ R₀) (ψ : R₀ →ₐ[A₀] R₁)
    (hψ : Function.Surjective ψ) : Algebra.IsTopologicallyOfFiniteType A₀ ϖ R₁ := by
  obtain ⟨m, φ, hφ⟩ := h
  exact ⟨m, ψ.comp φ, hψ.comp hφ⟩

/-- Exclusion: if `ϖ` is a unit (indiscrete topology), only the zero ring is topologically of
finite type, since `A₀⟨X⟩ = 0` surjects onto nothing else. -/
theorem IsTopologicallyOfFiniteType.subsingleton_of_isUnit {A₀ : Type u} [CommRing A₀] {ϖ : A₀}
    (hϖ : IsUnit ϖ) {R₀ : Type u} [CommRing R₀] [Algebra A₀ R₀]
    (h : Algebra.IsTopologicallyOfFiniteType A₀ ϖ R₀) : Subsingleton R₀ := by
  obtain ⟨m, φ, hφ⟩ := h
  have := restricted_subsingleton_of_isUnit hϖ (Fin m)
  exact hφ.subsingleton

/-- `ℤ` is not topologically of finite type over `(ℤ, 1)`: the predicate holds at
`(ℤ⟨X⟩, 2)` and fails here. -/
theorem int_not_isTopologicallyOfFiniteType_one :
    ¬ Algebra.IsTopologicallyOfFiniteType ℤ (1 : ℤ) ℤ := fun h =>
  not_subsingleton ℤ (IsTopologicallyOfFiniteType.subsingleton_of_isUnit isUnit_one h)

/-- `A₀⟨X₁, …, X_m⟩[1/ϖ]`, with ring of definition `A₀⟨X⟩`, is topologically of
finite type. -/
theorem isTopologicallyOfFiniteTypeTate_localization (A₀ : Type u) [CommRing A₀] (ϖ : A₀)
    (m : ℕ) : Algebra.IsTopologicallyOfFiniteTypeTate A₀ ϖ
      (algebraMap (MvPolynomial.Restricted A₀ ϖ (Fin m))
        (Localization.Away (algebraMap A₀ (MvPolynomial.Restricted A₀ ϖ (Fin m)) ϖ))).range :=
  ⟨m, AlgHom.id A₀ _, fun x => ⟨x, rfl⟩, 0, fun _ => ⟨_, rfl⟩⟩

/-- `ℤ⟨X⟩[1/2]` is topologically of finite type over `ℤ[1/2]`. -/
theorem isTopologicallyOfFiniteTypeTate_int : Algebra.IsTopologicallyOfFiniteTypeTate ℤ 2
    (algebraMap (MvPolynomial.Restricted ℤ 2 (Fin 1))
      (Localization.Away (algebraMap ℤ (MvPolynomial.Restricted ℤ 2 (Fin 1)) 2))).range :=
  isTopologicallyOfFiniteTypeTate_localization ℤ 2 1

/-- A topologically finite type Tate algebra is `R₀[1/ϖ]`: the map is continuous. -/
theorem IsTopologicallyOfFiniteTypeTate.exists_pow_smul_mem {A₀ : Type u} [CommRing A₀]
    {ϖ : A₀} {R : Type u} [CommRing R] [Algebra A₀ R] {R₀ : Subring R}
    (h : Algebra.IsTopologicallyOfFiniteTypeTate A₀ ϖ R₀) (r : R) : ∃ k : ℕ, ϖ ^ k • r
        ∈ R₀ := by
  obtain ⟨m, φ, hφ, N, hN⟩ := h
  obtain ⟨y, rfl⟩ := hφ r
  obtain ⟨⟨x, s⟩, rfl⟩ := IsLocalization.mk'_surjective (M := Submonoid.powers
    (algebraMap A₀ (MvPolynomial.Restricted A₀ ϖ (Fin m)) ϖ)) (S := Localization.Away _) y
  dsimp only
  obtain ⟨k, hk⟩ := s.2
  have hk' : (s : MvPolynomial.Restricted A₀ ϖ (Fin m)) =
      algebraMap A₀ (MvPolynomial.Restricted A₀ ϖ (Fin m)) ϖ ^ k := hk.symm
  have hs := IsLocalization.mk'_spec' (S := Localization.Away
    (algebraMap A₀ (MvPolynomial.Restricted A₀ ϖ (Fin m)) ϖ)) x s
  rw [hk', map_pow] at hs
  refine ⟨N + k, ?_⟩
  convert hN x using 1
  rw [← map_smul φ]
  congr 1
  rw [Algebra.smul_def, map_pow, IsScalarTower.algebraMap_apply A₀
    (MvPolynomial.Restricted A₀ ϖ (Fin m)) (Localization.Away
      (algebraMap A₀ (MvPolynomial.Restricted A₀ ϖ (Fin m)) ϖ)), map_mul, map_pow]
  rw [← hs, pow_add, mul_assoc]

/-- Over a `ℤ[1/p]`-algebra there are no continuous differentials. -/
theorem continuousForms_subsingleton_of_isUnit (O A : Type u) [CommRing O] [CommRing A]
    [Algebra O A] (p i : ℕ) (h : IsUnit (p : A)) :
    Subsingleton (KaehlerDifferential.ContinuousForms O A p i) :=
  subsingleton_adicCompletion_of_eq_top _ (Ideal.span_singleton_eq_top.2 h)

/-- If `p = 0` in `A`, then `Ω^{0,cont}_{A/O} = A`. -/
theorem continuousForms_zero_linearEquiv (O A : Type u) [CommRing O] [CommRing A] [Algebra O A]
    (p : ℕ) (h : (p : A) = 0) :
    Nonempty (KaehlerDifferential.ContinuousForms O A p 0 ≃ₗ[A] A) := by
  have hb : Ideal.span {(p : A)} = ⊥ := Ideal.span_singleton_eq_bot.2 h
  unfold KaehlerDifferential.ContinuousForms
  rw [hb]
  exact ⟨(AdicCompletion.ofLinearEquiv (⊥ : Ideal A) (⋀[A]^0 Ω[A⁄O])).symm ≪≫ₗ
    exteriorPower.zeroEquiv A Ω[A⁄O]⟩

/-- `Ω^{0,cont}_{𝔽_p/𝔽_p} = 𝔽_p`. -/
theorem continuousForms_zmod (p : ℕ) :
    Nonempty (KaehlerDifferential.ContinuousForms (ZMod p) (ZMod p) p 0 ≃ₗ[ZMod p] ZMod p) :=
  continuousForms_zero_linearEquiv _ _ p (ZMod.natCast_self p)

/-- `Ω^{1,cont}_{O/O} = 0`: degree one sees the Kähler module (`⋀^1 A = A ≠ 0`). -/
theorem continuousForms_self_one_subsingleton (O : Type u) [CommRing O] (p : ℕ) :
    Subsingleton (KaehlerDifferential.ContinuousForms O O p 1) := by
  have : Subsingleton (⋀[O]^1 Ω[O⁄O]) := (exteriorPower.oneEquiv O
      Ω[O⁄O]).toEquiv.subsingleton
  refine ⟨fun x y => AdicCompletion.ext fun n => ?_⟩
  obtain ⟨a, ha⟩ := Submodule.Quotient.mk_surjective (p := _) (x.val n)
  obtain ⟨b, hb⟩ := Submodule.Quotient.mk_surjective (p := _) (y.val n)
  rw [← ha, ← hb, Subsingleton.elim a b]

/-- The differential of `Ω•_{D/B}`: `ω ⊗ f ↦ ∑_i (e_i ∧ ω) ⊗ δ_i f`. -/
theorem deRhamComplex_d {B D : Type u} [CommRing B] [CommRing D] [Algebra B D] {d : ℕ}
    (δ : Fin d → Derivation B D D) (h : ∀ i j, Commute (δ i).toLinearMap (δ j).toLinearMap)
    (p : ℕ) (ω : ⋀[B]^p (Fin d → B)) (f : D) :
    TensorProduct.map (⋀[B]^(p + 1) (Fin d → B)).subtype LinearMap.id
      (((Derivation.deRhamComplex δ h).d p (p + 1)).hom (ω ⊗ₜ f)) =
      ∑ i, (ExteriorAlgebra.ι B (Pi.single i 1 : Fin d → B) * ω) ⊗ₜ δ i f := by
  have hd : ((Derivation.deRhamComplex δ h).d p (p + 1)).hom =
      Module.End.koszulDifferential (fun i => (δ i).toLinearMap) p := by
    simp only [Derivation.deRhamComplex, CochainComplex.of_d,
      ConcreteCategory.hom_ofHom]
    rfl
  rw [hd]
  show TensorProduct.map (⋀[B]^(p + 1) (Fin d → B)).subtype LinearMap.id
    (Module.End.koszulDifferential (fun i => (δ i).toLinearMap) p (ω ⊗ₜ f)) = _
  rw [Module.End.koszulDifferential, LinearMap.sum_apply, map_sum]
  simp only [TensorProduct.map_tmul, Derivation.coeFn_coe, Submodule.subtype_apply,
    LinearMap.coe_restrict_apply, LinearMap.mulLeft_apply, LinearMap.id_coe, id_eq]

/-- On `ℤ[X]` with `∂/∂log X`: `d(1 ⊗ X) = dlog X ⊗ X`. -/
theorem deRhamComplex_logLine_d_zero :
    TensorProduct.map (⋀[ℤ]^(0 + 1) (Fin 1 → ℤ)).subtype LinearMap.id
      (((Derivation.deRhamComplex (fun _ : Fin 1 => logDerivation)
        (fun _ _ => Commute.refl _)).d 0 (0 + 1)).hom
          (exteriorPower.ιMulti ℤ 0 Fin.elim0 ⊗ₜ (X : ℤ[X]))) =
      ExteriorAlgebra.ι ℤ (Pi.single 0 1 : Fin 1 → ℤ) ⊗ₜ (X : ℤ[X]) := by
  rw [deRhamComplex_d, Fin.sum_univ_one, exteriorPower.ιMulti_apply_coe,
    ExteriorAlgebra.ιMulti_zero_apply, mul_one]
  simp only [Fin.isValue, mkDerivation_X]

/-- The decided degenerate case `Σ = ∅` (`d = 0`): `Ω•_{D/B}` is zero in degrees `≥ 1`. -/
theorem deRhamComplex_fin_zero_X_succ {B D : Type u} [CommRing B] [CommRing D] [Algebra B D]
    (δ : Fin 0 → Derivation B D D) (h : ∀ i j, Commute (δ i).toLinearMap (δ j).toLinearMap)
    (n : ℕ) : Subsingleton ((Derivation.deRhamComplex δ h).X (n + 1)) := by
  have := subsingleton_exteriorPower_fin_zero B n
  exact subsingleton_tensorProduct_left (B := B) (M := ⋀[B]^(n + 1) (Fin 0 → B)) (N := D)

/-- The decided degenerate case `Σ = ∅` (`d = 0`): `Ω•_{D/B}` is `D` in degree `0`. -/
theorem deRhamComplex_fin_zero_X_zero {B D : Type u} [CommRing B] [CommRing D] [Algebra B D]
    (δ : Fin 0 → Derivation B D D) (h : ∀ i j, Commute (δ i).toLinearMap (δ j).toLinearMap) :
    Nonempty ((Derivation.deRhamComplex δ h).X 0 ≃ₗ[B] D) :=
  ⟨TensorProduct.congr (exteriorPower.zeroEquiv B (Fin 0 → B)) (LinearEquiv.refl B D) ≪≫ₗ
    TensorProduct.lid B D⟩

/-- With a largest `Σ`, `C•_crys = Ω•_{D_Σ/B}` for that `Σ` (a colimit, not a limit). -/
theorem crystallineComplex_iso_of_orderTop {B : Type u} [CommRing B]
    (S : Derivation.DeRhamSystem B) [OrderTop S.J] :
    Nonempty (S.crystallineComplex ≅ Derivation.deRhamComplex (S.derivation ⊤) (S.commute ⊤))
        :=
  ⟨colimit.isoColimitCocone
      ⟨_, colimitOfDiagramTerminal CategoryTheory.Limits.isTerminalTop S.diagram⟩⟩

/-- `Ω•_{ℤ[X]/ℤ}` for `∂/∂log X`. -/
abbrev logLineComplex : CochainComplex (ModuleCat.{0} ℤ) ℕ :=
  Derivation.deRhamComplex (fun _ : Fin 1 => logDerivation) (fun _ _ => Commute.refl _)

/-- `Ω•_{ℤ[X₀, X₁]/ℤ}` for `X₀ ∂/∂X₀`, `X₁ ∂/∂X₁`. -/
abbrev planeComplex : CochainComplex (ModuleCat.{0} ℤ) ℕ :=
  Derivation.deRhamComplex planeDerivation planeDerivation_commute

/-- The map `Ω•_{ℤ[X]} → Ω•_{ℤ[X₀, X₁]}` induced by `X ↦ X₀` and
`{X} ⊆ {X, Y}`. -/
abbrev lineToPlaneMap : logLineComplex ⟶ planeComplex :=
  Derivation.deRhamMap _ _ lineToPlane (Fin.castSucc (n := 1)) planeDerivation_lineToPlane_sum

/-- The induced map sends `1 ⊗ X` (degree `0`) to `1 ⊗ X₀`: it is `φ` on `D`, not zero. -/
theorem deRhamMap_lineToPlane_zero :
    (lineToPlaneMap.f 0).hom (exteriorPower.ιMulti ℤ 0 Fin.elim0 ⊗ₜ (X : ℤ[X])) =
      exteriorPower.ιMulti ℤ 0 Fin.elim0 ⊗ₜ (MvPolynomial.X 0 : MvPolynomial (Fin 2) ℤ) :=
          by
  change TensorProduct.map _ _ _ = _
  rw [TensorProduct.map_tmul, exteriorPower.map_apply_ιMulti, AlgHom.toLinearMap_apply,
    Polynomial.aeval_X]
  congr 2
  exact funext fun x => x.elim0

/-- `D_Σ = ℤ[X]` for `Σ = {X}` (`false`), `D_Σ' = ℤ[X₀, X₁]` for `Σ' = {X, Y}` (`true`).
-/
def planeRing : Bool → Type
  | false => ℤ[X]
  | true => MvPolynomial (Fin 2) ℤ

instance planeRing.commRing : ∀ b, CommRing (planeRing b)
  | false => inferInstanceAs (CommRing ℤ[X])
  | true => inferInstanceAs (CommRing (MvPolynomial (Fin 2) ℤ))

instance planeRing.algebra : ∀ b, Algebra ℤ (planeRing b)
  | false => inferInstanceAs (Algebra ℤ ℤ[X])
  | true => inferInstanceAs (Algebra ℤ (MvPolynomial (Fin 2) ℤ))

/-- `|Σ|`. -/
def planeRank : Bool → ℕ
  | false => 1
  | true => 2

/-- `X ∂/∂X` on `ℤ[X]`; `X₀ ∂/∂X₀`, `X₁ ∂/∂X₁` on `ℤ[X₀, X₁]`. -/
def planeDer : (b : Bool) → Fin (planeRank b) →
    @Derivation ℤ (planeRing b) (planeRing b) _ _ _ _ _ (planeRing.algebra b).toModule
  | false => fun _ => logDerivation
  | true => planeDerivation

/-- The transitions: `X ↦ X₀` from `Σ` to `Σ'`, identities otherwise. -/
def planeTransition : {j j' : Bool} → j ≤ j' → (planeRing j →ₐ[ℤ] planeRing j')
  | false, false, _ => AlgHom.id ℤ ℤ[X]
  | false, true, _ => lineToPlane
  | true, true, _ => AlgHom.id ℤ (MvPolynomial (Fin 2) ℤ)
  | true, false, h => absurd h (by decide)

/-- The inclusions: `{X} ⊆ {X, Y}` from `Σ` to `Σ'`, identities otherwise. -/
def planeIndex : {j j' : Bool} → j ≤ j' → (Fin (planeRank j) ↪ Fin (planeRank j'))
  | false, false, _ => Function.Embedding.refl _
  | false, true, _ => Fin.castSuccEmb
  | true, true, _ => Function.Embedding.refl _
  | true, false, h => absurd h (by decide)

/-- The system `Σ = {X} ⊆ Σ' = {X, Y}` (index `false ≤ true`): `D_Σ = ℤ[X]` with
`X ∂/∂X`,
`D_Σ' = ℤ[X₀, X₁]` with `X₀ ∂/∂X₀`, `X₁ ∂/∂X₁`, transition `X ↦ X₀`. -/
abbrev planeSystem : Derivation.DeRhamSystem ℤ where
  J := Bool
  ring := planeRing
  rank := planeRank
  derivation := planeDer
  commute b := match b with
    | false => fun _ _ => Commute.refl _
    | true => planeDerivation_commute
  transition := planeTransition
  transition_refl j := by cases j <;> rfl
  transition_trans {j j' j''} h h' := by
    cases j <;> cases j' <;> cases j'' <;>
      first | exact absurd h (by decide) | exact absurd h' (by decide) | rfl
  index := planeIndex
  index_refl j := by cases j <;> rfl
  index_trans {j j' j''} h h' := by
    cases j <;> cases j' <;> cases j'' <;>
      first | exact absurd h (by decide) | exact absurd h' (by decide) | rfl
  derivation_index {j j'} h u x := by
    cases j <;> cases j'
    · rfl
    · change planeDerivation (Fin.castSuccEmb u) (lineToPlane x) = lineToPlane (logDerivation x)
      rw [show (Fin.castSuccEmb u : Fin 2) = 0 from
        Fin.ext (Nat.lt_one_iff.1 (show (u : ℕ) < 1 from u.2))]
      exact planeDerivation_zero_lineToPlane x
    · exact absurd h (by decide)
    · rfl
  derivation_eq_zero {j j'} h v hv x := by
    cases j <;> cases j'
    · exact absurd ⟨v, rfl⟩ hv
    · change planeDerivation v (lineToPlane x) = 0
      match v with
      | ⟨0, h0⟩ => exact absurd ⟨⟨0, Nat.one_pos⟩, rfl⟩ hv
      | ⟨1, _⟩ => exact planeDerivation_one_lineToPlane x
      | ⟨n + 2, hn⟩ => exact absurd hn (by change ¬ n + 2 < 2; omega)
    · exact absurd h (by decide)
    · exact absurd ⟨v, rfl⟩ hv

/-- The transition `Ω•_{ℤ[X]} → Ω•_{ℤ[X₀, X₁]}` of `planeSystem` is the induced map
(not the
identity, not zero): `1 ⊗ X ↦ 1 ⊗ X₀`. -/
theorem planeSystem_diagram_map :
    ((planeSystem.diagram.map (homOfLE (show false ≤ true by decide))).f 0).hom
        (exteriorPower.ιMulti ℤ 0 Fin.elim0 ⊗ₜ (X : ℤ[X])) =
      exteriorPower.ιMulti ℤ 0 Fin.elim0 ⊗ₜ (MvPolynomial.X 0 : MvPolynomial (Fin 2) ℤ) :=
  deRhamMap_lineToPlane_zero

/-- `C•_crys` of `planeSystem` is `Ω•_{ℤ[X₀, X₁]}` (the largest `Σ`), a colimit over a
non-constant diagram. -/
theorem planeSystem_crystallineComplex :
    Nonempty (planeSystem.crystallineComplex ≅ planeComplex) :=
  crystallineComplex_iso_of_orderTop planeSystem

/-- The coinclusion of `Ω•_{D_Σ}` followed by `C•_crys` of a morphism is the induced Koszul
map
followed by the coinclusion of `Ω•_{D_{Σ'}}`. -/
theorem ι_crystallineMap {B : Type u} [CommRing B] {S T : Derivation.DeRhamSystem B}
    (g : S.Hom T) (j : S.J) :
    colimit.ι S.diagram j ≫ g.crystallineMap =
      Derivation.deRhamMap (S.commute j) (T.commute _) (g.ringHom j) (g.index j)
        (g.derivation_sum j) ≫ colimit.ι T.diagram (g.indexMap j) := by
  unfold Derivation.DeRhamSystem.Hom.crystallineMap
  erw [ι_colimMap_assoc, colimit.ι_pre]
  rfl

/-- The one-index system `Σ ↦ (D, δ)` (`J = PUnit`). -/
abbrev singleSystem {B D : Type u} [CommRing B] [CommRing D] [Algebra B D] {d : ℕ}
    (δ : Fin d → Derivation B D D) (h : ∀ i j, Commute (δ i).toLinearMap (δ j).toLinearMap) :
    Derivation.DeRhamSystem B where
  J := PUnit
  ring _ := D
  rank _ := d
  derivation _ := δ
  commute _ := h
  transition _ := AlgHom.id B D
  transition_refl _ := rfl
  transition_trans _ _ := rfl
  index _ := Function.Embedding.refl _
  index_refl _ := rfl
  index_trans _ _ := rfl
  derivation_index _ _ _ := rfl
  derivation_eq_zero _ v hv _ := absurd ⟨v, rfl⟩ hv

/-- The transitions of a de Rham system satisfy the sum law of its morphisms (the injective
case: the sum has at most one term). -/
theorem DeRhamSystem.derivation_sum_index {B : Type u} [CommRing B]
    (S : Derivation.DeRhamSystem B) {j j' : S.J} (h : j ≤ j') (v : Fin (S.rank j'))
    (x : S.ring j) :
    S.derivation j' v (S.transition h x) = S.transition h
      (∑ u ∈ Finset.univ.filter (fun u => S.index h u = v), S.derivation j u x) := by
  by_cases hv : v ∈ Set.range (S.index h)
  · obtain ⟨u, rfl⟩ := hv
    have hu : Finset.univ.filter (fun w => S.index h w = S.index h u) = {u} := by
      ext w
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
        EmbeddingLike.apply_eq_iff_eq]
    rw [hu, Finset.sum_singleton, S.derivation_index]
  · rw [Finset.sum_eq_zero fun w hw => absurd ⟨w, (Finset.mem_filter.1 hw).2⟩ hv, map_zero,
      S.derivation_eq_zero _ v hv]

/-- The identity morphism of a de Rham system. -/
def homId {B : Type u} [CommRing B] (S : Derivation.DeRhamSystem B) : S.Hom S where
  indexMap := OrderHom.id
  ringHom j := S.transition (le_refl j)
  index j := S.index (le_refl j)
  derivation_sum j := DeRhamSystem.derivation_sum_index S (le_refl j)
  ringHom_transition h := (S.transition_trans h le_rfl).symm.trans (S.transition_trans le_rfl h)
  index_transition h := by
    funext u
    exact congrArg (· u) ((S.index_trans h le_rfl).symm.trans (S.index_trans le_rfl h))

/-- The identity morphism induces the identity of `C•_crys`. -/
theorem crystallineMap_homId {B : Type u} [CommRing B] (S : Derivation.DeRhamSystem B) :
    (homId S).crystallineMap = 𝟙 _ := by
  refine colimit.hom_ext fun j => ?_
  rw [ι_crystallineMap]
  exact (congrArg (· ≫ colimit.ι S.diagram j) (S.diagram.map_id j)).trans
    ((Category.id_comp _).trans (Category.comp_id _).symm)

/-- The morphism `(ℤ[X], X ∂/∂X) → (ℤ[X₀, X₁], X₀ ∂/∂X₀, X₁ ∂/∂X₁)` of
one-index systems,
`X ↦ X₀`: the restriction from an affinoid `U` to `V ⊆ U` in the model below. -/
def lineToPlaneHom : (singleSystem (fun _ : Fin 1 => logDerivation) fun _ _ => Commute.refl _).Hom
    (singleSystem planeDerivation planeDerivation_commute) where
  indexMap := ⟨fun _ => PUnit.unit, fun _ _ _ => le_rfl⟩
  ringHom _ := lineToPlane
  index _ := Fin.castSucc
  derivation_sum _ := planeDerivation_lineToPlane_sum
  ringHom_transition _ := rfl
  index_transition _ := rfl

/-- The induced map of crystalline complexes is `Ω•_{ℤ[X]} → Ω•_{ℤ[X₀, X₁]}` on the
coinclusions:
`1 ⊗ X ↦ 1 ⊗ X₀`. -/
theorem lineToPlaneHom_crystallineMap :
    colimit.ι (singleSystem (fun _ : Fin 1 => logDerivation) fun _ _ => Commute.refl _).diagram
        PUnit.unit ≫ lineToPlaneHom.crystallineMap =
      lineToPlaneMap ≫ colimit.ι (singleSystem planeDerivation planeDerivation_commute).diagram
        PUnit.unit :=
  ι_crystallineMap lineToPlaneHom PUnit.unit

/-- The induced map `Ω•_{ℤ[X₀, X₁]} → Ω•_{ℤ[X₀, X₁]}` of `diagonal` and `u ↦ X₀`. -/
abbrev diagMap : planeComplex ⟶ planeComplex :=
  Derivation.deRhamMap _ _ diagonal (fun _ : Fin 2 => (0 : Fin 2)) diagonal_derivation_sum

/-- For the non-injective `u ↦ X₀`, the push-forward sends `dlog X₁ ↦ dlog X₀` in degree `1`
(not `0`, not `dlog X₁`). -/
theorem deRhamMap_diagonal_one :
    (diagMap.f 1).hom (exteriorPower.ιMulti ℤ 1 (fun _ => (Pi.single 1 1 : Fin 2 → ℤ)) ⊗ₜ
        (1 : MvPolynomial (Fin 2) ℤ)) =
      exteriorPower.ιMulti ℤ 1 (fun _ => (Pi.single 0 1 : Fin 2 → ℤ)) ⊗ₜ
        (1 : MvPolynomial (Fin 2) ℤ) := by
  change TensorProduct.map _ _ _ = _
  rw [TensorProduct.map_tmul, exteriorPower.map_apply_ιMulti, AlgHom.toLinearMap_apply, map_one]
  congr 2
  funext i
  simp only [Function.comp_apply, Fintype.linearCombination_apply_single, one_smul]

/-- The ring maps of `diagHom`: the identity on `ℤ[X]`, `diagonal` on `ℤ[X₀, X₁]`. -/
def diagRingHom : (b : Bool) → (planeRing b →ₐ[ℤ] planeRing b)
  | false => AlgHom.id ℤ ℤ[X]
  | true => diagonal

/-- The maps of unit sets of `diagHom`: the identity of `{X}`, `u ↦ X₀` on `{X₀, X₁}`. -/
def diagIndex : (b : Bool) → Fin (planeRank b) → Fin (planeRank b)
  | false => id
  | true => fun _ => (0 : Fin 2)

/-- The endomorphism of `planeSystem` that identifies the two units of `Σ' = {X₀, X₁}`
(`X₀, X₁ ↦ X₀`, index map `u ↦ X₀`, not injective) and is the identity on `Σ = {X}`: a
morphism between systems with two indices and a non-identity transition. -/
def diagHom : planeSystem.Hom planeSystem where
  indexMap := OrderHom.id
  ringHom := diagRingHom
  index := diagIndex
  derivation_sum b := match b with
    | false => by
      change ∀ (v : Fin 1) (x : ℤ[X]), logDerivation x =
        ∑ u ∈ Finset.univ.filter (fun u : Fin 1 => u = v), logDerivation x
      intro v x
      rw [show Finset.univ.filter (fun u : Fin 1 => u = v) = Finset.univ from
        Finset.filter_true_of_mem fun u _ => Subsingleton.elim u v, Fin.sum_univ_one]
    | true => by
      change ∀ (v : Fin 2) (x : MvPolynomial (Fin 2) ℤ), planeDerivation v (diagonal x) =
        diagonal (∑ u ∈ Finset.univ.filter (fun u : Fin 2 => (fun _ : Fin 2 => (0 : Fin 2)) u = v),
          planeDerivation u x)
      exact diagonal_derivation_sum
  ringHom_transition {j j'} h := by
    cases j <;> cases j'
    · exact AlgHom.ext fun _ => rfl
    · change diagonal.comp lineToPlane = lineToPlane.comp (AlgHom.id ℤ ℤ[X])
      refine Polynomial.algHom_ext ?_
      simp only [AlgHom.comp_apply, Polynomial.aeval_X, AlgHom.id_apply, MvPolynomial.aeval_X]
    · exact absurd h (by decide)
    · exact AlgHom.ext fun _ => rfl
  index_transition {j j'} h := by
    cases j <;> cases j'
    · rfl
    · change (fun _ : Fin 1 => (0 : Fin 2)) = fun u : Fin 1 => Fin.castSucc u
      funext u
      rw [Subsingleton.elim u 0]
      rfl
    · exact absurd h (by decide)
    · rfl

/-- On `Ω•_{ℤ[X₀, X₁]}` (`Σ' = {X₀, X₁}`), `C•_crys(diagHom)` is the induced Koszul map of the
non-injective `u ↦ X₀`, followed by the coinclusion. -/
theorem diagHom_crystallineMap :
    colimit.ι planeSystem.diagram true ≫ diagHom.crystallineMap =
      diagMap ≫ colimit.ι planeSystem.diagram true :=
  ι_crystallineMap diagHom true

/-- The restriction of sections of a crystalline presheaf along `V ⟶ U` is the map of crystalline
complexes induced by the morphism of systems (it fails for unconstrained restrictions). -/
theorem CrystallinePresheaf.restriction_eq {B : Type u} [CommRing B] {𝒰 : Type u}
    [SmallCategory 𝒰] (F : Derivation.CrystallinePresheaf B 𝒰) {U V : 𝒰} (f : V ⟶ U) :
    (NatTrans.mapHomologicalComplex ((evaluation 𝒰ᵒᵖ (ModuleCat.{u} B)).map f.op)
      (ComplexShape.up ℕ)).app F.presheaf =
      (F.evalIso U).hom ≫ (F.systemHom f).crystallineMap ≫ (F.evalIso V).inv := by
  rw [← Category.assoc, ← F.evalIso_naturality, Category.assoc, Iso.hom_inv_id,
    Category.comp_id]

/-- The hypercohomology depends only on the sheafified complex: presheaves with isomorphic
sheafifications have isomorphic `RΓ_crys` (it fails for a definition that skips sheafification). -/
theorem hypercohomology_iso_of_sheafify_iso {B : Type u} [CommRing B] {𝒰 : Type u}
    [SmallCategory 𝒰] (J : GrothendieckTopology 𝒰) [HasSheafify J (ModuleCat.{u} B)]
    [HasDerivedCategory (Sheaf J (ModuleCat.{u} B))] [HasDerivedCategory (ModuleCat.{u} B)]
    [EnoughInjectives (Sheaf J (ModuleCat.{u} B))]
    [(sheafToPresheaf J (ModuleCat.{u} B) ⋙ (lim : (𝒰ᵒᵖ ⥤ ModuleCat.{u} B) ⥤
        _)).Additive]
    (F G : Derivation.CrystallinePresheaf B 𝒰)
    (e : ((presheafToSheaf J (ModuleCat.{u} B)).mapHomologicalComplex (ComplexShape.up ℕ)).obj
      F.presheaf ≅ ((presheafToSheaf J (ModuleCat.{u} B)).mapHomologicalComplex
        (ComplexShape.up ℕ)).obj G.presheaf) :
    Nonempty (F.hypercohomology J ≅ G.hypercohomology J) :=
  ⟨Functor.mapIso _ (DerivedCategory.Plus.Q.mapIso ((CochainComplex.Plus.fullyFaithfulι
      _).preimageIso
    ((ComplexShape.embeddingUpNat.extendFunctor _).mapIso e)))⟩

/-- `RΓ` is invariant under quasi-isomorphism: a quasi-isomorphism between the sheafified
complexes gives `RΓ_crys(F) ≅ RΓ_crys(G)` (false for underived global sections `Γ`). -/
theorem hypercohomology_iso_of_quasiIso {B : Type u} [CommRing B] {𝒰 : Type u}
    [SmallCategory 𝒰] (J : GrothendieckTopology 𝒰) [HasSheafify J (ModuleCat.{u} B)]
    [HasDerivedCategory (Sheaf J (ModuleCat.{u} B))] [HasDerivedCategory (ModuleCat.{u} B)]
    [EnoughInjectives (Sheaf J (ModuleCat.{u} B))]
    [(sheafToPresheaf J (ModuleCat.{u} B) ⋙ (lim : (𝒰ᵒᵖ ⥤ ModuleCat.{u} B) ⥤
        _)).Additive]
    (F G : Derivation.CrystallinePresheaf B 𝒰)
    (φ : ((presheafToSheaf J (ModuleCat.{u} B)).mapHomologicalComplex (ComplexShape.up ℕ)).obj
      F.presheaf ⟶ ((presheafToSheaf J (ModuleCat.{u} B)).mapHomologicalComplex
        (ComplexShape.up ℕ)).obj G.presheaf) [QuasiIso φ] :
    Nonempty (F.hypercohomology J ≅ G.hypercohomology J) := by
  let ψ := (CochainComplex.Plus.fullyFaithfulι (Sheaf J (ModuleCat.{u} B))).preimage
    (X := ⟨(((presheafToSheaf J (ModuleCat.{u} B)).mapHomologicalComplex
      (ComplexShape.up ℕ)).obj F.presheaf).extend ComplexShape.embeddingUpNat, 0, inferInstance⟩)
    (Y := ⟨(((presheafToSheaf J (ModuleCat.{u} B)).mapHomologicalComplex
      (ComplexShape.up ℕ)).obj G.presheaf).extend ComplexShape.embeddingUpNat, 0, inferInstance⟩)
    (HomologicalComplex.extendMap φ ComplexShape.embeddingUpNat)
  have hψ : HomotopyCategory.Plus.quasiIso _ ((HomotopyCategory.Plus.quotient _).map ψ) := by
    rw [HomotopyCategory.Plus.quasiIso_iff]
    change HomotopyCategory.quasiIso _ _ ((HomotopyCategory.quotient _ _).map
      (HomologicalComplex.extendMap φ ComplexShape.embeddingUpNat))
    rw [HomotopyCategory.quotient_map_mem_quasiIso_iff, HomologicalComplex.mem_quasiIso_iff]
    infer_instance
  have : IsIso (DerivedCategory.Plus.Q.map ψ) :=
    Localization.inverts DerivedCategory.Plus.Qh (HomotopyCategory.Plus.quasiIso _) _ hψ
  exact ⟨Functor.mapIso _ (asIso (DerivedCategory.Plus.Q.map ψ))⟩

/-- The value of `RΓ_crys` on a sheafified complex of injective sheaves: global sections
`Γ = lim ∘ (sheaf ↦ presheaf)` applied termwise, extended to `ℤ` (the unit of the right derived
functor is an isomorphism on `K⁺(Inj)`). False for a constant `RΓ_crys` (e.g. `0`) or for any
definition that ignores `F`. -/
theorem hypercohomology_iso_of_injective {B : Type u} [CommRing B] {𝒰 : Type u}
    [SmallCategory 𝒰] (J : GrothendieckTopology 𝒰) [HasSheafify J (ModuleCat.{u} B)]
    [HasDerivedCategory (Sheaf J (ModuleCat.{u} B))] [HasDerivedCategory (ModuleCat.{u} B)]
    [EnoughInjectives (Sheaf J (ModuleCat.{u} B))]
    [(sheafToPresheaf J (ModuleCat.{u} B) ⋙ (lim : (𝒰ᵒᵖ ⥤ ModuleCat.{u} B) ⥤ _)).Additive]
    (F : Derivation.CrystallinePresheaf B 𝒰)
    (hI : ∀ n, Injective ((((presheafToSheaf J (ModuleCat.{u} B)).mapHomologicalComplex
      (ComplexShape.up ℕ)).obj F.presheaf).X n)) :
    Nonempty (F.hypercohomology J ≅ DerivedCategory.Plus.Q.obj
      ⟨((((sheafToPresheaf J (ModuleCat.{u} B) ⋙ lim).mapHomologicalComplex
        (ComplexShape.up ℕ)).obj (((presheafToSheaf J (ModuleCat.{u} B)).mapHomologicalComplex
          (ComplexShape.up ℕ)).obj F.presheaf)).extend ComplexShape.embeddingUpNat), 0,
        inferInstance⟩) := by
  set K := ((presheafToSheaf J (ModuleCat.{u} B)).mapHomologicalComplex
    (ComplexShape.up ℕ)).obj F.presheaf
  let X : CochainComplex.Plus (Sheaf J (ModuleCat.{u} B)) :=
    ⟨K.extend ComplexShape.embeddingUpNat, 0, inferInstance⟩
  have hX : ∀ n : ℤ, Injective (X.obj.X n) := fun n => by
    change Injective (HomologicalComplex.extend.X K (ComplexShape.embeddingUpNat.r n))
    generalize ComplexShape.embeddingUpNat.r n = a
    cases a with
    | none => exact (HomologicalComplex.extend.isZero_X K rfl).injective
    | some i => exact hI i
  have : IsIso ((sheafToPresheaf J (ModuleCat.{u} B) ⋙ lim).rightDerivedFunctorPlusUnit.app
      ((HomotopyCategory.Plus.quotient _).obj X)) := inferInstance
  obtain ⟨e⟩ := nonempty_mapHomologicalComplex_extend_iso
    (sheafToPresheaf J (ModuleCat.{u} B) ⋙ lim) K ComplexShape.embeddingUpNat
  exact ⟨(asIso ((sheafToPresheaf J (ModuleCat.{u} B) ⋙ lim).rightDerivedFunctorPlusUnit.app
      ((HomotopyCategory.Plus.quotient _).obj X))).symm ≪≫
    DerivedCategory.Plus.Q.mapIso ((CochainComplex.Plus.fullyFaithfulι _).preimageIso
      (X := (sheafToPresheaf J (ModuleCat.{u} B) ⋙ lim).mapCochainComplexPlus.obj X)
      (Y := ⟨((((sheafToPresheaf J (ModuleCat.{u} B) ⋙ lim).mapHomologicalComplex
        (ComplexShape.up ℕ)).obj K).extend ComplexShape.embeddingUpNat), 0, inferInstance⟩) e)⟩

/-- The decided degenerate case: a zero sheafified complex has `RΓ_crys = 0`. -/
theorem isZero_hypercohomology_of_isZero {B : Type u} [CommRing B] {𝒰 : Type u}
    [SmallCategory 𝒰] (J : GrothendieckTopology 𝒰) [HasSheafify J (ModuleCat.{u} B)]
    [HasDerivedCategory (Sheaf J (ModuleCat.{u} B))] [HasDerivedCategory (ModuleCat.{u} B)]
    [EnoughInjectives (Sheaf J (ModuleCat.{u} B))]
    [(sheafToPresheaf J (ModuleCat.{u} B) ⋙ (lim : (𝒰ᵒᵖ ⥤ ModuleCat.{u} B) ⥤ _)).Additive]
    (F : Derivation.CrystallinePresheaf B 𝒰)
    (hK : IsZero (((presheafToSheaf J (ModuleCat.{u} B)).mapHomologicalComplex
      (ComplexShape.up ℕ)).obj F.presheaf)) :
    IsZero (F.hypercohomology J) := by
  obtain ⟨e⟩ := hypercohomology_iso_of_injective J F fun n =>
    ((HomologicalComplex.eval _ _ n).map_isZero hK).injective
  refine IsZero.of_iso ?_ e
  refine DerivedCategory.Plus.Qh.map_isZero ((HomotopyCategory.Plus.quotient _).map_isZero
    (IsZero.of_full_of_faithful_of_isZero (CochainComplex.Plus.ι _) _ ?_))
  obtain ⟨e'⟩ := nonempty_mapHomologicalComplex_extend_iso
    (sheafToPresheaf J (ModuleCat.{u} B) ⋙ lim) _ ComplexShape.embeddingUpNat
  exact IsZero.of_iso (((sheafToPresheaf J (ModuleCat.{u} B) ⋙ lim).mapHomologicalComplex
    _).map_isZero ((ComplexShape.embeddingUpNat.extendFunctor _).map_isZero hK)) e'.symm

/-- The decided degenerate case `𝒰 = ∅` (an empty cover): `RΓ_crys = 0`. -/
theorem isZero_hypercohomology_of_isEmpty {B : Type u} [CommRing B] {𝒰 : Type u}
    [SmallCategory 𝒰] [IsEmpty 𝒰] (J : GrothendieckTopology 𝒰)
    [HasSheafify J (ModuleCat.{u} B)]
    [HasDerivedCategory (Sheaf J (ModuleCat.{u} B))] [HasDerivedCategory (ModuleCat.{u} B)]
    [EnoughInjectives (Sheaf J (ModuleCat.{u} B))]
    [(sheafToPresheaf J (ModuleCat.{u} B) ⋙ (lim : (𝒰ᵒᵖ ⥤ ModuleCat.{u} B) ⥤ _)).Additive]
    (F : Derivation.CrystallinePresheaf B 𝒰) :
    IsZero (F.hypercohomology J) := by
  refine isZero_hypercohomology_of_isZero J F ((IsZero.iff_id_eq_zero _).2
    (HomologicalComplex.hom_ext _ _ fun n => ?_))
  exact (IsZero.of_full_of_faithful_of_isZero (sheafToPresheaf J (ModuleCat.{u} B)) _
    (Functor.isZero _ fun U => isEmptyElim U.unop)).eq_of_src _ _

/-- Derived functoriality of the restrictions: `systemHom (𝟙 U)` induces the identity of
`C•_crys(U)`. -/
theorem systemHom_id_crystallineMap {B : Type u} [CommRing B] {𝒰 : Type u} [SmallCategory 𝒰]
    (F : Derivation.CrystallinePresheaf B 𝒰) (U : 𝒰) :
    (F.systemHom (𝟙 U)).crystallineMap = 𝟙 _ := by
  have h := F.evalIso_naturality (𝟙 U)
  simp only [op_id, CategoryTheory.Functor.map_id, NatTrans.mapHomologicalComplex_id,
    NatTrans.id_app, Category.id_comp] at h
  rw [← cancel_epi (F.evalIso U).hom, Category.comp_id]
  exact h.symm

/-- Derived functoriality of the restrictions: `systemHom (g ≫ f)` induces the composite. -/
theorem systemHom_comp_crystallineMap {B : Type u} [CommRing B] {𝒰 : Type u}
    [SmallCategory 𝒰] (F : Derivation.CrystallinePresheaf B 𝒰) {U V W : 𝒰} (f : V ⟶ U)
    (g : W ⟶ V) :
    (F.systemHom (g ≫ f)).crystallineMap =
      (F.systemHom f).crystallineMap ≫ (F.systemHom g).crystallineMap := by
  rw [← cancel_epi (F.evalIso U).hom, ← F.evalIso_naturality,
    ← reassoc_of% (F.evalIso_naturality f), ← F.evalIso_naturality g]
  simp [NatTrans.mapHomologicalComplex_comp]

/-- The complex of presheaves of a functor `𝒰ᵒᵖ ⥤` complexes. -/
def presheafOfFunctor {B : Type u} [CommRing B] {𝒰 : Type u} [SmallCategory 𝒰]
    (P : 𝒰ᵒᵖ ⥤ CochainComplex (ModuleCat.{u} B) ℕ) :
    CochainComplex (𝒰ᵒᵖ ⥤ ModuleCat.{u} B) ℕ where
  X n := P ⋙ HomologicalComplex.eval _ _ n
  d n m := { app U := (P.obj U).d n m, naturality _ _ f := (P.map f).comm n m }
  shape n m h := NatTrans.ext (funext fun U => (P.obj U).shape n m h)
  d_comp_d' _ _ _ _ _ := NatTrans.ext (funext fun U => (P.obj U).d_comp_d _ _ _)

/-- Two affinoids `V ⊆ U` (`false ⟶ true`): `D(U) = ℤ[X]`, `D(V) = ℤ[X₀, X₁]`. -/
def twoSystem : Bool → Derivation.DeRhamSystem ℤ
  | true => singleSystem (fun _ : Fin 1 => logDerivation) fun _ _ => Commute.refl _
  | false => singleSystem planeDerivation planeDerivation_commute

/-- The restrictions of `twoSystem`: `lineToPlaneHom` along `V ⟶ U`, identities otherwise. -/
def twoSystemHom : {U V : Bool} → (V ⟶ U) → (twoSystem U).Hom (twoSystem V)
  | true, true, _ => homId _
  | false, false, _ => homId _
  | true, false, _ => lineToPlaneHom
  | false, true, f => absurd (leOfHom f) (by decide)

/-- `U ↦ C•_crys(U)` with the induced restrictions, as a functor. -/
def twoFunctor : Boolᵒᵖ ⥤ CochainComplex (ModuleCat.{0} ℤ) ℕ where
  obj U := (twoSystem U.unop).crystallineComplex
  map f := (twoSystemHom f.unop).crystallineMap
  map_id U := by
    obtain ⟨(_ | _)⟩ := U <;> exact crystallineMap_homId _
  map_comp {U V W} f g := by
    obtain ⟨(_ | _)⟩ := U <;> obtain ⟨(_ | _)⟩ := V <;> obtain ⟨(_ | _)⟩ := W <;>
      first
      | exact absurd (leOfHom f.unop) (by decide)
      | exact absurd (leOfHom g.unop) (by decide)
      | (simp only [twoSystemHom, crystallineMap_homId]; rfl)

/-- The crystalline presheaf on the two affinoids `V ⊆ U` with `D(U) = ℤ[X]`,
`D(V) = ℤ[X₀, X₁]`
and restriction induced by `X ↦ X₀`. -/
def twoPresheaf : Derivation.CrystallinePresheaf ℤ Bool where
  system := twoSystem
  systemHom := twoSystemHom
  presheaf := presheafOfFunctor twoFunctor
  evalIso U := HomologicalComplex.Hom.isoOfComponents (fun _ => Iso.refl _) (fun _ _ _ =>
    (Category.id_comp _).trans (Category.comp_id _).symm)
  evalIso_naturality {U V} f := by
    refine HomologicalComplex.hom_ext _ _ fun n => ?_
    simp only [HomologicalComplex.comp_f, HomologicalComplex.Hom.isoOfComponents_hom_f,
      Iso.refl_hom, Category.comp_id, Category.id_comp]
    rfl

/-- The restriction of `twoPresheaf` along `V ⟶ U` is not the identity on sections: in degree `0`
it sends the class of `1 ⊗ X` to that of `1 ⊗ X₀`. -/
theorem twoPresheaf_restriction :
    colimit.ι (singleSystem (fun _ : Fin 1 => logDerivation) fun _ _ => Commute.refl _).diagram
        PUnit.unit ≫ (twoPresheaf.systemHom (homOfLE (show false ≤ true by
            decide))).crystallineMap =
      lineToPlaneMap ≫ colimit.ι (singleSystem planeDerivation planeDerivation_commute).diagram
        PUnit.unit :=
  lineToPlaneHom_crystallineMap

end BdRCrystallineSanity
