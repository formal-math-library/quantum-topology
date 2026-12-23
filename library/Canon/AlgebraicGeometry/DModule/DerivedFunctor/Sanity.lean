import Canon.AlgebraicGeometry.DModule.DerivedFunctor
import Canon.AlgebraicGeometry.DModule.LocalCohomology
import Canon.AlgebraicGeometry.DModule.LocalizationTransfer
import Canon.RingTheory.WeylAlgebra.Bernstein
import Mathlib.Algebra.DualNumber
import Mathlib.Algebra.Module.Torsion.PrimaryComponent
import Mathlib.Algebra.MvPolynomial.Derivation
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.RingTheory.Derivation.Lie

noncomputable section

open CategoryTheory

universe u v

namespace Algebra

variable {k A : Type u} [CommRing k] [CommRing A] [Algebra k A]

/-- Degenerate case `Y = ∅` (`J = ⊤`): `Γ_[∅](M) = 0`.
Catalogue: rt-con-algebraic-local-cohomology-d-modules. -/
theorem algebraicLocalSections_top (M : Type*) [AddCommGroup M] [Module (diffOp k A) M] :
    algebraicLocalSections k (⊤ : Ideal A) M = ⊥ := by
  refine eq_bot_iff.2 fun m hm => ?_
  obtain ⟨N, hN⟩ := hm
  rw [Submodule.mem_bot]
  simpa only [map_one, one_smul] using hN 1 (by rw [Ideal.top_pow]; exact Submodule.mem_top)

/-- Degenerate case `Y = X` (`J = 0`): `Γ_[X](M) = M`.
Catalogue: rt-con-algebraic-local-cohomology-d-modules. -/
theorem algebraicLocalSections_bot (M : Type*) [AddCommGroup M] [Module (diffOp k A) M] :
    algebraicLocalSections k (⊥ : Ideal A) M = ⊤ := by
  refine Submodule.eq_top_iff'.2 fun m => ?_
  show ∃ N : ℕ, ∀ a ∈ (⊥ : Ideal A) ^ N, orderZeroMulDiffOp k A a • m = 0
  refine ⟨1, fun a ha => ?_⟩
  rw [pow_one, Ideal.mem_bot] at ha
  rw [ha, map_zero, zero_smul]

/-- On `X = Spec ℚ[ε]`, `Y = V(ε)`: `1 ∈ Γ_[Y](O_X)` (`ε² = 0`), although `ε · 1 ≠ 0`.
Catalogue: rt-con-algebraic-local-cohomology-d-modules. -/
theorem one_mem_algebraicLocalSections_dualNumber :
    (1 : DualNumber ℚ) ∈ algebraicLocalSections ℚ
        (Ideal.span {(DualNumber.eps : DualNumber ℚ)}) (DualNumber ℚ) ∧
      orderZeroMulDiffOp ℚ (DualNumber ℚ) DualNumber.eps • (1 : DualNumber ℚ) ≠ 0 := by
  refine ⟨?_, ?_⟩
  · show ∃ N : ℕ, ∀ a ∈ Ideal.span {(DualNumber.eps : DualNumber ℚ)} ^ N,
      orderZeroMulDiffOp ℚ (DualNumber ℚ) a • (1 : DualNumber ℚ) = 0
    refine ⟨2, fun a ha => ?_⟩
    rw [Ideal.span_singleton_pow, pow_two, DualNumber.eps_mul_eps,
      Ideal.span_singleton_eq_bot.2 rfl, Ideal.mem_bot] at ha
    rw [ha, map_zero, zero_smul]
  · change (DualNumber.eps : DualNumber ℚ) * 1 ≠ 0
    rw [mul_one]
    intro h
    simpa only [DualNumber.snd_eps, TrivSqZeroExt.snd_zero, one_ne_zero] using
      congrArg TrivSqZeroExt.snd h

/-- `Γ_[Y](M)` has the carrier of the library's `Γ_[Y] = ⋃_p V_[Y,p]` (Miličić; Mathlib's
`Ideal.primaryComponent M J`) of the underlying
`A`-module of `M`, `A` acting through `orderZeroMulDiffOp`.
Catalogue: rt-con-algebraic-local-cohomology-d-modules. -/
theorem algebraicLocalSections_eq_primaryComponent (J : Ideal A) (M : Type*) [AddCommGroup M]
    [Module (diffOp k A) M] :
    letI : Module A M := Module.compHom M (orderZeroMulDiffOp k A).toRingHom
    (algebraicLocalSections k J M : Set M) = (Ideal.primaryComponent M J : Set M) := by
  let _ : Module A M := Module.compHom M (orderZeroMulDiffOp k A).toRingHom
  ext m
  rw [SetLike.mem_coe, SetLike.mem_coe, Ideal.primaryComponent_mem]
  simp only [Submodule.mem_torsionBySet_iff, Subtype.forall]
  rfl

/-- `Γ_[Y](M)` lies in the library's Bernstein `Γ_Z(M)` (`Submodule.supportedSections`),
`Z = V(J)`, `A` acting through `orderZeroMulDiffOp`: `f ∈ rad J` has `f ^ n ∈ J`, so
`f ^ (n N)` kills an element killed by `J ^ N`. No hypothesis on `A`.
Catalogue: rt-con-algebraic-local-cohomology-d-modules. -/
theorem algebraicLocalSections_le_supportedSections (J : Ideal A) (M : Type*) [AddCommGroup M]
    [Module (diffOp k A) M] :
    algebraicLocalSections k J M ≤
      Submodule.supportedSections (E := diffOp k A) (orderZeroMulDiffOp k A).toRingHom
        ⟨PrimeSpectrum.zeroLocus J, PrimeSpectrum.isClosed_zeroLocus _⟩ M := by
  refine le_iSup₂_of_le (algebraicLocalSections k J M) (fun m hm f hf => ?_) le_rfl
  obtain ⟨N, hN⟩ := hm
  rw [show ((⟨PrimeSpectrum.zeroLocus J, PrimeSpectrum.isClosed_zeroLocus _⟩ :
      TopologicalSpace.Closeds (PrimeSpectrum A)) : Set (PrimeSpectrum A)) =
      PrimeSpectrum.zeroLocus J from rfl, PrimeSpectrum.vanishingIdeal_zeroLocus_eq_radical] at hf
  obtain ⟨n, hn⟩ := hf
  exact ⟨n * N, hN _ (by rw [pow_mul]; exact Ideal.pow_mem_pow hn N)⟩

/-- For `A` Noetherian, `Γ_[Y](M)` is the library's Bernstein `Γ_Z(M)`
(`Submodule.supportedSections`), `Z = V(J)`: a section supported in `V(J)` has
`J ≤ rad (ann m)`, hence `J ^ n ≤ ann m` as `J` is finitely generated. False without the
hypothesis: `A = ℚ[x_2, x_3, …]/(x_n ^ n)`, `J` the nilradical, `M = A`.
Catalogue: rt-con-algebraic-local-cohomology-d-modules. -/
theorem algebraicLocalSections_eq_supportedSections [IsNoetherianRing A] (J : Ideal A)
    (M : Type*) [AddCommGroup M] [Module (diffOp k A) M] :
    algebraicLocalSections k J M =
      Submodule.supportedSections (E := diffOp k A) (orderZeroMulDiffOp k A).toRingHom
        ⟨PrimeSpectrum.zeroLocus J, PrimeSpectrum.isClosed_zeroLocus _⟩ M := by
  refine le_antisymm (algebraicLocalSections_le_supportedSections J M)
    (iSup₂_le fun N hN m hm => ?_)
  let _ : Module A M := Module.compHom M (orderZeroMulDiffOp k A).toRingHom
  have hJ : J ≤ (Ideal.torsionOf A M m).radical := fun f hf => by
    obtain ⟨n, hn⟩ := hN m hm f (by
      rw [show ((⟨PrimeSpectrum.zeroLocus J, PrimeSpectrum.isClosed_zeroLocus _⟩ :
          TopologicalSpace.Closeds (PrimeSpectrum A)) : Set (PrimeSpectrum A)) =
          PrimeSpectrum.zeroLocus J from rfl, PrimeSpectrum.vanishingIdeal_zeroLocus_eq_radical]
      exact Ideal.le_radical hf)
    exact ⟨n, (Ideal.mem_torsionOf_iff m _).2 hn⟩
  obtain ⟨n, hn⟩ := Ideal.exists_pow_le_of_le_radical_of_fg hJ (IsNoetherian.noetherian J)
  exact ⟨n, fun a ha => (Ideal.mem_torsionOf_iff m a).1 (hn ha)⟩

variable [HasDerivedCategory (ModuleCat.{u} (diffOp k A))]

/-- Degenerate case `Y = ∅`: `RΓ_[∅]` sends every bounded below complex to zero.
Catalogue: rt-con-algebraic-local-cohomology-d-modules. -/
theorem algebraicLocalCohomology_top_isZero
    (K : DerivedCategory.Plus (ModuleCat.{u} (diffOp k A))) :
    Limits.IsZero ((algebraicLocalCohomology k (⊤ : Ideal A)).obj K) := by
  have hF (M : ModuleCat.{u} (diffOp k A)) :
      Subsingleton ((algebraicLocalSectionsFunctor k (⊤ : Ideal A)).obj M) := by
    change Subsingleton (algebraicLocalSections k (⊤ : Ideal A) M)
    rw [algebraicLocalSections_top]
    infer_instance
  have hz (X : HomotopyCategory.Plus (ModuleCat.{u} (diffOp k A))) : Limits.IsZero
      (((algebraicLocalSectionsFunctor k (⊤ : Ideal A)).mapHomotopyCategoryPlus ⋙
        DerivedCategory.Plus.Qh).obj X) := by
    obtain ⟨L, hL⟩ := HomotopyCategory.quotient_obj_surjective X.obj
    have h1 : Limits.IsZero (((algebraicLocalSectionsFunctor k (⊤ : Ideal A)).mapHomotopyCategory
        (.up ℤ)).obj X.obj) := by
      rw [← hL]
      refine (HomotopyCategory.quotient _ _).map_isZero (Limits.IsZero.iff_id_eq_zero _ |>.2 ?_)
      ext i x
      exact (hF _).elim _ _
    have h2 : Limits.IsZero
        ((algebraicLocalSectionsFunctor k (⊤ : Ideal A)).mapHomotopyCategoryPlus.obj X) :=
      Limits.IsZero.iff_id_eq_zero _ |>.2 (by ext1; exact h1.eq_of_src _ _)
    exact Functor.map_isZero DerivedCategory.Plus.Qh h2
  obtain ⟨Y, ⟨e⟩⟩ := Functor.EssSurj.mem_essImage
    ((InjectiveObject.ι (ModuleCat.{u} (diffOp k A))).mapHomotopyCategoryPlus ⋙
      DerivedCategory.Plus.Qh) K
  exact (hz _).of_iso ((algebraicLocalCohomology k (⊤ : Ideal A)).mapIso e.symm ≪≫
    (asIso ((algebraicLocalSectionsFunctor k (⊤ : Ideal A)).rightDerivedFunctorPlusUnit.app
      ((InjectiveObject.ι _).mapHomotopyCategoryPlus.obj Y))).symm)

/-- `Y = X` (`J = 0`): `RΓ_[X] ≅ 𝟭` on `D⁺(D_X)`. Unlike `RΓ_[∅] = 0`, this depends on `J`: a
`RΓ_[Y]` that ignores `J` cannot be both. The proof is uniqueness of right derived functors:
`Γ_[X] ≅ 𝟭` is exact, so `𝟭` is its right derived functor.
Catalogue: rt-con-algebraic-local-cohomology-d-modules. -/
theorem algebraicLocalCohomology_bot :
    Nonempty (algebraicLocalCohomology k (⊥ : Ideal A) ≅ 𝟭 _) := by
  let F := algebraicLocalSectionsFunctor k (⊥ : Ideal A)
  let eF : F ⋙ 𝟭 _ ≅ 𝟭 _ := NatIso.ofComponents
    (fun M => (LinearEquiv.ofTop _ (algebraicLocalSections_bot M)).toModuleIso) fun _ => rfl
  let eI : (𝟭 (ModuleCat.{u} (diffOp k A))).mapHomotopyCategoryPlus ≅ 𝟭 _ :=
    NatIso.ofComponents (fun _ => Iso.refl _) fun f => by
      obtain ⟨g, hg⟩ := (HomotopyCategory.quotient _ (.up ℤ)).map_surjective f.hom
      ext1
      change (Functor.mapHomotopyCategory (𝟭 _) (.up ℤ)).map f.hom ≫ 𝟙 _ = 𝟙 _ ≫ f.hom
      rw [← hg, Category.comp_id]
      exact (Functor.mapHomotopyCategory_map (𝟭 _) g).trans (Category.id_comp _).symm
  let eH : F.mapHomotopyCategoryPlus ≅ 𝟭 _ := (Functor.rightUnitor _).symm ≪≫
    Functor.isoWhiskerLeft _ eI.symm ≪≫ Functor.mapHomotopyCategoryPlusCompIso eF ≪≫ eI
  let e : DerivedCategory.Plus.Qh ⋙ 𝟭 _ ≅ F.mapHomotopyCategoryPlus ⋙ DerivedCategory.Plus.Qh :=
    Functor.rightUnitor _ ≪≫ (Functor.leftUnitor _).symm ≪≫ Functor.isoWhiskerRight eH.symm _
  have := Functor.isRightDerivedFunctor_of_inverts (HomotopyCategory.Plus.quasiIso _) (𝟭 _) e
  exact ⟨Functor.rightDerivedUnique F.rightDerivedFunctorPlus _ F.rightDerivedFunctorPlusUnit
    e.inv (HomotopyCategory.Plus.quasiIso _)⟩

end Algebra

namespace WeylAlgebra

/-- The polynomial representation of `D(σ)` on `ℚ[x_i : i ∈ σ]`: `X_i` multiplies by `x_i`,
`∂_i` is `∂/∂x_i` (auxiliary). -/
def polyRep (σ : Type) : WeylAlgebra ℚ σ →ₐ[ℚ] Module.End ℚ (MvPolynomial σ ℚ) :=
  RingQuot.liftAlgHom ℚ ⟨FreeAlgebra.lift ℚ (Sum.elim (fun i => LinearMap.mulLeft ℚ
      (MvPolynomial.X i)) fun i => (MvPolynomial.pderiv i).toLinearMap), by
    rintro _ _ (⟨i, j⟩ | ⟨i, j⟩ | ⟨i, j, h⟩ | ⟨i⟩) <;>
      simp only [map_mul, map_add, map_one, FreeAlgebra.lift_ι_apply, Sum.elim_inl,
        Sum.elim_inr] <;> refine LinearMap.ext fun p => ?_ <;>
      simp only [Module.End.mul_apply, Module.End.one_apply, LinearMap.add_apply,
        LinearMap.mulLeft_apply, Derivation.coeFn_coe]
    · ring
    · have hc : ⁅(MvPolynomial.pderiv i :
            Derivation ℚ (MvPolynomial σ ℚ) (MvPolynomial σ ℚ)),
          MvPolynomial.pderiv j⁆ = 0 := MvPolynomial.derivation_ext fun l => by
        classical
        rw [Derivation.commutator_apply, MvPolynomial.pderiv_X, MvPolynomial.pderiv_X]
        simp only [Pi.single_apply]
        split_ifs <;>
          simp only [Derivation.map_one_eq_zero, map_zero, sub_self, Derivation.zero_apply]
      have := DFunLike.congr_fun hc p
      rw [Derivation.commutator_apply, Derivation.zero_apply] at this
      exact sub_eq_zero.1 this
    · rw [MvPolynomial.pderiv_mul, MvPolynomial.pderiv_X_of_ne (Ne.symm h), zero_mul, zero_add]
    · rw [MvPolynomial.pderiv_mul, MvPolynomial.pderiv_X_self, one_mul, add_comm]⟩

/-- `X_i` acts by multiplication by `x_i` (auxiliary). -/
theorem polyRep_X {σ : Type} (i : σ) (p : MvPolynomial σ ℚ) :
    polyRep σ (X i) p = MvPolynomial.X i * p := by
  have h : polyRep σ (X i) = LinearMap.mulLeft ℚ (MvPolynomial.X i) := by
    simp only [polyRep, X, RingQuot.liftAlgHom_mkAlgHom_apply, FreeAlgebra.lift_ι_apply,
      Sum.elim_inl]
  rw [LinearMap.congr_fun h p, LinearMap.mulLeft_apply]

/-- `∂_i` acts by `∂/∂x_i` (auxiliary). -/
theorem polyRep_D {σ : Type} (i : σ) (p : MvPolynomial σ ℚ) :
    polyRep σ (D i) p = MvPolynomial.pderiv i p := by
  have h : polyRep σ (D i) = (MvPolynomial.pderiv i).toLinearMap := by
    simp only [polyRep, D, RingQuot.liftAlgHom_mkAlgHom_apply, FreeAlgebra.lift_ι_apply,
      Sum.elim_inr]
  exact LinearMap.congr_fun h p

/-- `O_X = ℚ[x_i, x_n]` for `X = ℚ^{Option ι}`, a left `D_X`-module (auxiliary). -/
abbrev mvPolyModule (ι : Type) : ModuleCat.{0} (WeylAlgebra ℚ (Option ι)) :=
  (ModuleCat.restrictScalars (polyRep (Option ι)).toRingHom).obj
    (ModuleCat.of (Module.End ℚ (MvPolynomial (Option ι) ℚ)) (MvPolynomial (Option ι) ℚ))

/-- `M₀ = L_{-1} i^+ O_X = 0`: `x_n` is injective on `O_X`.
Catalogue: rt-def-d-y-modules-m0-ker-x-n-m1-coker-x-n-attached-d-x-module-m. -/
theorem normalKer_polyModule_isZero (ι : Type) : Limits.IsZero (normalKer (mvPolyModule ι)) := by
  refine ModuleCat.isZero_iff_subsingleton.2 ⟨fun a b => Subtype.ext ?_⟩
  have h0 (c : LinearMap.ker (normalCoordMul (mvPolyModule ι))) :
      (show MvPolynomial (Option ι) ℚ from c.1) = 0 := by
    have hc : MvPolynomial.X none * (show MvPolynomial (Option ι) ℚ from c.1) = 0 := by
      rw [← polyRep_X]
      exact LinearMap.mem_ker.1 c.2
    exact (mul_eq_zero.1 hc).resolve_left (MvPolynomial.X_ne_zero _)
  exact (h0 a).trans (h0 b).symm

/-- `M₁ = i^+ O_X ≠ 0`: the class of `1` in `O_X / x_n O_X` is not zero.
Catalogue: rt-def-d-y-modules-m0-ker-x-n-m1-coker-x-n-attached-d-x-module-m. -/
theorem normalCoker_polyModule_not_isZero (ι : Type) :
    ¬ Limits.IsZero (normalCoker (mvPolyModule ι)) := by
  intro h
  have h1 := (ModuleCat.isZero_iff_subsingleton.1 h).elim
    (Submodule.Quotient.mk (p := LinearMap.range (normalCoordMul (mvPolyModule ι)))
      (1 : MvPolynomial (Option ι) ℚ)) 0
  obtain ⟨q, hq⟩ := LinearMap.mem_range.1 ((Submodule.Quotient.mk_eq_zero _).1 h1)
  have h2 : MvPolynomial.X none * (show MvPolynomial (Option ι) ℚ from q) = 1 := by
    rw [← polyRep_X]
    exact hq
  have h3 := congrArg (MvPolynomial.constantCoeff (R := ℚ) (σ := Option ι)) h2
  rw [map_mul, MvPolynomial.constantCoeff_X, zero_mul, map_one] at h3
  exact zero_ne_one h3

/-- In `M₁ = O_X / x_n O_X` the class of `x_n` is zero.
Catalogue: rt-def-d-y-modules-m0-ker-x-n-m1-coker-x-n-attached-d-x-module-m. -/
theorem normalCoker_polyModule_mk_X_none (ι : Type) :
    (Submodule.Quotient.mk (p := LinearMap.range (normalCoordMul (mvPolyModule ι)))
      (MvPolynomial.X none : MvPolynomial (Option ι) ℚ) :
        normalCoker (mvPolyModule ι)) = 0 := by
  refine (Submodule.Quotient.mk_eq_zero _).2
    (LinearMap.mem_range.2 ⟨(1 : MvPolynomial (Option ι) ℚ), ?_⟩)
  show polyRep (Option ι) (X none) 1 = MvPolynomial.X none
  rw [polyRep_X, mul_one]

/-- `D_Y` acts on `M₁ = ℚ[x_1]` through the variable of `Y`: `∂_1 · [x_1] = [1]`.
Catalogue: rt-def-d-y-modules-m0-ker-x-n-m1-coker-x-n-attached-d-x-module-m. -/
theorem normalCoker_polyModule_D_smul :
    (D () : WeylAlgebra ℚ Unit) •
        (Submodule.Quotient.mk (p := LinearMap.range (normalCoordMul (mvPolyModule Unit)))
          (MvPolynomial.X (some ()) : MvPolynomial (Option Unit) ℚ) :
          normalCoker (mvPolyModule Unit)) =
      Submodule.Quotient.mk (p := LinearMap.range (normalCoordMul (mvPolyModule Unit)))
        (1 : MvPolynomial (Option Unit) ℚ) := by
  have h1 : hyperplaneInclusion ℚ Unit (D ()) = D (some ()) := by
    simp only [hyperplaneInclusion, D, RingQuot.liftAlgHom_mkAlgHom_apply,
      FreeAlgebra.lift_ι_apply, Sum.elim_inr]
  change Submodule.Quotient.mk (p := LinearMap.range (normalCoordMul (mvPolyModule Unit)))
    (polyRep (Option Unit) (hyperplaneInclusion ℚ Unit (D ())) (MvPolynomial.X (some ()))) = _
  rw [h1, polyRep_D, MvPolynomial.pderiv_X_self]

/-- `D_Y` acts on `M₁ = ℚ[x_1]` through the coordinate of `Y`: `X_1` multiplies by `x_1`,
`X_1 · [x_1] = [x_1 ^ 2]`.
Catalogue: rt-def-d-y-modules-m0-ker-x-n-m1-coker-x-n-attached-d-x-module-m. -/
theorem normalCoker_polyModule_X_smul :
    (X () : WeylAlgebra ℚ Unit) •
        (Submodule.Quotient.mk (p := LinearMap.range (normalCoordMul (mvPolyModule Unit)))
          (MvPolynomial.X (some ()) : MvPolynomial (Option Unit) ℚ) :
          normalCoker (mvPolyModule Unit)) =
      Submodule.Quotient.mk (p := LinearMap.range (normalCoordMul (mvPolyModule Unit)))
        (MvPolynomial.X (some ()) ^ 2 : MvPolynomial (Option Unit) ℚ) := by
  have h1 : hyperplaneInclusion ℚ Unit (X ()) = X (some ()) := by
    simp only [hyperplaneInclusion, X, RingQuot.liftAlgHom_mkAlgHom_apply,
      FreeAlgebra.lift_ι_apply, Sum.elim_inl]
  change Submodule.Quotient.mk (p := LinearMap.range (normalCoordMul (mvPolyModule Unit)))
    (polyRep (Option Unit) (hyperplaneInclusion ℚ Unit (X ())) (MvPolynomial.X (some ()))) = _
  rw [h1, polyRep_X, ← pow_two]

/-- `F(O_X)`: `O_X = ℚ[x_i, x_n]` twisted by the Fourier automorphism `X_j ↦ ∂_j`, `∂_j ↦ -X_j`
of `D_X`, so that `x_n` acts by `∂/∂x_n` (the `δ`-module at the origin; auxiliary). -/
abbrev fourierPolyModule (ι : Type) : ModuleCat.{0} (WeylAlgebra ℚ (Option ι)) :=
  (fourierTransform ℚ (Option ι)).functor.obj (mvPolyModule ι)

/-- `M₀ = ker x_n ≠ 0` on `F(O_X)`: `x_n` acts by `∂/∂x_n`, which kills the class of `1`.
Catalogue: rt-def-d-y-modules-m0-ker-x-n-m1-coker-x-n-attached-d-x-module-m. -/
theorem normalKer_fourierPolyModule_not_isZero (ι : Type) :
    ¬ Limits.IsZero (normalKer (fourierPolyModule ι)) := by
  have hF : fourier ℚ (Option ι) (X none) = D none :=
    (RingQuot.liftAlgHom_mkAlgHom_apply _ _ _ _).trans (FreeAlgebra.lift_ι_apply _ _)
  let one : (ModuleCat.restrictScalars (hyperplaneInclusion ℚ ι).toRingHom).obj
      (fourierPolyModule ι) := (1 : MvPolynomial (Option ι) ℚ)
  have h1 : normalCoordMul (fourierPolyModule ι) one = 0 := by
    change polyRep (Option ι) (fourier ℚ (Option ι) (X none)) 1 = 0
    rw [hF, polyRep_D, MvPolynomial.pderiv_one]
  intro h
  have h2 := (ModuleCat.isZero_iff_subsingleton.1 h).elim ⟨_, h1⟩ 0
  exact one_ne_zero (α := MvPolynomial (Option ι) ℚ) (congrArg Subtype.val h2)

/-- `M₀ = ker x_n` has the carrier of the library's `hyperplaneNbhd none M 1` (its other `M₀`,
a `D_Y[x_n]`-submodule there).
Catalogue: rt-def-d-y-modules-m0-ker-x-n-m1-coker-x-n-attached-d-x-module-m. -/
theorem normalKer_carrier {R ι : Type u} [CommRing R]
    (M : ModuleCat.{u} (WeylAlgebra R (Option ι))) :
    {m : M | ∃ _ : (show _ from m) ∈ LinearMap.ker (normalCoordMul M), True} =
      (hyperplaneNbhd (R := R) (none : Option ι) M 1 : Set M) := by
  ext m
  change (∃ _ : (X none : WeylAlgebra R (Option ι)) • m = 0, True) ↔
    (X none : WeylAlgebra R (Option ι)) ^ 1 • m = 0
  rw [pow_one, exists_prop, and_true]

/-- `M₀ ⊆ Γ_[Y](M)`: every element of `ker x_n` lies in the library's
`hyperplaneLocalSections none M` (it is killed by `x_n ^ 1`).
Catalogue: rt-def-d-y-modules-m0-ker-x-n-m1-coker-x-n-attached-d-x-module-m. -/
theorem normalKer_le_hyperplaneLocalSections {R ι : Type u} [CommRing R]
    (M : ModuleCat.{u} (WeylAlgebra R (Option ι))) (m : normalKer M) :
    (show M from (show LinearMap.ker (normalCoordMul M) from m).1) ∈
      hyperplaneLocalSections (R := R) (none : Option ι) M :=
  Submodule.mem_iSup_of_mem 1 <| show (X none : WeylAlgebra R (Option ι)) ^ 1 • _ = 0 by
    rw [pow_one]; exact LinearMap.mem_ker.1 m.2

section Rename

variable (R : Type u) [CommRing R] (ι : Type v)

/-- The renaming `ι ⊕ PUnit → Option ι` of the variables, `X_j ↦ X_{e j}`, `∂_j ↦ ∂_{e j}`
with `e = Sum.elim some (fun _ => none)` (auxiliary). -/
def renameSumPUnit : WeylAlgebra R (ι ⊕ PUnit.{v + 1}) →ₐ[R] WeylAlgebra R (Option ι) :=
  RingQuot.liftAlgHom R
    ⟨FreeAlgebra.lift R (Sum.elim (fun j => X (Sum.elim some (fun _ => none) j))
      fun j => D (Sum.elim some (fun _ => none) j)), by
    have hinj : Function.Injective (Sum.elim some fun _ : PUnit.{v + 1} => (none : Option ι)) := by
      rintro (i | ⟨⟩) (j | ⟨⟩) h <;> simp_all
    rintro _ _ (⟨i, j⟩ | ⟨i, j⟩ | ⟨i, j, h⟩ | ⟨i⟩) <;>
      simp only [map_mul, map_add, map_one, FreeAlgebra.lift_ι_apply, Sum.elim_inl, Sum.elim_inr]
    · simpa only [map_mul, X] using RingQuot.mkAlgHom_rel R (Rel.XX (R := R) _ _)
    · simpa only [map_mul, D] using RingQuot.mkAlgHom_rel R (Rel.DD (R := R) _ _)
    · simpa only [map_mul, X, D] using
        RingQuot.mkAlgHom_rel R (Rel.DX (R := R) _ _ (hinj.ne h))
    · simpa only [map_mul, map_add, map_one, X, D] using
        RingQuot.mkAlgHom_rel R (Rel.DXSelf (R := R) (Sum.elim some (fun _ => none) i))⟩

/-- `hyperplaneInclusion` is the library's `D_Y → D_X` for `Y = {t = 0}`
(`inlHom R ι PUnit`, `Canon.AlgebraicGeometry.DModule.LocalizationTransfer`) followed by the
renaming `ι ⊕ PUnit → Option ι` of the variables.
Catalogue: rt-def-d-y-modules-m0-ker-x-n-m1-coker-x-n-attached-d-x-module-m. -/
theorem hyperplaneInclusion_eq_inlHom :
    (renameSumPUnit R ι).comp (inlHom R ι PUnit.{v + 1}) = hyperplaneInclusion R ι := by
  refine RingQuot.ringQuot_ext' R _ _ (FreeAlgebra.hom_ext (funext fun x => ?_))
  rcases x with i | i <;>
    simp only [Function.comp_apply, AlgHom.comp_apply, inlHom, hyperplaneInclusion,
      renameSumPUnit, X, D, RingQuot.liftAlgHom_mkAlgHom_apply, FreeAlgebra.lift_ι_apply,
      Sum.elim_inl, Sum.elim_inr]

end Rename

end WeylAlgebra
