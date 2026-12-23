import Canon.AlgebraicGeometry.Variety.TangentSheaf
import Mathlib.Algebra.Polynomial.Derivation
import Mathlib.LinearAlgebra.TensorProduct.Quotient
import Mathlib.RingTheory.PowerSeries.Derivative
import Mathlib.RingTheory.PowerSeries.Inverse

noncomputable section

universe u

open IsLocalRing Polynomial CategoryTheory AlgebraicGeometry

namespace TangentSheafSanity

/-- `X` lies in the maximal ideal of `ℚ⟦X⟧`. -/
theorem powerSeries_X_mem_maximalIdeal :
    (PowerSeries.X : PowerSeries ℚ) ∈ maximalIdeal (PowerSeries ℚ) := by
  rw [PowerSeries.maximalIdeal_eq_span_X]
  exact Ideal.subset_span rfl

/-- The closed point of `ℚ⟦X⟧` is `ℚ`-rational. -/
theorem powerSeries_residue_surjective :
    Function.Surjective (algebraMap ℚ (ResidueField (PowerSeries ℚ))) := by
  intro y
  obtain ⟨a, rfl⟩ := IsLocalRing.residue_surjective (R := PowerSeries ℚ) y
  refine ⟨PowerSeries.constantCoeff a, ?_⟩
  rw [IsScalarTower.algebraMap_apply ℚ (PowerSeries ℚ), ResidueField.algebraMap_eq,
    ← sub_eq_zero, ← map_sub, residue_eq_zero_iff, mem_maximalIdeal, mem_nonunits_iff,
    PowerSeries.isUnit_iff_constantCoeff]
  simp

/-- The fibre of `ℚ⟦X⟧` at its closed point kills `X ∈ 𝔪` (it is `M/𝔪M`, not `M/𝔪²M`). -/
theorem geometricFiber_X_eq_zero :
    (Submodule.Quotient.mk PowerSeries.X :
      GeometricFiber (PowerSeries ℚ) (PowerSeries ℚ)) = 0 := by
  rw [Submodule.Quotient.mk_eq_zero, Ideal.smul_eq_mul, Ideal.mul_top]
  exact powerSeries_X_mem_maximalIdeal

/-- The fibre of `ℚ⟦X⟧` at its closed point is nonzero: the class of `1` survives. -/
theorem geometricFiber_one_ne_zero :
    (Submodule.Quotient.mk 1 : GeometricFiber (PowerSeries ℚ) (PowerSeries ℚ)) ≠ 0 := by
  rw [Ne, Submodule.Quotient.mk_eq_zero, Ideal.smul_eq_mul, Ideal.mul_top]
  exact fun h ↦ (maximalIdeal.isMaximal (PowerSeries ℚ)).ne_top ((Ideal.eq_top_iff_one _).2 h)

open TensorProduct in
/-- Agreement with Mathlib's tensor form: `M/𝔪M ≃ κ ⊗_R M`, for any module over any local ring
(`TensorProduct.quotTensorEquivQuotSMul`). -/
def geometricFiberEquivTensor (R M : Type*) [CommRing R] [IsLocalRing R] [AddCommGroup M]
    [Module R M] : GeometricFiber R M ≃ₗ[R] ResidueField R ⊗[R] M :=
  (TensorProduct.quotTensorEquivQuotSMul M (maximalIdeal R)).symm

open TensorProduct in
/-- The agreement sends the class of `m` to `1 ⊗ m`. -/
theorem geometricFiberEquivTensor_mk (R M : Type*) [CommRing R] [IsLocalRing R]
    [AddCommGroup M] [Module R M] (m : M) :
    geometricFiberEquivTensor R M (Submodule.Quotient.mk m) = 1 ⊗ₜ m :=
  TensorProduct.quotTensorEquivQuotSMul_symm_mk _ m

/-- The fibre is a `κ`-vector space through `r̄ • [m] = [r • m]`. -/
theorem geometricFiber_residue_smul_mk (R M : Type*) [CommRing R] [IsLocalRing R]
    [AddCommGroup M] [Module R M] (r : R) (m : M) :
    residue R r • (Submodule.Quotient.mk m : GeometricFiber R M) =
      Submodule.Quotient.mk (r • m) :=
  rfl

open Limits ZeroObject in
/-- The geometric fibre of the zero `𝒪_X`-module is zero, at every point. -/
theorem subsingleton_geometricFiber_zero {X : Scheme.{u}} (x : X) :
    Subsingleton (Scheme.Modules.GeometricFiber (0 : X.Modules) x) := by
  have hs : ∀ (U : X.Opens) (s : Γ((0 : X.Modules), U)), s = 0 := fun U s ↦ by
    have h := congr(($(Subsingleton.elim (𝟙 (0 : X.Modules)) 0)).app U s)
    simp only [Scheme.Modules.Hom.id_app, Scheme.Modules.Hom.zero_app] at h
    simpa using h
  refine ⟨fun a b ↦ ?_⟩
  induction a using Submodule.Quotient.induction_on with | H a => ?_
  induction b using Submodule.Quotient.induction_on with | H b => ?_
  obtain ⟨U, hU, s, rfl⟩ := (0 : X.Modules).presheaf.exists_germ_eq a
  obtain ⟨V, hV, t, rfl⟩ := (0 : X.Modules).presheaf.exists_germ_eq b
  erw [hs U s, hs V t, map_zero, map_zero]

open Limits in
/-- The geometric fibre of the structure sheaf `𝒪_X` is nonzero at every point (it is `κ(x)`):
the class of the germ of `1` survives, as `𝒪_{X,x} → κ(x)` kills `𝔪ₓ𝒪_{X,x}` but not `1`. -/
theorem nontrivial_geometricFiber_unit {X : Scheme.{u}} (x : X) :
    Nontrivial (Scheme.Modules.GeometricFiber (SheafOfModules.unit X.ringCatSheaf) x) := by
  let M : PresheafOfModules (X.presheaf ⋙ forget₂ CommRingCat RingCat) :=
    (SheafOfModules.unit X.ringCatSheaf).val
  let P := M.presheaf
  let c : Cocone ((TopologicalSpace.OpenNhds.inclusion x).op ⋙ P) :=
    { pt := AddCommGrpCat.of (ResidueField (X.presheaf.stalk x))
      ι := { app := fun U ↦ AddCommGrpCat.ofHom
                ((residue (X.presheaf.stalk x)).toAddMonoidHom.comp
                  (X.presheaf.germ U.unop.1 x U.unop.2).hom.toAddMonoidHom)
             naturality := by
               intro U V i
               ext s
               exact congrArg (residue (X.presheaf.stalk x))
                 (X.presheaf.germ_res_apply i.unop x V.unop.2 s) } }
  let ψ := colimit.desc _ c
  have hψ : ∀ (U : X.Opens) (hU : x ∈ U) (s : X.presheaf.obj (.op U)),
      ψ (TopCat.Presheaf.germ P U x hU s) =
        residue (X.presheaf.stalk x) (X.presheaf.germ U x hU s) :=
    fun U hU s ↦ colimit.ι_desc_apply c (.op ⟨U, hU⟩) s
  have hsmul : ∀ (r : X.presheaf.stalk x) (m : TopCat.Presheaf.stalk (C := Ab.{u}) M.presheaf x),
      ψ (r • m) = residue (X.presheaf.stalk x) r * ψ m := by
    intro r m
    obtain ⟨U, hU, r, rfl⟩ := X.presheaf.exists_germ_eq r
    obtain ⟨V, hVU, hV, m, rfl⟩ := TopCat.Presheaf.exists_le_germ_eq P m hU
    rw [← X.presheaf.germ_res_apply (homOfLE hVU) x hV r]
    erw [← PresheafOfModules.germ_smul]
    erw [hψ, hψ]
    erw [← map_mul, ← map_mul]
    rfl
  refine ⟨⟨Submodule.Quotient.mk
    (TopCat.Presheaf.germ P ⊤ x trivial (show P.obj (.op ⊤) from (1 : Γ(X, ⊤)))), 0,
    fun h ↦ ?_⟩⟩
  rw [Submodule.Quotient.mk_eq_zero] at h
  have h0 : ψ (TopCat.Presheaf.germ P ⊤ x trivial (show P.obj (.op ⊤) from (1 : Γ(X, ⊤)))) =
      0 := by
    refine Submodule.smul_induction_on h (fun r hr m _ ↦ ?_)
      fun a b ha hb ↦ by erw [map_add, ha, hb, add_zero]
    rw [hsmul, (residue_eq_zero_iff r).2 hr, zero_mul]
  erw [hψ, map_one, map_one] at h0
  exact one_ne_zero h0

/-- The action of morphisms on geometric fibres sends the identity to the identity. -/
theorem geometricFiber_map_id {X : Scheme.{u}} (F : X.Modules) (x : X) :
    Scheme.Modules.GeometricFiber.map (𝟙 F) x = LinearMap.id := by
  ext m
  have h : (𝟙 F : F ⟶ F).mapPresheaf = 𝟙 _ := (Scheme.Modules.toPresheaf X).map_id F
  simp only [Scheme.Modules.GeometricFiber.map, h, CategoryTheory.Functor.map_id]
  rfl

/-- `d/dX` at the origin is the tangent vector with `(d/dX)(0)(dX) = 1`. -/
theorem derivationToTangent_derivative :
    derivationToTangent powerSeries_residue_surjective (PowerSeries.derivative ℚ)
      ((maximalIdeal (PowerSeries ℚ)).toCotangent
        ⟨PowerSeries.X, powerSeries_X_mem_maximalIdeal⟩) = 1 := by
  simp [derivationToTangent, evalAtClosedPoint]

/-- The class of `d/dX` in the geometric fibre of the tangent sheaf maps to the same vector. -/
theorem geometricFiberToTangent_derivative :
    geometricFiberToTangent powerSeries_residue_surjective
      (Submodule.Quotient.mk (PowerSeries.derivative ℚ))
      ((maximalIdeal (PowerSeries ℚ)).toCotangent
        ⟨PowerSeries.X, powerSeries_X_mem_maximalIdeal⟩) = 1 := by
  simp [geometricFiberToTangent, derivationToTangent, evalAtClosedPoint]

/-- The vector field `X d/dX` vanishes at the origin. -/
theorem derivationToTangent_X_smul_derivative :
    derivationToTangent powerSeries_residue_surjective
      ((PowerSeries.X : PowerSeries ℚ) • PowerSeries.derivative ℚ) = 0 := by
  refine LinearMap.ext fun v ↦ ?_
  obtain ⟨y, rfl⟩ := Ideal.toCotangent_surjective _ v
  simp [derivationToTangent, evalAtClosedPoint, ResidueField.algebraMap_eq,
    (residue_eq_zero_iff _).2 powerSeries_X_mem_maximalIdeal]

/-- `(X; d/dX)` is a coordinate system on the affine line. -/
theorem coordinateSystem_polynomial : Nonempty (Algebra.CoordinateSystem ℚ ℚ[X] 1) :=
  ⟨{ coord := fun _ ↦ X
     vectorField := fun _ ↦ (derivative' : Derivation ℚ ℚ[X] ℚ[X])
     vectorField_coord := fun i j ↦ by simp [Subsingleton.elim i j]
     eq_sum := fun D ↦ Polynomial.derivation_ext (by simp) }⟩

/-- The affine line has no coordinate system with zero coordinates (`d/dX ≠ 0`). -/
theorem isEmpty_coordinateSystem_polynomial_zero :
    IsEmpty (Algebra.CoordinateSystem ℚ ℚ[X] 0) :=
  ⟨fun c ↦ by
    have h := congrArg (fun D : Derivation ℚ ℚ[X] ℚ[X] ↦ D X) (c.eq_sum derivative')
    simp at h⟩

/-- A point has the empty coordinate system. -/
theorem coordinateSystem_point : Nonempty (Algebra.CoordinateSystem ℚ ℚ 0) :=
  ⟨{ coord := Fin.elim0
     vectorField := Fin.elim0
     vectorField_coord := fun i ↦ Fin.elim0 i
     eq_sum := fun D ↦ by
       ext a
       simpa using D.map_algebraMap a }⟩

/-- On the affine line a section of the cotangent sheaf is determined by its value on `d/dX`. -/
theorem cotangentModule_ext_polynomial (φ ψ : Algebra.CotangentModule ℚ ℚ[X])
    (h : φ derivative' = ψ derivative') : φ = ψ := by
  have key : ∀ D : Derivation ℚ ℚ[X] ℚ[X], D = D X • derivative' := fun D ↦
    Polynomial.derivation_ext (by simp)
  refine LinearMap.ext fun D ↦ ?_
  rw [key D, map_smul, map_smul, h]

/-- A point has no nonzero vector fields. -/
theorem derivation_point_eq_zero (D : Derivation ℚ ℚ ℚ) (a : ℚ) : D a = 0 := by
  simpa using D.map_algebraMap a

/-- The cotangent sheaf of a point is zero. -/
theorem subsingleton_cotangentModule_point : Subsingleton (Algebra.CotangentModule ℚ ℚ) := by
  have : Subsingleton (Derivation ℚ ℚ ℚ) :=
    ⟨fun D₁ D₂ ↦ Derivation.ext fun a ↦ by
      rw [derivation_point_eq_zero, derivation_point_eq_zero]⟩
  exact ⟨fun φ ψ ↦ LinearMap.ext fun D ↦ by rw [Subsingleton.elim D 0, map_zero, map_zero]⟩

/-- The tangent bundle of a point is the point: its projection is an isomorphism. -/
theorem isIso_tangentBundle_proj_point : IsIso (tangentBundle.proj ℚ ℚ) := by
  have : Subsingleton Ω[ℚ⁄ℚ] :=
    KaehlerDifferential.subsingleton_of_surjective (R := ℚ) (S := ℚ) fun x ↦ ⟨x, rfl⟩
  have hb : Function.Bijective (algebraMap ℚ (SymmetricAlgebra ℚ Ω[ℚ⁄ℚ])) := by
    refine ⟨(SymmetricAlgebra.algebraMap_leftInverse Ω[ℚ⁄ℚ]).injective, fun a ↦ ?_⟩
    induction a using SymmetricAlgebra.induction with
    | algebraMap r => exact ⟨r, rfl⟩
    | ι x => exact ⟨0, by rw [Subsingleton.elim x 0, map_zero, map_zero]⟩
    | mul a b h₁ h₂ =>
      obtain ⟨r, rfl⟩ := h₁; obtain ⟨s, rfl⟩ := h₂; exact ⟨r * s, map_mul _ _ _⟩
    | add a b h₁ h₂ =>
      obtain ⟨r, rfl⟩ := h₁; obtain ⟨s, rfl⟩ := h₂; exact ⟨r + s, map_add _ _ _⟩
  have : IsIso (Spec.map (RingEquiv.ofBijective _ hb).toCommRingCatIso.hom) := inferInstance
  unfold tangentBundle.proj
  exact this

/-- The zero section of the tangent bundle is a section of the projection. -/
theorem tangentBundle_zeroSection_proj (A : Type) [CommRing A] [Algebra ℚ A] :
    tangentBundle.zeroSection ℚ A ≫ tangentBundle.proj ℚ A = 𝟙 _ := by
  unfold tangentBundle.zeroSection tangentBundle.proj tangentBundle
  rw [← Spec.map_comp, ← Spec.map_id]
  congr 1
  ext a
  simp

/-- The cotangent bundle of a point is the point: its projection is an isomorphism. -/
theorem isIso_cotangentBundle_proj_point : IsIso (cotangentBundle.proj ℚ ℚ) := by
  have : Subsingleton (Derivation ℚ ℚ ℚ) :=
    ⟨fun D₁ D₂ ↦ Derivation.ext fun a ↦ by
      rw [derivation_point_eq_zero, derivation_point_eq_zero]⟩
  have hb : Function.Bijective (algebraMap ℚ (SymmetricAlgebra ℚ (Derivation ℚ ℚ ℚ))) := by
    refine ⟨(SymmetricAlgebra.algebraMap_leftInverse (Derivation ℚ ℚ ℚ)).injective, fun a ↦ ?_⟩
    induction a using SymmetricAlgebra.induction with
    | algebraMap r => exact ⟨r, rfl⟩
    | ι x => exact ⟨0, by rw [Subsingleton.elim x 0, map_zero, map_zero]⟩
    | mul a b h₁ h₂ =>
      obtain ⟨r, rfl⟩ := h₁; obtain ⟨s, rfl⟩ := h₂; exact ⟨r * s, map_mul _ _ _⟩
    | add a b h₁ h₂ =>
      obtain ⟨r, rfl⟩ := h₁; obtain ⟨s, rfl⟩ := h₂; exact ⟨r + s, map_add _ _ _⟩
  have : IsIso (Spec.map (RingEquiv.ofBijective _ hb).toCommRingCatIso.hom) := inferInstance
  unfold cotangentBundle.proj
  exact this

/-- The zero section of the cotangent bundle is a section of the projection. -/
theorem cotangentBundle_zeroSection_proj (A : Type) [CommRing A] [Algebra ℚ A] :
    cotangentBundle.zeroSection ℚ A ≫ cotangentBundle.proj ℚ A = 𝟙 _ := by
  unfold cotangentBundle.zeroSection cotangentBundle.proj cotangentBundle
  rw [← Spec.map_comp, ← Spec.map_id]
  congr 1
  ext a
  simp

/-- The tangent bundle of the affine line is not the line: its projection is not an isomorphism,
since `dX ≠ 0` in `Ω_{ℚ[X]/ℚ}` (it pairs to `1` with `d/dX`). -/
theorem not_isIso_tangentBundle_proj_polynomial : ¬ IsIso (tangentBundle.proj ℚ ℚ[X]) := by
  rintro ⟨i, hi, -⟩
  obtain ⟨g, rfl⟩ := Spec.map_surjective i
  have hgf : g ≫ CommRingCat.ofHom (algebraMap ℚ[X] (SymmetricAlgebra ℚ[X] Ω[ℚ[X]⁄ℚ])) =
      𝟙 _ := by
    rw [← Spec.map_eq_id, Spec.map_comp]
    exact hi
  set ω := SymmetricAlgebra.ι ℚ[X] Ω[ℚ[X]⁄ℚ] (KaehlerDifferential.D ℚ ℚ[X] X)
  have hω : algebraMap ℚ[X] _ (g.hom ω) = ω := congr(($hgf).hom ω)
  have ha : g.hom ω = 0 := by
    have := congrArg SymmetricAlgebra.algebraMapInv hω
    rwa [SymmetricAlgebra.algebraMapInv_ι, AlgHom.commutes, Algebra.algebraMap_self,
      RingHom.id_apply] at this
  rw [ha, map_zero] at hω
  have := congrArg (SymmetricAlgebra.lift
    (Derivation.liftKaehlerDifferential (derivative' : Derivation ℚ ℚ[X] ℚ[X]))) hω
  simp [ω, SymmetricAlgebra.lift_ι_apply] at this

/-- The zero section is the zero section: its ring map `Sym_A(Ω_{A/ℚ}) → A` kills every
differential `ω ∈ Ω_{A/ℚ}`, i.e. it sends `x` to `(x, 0)`. -/
theorem tangentBundle_zeroSection_ι (A : Type) [CommRing A] [Algebra ℚ A] (ω : Ω[A⁄ℚ]) :
    (Spec.preimage (tangentBundle.zeroSection ℚ A)).hom (SymmetricAlgebra.ι A _ ω) = 0 := by
  unfold tangentBundle.zeroSection
  rw [Spec.preimage_map]
  exact SymmetricAlgebra.algebraMapInv_ι ω

/-- Evaluation of a vector field on the affine line at the coordinate `X`. -/
def evalX : Derivation ℚ ℚ[X] ℚ[X] →ₗ[ℚ[X]] ℚ[X] where
  toFun D := D X
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- The cotangent bundle of the affine line is not the line: its projection is not an
isomorphism, since `d/dX ≠ 0` in `Der_ℚ ℚ[X]`. -/
theorem not_isIso_cotangentBundle_proj_polynomial :
    ¬ IsIso (cotangentBundle.proj ℚ ℚ[X]) := by
  rintro ⟨i, hi, -⟩
  obtain ⟨g, rfl⟩ := Spec.map_surjective i
  have hgf : g ≫ CommRingCat.ofHom
      (algebraMap ℚ[X] (SymmetricAlgebra ℚ[X] (Derivation ℚ ℚ[X] ℚ[X]))) = 𝟙 _ := by
    rw [← Spec.map_eq_id, Spec.map_comp]
    exact hi
  set ω := SymmetricAlgebra.ι ℚ[X] (Derivation ℚ ℚ[X] ℚ[X]) derivative'
  have hω : algebraMap ℚ[X] _ (g.hom ω) = ω := congr(($hgf).hom ω)
  have ha : g.hom ω = 0 := by
    have := congrArg SymmetricAlgebra.algebraMapInv hω
    rwa [SymmetricAlgebra.algebraMapInv_ι, AlgHom.commutes, Algebra.algebraMap_self,
      RingHom.id_apply] at this
  rw [ha, map_zero] at hω
  have := congrArg (SymmetricAlgebra.lift evalX) hω
  simp [ω, SymmetricAlgebra.lift_ι_apply, evalX] at this

/-- The zero section is the zero section: its ring map `Sym_A(Der_ℚ A) → A` kills every vector
field `ξ`, i.e. it sends `x` to `(x, 0)`. -/
theorem cotangentBundle_zeroSection_ι (A : Type) [CommRing A] [Algebra ℚ A]
    (ξ : Derivation ℚ A A) :
    (Spec.preimage (cotangentBundle.zeroSection ℚ A)).hom (SymmetricAlgebra.ι A _ ξ) = 0 := by
  unfold cotangentBundle.zeroSection
  rw [Spec.preimage_map]
  exact SymmetricAlgebra.algebraMapInv_ι ξ

/-- The top form `X dX` on the affine line, as the alternating form `η ↦ X η(X)`. -/
def xdx : Derivation ℚ ℚ[X] ℚ[X] [⋀^Fin 1]→ₗ[ℚ[X]] ℚ[X] :=
  AlternatingMap.ofSubsingleton (R := ℚ[X]) (M := Derivation ℚ ℚ[X] ℚ[X]) (N := ℚ[X])
    (i := (0 : Fin 1))
    { toFun := fun η ↦ X * η X
      map_add' := fun η₁ η₂ ↦ by rw [Derivation.add_apply, mul_add]
      map_smul' := fun a η ↦ by
        rw [Derivation.smul_apply, smul_eq_mul, RingHom.id_apply, smul_eq_mul, mul_left_comm] }

/-- `L_{d/dX}(X dX) = dX`, tested on `η = X d/dX`: the value is `X`. -/
theorem lieDerivative_xdx :
    (derivative' : Derivation ℚ ℚ[X] ℚ[X]).lieDerivative xdx
      ![(X : ℚ[X]) • (derivative' : Derivation ℚ ℚ[X] ℚ[X])] = X := by
  simp [Derivation.lieDerivative, xdx, Derivation.commutator_apply]

/-- On functions (`n = 0`) the Lie derivative is the vector field itself: `L_ξ f = ξ(f)`. -/
theorem lieDerivative_zero_forms (ξ : Derivation ℚ ℚ[X] ℚ[X]) (f : ℚ[X]) :
    ξ.lieDerivative (AlternatingMap.constOfIsEmpty (R := ℚ[X])
      (M := Derivation ℚ ℚ[X] ℚ[X]) (ι := Fin 0) f) ![] = ξ f := by
  simp [Derivation.lieDerivative]

end TangentSheafSanity
