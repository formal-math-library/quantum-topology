import Canon.AlgebraicGeometry.Group.Algebraic.AntiAffine
import Mathlib.Algebra.Category.ModuleCat.Sheaf.Generators
import Mathlib.AlgebraicGeometry.Group.Affine
import Mathlib.RingTheory.HopfAlgebra.MonoidAlgebra

universe u

open CategoryTheory Limits MonoidalCategory Opposite LaurentPolynomial

namespace AlgebraicGeometry.GroupScheme

variable {k : Type u} [Field k]

variable (k) in
/-- The multiplicative group `𝔾_m = Spec k[T, T⁻¹]` over `k`, with the group structure from the
Hopf algebra `k[T, T⁻¹]`. -/
noncomputable abbrev multiplicativeGroup : Over (Spec (.of k)) :=
  (Spec (.of (LaurentPolynomial k))).asOver (Spec (.of k))

/-- Degenerate case: the trivial group `Spec k` is anti-affine, since `Γ(Spec k, 𝒪) = k`.
Catalogue: nt-def-anti-affine-algebraic-group. -/
theorem isAntiAffine_tensorUnit : IsAntiAffine (𝟙_ (Over (Spec (.of k)))) := by
  refine ⟨?_, ?_, ?_⟩
  · show IsIso (Scheme.Hom.appTop (𝟙 (Spec (.of k))))
    rw [Scheme.Hom.id_appTop]
    infer_instance
  · show LocallyOfFiniteType (𝟙 (Spec (.of k)))
    infer_instance
  · show QuasiCompact (𝟙 (Spec (.of k)))
    infer_instance

/-- Non-instance: the multiplicative group `𝔾_m` is not anti-affine, since its ring of global
functions `k[T, T⁻¹]` contains the non-constant function `T`.
Catalogue: nt-def-anti-affine-algebraic-group. -/
theorem not_isAntiAffine_multiplicativeGroup : ¬ IsAntiAffine (multiplicativeGroup k) := by
  rintro ⟨h, -, -⟩
  have hf : IsIso (CommRingCat.ofHom (algebraMap k (LaurentPolynomial k))) := by
    have e := Scheme.ΓSpecIso_naturality (CommRingCat.ofHom (algebraMap k (LaurentPolynomial k)))
    rw [← Iso.inv_comp_eq] at e
    rw [← e]
    have : IsIso (Spec.map (CommRingCat.ofHom (algebraMap k (LaurentPolynomial k)))).appTop := h
    infer_instance
  have key := congrArg (fun φ ↦ φ.hom (T 1 : LaurentPolynomial k))
    (IsIso.inv_hom_id (CommRingCat.ofHom (algebraMap k (LaurentPolynomial k))))
  simp only [CommRingCat.hom_comp, CommRingCat.hom_ofHom, CommRingCat.hom_id, RingHom.comp_apply,
    RingHom.id_apply] at key
  rw [← C_eq_algebraMap] at key
  generalize (CommRingCat.Hom.hom (inv (CommRingCat.ofHom (algebraMap k (LaurentPolynomial k)))))
    (T 1) = c at key
  have hC : (C c : LaurentPolynomial k) = C c * T 0 := by rw [T_zero, mul_one]
  have hT : (T 1 : LaurentPolynomial k) = C 1 * T 1 := by rw [map_one, one_mul]
  rw [hC, hT] at key
  have := congrArg (fun p ↦ (trunc p).coeff 1) key
  dsimp only at this
  rw [trunc_C_mul_T, trunc_C_mul_T] at this
  simp at this

end AlgebraicGeometry.GroupScheme

namespace AlgebraicGeometry.Scheme.Modules

/-- The global section `1` of `𝒪_X`, the image of `𝟙 : 𝒪_X ⟶ 𝒪_X` under
`Hom(𝒪_X, M) ≃ Γ(X, M)`. -/
noncomputable def unitSection (X : Scheme.{u}) :
    SheafOfModules.sections (R := X.ringCatSheaf) (SheafOfModules.unit X.ringCatSheaf) :=
  (SheafOfModules.unit X.ringCatSheaf).unitHomEquiv (𝟙 _)

/-- The single section `1` generates `𝒪_X`, on any scheme `X`.
Catalogue: nt-def-globally-generated-line-bundle. -/
theorem isGeneratedBy_unitSection (X : Scheme.{u}) :
    IsGeneratedBy (X := X) (SheafOfModules.unit X.ringCatSheaf)
      (fun _ : PUnit.{u + 1} ↦ unitSection X) := by
  have h : SheafOfModules.ιFree (R := X.ringCatSheaf) PUnit.unit ≫
      (SheafOfModules.freeHomEquiv _).symm (fun _ : PUnit.{u + 1} ↦ unitSection X) = 𝟙 _ := by
    apply (SheafOfModules.unitHomEquiv _).injective
    exact congrFun ((SheafOfModules.freeHomEquiv _).apply_symm_apply
      (fun _ : PUnit.{u + 1} ↦ unitSection X)) PUnit.unit
  exact epi_of_epi_fac h

/-- Non-instance: on the nonempty scheme `Spec k` the empty family of sections does not generate
`𝒪_{Spec k}` (all sections vanish at the point).
Catalogue: nt-def-globally-generated-line-bundle. -/
theorem not_isGeneratedBy_empty (k : Type u) [Field k] :
    ¬ IsGeneratedBy (X := Spec (.of k)) (SheafOfModules.unit (Spec (.of k)).ringCatSheaf)
      (PEmpty.elim : PEmpty.{u + 1} → _) := by
  intro h
  have h0 : 𝟙 (SheafOfModules.unit (Spec (.of k)).ringCatSheaf) = 0 := by
    apply h.left_cancellation
    apply Cofan.IsColimit.hom_ext (SheafOfModules.isColimitFreeCofan PEmpty)
    intro i
    exact i.elim
  have h1 := congrArg (fun φ : SheafOfModules.unit (Spec (.of k)).ringCatSheaf ⟶
      SheafOfModules.unit (Spec (.of k)).ringCatSheaf ↦
        (φ.val.app (op ⊤)).hom (1 : (Spec (.of k)).ringCatSheaf.obj.obj (op ⊤))) h0
  simp at h1
  have : Nontrivial Γ(Spec (.of k), ⊤) :=
    (Scheme.ΓSpecIso (.of k)).commRingCatIsoToRingEquiv.toEquiv.nontrivial
  exact one_ne_zero (α := Γ(Spec (.of k), ⊤)) h1

/-- The structure sheaf `𝒪_X` is globally generated, on any scheme `X`.
Catalogue: nt-def-globally-generated-line-bundle. -/
theorem isGloballyGenerated_unit (X : Scheme.{u}) :
    IsGloballyGenerated (X := X) (SheafOfModules.unit X.ringCatSheaf) :=
  ⟨PUnit, fun _ ↦ unitSection X, isGeneratedBy_unitSection X⟩

/-- Agreement: `L` is globally generated iff Mathlib's type `SheafOfModules.GeneratingSections L`
of generating families of global sections is nonempty.
Catalogue: nt-def-globally-generated-line-bundle. -/
theorem isGloballyGenerated_iff_nonempty_generatingSections {X : Scheme.{u}} (L : X.Modules) :
    IsGloballyGenerated L ↔
      Nonempty (SheafOfModules.GeneratingSections (R := X.ringCatSheaf) L) :=
  ⟨fun ⟨ι, s, h⟩ ↦ ⟨⟨ι, s, h⟩⟩, fun ⟨σ⟩ ↦ ⟨σ.I, σ.s, σ.epi⟩⟩

end AlgebraicGeometry.Scheme.Modules

