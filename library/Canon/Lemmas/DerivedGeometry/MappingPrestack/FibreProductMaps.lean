import Canon.Lemmas.DerivedGeometry.Postnikov.MappingSquare
import Canon.Lemmas.DerivedGeometry.QuasiSmooth.FibreProduct
import Mathlib.RingTheory.Flat.Basic

/-!
# Mapping spaces into a fibre product

Over a field the forms preserve kernels, so mapping spaces take the fibre product of two maps of
algebras to a pullback.

## Main results

* `DerivedGeometry.isPullback_mapsPostcomp_fibre`: the pullback.
-/

universe u

open CategoryTheory Limits Opposite Simplicial SimplicialCategory DirectSum TensorProduct
open CommDGAlgCat (fibreProduct fibreFst fibreSnd FibreCarrier fibreLift)

noncomputable section

namespace DerivedGeometry

/-- A bijective map of commutative dg algebras is an isomorphism. -/
theorem isIso_of_bijective_toAlgHom {k : Type u} [CommRing k] {A B : CommDGAlgCat.{u} k}
    (F : A ⟶ B) (hF : Function.Bijective F.hom.toAlgHom) : IsIso F := by
  let e := AlgEquiv.ofBijective F.hom.toAlgHom hF
  have he : ∀ b, F.hom.toAlgHom (e.symm b) = b := e.apply_symm_apply
  refine ⟨ObjectProperty.homMk
    { toAlgHom := e.symm.toAlgHom
      map_mem := fun {m x} hx ↦ by
        have h : (decompose A.obj.deg (e.symm x) m : A.obj.carrier) = e.symm x := hF.1 (by
          rw [CommDGAlgCat.map_decompose, he, decompose_of_mem_same _ hx])
        exact h ▸ (decompose A.obj.deg (e.symm x) m).2
      map_d := fun x ↦ hF.1 ((he _).trans
        ((congrArg B.obj.d (he x)).symm.trans (F.hom.map_d (e.symm x)).symm)) }, ?_, ?_⟩
  · exact ObjectProperty.hom_ext _ (DGAlgCat.Hom.ext (AlgHom.ext e.symm_apply_apply))
  · exact ObjectProperty.hom_ext _ (DGAlgCat.Hom.ext (AlgHom.ext he))

variable {k : Type u} [Field k] {X Y Z : CommDGAlgCat.{u} k} (f : X ⟶ Z) (g : Y ⟶ Z) {n : ℕ}

/-- The forms with values in a fibre product inject into the pairs of forms. -/
theorem eq_of_tensorFormsHom_fibre
    {a b : ((tensorForms (fibreProduct f g)).obj (op ⦋n⦌)).obj.carrier}
    (h₁ : ((tensorFormsHom (fibreFst f g)).app (op ⦋n⦌)).hom.toAlgHom a =
      ((tensorFormsHom (fibreFst f g)).app (op ⦋n⦌)).hom.toAlgHom b)
    (h₂ : ((tensorFormsHom (fibreSnd f g)).app (op ⦋n⦌)).hom.toAlgHom a =
      ((tensorFormsHom (fibreSnd f g)).app (op ⦋n⦌)).hom.toAlgHom b) : a = b := by
  let W := PolynomialForm k n
  let ι : (fibreProduct f g).obj.carrier →ₗ[k] X.obj.carrier × Y.obj.carrier :=
    (FibreCarrier f g).val.toLinearMap
  apply (formsCoefficients (fibreProduct f g) n).injective
  apply Module.Flat.rTensor_preserves_injective_linearMap (M := W) ι Subtype.val_injective
  have key : ∀ z : (X.obj.carrier × Y.obj.carrier) ⊗[k] W,
      LinearMap.rTensor W (LinearMap.inl k X.obj.carrier Y.obj.carrier)
          (LinearMap.rTensor W (LinearMap.fst k _ _) z) +
        LinearMap.rTensor W (LinearMap.inr k X.obj.carrier Y.obj.carrier)
          (LinearMap.rTensor W (LinearMap.snd k _ _) z) = z := fun z ↦ by
    rw [← LinearMap.comp_apply, ← LinearMap.rTensor_comp, ← LinearMap.comp_apply,
      ← LinearMap.rTensor_comp, ← LinearMap.add_apply, ← LinearMap.rTensor_add,
      show LinearMap.inl k X.obj.carrier Y.obj.carrier ∘ₗ LinearMap.fst k _ _ +
          LinearMap.inr k X.obj.carrier Y.obj.carrier ∘ₗ LinearMap.snd k _ _ = LinearMap.id from
        LinearMap.ext fun z ↦ by simp,
      LinearMap.rTensor_id, LinearMap.id_apply]
  rw [← key (LinearMap.rTensor W ι _), ← key (LinearMap.rTensor W ι (formsCoefficients _ n b))]
  simp only [← LinearMap.comp_apply, ← LinearMap.rTensor_comp]
  have e₁ := congrArg (formsCoefficients X n) h₁
  have e₂ := congrArg (formsCoefficients Y n) h₂
  rw [formsCoefficients_tensorFormsHom, formsCoefficients_tensorFormsHom] at e₁ e₂
  exact congrArg₂ (· + ·)
    ((LinearMap.rTensor_comp_apply W _ _ _).trans ((congrArg _ e₁).trans
      (LinearMap.rTensor_comp_apply W _ _ _).symm))
    ((LinearMap.rTensor_comp_apply W _ _ _).trans ((congrArg _ e₂).trans
      (LinearMap.rTensor_comp_apply W _ _ _).symm))

/-- Compatible forms come from forms with values in the fibre product. -/
theorem exists_tensorFormsHom_fibre_eq {c : ((tensorForms X).obj (op ⦋n⦌)).obj.carrier}
    {q : ((tensorForms Y).obj (op ⦋n⦌)).obj.carrier}
    (h : ((tensorFormsHom f).app (op ⦋n⦌)).hom.toAlgHom c =
      ((tensorFormsHom g).app (op ⦋n⦌)).hom.toAlgHom q) :
    ∃ a, ((tensorFormsHom (fibreFst f g)).app (op ⦋n⦌)).hom.toAlgHom a = c ∧
      ((tensorFormsHom (fibreSnd f g)).app (op ⦋n⦌)).hom.toAlgHom a = q := by
  let W := PolynomialForm k n
  let ι : (fibreProduct f g).obj.carrier →ₗ[k] X.obj.carrier × Y.obj.carrier :=
    (FibreCarrier f g).val.toLinearMap
  let δ : X.obj.carrier × Y.obj.carrier →ₗ[k] Z.obj.carrier :=
    f.hom.toAlgHom.toLinearMap ∘ₗ LinearMap.fst k _ _ -
      g.hom.toAlgHom.toLinearMap ∘ₗ LinearMap.snd k _ _
  have hex : Function.Exact ι δ := fun z ↦ by
    constructor
    · exact fun hz ↦ ⟨⟨z, sub_eq_zero.1 hz⟩, rfl⟩
    · rintro ⟨p, rfl⟩
      exact sub_eq_zero.2 p.2
  let w := LinearMap.rTensor W (LinearMap.inl k X.obj.carrier Y.obj.carrier)
      (formsCoefficients X n c) +
    LinearMap.rTensor W (LinearMap.inr k X.obj.carrier Y.obj.carrier) (formsCoefficients Y n q)
  have hw : LinearMap.rTensor W δ w = 0 := by
    have h' := congrArg (formsCoefficients Z n) h
    rw [formsCoefficients_tensorFormsHom, formsCoefficients_tensorFormsHom] at h'
    rw [map_add, ← LinearMap.comp_apply, ← LinearMap.rTensor_comp, ← LinearMap.comp_apply,
      ← LinearMap.rTensor_comp,
      show δ ∘ₗ LinearMap.inl k X.obj.carrier Y.obj.carrier = f.hom.toAlgHom.toLinearMap from
        LinearMap.ext fun z ↦ by simp [δ],
      show δ ∘ₗ LinearMap.inr k X.obj.carrier Y.obj.carrier = -g.hom.toAlgHom.toLinearMap from
        LinearMap.ext fun z ↦ by simp [δ],
      LinearMap.rTensor_neg, LinearMap.neg_apply, h', add_neg_cancel]
  obtain ⟨a, ha⟩ := (Module.Flat.rTensor_exact (M := W) hex w).1 hw
  obtain ⟨a, rfl⟩ := (formsCoefficients (fibreProduct f g) n).surjective a
  refine ⟨a, (formsCoefficients X n).injective ?_, (formsCoefficients Y n).injective ?_⟩
  · rw [formsCoefficients_tensorFormsHom]
    refine ((LinearMap.rTensor_comp_apply W (LinearMap.fst k _ _) ι _).trans ?_ :)
    rw [ha, map_add, ← LinearMap.comp_apply, ← LinearMap.rTensor_comp, ← LinearMap.comp_apply,
      ← LinearMap.rTensor_comp, LinearMap.fst_comp_inl, LinearMap.fst_comp_inr,
      LinearMap.rTensor_id, LinearMap.rTensor_zero, LinearMap.id_apply, LinearMap.zero_apply,
      add_zero]
  · rw [formsCoefficients_tensorFormsHom]
    refine ((LinearMap.rTensor_comp_apply W (LinearMap.snd k _ _) ι _).trans ?_ :)
    rw [ha, map_add, ← LinearMap.comp_apply, ← LinearMap.rTensor_comp, ← LinearMap.comp_apply,
      ← LinearMap.rTensor_comp, LinearMap.snd_comp_inl, LinearMap.snd_comp_inr,
      LinearMap.rTensor_id, LinearMap.rTensor_zero, LinearMap.id_apply, LinearMap.zero_apply,
      zero_add]

variable {R : CommDGAlgCat.{u} k}

/-- **Mapping spaces take fibre products to pullbacks.** -/
theorem isPullback_mapsPostcomp_fibre :
    IsPullback (mapsPostcomp R (fibreFst f g)) (mapsPostcomp R (fibreSnd f g))
      (mapsPostcomp R f) (mapsPostcomp R g) := by
  have hfg : fibreFst f g ≫ f = fibreSnd f g ≫ g :=
    ObjectProperty.hom_ext _ (DGAlgCat.Hom.ext (AlgHom.ext fun p ↦ p.2))
  have w : mapsPostcomp R (fibreFst f g) ≫ mapsPostcomp R f =
      mapsPostcomp R (fibreSnd f g) ≫ mapsPostcomp R g := by
    rw [← mapsPostcomp_comp, ← mapsPostcomp_comp, hfg]
  refine IsPullback.of_forall_isPullback_app fun d ↦ ?_
  obtain ⟨⟨n⟩⟩ := d
  rw [Types.isPullback_iff]
  refine ⟨congrArg (fun t ↦ NatTrans.app t (op ⦋n⦌)) w, fun x y hxy ↦ ?_, fun c q hcq ↦ ?_⟩
  · apply (mapsUnderFormsEquiv R (fibreProduct f g) (op ⦋n⦌)).injective
    have h₁ := congrArg (mapsUnderFormsEquiv R X (op ⦋n⦌)) hxy.1
    have h₂ := congrArg (mapsUnderFormsEquiv R Y (op ⦋n⦌)) hxy.2
    rw [mapsUnderFormsEquiv_postcomp, mapsUnderFormsEquiv_postcomp] at h₁ h₂
    exact ObjectProperty.hom_ext _ (DGAlgCat.Hom.ext (AlgHom.ext fun r ↦
      eq_of_tensorFormsHom_fibre f g
        (congrArg (fun φ : R ⟶ (tensorForms X).obj (op ⦋n⦌) ↦ φ.hom.toAlgHom r) h₁)
        (congrArg (fun φ : R ⟶ (tensorForms Y).obj (op ⦋n⦌) ↦ φ.hom.toAlgHom r) h₂)))
  · have h := congrArg (mapsUnderFormsEquiv R Z (op ⦋n⦌)) hcq
    rw [mapsUnderFormsEquiv_postcomp, mapsUnderFormsEquiv_postcomp] at h
    let c' := mapsUnderFormsEquiv R X (op ⦋n⦌) c
    let q' := mapsUnderFormsEquiv R Y (op ⦋n⦌) q
    let p := fibreLift (f := (tensorFormsHom f).app (op ⦋n⦌))
      (g := (tensorFormsHom g).app (op ⦋n⦌)) c' q' h
    let F := fibreLift (f := (tensorFormsHom f).app (op ⦋n⦌))
      (g := (tensorFormsHom g).app (op ⦋n⦌)) ((tensorFormsHom (fibreFst f g)).app (op ⦋n⦌))
      ((tensorFormsHom (fibreSnd f g)).app (op ⦋n⦌)) (by
        rw [← NatTrans.comp_app, ← NatTrans.comp_app, ← tensorFormsHom_comp,
          ← tensorFormsHom_comp, hfg])
    have hF : Function.Bijective F.hom.toAlgHom := by
      refine ⟨fun a b e ↦ eq_of_tensorFormsHom_fibre f g
        (congrArg (fibreFst _ _).hom.toAlgHom e) (congrArg (fibreSnd _ _).hom.toAlgHom e),
        fun z ↦ ?_⟩
      obtain ⟨a, ha₁, ha₂⟩ := exists_tensorFormsHom_fibre_eq f g z.2
      exact ⟨a, CommDGAlgCat.fibre_ext ha₁ ha₂⟩
    have := isIso_of_bijective_toAlgHom F hF
    refine ⟨(mapsUnderFormsEquiv R (fibreProduct f g) (op ⦋n⦌)).symm (p ≫ inv F), ?_, ?_⟩
    · apply (mapsUnderFormsEquiv R X (op ⦋n⦌)).injective
      rw [mapsUnderFormsEquiv_postcomp, Equiv.apply_symm_apply, Category.assoc]
      have e : F ≫ fibreFst _ _ = (tensorFormsHom (fibreFst f g)).app (op ⦋n⦌) := rfl
      rw [← e, IsIso.inv_hom_id_assoc]
      rfl
    · apply (mapsUnderFormsEquiv R Y (op ⦋n⦌)).injective
      rw [mapsUnderFormsEquiv_postcomp, Equiv.apply_symm_apply, Category.assoc]
      have e : F ≫ fibreSnd _ _ = (tensorFormsHom (fibreSnd f g)).app (op ⦋n⦌) := rfl
      rw [← e, IsIso.inv_hom_id_assoc]
      rfl

end DerivedGeometry

end
