import Canon.Lemmas.DerivedGeometry.AnimatedDG.ResolutionComparison
import Canon.Lemmas.DerivedGeometry.Postnikov.MappingFibration
import Canon.Lemmas.DerivedGeometry.Postnikov.SquareZeroSquare

/-!
# Mapping spaces take square-zero squares to homotopy pullbacks

For square-zero ideals of a commutative dg algebra `A` over a `ℚ`-algebra and a semifree `R`, the
square of mapping spaces out of `R` is a pullback of simplicial sets along a Kan fibration, and
`C → A ⧸ I` induces a trivial fibration: the maps `R → A` are the homotopy fibre product of the
maps into `A ⧸ I` and into `A ⧸ J` over those into `E`.

* `DerivedGeometry.mapsPostcomp_comp`: functoriality of the maps of mapping spaces.
* `DerivedGeometry.SquareZeroIdeals.isPullback_mapsPostcomp`: the pullback.
* `DerivedGeometry.SquareZeroIdeals.fibration_toBase`: the fibration.
* `DerivedGeometry.SquareZeroIdeals.hasLiftingProperty_toQuot`: the trivial fibration.
-/

universe u

open CategoryTheory Limits Opposite Simplicial SimplicialCategory DirectSum TensorProduct
open HomotopicalAlgebra SSet.modelCategoryQuillen

namespace DerivedGeometry

variable {k : Type u} [CommRing k] {R : CommDGAlgCat.{u} k}

/-- The maps of mapping spaces compose. -/
theorem mapsPostcomp_comp {S T U : CommDGAlgCat.{u} k} (f : S ⟶ T) (g : T ⟶ U) :
    mapsPostcomp R (f ≫ g) = mapsPostcomp R f ≫ mapsPostcomp R g := by
  refine NatTrans.ext (funext fun d => ?_)
  apply ConcreteCategory.hom_ext
  intro φ
  apply (mapsUnderFormsEquiv R U d).injective
  show _ = mapsUnderFormsEquiv R U d ((mapsPostcomp R g).app d ((mapsPostcomp R f).app d φ))
  rw [mapsUnderFormsEquiv_postcomp, mapsUnderFormsEquiv_postcomp, mapsUnderFormsEquiv_postcomp,
    tensorFormsHom_comp, NatTrans.comp_app, Category.assoc]

namespace SquareZeroIdeals

open DGQuotient

variable {A : CommDGAlgCat.{u} k} (S : SquareZeroIdeals A) {n : ℕ}

/-- The kernel of `C → A ⧸ I` is acyclic, also for elements of mixed degree. -/
theorem exists_toQuot_primitive' {a : S.cover.obj.carrier} (ha : S.toQuot.hom.toAlgHom a = 0)
    (hda : S.cover.obj.d a = 0) :
    ∃ b, S.toQuot.hom.toAlgHom b = 0 ∧ S.cover.obj.d b = a := by
  classical
  have h : ∀ i, ∃ b, S.toQuot.hom.toAlgHom b = 0 ∧
      S.cover.obj.d b = (decompose S.cover.obj.deg a i : S.cover.obj.carrier) := fun i => by
    obtain ⟨b, -, hb₀, hb⟩ := S.exists_toQuot_primitive (decompose S.cover.obj.deg a i).2
      (by rw [CommDGAlgCat.map_decompose, ha, decompose_zero]; rfl)
      (by rw [CommDGAlgCat.d_decompose, hda, decompose_zero]; rfl)
    exact ⟨b, hb₀, hb⟩
  choose b hb₀ hb using h
  refine ⟨∑ i ∈ (decompose S.cover.obj.deg a).support, b i, ?_, ?_⟩
  · rw [map_sum]
    exact Finset.sum_eq_zero fun i _ => hb₀ i
  · rw [map_sum]
    exact (Finset.sum_congr rfl fun i _ => hb i).trans (sum_support_decompose S.cover.obj.deg a)

/-- An element of `A ⊗ Ω` is determined by its image in `C ⊗ Ω`. -/
theorem tensorFormsHom_incl_injective :
    Function.Injective ((tensorFormsHom S.incl).app (op ⦋n⦌)).hom.toAlgHom := by
  intro x y h
  apply (formsCoefficients A n).injective
  have h' := congrArg (fun z => LinearMap.rTensor (PolynomialForm k n) S.fstLinear
    (formsCoefficients S.cover n z)) h
  simp only [formsCoefficients_tensorFormsHom, ← LinearMap.comp_apply, ← LinearMap.rTensor_comp] at h'
  have e : S.fstLinear ∘ₗ S.incl.hom.toAlgHom.toLinearMap = LinearMap.id :=
    LinearMap.ext S.fstLinear_incl
  rwa [e, LinearMap.rTensor_id] at h'

/-- Compatible elements of `C ⊗ Ω` and `(A ⧸ J) ⊗ Ω` come from `A ⊗ Ω`. -/
theorem exists_tensorFormsHom_eq {c : ((tensorForms S.cover).obj (op ⦋n⦌)).obj.carrier}
    {q : ((tensorForms (commQuotient S.isDGIdeal_ann)).obj (op ⦋n⦌)).obj.carrier}
    (h : ((tensorFormsHom S.toBase).app (op ⦋n⦌)).hom.toAlgHom c =
      ((tensorFormsHom S.bottom).app (op ⦋n⦌)).hom.toAlgHom q) :
    ∃ a, ((tensorFormsHom S.incl).app (op ⦋n⦌)).hom.toAlgHom a = c ∧
      ((tensorFormsHom (commQuotientMap S.isDGIdeal_ann)).app (op ⦋n⦌)).hom.toAlgHom a = q := by
  let W := PolynomialForm k n
  obtain ⟨a, ha⟩ := (formsCoefficients A n).surjective
    (LinearMap.rTensor W S.fstLinear (formsCoefficients S.cover n c))
  have hc : ((tensorFormsHom S.incl).app (op ⦋n⦌)).hom.toAlgHom a = c := by
    apply (formsCoefficients S.cover n).injective
    rw [formsCoefficients_tensorFormsHom, ha]
    have hsum : LinearMap.rTensor W S.incl.hom.toAlgHom.toLinearMap ∘ₗ
          LinearMap.rTensor W S.fstLinear +
        LinearMap.rTensor W S.sndSection ∘ₗ
          LinearMap.rTensor W S.toBase.hom.toAlgHom.toLinearMap = LinearMap.id := by
      rw [← LinearMap.rTensor_comp, ← LinearMap.rTensor_comp, ← LinearMap.rTensor_add,
        ← LinearMap.rTensor_id]
      congr 1
      exact LinearMap.ext S.incl_fstLinear_add_sndSection
    have hzero : LinearMap.rTensor W S.sndSection
        (LinearMap.rTensor W S.toBase.hom.toAlgHom.toLinearMap
          (formsCoefficients S.cover n c)) = 0 := by
      rw [← formsCoefficients_tensorFormsHom, h, formsCoefficients_tensorFormsHom,
        ← LinearMap.comp_apply, ← LinearMap.rTensor_comp,
        show S.sndSection ∘ₗ S.bottom.hom.toAlgHom.toLinearMap = 0 from
          LinearMap.ext S.sndSection_bottom, LinearMap.rTensor_zero, LinearMap.zero_apply]
    have e := LinearMap.congr_fun hsum (formsCoefficients S.cover n c)
    rw [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.comp_apply, hzero, add_zero] at e
    exact e
  refine ⟨a, hc, ?_⟩
  have h₁ : ((tensorFormsHom S.baseRetraction).app (op ⦋n⦌)).hom.toAlgHom
      (((tensorFormsHom S.bottom).app (op ⦋n⦌)).hom.toAlgHom q) = q := by
    apply (formsCoefficients _ n).injective
    rw [formsCoefficients_tensorFormsHom, formsCoefficients_tensorFormsHom, ← LinearMap.comp_apply,
      ← LinearMap.rTensor_comp]
    have e : S.baseRetraction.hom.toAlgHom.toLinearMap ∘ₗ S.bottom.hom.toAlgHom.toLinearMap =
        LinearMap.id := LinearMap.ext fun x =>
      congrArg (fun f : commQuotient S.isDGIdeal_ann ⟶ _ => f.hom.toAlgHom x)
        S.bottom_baseRetraction
    rw [e, LinearMap.rTensor_id, LinearMap.id_apply]
  rw [← h₁, ← h, ← hc]
  apply (formsCoefficients _ n).injective
  rw [formsCoefficients_tensorFormsHom, formsCoefficients_tensorFormsHom, formsCoefficients_tensorFormsHom,
    formsCoefficients_tensorFormsHom, ← LinearMap.comp_apply, ← LinearMap.comp_apply,
    ← LinearMap.rTensor_comp, ← LinearMap.rTensor_comp]
  congr 2

/-- The square of mapping spaces out of any algebra is a pullback. -/
theorem isPullback_mapsPostcomp :
    IsPullback (mapsPostcomp R S.incl) (mapsPostcomp R (commQuotientMap S.isDGIdeal_ann))
      (mapsPostcomp R S.toBase) (mapsPostcomp R S.bottom) := by
  have w : mapsPostcomp R S.incl ≫ mapsPostcomp R S.toBase =
      mapsPostcomp R (commQuotientMap S.isDGIdeal_ann) ≫ mapsPostcomp R S.bottom := by
    rw [← mapsPostcomp_comp, ← mapsPostcomp_comp, S.incl_toBase]
  refine IsPullback.of_forall_isPullback_app fun d => ?_
  obtain ⟨⟨n⟩⟩ := d
  rw [Types.isPullback_iff]
  refine ⟨congrArg (fun t => NatTrans.app t (op ⦋n⦌)) w, fun x y hxy => ?_, fun c q hcq => ?_⟩
  · apply (mapsUnderFormsEquiv R A (op ⦋n⦌)).injective
    have h := congrArg (mapsUnderFormsEquiv R S.cover (op ⦋n⦌)) hxy.1
    rw [mapsUnderFormsEquiv_postcomp, mapsUnderFormsEquiv_postcomp] at h
    exact ObjectProperty.hom_ext _ (DGAlgCat.Hom.ext (AlgHom.ext fun r =>
      S.tensorFormsHom_incl_injective
        (congrArg (fun f : R ⟶ (tensorForms S.cover).obj (op ⦋n⦌) => f.hom.toAlgHom r) h)))
  · have h := congrArg (mapsUnderFormsEquiv R S.base (op ⦋n⦌)) hcq
    rw [mapsUnderFormsEquiv_postcomp, mapsUnderFormsEquiv_postcomp] at h
    let c' := mapsUnderFormsEquiv R S.cover (op ⦋n⦌) c
    let q' := mapsUnderFormsEquiv R _ (op ⦋n⦌) q
    have hr : ∀ r, ((tensorFormsHom S.toBase).app (op ⦋n⦌)).hom.toAlgHom (c'.hom.toAlgHom r) =
        ((tensorFormsHom S.bottom).app (op ⦋n⦌)).hom.toAlgHom (q'.hom.toAlgHom r) := fun r =>
      congrArg (fun f : R ⟶ (tensorForms S.base).obj (op ⦋n⦌) => f.hom.toAlgHom r) h
    choose a ha haq using fun r => S.exists_tensorFormsHom_eq (hr r)
    have hinj := S.tensorFormsHom_incl_injective (n := n)
    let aHom : R ⟶ (tensorForms A).obj (op ⦋n⦌) := ObjectProperty.homMk
      { toAlgHom := AlgHom.ofLinearMap
          { toFun := a
            map_add' := fun x y => hinj (by rw [map_add, ha, ha, ha, map_add])
            map_smul' := fun r x => hinj (by
              rw [RingHom.id_apply, map_smul, ha, ha, map_smul]) }
          (hinj (((ha 1).trans (map_one _)).trans (map_one _).symm))
          (fun x y => hinj ((ha (x * y)).trans ((map_mul _ x y).trans
            (((congrArg₂ (· * ·) (ha x) (ha y)).symm).trans (map_mul _ (a x) (a y)).symm))))
        map_mem := fun {m x} hx => by
          show a x ∈ _
          have e : (decompose ((tensorForms A).obj (op ⦋n⦌)).obj.deg (a x) m :
              ((tensorForms A).obj (op ⦋n⦌)).obj.carrier) = a x := hinj (by
            rw [CommDGAlgCat.map_decompose, ha, decompose_of_mem_same _ (c'.hom.map_mem hx)])
          exact e ▸ (decompose ((tensorForms A).obj (op ⦋n⦌)).obj.deg (a x) m).2
        map_d := fun x => hinj (((ha (R.obj.d x)).trans (c'.hom.map_d x)).trans
          ((congrArg _ (ha x)).symm.trans
            (((tensorFormsHom S.incl).app (op ⦋n⦌)).hom.map_d (a x)).symm)) }
    refine ⟨(mapsUnderFormsEquiv R A (op ⦋n⦌)).symm aHom, ?_, ?_⟩
    · apply (mapsUnderFormsEquiv R S.cover (op ⦋n⦌)).injective
      rw [mapsUnderFormsEquiv_postcomp, Equiv.apply_symm_apply]
      exact ObjectProperty.hom_ext _ (DGAlgCat.Hom.ext (AlgHom.ext ha))
    · apply (mapsUnderFormsEquiv R _ (op ⦋n⦌)).injective
      rw [mapsUnderFormsEquiv_postcomp, Equiv.apply_symm_apply]
      exact ObjectProperty.hom_ext _ (DGAlgCat.Hom.ext (AlgHom.ext haq))

variable [Algebra ℚ k]

/-- `C → E` gives a Kan fibration of mapping spaces out of a semifree algebra. -/
theorem fibration_toBase (hR : IsSemifree R) : Fibration (mapsPostcomp R S.toBase) :=
  fibration_mapsPostcomp S.toBase hR S.toBase_surjective

/-- `C → A ⧸ I` gives a trivial fibration of mapping spaces out of a semifree algebra. -/
theorem hasLiftingProperty_toQuot (hR : IsSemifree R) (m : ℕ) :
    HasLiftingProperty (SSet.boundary.{u} m).ι (mapsPostcomp R S.toQuot) :=
  hasLiftingProperty_mapsPostcomp S.toQuot S.toQuot_surjective
    (fun _ ha hda => S.exists_toQuot_primitive' ha hda) hR m

end SquareZeroIdeals

end DerivedGeometry
