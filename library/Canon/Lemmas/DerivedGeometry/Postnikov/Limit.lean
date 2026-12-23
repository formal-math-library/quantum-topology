import Canon.Lemmas.DerivedGeometry.DG.FormDegree
import Canon.Lemmas.DerivedGeometry.Postnikov.MappingSquare
import Canon.Lemmas.DerivedGeometry.Postnikov.Truncation

/-!
# A connective algebra is the limit of its Postnikov tower

An element of degree `i` of `A ⊗ Ω(Δᵐ)` has coefficients of degree at most `i + m`, as there are
no forms of exterior degree above `m`; so it is determined by, and given by, its image in any
stage above that degree. Hence the mapping space into `A` is the limit of those into the stages,
whose steps are Kan fibrations.

* `DerivedGeometry.fibration_postnikovStep`: the steps give fibrations.
* `DerivedGeometry.existsUnique_mapsPostcomp_postnikovMap`: the limit.
-/

universe u

open CategoryTheory Opposite Simplicial SimplicialCategory DirectSum TensorProduct
open HomotopicalAlgebra SSet.modelCategoryQuillen

namespace DerivedGeometry

open DGQuotient CommDGAlgCat

variable {k : Type u} [CommRing k] {A : CommDGAlgCat.{u} k} {m : ℕ}

/-- Two linear maps on coefficients agree on degree `i` of `S ⊗ Ω(Δᵐ)` when they agree on the
degrees of `S` up to `i + m`. -/
theorem rTensor_eq_of_deg {S : CommDGAlgCat.{u} k} {V : Type u} [AddCommGroup V] [Module k V]
    {f g : S.obj.carrier →ₗ[k] V} {i : ℤ}
    (h : ∀ j ≤ i + m, ∀ a ∈ S.obj.deg j, f a = g a)
    {x : ((tensorForms S).obj (op ⦋m⦌)).obj.carrier}
    (hx : x ∈ ((tensorForms S).obj (op ⦋m⦌)).obj.deg i) :
    LinearMap.rTensor (PolynomialForm k m) f (formsCoefficients S m x) =
      LinearMap.rTensor (PolynomialForm k m) g (formsCoefficients S m x) := by
  induction hx using Submodule.span_induction with
  | zero => rw [map_zero]; simp
  | add x y _ _ hx hy => rw [map_add, map_add, map_add, hx, hy]
  | smul c x _ hx => rw [map_smul, map_smul, map_smul, hx]
  | mem x hx =>
    obtain ⟨j, l, a, w, hjl, ha, hw, rfl⟩ := hx
    show LinearMap.rTensor _ f (a ⊗ₜ[k] w) = LinearMap.rTensor _ g (a ⊗ₜ[k] w)
    rw [LinearMap.rTensor_tmul, LinearMap.rTensor_tmul]
    obtain rfl | ⟨e, rfl, he⟩ := PolynomialForm.mem_deg_iff.1 hw
    · exact (TensorProduct.tmul_zero _ _).trans (TensorProduct.tmul_zero _ _).symm
    · rcases lt_or_ge m e with hme | hme
      · obtain rfl : w = (0 : PolynomialForm k m) :=
          (Submodule.mem_bot k).1 (PolynomialForm.form_eq_bot (k := k) hme ▸ he)
        exact (TensorProduct.tmul_zero _ _).trans (TensorProduct.tmul_zero _ _).symm
      · rw [h j (by omega) a ha]

variable (A) in
/-- The sum of the parts of degree below `n`. -/
noncomputable def lowPart (n : ℕ) : A.obj.carrier →ₗ[k] A.obj.carrier :=
  DirectSum.toModule k ℤ A.obj.carrier
    (fun i : ℤ => if i < n then (A.obj.deg i).subtype else 0) ∘ₗ
      (decomposeLinearEquiv A.obj.deg).toLinearMap

/-- The low part of a homogeneous element. -/
theorem lowPart_apply {n : ℕ} {i : ℤ} {a : A.obj.carrier} (ha : a ∈ A.obj.deg i) :
    lowPart A n a = if i < n then a else 0 := by
  rw [lowPart, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
    decomposeLinearEquiv_apply_coe A.obj.deg i ⟨a, ha⟩, DirectSum.toModule_lof]
  split_ifs <;> rfl

variable (hA : ∀ i < 0, A.obj.deg i = ⊥)

/-- The low part kills the kernel of the stage. -/
theorem lowPart_eq_zero {n : ℕ} {x : A.obj.carrier} (hx : x ∈ postnikovIdeal hA n) :
    lowPart A n x = 0 := by
  classical
  rw [← sum_support_decompose A.obj.deg x, map_sum]
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [lowPart_apply (decompose A.obj.deg x i).2]
  split_ifs with hi
  · exact eq_zero_of_mem_postnikovDeg hi
      (component_mem_of_mem_homogeneousIdeal (postnikovDeg_le n) hx i)
  · rfl

/-- The section of the stage `n` below degree `n`. -/
noncomputable def lowSection (n : ℕ) : (postnikov hA n).obj.carrier →ₗ[k] A.obj.carrier where
  toFun q := Quotient.liftOn' q (lowPart A n) fun x y h => sub_eq_zero.1
    ((map_sub (lowPart A n) x y).symm.trans
      (lowPart_eq_zero hA ((TwoSidedIdeal.rel_iff _ _ _).1 h)))
  map_add' p q := Quotient.inductionOn₂' p q fun x y => map_add (lowPart A n) x y
  map_smul' c p := Quotient.inductionOn' p fun x => map_smul (lowPart A n) c x

/-- The section on the class of an element of low degree. -/
theorem lowSection_postnikovMap {n : ℕ} {i : ℤ} (hi : i < n) {a : A.obj.carrier}
    (ha : a ∈ A.obj.deg i) :
    lowSection hA n ((postnikovMap hA n).hom.toAlgHom a) = a :=
  (lowPart_apply ha).trans (if_pos hi)

/-- In degree `i` the forms with coefficients in a stage above `i + m` determine those with
coefficients in the algebra. -/
theorem tensorFormsHom_postnikovMap_inj {n : ℕ} {i : ℤ} (h : i + m < n)
    {x y : ((tensorForms A).obj (op ⦋m⦌)).obj.carrier}
    (hx : x ∈ ((tensorForms A).obj (op ⦋m⦌)).obj.deg i)
    (hy : y ∈ ((tensorForms A).obj (op ⦋m⦌)).obj.deg i)
    (e : ((tensorFormsHom (postnikovMap hA n)).app (op ⦋m⦌)).hom.toAlgHom x =
      ((tensorFormsHom (postnikovMap hA n)).app (op ⦋m⦌)).hom.toAlgHom y) : x = y := by
  apply (formsCoefficients A m).injective
  have key : ∀ z ∈ ((tensorForms A).obj (op ⦋m⦌)).obj.deg i,
      LinearMap.rTensor (PolynomialForm k m) (lowSection hA n)
        (formsCoefficients (postnikov hA n) m
          (((tensorFormsHom (postnikovMap hA n)).app (op ⦋m⦌)).hom.toAlgHom z)) =
        formsCoefficients A m z := fun z hz => by
    rw [formsCoefficients_tensorFormsHom, ← LinearMap.comp_apply, ← LinearMap.rTensor_comp,
      rTensor_eq_of_deg (g := LinearMap.id)
        (fun j hj a ha => lowSection_postnikovMap hA (by omega) ha) hz,
      LinearMap.rTensor_id, LinearMap.id_apply]
  rw [← key x hx, ← key y hy, e]

/-- In degree `i` every form with coefficients in a stage above `i + m` comes from one with
coefficients in the algebra. -/
theorem exists_tensorFormsHom_postnikovMap_eq {n : ℕ} {i : ℤ} (h : i + m < n)
    {q : ((tensorForms (postnikov hA n)).obj (op ⦋m⦌)).obj.carrier}
    (hq : q ∈ ((tensorForms (postnikov hA n)).obj (op ⦋m⦌)).obj.deg i) :
    ∃ x ∈ ((tensorForms A).obj (op ⦋m⦌)).obj.deg i,
      ((tensorFormsHom (postnikovMap hA n)).app (op ⦋m⦌)).hom.toAlgHom x = q := by
  obtain ⟨y, hy⟩ := (formsCoefficients A m).surjective
    (LinearMap.rTensor (PolynomialForm k m) (lowSection hA n)
      (formsCoefficients (postnikov hA n) m q))
  refine ⟨_, (decompose ((tensorForms A).obj (op ⦋m⦌)).obj.deg y i).2, ?_⟩
  rw [CommDGAlgCat.map_decompose]
  have e : ((tensorFormsHom (postnikovMap hA n)).app (op ⦋m⦌)).hom.toAlgHom y = q := by
    apply (formsCoefficients _ m).injective
    rw [formsCoefficients_tensorFormsHom, hy, ← LinearMap.comp_apply, ← LinearMap.rTensor_comp,
      rTensor_eq_of_deg (g := LinearMap.id) (fun j hj a ha => by
        obtain ⟨b, hb, rfl⟩ := exists_eq_postnikovMap hA ha
        show (postnikovMap hA n).hom.toAlgHom (lowSection hA n _) = _
        rw [lowSection_postnikovMap hA (by omega) hb]
        rfl) hq,
      LinearMap.rTensor_id, LinearMap.id_apply]
  rw [e, decompose_of_mem_same _ hq]

/-- A step is surjective. -/
theorem postnikovStep_surjective (n : ℕ) :
    Function.Surjective (postnikovStep hA n).hom.toAlgHom := fun q => by
  obtain ⟨a, rfl⟩ := commQuotientMap_surjective q
  exact ⟨(postnikovMap hA (n + 1)).hom.toAlgHom a, rfl⟩

variable {R : CommDGAlgCat.{u} k}

/-- A step gives a Kan fibration of mapping spaces out of a semifree algebra. -/
theorem fibration_postnikovStep [Algebra ℚ k] (hR : IsSemifree R) (n : ℕ) :
    Fibration (mapsPostcomp R (postnikovStep hA n)) :=
  fibration_mapsPostcomp _ hR (postnikovStep_surjective hA n)

/-- The stages below a stage are images of it. -/
theorem tensorFormsHom_postnikovMap_eq_of_le
    (φ : ∀ n, R ⟶ (tensorForms (postnikov hA n)).obj (op ⦋m⦌))
    (hφ : ∀ n, φ (n + 1) ≫ (tensorFormsHom (postnikovStep hA n)).app _ = φ n) {r : R.obj.carrier}
    {x : ((tensorForms A).obj (op ⦋m⦌)).obj.carrier} {N : ℕ}
    (hx : ((tensorFormsHom (postnikovMap hA N)).app (op ⦋m⦌)).hom.toAlgHom x =
      (φ N).hom.toAlgHom r) {n : ℕ} (hn : n ≤ N) :
    ((tensorFormsHom (postnikovMap hA n)).app (op ⦋m⦌)).hom.toAlgHom x = (φ n).hom.toAlgHom r := by
  induction hn using Nat.decreasingInduction with
  | self => exact hx
  | of_succ n _ ih =>
    rw [← postnikovMap_step, tensorFormsHom_comp, ← hφ n]
    exact congrArg (((tensorFormsHom (postnikovStep hA n)).app (op ⦋m⦌)).hom.toAlgHom) ih

/-- A compatible family of forms comes from a unique one with coefficients in the algebra. -/
theorem existsUnique_tensorFormsHom_postnikovMap
    (φ : ∀ n, R ⟶ (tensorForms (postnikov hA n)).obj (op ⦋m⦌))
    (hφ : ∀ n, φ (n + 1) ≫ (tensorFormsHom (postnikovStep hA n)).app _ = φ n) (r : R.obj.carrier) :
    ∃! x : ((tensorForms A).obj (op ⦋m⦌)).obj.carrier,
      ∀ n, ((tensorFormsHom (postnikovMap hA n)).app (op ⦋m⦌)).hom.toAlgHom x =
        (φ n).hom.toAlgHom r := by
  refine existsUnique_of_exists_of_unique ?_ fun x y hx hy => ?_
  · induction r using DirectSum.Decomposition.inductionOn R.obj.deg with
    | zero => exact ⟨0, fun n => by rw [map_zero, map_zero]⟩
    | add r s hr hs =>
      obtain ⟨x, hx⟩ := hr
      obtain ⟨y, hy⟩ := hs
      exact ⟨x + y, fun n => by rw [map_add, map_add, hx, hy]⟩
    | @homogeneous i r =>
      have hN : i + m < (((i + m).toNat + 1 : ℕ) : ℤ) := by omega
      obtain ⟨x, hx, hxN⟩ := exists_tensorFormsHom_postnikovMap_eq hA hN
        ((φ ((i + m).toNat + 1)).hom.map_mem r.2)
      refine ⟨x, fun n => ?_⟩
      rcases le_total n ((i + m).toNat + 1) with hn | hn
      · exact tensorFormsHom_postnikovMap_eq_of_le hA φ hφ hxN hn
      · obtain ⟨y, hy, hyn⟩ := exists_tensorFormsHom_postnikovMap_eq hA
          (show i + m < (n : ℤ) by omega) ((φ n).hom.map_mem r.2)
        rw [← tensorFormsHom_postnikovMap_inj hA hN hy hx
          ((tensorFormsHom_postnikovMap_eq_of_le hA φ hφ hyn hn).trans hxN.symm)]
        exact hyn
  · classical
    refine sub_eq_zero.1 ?_
    rw [← sum_support_decompose ((tensorForms A).obj (op ⦋m⦌)).obj.deg (x - y)]
    refine Finset.sum_eq_zero fun i _ => tensorFormsHom_postnikovMap_inj hA
      (n := (i + m).toNat + 1) (by omega)
      (decompose ((tensorForms A).obj (op ⦋m⦌)).obj.deg (x - y) i).2 (zero_mem _) ?_
    rw [CommDGAlgCat.map_decompose, map_sub, hx, hy, sub_self, decompose_zero, map_zero]
    rfl

/-- The maps into a connective algebra are the compatible families of maps into the stages. -/
theorem existsUnique_mapsPostcomp_postnikovMap (d : SimplexCategoryᵒᵖ)
    (φ : ∀ n, (mapsUnderForms R (postnikov hA n) : SSet.{u}).obj d)
    (hφ : ∀ n, (mapsPostcomp R (postnikovStep hA n)).app d (φ (n + 1)) = φ n) :
    ∃! x, ∀ n, (mapsPostcomp R (postnikovMap hA n)).app d x = φ n := by
  obtain ⟨⟨m⟩⟩ := d
  let ψ n := mapsUnderFormsEquiv R (postnikov hA n) (op ⦋m⦌) (φ n)
  have hψ : ∀ n, ψ (n + 1) ≫ (tensorFormsHom (postnikovStep hA n)).app _ = ψ n := fun n =>
    (mapsUnderFormsEquiv_postcomp _ _ _).symm.trans (congrArg _ (hφ n))
  have hu := existsUnique_tensorFormsHom_postnikovMap hA ψ hψ
  choose a ha hua using hu
  let f : R ⟶ (tensorForms A).obj (op ⦋m⦌) := ObjectProperty.homMk
    { toAlgHom := AlgHom.ofLinearMap
        { toFun := a
          map_add' := fun x y => (hua (x + y) _ fun n => by
            rw [map_add, map_add, ha, ha]).symm
          map_smul' := fun c x => (hua (c • x) _ fun n => by
            rw [RingHom.id_apply, map_smul, map_smul, ha]).symm }
        ((hua 1 1 fun n => by rw [map_one, map_one]).symm)
        (fun x y => (hua (x * y) _ fun n => ((map_mul _ (a x) (a y)).trans
          (congrArg₂ (· * ·) (ha x n) (ha y n))).trans (map_mul _ x y).symm).symm)
      map_mem := fun {i x} hx => by
        show a x ∈ _
        have e : (decompose ((tensorForms A).obj (op ⦋m⦌)).obj.deg (a x) i :
            ((tensorForms A).obj (op ⦋m⦌)).obj.carrier) = a x := hua x _ fun n => by
          rw [CommDGAlgCat.map_decompose, ha, decompose_of_mem_same _ ((ψ n).hom.map_mem hx)]
        exact e ▸ (decompose ((tensorForms A).obj (op ⦋m⦌)).obj.deg (a x) i).2
      map_d := fun x => (hua (R.obj.d x) _ fun n => by
        show _ = (ψ n).hom.toAlgHom (R.obj.d x)
        rw [((tensorFormsHom (postnikovMap hA n)).app (op ⦋m⦌)).hom.map_d, (ψ n).hom.map_d]
        exact congrArg _ (ha x n)).symm }
  refine ⟨(mapsUnderFormsEquiv R A (op ⦋m⦌)).symm f, fun n => ?_, fun y hy => ?_⟩
  · apply (mapsUnderFormsEquiv R _ (op ⦋m⦌)).injective
    rw [mapsUnderFormsEquiv_postcomp, Equiv.apply_symm_apply]
    exact ObjectProperty.hom_ext _ (DGAlgCat.Hom.ext (AlgHom.ext fun x => ha x n))
  · apply (mapsUnderFormsEquiv R A (op ⦋m⦌)).injective
    rw [Equiv.apply_symm_apply]
    refine ObjectProperty.hom_ext _ (DGAlgCat.Hom.ext (AlgHom.ext fun x => hua x _ fun n => ?_))
    exact congrArg (fun g : R ⟶ (tensorForms (postnikov hA n)).obj (op ⦋m⦌) =>
      g.hom.toAlgHom x)
        ((mapsUnderFormsEquiv_postcomp _ _ _).symm.trans
          (congrArg (mapsUnderFormsEquiv R (postnikov hA n) (op ⦋m⦌)) (hy n)))

end DerivedGeometry
