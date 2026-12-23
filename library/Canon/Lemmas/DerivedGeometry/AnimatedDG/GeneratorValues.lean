import Canon.Lemmas.DerivedGeometry.AnimatedDG.CellularPoints
import Canon.Lemmas.DerivedGeometry.AnimatedDG.CellStep

/-!
# Values on generators and forms

Values in `S` of the free generators of a semifree algebra `R`, of their degrees, give a map of
graded algebras `R ⊗ Ω(Δⁿ) → S ⊗ Ω(Δⁿ)`, natural in the simplex. It commutes with the differentials
on forms in the generators below a degree if it does on these generators.

* `DerivedGeometry.FreeGenerators.valuesHom`: the map, with its formula on coefficients.
* `DerivedGeometry.FreeGenerators.valuesHom_d`: compatibility with the differentials.
-/

universe u

open CategoryTheory Opposite Simplicial DirectSum
open scoped TensorProduct

noncomputable section

namespace DerivedGeometry

variable {k : Type u} [CommRing k] {R S : CommDGAlgCat.{u} k}

theorem constants_mul_formsIncl {d : SimplexCategoryᵒᵖ} (a : R.obj.carrier)
    (w : ((polynomialForms k).obj d).obj.carrier) :
    (constants R d).hom.toAlgHom a * ((formsIncl R).app d).hom.toAlgHom w =
      CommDGAlgCat.tm a w :=
  (CommDGAlgCat.tensorDescAlgHom_tm _ _ a w).symm.trans
    (congrArg (fun f : (tensorForms R).obj d ⟶ (tensorForms R).obj d =>
      f.hom.toAlgHom (CommDGAlgCat.tm a w)) (tensorForms_hom_ext
        ((constants_descForms _ _).trans (Category.comp_id _).symm)
        ((formsIncl_descForms _ _).trans (Category.comp_id _).symm) :
      descForms (constants R d) ((formsIncl R).app d) = 𝟙 _))

namespace FreeGenerators

variable [Algebra ℚ k] (G : FreeGenerators R) {y : G.Index → S.obj.carrier}
  (hy : ∀ i, y i ∈ S.obj.deg (G.degree i : ℤ))

/-- The map of graded algebras `R ⊗ Ω(Δⁿ) → S ⊗ Ω(Δⁿ)` with given values on the generators. -/
def valuesHom (d : SimplexCategoryᵒᵖ) :
    ((tensorForms R).obj d).obj.carrier →ₐ[k] ((tensorForms S).obj d).obj.carrier :=
  GradedTensorProduct.lift R.obj.deg ((polynomialForms k).obj d).obj.deg
    ((constants S d).hom.toAlgHom.comp
      (AlgHom.ofLinearMap (G.extend y) (G.extend_one y) (G.extend_mul hy)))
    ((formsIncl S).app d).hom.toAlgHom
    fun _ _ a b => CommDGAlgCat.map_mul_map_comm (constants S d) ((formsIncl S).app d)
      ⟨G.extend y a.1, G.extend_mem_deg hy a.2⟩ b

theorem valuesHom_tm {d : SimplexCategoryᵒᵖ} (a : R.obj.carrier)
    (w : ((polynomialForms k).obj d).obj.carrier) :
    G.valuesHom hy d (CommDGAlgCat.tm a w) = CommDGAlgCat.tm (G.extend y a) w :=
  (GradedTensorProduct.lift_tmul _ _ _ _ _ a w).trans (constants_mul_formsIncl (G.extend y a) w)

/-- On coefficients the map is the extension of the values. -/
theorem formsCoefficients_valuesHom {n : ℕ} (x : ((tensorForms R).obj (op ⦋n⦌)).obj.carrier) :
    formsCoefficients S n (G.valuesHom hy (op ⦋n⦌) x) =
      LinearMap.rTensor (PolynomialForm k n) (G.extend y) (formsCoefficients R n x) := by
  obtain ⟨z, rfl⟩ := (formsCoefficients R n).symm.surjective x
  rw [LinearEquiv.apply_symm_apply]
  induction z using TensorProduct.induction_on with
  | zero => simp
  | add z z' hz hz' => simp [hz, hz']
  | tmul a w =>
    exact (congrArg (formsCoefficients S n) (G.valuesHom_tm hy (d := op ⦋n⦌) a w)).trans
      ((formsCoefficients S n).apply_symm_apply _)

theorem valuesHom_classTerm (n : ℕ) (a : R.obj.carrier) :
    G.valuesHom hy (op ⦋n⦌) (classTerm R n a) = classTerm S n (G.extend y a) := by
  apply (formsCoefficients S n).injective
  rw [formsCoefficients_valuesHom, formsCoefficients_classTerm, formsCoefficients_classTerm,
    LinearMap.rTensor_tmul]

theorem valuesHom_map {d d' : SimplexCategoryᵒᵖ} (θ : d ⟶ d')
    (x : ((tensorForms R).obj d).obj.carrier) :
    ((tensorForms S).map θ).hom.toAlgHom (G.valuesHom hy d x) =
      G.valuesHom hy d' (((tensorForms R).map θ).hom.toAlgHom x) := by
  induction x using CommDGAlgCat.tensor_induction with
  | h0 =>
    show ((tensorForms S).map θ).hom.toAlgHom (G.valuesHom hy d
        (0 : ((tensorForms R).obj d).obj.carrier)) =
      G.valuesHom hy d'
        (((tensorForms R).map θ).hom.toAlgHom (0 : ((tensorForms R).obj d).obj.carrier))
    rw [map_zero, map_zero, map_zero, map_zero]
  | hadd x x' hx hx' =>
    change ((tensorForms R).obj d).obj.carrier at x x'
    show ((tensorForms S).map θ).hom.toAlgHom (G.valuesHom hy d (x + x')) =
      G.valuesHom hy d' (((tensorForms R).map θ).hom.toAlgHom (x + x'))
    rw [map_add, map_add, map_add, map_add, hx, hx']
  | h i j a w ha hw =>
    have h : ∀ (T : CommDGAlgCat.{u} k) (b : T.obj.carrier),
        ((tensorForms T).map θ).hom.toAlgHom (CommDGAlgCat.tm b w) =
          CommDGAlgCat.tm b (((polynomialForms k).map θ).hom.toAlgHom w) := fun T b => by
      rw [← constants_mul_formsIncl, map_mul, ← constants_mul_formsIncl]
      exact congrArg₂ (· * ·)
        (congrArg (fun f : T ⟶ (tensorForms T).obj d' => f.hom.toAlgHom b) (constants_map θ))
        (congrArg (fun f : (polynomialForms k).obj d ⟶ (tensorForms T).obj d' => f.hom.toAlgHom w)
          ((formsIncl T).naturality θ).symm)
    rw [valuesHom_tm, h, h, valuesHom_tm]

theorem valuesHom_mem {d : SimplexCategoryᵒᵖ} {n : ℤ}
    {x : ((tensorForms R).obj d).obj.carrier} (hx : x ∈ ((tensorForms R).obj d).obj.deg n) :
    G.valuesHom hy d x ∈ ((tensorForms S).obj d).obj.deg n := by
  induction hx using Submodule.span_induction with
  | zero => rw [map_zero]; exact zero_mem _
  | add x x' _ _ hx hx' => rw [map_add]; exact add_mem hx hx'
  | smul c x _ hx => rw [map_smul]; exact Submodule.smul_mem _ c hx
  | mem x hx =>
    obtain ⟨i, j, a, w, rfl, ha, hw, rfl⟩ := hx
    rw [valuesHom_tm]
    exact CommDGAlgCat.tm_mem (G.extend_mem_deg hy ha) hw

/-- Composed with a map that carries the values to the images of the generators, the map is the
one given by that map. -/
theorem tensorFormsHom_valuesHom {T : CommDGAlgCat.{u} k} {φ : S ⟶ T} {g : R ⟶ T}
    (h : ∀ i, φ.hom.toAlgHom (y i) = g.hom.toAlgHom (G.gen i)) {n : ℕ}
    (x : ((tensorForms R).obj (op ⦋n⦌)).obj.carrier) :
    ((tensorFormsHom φ).app (op ⦋n⦌)).hom.toAlgHom (G.valuesHom hy (op ⦋n⦌) x) =
      ((tensorFormsHom g).app (op ⦋n⦌)).hom.toAlgHom x := by
  apply (formsCoefficients T n).injective
  rw [formsCoefficients_tensorFormsHom, formsCoefficients_valuesHom,
    formsCoefficients_tensorFormsHom, ← LinearMap.rTensor_comp_apply]
  refine congrArg (fun l => LinearMap.rTensor (PolynomialForm k n) l _) (LinearMap.ext fun r => ?_)
  induction r using G.induction_on with
  | hone => simp [G.extend_one]
  | hzero => simp
  | hadd r r' e e' => simp only [map_add, e, e']
  | hsmul c r e => simp only [map_smul, e]
  | hgen i r e =>
    simp only [LinearMap.comp_apply, AlgHom.toLinearMap_apply] at e ⊢
    rw [G.extend_gen_mul hy, map_mul, map_mul, h i, e]

include hy

/-- Values that agree below a degree give extensions that agree on the generators below it. -/
theorem extend_congr_below {y' : G.Index → S.obj.carrier}
    (hy' : ∀ i, y' i ∈ S.obj.deg (G.degree i : ℤ)) {N : ℕ}
    (h : ∀ i, G.degree i < N → y i = y' i) {r : R.obj.carrier} (hr : r ∈ G.below N) :
    G.extend y r = G.extend y' r := by
  induction hr using Algebra.adjoin_induction with
  | mem x hx =>
    obtain ⟨i, hi, rfl⟩ := hx
    rw [G.extend_gen hy, G.extend_gen hy', h i hi]
  | algebraMap c =>
    rw [Algebra.algebraMap_eq_smul_one, map_smul, map_smul, G.extend_one, G.extend_one]
  | add a b _ _ ha hb => rw [map_add, map_add, ha, hb]
  | mul a b _ _ ha hb => rw [G.extend_mul hy, G.extend_mul hy', ha, hb]

/-- The extension commutes with the differentials on the generators below a degree if it does on
these generators. -/
theorem extend_d_below {N : ℕ}
    (h : ∀ i, G.degree i < N → S.obj.d (y i) = G.extend y (R.obj.d (G.gen i)))
    {r : R.obj.carrier} (hr : r ∈ G.below N) :
    G.extend y (R.obj.d r) = S.obj.d (G.extend y r) := by
  rw [below, ← Subalgebra.mem_toSubmodule, Algebra.adjoin_eq_span] at hr
  induction hr using Submodule.span_induction with
  | zero => simp
  | add a b _ _ ha hb => simp [ha, hb]
  | smul c a _ ha => simp [ha]
  | mem x hx =>
    induction hx using Submonoid.closure_induction_left with
    | one => simp [G.extend_one, DGAlgCat.d_unit]
    | mul_left x hx z _ hz =>
      obtain ⟨i, hi, rfl⟩ := hx
      rw [R.obj.d_mul z (G.gen_mem i), map_add, map_zsmul, G.extend_mul hy, G.extend_gen_mul hy,
        G.extend_gen_mul hy, hz, ← h i hi, S.obj.d_mul _ (hy i)]

variable {n : ℕ}

/-- The map only depends, on forms in the generators below a degree, on the values there. -/
theorem valuesHom_congr {y' : G.Index → S.obj.carrier}
    (hy' : ∀ i, y' i ∈ S.obj.deg (G.degree i : ℤ)) {N : ℕ}
    (h : ∀ i, G.degree i < N → y i = y' i) {x : ((tensorForms R).obj (op ⦋n⦌)).obj.carrier}
    (hx : formsCoefficients R n x ∈ LinearMap.range
      (LinearMap.rTensor (PolynomialForm k n) (G.below N).toSubmodule.subtype)) :
    G.valuesHom hy (op ⦋n⦌) x = G.valuesHom hy' (op ⦋n⦌) x := by
  obtain ⟨z, hz⟩ := hx
  apply (formsCoefficients S n).injective
  rw [formsCoefficients_valuesHom, formsCoefficients_valuesHom, ← hz,
    ← LinearMap.rTensor_comp_apply, ← LinearMap.rTensor_comp_apply]
  exact congrArg (fun l => LinearMap.rTensor (PolynomialForm k n) l z)
    (LinearMap.ext fun r => G.extend_congr_below hy hy' h r.2)

/-- The map commutes with the differentials on forms in the generators below a degree if the
values do. -/
theorem valuesHom_d {N : ℕ}
    (h : ∀ i, G.degree i < N → S.obj.d (y i) = G.extend y (R.obj.d (G.gen i)))
    {x : ((tensorForms R).obj (op ⦋n⦌)).obj.carrier}
    (hx : formsCoefficients R n x ∈ LinearMap.range
      (LinearMap.rTensor (PolynomialForm k n) (G.below N).toSubmodule.subtype)) :
    G.valuesHom hy (op ⦋n⦌) (((tensorForms R).obj (op ⦋n⦌)).obj.d x) =
      ((tensorForms S).obj (op ⦋n⦌)).obj.d (G.valuesHom hy (op ⦋n⦌) x) := by
  obtain ⟨z, hz⟩ := hx
  apply (formsCoefficients S n).injective
  rw [formsCoefficients_valuesHom, formsCoefficients_d, formsCoefficients_d,
    formsCoefficients_valuesHom, ← hz]
  clear hz
  have hsign : ∀ r, G.extend y (CommDGAlgCat.degreeSign R r) =
      CommDGAlgCat.degreeSign S (G.extend y r) := fun r => by
    induction r using DirectSum.Decomposition.inductionOn R.obj.deg with
    | zero => simp
    | add a b ha hb => simp [ha, hb]
    | @homogeneous i a =>
      rw [CommDGAlgCat.degreeSign_apply a.2, map_zsmul,
        CommDGAlgCat.degreeSign_apply (G.extend_mem_deg hy a.2)]
  induction z using TensorProduct.induction_on with
  | zero => simp
  | add z z' e e' => simp only [map_add, e, e']
  | tmul r w =>
    simp only [LinearMap.rTensor_tmul, PolynomialForm.tensorD_tmul, map_add,
      Submodule.coe_subtype, hsign, G.extend_d_below hy h r.2]

end FreeGenerators

end DerivedGeometry
