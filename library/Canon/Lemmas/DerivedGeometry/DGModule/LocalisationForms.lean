import Canon.Lemmas.DerivedGeometry.AnimatedDG.MappingKan
import Canon.Lemmas.DerivedGeometry.DG.FormDegree
import Canon.Lemmas.DerivedGeometry.DGModule.LevelMapping
import Canon.Lemmas.DerivedGeometry.DGModule.LocalisationTriangular
import Mathlib.LinearAlgebra.ExteriorPower.Basis
import Mathlib.LinearAlgebra.TensorProduct.Basis

/-!
# The forms on a simplex over an algebra

Over a field `R ⊗ Ω(Δᵐ)` has a homogeneous basis over `R` made of forms, triangular for the form
degree, so semifree modules over it are semifree over `R`.  In characteristic zero the elements
that vanish at a vertex form an acyclic complex.

## Main definitions and results

* `DerivedGeometry.formsTriangularBasis R d`: the basis.
* `DerivedGeometry.exists_vertex_primitive`: the Poincaré lemma at a vertex.
-/

universe u

open CategoryTheory Opposite Simplicial DirectSum
open scoped TensorProduct

namespace DerivedGeometry

namespace PolynomialForm

variable {k : Type u} [CommRing k]

/-- A nonzero homogeneous form has degree between minus the dimension and zero. -/
theorem neg_le_of_mem_deg {m : ℕ} {a : ℤ} {x : PolynomialForm k m} (hx : x ∈ deg k m a)
    (h : x ≠ 0) : -(m : ℤ) ≤ a := by
  obtain rfl | ⟨i, rfl, hi⟩ := mem_deg_iff.1 hx
  · exact absurd rfl h
  · by_contra hc
    rw [form_eq_bot (by omega), Submodule.mem_bot] at hi
    exact h hi

end PolynomialForm

variable {k : Type u} [Field k] (R : CommDGAlgCat.{u} k)

/-- A homogeneous basis of the forms on a simplex. -/
noncomputable def formsBasis (k : Type u) [Field k] (m : ℕ) :
    Module.Basis (Σ a : ℤ, Module.Basis.ofVectorSpaceIndex k (PolynomialForm.deg k m a)) k
      (PolynomialForm k m) :=
  PolynomialForm.isInternal_deg.collectedBasis fun _ => Module.Basis.ofVectorSpace k _

/-- The members of the basis are homogeneous. -/
theorem formsBasis_mem (m : ℕ)
    (b : Σ a : ℤ, Module.Basis.ofVectorSpaceIndex k (PolynomialForm.deg k m a)) :
    formsBasis k m b ∈ PolynomialForm.deg k m b.1 :=
  DirectSum.IsInternal.collectedBasis_mem _ _ b

/-- A form, as an element of `R ⊗ Ω(Δᵐ)`. -/
noncomputable def formElement {m : ℕ} (w : PolynomialForm k m) :
    ((tensorForms R).obj (op ⦋m⦌)).obj.carrier :=
  (formsCoefficients R m).symm ((1 : R.obj.carrier) ⊗ₜ[k] w)

/-- The product of a constant with a form, in coefficients. -/
theorem formsCoefficients_mul_formElement {m : ℕ} (a : R.obj.carrier) (w : PolynomialForm k m) :
    formsCoefficients R m
        (((constIncl R).app (op ⦋m⦌)).hom.toAlgHom a * formElement R w) = a ⊗ₜ[k] w := by
  let P : CommDGAlgCat.{u} k := (polynomialForms k).obj (op ⦋m⦌)
  let w' : P.obj.carrier := w
  refine (formsCoefficients R m).eq_symm_apply.1 ?_
  show CommDGAlgCat.tm (A := R) (B := P) a 1 * CommDGAlgCat.tm (A := R) (B := P) 1 w' =
    CommDGAlgCat.tm (A := R) (B := P) a w'
  rw [CommDGAlgCat.tm_mul a w' (SetLike.one_mem_graded P.obj.deg)
    (SetLike.one_mem_graded R.obj.deg), mul_zero, Int.negOnePow_zero, Units.val_one, one_smul,
    mul_one, one_mul]

/-- The differential of a form, in coefficients. -/
theorem formsCoefficients_d_formElement {m : ℕ} (w : PolynomialForm k m) :
    formsCoefficients R m (((tensorForms R).obj (op ⦋m⦌)).obj.d (formElement R w)) =
      (1 : R.obj.carrier) ⊗ₜ[k] PolynomialForm.d w := by
  rw [formsCoefficients_d, formElement, LinearEquiv.apply_symm_apply,
    PolynomialForm.tensorD_tmul, DGAlgCat.d_unit, TensorProduct.zero_tmul, zero_add,
    CommDGAlgCat.degreeSign_apply (SetLike.one_mem_graded R.obj.deg), Int.negOnePow_zero,
    Units.val_one, one_smul]

/-- A homogeneous form is a homogeneous element. -/
theorem formElement_mem {m : ℕ} {n : ℤ} {w : PolynomialForm k m}
    (hw : w ∈ PolynomialForm.deg k m n) :
    formElement R w ∈ ((tensorForms R).obj (op ⦋m⦌)).obj.deg n := by
  have h := CommDGAlgCat.tm_mem (A := R) (B := (polynomialForms k).obj (op ⦋m⦌))
    (SetLike.one_mem_graded R.obj.deg) hw
  rwa [zero_add] at h

/-- The coefficients of a combination of members of the basis. -/
theorem formsCoefficients_combine {m : ℕ}
    (x : (Σ a : ℤ, Module.Basis.ofVectorSpaceIndex k (PolynomialForm.deg k m a)) →₀
      R.obj.carrier) :
    formsCoefficients R m (x.sum fun b a =>
        ((constIncl R).app (op ⦋m⦌)).hom.toAlgHom a * formElement R (formsBasis k m b)) =
      x.sum fun b a => a ⊗ₜ[k] formsBasis k m b :=
  (map_finsuppSum (formsCoefficients R m) _ _).trans
    (Finsupp.sum_congr fun _ _ => formsCoefficients_mul_formElement R _ _)

/-- The forms give a basis of `R ⊗ Ω(Δᵐ)` over `R` in which the differential lowers ranks. -/
noncomputable def formsTriangularBasisNat (m : ℕ) :
    TriangularBasis ((constIncl R).app (op ⦋m⦌)).hom where
  index := Σ a : ℤ, Module.Basis.ofVectorSpaceIndex k (PolynomialForm.deg k m a)
  degree b := b.1
  rank b := ((m : ℤ) + b.1).toNat
  elem b := formElement R (formsBasis k m b)
  elem_mem b := formElement_mem R (formsBasis_mem m b)
  bijective := by
    classical
    refine (Function.Bijective.of_comp_iff' (formsCoefficients R m).bijective _).1 ?_
    let e := (TensorProduct.equivFinsuppOfBasisRight (M := R.obj.carrier)
      (formsBasis k m)).symm
    have h : ∀ x : (Σ a : ℤ, Module.Basis.ofVectorSpaceIndex k (PolynomialForm.deg k m a)) →₀
        R.obj.carrier, formsCoefficients R m (x.sum fun b a =>
          ((constIncl R).app (op ⦋m⦌)).hom.toAlgHom a * formElement R (formsBasis k m b)) = e x :=
      fun x => (formsCoefficients_combine R x).trans
        (TensorProduct.equivFinsuppOfBasisRight_symm_apply _ x).symm
    exact ⟨fun x y hxy => e.injective ((h x).symm.trans (hxy.trans (h y))),
      fun z => ⟨e.symm z, (h _).trans (e.apply_symm_apply z)⟩⟩
  d_elem b := by
    classical
    let c := (formsBasis k m).repr (PolynomialForm.d (formsBasis k m b))
    refine ⟨c.mapRange (algebraMap k R.obj.carrier) (map_zero _), ?_, fun b' hb' => ?_⟩
    · apply (formsCoefficients R m).injective
      refine (formsCoefficients_combine R _).trans (Eq.trans ?_
        (formsCoefficients_d_formElement R _).symm)
      rw [Finsupp.sum_mapRange_index fun b' => by rw [TensorProduct.zero_tmul],
        ← (formsBasis k m).linearCombination_repr (PolynomialForm.d (formsBasis k m b)),
        Finsupp.linearCombination_apply, Finsupp.sum, Finsupp.sum, TensorProduct.tmul_sum]
      refine Finset.sum_congr rfl fun b' _ => ?_
      rw [Algebra.algebraMap_eq_smul_one, TensorProduct.smul_tmul]
    · change algebraMap k R.obj.carrier (c b') ≠ 0 at hb'
      have hc : c b' ≠ 0 := fun h => hb' (by rw [h, map_zero])
      have hd := PolynomialForm.d_mem_deg (formsBasis_mem m b)
      have hdeg : b.1 - 1 = b'.1 := by
        by_contra hne
        exact hc (DirectSum.IsInternal.collectedBasis_repr_of_mem_ne _ _ hne hd)
      have hlow := PolynomialForm.neg_le_of_mem_deg hd fun h => hc (by
        show (formsBasis k m).repr _ b' = 0
        rw [h, map_zero, Finsupp.zero_apply])
      omega

/-- The forms give a basis of `R ⊗ Ω(Δᵈ)` over `R` in which the differential lowers ranks. -/
noncomputable def formsTriangularBasis (d : SimplexCategoryᵒᵖ) :
    TriangularBasis ((constIncl R).app d).hom :=
  formsTriangularBasisNat R d.unop.len

variable [CharZero k]

/-- The elements of `R ⊗ Ω(Δᵈ)` that vanish at a vertex form an acyclic complex. -/
theorem exists_vertex_primitive {d : SimplexCategoryᵒᵖ} (v : d ⟶ op ⦋0⦌) {n : ℤ}
    {a : ((tensorForms R).obj d).obj.carrier} (ha : a ∈ ((tensorForms R).obj d).obj.deg (n - 1))
    (hva : ((tensorForms R).map v).hom.toAlgHom a = 0) (hda : ((tensorForms R).obj d).obj.d a = 0) :
    ∃ c ∈ ((tensorForms R).obj d).obj.deg n,
      ((tensorForms R).map v).hom.toAlgHom c = 0 ∧ ((tensorForms R).obj d).obj.d c = a := by
  let A := (tensorForms R).obj d
  let χ := (tensorForms R).map v
  let κ : (tensorForms R).obj (op ⦋0⦌) ⟶ A :=
    (tensorForms R).map (d.unop.const ⦋0⦌ 0).op
  obtain ⟨a₀, y, -, e⟩ := PolynomialForm.exists_cycle_add_boundary
    CommDGAlgCat.degreeSign_degreeSign CommDGAlgCat.degreeSign_d R.obj.d_d
    (x := formsCoefficients R d.unop.len a)
    (by
      refine (formsCoefficients_d R (n := d.unop.len) a).symm.trans ?_
      exact (congrArg (formsCoefficients R d.unop.len) hda).trans (map_zero _))
  obtain ⟨y, rfl⟩ := (formsCoefficients R d.unop.len).surjective y
  have e' : a = ((constIncl R).app d).hom.toAlgHom a₀ + A.obj.d y := by
    apply (formsCoefficients R d.unop.len).injective
    refine e.trans ?_
    rw [← formsCoefficients_d]
    exact (map_add (formsCoefficients R d.unop.len) _ _).symm
  have hκ : ∀ r, κ.hom.toAlgHom (((constIncl R).app (op ⦋0⦌)).hom.toAlgHom r) =
      ((constIncl R).app d).hom.toAlgHom r := fun r =>
    (congrArg (fun g : R ⟶ A => g.hom.toAlgHom r)
      ((constIncl R).naturality (d.unop.const ⦋0⦌ 0).op)).symm
  have hχ : ∀ r, χ.hom.toAlgHom (((constIncl R).app d).hom.toAlgHom r) =
      ((constIncl R).app (op ⦋0⦌)).hom.toAlgHom r := fun r =>
    (congrArg (fun g : R ⟶ (tensorForms R).obj (op ⦋0⦌) => g.hom.toAlgHom r)
      ((constIncl R).naturality v)).symm
  have hid : ∀ z, χ.hom.toAlgHom (κ.hom.toAlgHom z) = z := fun z => by
    have h : (d.unop.const ⦋0⦌ 0).op ≫ v = 𝟙 (op ⦋0⦌) :=
      Quiver.Hom.unop_inj (Subsingleton.elim _ _)
    have h' : κ ≫ χ = 𝟙 _ := by
      rw [← (tensorForms R).map_comp, h, (tensorForms R).map_id]
    exact congrArg (fun g : (tensorForms R).obj (op ⦋0⦌) ⟶ _ => g.hom.toAlgHom z) h'
  let y' := y - κ.hom.toAlgHom (χ.hom.toAlgHom y)
  have hy' : χ.hom.toAlgHom y' = 0 := by
    show χ.hom.toAlgHom (y - _) = 0
    rw [map_sub, hid, sub_self]
  have hdy : A.obj.d y' = a := by
    have h : χ.hom.toAlgHom a = 0 := hva
    rw [e', map_add, hχ, χ.hom.map_d] at h
    show A.obj.d (y - _) = a
    rw [map_sub, ← κ.hom.map_d, eq_neg_of_add_eq_zero_right h, map_neg, hκ, sub_neg_eq_add, e']
    exact add_comm _ _
  refine ⟨(decompose A.obj.deg y' n).1, (decompose A.obj.deg y' n).2, ?_, ?_⟩
  · rw [CommDGAlgCat.map_decompose, hy', decompose_zero]
    rfl
  · rw [CommDGAlgCat.d_decompose, hdy, decompose_of_mem_same _ ha]

end DerivedGeometry
