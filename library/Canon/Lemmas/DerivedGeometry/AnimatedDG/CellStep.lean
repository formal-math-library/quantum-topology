import Canon.DerivedGeometry.DG.Comparison
import Canon.Lemmas.DerivedGeometry.AnimatedDG.MappingInvariance
import Canon.Lemmas.DerivedGeometry.AnimatedDG.PointsSkeleton
import Canon.Lemmas.DerivedGeometry.AnimatedDG.RelativeForms
import Canon.Lemmas.DerivedGeometry.AnimatedDG.StrictPoints

/-!
# Extending points over a cell

Let a family of points in the cycles of `R ⊗ Ω(Δ^•)` be given on the simplices of dimension less
than `N` of a diagram of polynomial algebras. At a nondegenerate `N`-simplex and a variable of its
algebra the faces have a filler of degree zero whose differential is `a ⊗ ωₙ`, where `ωₙ` is the
class of the simplex relative to its boundary and `a` is a cycle of degree `N - 1` of `R`: the
cycle along which a cell has to be attached to extend the family.

* `DerivedGeometry.classTerm`: the element `a ⊗ ωₙ`.
* `DerivedGeometry.exists_cellFiller`: the filler.
-/

universe u

open CategoryTheory Opposite Simplicial DirectSum MvPolynomial
open scoped TensorProduct

noncomputable section

namespace DerivedGeometry

variable {k : Type u} [CommRing k] {R T : CommDGAlgCat.{u} k}

variable (R) in
/-- The element `a ⊗ ωₙ`. -/
def classTerm (n : ℕ) : R.obj.carrier →ₗ[k] ((tensorForms R).obj (op ⦋n⦌)).obj.carrier :=
  (formsCoefficients R n).symm.toLinearMap ∘ₗ
    (TensorProduct.mk k R.obj.carrier (PolynomialForm k n)).flip
      (PolynomialForm.relativeClass k n)

theorem formsCoefficients_classTerm (n : ℕ) (a : R.obj.carrier) :
    formsCoefficients R n (classTerm R n a) = a ⊗ₜ[k] PolynomialForm.relativeClass k n :=
  (formsCoefficients R n).apply_symm_apply _

theorem classTerm_mem {n : ℕ} {i : ℤ} {a : R.obj.carrier} (ha : a ∈ R.obj.deg i) :
    classTerm R n a ∈ ((tensorForms R).obj (op ⦋n⦌)).obj.deg (i - n) := by
  rw [sub_eq_add_neg]
  exact CommDGAlgCat.tm_mem ha (PolynomialForm.relativeClass_mem k n)

theorem d_classTerm (n : ℕ) (a : R.obj.carrier) :
    ((tensorForms R).obj (op ⦋n⦌)).obj.d (classTerm R n a) = classTerm R n (R.obj.d a) := by
  apply (formsCoefficients R n).injective
  rw [formsCoefficients_d, formsCoefficients_classTerm, formsCoefficients_classTerm,
    PolynomialForm.tensorD_tmul, PolynomialForm.d_relativeClass, TensorProduct.tmul_zero, add_zero]

theorem tensorFormsHom_classTerm (f : R ⟶ T) (n : ℕ) (a : R.obj.carrier) :
    ((tensorFormsHom f).app (op ⦋n⦌)).hom.toAlgHom (classTerm R n a) =
      classTerm T n (f.hom.toAlgHom a) := by
  apply (formsCoefficients T n).injective
  rw [formsCoefficients_tensorFormsHom, formsCoefficients_classTerm, formsCoefficients_classTerm]
  rfl

theorem map_δ_classTerm {M : ℕ} (j : Fin (M + 2)) (a : R.obj.carrier) :
    ((tensorForms R).map (SimplexCategory.δ j).op).hom.toAlgHom (classTerm R (M + 1) a) = 0 := by
  apply (formsCoefficients R M).injective
  rw [formsCoefficients_δ, formsCoefficients_classTerm, LinearMap.lTensor_tmul,
    AlgHom.toLinearMap_apply, PolynomialForm.pullback_relativeClass, TensorProduct.tmul_zero,
    map_zero]

theorem decompose_classTerm (n : ℕ) (i : ℤ) (a : R.obj.carrier) :
    (decompose ((tensorForms R).obj (op ⦋n⦌)).obj.deg (classTerm R n a) i).1 =
      classTerm R n (decompose R.obj.deg a (i + n)).1 := by
  induction a using DirectSum.Decomposition.inductionOn R.obj.deg with
  | zero => simp
  | add a b ha hb => simp [decompose_add, ha, hb]
  | @homogeneous j a =>
    obtain ⟨a, ha⟩ := a
    by_cases h : j = i + n
    · subst h
      rw [decompose_of_mem_same _ ha,
        decompose_of_mem_same _ (by simpa using classTerm_mem (n := n) ha)]
    · rw [decompose_of_mem_ne _ ha h, decompose_of_mem_ne _ (classTerm_mem ha) (by omega),
        map_zero]

variable {K : SSet.{u}} {p : K ⟶ nerve (PolynomialAlgebraCat k)}

/-- Values of a family at the images of a simplex compose. -/
theorem PointsFamilyOn.map_value_map {A : K.Subcomplex}
    {B : SimplicialObject (CommAlgCat.{u} k)} (c : PointsFamilyOn p A B)
    {n l r : SimplexCategoryᵒᵖ} (σ : K.obj n) (θ : n ⟶ l) (θ' : l ⟶ r)
    (h : K.map θ σ ∈ A.obj l) (h' : K.map (θ ≫ θ') σ ∈ A.obj r) :
    (B.map θ').hom.comp ((c.value (K.map θ σ) h).comp (diagramTransition p θ σ)) =
      (c.value (K.map (θ ≫ θ') σ) h').comp (diagramTransition p (θ ≫ θ') σ) := by
  rw [← AlgHom.comp_assoc, c.map_value,
    c.value_congr (Functor.map_comp_apply K θ θ' σ).symm (A.map θ' h) h']
  exact congrArg (c.value _ h').comp (diagramTransition_comp p θ θ' σ).symm

variable {N : ℕ} (c : PointsFamilyOn p (K.skeleton N) (cycleAlgebra R))
  (τ : K.nonDegenerate N) (i : Fin (diagramSource p τ.1).arity)

/-- The value that the family prescribes on the face `j` of a nondegenerate simplex at a
variable. -/
def faceValue {M : ℕ} (hM : M + 1 = N) (j : Fin (M + 2)) : (cycleAlgebra R).obj (op ⦋M⦌) :=
  let δ : op ⦋N⦌ ⟶ op ⦋M⦌ := (SimplexCategory.δ j ≫ eqToHom (by rw [hM])).op
  ((c.value (K.map δ τ.1) (SSet.mem_skeleton _ _ (by omega))).comp (diagramTransition p δ τ.1))
    (X i)

variable [Algebra ℚ k] in
/-- The prescribed faces have a filler of degree zero whose differential is `a ⊗ ω` for a cycle
`a` of degree `N - 1`. -/
theorem exists_cellFiller :
    ∃ (a : R.obj.carrier) (w : ((tensorForms R).obj (op ⦋N⦌)).obj.carrier),
      a ∈ R.obj.deg ((N : ℤ) - 1) ∧ R.obj.d a = 0 ∧
        w ∈ ((tensorForms R).obj (op ⦋N⦌)).obj.deg 0 ∧
        ((tensorForms R).obj (op ⦋N⦌)).obj.d w = classTerm R N a ∧
        ∀ (M : ℕ) (hM : M + 1 = N) (j : Fin (M + 2)),
          ((tensorForms R).map (SimplexCategory.δ j ≫ eqToHom (by rw [hM])).op).hom.toAlgHom w =
            (faceValue c τ i hM j).1 := by
  cases N with
  | zero => exact ⟨0, 0, zero_mem _, map_zero _, zero_mem _, by simp,
      fun M hM => absurd hM (by omega)⟩
  | succ M =>
    let x : Fin (M + 2) → PolynomialForm.formsTensor k R.obj.carrier _⦋M⦌ := fun j =>
      formsCoefficients R M (faceValue c τ i rfl j).1
    have hx : IsSphere x := by
      cases M with
      | zero => trivial
      | succ L =>
        intro a b hab
        show LinearMap.lTensor R.obj.carrier
            (PolynomialForm.pullback (k := k) a.succAbove).toLinearMap
              (formsCoefficients R (L + 1) (faceValue c τ i rfl b.succ).1) =
          LinearMap.lTensor R.obj.carrier
            (PolynomialForm.pullback (k := k) b.succAbove).toLinearMap
              (formsCoefficients R (L + 1) (faceValue c τ i rfl a.castSucc).1)
        rw [← formsCoefficients_δ, ← formsCoefficients_δ]
        refine congrArg (formsCoefficients R L) ?_
        have h₁ := AlgHom.congr_fun (c.map_value_map τ.1
          (SimplexCategory.δ b.succ).op (SimplexCategory.δ a).op
          (SSet.mem_skeleton _ _ (by omega)) (SSet.mem_skeleton _ _ (by omega))) (X i)
        have h₂ := AlgHom.congr_fun (c.map_value_map τ.1
          (SimplexCategory.δ a.castSucc).op (SimplexCategory.δ b).op
          (SSet.mem_skeleton _ _ (by omega)) (SSet.mem_skeleton _ _ (by omega))) (X i)
        have e : (SimplexCategory.δ b.succ).op ≫ (SimplexCategory.δ a).op =
            (SimplexCategory.δ a.castSucc).op ≫ (SimplexCategory.δ b).op := by
          rw [← op_comp, ← op_comp, SimplexCategory.δ_comp_δ hab]
        have key : ∀ {θ θ' : op ⦋L + 2⦌ ⟶ op ⦋L⦌} (_ : θ = θ')
            (h : K.map θ τ.1 ∈ (K.skeleton (L + 2)).obj _)
            (h' : K.map θ' τ.1 ∈ (K.skeleton (L + 2)).obj _),
            (c.value (K.map θ τ.1) h).comp (diagramTransition p θ τ.1) =
              (c.value (K.map θ' τ.1) h').comp (diagramTransition p θ' τ.1) := by
          rintro θ _ rfl h h'
          rfl
        refine (congrArg Subtype.val
          (h₁.trans ((AlgHom.congr_fun (key e _ _) _).trans h₂.symm))).trans ?_
        rfl
    obtain ⟨y, hy⟩ := PolynomialForm.exists_pullback_eq k R.obj.carrier hx
    obtain ⟨b₀, hb₀⟩ := (formsCoefficients R (M + 1)).surjective y
    let P := (tensorForms R).obj (op ⦋M + 1⦌)
    let face (j : Fin (M + 2)) := ((tensorForms R).map (SimplexCategory.δ j).op).hom.toAlgHom
    let b : P.obj.carrier := (decompose P.obj.deg b₀ 0).1
    have hb : ∀ j, face j b = (faceValue c τ i rfl j).1 := fun j => by
      have h : face j b₀ = (faceValue c τ i rfl j).1 := by
        apply (formsCoefficients R M).injective
        rw [formsCoefficients_δ, hb₀]
        exact hy j
      refine (CommDGAlgCat.map_decompose _ _ _).trans ?_
      rw [h]
      exact decompose_of_mem_same _ (faceValue c τ i rfl j).2.1
    obtain ⟨a, t, ha, ht, e⟩ := PolynomialForm.exists_class_add_boundary
      CommDGAlgCat.degreeSign_degreeSign CommDGAlgCat.degreeSign_d R.obj.d_d
      (x := formsCoefficients R (M + 1) (P.obj.d b))
      (fun (j : Fin (M + 2)) => by
        refine (formsCoefficients_δ R j (P.obj.d b)).symm.trans ?_
        rw [((tensorForms R).map _).hom.map_d, show _ = (faceValue c τ i rfl j).1 from hb j,
          (faceValue c τ i rfl j).2.2, map_zero]
        rfl)
      (by rw [← formsCoefficients_d, P.obj.d_d, map_zero])
    obtain ⟨t, rfl⟩ := (formsCoefficients R (M + 1)).surjective t
    rw [← formsCoefficients_d, ← formsCoefficients_classTerm, ← map_add] at e
    replace e := (formsCoefficients R (M + 1)).injective e
    refine ⟨(decompose R.obj.deg a (M : ℤ)).1, b - (decompose P.obj.deg t 0).1,
      by rw [Nat.cast_succ, add_sub_cancel_right]; exact (decompose R.obj.deg a (M : ℤ)).2,
      by rw [CommDGAlgCat.d_decompose, ha, decompose_zero]; rfl,
      sub_mem (decompose P.obj.deg b₀ 0).2 (decompose P.obj.deg t 0).2, ?_, fun M' hM' j => ?_⟩
    · have h := congrArg (fun z => (decompose P.obj.deg z (-1 : ℤ)).1) e
      simp only [decompose_add, DirectSum.add_apply, Submodule.coe_add] at h
      rw [map_sub, sub_eq_iff_eq_add]
      rw [decompose_of_mem_same _ (by simpa using P.obj.d_mem (decompose P.obj.deg b₀ 0).2),
        decompose_classTerm] at h
      refine h.trans (congrArg₂ (· + ·) ?_
        ((congrArg (fun z : ℤ => (decompose P.obj.deg (P.obj.d t) z).1) (zero_sub 1).symm).trans
          (CommDGAlgCat.d_decompose t 0).symm))
      exact congrArg (fun z : ℤ => classTerm R (M + 1) (decompose R.obj.deg a z).1) (by omega)
    · obtain rfl : M = M' := by omega
      simp only [eqToHom_refl, Category.comp_id]
      have htz : face j (decompose P.obj.deg t 0).1 = 0 := by
        refine (CommDGAlgCat.map_decompose _ _ _).trans ?_
        have h : face j t = 0 := by
          apply (formsCoefficients R M).injective
          rw [formsCoefficients_δ, map_zero]
          exact ht j
        rw [h, decompose_zero]
        rfl
      show face j (b - _) = _
      rw [map_sub, hb j, htz, sub_zero]

end DerivedGeometry
