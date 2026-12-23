import Canon.LanglandsStatement.SatakeFunctor.DiscSections.HopfGroup
import Canon.RingTheory.HopfAlgebra.SpecialLinearGroup
import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
import Mathlib.RingTheory.HopfAlgebra.MonoidAlgebra

/-!
# Tests for the group scheme of a Hopf algebra

* It is the value of Mathlib's functor from Hopf algebras to group schemes, and it multiplies by
  the comultiplication.
* Its points with values in an algebra are the maps of algebras, multiplied by convolution; those
  of the special linear group are the matrices of determinant one with their product, and those of
  the multiplicative group are the units.
* Over the rational numbers the special linear group of size two does not commute.
* The underlying scheme is affine, with the Hopf algebra as its functions.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry Opposite HopfAlgebra
open scoped MonObj

namespace LanglandsStatement.HopfGroupSanity

/-- The points of a group scheme over a ring with values in an algebra. -/
abbrev Points {R : Type u} [CommRing R] (G : Grp (Over (Spec (CommRingCat.of R)))) (T : Type u)
    [CommRing T] [Algebra R T] : Type u :=
  (yonedaGrp.obj G).obj (op ((Spec (CommRingCat.of T)).asOver (Spec (CommRingCat.of R))))

section Ring

variable (R H : Type u) [CommRing R] [CommRing H] [HopfAlgebra R H]

/-- It is the value of Mathlib's functor from Hopf algebras to group schemes. -/
theorem hopfGroupScheme_eq_hopfSpec :
    hopfGroupScheme R H = (hopfSpec (CommRingCat.of R)).obj (op (CommHopfAlgCat.of R H)) :=
  rfl

/-- **The points with values in an algebra are the maps of algebras, multiplied by
convolution.** -/
theorem exists_pointsMulEquiv (T : Type u) [CommRing T] [Algebra R T] :
    ∃ e : WithConv (H →ₐ[R] T) ≃* Points (hopfGroupScheme R H) T,
      ∀ f, (e f).left = Spec.map (CommRingCat.ofHom f.ofConv.toRingHom) :=
  ⟨Spec.mapMulEquiv, fun _ => rfl⟩

/-- A matrix of determinant one as a map of algebras. -/
def matrixPoint (n : ℕ) (T : Type u) [CommRing T] [Algebra R T] :
    Matrix.SpecialLinearGroup (Fin n) T →* WithConv (SpecialLinearFunctions R n →ₐ[R] T) where
  toFun A := WithConv.toConv (SpecialLinearFunctions.lift A.1 A.2)
  map_one' := WithConv.ofConv_injective <| SpecialLinearFunctions.algHom_ext fun i j => by
    refine (SpecialLinearFunctions.lift_entry _ (1 : Matrix.SpecialLinearGroup (Fin n) T).2
      i j).trans ?_
    change _ = algebraMap R T (SpecialLinearFunctions.counitAlg R n _)
    rw [SpecialLinearFunctions.counitAlg_entry, Matrix.one_apply, apply_ite (algebraMap R T),
      map_one, map_zero]
    exact Matrix.one_apply
  map_mul' A B := WithConv.ofConv_injective <| SpecialLinearFunctions.algHom_ext fun i j => by
    refine (SpecialLinearFunctions.lift_entry _ (A * B).2 i j).trans ?_
    refine ((AlgHom.convMul_apply _ _ _).trans ?_).symm
    rw [show Coalgebra.comul (R := R) (SpecialLinearFunctions.entry R n i j) = _ from
      SpecialLinearFunctions.comulAlg_entry R n i j, map_sum]
    simp [Matrix.mul_apply]

/-- Every map of algebras is that of one matrix. -/
theorem bijective_matrixPoint (n : ℕ) (T : Type u) [CommRing T] [Algebra R T] :
    Function.Bijective (matrixPoint R n T) :=
  ⟨fun A B h => Subtype.ext <| Matrix.ext fun i j => by
    have h' := DFunLike.congr_fun (congrArg WithConv.ofConv h)
      (SpecialLinearFunctions.entry R n i j)
    exact (SpecialLinearFunctions.lift_entry _ A.2 i j).symm.trans
      (h'.trans (SpecialLinearFunctions.lift_entry _ B.2 i j)),
    fun f => by
      have h : (f.ofConv.mapMatrix (SpecialLinearFunctions.generic R n)).det = 1 := by
        rw [← AlgHom.map_det, SpecialLinearFunctions.det_generic, map_one]
      exact ⟨⟨_, h⟩, WithConv.ofConv_injective <| SpecialLinearFunctions.algHom_ext fun i j =>
        SpecialLinearFunctions.lift_entry _ h i j⟩⟩

/-- **The points of the special linear group are the matrices of determinant one, with their
product.** -/
theorem exists_specialLinearPoints (n : ℕ) (T : Type u) [CommRing T] [Algebra R T] :
    ∃ e : Matrix.SpecialLinearGroup (Fin n) T ≃*
        Points (hopfGroupScheme R (SpecialLinearFunctions R n)) T,
      ∀ A, (e A).left = Spec.map (CommRingCat.ofHom
        (SpecialLinearFunctions.lift (k := R) A.1 A.2).toRingHom) :=
  ⟨(MulEquiv.ofBijective _ (bijective_matrixPoint R n T)).trans Spec.mapMulEquiv, fun _ => rfl⟩

/-- The points of the multiplicative group are the units, with their product. -/
theorem nonempty_multiplicativePoints (T : Type u) [CommRing T] [Algebra R T] :
    Nonempty (Points (hopfGroupScheme R (LaurentPolynomial R)) T ≃* Tˣ) :=
  ⟨(Spec.mapMulEquiv.symm.trans (AddMonoidAlgebra.liftMulEquiv R T ℤ).symm).trans
    { toFun := fun f => f.toHomUnits (Multiplicative.ofAdd 1)
      invFun := fun x => (Units.coeHom T).comp (zpowersHom Tˣ x)
      left_inv := fun f => MonoidHom.ext_mint (by simp)
      right_inv := fun x => Units.ext (by simp)
      map_mul' := fun f g => Units.ext (by simp) }⟩

end Ring

section Field

variable (k H : Type u) [Field k] [CommRing H] [HopfAlgebra k H]

/-- The group multiplies by the spectrum of the comultiplication. -/
theorem hopfGroup_mul :
    μ[(hopfGroup k H)].left = (pullbackSpecIso k H H).hom ≫
      Spec.map (CommRingCat.ofHom (Bialgebra.comulAlgHom k H).toRingHom) :=
  mul_spec_asOver_spec_left

/-- **The underlying scheme is affine, with the Hopf algebra as its functions.** -/
theorem nonempty_functions :
    IsAffine (hopfGroup k H).left ∧ Nonempty (Γ((hopfGroup k H).left, ⊤) ≃+* H) :=
  ⟨inferInstanceAs (IsAffine (Spec (CommRingCat.of H))),
    ⟨(Scheme.ΓSpecIso (CommRingCat.of H)).commRingCatIsoToRingEquiv⟩⟩

end Field

/-- The special linear group of size two does not commute. -/
theorem not_isCommMonObj_specialLinear :
    ¬ IsCommMonObj (hopfGroup ℚ (SpecialLinearFunctions ℚ 2)) := by
  intro h
  obtain ⟨e, -⟩ := exists_specialLinearPoints ℚ 2 ℚ
  let A : Matrix.SpecialLinearGroup (Fin 2) ℚ := ⟨!![1, 1; 0, 1], by simp⟩
  let B : Matrix.SpecialLinearGroup (Fin 2) ℚ := ⟨!![1, 0; 1, 1], by simp⟩
  have hc : A * B = B * A := e.injective <| by
    rw [map_mul, map_mul]
    exact ((isCommMonObj_iff_isMulCommutative _).1 h _).is_comm.comm (e A) (e B)
  have h' : (A.1 * B.1) 0 0 = (B.1 * A.1) 0 0 := congrArg (fun M => M.1 0 0) hc
  simp [A, B, Matrix.mul_apply] at h'

end LanglandsStatement.HopfGroupSanity

end
