import Canon.AlgebraicGeometry.DModule.DirectImage
import Canon.Lemmas.ComplementaryLemmas.DirectImage.Conjugate
import Canon.Lemmas.ComplementaryLemmas.DirectImage.LineDuality
import Canon.Lemmas.ComplementaryLemmas.DirectImage.LineVolume
import Canon.Lemmas.ComplementaryLemmas.DirectImage.ProductCoordinates

/-!
# Tests for direct images of D-modules on affine schemes
-/

namespace ComplementaryLemmas.DirectImage

open CategoryTheory MulOpposite TensorProduct

universe u

section coordinates

variable {k A : Type u} [Field k] [CharZero k] [CommRing A] [Nontrivial A] [Algebra k A]
  {ι : Type*} [Fintype ι] [DecidableEq ι] {x : ι → A} {d : ι → Derivation k A A}

/-- Coordinates with dual vector fields have the side change of the form `dx₁ ∧ … ∧ dxₙ`. -/
noncomputable def coordSideChange (hx : ∀ i j, d i (x j) = if i = j then 1 else 0)
    (hdx : ∀ θ : Derivation k A A, (∀ i, θ (x i) = 0) → θ = 0) : Algebra.SideChange k A where
  adjoint := coordTranspose hx hdx
  adjoint_of_mul a P hP := by
    obtain rfl : P = funOp k a := Subtype.ext (LinearMap.ext hP)
    exact coordTranspose_lmul _ _ a
  adjoint_adjoint := coordTranspose_coordTranspose _ _
  isFormalAdjoint := isFormalAdjoint_of_coordinates hx hdx _ (coordTranspose_lmul _ _) fun i => by
    refine Subtype.ext ((coordTranspose_derEnd _ _ (d i)).trans ?_)
    have h : ∑ j, d j (d i (x j)) = 0 := Finset.sum_eq_zero fun j _ => by
      rw [hx]
      split_ifs <;> simp
    rw [h, map_zero, sub_zero]
    rfl

end coordinates

section examples

open MvPolynomial

variable (k : Type u) [Field k] (n : ℕ)

/-- The coordinates of affine space and their derivations are dual. -/
theorem affineSpace_dual (i j : Fin n) :
    pderiv i (X j : MvPolynomial (Fin n) k) = if i = j then 1 else 0 := by
  rw [pderiv_X, Pi.single_apply]
  simp only [eq_comm]

/-- A derivation of affine space which kills the coordinates is zero. -/
theorem affineSpace_eq_zero (θ : Derivation k (MvPolynomial (Fin n) k) (MvPolynomial (Fin n) k))
    (h : ∀ i, θ (X i) = 0) : θ = 0 :=
  MvPolynomial.derivation_ext h

variable [CharZero k]

/-- Affine space has the side change of the form `dx₁ ∧ … ∧ dxₙ`. -/
noncomputable def affineSpaceSideChange : Algebra.SideChange k (MvPolynomial (Fin n) k) :=
  coordSideChange (affineSpace_dual k n) (affineSpace_eq_zero k n)

/-- The point has a side change: its differential operators are constants. -/
noncomputable def pointSideChange : Algebra.SideChange k k :=
  coordSideChange (x := (Fin.elim0 : Fin 0 → k)) (d := Fin.elim0) (fun i => i.elim0)
    fun θ _ => Derivation.ext fun a => by simpa using θ.map_algebraMap a

end examples

section independence

variable {k A B : Type u} [Field k] [CharZero k] [CommRing A] [Algebra k A] [CommRing B]
  [Algebra k B] [Algebra.FormallySmooth k A] [Algebra.FiniteType k A] [Algebra.FormallySmooth k B]
  [Algebra.FiniteType k B]

omit [CharZero k] [Algebra.FormallySmooth k A] [Algebra.FiniteType k A] in
theorem SideChange.adjoint_funOp (s : Algebra.SideChange k A) (a : A) :
    s.adjoint (op (funOp k a)) = funOp k a := s.adjoint_of_mul a _ fun _ => rfl

/-- Two side changes of a smooth scheme differ by a unit. -/
theorem SideChange.exists_unit (s t : Algebra.SideChange k A) : ∃ u : Aˣ, ∀ P,
    funOp k (u : A) * t.adjoint (op P) = s.adjoint (op P) * funOp k (u : A) :=
  s.isFormalAdjoint.exists_unit t.isFormalAdjoint (SideChange.adjoint_funOp s)
    (SideChange.adjoint_funOp t)

/-- The direct image depends only on the map. -/
theorem nonempty_directImage_iso (s t : Algebra.SideChange k A) (s' t' : Algebra.SideChange k B)
    (f : B →ₐ[k] A) : Nonempty (Algebra.directImage s s' f ≅ Algebra.directImage t t' f) := by
  obtain ⟨u, hu⟩ := SideChange.exists_unit s t
  obtain ⟨w, hw⟩ := SideChange.exists_unit s' t'
  exact ⟨directImageConjugate hu hw f⟩

/-- The cohomology of the derived direct image depends only on the map. -/
theorem nonempty_directImageCohomology_iso (s t : Algebra.SideChange k A)
    (s' t' : Algebra.SideChange k B) (f : B →ₐ[k] A) (i : ℕ) :
    Nonempty (Algebra.directImageCohomology s s' f i ≅ Algebra.directImageCohomology t t' f i) := by
  obtain ⟨u, hu⟩ := SideChange.exists_unit s t
  obtain ⟨w, hw⟩ := SideChange.exists_unit s' t'
  exact ⟨directImageCohomologyConjugate hu hw f i⟩

/-- The direct image along the identity is the identity, for any two volume forms. -/
theorem nonempty_directImage_id (s t : Algebra.SideChange k A) :
    Nonempty (Algebra.directImage s t (AlgHom.id k A) ≅ 𝟭 _) := by
  obtain ⟨u, hu⟩ := SideChange.exists_unit s t
  exact nonempty_directImage_id_iso s t u hu

/-- Duality depends only on the scheme. -/
theorem nonempty_dualityCohomology_iso (s t : Algebra.SideChange k A) (j : ℕ) :
    Nonempty (Algebra.dualityCohomology s j ≅ Algebra.dualityCohomology t j) := by
  obtain ⟨u, hu⟩ := SideChange.exists_unit s t
  exact ⟨dualityCohomologyConjugate hu j⟩

end independence

section projection

variable {k A B : Type u} [Field k] [CharZero k] [CommRing A] [Algebra k A] [CommRing B]
  [Algebra k B] [Algebra.FormallySmooth k A] [Algebra.FiniteType k A] [Algebra.FormallySmooth k B]
  [Algebra.FiniteType k B] [Nontrivial A] [Nontrivial (A ⊗[k] B)]
  {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] {x : ι → A} {y : κ → B}
  {d : ι → Derivation k A A} {e : κ → Derivation k B B}

/-- In coordinates `x` and `y` the direct image along the projection is, in degree zero, the direct
image as a sheaf modulo the derivatives in the direction of `y`. -/
theorem nonempty_projectionDirectImage_iso (hx : ∀ i j, d i (x j) = if i = j then 1 else 0)
    (hdx : ∀ θ : Derivation k A A, (∀ i, θ (x i) = 0) → θ = 0)
    (hy : ∀ i j, e i (y j) = if i = j then 1 else 0)
    (hey : ∀ θ : Derivation k B B, (∀ i, θ (y i) = 0) → θ = 0)
    (s : Algebra.SideChange k (A ⊗[k] B)) (t : Algebra.SideChange k A)
    (V : ModuleCat.{u} (Algebra.diffOp k (A ⊗[k] B))) :
    Nonempty ((Algebra.projectionDirectImage s t).obj V ≅ ModuleCat.of (Algebra.diffOp k A)
      ((projectionPushforward k A B).obj V ⧸ Submodule.span (Algebra.diffOp k A)
        (Set.range fun z : κ × V => (show (projectionPushforward k A B).obj V from
          derOp (vertDer A (e z.1)) • z.2)))) := by
  have : Algebra.FormallySmooth k (A ⊗[k] B) := .comp k A _
  have : Algebra.FiniteType k (A ⊗[k] B) := .trans (S := A) inferInstance inferInstance
  obtain ⟨f⟩ := nonempty_directImage_iso s (coordSideChange (prodDer_prodFun hx hy)
    (eq_zero_of_prodFun hdx hey)) t (coordSideChange hx hdx) Algebra.TensorProduct.includeLeft
  exact ⟨f.app V ≪≫ prodDirectImageIso hx hdx hy hey rfl rfl V⟩

end projection

section line

open Polynomial

variable {k : Type u} [Field k] [CharZero k]

/-- On the line every side change is that of `dx`, which takes `∂` to `-∂`. The rule `∂ ↦ -∂ + 1`,
which also fixes functions and is an involution, is none. -/
theorem line_adjoint_derivative (s : Algebra.SideChange k k[X]) :
    s.adjoint (op (derOp derivative')) = -derOp derivative' :=
  s.isFormalAdjoint.apply_dOp (SideChange.adjoint_funOp s)

/-- The rational line has one side change, `∂ ↦ -∂`. -/
theorem ratLine_adjoint_derivative : ∀ s : Algebra.SideChange ℚ ℚ[X],
    s.adjoint (op (derOp derivative')) = -derOp derivative' := line_adjoint_derivative

/-- The derived direct image of the functions on the line to the point is de Rham cohomology: it has
the constants in degree `-1`, -/
theorem nonempty_directImageCohomology_line (s : Algebra.SideChange k k[X])
    (t : Algebra.SideChange k k) : Nonempty ((Algebra.directImageCohomology s t
      (Algebra.ofId k k[X]) 1).obj (functionModule k k[X]) ≅ functionModule k k) :=
  nonempty_directImageCohomology_line_iso t (line_adjoint_derivative s)

/-- and it is zero in the other degrees. -/
theorem isZero_directImageCohomology_functions (s : Algebra.SideChange k k[X])
    (t : Algebra.SideChange k k) {i : ℕ} (hi : i ≠ 1) : Limits.IsZero
      ((Algebra.directImageCohomology s t (Algebra.ofId k k[X]) i).obj (functionModule k k[X])) :=
  isZero_directImageCohomology_line t (line_adjoint_derivative s) hi

/-- The functions on the line are their own dual, in degree one, -/
theorem nonempty_dualityCohomology_functions (s : Algebra.SideChange k k[X]) :
    Nonempty ((Algebra.dualityCohomology s 1).obj (.op (functionModule k k[X])) ≅
      functionModule k k[X]) :=
  nonempty_dualityCohomology_line_iso (line_adjoint_derivative s)

/-- and their dual is zero in the other degrees. -/
theorem isZero_dualityCohomology_functions (s : Algebra.SideChange k k[X]) {j : ℕ} (hj : j ≠ 1) :
    Limits.IsZero ((Algebra.dualityCohomology s j).obj (.op (functionModule k k[X]))) :=
  isZero_dualityCohomology_line (line_adjoint_derivative s) hj

/-- The transfer bimodule from the line to a point is the module of forms: it holds a form `dx`
which `∂` kills. -/
theorem exists_transferLeft_line (s : Algebra.SideChange k k[X]) (s' : Algebra.SideChange k k) :
    ∃ T : Algebra.TransferLeft s s' (Algebra.ofId k k[X]),
      T ≠ 0 ∧ op (derOp (derivative' : Derivation k k[X] k[X])) • T = 0 := by
  let T : Algebra.diffOpAlong (Algebra.ofId k k[X]) := ⟨(Algebra.ofId k k[X]).toLinearMap,
    Submodule.mem_iSup_of_mem 1 fun b => by
      rw [Algebra.diffOpOrderLT_zero, Submodule.mem_bot]
      refine LinearMap.ext fun a => ?_
      simp [Algebra.diffOpCommutator]⟩
  refine ⟨T, fun h => ?_, Subtype.ext (LinearMap.ext fun a => ?_)⟩
  · have h1 : (T.1 1 : k[X]) = 0 := congrArg (fun T : Algebra.diffOpAlong _ => T.1 1) h
    exact one_ne_zero ((map_one (Algebra.ofId k k[X])).symm.trans h1)
  · change (s.adjoint (op (derOp derivative'))).1 (Algebra.ofId k k[X] a) = 0
    rw [line_adjoint_derivative]
    change -derivative (C a) = 0
    simp

/-- On the rational line `∂` kills a form. -/
theorem ratLine_exists_transferLeft : ∀ (s : Algebra.SideChange ℚ ℚ[X])
    (s' : Algebra.SideChange ℚ ℚ), ∃ T : Algebra.TransferLeft s s' (Algebra.ofId ℚ ℚ[X]),
      T ≠ 0 ∧ op (derOp (derivative' : Derivation ℚ ℚ[X] ℚ[X])) • T = 0 :=
  exists_transferLeft_line

end line

section plane

open Polynomial

variable {k : Type u} [Field k] [CharZero k]

omit [CharZero k] in
instance : Nontrivial (k[X] ⊗[k] k[X]) :=
  (Algebra.TensorProduct.lmul' (S := k[X]) k).toRingHom.domain_nontrivial

/-- The direct image along the projection of the plane to a line takes the functions to zero, -/
theorem isZero_projectionDirectImage_functions (s : Algebra.SideChange k (k[X] ⊗[k] k[X]))
    (t : Algebra.SideChange k k[X]) : Limits.IsZero
      ((Algebra.projectionDirectImage s t).obj (functionModule k (k[X] ⊗[k] k[X]))) := by
  obtain ⟨e⟩ := nonempty_projectionDirectImage_iso line_dual line_eq_zero line_dual line_eq_zero s t
    (functionModule k (k[X] ⊗[k] k[X]))
  refine Limits.IsZero.of_iso ?_ e
  refine @ModuleCat.isZero_of_subsingleton _ _ _ (Submodule.Quotient.subsingleton_iff.2
    (top_unique fun f _ => ?_))
  induction f using TensorProduct.induction_on with
  | zero => exact zero_mem _
  | tmul a b =>
    obtain ⟨c, rfl⟩ := exists_derivative_eq b
    exact Submodule.subset_span ⟨⟨(), a ⊗ₜ c⟩, rfl⟩
  | add f g hf hg => exact add_mem (hf trivial) (hg trivial)

omit [CharZero k] in
/-- while their direct image as a sheaf is not zero. -/
theorem not_isZero_projectionPushforward_functions : ¬ Limits.IsZero
    ((projectionPushforward k k[X] k[X]).obj (functionModule k (k[X] ⊗[k] k[X]))) := fun h => by
  have : Subsingleton (k[X] ⊗[k] k[X]) := ModuleCat.subsingleton_of_isZero h
  exact one_ne_zero (Subsingleton.elim (1 : k[X] ⊗[k] k[X]) 0)

end plane

end ComplementaryLemmas.DirectImage
